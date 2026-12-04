/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Divisors
public import TauCeti.AlgebraicGeometry.RationalPoint.Finite
public import TauCeti.AlgebraicGeometry.RationalPoint.Frobenius
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.AlgebraicGeometry.RationalPoint.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

/-!
# Counting rational points by closed-point degree

For a scheme of finite type over a finite field, each closed point of degree `m` contributes
`m` points over the degree-`r` extension if `m ∣ r`, and contributes zero otherwise. The
points over it are indexed by embeddings of its residue field into the extension. Grouping by
degree gives the divisor sum for the extension point count, with finitely many closed points
of each degree. This sum relates point counts to the Euler factors indexed by closed points.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_closedPointsOfDegree`: each degree has finitely many
  closed points.
* `AlgebraicGeometry.Scheme.Hom.pointCount_eq_sum_closedPointDegrees`: the extension point
  count is the divisor sum of the degree times the number of closed points of that degree.

## References

* P. Deligne, *La conjecture de Weil. I*, §1.4(c)–(d).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {X : Scheme.{u}}

/-- The number of closed points of degree `d` over the base field. This uses the
`Nat.card` convention of returning zero for an infinite type. -/
noncomputable def closedPointCount (a : X ⟶ Spec (.of k)) (d : ℕ) : ℕ :=
  Nat.card {x : X // x ∈ closedPoints X ∧ a.residueDegree x = d}

/-- The closed-point count is the cardinality of the closed points of the indicated
residue degree. -/
theorem closedPointCount_def (a : X ⟶ Spec (.of k)) (d : ℕ) :
    a.closedPointCount d = Nat.card {x : X // x ∈ closedPoints X ∧ a.residueDegree x = d} :=
  (rfl)

/-- The fibre of the image map from `L`-valued points over `Spec k` at a point `x` has
`[κ(x) : k]` elements if the residue degree divides `[L : k]`, and zero otherwise. -/
theorem natCard_rationalPointFiber [Finite L] (a : X ⟶ Spec (.of k)) (x : X) :
    Nat.card {p : {p : Spec (.of L) ⟶ X // p ≫ a = Spec.algebraMap k L} //
      p.val (IsLocalRing.closedPoint L) = x} =
      if a.residueDegree x ∣ Module.finrank k L then a.residueDegree x else 0 := by
  let : X.Over (Spec (.of k)) := ⟨a⟩
  have hd : a.residueDegree x = Module.finrank k (X.residueField x) :=
    X.residueDegree_over_eq_finrank x
  refine (Nat.card_congr (X.residueFieldPointEquiv (k := k) (L := L) x).symm).trans ?_
  rw [hd]
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd h
  · have : IsEmpty (X.residueField x →ₐ[k] L) :=
      not_nonempty_iff.mp (mt FiniteField.nonempty_algHom_iff_finrank_dvd.mp h)
    exact Nat.card_of_isEmpty

/-- A point with values in a finite extension of the base field on a scheme locally of finite
type has closed image in the scheme. -/
theorem isClosed_rationalPointImage [Module.Finite k L] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] {p : Spec (.of L) ⟶ X} (hp : p ≫ a = Spec.algebraMap k L) :
    IsClosed {p (IsLocalRing.closedPoint L)} := by
  have : LocallyOfFiniteType (p ≫ a) := by
    rw [hp]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p a
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace a
  exact p.closedPoints_subset_preimage_closedPoints (IsLocalRing.isClosed_singleton_closedPoint L)

/-- The images of the `L`-valued points over the base are exactly the closed points of
degree dividing `[L : k]`. -/
theorem range_rationalPointImage [Finite L] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] :
    Set.range (fun p : {p : Spec (.of L) ⟶ X // p ≫ a = Spec.algebraMap k L} ↦
      p.val (IsLocalRing.closedPoint L)) =
      {x : X | x ∈ closedPoints X ∧ a.residueDegree x ∣ Module.finrank k L} := by
  let : X.Over (Spec (.of k)) := ⟨a⟩
  ext x
  have hd : a.residueDegree x = Module.finrank k (X.residueField x) :=
    X.residueDegree_over_eq_finrank x
  constructor
  · rintro ⟨p, hp⟩
    have : Module.Finite k L := Module.Finite.of_finite
    have h := a.isClosed_rationalPointImage p.property
    exact ⟨hp ▸ h, hd ▸ FiniteField.nonempty_algHom_iff_finrank_dvd.mp
      ⟨(X.residueFieldPointEquiv (k := k) (L := L) x).symm ⟨p, hp⟩⟩⟩
  · rintro ⟨_, hx⟩
    obtain ⟨φ⟩ := FiniteField.nonempty_algHom_iff_finrank_dvd.mpr (hd ▸ hx)
    exact ⟨_, (X.residueFieldPointEquiv (k := k) (L := L) x φ).property⟩

/-- A finite-type scheme over a finite field has finitely many closed points of each
degree. They are among the images of points over an extension of that degree. -/
theorem finite_closedPointsOfDegree [Finite k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    [QuasiCompact a] (d : ℕ) :
    Finite {x : X // x ∈ closedPoints X ∧ a.residueDegree x = d} := by
  by_cases hd : d = 0
  · have : IsEmpty {x : X // x ∈ closedPoints X ∧ a.residueDegree x = d} :=
      ⟨fun x ↦ a.residueDegree_ne_zero_of_isClosed x.property.1 (x.property.2.trans hd)⟩
    infer_instance
  have : NeZero d := ⟨hd⟩
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let E := ULift.{u} (FiniteField.Extension k (ringChar k) d)
  have he : Module.finrank k E = d :=
    (finrank_ulift (R := k)).trans (FiniteField.finrank_extension k (ringChar k) d)
  have := a.finite_points (L := E)
  let image (p : {p : Spec (.of E) ⟶ X // p ≫ a = Spec.algebraMap k E}) :=
    p.val (IsLocalRing.closedPoint E)
  have h : {x : X | x ∈ closedPoints X ∧ a.residueDegree x = d}.Finite := by
    refine (Set.finite_range image).subset ?_
    rw [a.range_rationalPointImage (L := E)]
    intro x hx
    exact ⟨hx.1, by rw [hx.2, he]⟩
  exact h.to_subtype

/-- The point count over a finite extension is the sum of degrees of the closed points
whose degree divides the extension degree, grouped by degree. -/
theorem numberOfRationalPoints_eq_sum_closedPointDegrees [Finite L]
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] :
    a.numberOfRationalPoints L =
      ∑ d ∈ (Module.finrank k L).divisors, d * a.closedPointCount d := by
  classical
  let P := {p : Spec (.of L) ⟶ X // p ≫ a = Spec.algebraMap k L}
  let image (p : P) := p.val (IsLocalRing.closedPoint L)
  let C := Set.range image
  have : Finite P := a.finite_points
  let : Fintype C := (Set.finite_range image).fintype
  have hC (x : X) : x ∈ C ↔ x ∈ closedPoints X ∧ a.residueDegree x ∣ Module.finrank k L :=
    Set.ext_iff.mp (a.range_rationalPointImage (L := L)) x
  have hDiv (x : C) : a.residueDegree x.val ∈ (Module.finrank k L).divisors :=
    Nat.mem_divisors.mpr ⟨((hC x).mp x.property).2, Module.finrank_pos.ne'⟩
  let e := Equiv.sigmaSubtypeFiberEquiv image (· ∈ C) (fun p ↦ Set.mem_range_self p)
  calc
    a.numberOfRationalPoints L = Nat.card P := a.numberOfRationalPoints_def
    _ = ∑ x : C, a.residueDegree x.val := by
      rw [← Nat.card_congr e, Nat.card_sigma]
      exact Finset.sum_congr rfl fun x _ ↦
        (a.natCard_rationalPointFiber (L := L) x.val).trans (ite_eq_left ((hC x).mp x.property).2)
    _ = ∑ d ∈ (Module.finrank k L).divisors,
        ∑ _x ∈ (Finset.univ : Finset C).filter (fun x ↦ a.residueDegree x.val = d), d :=
      (Finset.sum_fiberwise_of_maps_to' (g := fun x : C ↦ a.residueDegree x.val)
        (fun x _ ↦ hDiv x) id).symm
    _ = ∑ d ∈ (Module.finrank k L).divisors, d * a.closedPointCount d := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd' := (Nat.mem_divisors.mp hd).1
      let f : {x : C // a.residueDegree x.val = d} ≃
          {x : X // x ∈ closedPoints X ∧ a.residueDegree x = d} :=
        (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ C) (a.residueDegree · = d)).trans <|
          Equiv.subtypeEquivRight fun x ↦ by
            rw [hC]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hd'⟩, h.2⟩⟩
      simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card, Nat.card_congr f, ← a.closedPointCount_def, Nat.cast_id,
        Nat.mul_comm]

/-- **Closed-point divisor sum.** For a positive degree `r`, the number of points over the
degree-`r` extension of the base field is `∑_{d ∣ r} d a_d`, where `a_d` counts the closed
points of degree `d`. -/
theorem pointCount_eq_sum_closedPointDegrees [Finite k] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] {r : ℕ} (hr : r ≠ 0) :
    a.pointCount r = ∑ d ∈ r.divisors, d * a.closedPointCount d := by
  have : NeZero r := ⟨hr⟩
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let E := ULift.{u} (FiniteField.Extension k (ringChar k) r)
  have he : Module.finrank k E = r :=
    (finrank_ulift (R := k)).trans (FiniteField.finrank_extension k (ringChar k) r)
  rw [← he, a.pointCount_eq_numberOfRationalPoints E,
    a.numberOfRationalPoints_eq_sum_closedPointDegrees (L := E)]

end AlgebraicGeometry.Scheme.Hom
