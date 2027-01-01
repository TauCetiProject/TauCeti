/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Basic
public import TauCeti.AlgebraicGeometry.RationalPoint.Frobenius
import TauCeti.AlgebraicGeometry.RationalPoint.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.FieldTheory.Finite.Polynomial

/-!
# Counting rational points by closed-point degree

For a scheme of finite type over a finite field, each closed point of degree `m` contributes
`m` points over the degree-`r` extension if `m ∣ r`, and contributes zero otherwise. The
points over it are indexed by embeddings of its residue field into the extension. Grouping by
degree gives the divisor sum for the extension point count, with finitely many closed points
of each degree. Möbius inversion recovers the number of closed points of degree `r` from the
extension point counts: `r a_r = ∑_{d ∣ r} μ(d) N_{r/d}`, so this Möbius sum is nonnegative and
divisible by `r`. These sums relate point counts to the Euler factors indexed by closed points.

## Main results

* `AlgebraicGeometry.Scheme.Hom.closedPointsOfDegree`: the set of closed points of a given degree.
* `AlgebraicGeometry.Scheme.Hom.finite_closedPointsOfDegree`: each degree has finitely many
  closed points.
* `AlgebraicGeometry.Scheme.Hom.finite_setOf_residueDegree_le`: there are finitely many
  closed points of degree at most `n`.
* `AlgebraicGeometry.Scheme.Hom.closedPointCount_SpecMap_algebraMap`: the spectrum of a field
  extension of degree `d` has one closed point, of degree `d`.
* `AlgebraicGeometry.Scheme.Hom.pointCount_eq_sum_closedPointDegrees`: the extension point
  count is the divisor sum of the degree times the number of closed points of that degree.
* `AlgebraicGeometry.Scheme.Hom.natCast_mul_closedPointCount_eq_sum_moebius_mul_pointCount`:
  the Möbius-inverted form `r a_r = ∑_{d ∣ r} μ(d) N_{r/d}` of the divisor sum.

## References

* P. Deligne, *La conjecture de Weil. I*, §1.4(c)–(d).
-/

public section

open CategoryTheory Polynomial
open scoped ArithmeticFunction.Moebius

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {X : Scheme.{u}}

/-- The closed points of the scheme having residue degree `d` over the base field. -/
def closedPointsOfDegree (a : X ⟶ Spec (.of k)) (d : ℕ) : Set X :=
  {x | x ∈ closedPoints X ∧ a.residueDegree x = d}

/-- Membership in the degree stratum means closedness and the specified residue degree. -/
@[simp]
theorem mem_closedPointsOfDegree_iff (a : X ⟶ Spec (.of k)) {d : ℕ} {x : X} :
    x ∈ a.closedPointsOfDegree d ↔ x ∈ closedPoints X ∧ a.residueDegree x = d :=
  (Iff.rfl)

/-- The number of closed points of degree `d` over the base field. This uses the
`Nat.card` convention of returning zero for an infinite type. -/
noncomputable def closedPointCount (a : X ⟶ Spec (.of k)) (d : ℕ) : ℕ :=
  Nat.card (a.closedPointsOfDegree d)

/-- The closed-point count is the cardinality of the closed points of the indicated
residue degree. -/
theorem closedPointCount_def (a : X ⟶ Spec (.of k)) (d : ℕ) :
    a.closedPointCount d = Nat.card (a.closedPointsOfDegree d) :=
  (rfl)

/-- The spectrum of a field extension `L/k` has a single point, which is closed of degree
`[L : k]`. So it has one closed point of degree `[L : k]` and none of any other degree. -/
theorem closedPointCount_SpecMap_algebraMap (r : ℕ) :
    (Spec.map (CommRingCat.ofHom (algebraMap k L))).closedPointCount r =
      if Module.finrank k L = r then 1 else 0 := by
  have h : (Spec.map (CommRingCat.ofHom (algebraMap k L))).closedPointsOfDegree r =
      {_x | Module.finrank k L = r} := by
    ext x
    simp [isClosed_discrete]
  rw [closedPointCount_def, h]
  split_ifs with hr <;> simp [hr]

/-- The fibre of the image map from `L`-valued points over `Spec k` at a point `x` has
`[κ(x) : k]` elements if the residue degree divides `[L : k]`, and zero otherwise. -/
theorem natCard_subtype_apply_closedPoint [Finite L] (a : X ⟶ Spec (.of k)) (x : X) :
    Nat.card {p : {p : Spec (.of L) ⟶ X // p ≫ a = Spec.algebraMap k L} //
      p.val (IsLocalRing.closedPoint L) = x} =
      if a.residueDegree x ∣ Module.finrank k L then a.residueDegree x else 0 := by
  -- The local `Over` instance makes `X ↘ Spec (.of k)` reduce to `a` in both the
  -- residue-degree comparison and the domain condition on points in the fibre equivalence.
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
theorem isClosed_singleton_apply_closedPoint [Module.Finite k L] (a : X ⟶ Spec (.of k))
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
theorem range_apply_closedPoint [Finite L] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] :
    Set.range (fun p : {p : Spec (.of L) ⟶ X // p ≫ a = Spec.algebraMap k L} ↦
      p.val (IsLocalRing.closedPoint L)) =
      {x : X | x ∈ closedPoints X ∧ a.residueDegree x ∣ Module.finrank k L} := by
  -- The `Over` projection reduces to `a`, so the fibre equivalence uses the given
  -- equation of morphisms over the base without a transport.
  let : X.Over (Spec (.of k)) := ⟨a⟩
  ext x
  have hd : a.residueDegree x = Module.finrank k (X.residueField x) :=
    X.residueDegree_over_eq_finrank x
  constructor
  · rintro ⟨p, hp⟩
    have : Module.Finite k L := Module.Finite.of_finite
    have h := a.isClosed_singleton_apply_closedPoint p.property
    exact ⟨hp ▸ h, hd ▸ FiniteField.nonempty_algHom_iff_finrank_dvd.mp
      ⟨(X.residueFieldPointEquiv (k := k) (L := L) x).symm ⟨p, hp⟩⟩⟩
  · rintro ⟨_, hx⟩
    obtain ⟨φ⟩ := FiniteField.nonempty_algHom_iff_finrank_dvd.mpr (hd ▸ hx)
    exact ⟨_, (X.residueFieldPointEquiv (k := k) (L := L) x φ).property⟩

/-- A finite-type scheme over a finite field has finitely many closed points of each
degree. They are among the images of points over an extension of that degree. -/
theorem finite_closedPointsOfDegree [Finite k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    [QuasiCompact a] (d : ℕ) :
    Finite (a.closedPointsOfDegree d) := by
  by_cases hd : d = 0
  · have : IsEmpty (a.closedPointsOfDegree d) := ⟨fun x ↦ by
      obtain ⟨hc, hdeg⟩ := a.mem_closedPointsOfDegree_iff.mp x.property
      exact a.residueDegree_ne_zero_of_isClosed hc (hdeg.trans hd)⟩
    infer_instance
  let E := (Polynomial.X ^ Nat.card k ^ d - Polynomial.X : k[X]).SplittingField
  have he : Module.finrank k E = d := TauCeti.finrank_splittingField_X_pow_card_pow_sub_X hd
  have := a.finite_points (L := E)
  let image (p : {p : Spec (.of E) ⟶ X // p ≫ a = Spec.algebraMap k E}) :=
    p.val (IsLocalRing.closedPoint E)
  have h : (a.closedPointsOfDegree d).Finite := by
    refine (Set.finite_range image).subset ?_
    rw [a.range_apply_closedPoint (L := E)]
    intro x hx
    obtain ⟨hc, hdeg⟩ := a.mem_closedPointsOfDegree_iff.mp hx
    exact ⟨hc, by rw [hdeg, he]⟩
  exact h.to_subtype

/-- A finite-type scheme over a finite field has finitely many closed points of degree at most
`n`. -/
theorem finite_setOf_residueDegree_le [Finite k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    [QuasiCompact a] (n : ℕ) : {x : closedPoints X | a.residueDegree x.val ≤ n}.Finite :=
  (((Set.finite_Iic n).biUnion fun d _ ↦ Set.finite_coe_iff.mp
    (a.finite_closedPointsOfDegree d)).preimage Subtype.val_injective.injOn).subset
    fun x hx ↦ Set.mem_biUnion (x := a.residueDegree x.val) hx ⟨x.property, rfl⟩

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
    Set.ext_iff.mp (a.range_apply_closedPoint (L := L)) x
  have hDiv (x : C) : a.residueDegree x.val ∈ (Module.finrank k L).divisors :=
    Nat.mem_divisors.mpr ⟨((hC x).mp x.property).2, Module.finrank_pos.ne'⟩
  let e := Equiv.sigmaSubtypeFiberEquiv image (· ∈ C) (fun p ↦ Set.mem_range_self p)
  calc
    a.numberOfRationalPoints L = Nat.card P := a.numberOfRationalPoints_def
    _ = ∑ x : C, a.residueDegree x.val := by
      rw [← Nat.card_congr e, Nat.card_sigma]
      exact Finset.sum_congr rfl fun x _ ↦
        (a.natCard_subtype_apply_closedPoint (L := L) x.val).trans
          (ite_eq_left ((hC x).mp x.property).2)
    _ = ∑ d ∈ (Module.finrank k L).divisors,
        ∑ _x ∈ (Finset.univ : Finset C).filter (fun x ↦ a.residueDegree x.val = d), d :=
      (Finset.sum_fiberwise_of_maps_to' (g := fun x : C ↦ a.residueDegree x.val)
        (fun x _ ↦ hDiv x) id).symm
    _ = ∑ d ∈ (Module.finrank k L).divisors, d * a.closedPointCount d := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd' := (Nat.mem_divisors.mp hd).1
      let f : {x : C // a.residueDegree x.val = d} ≃ a.closedPointsOfDegree d :=
        (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ C) (a.residueDegree · = d)).trans <|
          Equiv.subtypeEquivRight fun x ↦ by
            rw [hC, a.mem_closedPointsOfDegree_iff]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hd'⟩, h.2⟩⟩
      have hCount : a.closedPointCount d =
          ((Finset.univ : Finset C).filter (fun x ↦ a.residueDegree x.val = d)).card := by
        rw [a.closedPointCount_def, ← Nat.card_congr f, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
      rw [Finset.sum_const_nat (fun _ _ ↦ rfl), hCount, Nat.mul_comm]

/-- **Closed-point divisor sum.** For a positive degree `r`, the number of points over the
degree-`r` extension of the base field is `∑_{d ∣ r} d a_d`, where `a_d` counts the closed
points of degree `d`. -/
theorem pointCount_eq_sum_closedPointDegrees [Finite k] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] {r : ℕ} (hr : r ≠ 0) :
    a.pointCount r = ∑ d ∈ r.divisors, d * a.closedPointCount d := by
  rw [a.pointCount_def, a.numberOfRationalPoints_eq_sum_closedPointDegrees,
    TauCeti.finrank_splittingField_X_pow_card_pow_sub_X hr]

/-- **Closed-point Möbius inversion.** The number `a_r` of closed points of degree `r` is
recovered from the extension point counts by `r a_r = ∑_{d ∣ r} μ(d) N_{r/d}`. For `r = 0` both
sides vanish. -/
theorem natCast_mul_closedPointCount_eq_sum_moebius_mul_pointCount [Finite k]
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a] (r : ℕ) :
    (r : ℤ) * a.closedPointCount r = ∑ d ∈ r.divisors, μ d * a.pointCount (r / d) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d ↦ (d : ℤ) * a.closedPointCount d) (g := fun n ↦ (a.pointCount n : ℤ))).1
    (fun n hn ↦ by exact_mod_cast (a.pointCount_eq_sum_closedPointDegrees hn.ne').symm) r hr
  simp only [Int.cast_id] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (fun d n ↦ μ d * (a.pointCount n : ℤ))]

/-- The Möbius sum `∑_{d ∣ r} μ(d) N_{r/d}` of the extension point counts is divisible by `r`:
the quotient is the number of closed points of degree `r`. -/
theorem natCast_dvd_sum_moebius_mul_pointCount [Finite k] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (r : ℕ) :
    (r : ℤ) ∣ ∑ d ∈ r.divisors, μ d * a.pointCount (r / d) :=
  ⟨_, (a.natCast_mul_closedPointCount_eq_sum_moebius_mul_pointCount r).symm⟩

/-- The Möbius sum `∑_{d ∣ r} μ(d) N_{r/d}` of the extension point counts is nonnegative: it is
`r` times the number of closed points of degree `r`. -/
theorem sum_moebius_mul_pointCount_nonneg [Finite k] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] [QuasiCompact a] (r : ℕ) :
    0 ≤ ∑ d ∈ r.divisors, μ d * (a.pointCount (r / d) : ℤ) := by
  rw [← a.natCast_mul_closedPointCount_eq_sum_moebius_mul_pointCount r]
  positivity

end AlgebraicGeometry.Scheme.Hom
