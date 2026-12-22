/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Presentation
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Algebra.Algebra.Hom

/-!
# Fixed points of a coefficient endomorphism on a presented matrix point group

Let `P` present a subgroup of `GLₙ(A)` as the `A`-points of an integral Hopf ideal. A ring
endomorphism `τ` of `A` induces the endomorphism `P.map P τ` of the point group, acting on matrix
entries. This file describes its fixed points through the points of the same Hopf ideal over a
second ring `B` mapping injectively to `A`.

A point is fixed by `P.map P τ` exactly when its matrix entries are fixed by `τ`. If
`f : B →+* A` is injective and its range contains every element of `A` fixed by `τ`, every fixed
point is the image of a point over `B`: the entries of the matrix and of its inverse are fixed,
so the matrix is invertible over `B`, and it satisfies the equations of the Hopf ideal over `B`
because `f` is injective. For `τ` a power of the Frobenius this is the descent of Frobenius-fixed
points to a finite field; for `τ` an automorphism it is Galois descent of points.

## Main results

All in the namespace `TauCeti.GeneralLinear.IntegralPointsPresentation`.

* `mem_range_map_iff`: along an injective map of value rings, a presented point comes from the
  smaller ring exactly when its matrix does.
* `mem_fixedSubgroup_map_iff`: a point is fixed by a coefficient endomorphism exactly when its
  entries are.
* `fixedSubgroup_map_le_range_map`: every point fixed by a coefficient endomorphism comes from a
  ring whose image contains the fixed elements.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §1.2.
-/

public section

namespace TauCeti.GeneralLinear.IntegralPointsPresentation

universe v w

variable {n : ℕ} {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)}
variable {A : Type v} {B : Type w} [CommRing A] [CommRing B]
variable (P : IntegralPointsPresentation n I A) (Q : IntegralPointsPresentation n I B)

/-- **Which presented points come from a smaller ring.** Along an injective homomorphism
`f : B →+* A`, a presented point over `A` is the image of a presented point over `B` exactly
when its matrix is the image of an invertible matrix over `B`: that matrix satisfies the
equations of the Hopf ideal over `B` because its image does over `A`, by
`TauCeti.GeneralLinear.map_hopfIdealPointsSubgroup_eq_inf_range_of_injective`. -/
theorem mem_range_map_iff {f : B →+* A} (hinj : Function.Injective f) {x : P.val} :
    x ∈ (Q.map P f).range ↔
      (x : Matrix.GeneralLinearGroup (Fin n) A) ∈
        (Matrix.GeneralLinearGroup.map (n := Fin n) f).range := by
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, (Q.coe_map P f g).symm⟩
  · -- Read `f` as a homomorphism of `ℤ`-algebras, the form in which the Hopf ideal sees it.
    have hφ : Function.Injective f.toIntAlgHom := by rwa [RingHom.toIntAlgHom_coe]
    have hmem : (x : Matrix.GeneralLinearGroup (Fin n) A) ∈
        hopfIdealPointsSubgroup n I A ⊓
          (Matrix.GeneralLinearGroup.map (n := Fin n) f).range :=
      Subgroup.mem_inf.mpr ⟨P.property.le x.property, hx⟩
    rw [← f.toIntAlgHom_toRingHom,
      ← map_hopfIdealPointsSubgroup_eq_inf_range_of_injective n I hφ,
      f.toIntAlgHom_toRingHom] at hmem
    obtain ⟨g, hg, hgx⟩ := hmem
    exact ⟨⟨g, Q.property.ge hg⟩, Subtype.ext ((Q.coe_map P f _).trans hgx)⟩

/-- A presented point is fixed by the endomorphism induced by a ring endomorphism `τ` of the
value ring exactly when each of its matrix entries is fixed by `τ`. -/
theorem mem_fixedSubgroup_map_iff (τ : A →+* A) {g : P.val} :
    g ∈ fixedSubgroup (P.map P τ) ↔
      ∀ i j, ((g : Matrix.GeneralLinearGroup (Fin n) A) : Matrix (Fin n) (Fin n) A) i j ∈
        τ.eqLocus (RingHom.id A) := by
  rw [mem_fixedSubgroup, Subtype.ext_iff, P.coe_map P, Matrix.GeneralLinearGroup.ext_iff]
  simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.mem_eqLocus, RingHom.id_apply]

/-- **Every point fixed by a coefficient endomorphism comes from the smaller ring.** If
`f : B →+* A` is injective and its range contains every element of `A` fixed by the ring
endomorphism `τ`, then every presented point over `A` fixed by the endomorphism that `τ` induces
is the image of a presented point over `B`. -/
theorem fixedSubgroup_map_le_range_map {f : B →+* A} (hinj : Function.Injective f)
    {τ : A →+* A} (hf : τ.eqLocus (RingHom.id A) ≤ f.range) :
    fixedSubgroup (P.map P τ) ≤ (Q.map P f).range := by
  intro x hx
  -- The inverse of a fixed point is fixed, so the entries of both matrices come from `B`.
  refine (P.mem_range_map_iff Q hinj).mpr
    ((Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective hinj).mpr
      ⟨fun i j => hf ((P.mem_fixedSubgroup_map_iff τ).mp hx i j), fun i j => ?_⟩)
  rw [← InvMemClass.coe_inv]
  exact hf ((P.mem_fixedSubgroup_map_iff τ).mp (inv_mem hx) i j)

end TauCeti.GeneralLinear.IntegralPointsPresentation
