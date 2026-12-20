/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Invariant functions on tori under translation and twisted conjugation

The monoid algebra `k[A]` is the ring of functions on the diagonalizable group `D(A)`, and a point
of `D(A)` in a `k`-algebra `R` is a homomorphism `A →* Rˣ`. A homomorphism `d : A →* B` lets `D(B)`
act on `D(A)` by translation. This file proves that a function is invariant exactly when its
characters are in the kernel of `d`.

The main case is twisted conjugation. Let `T` be the split torus with character group `M`, and let
the generators of a free group, with index `i : ι`, act on `T` through `a i : M →* M`. The points
of `T ^ ι` are the cocycles of the free group with values in `T`, and a point `t` of `T` sends
`c` to the cocycle with components `t * c i * (t ∘ a i)⁻¹`. The character `m` of `T ^ ι` has the
weight `∏ i, m i / a i (m i)` for this action.

For the trivial action each function is invariant. For one generator that acts by inversion on
`M = Multiplicative ℤ`, the weight of `m` is `m ^ 2`, thus only constants are invariant over each
ring `k`, also in characteristic two.

## Main results

* `MonoidAlgebra.forall_lift_mul_comp_eq_iff`: invariants of translations.
* `MonoidAlgebra.forall_lift_twistedConj_eq_iff`: invariants of twisted conjugation on a torus.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.2 and Proposition VIII.3.5.
-/

public section

namespace MonoidAlgebra

universe u v

variable {k : Type u} [CommRing k] {A B : Type v} [CommGroup A] [CommGroup B]

/-- **Invariants of translations.** Let `D(A)` and `D(B)` be the diagonalizable groups with
character groups `A` and `B`, and let `D(B)` act on `D(A)` by translation along the homomorphism
dual to `d : A →* B`. A function `x` on `D(A)` is invariant, on points in all `k`-algebras, if and
only if each character that occurs in `x` is in the kernel of `d`. -/
theorem forall_lift_mul_comp_eq_iff (d : A →* B) (x : MonoidAlgebra k A) :
    (∀ (R : Type max u v) [CommRing R] [Algebra k R] (c : A →* Rˣ) (t : B →* Rˣ),
      lift k R A ((Units.coeHom R).comp (c * t.comp d)) x =
        lift k R A ((Units.coeHom R).comp c) x) ↔
    ∀ a ∈ x.coeff.support, d a = 1 := by
  classical
  refine ⟨fun h a ha ↦ ?_, fun h R _ _ c t ↦ ?_⟩
  · -- Evaluate at the universal pair of points, with values in `k[A × B]`.
    let c := (((of k (A × B)).comp (MonoidHom.inl A B))).toHomUnits
    let t := (((of k (A × B)).comp (MonoidHom.inr A B))).toHomUnits
    have h₁ : lift k _ A ((Units.coeHom _).comp (c * t.comp d)) =
        mapDomainAlgHom k k ((MonoidHom.id A).prod d) := by
      ext a
      simp [c, t, single_mul_single]
    have h₂ : lift k _ A ((Units.coeHom _).comp c) = mapDomainAlgHom k k (MonoidHom.inl A B) := by
      ext a
      simp [c]
    have hx := h _ c t
    rw [h₁, h₂] at hx
    have hinl : Function.Injective (MonoidHom.inl A B) := fun _ _ e ↦ congrArg Prod.fst e
    have hcoeff : (mapDomainAlgHom k k (MonoidHom.inl A B) x).coeff (a, 1) = x.coeff a :=
      Finsupp.mapDomain_apply_of_injective hinl x.coeff a
    have hmem : (a, (1 : B)) ∈ (Finsupp.mapDomain ((MonoidHom.id A).prod d) x.coeff).support := by
      rw [Finsupp.mem_support_iff]
      exact (congr(($hx).coeff (a, 1)).trans hcoeff).trans_ne (Finsupp.mem_support_iff.mp ha)
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    obtain ⟨rfl, hd⟩ := Prod.ext_iff.mp hb
    exact hd
  · rw [lift_apply, lift_apply]
    exact Finset.sum_congr rfl fun a ha ↦ by simp [h a ha]

variable {ι M : Type v} [Fintype ι] [CommGroup M]

/-- The weight homomorphism of twisted conjugation. The character `m` of the torus `T ^ ι` has the
weight `∏ i, m i / a i (m i)` for the action `(t • c) i = t * c i * (t ∘ a i)⁻¹`. -/
@[expose]
def twistedConjWeight (a : ι → M →* M) : (ι → M) →* M where
  toFun m := ∏ i, m i / a i (m i)
  map_one' := by simp
  map_mul' m n := by simp [mul_div_mul_comm, Finset.prod_mul_distrib]

@[simp]
theorem twistedConjWeight_apply (a : ι → M →* M) (m : ι → M) :
    twistedConjWeight a m = ∏ i, m i / a i (m i) := (rfl)

/-- The point of the torus `T ^ ι` with the components `c i`, evaluated at the translate of `c` by
`t` for twisted conjugation, is the product of the point `c` and the point `t` of weights. -/
private theorem prod_comp_evalMonoidHom_twistedConj {G : Type*} [CommGroup G] (a : ι → M →* M)
    (c : ι → M →* G) (t : M →* G) :
    ∏ i, (t * c i * (t.comp (a i))⁻¹).comp (Pi.evalMonoidHom (fun _ ↦ M) i) =
      (∏ i, (c i).comp (Pi.evalMonoidHom (fun _ ↦ M) i)) * t.comp (twistedConjWeight a) := by
  ext m
  simp only [MonoidHom.finsetProd_apply, MonoidHom.mul_apply, MonoidHom.comp_apply,
    MonoidHom.inv_apply, Pi.evalMonoidHom_apply, twistedConjWeight_apply, map_prod, map_div,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [div_eq_mul_inv]; ac_rfl

/-- **Invariants of twisted conjugation on a torus.** Let `T` be the split torus with character
group `M`, and let the generators with index `i : ι` act on `T` through `a i : M →* M`. A function
`x` on `T ^ ι` is invariant under `(t • c) i = t * c i * (t ∘ a i)⁻¹`, on points in all
`k`-algebras, if and only if each character `m` that occurs in `x` has
`∏ i, m i / a i (m i) = 1`. -/
theorem forall_lift_twistedConj_eq_iff (a : ι → M →* M) (x : MonoidAlgebra k (ι → M)) :
    (∀ (R : Type max u v) [CommRing R] [Algebra k R] (c : ι → M →* Rˣ) (t : M →* Rˣ),
      lift k R (ι → M) ((Units.coeHom R).comp
          (∏ i, (t * c i * (t.comp (a i))⁻¹).comp (Pi.evalMonoidHom (fun _ ↦ M) i))) x =
        lift k R (ι → M) ((Units.coeHom R).comp
          (∏ i, (c i).comp (Pi.evalMonoidHom (fun _ ↦ M) i))) x) ↔
    ∀ m ∈ x.coeff.support, ∏ i, m i / a i (m i) = 1 := by
  classical
  simp_rw [prod_comp_evalMonoidHom_twistedConj, ← twistedConjWeight_apply]
  rw [← forall_lift_mul_comp_eq_iff]
  refine ⟨fun h R _ _ c t ↦ ?_, fun h R _ _ c t ↦ h R _ t⟩
  have hc : ∏ i, (c.comp (MonoidHom.mulSingle (fun _ ↦ M) i)).comp
      (Pi.evalMonoidHom (fun _ ↦ M) i) = c := by
    ext m
    simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply,
      MonoidHom.mulSingle_apply, ← map_prod, Finset.univ_prod_mulSingle]
  simpa only [hc] using h R (fun i ↦ c.comp (MonoidHom.mulSingle (fun _ ↦ M) i)) t

/-- For the trivial action each weight of twisted conjugation is trivial. -/
theorem twistedConjWeight_id : twistedConjWeight (fun _ : ι ↦ MonoidHom.id M) = 1 := by
  ext m
  simp

/-- For one generator that acts by inversion on the character group `ℤ`, the only character of
weight one is the trivial character. Hence the invariant functions are the constants. -/
theorem twistedConjWeight_inv_eq_one_iff (m : Unit → Multiplicative ℤ) :
    twistedConjWeight (fun _ : Unit ↦ (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ)) m = 1 ↔
      m = 1 := by
  simp only [twistedConjWeight_apply, Finset.univ_unique, Finset.prod_singleton,
    invMonoidHom_apply, div_inv_eq_mul, ← sq, funext_iff, Pi.one_apply]
  refine ⟨fun h i ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  rw [Subsingleton.elim i default]
  have h2 : 2 * (m default).toAdd = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd h
  exact Multiplicative.toAdd.injective (by simpa using h2)

end MonoidAlgebra
