/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Integral
public import TauCeti.Algebra.Coalgebra.Comodule.RestrictScalars

/-!
# Maschke's theorem for comodules over a scalar extension

Let `H` be a Hopf algebra over `R` with a normalized left invariant integral, and let `A` be a
commutative `R`-algebra. Every morphism of `A ⊗[R] H`-comodules with an `A`-linear right inverse
splits. In particular, every surjection onto a comodule that is projective over `A` splits. The
integral is one over `R`, and no condition on `A` is needed.

The right inverse is averaged over `H`, for the coactions of `H` that are obtained by restriction of
scalars (`TauCeti.Comodule.restrictScalars`). The average is `A`-linear because `A` acts by
endomorphisms of the restricted comodule. So `H` need not be commutative, in contrast to
`TauCeti.IsRelativeHopfModule.exists_equivariant_rightInverse`, where the coaction on `A` can be
nontrivial.

## Main results

* `TauCeti.Comodule.Hom.exists_rightInverse`: **Maschke's theorem** over `A ⊗[R] H`, for an integral
  on `H`; a morphism of comodules with an `A`-linear right inverse has a right inverse which is a
  morphism of comodules.
* `TauCeti.Comodule.Hom.exists_rightInverse_of_surjective`: the case of a surjection onto a comodule
  that is projective over `A`.

## References

* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, §8.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable {R A H M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Semiring H]
  [HopfAlgebra R H] [AddCommMonoid M] [Module A M] [Comodule A (A ⊗[R] H) M]
  [AddCommMonoid N] [Module A N] [Comodule A (A ⊗[R] H) N] {φ : H →ₗ[R] R}

/-- **Maschke's theorem over a scalar extension.** Let `H` be a Hopf algebra over `R` with a left
invariant integral `φ` such that `φ 1 = 1`, and let `A` be a commutative `R`-algebra. A morphism of
`A ⊗[R] H`-comodules which has an `A`-linear right inverse has a right inverse which is a morphism
of comodules. -/
theorem Hom.exists_rightInverse (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1)
    (g : Hom A (A ⊗[R] H) M N) {s : N →ₗ[A] M} (hs : g.toLinearMap ∘ₗ s = .id) :
    ∃ t : Hom A (A ⊗[R] H) N M, g.comp t = Hom.id A (A ⊗[R] H) N := by
  let : Module R M := Module.compHom M (algebraMap R A)
  let : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A M := .of_compHom R A M
  have : IsScalarTower R A N := .of_compHom R A N
  let := Comodule.restrictScalars (R := R) (A := A) (C := H) (M := M)
  let := Comodule.restrictScalars (R := R) (A := A) (C := H) (M := N)
  have hg (m : M) : coact (R := R) (C := H) (g.toLinearMap m) =
      (g.toLinearMap.restrictScalars R).rTensor H (coact m) := by
    simpa only [Hom.restrictScalars_toLinearMap, Hom.restrictScalars_apply, LinearMap.rTensor_def,
      Hom.coe_toLinearMap] using ((g.restrictScalars (R := R)).map_coact_apply m).symm
  -- The average of `s` is linear over `A`, because `a • ·` respects the coaction of `M`.
  let t : N →ₗ[A] M :=
    { toFun n := integralRetraction M φ ((s.restrictScalars R).rTensor H (coact n))
      map_add' x y := by simp only [map_add]
      map_smul' a n := by
        have h := integralRetraction_rTensor (φ := φ) (g := Algebra.lsmul R R M a)
          (fun m ↦ by
            rw [Algebra.lsmul_apply, Comodule.restrictScalars_coact, restrictScalarsCoact_smul,
              TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor])
          ((s.restrictScalars R).rTensor H (coact n))
        rw [Algebra.lsmul_apply, ← TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor] at h
        rw [RingHom.id_apply, ← h, Comodule.restrictScalars_coact, restrictScalarsCoact_smul,
          ← TensorProduct.AlgebraTensorModule.coe_rTensor, map_smul] }
  -- This unfolds the definition of `t`.
  have ht : t.restrictScalars R = integralRetraction M φ ∘ₗ (s.restrictScalars R).rTensor H ∘ₗ
      coact (R := R) (C := H) (M := N) := rfl
  refine ⟨.ofRestrictScalars t fun n ↦ ?_, Hom.ext fun n ↦ ?_⟩
  · rw [ht, ← Comodule.restrictScalars_coact, ← Comodule.restrictScalars_coact,
      ← coact_integralRetraction_rTensor_coact hφ]
    exact congrArg (coact (R := R) (C := H)) (LinearMap.congr_fun ht n)
  · have hgs : g.toLinearMap.restrictScalars R ∘ₗ s.restrictScalars R = .id := by
      rw [← LinearMap.restrictScalars_comp, hs, LinearMap.restrictScalars_id]
    have h := integralRetraction_rTensor (φ := φ) (g := g.toLinearMap.restrictScalars R) hg
      ((s.restrictScalars R).rTensor H (coact n))
    rw [← LinearMap.rTensor_comp_apply, hgs, LinearMap.rTensor_id_apply,
      integralRetraction_coact, h1, one_smul] at h
    rw [Hom.comp_apply, Hom.ofRestrictScalars_apply, Hom.id_apply]
    exact (congrArg g (LinearMap.congr_fun ht n)).trans h.symm

/-- Let `H` be a Hopf algebra over `R` with a left invariant integral `φ` such that `φ 1 = 1`, and
let `A` be a commutative `R`-algebra. A surjection of `A ⊗[R] H`-comodules onto a comodule that is
projective over `A` has a right inverse which is a morphism of comodules. -/
theorem Hom.exists_rightInverse_of_surjective [Module.Projective A N]
    (hφ : φ.IsLeftInvariantIntegral) (h1 : φ 1 = 1) (g : Hom A (A ⊗[R] H) M N)
    (hg : Function.Surjective g) :
    ∃ t : Hom A (A ⊗[R] H) N M, g.comp t = Hom.id A (A ⊗[R] H) N := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g.toLinearMap .id hg
  exact g.exists_rightInverse hφ h1 hs

end TauCeti.Comodule
