/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.LinearAlgebra.Finsupp.MapRange
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis

/-!
# Tensoring with a projective right module is exact

Let `A` be an algebra over a commutative ring `k`, not necessarily commutative, and let `M` be a
projective right `A`-module. Then `M ⊗_A -` preserves exact sequences and injections of left
`A`-modules. Consequently, if a ring homomorphism `f : R →+* S` makes `S` a projective right
`R`-module, then extension of scalars `P ↦ S ⊗_R P` along `f` preserves exact sequences and
injections.

## Implementation notes

A basis of a free right module `M` identifies `M ⊗_A N` with the finitely supported families in
`N`, naturally in `N`. This gives the free case, and a projective module is a retract of a free
one. The modules may lie in any universes. For a flat left module `N`, the functor `- ⊗_A N`
preserves injections by `TauCeti.Module.BalancedFlat.injective_rTensor`, which asks that all modules
lie in the universe of `A`.

## Main results

* `TauCeti.BalancedTensorProduct.lTensor_exact_of_projective` and
  `TauCeti.BalancedTensorProduct.lTensor_injective_of_projective`: tensoring with a projective
  right module preserves exact sequences and injections.
* `TauCeti.BalancedExtension.map_exact_of_projective` and
  `TauCeti.BalancedExtension.map_injective_of_projective`: so does extension of scalars along a
  ring homomorphism `R →+* S` for which `S` is a projective right `R`-module.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Proposition (4.3), p. 123.
-/

public section

namespace TauCeti

open MulOpposite

namespace BalancedTensorProduct

variable {k A M N N' N'' : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
  [AddCommGroup N''] [Module k N''] [Module A N''] [IsScalarTower k A N'']

section Basis

variable {ι : Type*} (b : Module.Basis ι Aᵐᵒᵖ M)

/-- The coordinates of `M ⊗_A N` along a right basis of `M` are natural in `N`. -/
private theorem balancedTensorProductEquiv_comp_lTensor (g : N →ₗ[A] N') :
    b.balancedTensorProductEquiv.toLinearMap ∘ₗ lTensor k M g =
      Finsupp.mapRange.linearMap (g.restrictScalars k) ∘ₗ
        b.balancedTensorProductEquiv.toLinearMap := by
  have hg (a : A) (n : N) : g.restrictScalars k (a • n) = a • g.restrictScalars k n :=
    g.map_smul a n
  rw [← b.balancedTensorProductEquiv_map _ hg]
  exact hom_ext fun _ _ ↦ by simp

include b

/-- `M ⊗_A -` preserves exact sequences if the right module `M` has a basis. -/
private theorem lTensor_exact_of_basis {g : N →ₗ[A] N'} {g' : N' →ₗ[A] N''}
    (h : Function.Exact g g') : Function.Exact (lTensor k M g) (lTensor k M g') :=
  (Function.Exact.iff_of_ladder_linearEquiv
    (balancedTensorProductEquiv_comp_lTensor b g).symm
    (balancedTensorProductEquiv_comp_lTensor b g').symm).mp
    (Finsupp.exact_mapRange (map_zero g) (map_zero g') h)

end Basis

section Retract

variable {F : Type*} [AddCommGroup F] [Module k F] [Module Aᵐᵒᵖ F] [IsScalarTower k Aᵐᵒᵖ F]
  {s : M →ₗ[Aᵐᵒᵖ] F} {p : F →ₗ[Aᵐᵒᵖ] M}

/-- If `M` is a retract of `F`, then `M ⊗_A P` is a retract of `F ⊗_A P`. -/
private theorem rTensor_rTensor_of_comp_eq_id (hps : p ∘ₗ s = .id) {P : Type*} [AddCommGroup P]
    [Module k P] [Module A P] (x : BalancedTensorProduct k A M P) :
    rTensor k P p (rTensor k P s x) = x := by
  rw [← LinearMap.comp_apply, ← rTensor_comp, hps, rTensor_id, LinearMap.id_apply]

/-- Maps of the two factors commute. -/
private theorem rTensor_lTensor_apply (f : M →ₗ[Aᵐᵒᵖ] F) (g : N →ₗ[A] N')
    (x : BalancedTensorProduct k A M N) :
    rTensor k N' f (lTensor k M g x) = lTensor k F g (rTensor k N f x) :=
  LinearMap.congr_fun (rTensor_comp_lTensor_comm f g) x

end Retract

variable [Module.Projective Aᵐᵒᵖ M]

/-- **Tensoring with a projective right module is exact.** If `N → N' → N''` is exact at `N'` and
`M` is a projective right `A`-module, then `M ⊗_A N → M ⊗_A N' → M ⊗_A N''` is exact at
`M ⊗_A N'`. -/
theorem lTensor_exact_of_projective {g : N →ₗ[A] N'} {g' : N' →ₗ[A] N''}
    (h : Function.Exact g g') : Function.Exact (lTensor k M g) (lTensor k M g') := by
  -- `M` is a retract of the free module `F`, so `M ⊗_A -` is a retract of `F ⊗_A -`.
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective Aᵐᵒᵖ M›
  have hF := lTensor_exact_of_basis (k := k) (Finsupp.basisSingleOne (ι := M) (R := Aᵐᵒᵖ)) h
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (hF (rTensor k N' s y)).mp (by rw [← rTensor_lTensor_apply, hy, map_zero])
    exact ⟨rTensor k N _ z, by
      rw [← rTensor_lTensor_apply, hz, rTensor_rTensor_of_comp_eq_id hs]⟩
  · rintro ⟨x, rfl⟩
    rw [← rTensor_rTensor_of_comp_eq_id hs (lTensor k M g' (lTensor k M g x)),
      rTensor_lTensor_apply s, rTensor_lTensor_apply s, hF.apply_apply_eq_zero, map_zero]

/-- Tensoring with a projective right module preserves injections. -/
theorem lTensor_injective_of_projective {g : N →ₗ[A] N'} (hg : Function.Injective g) :
    Function.Injective (lTensor k M g) := by
  have h : Function.Exact (0 : PUnit.{1} →ₗ[A] N) g :=
    (LinearMap.exact_zero_iff_injective PUnit.{1} g).mpr hg
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := (lTensor_exact_of_projective (k := k) (M := M) h x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

end BalancedTensorProduct

namespace BalancedExtension

variable {R S : Type*} [Ring R] [Ring S] {f : R →+* S}
  {P P' P'' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
  [AddCommGroup P''] [Module R P'']

/-- Extension of scalars acts on maps by tensoring on the left with `S`. -/
private theorem coe_map_eq_lTensor (g : P →ₗ[R] P') :
    ⇑(map f g) = BalancedTensorProduct.lTensor ℤ (Scalars f) g := by
  funext x
  induction x using induction_on with
  | tmul s p => rw [map_tmul, tmul_def, tmul_def, BalancedTensorProduct.lTensor_tmul]
  | add x y hx hy => rw [_root_.map_add, _root_.map_add, hx, hy]

variable [Module.Projective Rᵐᵒᵖ (Scalars f)]

/-- **Extension of scalars along `f : R →+* S` is exact** if `S` is a projective right
`R`-module. -/
theorem map_exact_of_projective {g : P →ₗ[R] P'} {g' : P' →ₗ[R] P''} (h : Function.Exact g g') :
    Function.Exact (map f g) (map f g') := by
  rw [coe_map_eq_lTensor, coe_map_eq_lTensor]
  exact BalancedTensorProduct.lTensor_exact_of_projective h

/-- Extension of scalars along `f : R →+* S` preserves injections if `S` is a projective right
`R`-module. -/
theorem map_injective_of_projective {g : P →ₗ[R] P'} (hg : Function.Injective g) :
    Function.Injective (map f g) := by
  rw [coe_map_eq_lTensor]
  exact BalancedTensorProduct.lTensor_injective_of_projective hg

end BalancedExtension

end TauCeti
