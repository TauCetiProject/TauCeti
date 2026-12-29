/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Finsupp.MapRange
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis

/-!
# Exactness of the balanced tensor product

Let `A` be an algebra over a commutative ring `k`, not necessarily commutative, and let `M` be a
right `A`-module. Then `M ⊗_A -` is right exact. If `M` is projective, `M ⊗_A -` preserves exact
sequences and injections of left `A`-modules. Consequently, if a ring homomorphism `f : R →+* S`
makes `S` a projective right `R`-module, then extension of scalars `P ↦ S ⊗_R P` along `f` preserves
exact sequences and injections.

Without projectivity, extension of scalars from a Dedekind domain `R` to an `R`-algebra still
preserves the inclusion of the kernel of a map to a torsion-free module.

## Implementation notes

A basis of a free right module `M` identifies `M ⊗_A N` with the finitely supported families in
`N`, naturally in `N`. This gives the free case, and a projective module is a retract of a free
one. The modules may lie in any universes. For a flat left module `N`, the functor `- ⊗_A N`
preserves injections by `TauCeti.Module.BalancedFlat.injective_rTensor`, and for a flat right
module `M` the functor `M ⊗_A -` is exact by `TauCeti.BalancedTensorProduct.lTensor_exact_of_flat`.

## Main results

* `TauCeti.BalancedTensorProduct.lTensor_exact`: tensoring with a right module is right exact.
* `TauCeti.BalancedTensorProduct.lTensor_exact_of_projective` and
  `TauCeti.BalancedTensorProduct.lTensor_injective_of_projective`: tensoring with a projective
  right module preserves exact sequences and injections.
* `TauCeti.BalancedExtension.map_exact_of_projective` and
  `TauCeti.BalancedExtension.map_injective_of_projective`: so does extension of scalars along a
  ring homomorphism `R →+* S` for which `S` is a projective right `R`-module.
* `TauCeti.BalancedExtension.map_injective_of_exact_of_isTorsionFree`: over a Dedekind domain,
  extension of scalars preserves the injectivity of the kernel of a map to a torsion-free module.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Proposition (4.3), p. 123.
-/

public section

namespace TauCeti

open MulOpposite
open scoped TensorProduct

namespace BalancedTensorProduct

variable {k A M N N' N'' : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
  [AddCommGroup N''] [Module k N''] [Module A N''] [IsScalarTower k A N'']

omit [IsScalarTower k Aᵐᵒᵖ M] in
/-- The map `M ⊗_A g` is induced by `M ⊗[k] g` on the quotient `M ⊗_A N` of `M ⊗[k] N`. -/
theorem lTensor_comp_mkQ (g : N →ₗ[A] N') :
    lTensor k M g ∘ₗ mkQ k A = mkQ k A ∘ₗ (g.restrictScalars k).lTensor M :=
  TensorProduct.ext' fun _ _ ↦ by simp

omit [IsScalarTower k Aᵐᵒᵖ M] in
/-- **The balanced tensor product is right exact**: if `N → N' → N'' → 0` is an exact sequence of
left `A`-modules, then `M ⊗_A N → M ⊗_A N' → M ⊗_A N''` is exact. -/
theorem lTensor_exact {g : N →ₗ[A] N'} {g' : N' →ₗ[A] N''} (h : Function.Exact g g')
    (hg' : Function.Surjective g') : Function.Exact (lTensor k M g) (lTensor k M g') := by
  refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range
    (hom_ext fun m n ↦ by simp [h.apply_apply_eq_zero]) fun y hy ↦ ?_
  obtain ⟨t, rfl⟩ := mkQ_surjective k A y
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, lTensor_comp_mkQ, LinearMap.comp_apply,
    mkQ_eq_zero_iff] at hy
  -- The balancing relations of `M ⊗ N''` lift to those of `M ⊗ N'`, so that right exactness of the
  -- tensor product over `k` applies to `t` minus a relation.
  have hrel : balancedTensorRelations k A M N'' ≤
      (balancedTensorRelations k A M N').map ((g'.restrictScalars k).lTensor M) := by
    rw [balancedTensorRelations_def, Submodule.span_le]
    rintro _ ⟨a, m, n, rfl⟩
    obtain ⟨n, rfl⟩ := hg' n
    refine ⟨(op a • m) ⊗ₜ n - m ⊗ₜ (a • n), ?_, by simp⟩
    rw [SetLike.mem_coe, ← mkQ_eq_zero_iff, map_sub, mkQ_tmul, mkQ_tmul, balance, sub_self]
  obtain ⟨r, hr, hrt⟩ := hrel hy
  obtain ⟨s, hs⟩ := (_root_.lTensor_exact M (f := g.restrictScalars k)
    (g := g'.restrictScalars k) h hg' (t - r)).1 (by rw [map_sub, hrt, sub_self])
  refine ⟨mkQ k A s, ?_⟩
  rw [← LinearMap.comp_apply, lTensor_comp_mkQ, LinearMap.comp_apply, hs, map_sub,
    (mkQ_eq_zero_iff k A r).2 hr, sub_zero]

/-- `M ⊗_A -` preserves exact sequences if the right module `M` has a basis. -/
private theorem lTensor_exact_of_basis {ι : Type*} (b : Module.Basis ι Aᵐᵒᵖ M)
    {g : N →ₗ[A] N'} {g' : N' →ₗ[A] N''} (h : Function.Exact g g') :
    Function.Exact (lTensor k M g) (lTensor k M g') :=
  (Function.Exact.iff_of_ladder_linearEquiv
    (b.balancedTensorProductEquiv_comp_lTensor g).symm
    (b.balancedTensorProductEquiv_comp_lTensor g').symm).mp
    (Finsupp.exact_mapRange (map_zero g) (map_zero g') h)

variable [Module.Projective Aᵐᵒᵖ M]

/-- **Tensoring with a projective right module is exact.** If `N → N' → N''` is exact at `N'` and
`M` is a projective right `A`-module, then `M ⊗_A N → M ⊗_A N' → M ⊗_A N''` is exact at
`M ⊗_A N'`. -/
theorem lTensor_exact_of_projective {g : N →ₗ[A] N'} {g' : N' →ₗ[A] N''}
    (h : Function.Exact g g') : Function.Exact (lTensor k M g) (lTensor k M g') := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · -- `M` is a retract of a free module `F`, by `s : M → F` and `p : F → M`.
    obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective Aᵐᵒᵖ M›
    let p := Finsupp.linearCombination Aᵐᵒᵖ (id : M → M)
    have hF := lTensor_exact_of_basis (k := k) (Finsupp.basisSingleOne (ι := M) (R := Aᵐᵒᵖ)) h
    obtain ⟨z, hz⟩ := (hF (rTensor k N' s y)).mp <|
      (LinearMap.congr_fun (rTensor_comp_lTensor_comm s g') y).symm.trans (by simp [hy])
    exact ⟨rTensor k N p z, calc
      lTensor k M g (rTensor k N p z) = rTensor k N' p (lTensor k _ g z) :=
        (LinearMap.congr_fun (rTensor_comp_lTensor_comm p g) z).symm
      _ = (rTensor k N' p ∘ₗ rTensor k N' s) y := by rw [hz, LinearMap.comp_apply]
      _ = y := by rw [← rTensor_comp, hs, rTensor_id, LinearMap.id_apply]⟩
  · rintro ⟨x, rfl⟩
    have h₀ : lTensor k M (g' ∘ₗ g) = 0 := hom_ext fun m n ↦ by simp [h.apply_apply_eq_zero]
    rw [← LinearMap.comp_apply, ← lTensor_comp, h₀, LinearMap.zero_apply]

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
  [AddCommGroup P''] [Module R P''] [Module.Projective Rᵐᵒᵖ (Scalars f)]

/-- **Extension of scalars along `f : R →+* S` is exact** if `S` is a projective right
`R`-module. -/
theorem map_exact_of_projective {g : P →ₗ[R] P'} {g' : P' →ₗ[R] P''} (h : Function.Exact g g') :
    Function.Exact (map f g) (map f g') := by
  rw [map_eq_lTensor, map_eq_lTensor]
  exact BalancedTensorProduct.lTensor_exact_of_projective h

/-- Extension of scalars along `f : R →+* S` preserves injections if `S` is a projective right
`R`-module. -/
theorem map_injective_of_projective {g : P →ₗ[R] P'} (hg : Function.Injective g) :
    Function.Injective (map f g) := by
  rw [map_eq_lTensor]
  exact BalancedTensorProduct.lTensor_injective_of_projective hg

/-- Let `R` be a Dedekind domain and `S` an `R`-algebra. If `P → P' → P''` is an exact sequence of
`R`-modules with `P → P'` injective and `P''` torsion-free, then `S ⊗_R P → S ⊗_R P'` is injective:
the image of `P' → P''` is torsion-free, hence flat. -/
theorem map_injective_of_exact_of_isTorsionFree {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring S] [Algebra R S] {P P' P'' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P']
    [Module R P'] [AddCommGroup P''] [Module R P''] [Module.IsTorsionFree R P'']
    {g : P →ₗ[R] P'} {g' : P' →ₗ[R] P''} (hg : Function.Injective g) (h : Function.Exact g g') :
    Function.Injective (map (algebraMap R S) g) := by
  have hg' : Function.Injective (g.baseChange S) :=
    LinearMap.lTensor_injective_of_exact_of_flat g'.rangeRestrict g'.surjective_rangeRestrict g hg
      (fun x ↦ Subtype.ext_iff.trans (h x)) S
  refine Function.Injective.of_comp (f := tensorProductEquiv R S P') ?_
  have hc : tensorProductEquiv R S P' ∘ map (algebraMap R S) g =
      g.baseChange S ∘ tensorProductEquiv R S P := funext (tensorProductEquiv_map R S P g)
  exact hc ▸ hg'.comp (tensorProductEquiv R S P).injective

end BalancedExtension

end TauCeti
