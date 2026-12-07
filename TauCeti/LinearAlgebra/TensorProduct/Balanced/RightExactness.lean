/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Right exactness of balanced tensor products in the right-module factor

For a possibly noncommutative algebra `A` over a commutative ring `k`, a left `A`-module `N`, and
an exact sequence `M' → M → M'' → 0` of right `A`-modules, the sequence

`M' ⊗_A N → M ⊗_A N → M'' ⊗_A N → 0`

is exact (`TauCeti.BalancedTensorProduct.rTensor_exact` and
`TauCeti.BalancedTensorProduct.rTensor_surjective`). Equivalently, tensoring a cokernel gives the
cokernel of the tensored map (`TauCeti.BalancedTensorProduct.rTensorCokernelEquiv`).

These are the balanced counterparts of Mathlib's `LinearMap.rTensor_exact` and
`LinearMap.rTensor_surjective` for tensor products over a commutative ring. They let a tensor
product with a module given by generators and relations, such as an Auslander--Reiten transpose,
be computed from the tensor products with the generators and the relations.

## References

* N. Bourbaki, *Algebra I*, Chapter II, §3.6, Proposition 5.
-/

public section

namespace TauCeti

namespace BalancedTensorProduct

open MulOpposite

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  {M' M M'' N : Type*}
  [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k Aᵐᵒᵖ M']
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  [AddCommGroup M''] [Module k M''] [Module Aᵐᵒᵖ M''] [IsScalarTower k Aᵐᵒᵖ M'']
  [AddCommGroup N] [Module k N] [Module A N]

variable (k N) in
/-- Tensoring a surjection of right modules with `N` gives a surjection. -/
theorem rTensor_surjective {g : M →ₗ[Aᵐᵒᵖ] M''} (hg : Function.Surjective g) :
    Function.Surjective (rTensor k N g) := by
  intro z
  induction z using induction_on with
  | ht m n =>
    obtain ⟨m, rfl⟩ := hg m
    exact ⟨tmul k A m n, rTensor_tmul g m n⟩
  | ha x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ x y⟩

variable (k N) in
/-- The bilinear map `([m], n) ↦ [m ⊗ n]` from `(M ⧸ range f) × N` to the cokernel of `f ⊗ N`. -/
private noncomputable def cokernelTensorBilin (f : M' →ₗ[Aᵐᵒᵖ] M) :
    (M ⧸ LinearMap.range f) →ₗ[k] N →ₗ[k]
      BalancedTensorProduct k A M N ⧸ LinearMap.range (rTensor k N f) :=
  (((LinearMap.range f).restrictScalars k).liftQ
      ((mk k A).compr₂ (LinearMap.range (rTensor k N f)).mkQ) fun x hx ↦ by
        obtain ⟨m', rfl⟩ := (Submodule.restrictScalars_mem k _ x).1 hx
        ext n
        simpa [mk_apply] using ⟨tmul k A m' n, rTensor_tmul f m' n⟩) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (LinearMap.range f)).symm.toLinearMap

private theorem cokernelTensorBilin_mk (f : M' →ₗ[Aᵐᵒᵖ] M) (m : M) (n : N) :
    cokernelTensorBilin k N f (Submodule.Quotient.mk m) n =
      Submodule.Quotient.mk (tmul k A m n) := by
  simp [cokernelTensorBilin, Submodule.Quotient.restrictScalarsEquiv_symm_mk, mk_apply]

variable (k N) in
/-- The map from `(M ⧸ range f) ⊗_A N` to the cokernel of `f ⊗ N`, sending `[m] ⊗ n` to the class
of `m ⊗ n`. It is the inverse of `TauCeti.BalancedTensorProduct.rTensorCokernelEquiv`. -/
private noncomputable def cokernelTensorToQuotient (f : M' →ₗ[Aᵐᵒᵖ] M) :
    BalancedTensorProduct k A (M ⧸ LinearMap.range f) N →ₗ[k]
      BalancedTensorProduct k A M N ⧸ LinearMap.range (rTensor k N f) :=
  lift (cokernelTensorBilin k N f) fun a m n ↦ by
    induction m using Submodule.Quotient.induction_on with
    | H m =>
      rw [← Submodule.Quotient.mk_smul, cokernelTensorBilin_mk, cokernelTensorBilin_mk, balance]

private theorem cokernelTensorToQuotient_tmul (f : M' →ₗ[Aᵐᵒᵖ] M) (m : M) (n : N) :
    cokernelTensorToQuotient k N f (tmul k A (Submodule.Quotient.mk m) n) =
      Submodule.Quotient.mk (tmul k A m n) := by
  rw [cokernelTensorToQuotient, lift_tmul, cokernelTensorBilin_mk]

variable (k N) in
/-- **Tensoring a cokernel.** For an equivariant map `f : M' → M` of right `A`-modules,
`(M ⧸ range f) ⊗_A N` is the cokernel of `f ⊗ N : M' ⊗_A N → M ⊗_A N`; the equivalence sends
the class of `m ⊗ n` to `[m] ⊗ n`. -/
noncomputable def rTensorCokernelEquiv (f : M' →ₗ[Aᵐᵒᵖ] M) :
    (BalancedTensorProduct k A M N ⧸ LinearMap.range (rTensor k N f)) ≃ₗ[k]
      BalancedTensorProduct k A (M ⧸ LinearMap.range f) N :=
  LinearEquiv.ofLinearMap
    ((LinearMap.range (rTensor k N f)).liftQ (rTensor k N (LinearMap.range f).mkQ) (by
      rw [LinearMap.range_le_ker_iff]
      refine hom_ext fun m' n ↦ ?_
      simp [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self f m')]))
    (cokernelTensorToQuotient k N f)
    (hom_ext fun m n ↦ by
      induction m using Submodule.Quotient.induction_on with
      | H m => simp [cokernelTensorToQuotient_tmul])
    (Submodule.linearMap_qext _ (hom_ext fun m n ↦ by simp [cokernelTensorToQuotient_tmul]))

@[simp]
theorem rTensorCokernelEquiv_mk_tmul (f : M' →ₗ[Aᵐᵒᵖ] M) (m : M) (n : N) :
    rTensorCokernelEquiv k N f (Submodule.Quotient.mk (tmul k A m n)) =
      tmul k A (Submodule.Quotient.mk m) n := by
  simp [rTensorCokernelEquiv]

@[simp]
theorem rTensorCokernelEquiv_symm_tmul_mk (f : M' →ₗ[Aᵐᵒᵖ] M) (m : M) (n : N) :
    (rTensorCokernelEquiv k N f).symm (tmul k A (Submodule.Quotient.mk m) n) =
      Submodule.Quotient.mk (tmul k A m n) := by
  simp [rTensorCokernelEquiv, cokernelTensorToQuotient_tmul]

variable (k N) in
/-- **Right exactness of the balanced tensor product.** Tensoring an exact sequence
`M' → M → M''` of right `A`-modules whose second map is surjective with a left module `N` gives an
exact sequence `M' ⊗_A N → M ⊗_A N → M'' ⊗_A N`. -/
theorem rTensor_exact {f : M' →ₗ[Aᵐᵒᵖ] M} {g : M →ₗ[Aᵐᵒᵖ] M''} (hfg : Function.Exact f g)
    (hg : Function.Surjective g) : Function.Exact (rTensor k N f) (rTensor k N g) := by
  refine LinearMap.exact_iff.2 (le_antisymm (fun z hz ↦ ?_) ?_)
  · -- Through the cokernel of `f`, which `g` identifies with `M''`, the map `g ⊗ N` becomes the
    -- equivalence `rTensorCokernelEquiv`, so its kernel is the range of `f ⊗ N`.
    let e : (M ⧸ LinearMap.range f) ≃ₗ[Aᵐᵒᵖ] M'' :=
      (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.1 hfg).symm).trans
        (LinearMap.quotKerEquivOfSurjective g hg)
    have he (m : M) : e (Submodule.Quotient.mk m) = g m := (rfl)
    have hcomp : rTensor k N g =
        (rTensor k N e.toLinearMap).comp ((rTensorCokernelEquiv k N f).toLinearMap.comp
          (LinearMap.range (rTensor k N f)).mkQ) :=
      hom_ext fun m n ↦ by simp [he]
    have hinj : Function.Injective (rTensor k N e.toLinearMap) := by
      have hleft : (rTensor k N e.symm.toLinearMap).comp (rTensor k N e.toLinearMap) =
          LinearMap.id :=
        hom_ext fun m n ↦ by simp
      exact LinearMap.injective_of_comp_eq_id _ _ hleft
    rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply, LinearMap.comp_apply,
      ← map_zero (rTensor k N e.toLinearMap)] at hz
    have hz := (rTensorCokernelEquiv k N f).injective
      ((hinj hz).trans (map_zero _).symm)
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  · rw [LinearMap.range_le_ker_iff]
    refine hom_ext fun m' n ↦ ?_
    simp [hfg.apply_apply_eq_zero]

end BalancedTensorProduct

end TauCeti
