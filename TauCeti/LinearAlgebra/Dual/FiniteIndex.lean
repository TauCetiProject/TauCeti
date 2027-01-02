/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.Rat
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.GroupTheory.Index.Inverse
import TauCeti.LinearAlgebra.Dual.Basic

/-!
# Integer duals and rational characters along finite-index maps

Every element has a multiple in a finite-index submodule, so an integer-valued linear functional
is determined by its restriction to that submodule. So the transpose of a linear map whose image has
finite index is injective (`LinearMap.dualMap_injective_of_finiteIndex`).

More generally, an injective additive homomorphism with finite-index image induces a linear
equivalence on characters valued in a rational vector space carrying an independent semiring action.
The forward map extends a character by dividing its evaluation on the index multiple by the index,
using `AddMonoidHom.indexInverse`; the inverse restricts the character along the embedding. No
freeness or finite-rank hypothesis on the additive groups is needed. For linear maps this says that
restriction along the embedding is bijective (`LinearMap.lcomp_bijective_of_finiteIndex`).

The rational character extension is adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/LinearAlgebra/Dual/FiniteIndex.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

namespace Submodule

/-- Restricting integer-valued linear functionals to a finite-index submodule is injective. -/
theorem dualRestrict_injective_of_finiteIndex {N : Type*} [AddCommGroup N]
    (P : Submodule ℤ N) [P.toAddSubgroup.FiniteIndex] : Function.Injective P.dualRestrict := by
  apply P.dualRestrict_injective_of_forall_exists_smul_mem
  intro x
  refine ⟨(P.toAddSubgroup.index : ℤ), ?_, ?_⟩
  · exact mul_right_injective₀ (Int.natCast_ne_zero.mpr AddSubgroup.index_ne_zero)
  · rw [natCast_zsmul]
    exact P.toAddSubgroup.nsmul_index_mem x

end Submodule

/-- **Precomposition with a map whose image has finite index is injective on integer-valued linear
functionals.** The map need not be injective. -/
theorem LinearMap.dualMap_injective_of_finiteIndex {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) [f.range.toAddSubgroup.FiniteIndex] : Function.Injective f.dualMap :=
  fun v w h ↦ f.range.dualRestrict_injective_of_finiteIndex <| LinearMap.ext <| by
    rintro ⟨_, x, rfl⟩
    exact LinearMap.congr_fun h x

noncomputable section

namespace AddMonoidHom

section RationalDual

variable {M N R : Type*} [AddGroup M] [AddCommGroup N] [AddCommMonoid R] [Module ℚ R]

/-- Extend rational-module-valued characters through an injective additive map with finite-index
image. Its inverse is precomposition with the embedding. -/
def rationalDualExtendEquiv (S : Type*) [Semiring S] [Module S R]
    (f : M →+ N) (hf : Function.Injective f) [f.range.FiniteIndex] :
    (M →+ R) ≃ₗ[S] (N →+ R) := by
  have hc : (f.range.index : ℚ) ≠ 0 := by exact_mod_cast f.range.index_ne_zero
  exact LinearEquiv.symm
    { toFun := fun a ↦ a.comp f
      invFun := fun m ↦ (f.range.index : ℚ)⁻¹ • m.comp (f.indexInverse hf)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun a ↦ by
        ext y
        rw [smul_apply, comp_apply, comp_apply, apply_indexInverse, map_nsmul,
          ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hc]
      right_inv := fun m ↦ by
        ext x
        rw [comp_apply, smul_apply, comp_apply, indexInverse_apply_apply, map_nsmul,
          ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hc] }

variable {S : Type*} [Semiring S] [Module S R]

/-- The extension is evaluation on the index inverse divided by the index. -/
theorem rationalDualExtendEquiv_apply (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) :
    f.rationalDualExtendEquiv S hf m = (f.range.index : ℚ)⁻¹ • m.comp (f.indexInverse hf) := (rfl)

/-- The inverse of rational character extension is restriction. -/
@[simp]
theorem rationalDualExtendEquiv_symm_apply (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : N →+ R) :
    (f.rationalDualExtendEquiv S hf).symm m = m.comp f := (rfl)

/-- Restricting the extension along the embedding recovers the original character. -/
@[simp]
theorem comp_rationalDualExtendEquiv_apply (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) :
    (f.rationalDualExtendEquiv S hf m).comp f = m := by
  rw [← rationalDualExtendEquiv_symm_apply (S := S) f hf, LinearEquiv.symm_apply_apply]

/-- Restricting the extended character recovers the original character. -/
@[simp]
theorem rationalDualExtendEquiv_apply_apply_self (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) (x : M) :
    f.rationalDualExtendEquiv S hf m (f x) = m x := by
  exact DFunLike.congr_fun (f.comp_rationalDualExtendEquiv_apply (S := S) hf m) x

/-- An extension is characterized by its restriction to the source. -/
theorem rationalDualExtendEquiv_eq_iff (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) (a : N →+ R) :
    f.rationalDualExtendEquiv S hf m = a ↔ a.comp f = m := by
  rw [← rationalDualExtendEquiv_symm_apply (R := R) (S := S) f hf]
  exact (LinearEquiv.eq_symm_apply _).symm.trans eq_comm

/-- Extending the restriction of a character recovers the character. -/
@[simp]
theorem rationalDualExtendEquiv_comp (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (a : N →+ R) :
    f.rationalDualExtendEquiv S hf (a.comp f) = a :=
  (f.rationalDualExtendEquiv_eq_iff hf _ _).mpr rfl

/-- Evaluate an extended character by dividing any nonzero natural multiple that lies in the
image of the embedding. -/
theorem rationalDualExtendEquiv_apply_apply_of_map_eq_nsmul (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) {x : M} {y : N} {k : ℕ}
    (hk : k ≠ 0) (h : f x = k • y) :
    f.rationalDualExtendEquiv S hf m y = (k : ℚ)⁻¹ • m x := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have he : (k : ℚ) • f.rationalDualExtendEquiv S hf m y = m x := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← h, rationalDualExtendEquiv_apply_apply_self]
  simpa only [inv_smul_smul₀ hk'] using congrArg (fun r : R ↦ (k : ℚ)⁻¹ • r) he

/-- If a target character restricts to a nonzero rational multiple of a source character,
dividing by that scalar gives the unique extension. -/
theorem rationalDualExtendEquiv_eq_inv_smul (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] {m : M →+ R} {m' : N →+ R} {q : ℚ} (hq : q ≠ 0)
    (h : m'.comp f = q • m) : f.rationalDualExtendEquiv S hf m = q⁻¹ • m' := by
  rw [rationalDualExtendEquiv_eq_iff, smul_comp, h, inv_smul_smul₀ hq]

end RationalDual

end AddMonoidHom

/-- **Restriction along an injective map with image of finite index is bijective on linear maps to a
rational vector space.** This is the linear form of `AddMonoidHom.rationalDualExtendEquiv`. -/
theorem LinearMap.lcomp_bijective_of_finiteIndex {M N R : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup R] [Module ℚ R] (S : Type*) [Semiring S] [Module S R] {f : M →ₗ[ℤ] N}
    (hf : Function.Injective f) [f.range.toAddSubgroup.FiniteIndex] :
    Function.Bijective (f.lcomp S R) := by
  have : f.toAddMonoidHom.range.FiniteIndex := by
    simpa only [LinearMap.range_toAddSubgroup] using ‹f.range.toAddSubgroup.FiniteIndex›
  have hf' : Function.Injective f.toAddMonoidHom := hf
  let e := f.toAddMonoidHom.rationalDualExtendEquiv (R := R) S hf'
  have he (v : N →ₗ[ℤ] R) : e.symm v.toAddMonoidHom = (f.lcomp S R v).toAddMonoidHom := by
    rw [AddMonoidHom.rationalDualExtendEquiv_symm_apply]
    ext
    simp
  refine ⟨fun v w h ↦ LinearMap.toAddMonoidHom_injective <| e.symm.injective <| by rw [he, he, h],
    fun v ↦ ⟨(e v.toAddMonoidHom).toIntLinearMap, LinearMap.toAddMonoidHom_injective ?_⟩⟩
  rw [← he]
  exact e.symm_apply_apply _
