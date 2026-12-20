/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.Rat
public import TauCeti.GroupTheory.Index.Inverse
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Integer duals and rational characters along finite-index maps

Every element has a multiple in a finite-index submodule, so an integer-valued linear functional
is determined by its restriction to that submodule.

More generally, an injective additive homomorphism with finite-index image induces a linear
equivalence on characters valued in a rational vector space carrying an independent semiring action.
The forward map extends a character by dividing its evaluation on the index multiple by the index,
using `AddMonoidHom.indexInverse`; the inverse restricts the character along the embedding. No
freeness or finite-rank hypothesis on the additive groups is needed.

The rational character extension is adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/LinearAlgebra/Dual/FiniteIndex.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* M. Gross and B. Siebert, *From real affine geometry to complex geometry*,
  Ann. of Math. 174 (2011), arXiv:0712.2387v2.
* M. Gross, R. Pandharipande, and B. Siebert, *The tropical vertex*,
  Duke Math. J. 153 (2010), arXiv:0902.0779.
* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(ii), arXiv:1503.06183v5.
-/

public section

namespace Submodule

/-- Restricting integer-valued linear functionals to a finite-index submodule is injective. -/
theorem dualRestrict_injective_of_finiteIndex {N : Type*} [AddCommGroup N]
    (P : Submodule ℤ N) [P.toAddSubgroup.FiniteIndex] : Function.Injective P.dualRestrict := by
  intro φ ψ h
  ext n
  apply nsmul_right_injective (M := ℤ) (n := P.toAddSubgroup.index) AddSubgroup.index_ne_zero
  have heq := LinearMap.congr_fun h ⟨_, P.toAddSubgroup.nsmul_index_mem n⟩
  simpa only [dualRestrict_apply, map_nsmul] using heq

/-- The additive range of a submodule inclusion is its additive subgroup. -/
@[simp] theorem range_subtype_toAddMonoidHom {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] (p : Submodule R A) :
    p.subtype.toAddMonoidHom.range = p.toAddSubgroup :=
  AddSubgroup.range_subtype p.toAddSubgroup

/-- A finite-index submodule inclusion has finite-index additive range. -/
instance {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] (p : Submodule R A) [p.toAddSubgroup.FiniteIndex] :
    p.subtype.toAddMonoidHom.range.FiniteIndex := by
  rw [range_subtype_toAddMonoidHom]
  infer_instance

end Submodule

noncomputable section

namespace AddMonoidHom

section RationalDual

variable {M N R S : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommMonoid R]
  [Module ℚ R] [Semiring S] [Module S R]

/-- Extend rational-module-valued characters through an injective additive map with finite-index
image. Its inverse is precomposition with the embedding. -/
def rationalDualEquiv (f : M →+ N) (hf : Function.Injective f) [f.range.FiniteIndex] :
    (M →+ R) ≃ₗ[S] (N →+ R) := by
  have hc : (f.range.index : ℚ) ≠ 0 := by exact_mod_cast f.range.index_ne_zero
  exact LinearEquiv.symm
    { toFun := fun a ↦ a.comp f
      invFun := fun m ↦ (f.range.index : ℚ)⁻¹ • m.comp (f.indexInverse hf)
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun a ↦ by
        ext y
        rw [smul_apply, comp_apply, comp_apply, map_indexInverse, map_nsmul,
          ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hc]
      right_inv := fun m ↦ by
        ext x
        rw [comp_apply, smul_apply, comp_apply, indexInverse_map, map_nsmul,
          ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hc] }

/-- The extension is evaluation on the index inverse divided by the index. -/
theorem rationalDualEquiv_apply (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) :
    f.rationalDualEquiv (S := S) hf m = (f.range.index : ℚ)⁻¹ • m.comp (f.indexInverse hf) := (rfl)

/-- Evaluate an extended character on a vector via the index inverse. -/
theorem rationalDualEquiv_apply_apply (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) (y : N) :
    f.rationalDualEquiv (S := S) hf m y = (f.range.index : ℚ)⁻¹ • m (f.indexInverse hf y) :=
  (rfl)

/-- The inverse of rational character extension is restriction. -/
@[simp]
theorem rationalDualEquiv_symm_apply (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : N →+ R) :
    (f.rationalDualEquiv (S := S) hf).symm m = m.comp f := (rfl)

/-- Restricting the extended character recovers the original character. -/
@[simp]
theorem rationalDualEquiv_apply_map (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) (x : M) :
    f.rationalDualEquiv (S := S) hf m (f x) = m x := by
  have h := (f.rationalDualEquiv (S := S) hf).symm_apply_apply m
  rw [rationalDualEquiv_symm_apply] at h
  exact congrArg (fun a : M →+ R ↦ a x) h

/-- An extension is characterized by its restriction to the source. -/
theorem rationalDualEquiv_eq_iff (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) (a : N →+ R) :
    f.rationalDualEquiv (S := S) hf m = a ↔ a.comp f = m := by
  rw [← rationalDualEquiv_symm_apply (R := R) (S := S) f hf]
  exact (LinearEquiv.eq_symm_apply _).symm.trans eq_comm

/-- Evaluate an extended character by dividing any nonzero integral multiple that lies in the
image of the embedding. -/
theorem rationalDualEquiv_apply_of_map_eq_nsmul (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] (m : M →+ R) {x : M} {y : N} {k : ℕ}
    (hk : k ≠ 0) (h : f x = k • y) :
    f.rationalDualEquiv (S := S) hf m y = (k : ℚ)⁻¹ • m x := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have he : (k : ℚ) • f.rationalDualEquiv (S := S) hf m y = m x := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← h, rationalDualEquiv_apply_map]
  simpa only [inv_smul_smul₀ hk'] using congrArg (fun r : R ↦ (k : ℚ)⁻¹ • r) he

end RationalDual

section IntCast

variable {M N R : Type*} [AddCommGroup M] [AddCommGroup N] [Ring R] [Module ℚ R]

/-- The extension of an integral character `m` is `q⁻¹` times any integral character `m'` of the
target with `m' ∘ f = q • m`. -/
theorem rationalDualEquiv_intCast_comp (f : M →+ N) (hf : Function.Injective f)
    [f.range.FiniteIndex] {m : M →+ ℤ} {m' : N →+ ℤ} {q : ℚ} (hq : q ≠ 0)
    (h : ∀ x, (m' (f x) : ℚ) = q * m x) :
    f.rationalDualEquiv (S := R) hf ((Int.castAddHom R).comp m) =
      q⁻¹ • (Int.castAddHom R).comp m' := by
  rw [rationalDualEquiv_eq_iff]
  ext x
  simp only [comp_apply, smul_apply, Int.coe_castAddHom]
  have hcast (z : ℤ) : (z : R) = (z : ℚ) • (1 : R) := by
    rw [Int.cast_smul_eq_zsmul ℚ, zsmul_one]
  rw [hcast, hcast (m x), h x, ← smul_assoc, smul_eq_mul, inv_mul_cancel_left₀ hq]

end IntCast

end AddMonoidHom
