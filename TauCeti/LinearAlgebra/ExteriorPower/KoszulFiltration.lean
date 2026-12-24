/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.KoszulFiltration
public import TauCeti.LinearAlgebra.ExteriorPower.ExtensionFiltration
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The Koszul filtration by exterior degree

For a submodule `N` of an `R`-module `M`, the Koszul filtration
`K^p = TauCeti.ExteriorAlgebra.koszulFiltration N p` of the exterior algebra is compatible with the
grading by exterior degree. Its degree-`n` piece `K^p ⊓ ⋀[R]^n M` is the extension filtration
`N.exteriorPowerFiltration n p`, spanned by the wedges of `n` vectors at least `p` of which lie in
`N`. So the results on graded pieces and kernels proved for the extension filtration apply to the
Koszul filtration.

## Main results

* `TauCeti.ExteriorAlgebra.koszulFiltration_inf_exteriorPower_eq_map`:
  `K^p ⊓ ⋀[R]^n M` is the image of `N.exteriorPowerFiltration n p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_inf_exteriorPower_eq_bot`: `K^p ⊓ ⋀[R]^n M = ⊥` for
  `n < p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_eq_iSup_inf_exteriorPower`: `K^p` is the sum of its
  degree pieces.
* `TauCeti.ExteriorAlgebra.koszulFiltration_le_iSup_exteriorPower`: `K^p ≤ ⨆ n ≥ p, ⋀[R]^n M`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213, §2.
-/

public section

namespace TauCeti.ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The degree-`n` component of an element of `koszulFiltration N p` lies in the `p`-th step of the
extension filtration on `⋀[R]^n M`. -/
theorem homogeneousProj_mem_exteriorPowerFiltration {N : Submodule R M} {p : ℕ}
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ koszulFiltration N p) (n : ℕ) :
    homogeneousProj (fun k ↦ ⋀[R]^k M) n x ∈ N.exteriorPowerFiltration n p := by
  induction p generalizing x n with
  | zero => simp
  | succ p ih =>
    refine (koszulFiltration_succ_le_comap_iff (homogeneousProj (fun k ↦ ⋀[R]^k M) n)).mpr
      (fun v hv b hb ↦ ?_) hx
    cases n with
    | zero =>
      have h : homogeneousProj (fun k ↦ ⋀[R]^k M) 0 (_root_.ExteriorAlgebra.ι R v * b) = 0 :=
        Subtype.ext <| by
          rw [homogeneousProj_apply, DirectSum.coe_decompose_mul_of_left_mem_of_not_le
            (fun k ↦ ⋀[R]^k M) (ι_mem_exteriorPower_one v) (by omega), Submodule.coe_zero]
      rw [h]
      exact Submodule.zero_mem _
    | succ n =>
      -- `v`, viewed in `⋀¹ M`, lies in the first step of the extension filtration.
      have hv1 : (_root_.exteriorPower.oneEquiv R M).symm v ∈ N.exteriorPowerFiltration 1 1 := by
        rw [_root_.exteriorPower.oneEquiv_symm_apply]
        exact Submodule.ιMulti_mem_exteriorPowerFiltration (s := Finset.univ) (by simp)
          fun _ _ ↦ hv
      rw [Nat.add_comm p 1]
      refine Submodule.mem_exteriorPowerFiltration_of_coe_eq_mul hv1 (ih hb n) ?_
      rw [homogeneousProj_apply, homogeneousProj_apply,
        DirectSum.coe_decompose_mul_of_left_mem_of_le (fun k ↦ ⋀[R]^k M)
          (ι_mem_exteriorPower_one v) (Nat.le_add_left 1 n), Nat.add_sub_cancel,
        ← _root_.exteriorPower.ι_oneEquiv, LinearEquiv.apply_symm_apply]

/-- **The degree pieces of the Koszul filtration.** The intersection of `koszulFiltration N p` with
`⋀[R]^n M` is the extension filtration step `N.exteriorPowerFiltration n p`, viewed in the
exterior algebra. -/
theorem koszulFiltration_inf_exteriorPower_eq_map (N : Submodule R M) (n p : ℕ) :
    koszulFiltration N p ⊓ ⋀[R]^n M =
      (N.exteriorPowerFiltration n p).map (⋀[R]^n M).subtype := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨hxK, hxn⟩
    refine ⟨_, homogeneousProj_mem_exteriorPowerFiltration hxK n, ?_⟩
    rw [homogeneousProj_apply_of_mem (fun k ↦ ⋀[R]^k M) hxn, Submodule.subtype_apply]
  · rw [Submodule.map_le_iff_le_comap, Submodule.exteriorPowerFiltration_le_iff]
    intro v s hs hv
    rw [Submodule.mem_comap, Submodule.subtype_apply, _root_.exteriorPower.ιMulti_apply_coe]
    exact ⟨ιMulti_mem_koszulFiltration hs hv, (_root_.exteriorPower.ιMulti R n v).property⟩

/-- The Koszul filtration `K^p` has trivial intersection with exterior powers of degree `< p`. -/
@[simp]
theorem koszulFiltration_inf_exteriorPower_eq_bot (N : Submodule R M) {p n : ℕ} (h : n < p) :
    koszulFiltration N p ⊓ ⋀[R]^n M = ⊥ := by
  rw [koszulFiltration_inf_exteriorPower_eq_map, N.exteriorPowerFiltration_eq_bot_of_lt h,
    Submodule.map_bot]

/-- The Koszul filtration splits by exterior degree: `K^p = ⨆ n, K^p ⊓ ⋀[R]^n M`. -/
theorem koszulFiltration_eq_iSup_inf_exteriorPower (N : Submodule R M) (p : ℕ) :
    koszulFiltration N p = ⨆ n : ℕ, koszulFiltration N p ⊓ ⋀[R]^n M := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
  rw [← DirectSum.sum_support_decompose (fun n ↦ ⋀[R]^n M) x]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ?_
  rw [koszulFiltration_inf_exteriorPower_eq_map, ← homogeneousProj_apply]
  exact ⟨_, homogeneousProj_mem_exteriorPowerFiltration hx n, rfl⟩

/-- Every element of `koszulFiltration N p` lies in the span of exterior powers of degree `≥ p`. -/
theorem koszulFiltration_le_iSup_exteriorPower (N : Submodule R M) (p : ℕ) :
    koszulFiltration N p ≤ ⨆ (n : ℕ) (_ : p ≤ n), ⋀[R]^n M := by
  rw [koszulFiltration_eq_iSup_inf_exteriorPower]
  refine iSup_le fun n ↦ ?_
  obtain h | h := lt_or_ge n p
  · rw [koszulFiltration_inf_exteriorPower_eq_bot N h]
    exact bot_le
  · exact inf_le_right.trans (le_iSup₂ (f := fun (n : ℕ) (_ : p ≤ n) ↦ ⋀[R]^n M) n h)

end TauCeti.ExteriorAlgebra
