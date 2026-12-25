/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.KoszulFiltration
public import TauCeti.LinearAlgebra.ExteriorPower.ExtensionFiltration
import TauCeti.Algebra.DirectSum.Internal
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

* `TauCeti.ExteriorAlgebra.mem_koszulFiltration_iff`: `x ∈ K^p` if and only if the degree-`n`
  component of `x` lies in `N.exteriorPowerFiltration n p` for every `n`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_inf_exteriorPower_eq_map`:
  `K^p ⊓ ⋀[R]^n M` is the image of `N.exteriorPowerFiltration n p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_inf_exteriorPower_eq_bot`: `K^p ⊓ ⋀[R]^n M = ⊥` for
  `n < p`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_eq_iSup_inf_exteriorPower`: `K^p` is the sum of its
  degree pieces.
* `TauCeti.ExteriorAlgebra.koszulFiltration_le_iSup_exteriorPower`: `K^p ≤ ⨆ n ≥ p, ⋀[R]^n M`.
* `TauCeti.ExteriorAlgebra.koszulFiltration_ker_one`: for surjective `f`, the step `K^1` of `ker f`
  is the kernel of `ExteriorAlgebra.map f`.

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

/-- Every step of the Koszul filtration is homogeneous for the exterior-power grading. -/
theorem isHomogeneous_koszulFiltration (N : Submodule R M) (p : ℕ) :
    DirectSum.SetLike.IsHomogeneous (fun k ↦ ⋀[R]^k M) (koszulFiltration N p) := by
  intro n x hx
  have hmem : homogeneousProj (fun k ↦ ⋀[R]^k M) n x ∈ N.exteriorPowerFiltration n p :=
    homogeneousProj_mem_exteriorPowerFiltration hx n
  have hcoe := ((koszulFiltration_inf_exteriorPower_eq_map N n p).ge
    (Submodule.mem_map_of_mem hmem)).1
  simpa only [homogeneousProj_apply, Submodule.subtype_apply, SetLike.mem_coe] using hcoe

/-- **Membership by exterior degree.** An element lies in `koszulFiltration N p` if and only if its
degree-`n` component lies in the extension filtration step `N.exteriorPowerFiltration n p` for
every `n`. -/
theorem mem_koszulFiltration_iff {N : Submodule R M} {p : ℕ} {x : _root_.ExteriorAlgebra R M} :
    x ∈ koszulFiltration N p ↔
      ∀ n, homogeneousProj (fun k ↦ ⋀[R]^k M) n x ∈ N.exteriorPowerFiltration n p := by
  refine ⟨homogeneousProj_mem_exteriorPowerFiltration, fun h ↦
    (DirectSum.AddSubmonoidClass.IsHomogeneous.mem_iff (fun k ↦ ⋀[R]^k M) _
      (isHomogeneous_koszulFiltration N p)).mpr fun n ↦ ?_⟩
  have hcoe := ((koszulFiltration_inf_exteriorPower_eq_map N n p).ge
    (Submodule.mem_map_of_mem (h n))).1
  simpa only [homogeneousProj_apply, Submodule.subtype_apply, SetLike.mem_coe] using hcoe

/-- The Koszul filtration `K^p` has trivial intersection with exterior powers of degree `< p`. -/
@[simp]
theorem koszulFiltration_inf_exteriorPower_eq_bot (N : Submodule R M) {p n : ℕ} (h : n < p) :
    koszulFiltration N p ⊓ ⋀[R]^n M = ⊥ := by
  rw [koszulFiltration_inf_exteriorPower_eq_map, N.exteriorPowerFiltration_eq_bot_of_lt h,
    Submodule.map_bot]

/-- The Koszul filtration splits by exterior degree: `K^p = ⨆ n, K^p ⊓ ⋀[R]^n M`. -/
theorem koszulFiltration_eq_iSup_inf_exteriorPower (N : Submodule R M) (p : ℕ) :
    koszulFiltration N p = ⨆ n : ℕ, koszulFiltration N p ⊓ ⋀[R]^n M := by
  refine (DirectSum.IsInternal.iSup_inf_eq_of_component_mem
    (DirectSum.Decomposition.isInternal (fun k ↦ ⋀[R]^k M))
    (koszulFiltration N p) fun x hx n ↦ ?_).symm
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun k ↦ ⋀[R]^k M))
    (DirectSum.Decomposition.isInternal (fun k ↦ ⋀[R]^k M))
  have hcomp : e.symm x = DirectSum.decompose (fun k ↦ ⋀[R]^k M) x := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (DirectSum.Decomposition.left_inv (ℳ := fun k ↦ ⋀[R]^k M) x).symm
  rw [hcomp]
  exact isHomogeneous_koszulFiltration N p n hx

/-- Every element of `koszulFiltration N p` lies in the span of exterior powers of degree `≥ p`. -/
theorem koszulFiltration_le_iSup_exteriorPower (N : Submodule R M) (p : ℕ) :
    koszulFiltration N p ≤ ⨆ (n : ℕ) (_ : p ≤ n), ⋀[R]^n M := by
  rw [koszulFiltration_eq_iSup_inf_exteriorPower]
  refine iSup_le fun n ↦ ?_
  obtain h | h := lt_or_ge n p
  · rw [koszulFiltration_inf_exteriorPower_eq_bot N h]
    exact bot_le
  · exact inf_le_right.trans (le_iSup₂ (f := fun (n : ℕ) (_ : p ≤ n) ↦ ⋀[R]^n M) n h)

/-- **The first step of the Koszul filtration as a kernel.** For a surjective linear map `f`, the
step `K^1` of the Koszul filtration of `ker f` is the kernel of `ExteriorAlgebra.map f`. -/
theorem koszulFiltration_ker_one {P : Type*} [AddCommGroup P] [Module R P] {f : M →ₗ[R] P}
    (hf : Function.Surjective f) :
    koszulFiltration (LinearMap.ker f) 1 =
      LinearMap.ker (_root_.ExteriorAlgebra.map f).toLinearMap := by
  refine le_antisymm (fun x hx ↦ map_eq_zero_of_mem_koszulFiltration_one le_rfl hx) fun x hx ↦ ?_
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hx
  refine mem_koszulFiltration_iff.mpr fun n ↦ ?_
  rw [← exteriorPower.ker_map_of_surjective hf, LinearMap.mem_ker]
  refine Subtype.ext ?_
  rw [exteriorPower.coe_map, homogeneousProj_apply,
    _root_.TauCeti.DirectSum.map_decompose_restrict (fun k ↦ ⋀[R]^k P) (fun k ↦ ⋀[R]^k M)
      (_root_.ExteriorAlgebra.map f) (fun _ _ h ↦ f.exteriorAlgebra_map_mem_exteriorPower h)
      n x, hx, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]

end TauCeti.ExteriorAlgebra
