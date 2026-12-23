/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Basic.Real.Basic

/-!
# A linear map is bijective if it does not shrink the dual lattice

Let `B` be a nondegenerate bilinear form on a real vector space `W`, `L'` a subgroup spanning `W`,
and `F : V → W` a linear map from a finite-dimensional space along which `B` pulls back to a
nondegenerate form. If every vector of `W` that pairs integrally with the image `F L` of a subgroup
`L` of `V` also pairs integrally with `L'`, then `F` is bijective: the map `b ↦ B b (F ·)` is
injective, as its kernel pairs integrally, hence trivially, with `L'`, and its composite with `F`
is the dual map of the pulled-back form.

## Main results

* `LinearMap.BilinForm.bijective_of_dualSubmodule_le`: the bijectivity of `F`.

## References

* Adapted from the private lemma `New.bijective_of_riemannPhase_eq_one` in
  `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC), stated there for Riemann phases of lattice forms.
-/

public section

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W]
  [Module ℝ W]

/-- Let `B` be a nondegenerate bilinear form on a real space `W`, `L'` a
subgroup of `W` that spans it over `ℝ`, and `F : V → W` a linear map such that the pulled-back
form `B (F ·) (F ·)` is nondegenerate. If every vector that pairs integrally (on the left) with
the image `F L` of a subgroup `L` of `V` also pairs integrally with `L'`, then `F` is bijective. -/
theorem bijective_of_dualSubmodule_le {B : BilinForm ℝ W} (hB : B.Nondegenerate)
    {L' : Submodule ℤ W} (hL' : Submodule.span ℝ (L' : Set W) = ⊤) {F : V →ₗ[ℝ] W}
    (hBF : (B.compl₁₂ F F).Nondegenerate) {L : Submodule ℤ V}
    (h : B.dualSubmodule (L.map (F.restrictScalars ℤ)) ≤ B.dualSubmodule L') :
    Function.Bijective F := by
  -- `T b = B b (F ·)`; `T ∘ F` is the dual map of the pulled-back form, and `T` is injective
  let T : W →ₗ[ℝ] V →ₗ[ℝ] ℝ := B.compl₂ F
  have hTF : Function.Bijective (T ∘ F) := by
    convert (BilinForm.toDual (B.compl₁₂ F F) hBF).bijective using 1
    ext w v
    rw [BilinForm.toDual_def]
    simp [T]
  refine .of_comp_left hTF ?_
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro b hb
  have hb' (v : V) : B b (F v) = 0 := by
    simpa [T] using LinearMap.congr_fun (LinearMap.mem_ker.1 hb) v
  -- every real multiple of `b` pairs integrally with `L'`, so `B b l = 0` on `L'`
  have hint (t : ℝ) (l : W) (hl : l ∈ L') : ∃ k : ℤ, (k : ℝ) = t * B b l := by
    have ht : t • b ∈ B.dualSubmodule (L.map (F.restrictScalars ℤ)) := by
      rintro _ ⟨v, -, rfl⟩
      simp [hb']
    obtain ⟨k, hk⟩ := Submodule.mem_one.1 (h ht l hl)
    exact ⟨k, by simpa using hk⟩
  have hzero (l : W) (hl : l ∈ L') : B b l = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hint (1 / (2 * B b l)) l hl
    have hk' : (k : ℝ) = 1 / 2 := by rw [hk]; field_simp
    have : (2 * k : ℝ) = 1 := by rw [hk']; norm_num
    exact absurd (by exact_mod_cast this : (2 * k : ℤ) = 1) (by omega)
  refine (Submodule.mem_bot ℝ).2 (hB.1 b fun x ↦ ?_)
  have hx : x ∈ Submodule.span ℝ (L' : Set W) := hL' ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact hzero y hy
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul t y _ hy => simp [hy]

end LinearMap.BilinForm
