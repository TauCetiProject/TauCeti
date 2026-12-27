/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import TauCeti.Algebra.CharZero.IntCast
import TauCeti.LinearAlgebra.BilinearForm.Dual.Integral

/-!
# A linear map is bijective if it does not enlarge the dual lattice

Let `B` be a nondegenerate bilinear form on a vector space `W` over a field `K` of characteristic
zero, `L'` a subgroup spanning `W` over `K`, and `F : V → W` a linear map from a finite-dimensional
space along which `B` pulls back to a nondegenerate form. If every vector of `W` that pairs
integrally with the image `F L` of a subgroup `L` of `V` also pairs integrally with `L'`, then `F`
is bijective: the map `b ↦ B b (F ·)` is injective, as its kernel pairs integrally, hence trivially,
with `L'`, and its composite with `F` is the dual map of the pulled-back form.

## Main results

* `LinearMap.BilinForm.Nondegenerate.bijective_of_dualSubmodule_le`: the bijectivity of `F`.

## References

* Adapted from the private lemma `New.bijective_of_riemannPhase_eq_one` in
  `src/Lib/Shimura/Uniformisation/TorusModel.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC), stated there over `ℝ` for Riemann phases of lattice forms.
-/

public section

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V W : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W]

/-- Let `B` be a nondegenerate bilinear form on a vector space `W` over a field `K` of
characteristic zero, `L'` a subgroup of `W` that spans it over `K`, and `F : V → W` a linear map
from a finite-dimensional space such that the pulled-back form `B (F ·) (F ·)` is nondegenerate.
If every vector that pairs integrally (on the left) with the image `F L` of a subgroup `L` of `V`
also pairs integrally with `L'`, then `F` is bijective. -/
theorem Nondegenerate.bijective_of_dualSubmodule_le {B : BilinForm K W} (hB : B.Nondegenerate)
    {L' : Submodule ℤ W} (hL' : Submodule.span K (L' : Set W) = ⊤) {F : V →ₗ[K] W}
    (hBF : (B.compl₁₂ F F).Nondegenerate) {L : Submodule ℤ V}
    (h : B.dualSubmodule (L.map (F.restrictScalars ℤ)) ≤ B.dualSubmodule L') :
    Function.Bijective F := by
  -- `T b = B b (F ·)`; `T ∘ F` is the dual map of the pulled-back form, and `T` is injective
  let T : W →ₗ[K] V →ₗ[K] K := B.compl₂ F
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
  -- every multiple of `b` pairs integrally with `L'`, so `B b l = 0` on `L'`
  have hint (t : K) (l : W) (hl : l ∈ L') : ∃ k : ℤ, t * B b l = k := by
    have ht : t • b ∈ B.dualSubmodule (L.map (F.restrictScalars ℤ)) := by
      rintro _ ⟨v, -, rfl⟩
      simp [hb']
    simpa using exists_apply_eq_intCast_of_mem_dualSubmodule (h ht) hl
  have hzero (l : W) (hl : l ∈ L') : B b l = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hint (1 / (2 * B b l)) l hl
    exact TauCeti.self_ne_two_mul_self_mul_intCast hne k (by rw [← hk]; field_simp)
  have hzero' : B b = 0 := LinearMap.ext_on hL' fun l hl ↦ by simpa using hzero l hl
  rw [← LinearMap.mem_ker, hB.ker_eq_bot] at hzero'
  exact hzero'

end LinearMap.BilinForm
