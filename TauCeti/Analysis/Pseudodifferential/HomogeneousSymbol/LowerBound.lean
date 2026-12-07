/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol

/-!
# Uniform lower bounds for positive homogeneous symbols

Let `a` be a homogeneous symbol of degree `m` on a finite-dimensional frequency space and `L` a
real-linear functional on its values, such as the real part of a matrix entry. If `L (a (x, ξ))` is
positive at every position `x` of a compact set `K` and every nonzero frequency `ξ`, then it is
bounded below by `μ ‖ξ‖ ^ m` for some `μ > 0`, uniformly for `x` in a neighbourhood of `K`
(`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_of_pos`). By homogeneity it suffices to bound it
on the unit sphere of frequencies, where it is continuous and positive over `K`, hence at least
some `μ > 0` near `K` by compactness of the sphere (the tube lemma).

This is how a principal symbol which is positive definite at the points of a compact set becomes
uniformly elliptic on a neighbourhood of it, as the local parametrices of operators of Laplace type
with a spectral parameter require.
-/

public section

open Set Metric

namespace TauCeti.HomogeneousSymbol

variable {X E V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- **A uniform lower bound for a positive homogeneous symbol near a compact set.** Let `a` be a
homogeneous symbol of degree `m` on a proper (for instance finite-dimensional) frequency space and
`L` a real-linear functional on its values. If `L (a (x, ξ)) > 0` at every position `x` of a
compact set `K` and every nonzero frequency `ξ`, there are an open set `U ⊇ K` and `μ > 0` such
that `μ ‖ξ‖ ^ m ≤ L (a (x, ξ))` for every `x ∈ U` and every nonzero `ξ`. -/
theorem exists_isOpen_mul_le_of_pos (a : HomogeneousSymbol X E V W m)
    (L : (V →L[ℂ] W) →L[ℝ] ℝ) {K : Set X} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → 0 < L (a.coefficient (x, ξ))) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∃ μ : ℝ, 0 < μ ∧
      ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → μ * ‖ξ‖ ^ m ≤ L (a.coefficient (x, ξ)) := by
  set G : X × E → ℝ := fun p ↦ L (a.coefficient p) with hGdef
  have hG : ContinuousOn G {p | p.2 ≠ 0} :=
    L.continuous.comp_continuousOn a.continuousOn_coefficient
  have hS : K ×ˢ sphere (0 : E) 1 ⊆ {p | p.2 ≠ 0} := fun p hp ↦
    ne_zero_of_mem_unit_sphere (⟨p.2, hp.2⟩ : sphere (0 : E) 1)
  -- A positive lower bound `μ` of `G` on `K × S`, `S` the unit sphere.
  obtain ⟨μ, hμ, hμK⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ K ×ˢ sphere (0 : E) 1, μ < G p := by
    rcases (K ×ˢ sphere (0 : E) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod (isCompact_sphere _ 1)).exists_isMinOn h (hG.mono hS)
    have hp₀pos : 0 < G p₀ := hpos _ hp₀.1 _ (hS hp₀)
    exact ⟨G p₀ / 2, half_pos hp₀pos, fun p hp ↦ (half_lt_self hp₀pos).trans_le (hmin hp)⟩
  -- By the tube lemma, `G > μ` on `U × S` for an open `U ⊇ K`.
  have hO : IsOpen ({p : X × E | p.2 ≠ 0} ∩ G ⁻¹' Ioi μ) :=
    hG.isOpen_inter_preimage (isOpen_ne_fun continuous_snd continuous_const) isOpen_Ioi
  obtain ⟨U, S', hU, -, hKU, hSS', hUS'⟩ := generalized_tube_lemma hK (isCompact_sphere (0 : E) 1)
    hO fun p hp ↦ ⟨hS hp, hμK p hp⟩
  refine ⟨U, hU, hKU, μ, hμ, fun x hx ξ hξ ↦ ?_⟩
  -- Homogeneity: `G (x, ξ) = ‖ξ‖ ^ m G (x, ξ / ‖ξ‖)`, and `(x, ξ / ‖ξ‖) ∈ U × S`.
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hunit : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by simp [norm_smul, hnorm.ne']
  have hGξ : G (x, ξ) = ‖ξ‖ ^ m * G (x, ‖ξ‖⁻¹ • ξ) := by
    have hhom := a.homogeneous x (‖ξ‖⁻¹ • ξ) ‖ξ‖ hnorm
    rw [smul_inv_smul₀ hnorm.ne'] at hhom
    simp only [hGdef, hhom, map_smul, smul_eq_mul]
  have hlt : μ < G (x, ‖ξ‖⁻¹ • ξ) := (hUS' (mk_mem_prod hx (hSS' hunit))).2
  calc μ * ‖ξ‖ ^ m ≤ ‖ξ‖ ^ m * G (x, ‖ξ‖⁻¹ • ξ) := by
        rw [mul_comm μ]
        exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
    _ = L (a.coefficient (x, ξ)) := hGξ.symm

end TauCeti.HomogeneousSymbol
