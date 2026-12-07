/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol
import Mathlib.Analysis.InnerProductSpace.Continuous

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

For a symbol with values in the operators on a finite-dimensional complex inner product space `V`,
positivity may also be measured by a Hermitian weight `G x` depending continuously on the position,
as the Gram operator of a bundle metric read in a frame does: if
`re ⟪G x (a (x, ξ) v), v⟫ > 0` for `x ∈ K`, `ξ ≠ 0` and `v ≠ 0`, then
`μ ‖ξ‖ ^ m ‖v‖ ^ 2 ≤ re ⟪G x (a (x, ξ) v), v⟫` near `K`
(`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_re_inner_of_pos`). Here the compact set is
`K × S × S'`, with `S'` the unit sphere of `V`, and the bound extends to every `v` because both
sides are quadratic in `v`.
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

section Weight

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [ProperSpace E] in
/-- Rescaling the frequency by `s > 0` and the vector by a real `r` rescales
`re ⟪G (a (x, ξ) v), v⟫` by `s ^ m r ^ 2`. -/
private theorem re_inner_coefficient_smul_smul (a : HomogeneousSymbol X E V V m) (G : V →L[ℂ] V)
    (x : X) (ξ : E) (v : V) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    RCLike.re ⟪G (a.coefficient (x, s • ξ) (r • v)), r • v⟫_ℂ =
      s ^ m * r ^ 2 * RCLike.re ⟪G (a.coefficient (x, ξ) v), v⟫_ℂ := by
  rw [a.homogeneous x ξ s hs]
  simp only [smul_apply, ContinuousLinearMap.map_smul_of_tower,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
    ← mul_assoc, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
  ring

omit [ProperSpace E] in
/-- The weighted quadratic form `(x, ξ, v) ↦ re ⟪G x (a (x, ξ) v), v⟫` is continuous where `G` is
continuous and the frequency is nonzero. -/
private theorem continuousOn_re_inner_coefficient (a : HomogeneousSymbol X E V V m)
    {G : X → V →L[ℂ] V} {O : Set X} (hG : ContinuousOn G O) :
    ContinuousOn (fun p : X × E × V ↦ RCLike.re ⟪G p.1 (a.coefficient (p.1, p.2.1) p.2.2), p.2.2⟫_ℂ)
      {p | p.1 ∈ O ∧ p.2.1 ≠ 0} := by
  have ha : ContinuousOn (fun p : X × E × V ↦ a.coefficient (p.1, p.2.1))
      {p | p.1 ∈ O ∧ p.2.1 ≠ 0} :=
    a.continuousOn_coefficient.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)).continuousOn fun _ hp ↦ hp.2
  have hG' : ContinuousOn (fun p : X × E × V ↦ G p.1) {p | p.1 ∈ O ∧ p.2.1 ≠ 0} :=
    hG.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  exact RCLike.continuous_re.comp_continuousOn ((hG'.clm_apply
    (ha.clm_apply (continuous_snd.comp continuous_snd).continuousOn)).inner
      (continuous_snd.comp continuous_snd).continuousOn)

/-- **A uniform lower bound for a symbol positive for a varying weight.** Let `a` be a homogeneous
symbol of degree `m` on a proper frequency space, with values in the operators on a
finite-dimensional complex inner product space `V`, and `G x` operators on `V` depending
continuously on the position `x` over an open set `O`. If `re ⟪G x (a (x, ξ) v), v⟫ > 0` at every
position `x` of a compact set `K ⊆ O`, every nonzero frequency `ξ` and every nonzero `v`, there
are an open set `U` with `K ⊆ U ⊆ O` and `μ > 0` such that
`μ ‖ξ‖ ^ m ‖v‖ ^ 2 ≤ re ⟪G x (a (x, ξ) v), v⟫` for every `x ∈ U`, every nonzero `ξ` and every
`v`. -/
theorem exists_isOpen_mul_le_re_inner_of_pos [FiniteDimensional ℂ V]
    (a : HomogeneousSymbol X E V V m) {G : X → V →L[ℂ] V} {O K : Set X} (hO : IsOpen O)
    (hG : ContinuousOn G O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hpos : ∀ x ∈ K, ∀ ξ, ξ ≠ 0 → ∀ v, v ≠ 0 →
      0 < RCLike.re ⟪G x (a.coefficient (x, ξ) v), v⟫_ℂ) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ U ⊆ O ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ v,
      μ * ‖ξ‖ ^ m * ‖v‖ ^ 2 ≤ RCLike.re ⟪G x (a.coefficient (x, ξ) v), v⟫_ℂ := by
  set f : X × E × V → ℝ := fun p ↦ RCLike.re ⟪G p.1 (a.coefficient (p.1, p.2.1) p.2.2), p.2.2⟫_ℂ
  set D : Set (X × E × V) := {p | p.1 ∈ O ∧ p.2.1 ≠ 0}
  have hD : IsOpen D := (hO.preimage continuous_fst).inter
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const)
  have hf : ContinuousOn f D := a.continuousOn_re_inner_coefficient hG
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  set S : Set (E × V) := sphere (0 : E) 1 ×ˢ sphere (0 : V) 1
  have hS : IsCompact S := (isCompact_sphere _ 1).prod (isCompact_sphere _ 1)
  have hKS : K ×ˢ S ⊆ D := fun p hp ↦
    ⟨hKO hp.1, ne_zero_of_mem_unit_sphere (⟨p.2.1, hp.2.1⟩ : sphere (0 : E) 1)⟩
  -- A positive lower bound `μ` of `f` on `K × S`.
  obtain ⟨μ, hμ, hμK⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ K ×ˢ S, μ < f p := by
    rcases (K ×ˢ S).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod hS).exists_isMinOn h (hf.mono hKS)
    have hp₀pos : 0 < f p₀ := hpos _ hp₀.1 _ (hKS hp₀).2 _
      (ne_zero_of_mem_unit_sphere (⟨p₀.2.2, hp₀.2.2⟩ : sphere (0 : V) 1))
    exact ⟨f p₀ / 2, half_pos hp₀pos, fun p hp ↦ (half_lt_self hp₀pos).trans_le (hmin hp)⟩
  -- By the tube lemma, `f > μ` on `U × S` for an open `U ⊇ K`.
  have hO' : IsOpen (D ∩ f ⁻¹' Ioi μ) := hf.isOpen_inter_preimage hD isOpen_Ioi
  obtain ⟨U, S', hU, -, hKU, hSS', hUS'⟩ :=
    generalized_tube_lemma hK hS hO' fun p hp ↦ ⟨hKS hp, hμK p hp⟩
  refine ⟨U ∩ O, hU.inter hO, subset_inter hKU hKO, inter_subset_right, μ, hμ,
    fun x hx ξ hξ v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- Homogeneity in `ξ` and in `v`: `f (x, ξ, v) = ‖ξ‖ ^ m ‖v‖ ^ 2 f (x, ξ / ‖ξ‖, v / ‖v‖)`.
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hξ' : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by simp [norm_smul, hξ0.ne']
  have hv' : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by simp [norm_smul, hv0.ne']
  have hlt := (hUS' (mk_mem_prod hx.1 (hSS' (mk_mem_prod hξ' hv')))).2
  have hhom := a.re_inner_coefficient_smul_smul (G x) x (‖ξ‖⁻¹ • ξ) (‖v‖⁻¹ • v) hξ0 ‖v‖
  rw [smul_inv_smul₀ hξ0.ne', smul_inv_smul₀ hv0.ne'] at hhom
  rw [hhom, mul_comm μ, mul_assoc, mul_assoc, mul_comm μ]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt.le (by positivity))
    (by positivity)

end Weight

end TauCeti.HomogeneousSymbol
