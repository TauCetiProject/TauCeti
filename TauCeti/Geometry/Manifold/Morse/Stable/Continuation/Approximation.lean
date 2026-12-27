/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
public import Mathlib.Topology.Homotopy.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic
import TauCeti.Geometry.Manifold.Sard.Transversality.Relative.Homotopy

/-!
# Every map is homotopic to a Morse–Smale map

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with adapted
pseudo-gradients `X₀` and `X₁`. The direct map of Morse complexes along a map `φ : M → M'` counts
the continuation trajectories along `φ`, which requires `φ` to be Morse–Smale for `(X₀, X₁)`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). This file shows that every continuous map can
be moved to a smooth Morse–Smale map by a homotopy, in two forms:

* the homotopy stays in a given neighbourhood of the diagonal, so it is as small as one wants
  (`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmaleMap_homotopy`);
* for a regular value `b` of `f₁`, the homotopy preserves the points sent into the strict sublevel
  `{f₁ < b}` (`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmaleMap_homotopy_apply_lt`). So a map
  between two sublevels is homotopic, through maps between these sublevels, to a Morse–Smale one.

A small homotopy alone does not preserve `{f₁ < b}`, since the map may approach the level `b`. In
the second form the map is first pushed down along the flow of `X₁`, which moves the compact set
`{f₁ ≤ b}` into `{f₁ < b}`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmaleMap_homotopy`
* `TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmaleMap_homotopy_apply_lt`

## References

* V. Guillemin and A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 2, §3 (the
  transversality homotopy theorem).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 9 (direct maps).
-/

public section

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval

namespace TauCeti.IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}
  (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)

include hf₀ hf₁ in
/-- **Every map is homotopic to a nearby Morse–Smale map.** Let `f₀` and `f₁` be Morse functions on
compact boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients `X₀` and `X₁`. Every
continuous map `φ : M → M'` is homotopic to a smooth map which is Morse–Smale for `(X₀, X₁)`, by a
homotopy which stays in a given neighbourhood `D` of the diagonal of `M'`. -/
theorem exists_isMorseSmaleMap_homotopy (φ : C(M, M')) {D : Set (M' × M')}
    (hD : D ∈ 𝓝ˢ (diagonal M')) :
    ∃ ψ : C(M, M'), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ψ ∧ IsMorseSmaleMap hX₀ hX₁ ψ ∧
      ∃ F : φ.Homotopy ψ, ∀ t x, (F (t, x), φ x) ∈ D := by
  suffices ∃ ψ : C(M, M'), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ψ ∧ IsMorseSmaleMap hX₀ hX₁ ψ ∧
      ∃ F : φ.HomotopyRel ψ ∅, ∀ t x, (F (t, x), φ x) ∈ D from
    let ⟨ψ, hψ, hMS, F, hF⟩ := this
    ⟨ψ, hψ, hMS, F.toHomotopy, hF⟩
  refine φ.exists_contMDiff_homotopyRel_of_dense
    (IQ := 𝓘(ℝ, E)) (IP := 𝓘(ℝ, E')) (T := IsMorseSmaleMap hX₀ hX₁) (C := ∅) (U := ∅)
    isClosed_empty (by simp) (by simp [ContMDiffOn]) hD
    (fun _ ↦ isMorseSmaleMap_iff.2 fun _ _ y ↦ isEmptyElim y)
    fun h hh _ n e r W _ hr hrs _ he β hβ _ hβC O hO ↦ ?_
  -- The family `(x, s) ↦ r (e (h x) + β x • s)` is submersive in `s`, since `β` has no zeros.
  have hG : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ∞ fun p : M × O ↦ e (h p.1) + β p.1 • (p.2 : EuclideanSpace ℝ (Fin n)) :=
    ((he.comp hh).comp contMDiff_fst).add
      ((hβ.comp contMDiff_fst).smul (contMDiff_subtypeVal.comp contMDiff_snd))
  convert (isNullSet_setOf_not_isMorseSmaleMap hX₀ hX₁ hf₀ hf₁
    (Φ := fun p : M × O ↦ r (e (h p.1) + β p.1 • (p.2 : EuclideanSpace ℝ (Fin n)))) (n := ⊤)
    (hr.comp_contMDiff hG fun p ↦ hO p.1 p.2 p.2.property) le_top fun x s ↦ ?_).dense_compl using 1
  · ext s
    simp
  · refine LinearMap.range_eq_top.1 ((Manifold.range_mfderiv_comp_subtype_val
      (f := fun v : EuclideanSpace ℝ (Fin n) ↦ r (e (h x) + β x • v)) s).trans ?_)
    refine LinearMap.range_eq_top.2 fun w ↦ ?_
    have hβx : β x ≠ 0 := fun h0 ↦ hβC x h0
    obtain ⟨u, hu⟩ := hrs _ (hO x s s.property) ((β x)⁻¹ • w)
    exact ⟨u, (mfderiv_comp_const_add_smul_apply r (e (h x)) (s : EuclideanSpace ℝ (Fin n))
      (β x) u).trans ((congrArg (β x • ·) hu).trans (smul_inv_smul₀ hβx w))⟩

include hf₀ hf₁ in
/-- **Every map is homotopic to a Morse–Smale map, preserving a sublevel.** Let `f₀` and `f₁` be
Morse functions on compact boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients `X₀`
and `X₁`, and let `b` be a regular value of `f₁`. Every continuous map `φ : M → M'` is homotopic to
a smooth map which is Morse–Smale for `(X₀, X₁)`, by a homotopy `F` along which the points that `φ`
sends into the strict sublevel `{f₁ < b}` stay in it. -/
theorem exists_isMorseSmaleMap_homotopy_apply_lt (φ : C(M, M')) {b : ℝ}
    (hb : IsRegularValue 𝓘(ℝ, E') 𝓘(ℝ) f₁ b) :
    ∃ ψ : C(M, M'), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ψ ∧ IsMorseSmaleMap hX₀ hX₁ ψ ∧
      ∃ F : φ.Homotopy ψ, ∀ t x, f₁ (φ x) < b → f₁ (F (t, x)) < b := by
  have hf : Continuous f₁ := hX₁.mdifferentiable.continuous
  -- The flow for the time `1` moves `{f₁ ≤ b}` below some level `b' < b`.
  have hlt (y : M') (hy : f₁ y ≤ b) : f₁ (hX₁.flow 1 y) < b := by
    rcases hy.lt_or_eq with hy | hy
    · have := hX₁.antitone_flow y zero_le_one
      simp only [Flow.map_zero_apply] at this
      exact this.trans_lt hy
    · exact hX₁.apply_flow_lt_of_isRegularValue hb y hy 1 one_pos
  obtain ⟨b', hb', hle⟩ : ∃ b' < b, ∀ y, f₁ y ≤ b → f₁ (hX₁.flow 1 y) ≤ b' := by
    have hK : IsCompact {y | f₁ y ≤ b} := (isClosed_le hf continuous_const).isCompact
    rcases {y | f₁ y ≤ b}.eq_empty_or_nonempty with h | h
    · exact ⟨b - 1, sub_one_lt b, fun y hy ↦ (h.subset hy).elim⟩
    · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn h
        (hf.comp (hX₁.flow.continuous continuous_const continuous_id)).continuousOn
      exact ⟨_, hlt z hz, fun y hy ↦ hmax hy⟩
  let G : φ.Homotopy ⟨fun x ↦ hX₁.flow 1 (φ x),
      hX₁.flow.continuous continuous_const φ.continuous⟩ :=
    { toFun := fun p ↦ hX₁.flow (p.1 : ℝ) (φ p.2)
      continuous_toFun := hX₁.flow.continuous (by fun_prop) (by fun_prop)
      map_zero_left := fun x ↦ by simp [Flow.map_zero_apply]
      map_one_left := fun x ↦ by simp }
  -- A perturbation raising `f₁` by less than `b - b'` does not reach the level `b`.
  have hD : {p : M' × M' | f₁ p.1 < f₁ p.2 + (b - b')} ∈ 𝓝ˢ (diagonal M') :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhdsSet.2 fun p hp ↦ by
      rw [mem_diagonal_iff] at hp
      simp [hp, hb']
  obtain ⟨ψ, hψ, hMS, F, hF⟩ := hX₀.exists_isMorseSmaleMap_homotopy hX₁ hf₀ hf₁ _ hD
  refine ⟨ψ, hψ, hMS, G.trans F, fun t x hx ↦ ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs with ht
  · have := hX₁.antitone_flow (φ x) (mul_nonneg zero_le_two (unitInterval.nonneg t))
    simp only [Flow.map_zero_apply] at this
    exact this.trans_lt hx
  · have h₁ := hF ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 ht).le, t.property.2⟩⟩ x
    have h₂ := hle (φ x) hx.le
    simp only [mem_ofPred_eq, ContinuousMap.coe_mk] at h₁
    linarith

end TauCeti.IsAdaptedPseudoGradient
