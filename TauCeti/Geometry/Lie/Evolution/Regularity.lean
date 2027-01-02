/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Evolution
import TauCeti.Analysis.Calculus.ContDiff.SmoothClamp
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# Local smooth dependence of the right evolution on its data

Let `G` be a group modelled on a complete real normed space. The right evolution
`TauCeti.rightEvolution I G a s t` of a `C¹` curve `a` in the Lie algebra of `G` is the solution of
`g' = dR_g (a t)` with `g s = 1`. Completeness of the model space is what makes this solution exist
for all times. It only depends on the values of `a` between the times `s` and `t`
(`TauCeti.rightEvolution_congr`). So it is regular in a parameter `x`, and in the
two times, at a point `(x₀, s, t)` as soon as the family of coefficients `a x` is regular at the
points `(x₀, u)` for `u` between `s` and `t`. This is the local form of
`TauCeti.contMDiff_rightEvolution_param`, which assumes regularity for all parameters and times. It
follows by restricting the parameter to a neighbourhood of `x₀` and precomposing the coefficients
with a smooth function of the time which is the identity near the segment and takes values close to
it.

## Main results

* `TauCeti.contMDiffAt_rightEvolution_param`: the right evolution is `C^n` in a parameter and both
  times at `(x₀, s, t)` if its coefficient is `C^n` at `(x₀, u)` for `u` between `s` and `t`.
* `TauCeti.contMDiffAt_rightEvolution`: the case of a single coefficient.

## References

* J. Milnor, *Remarks on infinite-dimensional Lie groups*, in *Relativity, Groups and Topology II*,
  Les Houches 1983, North-Holland, 1984, §7 (the evolution map of a regular Lie group).
-/

public section

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

section Parameter

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [BoundarylessManifold J N]
  {a : N → ℝ → E} {x₀ : N} {s t : ℝ}

omit [CompleteSpace F] [BoundarylessManifold J N] in
/-- If a family of coefficients is `C^m`, for a finite order `m`, at the points `(x₀, u)` for `u`
between `s` and `t`, then near `(x₀, s, t)` its right evolution is that of a family which is `C^m`
for all times and for all parameters in a neighbourhood `U` of `x₀`. -/
private theorem exists_contMDiff_forall_rightEvolution_eq [ContMDiffMul I 2 G] {m : ℕ} (hm : 1 ≤ m)
    [IsManifold J m N]
    (ha : ∀ u ∈ uIcc s t, ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) m (uncurry a) (x₀, u)) :
    ∃ (U : TopologicalSpace.Opens N) (b : U → ℝ → E), x₀ ∈ U ∧
      ContMDiff (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) m (uncurry b) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), ∀ x : U,
        rightEvolution I G (b x) q.1 q.2 = rightEvolution I G (a x) q.1 q.2 := by
  -- The family is `C^m` on a product `U × V` of open sets containing `{x₀} × [s, t]`.
  have hW : IsOpen {p : N × ℝ | ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) m (uncurry a) p} :=
    isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨U, V, hU, hV, hxU, hstV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := x₀))
    (isCompact_uIcc (a := s) (b := t)) hW (by rintro ⟨x, u⟩ ⟨rfl, hu⟩; exact ha u hu)
  -- `θ` is the identity near the segment and takes values in `V`.
  obtain ⟨c₁, c₂, hc, hcV⟩ := hV.exists_Ioo_subset_of_uIcc_subset hstV
  have hc₁ : c₁ < min s t := lt_min (hc left_mem_uIcc).1 (hc right_mem_uIcc).1
  have hc₂ : max s t < c₂ := max_lt (hc left_mem_uIcc).2 (hc right_mem_uIcc).2
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (sub_pos.2 hc₁) (sub_pos.2 hc₂))
  obtain ⟨θ, hθ, hθid, hθV, -⟩ :=
    exists_contDiff_eventuallyEq_id_and_mem_Icc (min_le_max (a := s) (b := t)) hε
  have hθV' (u : ℝ) : θ u ∈ V :=
    hcV ⟨by linarith [(hθV u).1, hε'.trans_le (min_le_left _ _)],
      by linarith [(hθV u).2, hε'.trans_le (min_le_right _ _)]⟩
  obtain ⟨b₁, b₂, hb, hbθ⟩ := isOpen_interior.exists_Ioo_subset_of_uIcc_subset
    (s := interior {u | θ u = u}) fun u hu ↦ mem_interior_iff_mem_nhds.2 (hθid u hu)
  refine ⟨⟨U, hU⟩, fun x u ↦ a x (θ u), hxU rfl, fun p ↦ ?_, ?_⟩
  · have h : ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) m (uncurry a) (p.1.val, θ p.2) :=
      hUV ⟨p.1.property, hθV' p.2⟩
    exact h.comp p ((contMDiff_subtypeVal.contMDiffAt.comp p contMDiffAt_fst).prodMk
      ((hθ.of_le (by exact_mod_cast le_top)).contMDiff.contMDiffAt.comp p contMDiffAt_snd))
  · filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show (s, t) ∈ Ioo b₁ b₂ ×ˢ Ioo b₁ b₂ from ⟨hb left_mem_uIcc, hb right_mem_uIcc⟩)]
      with q hq x
    have hsub : uIcc q.1 q.2 ⊆ Ioo b₁ b₂ := ordConnected_Ioo.uIcc_subset hq.1 hq.2
    have hθq (u : ℝ) (hu : u ∈ uIcc q.1 q.2) : θ u = u := interior_subset (hbθ (hsub hu))
    have hax (u : ℝ) : ContDiffAt ℝ 1 (a x) (θ u) :=
      (ContMDiffAt.comp (θ u) (hUV ⟨x.property, hθV' u⟩ :
        ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) m (uncurry a) (x.val, θ u))
          (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.of_le (by exact_mod_cast hm)
    refine rightEvolution_congr (fun u _ ↦ (hax u).comp u (hθ.of_le (by simp)).contDiffAt)
      (fun u hu ↦ hθq u hu ▸ hax u) fun u hu ↦ ?_
    simp only [hθq u hu]

/-- **Local smooth dependence of the right evolution on a parameter and the times.** Let `G` be a
group modelled on a complete real normed space, and let `a x` be a family of curves in its Lie
algebra, indexed by a boundaryless Banach manifold `N` and jointly `C^n`, `1 ≤ n`, at the points
`(x₀, u)` for `u` between `s` and `t`. If multiplication in the group is `C^(n + 1)`, then
`(x, s, t) ↦ rightEvolution I G (a x) s t` is `C^n` at `(x₀, s, t)`. -/
theorem contMDiffAt_rightEvolution_param {n : ℕ∞} (hn : 1 ≤ n) [IsManifold J n N]
    [ContMDiffMul I (n + 1) G]
    (ha : ∀ u ∈ uIcc s t, ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, E) n (uncurry a) (x₀, u)) :
    ContMDiffAt (J.prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I n
      (fun p : N × ℝ × ℝ ↦ rightEvolution I G (a p.1) p.2.1 p.2.2) (x₀, s, t) := by
  have hn₁ : ((1 : ℕ∞) : ℕ∞ω) + 1 ≤ (n : ℕ∞ω) + 1 := by gcongr
  have : ContMDiffMul I 2 G := ContMDiffMul.of_le hn₁
  -- It suffices to consider finite orders `m ≥ 1`.
  suffices h : ∀ m : ℕ, 1 ≤ m → (m : ℕ∞) ≤ n → ContMDiffAt (J.prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) I m
      (fun p : N × ℝ × ℝ ↦ rightEvolution I G (a p.1) p.2.1 p.2.2) (x₀, s, t) by
    refine contMDiffAt_iff_nat.2 fun m hmn ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (h 1 le_rfl (by exact_mod_cast hn)).of_le (by simp)
    · exact h m hm hmn
  intro m hm hmn
  have hmn' : ((m : ℕ∞) : ℕ∞ω) ≤ n := by exact_mod_cast hmn
  have : IsManifold J m N := IsManifold.of_le hmn'
  have : ContMDiffMul I ((m : ℕ∞) + 1) G :=
    ContMDiffMul.of_le (n := (n : ℕ∞ω) + 1) (by gcongr)
  obtain ⟨U, b, hx, hb, hab⟩ := exists_contMDiff_forall_rightEvolution_eq (I := I) (G := G) hm
    fun u hu ↦ (ha u hu).of_le hmn'
  have hev := contMDiff_rightEvolution_param (I := I) (G := G) (J := J) (n := (m : ℕ∞))
    (by exact_mod_cast hm) hb
  -- The inclusion of `U × ℝ × ℝ` is a local diffeomorphism.
  have hι := (isLocalDiffeomorph_subtype_val (I := J) (U := U) (n := m)).prodMap
    (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × ℝ) m).isLocalDiffeomorph
  refine ((hι (⟨x₀, hx⟩, s, t)).contMDiffAt_comp_iff le_rfl).mp ?_
  refine (hev (⟨x₀, hx⟩, s, t)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto ((⟨x₀, hx⟩ : U), s, t)).eventually hab] with p hp
  exact (hp p.1).symm

end Parameter

/-- **Local smooth dependence of the right evolution on the times.** Let `G` be a group modelled on
a complete real normed space. If a curve `a` in its Lie algebra is `C^n`, `1 ≤ n`, at every point
between `s` and `t`, and multiplication in the group is `C^(n + 1)`, then
`(s, t) ↦ rightEvolution I G a s t` is `C^n` at `(s, t)`. -/
theorem contMDiffAt_rightEvolution {n : ℕ∞} (hn : 1 ≤ n) [ContMDiffMul I (n + 1) G] {a : ℝ → E}
    {s t : ℝ} (ha : ∀ u ∈ uIcc s t, ContDiffAt ℝ n a u) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I n (fun p : ℝ × ℝ ↦ rightEvolution I G a p.1 p.2) (s, t) :=
  (contMDiffAt_rightEvolution_param (I := I) (G := G) (J := 𝓘(ℝ)) (x₀ := (0 : ℝ))
    (a := fun _ : ℝ ↦ a) hn fun u hu ↦ (ha u hu).contMDiffAt.comp ((0 : ℝ), u)
      contMDiffAt_snd).comp (s, t) (contMDiffAt_const.prodMk contMDiffAt_id)

end TauCeti
