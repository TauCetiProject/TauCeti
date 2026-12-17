/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Corner
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp.Congr
import TauCeti.Geometry.Manifold.Morse.Gluing.BoxCrossing
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# A corner chart near a twice-broken Morse trajectory, read on three levels

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a Morse–Smale
pseudo-gradient adapted to `f`. Let `p`, `q₁`, `q₂`, `q₃` be critical points with
`ind p = ind q₁ + 1 = ind q₂ + 2` and `ind q₂ = ind q₃ + n + 1`, and consider a trajectory from `p`
to `q₃` broken at `q₁` and `q₂`. Take a point on each of its three pieces, on levels `a`, `b` and
`c` of `f`. A trajectory from `p` to `q₃` is read by its three points on these levels, which form a
*level triple* (`TauCeti.IsAdaptedPseudoGradient.levelTriples`), and the broken trajectory by its
own three points `(y₁, y₂, y₃)`.

The main result (`IsMorseSmale.exists_cornerChart_closure_levelTriples`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`) says that, for suitable points of the three pieces, the closure
of the set of level triples is a corner `[0, ∞)² × ℝⁿ` near `(y₁, y₂, y₃)`. It provides a map `Ξ`,
continuous and injective on this closure near `(y₁, y₂, y₃)`, with two nonnegative coordinates and
a third one in `ℝⁿ`, whose values at level triples contain every point of `(0, ∞)² × ℝⁿ` near `0`.
The first coordinate vanishes when the middle point lies on `W^u(q₁)`, and the second one when it
lies on `W^s(q₂)`: these are the faces of the trajectories broken at `q₁` and at `q₂`.

The proof identifies the closure of the level triples with the model of two split hyperbolic boxes
(`IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs_corner`, in
`TauCeti.Geometry.Manifold.Morse.Gluing.Corner`), in Morse boxes at `q₁` and `q₂` in which `X` is
linear.

* **The reading.** Let `m = (m₁, m₂, m₃)` be a level triple near `(y₁, y₂, y₃)`. Let `b` be the
  entrance point of `m₁` into the first box and `a` the exit point of `m₂` from it. The orbit
  crosses the first box once, so `a.fst = r • b.fst` and `b.snd = r • a.snd` for the gluing
  parameter `r = ‖a.fst‖ / ε`, and `b` lies on the trace of `W^u(p)`, a graph `b.fst = g b.snd`. The
  flow carries `a` to the second box, which the orbit enters at a point `E` and leaves at the exit
  point of `m₃`. The reading of `m` is this pair of points. It lies on an arc of the two-box model,
  with gluing parameter `r` at the first break.
* **Injectivity.** The relations above pass to the limit, so they hold on the closure of the level
  triples. There the reading determines `a`, hence `b.snd`, hence `b`, and the three points, each
  being the only point of its model orbit on its level.
* **Realization.** Conversely, a pair on an arc of the model with positive gluing parameters is the
  reading of a level triple: the pieces of orbits through the two boxes join up to one trajectory
  from `p` to `q₃`, and the orbit of `a` meets the level of `y₂` near `y₂`.

A continuous injective reading on a compact neighbourhood, with values in the closed model, then
transports the model chart to the closure of the level triples.

`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.TwiceBroken` deduces that the compactified space
of trajectories from `p` to `q₃` has a corner at its twice-broken trajectories.

## Main definitions and results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `levelTriples`: the triples of points of one trajectory on three levels.
* `IsMorseSmale.exists_cornerChart_closure_levelTriples`: near a twice-broken trajectory, the
  closure of the set of level triples is read by two gluing parameters and a point of `ℝⁿ`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A (the compactified trajectory spaces are manifolds with
  corners).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1).
-/

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Orbits of the split flow in a box -/

section Model

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ]
  [NormedSpace ℝ Eᵤ] {ε : ℝ} {z : WithLp 2 (Eₛ × Eᵤ)}

/-- **Entrance and exit determine each other.** The exit point `a` and the entrance point `b` of an
orbit of the split flow off the coordinate planes satisfy `a.fst = r • b.fst` and
`b.snd = r • a.snd` with `r = ‖a.fst‖ / ε`. -/
private theorem splitExit_eq_smul_splitEntry (hε : 0 < ε) (hz₁ : z.fst ≠ 0) (hz₂ : z.snd ≠ 0) :
    (splitQuadraticFlow (splitExitTime ε z) z).fst ≠ 0 ∧
      (splitQuadraticFlow (splitExitTime ε z) z).fst =
        (‖(splitQuadraticFlow (splitExitTime ε z) z).fst‖ / ε) •
          (splitQuadraticFlow (splitEntryTime ε z) z).fst ∧
      (splitQuadraticFlow (splitEntryTime ε z) z).snd =
        (‖(splitQuadraticFlow (splitExitTime ε z) z).fst‖ / ε) •
          (splitQuadraticFlow (splitExitTime ε z) z).snd := by
  have _ := norm_pos_iff.2 hz₁
  have h₂ := norm_pos_iff.2 hz₂
  rw [splitQuadraticFlow_splitExitTime hε hz₂, splitQuadraticFlow_splitEntryTime hε hz₁]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_of_nonneg (div_pos h₂ hε).le,
    smul_smul]
  refine ⟨smul_ne_zero (div_pos h₂ hε).ne' hz₁, ?_, ?_⟩ <;> congr 1 <;> field_simp

/-- **The time from the exit face to a level.** There is a continuous function `τ` with `τ 0 = 0`
such that flowing a point `(x, y)` with `‖x‖ = r ‖y‖` for the time `τ r` brings `‖x‖² - ‖y‖²` to
the value `-‖y‖²`. -/
private theorem exists_continuous_exp_sub_exp_eq_neg_one :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ τ 0 = 0 ∧
      ∀ r, Real.exp (-τ r) ^ 2 * r ^ 2 - Real.exp (τ r) ^ 2 = -1 := by
  -- The number `c = e^{2τ}` is the positive root of `c² - c - r² = 0`.
  set c : ℝ → ℝ := fun r ↦ (1 + √(1 + 4 * r ^ 2)) / 2
  have hc (r : ℝ) : 0 < c r := by positivity
  have hcr (r : ℝ) : c r ^ 2 - c r = r ^ 2 := by
    have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 4 * r ^ 2)
    simp only [c]
    linear_combination this / 4
  refine ⟨fun r ↦ Real.log (c r) / 2, ?_, by norm_num [c], fun r ↦ ?_⟩
  · exact (Continuous.log (by fun_prop) fun r ↦ (hc r).ne').div_const 2
  · have h₁ : Real.exp (Real.log (c r) / 2) ^ 2 = c r := by
      rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        Real.exp_log (hc r)]
    have h₂ : Real.exp (-(Real.log (c r) / 2)) ^ 2 = (c r)⁻¹ := by
      rw [Real.exp_neg, inv_pow, h₁]
    rw [h₁, h₂, ← hcr r]
    field_simp [(hc r).ne']
    ring

end Model

/-! ### Two general facts on limits -/

/-- A map `Ψ` continuous and injective on a compact set `C` detects convergence in `C`. -/
private theorem tendsto_of_injOn_of_isCompact {X Y α : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {C : Set X} (hC : IsCompact C) {Ψ : X → Y}
    (hΨ : ContinuousOn Ψ C) (hinj : InjOn Ψ C) {l : Filter α} {t : α → X} {y : X} (hy : y ∈ C)
    (ht : ∀ᶠ a in l, t a ∈ C) (hlim : Tendsto (fun a ↦ Ψ (t a)) l (𝓝 (Ψ y))) :
    Tendsto t l (𝓝 y) := by
  refine hC.tendsto_nhds_of_unique_mapClusterPt ht fun y' hy' hcl ↦ hinj hy' hy ?_
  -- Along a filter finer than `l`, `t` tends to `y'` inside `C`, so `Ψ ∘ t` tends to `Ψ y'`.
  obtain ⟨u, hu, hty'⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  refine tendsto_nhds_unique ?_ (hlim.mono_left hu)
  exact (hΨ y' hy').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hty', hu ht⟩)

/-- An equality of two maps on `G` in an open set `W` is valid on the closure of `G` in `W`, if the
maps are continuous there. -/
private theorem eqOn_closure_inter_of_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {G W : Set X} (hW : IsOpen W) {F F' : X → Y}
    (hF : ContinuousOn F (closure G ∩ W)) (hF' : ContinuousOn F' (closure G ∩ W))
    (h : EqOn F F' (G ∩ W)) : EqOn F F' (closure G ∩ W) :=
  h.of_subset_closure hF hF' (inter_subset_inter_left _ subset_closure) hW.closure_inter

/-- **A chart of a closure from a reading in a closed set.** Let `Ψ` be continuous and injective on
the closure of `G ∪ {y}` in a compact neighbourhood `K` of `y`, and let `e : P ≃ₜ D` be a
homeomorphism onto a closed set with `e z₀ = Ψ y`. If `Ψ` maps the points of `G` near `y` into `D`
and every `s` near `z₀` along a filter `l` is the parameter `e⁻¹ (Ψ m)` of a point `m` of `G` in
`K`, then `y` lies in the closure of `G`, and `Ξ = e⁻¹ ∘ Ψ` is a continuous injective map on the
closure of `G` in an open set `V ∋ y`, as small as we like, and every `s` near `z₀` along `l` is
the value of `Ξ` at a point of `G` tending to `y` as `s` tends to `z₀`. -/
private theorem exists_chart_closure_of_reading {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {G K : Set X} {y : X}
    {Ψ : X → Y} (hK : K ∈ 𝓝 y) (hKc : IsCompact K)
    (hΨ : ContinuousOn Ψ (closure (insert y G) ∩ K)) (hinj : InjOn Ψ (closure (insert y G) ∩ K))
    {P : Set Z} {D : Set Y} (hD : IsClosed D) (e : P ≃ₜ D) (z₀ : P) (hz₀ : (e z₀ : Y) = Ψ y)
    (hGD : ∀ᶠ m in 𝓝 y, m ∈ G → Ψ m ∈ D) {l : Filter Z} [l.NeBot] (hl : l ≤ 𝓝 (z₀ : Z))
    (hreal : ∀ᶠ s in l, ∃ m ∈ G ∩ K, ∃ hs : s ∈ P, Ψ m = e ⟨s, hs⟩) {W : Set X} (hW : W ∈ 𝓝 y) :
    y ∈ closure G ∧ ∃ V ⊆ W, IsOpen V ∧ y ∈ V ∧ ∃ Ξ : X → Z,
      ContinuousOn Ξ (closure G ∩ V) ∧ InjOn Ξ (closure G ∩ V) ∧ Ξ y = z₀ ∧
      (∀ m ∈ closure G ∩ V, ∃ hm : Ψ m ∈ D, Ξ m = e.symm ⟨Ψ m, hm⟩) ∧
      ∃ t : Z → X, Tendsto t l (𝓝 y) ∧ ∀ᶠ s in l, t s ∈ G ∧ Ξ (t s) = s := by
  classical
  have hyC : y ∈ closure (insert y G) ∩ K := ⟨subset_closure (mem_insert y G), mem_of_mem_nhds hK⟩
  have : Nonempty X := ⟨y⟩
  obtain ⟨t, ht⟩ := Filter.skolem.1 hreal
  -- The points with parameter `s` converge to `y` as `s` tends to `z₀`.
  have hlP : map (Subtype.val : P → Z) (comap Subtype.val l) = l := by
    rw [map_comap, Subtype.range_coe, inf_eq_left, le_principal_iff]
    exact ht.mono fun s hs ↦ hs.2.1
  have hlim : Tendsto (fun s ↦ Ψ (t s)) l (𝓝 (Ψ y)) := by
    rw [← hlP, tendsto_map'_iff, ← hz₀]
    have hle : comap (Subtype.val : P → Z) l ≤ 𝓝 z₀ := by
      rw [nhds_subtype_eq_comap]
      exact comap_mono hl
    refine Tendsto.congr' ?_
      (((continuous_subtypeVal.comp e.continuous).tendsto z₀).mono_left hle)
    have h : ∀ᶠ s : P in comap Subtype.val l, t s ∈ G ∩ K ∧ ∃ hs : (s : Z) ∈ P,
      Ψ (t s) = e ⟨s, hs⟩ := tendsto_comap.eventually ht
    exact h.mono fun s hs ↦ hs.2.2.symm
  have hsub : G ∩ K ⊆ closure (insert y G) ∩ K :=
    inter_subset_inter_left _ ((subset_insert y G).trans subset_closure)
  have htlim : Tendsto t l (𝓝 y) := tendsto_of_injOn_of_isCompact
    (hKc.inter_left isClosed_closure) hΨ hinj hyC (ht.mono fun s hs ↦ hsub hs.1) hlim
  have hy : y ∈ closure G := mem_closure_of_tendsto htlim (ht.mono fun s hs ↦ hs.1.1)
  obtain ⟨V, hVK, hV, hyV⟩ := mem_nhds_iff.1 (inter_mem hW (inter_mem hK hGD))
  have hsub' : closure G ∩ V ⊆ closure (insert y G) ∩ K :=
    inter_subset_inter (closure_mono (subset_insert y G)) fun m hm ↦ (hVK hm).2.1
  -- The reading maps the closure of `G` in `V` into the closed set `D`.
  have hmem : ∀ m ∈ closure G ∩ V, Ψ m ∈ D := fun m hm ↦ by
    have h := ((hΨ.mono hsub') m hm).mono (inter_subset_inter_left V subset_closure)
    exact hD.closure_eq ▸ h.mem_closure (hV.closure_inter hm)
      fun m' hm' ↦ (hVK hm'.2).2.2 hm'.1
  set Ξ : X → Z := fun m ↦ if hm : Ψ m ∈ D then e.symm ⟨Ψ m, hm⟩ else z₀
  have hΞ {m : X} (hm : Ψ m ∈ D) : Ξ m = e.symm ⟨Ψ m, hm⟩ := dite_eq_left hm
  refine ⟨hy, V, fun m hm ↦ (hVK hm).1, hV, hyV, Ξ, ?_, ?_, ?_, fun m hm ↦ ⟨hmem m hm, hΞ _⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun m : ↑(closure G ∩ V) ↦ (e.symm ⟨Ψ m, hmem m m.property⟩ : Z) :=
      continuous_subtypeVal.comp (e.symm.continuous.comp
        ((continuousOn_iff_continuous_domRestrict.1 (hΨ.mono hsub')).subtype_mk _))
    exact h.congr fun m ↦ (hΞ (hmem m m.property)).symm
  · intro m hm m' hm' hmm'
    rw [hΞ (hmem m hm), hΞ (hmem m' hm')] at hmm'
    exact hinj (hsub' hm) (hsub' hm')
      (congrArg Subtype.val (e.symm.injective (Subtype.ext hmm')))
  · have h : Ψ y ∈ D := hz₀ ▸ (e z₀).property
    rw [hΞ h]
    exact congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext hz₀.symm))
  · refine ⟨t, htlim, ht.mono fun s ⟨hsG, hs, hse⟩ ↦ ⟨hsG.1, ?_⟩⟩
    rw [hΞ (hse ▸ (e _).property)]
    exact congrArg Subtype.val (e.symm_apply_eq.2 (Subtype.ext hse : _ = e ⟨s, hs⟩))

/-- **Reordering the coordinates of a corner chart.** A map `Ξ` into `ℝ × (ℝ × F)`, continuous and
injective on a set `C`, whose first two coordinates are nonnegative on `C` and vanish where `R` and
where `Q` hold, gives a map into `ℝ² × F` with the first two coordinates exchanged. The points
`μ s` realizing the small parameters `s` with positive first two coordinates are reordered
accordingly. -/
private theorem exists_reorder_chart {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    [Zero F] {C G : Set X} {Q R : X → Prop} {y : X} {Ξ : X → ℝ × (ℝ × F)}
    (hΞ : ContinuousOn Ξ C) (hinj : InjOn Ξ C) (hy : Ξ y = 0)
    (hR : ∀ m ∈ C, 0 ≤ (Ξ m).1 ∧ ((Ξ m).1 = 0 ↔ R m))
    (hQ : ∀ m ∈ C, 0 ≤ (Ξ m).2.1 ∧ ((Ξ m).2.1 = 0 ↔ Q m)) {μ : ℝ × (ℝ × F) → X}
    (hμ : Tendsto μ (𝓝[Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)] 0) (𝓝 y))
    (hΞμ : ∀ᶠ s in 𝓝[Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)] 0, μ s ∈ G ∧ Ξ (μ s) = s) :
    ∃ Ξ' : X → (Fin 2 → ℝ) × F, ContinuousOn Ξ' C ∧ InjOn Ξ' C ∧ Ξ' y = 0 ∧
      (∀ m ∈ C, (∀ i, 0 ≤ (Ξ' m).1 i) ∧ ((Ξ' m).1 0 = 0 ↔ Q m) ∧ ((Ξ' m).1 1 = 0 ↔ R m)) ∧
      ∃ μ', Tendsto μ' (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝 y) ∧
        ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0, μ' s ∈ G ∧ Ξ' (μ' s) = s := by
  refine ⟨fun m ↦ (![(Ξ m).2.1, (Ξ m).1], (Ξ m).2.2), ?_, ?_, ?_, fun m hm ↦
    ⟨Fin.forall_fin_two.2 ⟨(hQ m hm).1, (hR m hm).1⟩, (hQ m hm).2, (hR m hm).2⟩, ?_⟩
  · have hθ : Continuous fun z : ℝ × (ℝ × F) ↦ (![z.2.1, z.1], z.2.2) := by fun_prop
    exact hθ.comp_continuousOn hΞ
  · intro m hm m' hm' hmm'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hmm'
    exact hinj hm hm' (Prod.ext (congrFun h₁ 1) (Prod.ext (congrFun h₁ 0) h₂))
  · beta_reduce
    rw [hy]
    exact Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl
  · have hθ : Tendsto (fun s : (Fin 2 → ℝ) × F ↦ (s.1 1, (s.1 0, s.2)))
        (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝[Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun s hs ↦ ⟨hs 1, hs 0, mem_univ _⟩⟩
    refine ⟨_, hμ.comp hθ, (hθ.eventually hΞμ).mono fun s ⟨hm, hms⟩ ↦ ⟨hm, ?_⟩⟩
    rw [Function.comp_apply]
    beta_reduce
    rw [hms]
    exact Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl

/-! ### Crossing one box -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X}

/-- **A trajectory near a broken one crosses the box.** Let `y` and `y'` be points of the stable and
of the unstable plane of a Morse chart `φ` at `q`, other than `q`, in the box of radius `ε`. For
points `m.1` near `y` and `m.2` near `y'` of one trajectory from `p` to `r`, with `q` distinct from
both, the split coordinates of `m.1` are nonzero, and the model passage map of the box joins the
entrance point of the model orbit of `m.1` to the exit point of the model orbit of `m.2`. -/
private theorem eventually_splitPassage_eq {p q r : M} (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) {y y' : M} (hyφ : y ∈ φ.toChart.source)
    (hloc : ∀ᶠ w in 𝓝 y, (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0 → w ∈ hX.flow.stableSet q)
    (hysnd : (φ.splitCoord (φ.coord (φ.toChart y))).snd = 0)
    (hyfst : (φ.splitCoord (φ.coord (φ.toChart y))).fst ≠ 0)
    (hyε : ‖(φ.splitCoord (φ.coord (φ.toChart y))).fst‖ ≤ ε) (hy'φ : y' ∈ φ.toChart.source)
    (hloc' : ∀ᶠ w in 𝓝 y', (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0 →
      w ∈ hX.flow.unstableSet q)
    (hy'fst : (φ.splitCoord (φ.coord (φ.toChart y'))).fst = 0)
    (hy'snd : (φ.splitCoord (φ.coord (φ.toChart y'))).snd ≠ 0)
    (hy'ε : ‖(φ.splitCoord (φ.coord (φ.toChart y'))).snd‖ ≤ ε) :
    ∀ᶠ m : M × M in 𝓝 (y, y'), m.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r →
      ∀ t, hX.flow t m.1 = m.2 →
        (φ.splitCoord (φ.coord (φ.toChart m.1))).fst ≠ 0 ∧
        (φ.splitCoord (φ.coord (φ.toChart m.1))).snd ≠ 0 ∧
        splitPassage ε (splitQuadraticFlow
            (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m.1))))
            (φ.splitCoord (φ.coord (φ.toChart m.1)))) =
          splitQuadraticFlow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart m.2))))
            (φ.splitCoord (φ.coord (φ.toChart m.2))) := by
  have hnorm {w : M} (hw : w ∈ φ.toChart.source) :
      ContinuousAt (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖) w ∧
        ContinuousAt (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖) w :=
    ⟨(WithLp.continuous_fst 2 _ _).norm.continuousAt.comp
        (φ.continuousAt_splitCoord_coord_toChart hw),
      (WithLp.continuous_snd 2 _ _).norm.continuousAt.comp
        (φ.continuousAt_splitCoord_coord_toChart hw)⟩
  have hsrc {w : M} (hw : w ∈ φ.toChart.source) : ∀ᶠ w' in 𝓝 w, w' ∈ φ.toChart.source :=
    φ.toChart.open_source.mem_nhds hw
  have hη : 0 < ε / (Module.finrank ℝ E + 1) := by positivity
  -- Near `y` and near `y'`, the bounds under which an orbit crosses the box once.
  have h₁ : ∀ᶠ w in 𝓝 y, w ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ *
        ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ / ε < ε / (Module.finrank ℝ E + 1) :=
    (hsrc hyφ).and <|
      ((hnorm hyφ).1.eventually (lt_mem_nhds (norm_pos_iff.2 hyfst))).and <|
      ((hnorm hyφ).1.eventually (gt_mem_nhds (by linarith))).and <|
      ((hnorm hyφ).2.eventually (gt_mem_nhds (by beta_reduce; rwa [hysnd, norm_zero]))).and <|
      (((hnorm hyφ).1.mul (hnorm hyφ).2).div_const ε).eventually
        (gt_mem_nhds (by simpa [hysnd] using hη))
  have h₂ : ∀ᶠ w in 𝓝 y', w ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ *
        ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ / ε < ε / (Module.finrank ℝ E + 1) :=
    (hsrc hy'φ).and <|
      ((hnorm hy'φ).2.eventually (lt_mem_nhds (norm_pos_iff.2 hy'snd))).and <|
      ((hnorm hy'φ).2.eventually (gt_mem_nhds (by linarith))).and <|
      ((hnorm hy'φ).1.eventually (gt_mem_nhds (by beta_reduce; rwa [hy'fst, norm_zero]))).and <|
      (((hnorm hy'φ).1.mul (hnorm hy'φ).2).div_const ε).eventually
        (gt_mem_nhds (by simpa [hy'fst] using hη))
  filter_upwards [(h₁.and hloc).prodMk_nhds (h₂.and hloc')]
  rintro ⟨m, m'⟩ ⟨⟨⟨hmφ, hf, hf', hs, hκ⟩, hl⟩, ⟨hm'φ, hs₂, hs₂', hf₂, hκ₂⟩, hl'⟩ hm t ht
  -- The trajectory goes from `p` to `r`, so it avoids the stable and unstable sets of `q`.
  have hm0 : (φ.splitCoord (φ.coord (φ.toChart m))).snd ≠ 0 := fun h0 ↦
    (Flow.disjoint_stableSet hqr).ne_of_mem (hl h0) hm.2 rfl
  have hm'0 : (φ.splitCoord (φ.coord (φ.toChart m'))).fst ≠ 0 := fun h0 ↦
    (Flow.disjoint_unstableSet hpq).ne_of_mem
      (ht ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hm.1) (hl' h0) rfl
  exact ⟨norm_pos_iff.1 hf, hm0, (hX.splitPassage_splitEntryTime_eq_splitExitTime_of_lt_div φ hφ hε
    hε₂ hmφ (norm_pos_iff.1 hf) hf' hm0 hs hm'φ (norm_pos_iff.1 hs₂) hs₂' hm'0 hf₂ hκ hκ₂
    (hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hpr hm) ht).2⟩

/-! ### The reading of three points of a trajectory in the two boxes -/

/-- **Points of a trajectory on three levels.** The triples of points of one trajectory from `p` to
`q`, on the levels `a`, `b` and `c` of `f`. -/
public def levelTriples (hX : IsAdaptedPseudoGradient f X) (p q : M) (a b c : ℝ) :
    Set (M × M × M) :=
  {m | m.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∧ (∃ t, hX.flow t m.1 = m.2.1) ∧
    (∃ t, hX.flow t m.1 = m.2.2) ∧ f m.1 = a ∧ f m.2.1 = b ∧ f m.2.2 = c}

@[simp]
public theorem mem_levelTriples {p q : M} {a b c : ℝ} {m : M × M × M} :
    m ∈ hX.levelTriples p q a b c ↔
      m.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∧ (∃ t, hX.flow t m.1 = m.2.1) ∧
        (∃ t, hX.flow t m.1 = m.2.2) ∧ f m.1 = a ∧ f m.2.1 = b ∧ f m.2.2 = c :=
  Iff.rfl

/-- The entrance point of the model orbit of `m` into the Euclidean box of radius `ε`. -/
private noncomputable def euclideanEntry {q : M} (φ : MorseChart E f q) (ε : ℝ) (m : M) :
    WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1}) :=
  splitQuadraticFlow (splitEntryTime ε (φ.euclideanSplitCoord m)) (φ.euclideanSplitCoord m)

/-- The exit point of the model orbit of `m` from the Euclidean box of radius `ε`. -/
private noncomputable def euclideanExit {q : M} (φ : MorseChart E f q) (ε : ℝ) (m : M) :
    WithLp 2 (EuclideanSpace ℝ {i // φ.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ.weight i = 1}) :=
  splitQuadraticFlow (splitExitTime ε (φ.euclideanSplitCoord m)) (φ.euclideanSplitCoord m)

/-- The exit point of the model orbit of `m` from the box of radius `δ`, for the sup norms. -/
private noncomputable def boxExit {q : M} (φ : MorseChart E f q) (δ : ℝ) (m : M) :
    WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) :=
  splitQuadraticFlow (splitExitTime δ (φ.splitCoord (φ.coord (φ.toChart m))))
    (φ.splitCoord (φ.coord (φ.toChart m)))

/-- The two Morse boxes at a trajectory from `p` to `q₃` broken at `q₁` and `q₂`: it enters the
first box, Euclidean of radius `ε`, at `y₁` and leaves it at `y₂`; the flow at time `T` carries `y₂`
to the entrance into the second box, of radius `δ` for the sup norms, which it leaves at `y₄`. -/
private structure TwiceBrokenBoxes (hX : IsAdaptedPseudoGradient f X) {q₁ q₂ : M} (p q₃ : M)
    (φ₁ : MorseChart E f q₁) (φ₂ : MorseChart E f q₂) (ε δ T : ℝ) (y₁ y₂ y₄ : M) : Prop where
  pq₁ : p ≠ q₁
  pq₂ : p ≠ q₂
  pq₃ : p ≠ q₃
  q₁q₃ : q₁ ≠ q₃
  q₂q₃ : q₂ ≠ q₃
  linear₁ : ∀ y ∈ φ₁.toChart.source, φ₁.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₁.toChart y (X y)) =
    fun i ↦ -(φ₁.weight i * φ₁.coord (φ₁.toChart y) i)
  linear₂ : ∀ y ∈ φ₂.toChart.source, φ₂.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ₂.toChart y (X y)) =
    fun i ↦ -(φ₂.weight i * φ₂.coord (φ₂.toChart y) i)
  ε_pos : 0 < ε
  δ_pos : 0 < δ
  box₁ : ∀ z, ‖z‖ ≤ 2 * ε → φ₁.coord.symm z ∈ φ₁.toChart.target
  box₂ : ∀ z, ‖z‖ ≤ 2 * δ → φ₂.coord.symm z ∈ φ₂.toChart.target
  mem₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁
  source₁ : y₁ ∈ φ₁.toChart.source
  local₁ : ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.stableSet q₁ ↔
    (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).snd = 0
  norm₁ : ‖(φ₁.euclideanSplitCoord y₁).fst‖ = ε
  mem₂ : y₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂
  source₂ : y₂ ∈ φ₁.toChart.source
  local₂ : ∀ᶠ w in 𝓝 y₂, w ∈ hX.flow.unstableSet q₁ ↔
    (φ₁.splitCoord (φ₁.coord (φ₁.toChart w))).fst = 0
  norm₂ : ‖(φ₁.euclideanSplitCoord y₂).snd‖ = ε
  source₃ : hX.flow T y₂ ∈ φ₂.toChart.source
  local₃ : ∀ᶠ w in 𝓝 (hX.flow T y₂), w ∈ hX.flow.stableSet q₂ ↔
    (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd = 0
  norm₃ : ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T y₂)))).fst‖ = δ
  mem₄ : y₄ ∈ hX.flow.unstableSet q₂ ∩ hX.flow.stableSet q₃
  source₄ : y₄ ∈ φ₂.toChart.source
  local₄ : ∀ᶠ w in 𝓝 y₄, w ∈ hX.flow.unstableSet q₂ ↔
    (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst = 0
  norm₄ : ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).snd‖ = δ

namespace TwiceBrokenBoxes

variable {p q₁ q₂ q₃ : M} {φ₁ : MorseChart E f q₁} {φ₂ : MorseChart E f q₂} {ε δ T : ℝ}
  {y₁ y₂ y₄ : M} (B : TwiceBrokenBoxes hX p q₃ φ₁ φ₂ ε δ T y₁ y₂ y₄)

include B

private theorem snd₁ : (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₁))).snd = 0 :=
  B.local₁.self_of_nhds.1 B.mem₁.2

private theorem fst₂ : (φ₁.splitCoord (φ₁.coord (φ₁.toChart y₂))).fst = 0 :=
  B.local₂.self_of_nhds.1 B.mem₂.1

private theorem mem₃ : hX.flow T y₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂ :=
  hX.flow.isInvariant_unstableSet_inter_stableSet q₁ q₂ T B.mem₂

private theorem snd₃ : (φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T y₂)))).snd = 0 :=
  B.local₃.self_of_nhds.1 B.mem₃.2

private theorem fst₄ : (φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄))).fst = 0 :=
  B.local₄.self_of_nhds.1 B.mem₄.1

/-- The contracting Euclidean coordinate of the exit point `y₂` vanishes. -/
private theorem fst_euclideanSplitCoord₂ : (φ₁.euclideanSplitCoord y₂).fst = 0 := by
  rw [φ₁.fst_euclideanSplitCoord, B.fst₂, WithLp.toLp_zero]

/-- The expanding Euclidean coordinate of the entrance point `y₁` vanishes. -/
private theorem snd_euclideanSplitCoord₁ : (φ₁.euclideanSplitCoord y₁).snd = 0 := by
  rw [φ₁.snd_euclideanSplitCoord, B.snd₁, WithLp.toLp_zero]

/-- The point `y₂` is its own exit point from the first box. -/
private theorem euclideanExit₂ : euclideanExit φ₁ ε y₂ = φ₁.euclideanSplitCoord y₂ := by
  rw [euclideanExit, splitExitTime_eq_zero B.norm₂, Flow.map_zero_apply]

/-- The point `y₁` is its own entrance point into the first box. -/
private theorem euclideanEntry₁ : euclideanEntry φ₁ ε y₁ = φ₁.euclideanSplitCoord y₁ := by
  rw [euclideanEntry, splitEntryTime_eq_zero B.norm₁, Flow.map_zero_apply]

/-- The entrance into the second box of the exit point `y₂`. -/
private theorem secondBoxEntry₂ : hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε y₂) =
    φ₂.splitCoord (φ₂.coord (φ₂.toChart (hX.flow T y₂))) := by
  rw [B.euclideanExit₂, secondBoxEntry_def, φ₁.ofEuclideanSplitCoord_euclideanSplitCoord B.source₂,
    splitEntryTime_eq_zero B.norm₃, Flow.map_zero_apply]

/-- The point `y₄` is its own exit point from the second box. -/
private theorem boxExit₄ :
    boxExit φ₂ δ y₄ = φ₂.splitCoord (φ₂.coord (φ₂.toChart y₄)) := by
  rw [boxExit, splitExitTime_eq_zero B.norm₄, Flow.map_zero_apply]

private theorem snd_euclideanSplitCoord₂_ne : (φ₁.euclideanSplitCoord y₂).snd ≠ 0 :=
  norm_ne_zero_iff.1 (B.norm₂.trans_ne B.ε_pos.ne')

private theorem fst_euclideanSplitCoord₁_ne : (φ₁.euclideanSplitCoord y₁).fst ≠ 0 :=
  norm_ne_zero_iff.1 (B.norm₁.trans_ne B.ε_pos.ne')

/-- The exit time is continuous at the split coordinates of the exit point `y₂`. -/
private theorem continuousAt_splitExitTime₂ :
    ContinuousAt (splitExitTime (Eₛ := EuclideanSpace ℝ {i // φ₁.weight i = 1}) ε)
      (φ₁.euclideanSplitCoord y₂) := by
  have h := norm_pos_iff.2 B.snd_euclideanSplitCoord₂_ne
  simp only [funext (splitExitTime_def (Eₛ := EuclideanSpace ℝ {i // φ₁.weight i = 1})
    (Eᵤ := EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) ε)]
  exact (continuousAt_const.div (WithLp.continuous_snd 2 _ _).norm.continuousAt h.ne').log
    (div_pos B.ε_pos h).ne'

/-- The entry time is continuous at the split coordinates of the entrance point `y₁`. -/
private theorem continuousAt_splitEntryTime₁ :
    ContinuousAt (splitEntryTime (Eᵤ := EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) ε)
      (φ₁.euclideanSplitCoord y₁) := by
  have h := norm_pos_iff.2 B.fst_euclideanSplitCoord₁_ne
  simp only [funext (splitEntryTime_def (Eₛ := EuclideanSpace ℝ {i // φ₁.weight i = 1})
    (Eᵤ := EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) ε)]
  exact ((WithLp.continuous_fst 2 _ _).norm.continuousAt.div_const ε).log (div_pos h B.ε_pos).ne'

/-- Near `y₂`, the exit point from the first box is a point of the orbit of `X`. -/
private theorem eventually_flow_euclideanExit :
    ∀ᶠ m in 𝓝 y₂, hX.flow (splitExitTime ε (φ₁.euclideanSplitCoord m)) m =
      φ₁.ofEuclideanSplitCoord (euclideanExit φ₁ ε m) :=
  hX.eventually_flow_eq_ofEuclideanSplitCoord φ₁ B.linear₁ B.ε_pos B.box₁ B.source₂
    (by rw [B.fst_euclideanSplitCoord₂, norm_zero]; exact B.ε_pos.le) B.norm₂.le
    B.continuousAt_splitExitTime₂ (splitExitTime_eq_zero B.norm₂)

/-- Near `y₁`, the entrance point into the first box is a point of the orbit of `X`. -/
private theorem eventually_flow_euclideanEntry :
    ∀ᶠ m in 𝓝 y₁, hX.flow (splitEntryTime ε (φ₁.euclideanSplitCoord m)) m =
      φ₁.ofEuclideanSplitCoord (euclideanEntry φ₁ ε m) :=
  hX.eventually_flow_eq_ofEuclideanSplitCoord φ₁ B.linear₁ B.ε_pos B.box₁ B.source₁ B.norm₁.le
    (by rw [B.snd_euclideanSplitCoord₁, norm_zero]; exact B.ε_pos.le)
    B.continuousAt_splitEntryTime₁ (splitEntryTime_eq_zero B.norm₁)

/-- The exit point from the first box is continuous near `y₂`. -/
private theorem eventually_continuousAt_euclideanExit :
    ∀ᶠ m in 𝓝 y₂, ContinuousAt (euclideanExit φ₁ ε) m := by
  have hsnd : ContinuousAt (fun m ↦ (φ₁.euclideanSplitCoord m).snd) y₂ :=
    (WithLp.continuous_snd 2 _ _).continuousAt.comp (φ₁.continuousAt_euclideanSplitCoord B.source₂)
  filter_upwards [φ₁.toChart.open_source.mem_nhds B.source₂,
    hsnd.eventually_ne B.snd_euclideanSplitCoord₂_ne] with m hm hm'
  exact φ₁.continuousAt_splitQuadraticFlow_splitExitTime_euclideanSplitCoord B.ε_pos hm hm'

/-- The entrance point into the first box is continuous near `y₁`. -/
private theorem eventually_continuousAt_euclideanEntry :
    ∀ᶠ m in 𝓝 y₁, ContinuousAt (euclideanEntry φ₁ ε) m := by
  have hfst : ContinuousAt (fun m ↦ (φ₁.euclideanSplitCoord m).fst) y₁ :=
    (WithLp.continuous_fst 2 _ _).continuousAt.comp (φ₁.continuousAt_euclideanSplitCoord B.source₁)
  filter_upwards [φ₁.toChart.open_source.mem_nhds B.source₁,
    hfst.eventually_ne B.fst_euclideanSplitCoord₁_ne] with m hm hm'
  exact φ₁.continuousAt_splitQuadraticFlow_splitEntryTime_euclideanSplitCoord B.ε_pos hm hm'

/-- Near the split coordinates of `y₂`, the point carried from the first box to the second is
continuous, it lies in the second chart and its contracting coordinate there is nonzero. -/
private theorem eventually_continuousAt_flow_ofEuclideanSplitCoord :
    ∀ᶠ a in 𝓝 (φ₁.euclideanSplitCoord y₂),
      ContinuousAt (fun a ↦ hX.flow T (φ₁.ofEuclideanSplitCoord a)) a ∧
      hX.flow T (φ₁.ofEuclideanSplitCoord a) ∈ φ₂.toChart.source ∧
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart
        (hX.flow T (φ₁.ofEuclideanSplitCoord a))))).fst ≠ 0 := by
  have hc {a : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1})} (h₁ : ‖a.fst‖ ≤ 2 * ε) (h₂ : ‖a.snd‖ ≤ 2 * ε) :
      ContinuousAt (fun a ↦ hX.flow T (φ₁.ofEuclideanSplitCoord a)) a :=
    (hX.contMDiff_flow_apply T).continuous.continuousAt.comp
      (φ₁.continuousAt_ofEuclideanSplitCoord B.box₁ h₁ h₂)
  have h₁ : ‖(φ₁.euclideanSplitCoord y₂).fst‖ < 2 * ε := by
    rw [B.fst_euclideanSplitCoord₂, norm_zero]
    linarith [B.ε_pos]
  have h₂ : ‖(φ₁.euclideanSplitCoord y₂).snd‖ < 2 * ε := by linarith [B.norm₂, B.ε_pos]
  have hy := hc h₁.le h₂.le
  have hy₀ : hX.flow T (φ₁.ofEuclideanSplitCoord (φ₁.euclideanSplitCoord y₂)) = hX.flow T y₂ := by
    rw [φ₁.ofEuclideanSplitCoord_euclideanSplitCoord B.source₂]
  have hfst : ContinuousAt (fun w ↦ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst)
      (hX.flow T y₂) :=
    (WithLp.continuous_fst 2 _ _).continuousAt.comp
      (φ₂.continuousAt_splitCoord_coord_toChart B.source₃)
  have hgood : ∀ᶠ w in 𝓝 (hX.flow T y₂), w ∈ φ₂.toChart.source ∧
      (φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst ≠ 0 :=
    (φ₂.toChart.open_source.eventually_mem B.source₃).and
      (hfst.eventually_ne (norm_ne_zero_iff.1 (B.norm₃.trans_ne B.δ_pos.ne')))
  rw [← hy₀] at hgood
  filter_upwards [(WithLp.continuous_fst 2 _ _).norm.continuousAt.eventually (gt_mem_nhds h₁),
    (WithLp.continuous_snd 2 _ _).norm.continuousAt.eventually (gt_mem_nhds h₂),
    hy.eventually hgood] with a ha₁ ha₂ ha₃
  exact ⟨hc ha₁.le ha₂.le, ha₃⟩

/-- The entrance into the second box is continuous near the split coordinates of `y₂`. -/
private theorem eventually_continuousAt_secondBoxEntry :
    ∀ᶠ a in 𝓝 (φ₁.euclideanSplitCoord y₂),
      ContinuousAt (hX.secondBoxEntry φ₁ φ₂ δ T) a := by
  filter_upwards [B.eventually_continuousAt_flow_ofEuclideanSplitCoord] with a ⟨h₁, h₂, h₃⟩
  simp only [funext (hX.secondBoxEntry_def φ₁ φ₂ δ T)]
  exact (φ₂.continuousAt_splitQuadraticFlow_splitEntryTime B.δ_pos h₂ h₃).comp
    (f := fun a ↦ hX.flow T (φ₁.ofEuclideanSplitCoord a)) h₁

/-- The exit point from the second box is continuous near `y₄`. -/
private theorem eventually_continuousAt_boxExit :
    ∀ᶠ m in 𝓝 y₄, ContinuousAt (boxExit φ₂ δ) m := by
  have hsnd : ContinuousAt (fun m ↦ (φ₂.splitCoord (φ₂.coord (φ₂.toChart m))).snd) y₄ :=
    (WithLp.continuous_snd 2 _ _).continuousAt.comp
      (φ₂.continuousAt_splitCoord_coord_toChart B.source₄)
  filter_upwards [φ₂.toChart.open_source.mem_nhds B.source₄,
    hsnd.eventually_ne (norm_ne_zero_iff.1 (B.norm₄.trans_ne B.δ_pos.ne'))] with m hm hm'
  exact φ₂.continuousAt_splitQuadraticFlow_splitExitTime B.δ_pos hm hm'

/-- **The relations in the first box.** Let `m` be three points of a trajectory from `p` to `q₃`,
near `y₁`, `y₂` and `y₄`. Let `b` be the entrance point of the first one into the first box, `a` the
exit point of the second one from it, and `r = ‖a.fst‖ / ε`. Then `r ≠ 0`, `a.fst = r • b.fst` and
`b.snd = r • a.snd`. -/
private theorem eventually_relations_fst :
    ∀ᶠ m in 𝓝 (y₁, y₂, y₄), m ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄) →
      (euclideanExit φ₁ ε m.2.1).fst ≠ 0 ∧
      (euclideanExit φ₁ ε m.2.1).fst =
        (‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε) • (euclideanEntry φ₁ ε m.1).fst ∧
      (euclideanEntry φ₁ ε m.1).snd =
        (‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε) • (euclideanExit φ₁ ε m.2.1).snd := by
  have hf₁ := B.fst_euclideanSplitCoord₁_ne
  have hs₂ := B.snd_euclideanSplitCoord₂_ne
  have hn₁ := (PiLp.norm_ofLp_le (φ₁.euclideanSplitCoord y₁).fst).trans B.norm₁.le
  have hn₂ := (PiLp.norm_ofLp_le (φ₁.euclideanSplitCoord y₂).snd).trans B.norm₂.le
  rw [φ₁.fst_euclideanSplitCoord] at hf₁ hn₁
  rw [φ₁.snd_euclideanSplitCoord] at hs₂ hn₂
  have hc := eventually_splitPassage_eq φ₁ B.linear₁ B.ε_pos B.box₁ B.pq₁ B.q₁q₃ B.pq₃ B.source₁
    (B.local₁.mono fun _ h ↦ h.2) B.snd₁ (fun h ↦ hf₁ (by rw [h, WithLp.toLp_zero])) hn₁ B.source₂
    (B.local₂.mono fun _ h ↦ h.2) B.fst₂ (fun h ↦ hs₂ (by rw [h, WithLp.toLp_zero])) hn₂
  have hp : Tendsto (fun m : M × M × M ↦ (m.1, m.2.1)) (𝓝 (y₁, y₂, y₄)) (𝓝 (y₁, y₂)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [hp.eventually hc] with m hm
  rintro ⟨hmpq, ⟨t, ht⟩, -⟩
  obtain ⟨hne₁, hne₂, hpass⟩ := hm hmpq t ht
  obtain ⟨s, hs⟩ := φ₁.exists_splitQuadraticFlow_euclideanSplitCoord_eq hpass
  have hne₁' : (φ₁.euclideanSplitCoord m.1).fst ≠ 0 := fun h ↦ hne₁ (by
    rw [φ₁.fst_euclideanSplitCoord, WithLp.toLp_eq_zero] at h; exact h)
  have hne₂' : (φ₁.euclideanSplitCoord m.1).snd ≠ 0 := fun h ↦ hne₂ (by
    rw [φ₁.snd_euclideanSplitCoord, WithLp.toLp_eq_zero] at h; exact h)
  have hexit : euclideanExit φ₁ ε m.2.1 = splitQuadraticFlow
      (splitExitTime ε (φ₁.euclideanSplitCoord m.1)) (φ₁.euclideanSplitCoord m.1) := by
    rw [euclideanExit, hs, splitQuadraticFlow_splitExitTime_splitQuadraticFlow B.ε_pos.ne' hne₂']
  rw [hexit]
  exact splitExit_eq_smul_splitEntry B.ε_pos hne₁' hne₂'

/-- The point carried to the second box from the exit point of `m` tends to the entrance point of
the broken trajectory as `m` tends to `y₂`. -/
private theorem tendsto_flow_ofEuclideanSplitCoord_euclideanExit :
    Tendsto (fun m ↦ hX.flow T (φ₁.ofEuclideanSplitCoord (euclideanExit φ₁ ε m))) (𝓝 y₂)
      (𝓝 (hX.flow T y₂)) := by
  have h₁ := B.eventually_continuousAt_euclideanExit.self_of_nhds.tendsto
  have h₂ := B.eventually_continuousAt_flow_ofEuclideanSplitCoord.self_of_nhds.1.tendsto
  rw [B.euclideanExit₂] at h₁
  rw [φ₁.ofEuclideanSplitCoord_euclideanSplitCoord B.source₂] at h₂
  exact h₂.comp h₁

/-- **The relations in the second box.** For three points `m` of a trajectory from `p` to `q₃`, near
`y₁`, `y₂` and `y₄`, the passage map of the second box joins the entrance point of the exit point of
the second one from the first box to the exit point of the third one. -/
private theorem eventually_relations_snd :
    ∀ᶠ m in 𝓝 (y₁, y₂, y₄), m ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄) →
      (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1)).snd ≠ 0 ∧
      splitPassage δ (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1)) =
        boxExit φ₂ δ m.2.2 := by
  have hc := eventually_splitPassage_eq φ₂ B.linear₂ B.δ_pos B.box₂ B.pq₂ B.q₂q₃ B.pq₃ B.source₃
    (B.local₃.mono fun _ h ↦ h.2) B.snd₃ (norm_ne_zero_iff.1 (B.norm₃.trans_ne B.δ_pos.ne'))
    B.norm₃.le B.source₄ (B.local₄.mono fun _ h ↦ h.2) B.fst₄
    (norm_ne_zero_iff.1 (B.norm₄.trans_ne B.δ_pos.ne')) B.norm₄.le
  have hp : Tendsto (fun m : M × M × M ↦ m.2.1) (𝓝 (y₁, y₂, y₄)) (𝓝 y₂) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hp' : Tendsto (fun m : M × M × M ↦ m.2.2) (𝓝 (y₁, y₂, y₄)) (𝓝 y₄) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [((B.tendsto_flow_ofEuclideanSplitCoord_euclideanExit.comp hp).prodMk_nhds
    hp').eventually hc, hp.eventually B.eventually_flow_euclideanExit] with m hm hm'
  rintro ⟨hmpq, ⟨t, ht⟩, ⟨t', ht'⟩, -⟩
  simp only [Function.comp_apply] at hm
  -- The carried point lies on the trajectory.
  set w := hX.flow T (φ₁.ofEuclideanSplitCoord (euclideanExit φ₁ ε m.2.1))
  have hwm : w = hX.flow (T + (splitExitTime ε (φ₁.euclideanSplitCoord m.2.1) + t)) m.1 := by
    rw [Flow.map_add, Flow.map_add, ht, hm']
  obtain ⟨-, hne, hpass⟩ := hm (hwm ▸ hX.flow.isInvariant_unstableSet_inter_stableSet p q₃ _ hmpq)
    (t' - (T + (splitExitTime ε (φ₁.euclideanSplitCoord m.2.1) + t)))
    (by rw [hwm, ← Flow.map_add, sub_add_cancel, ht'])
  rw [secondBoxEntry_def]
  refine ⟨?_, hpass⟩
  rw [← norm_ne_zero_iff, norm_snd_splitQuadraticFlow]
  exact mul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hne)

/-- **The point on the middle level.** Near the split coordinates of `y₂`, every exit point `a` of
the first box is the exit point of a point `κ a` of its orbit on the level of `y₂`, which depends
continuously on `a`. -/
private theorem exists_continuousAt_levelPoint :
    ∃ κ : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
        EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) → M,
      ContinuousAt κ (φ₁.euclideanSplitCoord y₂) ∧ κ (φ₁.euclideanSplitCoord y₂) = y₂ ∧
      ∀ᶠ a in 𝓝 (φ₁.euclideanSplitCoord y₂), ‖a.snd‖ = ε →
        (∃ s, hX.flow s (φ₁.ofEuclideanSplitCoord a) = κ a) ∧ f (κ a) = f y₂ ∧
          euclideanExit φ₁ ε (κ a) = a := by
  have hε := B.ε_pos
  obtain ⟨τ, hτ, hτ₀, hτe⟩ := exists_continuous_exp_sub_exp_eq_neg_one
  have h₁ : ‖(φ₁.euclideanSplitCoord y₂).fst‖ < 2 * ε := by
    rw [B.fst_euclideanSplitCoord₂, norm_zero]
    linarith
  have h₂ : ‖(φ₁.euclideanSplitCoord y₂).snd‖ < 2 * ε := by linarith [B.norm₂]
  -- The time from the exit face to the level, small near the split coordinates of `y₂`.
  set σ : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
    EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) → ℝ := fun a ↦ τ (‖a.fst‖ / ε)
  have hσ : Continuous σ := hτ.comp ((WithLp.continuous_fst 2 _ _).norm.div_const ε)
  have hσ₀ : σ (φ₁.euclideanSplitCoord y₂) = 0 := by
    simp only [σ]
    rw [B.fst_euclideanSplitCoord₂, norm_zero, zero_div, hτ₀]
  obtain ⟨η, hη, hstay⟩ := exists_forall_abs_lt_norm_splitQuadraticFlow_le h₁ h₂
  have hση : ∀ᶠ a in 𝓝 (φ₁.euclideanSplitCoord y₂), |σ a| < η :=
    hσ.abs.continuousAt.eventually (gt_mem_nhds (by beta_reduce; rwa [hσ₀, abs_zero]))
  have hflow : Continuous fun a ↦ splitQuadraticFlow (σ a) a :=
    splitQuadraticFlow.continuous hσ continuous_id
  refine ⟨fun a ↦ φ₁.ofEuclideanSplitCoord (splitQuadraticFlow (σ a) a), ?_, ?_, ?_⟩
  · refine ContinuousAt.comp (g := φ₁.ofEuclideanSplitCoord) ?_ hflow.continuousAt
    rw [hσ₀, Flow.map_zero_apply]
    exact φ₁.continuousAt_ofEuclideanSplitCoord B.box₁ h₁.le h₂.le
  · beta_reduce
    rw [hσ₀, Flow.map_zero_apply, φ₁.ofEuclideanSplitCoord_euclideanSplitCoord B.source₂]
  filter_upwards [hstay, hση] with a ha haη haε
  obtain ⟨hb₁, hb₂⟩ := ha (σ a) haη
  have hne : a.snd ≠ 0 := norm_ne_zero_iff.1 (haε.trans_ne hε.ne')
  refine ⟨⟨σ a, hX.flow_ofEuclideanSplitCoord φ₁ B.linear₁ B.box₁ fun s hs ↦
    ha s (lt_of_le_of_lt (by simpa using abs_sub_left_of_mem_uIcc hs) haη)⟩, ?_, ?_⟩
  · -- Both points are at height `-ε² / 2` below `q₁`.
    have hy : f y₂ = f q₁ + 2⁻¹ * (0 - ε ^ 2) := by
      have h := φ₁.apply_ofEuclideanSplitCoord B.box₁ h₁.le h₂.le
      rwa [φ₁.ofEuclideanSplitCoord_euclideanSplitCoord B.source₂, B.fst_euclideanSplitCoord₂,
        B.norm₂, norm_zero, zero_pow two_ne_zero] at h
    have h := hτe (‖a.fst‖ / ε)
    rw [φ₁.apply_ofEuclideanSplitCoord B.box₁ hb₁ hb₂, hy, norm_fst_splitQuadraticFlow,
      norm_snd_splitQuadraticFlow, haε]
    field_simp at h
    linear_combination h / 2
  · rw [euclideanExit, φ₁.euclideanSplitCoord_ofEuclideanSplitCoord B.box₁ hb₁ hb₂,
      splitQuadraticFlow_splitExitTime_splitQuadraticFlow hε.ne' hne, splitExitTime_eq_zero haε,
      Flow.map_zero_apply]

/-- **The passage through the second box.** If an exit point `a` of the first box, near the split
coordinates of `y₂`, enters the second box at a point which the passage map joins to the exit point
of `w'`, near `y₄`, then `w'` lies on the orbit of the point with split coordinates `a`. -/
private theorem eventually_exists_flow_eq_of_splitPassage_eq :
    ∀ᶠ z in 𝓝 (φ₁.euclideanSplitCoord y₂, y₄),
      hX.secondBoxEntry φ₁ φ₂ δ T z.1 ∈ (splitPassage δ).source →
      splitPassage δ (hX.secondBoxEntry φ₁ φ₂ δ T z.1) = boxExit φ₂ δ z.2 →
        ∃ s, hX.flow s (φ₁.ofEuclideanSplitCoord z.1) = z.2 := by
  have hδ := B.δ_pos
  have hcont {w : M} (hw : w ∈ φ₂.toChart.source) :
      ContinuousAt (fun w ↦ ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst‖) w ∧
        ContinuousAt (fun w ↦ ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd‖) w :=
    ⟨(WithLp.continuous_fst 2 _ _).norm.continuousAt.comp
        (φ₂.continuousAt_splitCoord_coord_toChart hw),
      (WithLp.continuous_snd 2 _ _).norm.continuousAt.comp
        (φ₂.continuousAt_splitCoord_coord_toChart hw)⟩
  -- Near the entrance point and the exit point, the orbit of `X` is the model orbit.
  have hent : ∀ᶠ w in 𝓝 (hX.flow T y₂), w ∈ φ₂.toChart.source ∧
      ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst‖ < 2 * δ ∧
      ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd‖ < δ :=
    (φ₂.toChart.open_source.eventually_mem B.source₃).and <|
      ((hcont B.source₃).1.eventually (gt_mem_nhds (by linarith [B.norm₃]))).and <|
        (hcont B.source₃).2.eventually (gt_mem_nhds (by beta_reduce; rwa [B.snd₃, norm_zero]))
  have hexi : ∀ᶠ w in 𝓝 y₄, w ∈ φ₂.toChart.source ∧
      ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).fst‖ < δ ∧
      ‖(φ₂.splitCoord (φ₂.coord (φ₂.toChart w))).snd‖ < 2 * δ :=
    (φ₂.toChart.open_source.eventually_mem B.source₄).and <|
      ((hcont B.source₄).1.eventually (gt_mem_nhds
        (by beta_reduce; rwa [B.fst₄, norm_zero]))).and <|
        (hcont B.source₄).2.eventually (gt_mem_nhds (by linarith [B.norm₄]))
  have hy₀ : hX.flow T (φ₁.ofEuclideanSplitCoord (φ₁.euclideanSplitCoord y₂)) = hX.flow T y₂ := by
    rw [φ₁.ofEuclideanSplitCoord_euclideanSplitCoord B.source₂]
  rw [← hy₀] at hent
  filter_upwards [(B.eventually_continuousAt_flow_ofEuclideanSplitCoord.self_of_nhds.1.eventually
    hent).prodMk_nhds hexi] with ⟨a, w'⟩ ⟨⟨hwφ, hw₁, hw₂⟩, hw'φ, hw'₁, hw'₂⟩ hsrc hpass
  have hin := hX.flow_splitEntryTime_of_norm_lt φ₂ B.linear₂ hδ B.box₂ hwφ hw₁ hw₂
  have hout := hX.flow_splitExitTime_of_norm_lt φ₂ B.linear₂ hδ B.box₂ hw'φ hw'₁ hw'₂
  have hthrough := hX.flow_splitExitTime φ₂ B.linear₂ (fun z hz ↦ B.box₂ z (by linarith)) hsrc
  rw [hpass, boxExit, ← hout, secondBoxEntry_def, ← hin] at hthrough
  have h := congrArg
    (hX.flow (-splitExitTime δ (φ₂.splitCoord (φ₂.coord (φ₂.toChart w'))))) hthrough
  rw [Flow.map_neg_apply_map, ← Flow.map_add, ← Flow.map_add, ← Flow.map_add] at h
  exact ⟨_, h⟩

/-- **The passage through the first box.** If the entrance point of `w`, near `y₁`, into the first
box is `(r⁻¹ • a.fst, r • a.snd)`, where `0 < r ≤ 1` and `‖a.fst‖ = r ε`, `‖a.snd‖ = ε`, then the
point with split coordinates `a` lies on the orbit of `w`. -/
private theorem eventually_exists_flow_eq_of_euclideanEntry_eq :
    ∀ᶠ w in 𝓝 y₁, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ a : WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
        EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}), ‖a.fst‖ = r * ε → ‖a.snd‖ = ε →
      euclideanEntry φ₁ ε w = WithLp.toLp 2 (r⁻¹ • a.fst, r • a.snd) →
        ∃ s, hX.flow s w = φ₁.ofEuclideanSplitCoord a := by
  have hε := B.ε_pos
  filter_upwards [B.eventually_flow_euclideanEntry] with w hw r hr hr₁ a ha₁ ha₂ hb
  set b := euclideanEntry φ₁ ε w
  have hba : splitQuadraticFlow (-Real.log r) b = a := by
    rw [hb]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp [Real.exp_log hr, smul_smul, hr.ne']
    · simp [Real.exp_neg, Real.exp_log hr, smul_smul, hr.ne']
  have hb₁ : ‖b.fst‖ ≤ ε := by
    rw [hb, WithLp.toLp_fst, norm_smul, ha₁, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_cancel_left₀ hr.ne']
  have h := hX.flow_ofEuclideanSplitCoord φ₁ B.linear₁ (ε := ε)
    (fun z hz ↦ B.box₁ z (by linarith)) (a := b) (t := -Real.log r) fun s hs ↦ by
      rw [uIcc_of_le (neg_nonneg.2 (Real.log_nonpos hr.le hr₁))] at hs
      exact norm_fst_le_and_norm_snd_le_splitQuadraticFlow hb₁ (by rw [hba, ha₂]) hs
  rw [hba, ← hw, ← Flow.map_add] at h
  exact ⟨_, h⟩

/-- **Realization.** Let `W` be a neighbourhood of `(y₁, y₂, y₄)`. Let `w ∈ W^u(p)`, `w' ∈ W^s(q₃)`
and `a` be close to `y₁`, to `y₄` and to the split coordinates of `y₂`, on the levels of `y₁` and
`y₄` and with `‖a.snd‖ = ε`, `a.fst ≠ 0`. If the first box joins the entrance point of `w` to `a`
and the second one the entrance point of `a` to the exit point of `w'`, then `w` and `w'` are points
of a trajectory from `p` to `q₃` with exit point `a` from the first box, whose three level points
lie in `W`. -/
private theorem exists_mem_levelTriples {W : Set (M × M × M)} (hW : W ∈ 𝓝 (y₁, y₂, y₄)) :
    ∃ U ∈ 𝓝 y₁, ∃ A ∈ 𝓝 (φ₁.euclideanSplitCoord y₂), ∃ V ∈ 𝓝 y₄,
      ∀ w ∈ U, ∀ a ∈ A, ∀ w' ∈ V, ∀ r : ℝ, w ∈ hX.flow.unstableSet p → f w = f y₁ →
        w' ∈ hX.flow.stableSet q₃ → f w' = f y₄ → 0 < r → ‖a.fst‖ = r * ε → ‖a.snd‖ = ε →
        euclideanEntry φ₁ ε w = WithLp.toLp 2 (r⁻¹ • a.fst, r • a.snd) →
        hX.secondBoxEntry φ₁ φ₂ δ T a ∈ (splitPassage δ).source →
        splitPassage δ (hX.secondBoxEntry φ₁ φ₂ δ T a) = boxExit φ₂ δ w' →
          ∃ m ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄) ∩ W,
            m.1 = w ∧ euclideanExit φ₁ ε m.2.1 = a ∧ m.2.2 = w' := by
  have hε := B.ε_pos
  obtain ⟨κ, hκ, hκ₀, hκa⟩ := B.exists_continuousAt_levelPoint
  obtain ⟨U₁, hU₁, W', hW', hUW⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨W₂, hW₂, V₁, hV₁, hWV⟩ := mem_nhds_prod_iff.1 hW'
  obtain ⟨A₁, hA₁, V₂, hV₂, hAV⟩ :=
    mem_nhds_prod_iff.1 B.eventually_exists_flow_eq_of_splitPassage_eq
  have hfst : ∀ᶠ a in 𝓝 (φ₁.euclideanSplitCoord y₂), ‖a.fst‖ < ε :=
    (WithLp.continuous_fst 2 _ _).norm.continuousAt.eventually (gt_mem_nhds (by
      beta_reduce; rwa [B.fst_euclideanSplitCoord₂, norm_zero]))
  refine ⟨_, inter_mem hU₁ B.eventually_exists_flow_eq_of_euclideanEntry_eq, _,
    inter_mem (inter_mem hA₁ hfst) (inter_mem hκa (hκ.preimage_mem_nhds (by rwa [hκ₀]))), _,
    inter_mem hV₁ hV₂, ?_⟩
  rintro w ⟨hwU, hw⟩ a ⟨⟨haA, haε⟩, ha, haW⟩ w' ⟨hw'V, hw'₂⟩ r hwp hwf hw's hw'f hr har has hb
    hsrc hpass
  have hr₁ : r ≤ 1 := by
    have : r * ε < ε := har ▸ haε
    nlinarith
  obtain ⟨s₁, hs₁⟩ := hw r hr hr₁ a har has hb
  obtain ⟨⟨s₂, hs₂⟩, hκf, hκe⟩ := ha has
  obtain ⟨s₃, hs₃⟩ : ∃ s, hX.flow s (φ₁.ofEuclideanSplitCoord a) = w' :=
    hAV (mk_mem_prod haA hw'₂) hsrc hpass
  rw [← hs₁, ← Flow.map_add] at hs₂ hs₃
  have hw's' : w ∈ hX.flow.stableSet q₃ := (Flow.apply_mem_stableSet_iff _ _).1 (hs₃ ▸ hw's)
  exact ⟨(w, κ a, w'), ⟨⟨⟨hwp, hw's'⟩, ⟨_, hs₂⟩, ⟨_, hs₃⟩, hwf, hκf, hw'f⟩,
    hUW (mk_mem_prod hwU (hWV (mk_mem_prod haW hw'V)))⟩, rfl, hκe, rfl⟩

/-- **The reading near the broken trajectory.** Near `(y₁, y₂, y₄)`, the exit point of the second
level point from the first box has expanding coordinate of norm `ε`, and lies in the given
neighbourhood `A` of the split coordinates of `y₂`; all the readings are continuous; and the three
points lie in the two charts. -/
private theorem eventually_continuousAt_readings
    {A : Set (WithLp 2 (EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}))} (hA : A ∈ 𝓝 (φ₁.euclideanSplitCoord y₂)) :
    ∀ᶠ m : M × M × M in 𝓝 (y₁, y₂, y₄),
      (m.1 ∈ φ₁.toChart.source ∧ ContinuousAt (fun m : M × M × M ↦ euclideanEntry φ₁ ε m.1) m) ∧
      (m.2.1 ∈ φ₁.toChart.source ∧ euclideanExit φ₁ ε m.2.1 ∈ A ∧
        ‖(euclideanExit φ₁ ε m.2.1).snd‖ = ε ∧
        ContinuousAt (fun m : M × M × M ↦ euclideanExit φ₁ ε m.2.1) m ∧
        ContinuousAt (fun m : M × M × M ↦
          hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1)) m) ∧
      m.2.2 ∈ φ₂.toChart.source ∧ ContinuousAt (fun m : M × M × M ↦ boxExit φ₂ δ m.2.2) m := by
  have h₁ : ∀ᶠ w in 𝓝 y₁, w ∈ φ₁.toChart.source ∧ ContinuousAt (euclideanEntry φ₁ ε) w :=
    (φ₁.toChart.open_source.eventually_mem B.source₁).and B.eventually_continuousAt_euclideanEntry
  have h₄ : ∀ᶠ w in 𝓝 y₄, w ∈ φ₂.toChart.source ∧ ContinuousAt (boxExit φ₂ δ) w :=
    (φ₂.toChart.open_source.eventually_mem B.source₄).and B.eventually_continuousAt_boxExit
  have hexit := B.eventually_continuousAt_euclideanExit.self_of_nhds.tendsto
  rw [B.euclideanExit₂] at hexit
  have hsnd : ContinuousAt (fun m ↦ (φ₁.euclideanSplitCoord m).snd) y₂ :=
    (WithLp.continuous_snd 2 _ _).continuousAt.comp (φ₁.continuousAt_euclideanSplitCoord B.source₂)
  have h₂ : ∀ᶠ w in 𝓝 y₂, w ∈ φ₁.toChart.source ∧ euclideanExit φ₁ ε w ∈ A ∧
      ‖(euclideanExit φ₁ ε w).snd‖ = ε ∧ ContinuousAt (euclideanExit φ₁ ε) w ∧
      ContinuousAt (hX.secondBoxEntry φ₁ φ₂ δ T) (euclideanExit φ₁ ε w) := by
    filter_upwards [φ₁.toChart.open_source.eventually_mem B.source₂, hexit.eventually hA,
      hsnd.eventually_ne B.snd_euclideanSplitCoord₂_ne, B.eventually_continuousAt_euclideanExit,
      hexit.eventually B.eventually_continuousAt_secondBoxEntry] with w hw hwA hne hc hc'
    exact ⟨hw, hwA, norm_snd_splitQuadraticFlow_splitExitTime B.ε_pos hne, hc, hc'⟩
  filter_upwards [h₁.prodMk_nhds (h₂.prodMk_nhds h₄)] with
    ⟨m₁, m₂, m₄⟩ ⟨⟨hm₁, hc₁⟩, ⟨hm₂, hmA, hn, hc₂, hc₂'⟩, hm₄, hc₄⟩
  have hp₂ : ContinuousAt (fun m : M × M × M ↦ m.2.1) (m₁, m₂, m₄) :=
    Continuous.continuousAt (by fun_prop)
  have hc₂₁ : ContinuousAt (fun m : M × M × M ↦ euclideanExit φ₁ ε m.2.1) (m₁, m₂, m₄) :=
    ContinuousAt.comp (g := euclideanExit φ₁ ε) hc₂ hp₂
  exact ⟨⟨hm₁, ContinuousAt.comp (g := euclideanEntry φ₁ ε) hc₁ continuousAt_fst⟩,
    ⟨hm₂, hmA, hn, hc₂₁, ContinuousAt.comp (g := hX.secondBoxEntry φ₁ φ₂ δ T) hc₂' hc₂₁⟩, hm₄,
    ContinuousAt.comp (g := boxExit φ₂ δ) hc₄ (Continuous.continuousAt (by fun_prop))⟩

/-- **The relations in the limit.** Let `g` be the graph of the entrance trace of `W^u(p)` in the
first box near `y₁`. On the closure of the level triples near `(y₁, y₂, y₄)`, the three points are
on the levels of `y₁`, `y₂` and `y₄`, and the entrance point `b` of the first one and the exit point
`a` of the second one satisfy `b.snd = (‖a.fst‖ / ε) • a.snd` and `b.fst = g b.snd`. -/
private theorem forall_mem_closure_insert_levelTriples (hf : Continuous f) {s₀ : ℝ} (hs₀ : 0 < s₀)
    {g : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} → EuclideanSpace ℝ {i // φ₁.weight i = 1}}
    (hg : ContinuousOn g (closedBall 0 s₀)) (hg₀ : g 0 = (φ₁.euclideanSplitCoord y₁).fst)
    (hgr : ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.unstableSet p → f w = f y₁ →
      (euclideanEntry φ₁ ε w).fst = g (euclideanEntry φ₁ ε w).snd) :
    ∀ᶠ m in 𝓝 (y₁, y₂, y₄),
      m ∈ closure (insert (y₁, y₂, y₄) (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄))) →
      f m.1 = f y₁ ∧ f m.2.1 = f y₂ ∧ f m.2.2 = f y₄ ∧
      (euclideanEntry φ₁ ε m.1).snd =
        (‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε) • (euclideanExit φ₁ ε m.2.1).snd ∧
      (euclideanEntry φ₁ ε m.1).fst = g (euclideanEntry φ₁ ε m.1).snd := by
  have hb₀ : (euclideanEntry φ₁ ε y₁).snd = 0 := by
    rw [B.euclideanEntry₁, B.snd_euclideanSplitCoord₁]
  have hsmall : ∀ᶠ m : M × M × M in 𝓝 (y₁, y₂, y₄), ‖(euclideanEntry φ₁ ε m.1).snd‖ < s₀ := by
    have h : ContinuousAt (fun m : M × M × M ↦ ‖(euclideanEntry φ₁ ε m.1).snd‖) (y₁, y₂, y₄) :=
      (WithLp.continuous_snd 2 _ _).norm.continuousAt.comp
        (B.eventually_continuousAt_readings univ_mem).self_of_nhds.1.2
    exact h.eventually (gt_mem_nhds (by beta_reduce; rwa [hb₀, norm_zero]))
  obtain ⟨W, hW, hWo, hyW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem
    (B.eventually_continuousAt_readings univ_mem) B.eventually_relations_fst)
    (inter_mem hsmall (continuousAt_fst.eventually hgr)))
  have hb : ContinuousOn (fun m : M × M × M ↦ euclideanEntry φ₁ ε m.1) W :=
    continuousOn_of_forall_continuousAt fun m hm ↦ (hW hm).1.1.1.2
  have ha : ContinuousOn (fun m : M × M × M ↦ euclideanExit φ₁ ε m.2.1) W :=
    continuousOn_of_forall_continuousAt fun m hm ↦ (hW hm).1.1.2.1.2.2.2.1
  have hb₂ := (WithLp.continuous_snd 2 _ _).comp_continuousOn hb
  -- The relations hold at the broken trajectory and at the points of the trajectories near it.
  have hsnd := eqOn_closure_inter_of_isOpen hWo (hb₂.mono inter_subset_right)
    ((((WithLp.continuous_fst 2 _ _).comp_continuousOn ha).norm.div_const ε).smul
      ((WithLp.continuous_snd 2 _ _).comp_continuousOn ha) |>.mono inter_subset_right)
    (G := insert (y₁, y₂, y₄) (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄))) (by
      rintro m ⟨rfl | hm, hmW⟩
      · simp [hb₀, B.euclideanExit₂, B.fst_euclideanSplitCoord₂,
          -MorseChart.fst_euclideanSplitCoord]
      · exact ((hW hmW).1.2 hm).2.2)
  have hfst := eqOn_closure_inter_of_isOpen hWo
    (((WithLp.continuous_fst 2 _ _).comp_continuousOn hb).mono inter_subset_right)
    ((hg.comp hb₂ fun m hm ↦ mem_closedBall_zero_iff.2 (hW hm).2.1.le).mono inter_subset_right)
    (G := insert (y₁, y₂, y₄) (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄))) (by
      rintro m ⟨rfl | hm, hmW⟩
      · simp only [Function.comp_apply, B.euclideanEntry₁, B.snd_euclideanSplitCoord₁, hg₀]
      · exact (hW hmW).2.2 hm.1.1 hm.2.2.2.1)
  have hlev : closure (insert (y₁, y₂, y₄) (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄))) ⊆
      {m | f m.1 = f y₁ ∧ f m.2.1 = f y₂ ∧ f m.2.2 = f y₄} :=
    closure_minimal (insert_subset ⟨rfl, rfl, rfl⟩ fun m hm ↦ hm.2.2.2)
      ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_eq (by fun_prop) continuous_const)))
  filter_upwards [hWo.mem_nhds hyW] with m hmW hm
  obtain ⟨h₁, h₂, h₃⟩ := hlev hm
  exact ⟨h₁, h₂, h₃, hsnd ⟨hm, hmW⟩, hfst ⟨hm, hmW⟩⟩

/-- **The reading of a level triple determines it.** The reading of three points of a trajectory is
the pair of the entrance point into the second box, of the exit point of the second one from the
first box, and of the exit point of the third one from the second box. On a compact neighbourhood of
`(y₁, y₂, y₄)` it is continuous, and injective on the closure of the level triples. -/
private theorem exists_compact_injOn_reading (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    {n : ℕ} (hpq₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₁ + 1)
    (hq₁q₂ : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = manifoldMorseIndex 𝓘(ℝ, E) f q₂ + 1)
    (hq₂q₃ : manifoldMorseIndex 𝓘(ℝ, E) f q₂ = manifoldMorseIndex 𝓘(ℝ, E) f q₃ + n + 1) :
    ∃ K ∈ 𝓝 (y₁, y₂, y₄), IsCompact K ∧
      ContinuousOn (fun m : M × M × M ↦ (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1),
        boxExit φ₂ δ m.2.2)) K ∧
      InjOn (fun m : M × M × M ↦ (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1),
        boxExit φ₂ δ m.2.2))
        (closure (insert (y₁, y₂, y₄) (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄))) ∩ K) := by
  -- The two-box model gives the entrance trace `g` of `W^u(p)`.
  obtain ⟨-, -, s₀, -, -, hs₀, g, -, -, hg₀, -, -, -, hg, hgr, -⟩ :=
    h.exists_homeomorph_closure_biUnion_splitGluingPairs_corner hf hpq₁ hq₁q₂ hq₂q₃ φ₁ φ₂ B.linear₁
      B.linear₂ B.ε_pos B.δ_pos B.box₁ B.box₂ B.mem₁ B.source₁ (B.local₁.mono fun _ ↦ Iff.mp)
      B.norm₁ B.mem₂ B.source₂ (B.local₂.mono fun _ ↦ Iff.mp) B.norm₂ rfl B.source₃
      (B.local₃.mono fun _ ↦ Iff.mp) B.norm₃ B.mem₄ B.source₄ (B.local₄.mono fun _ ↦ Iff.mp)
      B.norm₄ univ_mem univ_mem univ_mem
  obtain ⟨A, hA, hAinj⟩ := exists_mem_nhds_injOn_secondBoxEntry (hX := hX) φ₁ φ₂ B.linear₁
    B.linear₂ B.ε_pos B.δ_pos B.box₁ B.box₂ B.source₂ B.fst₂ rfl B.source₃ B.snd₃ B.norm₃
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds (inter_mem (B.eventually_continuousAt_readings hA)
    (B.forall_mem_closure_insert_levelTriples hf.contMDiff.continuous hs₀ hg hg₀ hgr))
  refine ⟨K, hK, hKc, continuousOn_of_forall_continuousAt fun m hm ↦
    (hKW hm).1.2.1.2.2.2.2.prodMk (hKW hm).1.2.2.2, ?_⟩
  rintro m ⟨hm, hmK⟩ m' ⟨hm', hm'K⟩ heq
  obtain ⟨⟨⟨hs₁, -⟩, ⟨hs₂, haA, han, -⟩, hs₄, -⟩, hrel⟩ := hKW hmK
  obtain ⟨⟨⟨hs₁', -⟩, ⟨hs₂', haA', han', -⟩, hs₄', -⟩, hrel'⟩ := hKW hm'K
  obtain ⟨hf₁, hf₂, hf₄, hsnd, hfst⟩ := hrel hm
  obtain ⟨hf₁', hf₂', hf₄', hsnd', hfst'⟩ := hrel' hm'
  obtain ⟨hentry, hexit⟩ := Prod.mk.inj heq
  have ha : euclideanExit φ₁ ε m.2.1 = euclideanExit φ₁ ε m'.2.1 :=
    hAinj ⟨haA, han⟩ ⟨haA', han'⟩ hentry
  have hb₂ : (euclideanEntry φ₁ ε m.1).snd = (euclideanEntry φ₁ ε m'.1).snd := by
    rw [hsnd, hsnd', ha]
  have hb : euclideanEntry φ₁ ε m.1 = euclideanEntry φ₁ ε m'.1 :=
    WithLp.ofLp_injective 2 (Prod.ext (hfst.trans ((congrArg g hb₂).trans hfst'.symm)) hb₂)
  exact Prod.ext (φ₁.eq_of_splitQuadraticFlow_euclideanSplitCoord_eq hs₁ hs₁' (hf₁.trans hf₁'.symm)
    hb) (Prod.ext (φ₁.eq_of_splitQuadraticFlow_euclideanSplitCoord_eq hs₂ hs₂'
      (hf₂.trans hf₂'.symm) ha) (φ₂.eq_of_splitQuadraticFlow_eq hs₄ hs₄' (hf₄.trans hf₄'.symm)
        hexit))

/-- **The two faces.** Near `y₂`, the exit point `a` from the first box has `a.fst = 0` exactly on
`W^u(q₁)`, and the entrance point of `a` into the second box has expanding coordinate `0` exactly on
`W^s(q₂)`. -/
private theorem eventually_eq_zero_iff :
    ∀ᶠ w in 𝓝 y₂, ((euclideanExit φ₁ ε w).fst = 0 ↔ w ∈ hX.flow.unstableSet q₁) ∧
      ((hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε w)).snd = 0 ↔
        w ∈ hX.flow.stableSet q₂) := by
  have hexit := B.eventually_continuousAt_euclideanExit.self_of_nhds.tendsto
  rw [B.euclideanExit₂] at hexit
  have hloc := B.local₃
  rw [← φ₁.ofEuclideanSplitCoord_euclideanSplitCoord B.source₂] at hloc
  filter_upwards [B.local₂, B.eventually_flow_euclideanExit, hexit.eventually
    (B.eventually_continuousAt_flow_ofEuclideanSplitCoord.self_of_nhds.1.eventually hloc)]
    with w hw hflow hw'
  constructor
  · rw [hw, euclideanExit, ← norm_eq_zero, norm_fst_splitQuadraticFlow, mul_eq_zero,
      or_iff_right (Real.exp_pos _).ne', norm_eq_zero, φ₁.fst_euclideanSplitCoord,
      WithLp.toLp_eq_zero]
  · rw [secondBoxEntry_def, ← norm_eq_zero, norm_snd_splitQuadraticFlow, mul_eq_zero,
      or_iff_right (Real.exp_pos _).ne', norm_eq_zero, ← hw', ← hflow,
      Flow.apply_mem_stableSet_iff, Flow.apply_mem_stableSet_iff]

/-- **Realization, in the parameters of the two-box model.** Let `W` be a neighbourhood of
`(y₁, y₂, y₄)`. For small `r > 0`, let the entrance point of `w ∈ W^u(p)` into the first box be
`(u, r v)`, with `‖u‖ = ‖v‖ = ε`, and let the passage map of the second box join the entrance point
of `(r u, v)` to the exit point of `w' ∈ W^s(q₃)`. If `w`, `v` and `w'` are close to `y₁`, to the
exit direction of `y₂` and to `y₄`, on the levels of `y₁` and `y₄`, then this entrance point and
this exit point are the reading of a level triple in `W`. -/
private theorem exists_reading_eq {W : Set (M × M × M)} (hW : W ∈ 𝓝 (y₁, y₂, y₄)) :
    ∃ U ∈ 𝓝 y₁, ∃ O ∈ 𝓝 (φ₁.euclideanSplitCoord y₂).snd, ∃ V ∈ 𝓝 y₄, ∃ η > 0,
      ∀ r : ℝ, 0 < r → r < η → ∀ v ∈ O, ‖v‖ = ε → ∀ u, ‖u‖ = ε → ∀ w ∈ U,
        w ∈ hX.flow.unstableSet p → f w = f y₁ →
        euclideanEntry φ₁ ε w = WithLp.toLp 2 (u, r • v) → ∀ w' ∈ V,
        w' ∈ hX.flow.stableSet q₃ → f w' = f y₄ →
        hX.secondBoxEntry φ₁ φ₂ δ T (WithLp.toLp 2 (r • u, v)) ∈ (splitPassage δ).source →
        splitPassage δ (hX.secondBoxEntry φ₁ φ₂ δ T (WithLp.toLp 2 (r • u, v))) =
          boxExit φ₂ δ w' →
          ∃ m ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄) ∩ W,
            (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1), boxExit φ₂ δ m.2.2) =
              (hX.secondBoxEntry φ₁ φ₂ δ T (WithLp.toLp 2 (r • u, v)), boxExit φ₂ δ w') := by
  have hε := B.ε_pos
  obtain ⟨U, hU, A, hA, V, hV, hreal⟩ := B.exists_mem_levelTriples hW
  have hA' : ∀ᶠ z : EuclideanSpace ℝ {i // φ₁.weight i = 1} ×
      EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} in 𝓝 (0, (φ₁.euclideanSplitCoord y₂).snd),
      WithLp.toLp 2 z ∈ A := by
    refine (WithLp.prod_continuous_toLp 2 _ _).continuousAt.preimage_mem_nhds ?_
    rwa [← B.fst_euclideanSplitCoord₂]
  obtain ⟨Z, hZ, O, hO, hZO⟩ := mem_nhds_prod_iff.1 hA'
  obtain ⟨η, hη, hηZ⟩ := Metric.mem_nhds_iff.1 hZ
  refine ⟨U, hU, O, hO, V, hV, η / ε, div_pos hη hε, fun r hr hrη v hv hvε u hu w hw hwp hwf hb
    w' hw' hw's hw'f hsrc hpass ↦ ?_⟩
  have hru : ‖r • u‖ = r * ε := by rw [norm_smul, Real.norm_of_nonneg hr.le, hu]
  obtain ⟨m, hm, -, hma, hmw⟩ := hreal w hw (WithLp.toLp 2 (r • u, v))
    (hZO (mk_mem_prod (hηZ (by rwa [mem_ball_zero_iff, hru, ← lt_div_iff₀ hε])) hv)) w' hw' r hwp
    hwf hw's hw'f hr hru hvε (by rw [hb, WithLp.toLp_fst, WithLp.toLp_snd, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]) hsrc hpass
  exact ⟨m, hm, by rw [hma, hmw]⟩

/-- **The reading of a level triple lies on an arc of the two-box model.** -/
private theorem eventually_reading_mem_splitGluingPairs {n : ℕ} {r₀ ρ : ℝ}
    {g : EuclideanSpace ℝ {i // ¬φ₁.weight i = 1} → EuclideanSpace ℝ {i // φ₁.weight i = 1}}
    {g₂ : ℝ × ({i // ¬φ₂.weight i = 1} → ℝ) → {i // φ₂.weight i = 1} → ℝ}
    {k : EuclideanSpace ℝ (Fin n) × ({i // φ₂.weight i = 1} → ℝ) → {i // ¬φ₂.weight i = 1} → ℝ}
    (hgr : ∀ᶠ w in 𝓝 y₁, w ∈ hX.flow.unstableSet p → f w = f y₁ →
      (euclideanEntry φ₁ ε w).fst = g (euclideanEntry φ₁ ε w).snd)
    (hev : ∀ᶠ x : (ℝ × EuclideanSpace ℝ {i // ¬φ₁.weight i = 1}) × M in
        𝓝 ((0, (φ₁.euclideanSplitCoord y₂).snd), y₄),
        ‖x.1.2‖ = ε → x.2 ∈ hX.flow.stableSet q₃ → f x.2 = f y₄ →
        (hX.secondBoxEntry φ₁ φ₂ δ T
          (WithLp.toLp 2 (x.1.1 • g (x.1.1 • x.1.2), x.1.2))).snd ≠ 0 →
        splitPassage δ (hX.secondBoxEntry φ₁ φ₂ δ T
          (WithLp.toLp 2 (x.1.1 • g (x.1.1 • x.1.2), x.1.2))) = boxExit φ₂ δ x.2 →
        ∃ t, (x.1.1, t) ∈ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin n)) ρ ∧
          (hX.secondBoxEntry φ₁ φ₂ δ T (WithLp.toLp 2 (x.1.1 • g (x.1.1 • x.1.2), x.1.2)),
            boxExit φ₂ δ x.2) ∈
            splitGluingPairs δ r₀ (fun y ↦ g₂ (x.1.1, y)) (fun x' ↦ k (t, x'))) :
    ∀ᶠ m in 𝓝 (y₁, y₂, y₄), m ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄) →
      ∃ t, (‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε, t) ∈
          closedBall (0 : ℝ × EuclideanSpace ℝ (Fin n)) ρ ∧
        (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1), boxExit φ₂ δ m.2.2) ∈
          splitGluingPairs δ r₀ (fun y ↦ g₂ (‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε, y))
            (fun x ↦ k (t, x)) := by
  have hR := B.eventually_continuousAt_readings univ_mem
  have hc : Tendsto (fun m : M × M × M ↦ ((‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε,
      (euclideanExit φ₁ ε m.2.1).snd), m.2.2)) (𝓝 (y₁, y₂, y₄))
      (𝓝 ((0, (φ₁.euclideanSplitCoord y₂).snd), y₄)) := by
    have ha := hR.self_of_nhds.2.1.2.2.2.1
    have h : ContinuousAt (fun m : M × M × M ↦ ((‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε,
        (euclideanExit φ₁ ε m.2.1).snd), m.2.2)) (y₁, y₂, y₄) :=
      ((((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp ha).div_const ε).prodMk
        ((WithLp.continuous_snd 2 _ _).continuousAt.comp ha)).prodMk
          (Continuous.continuousAt (by fun_prop))
    convert h.tendsto using 4
    · rw [B.euclideanExit₂, B.fst_euclideanSplitCoord₂, norm_zero, zero_div]
    · rw [B.euclideanExit₂]
  filter_upwards [hc.eventually hev, B.eventually_relations_fst, B.eventually_relations_snd, hR,
    continuousAt_fst.eventually hgr] with m hm hrel hrel' hmR hmg hmG
  obtain ⟨-, hfst, hsnd⟩ := hrel hmG
  obtain ⟨hne, hpass⟩ := hrel' hmG
  -- The exit point is the point of the model with parameter `‖a.fst‖ / ε` and direction `a.snd`.
  have ha : WithLp.toLp 2 ((‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε) •
      g ((‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε) • (euclideanExit φ₁ ε m.2.1).snd),
      (euclideanExit φ₁ ε m.2.1).snd) = euclideanExit φ₁ ε m.2.1 := by
    rw [← hsnd, ← hmg hmG.1.1 hmG.2.2.2.1, ← hfst]
    rfl
  obtain ⟨t, ht⟩ := hmG.2.2.1
  simp only [ha] at hm
  exact hm hmR.2.1.2.2.1 (ht ▸ (Flow.apply_mem_stableSet_iff _ _).2 hmG.1.2) hmG.2.2.2.2.2 hne hpass

/-- **The gluing chart of the readings.** Near `(y₁, y₂, y₄)`, the readings of level triples lie in
the closed set `D` of the two-box model, the homeomorphic image under `e` of `[0, r₀]` times a ball
of `ℝ × ℝⁿ`. The first parameter of a point of `D` is the norm of the expanding coordinate of the
entrance into the second box, divided by `δ`; the second parameter of the reading of a level triple
with exit point `a` from the first box is `‖a.fst‖ / ε`; and the small parameters with positive
first two coordinates are those of readings of level triples in a given neighbourhood `K`. -/
private theorem exists_gluingChart (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {n : ℕ}
    (hpq₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₁ + 1)
    (hq₁q₂ : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = manifoldMorseIndex 𝓘(ℝ, E) f q₂ + 1)
    (hq₂q₃ : manifoldMorseIndex 𝓘(ℝ, E) f q₂ = manifoldMorseIndex 𝓘(ℝ, E) f q₃ + n + 1)
    {K : Set (M × M × M)} (hK : K ∈ 𝓝 (y₁, y₂, y₄)) :
    ∃ (P : Set (ℝ × (ℝ × EuclideanSpace ℝ (Fin n))))
      (D : Set (WithLp 2 (({i // φ₂.weight i = 1} → ℝ) × ({i // ¬φ₂.weight i = 1} → ℝ)) ×
        WithLp 2 (({i // φ₂.weight i = 1} → ℝ) × ({i // ¬φ₂.weight i = 1} → ℝ))))
      (e : P ≃ₜ D) (h₀ : 0 ∈ P), IsClosed D ∧
      (e ⟨0, h₀⟩).val =
        (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε y₂), boxExit φ₂ δ y₄) ∧
      (∀ x, (e.symm x).val.1 = ‖x.val.1.snd‖ / δ) ∧
      (∀ᶠ m in 𝓝 (y₁, y₂, y₄), m ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄) →
        ∃ hm : (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1), boxExit φ₂ δ m.2.2) ∈ D,
          (e.symm ⟨_, hm⟩).val.2.1 = ‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε) ∧
      ∀ᶠ s in 𝓝[Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)] 0,
        ∃ m ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄) ∩ K, ∃ hs : s ∈ P,
          (hX.secondBoxEntry φ₁ φ₂ δ T (euclideanExit φ₁ ε m.2.1), boxExit φ₂ δ m.2.2) =
            (e ⟨s, hs⟩).val := by
  obtain ⟨U, hU, O, hO, V, hV, η, hη, hreal⟩ := B.exists_reading_eq hK
  -- The two-box model, with points of the trace, exit directions and points of `W^s(q₃)` so close
  -- to the broken trajectory that its arcs are read from level triples in `K`.
  obtain ⟨r₀, ρ, s₀, hr₀, hρ, -, g, g₂, k, -, hg₂, hk, hgpts, -, hgr, ⟨e, hco, he, hfib, hbr⟩, -,
    -, hpairs, hev⟩ :=
    h.exists_homeomorph_closure_biUnion_splitGluingPairs_corner hf hpq₁ hq₁q₂ hq₂q₃ φ₁ φ₂ B.linear₁
      B.linear₂ B.ε_pos B.δ_pos B.box₁ B.box₂ B.mem₁ B.source₁ (B.local₁.mono fun _ ↦ Iff.mp)
      B.norm₁ B.mem₂ B.source₂ (B.local₂.mono fun _ ↦ Iff.mp) B.norm₂ rfl B.source₃
      (B.local₃.mono fun _ ↦ Iff.mp) B.norm₃ B.mem₄ B.source₄ (B.local₄.mono fun _ ↦ Iff.mp)
      B.norm₄ hU hO hV
  have h₀ : (0 : ℝ × EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 ρ := mem_closedBall_self hρ.le
  refine ⟨_, _, e, ⟨left_mem_Icc.2 hr₀.le, h₀⟩, isClosed_closure, ?_, hco, ?_, ?_⟩
  · refine (hbr 0 h₀).trans ?_
    rw [B.secondBoxEntry₂, B.boxExit₄]
    exact Prod.ext (WithLp.ofLp_injective 2 (Prod.ext hg₂ B.snd₃.symm))
      (WithLp.ofLp_injective 2 (Prod.ext B.fst₄.symm hk))
  · filter_upwards [B.eventually_reading_mem_splitGluingPairs hgr hev] with m hm hmG
    obtain ⟨t, ht, hmt⟩ := hm hmG
    exact ⟨subset_closure (mem_biUnion ht hmt), by rw [hfib _ ht _ hmt]⟩
  -- Small positive parameters are realized by level triples in `K`.
  have hsmall : ∀ᶠ s in 𝓝[Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)] (0 : ℝ × (ℝ × EuclideanSpace ℝ (Fin n))),
      s.1 < r₀ ∧ s.2.1 < η ∧ s.2 ∈ closedBall 0 ρ :=
    nhdsWithin_le_nhds ((continuous_fst.continuousAt.eventually (gt_mem_nhds hr₀)).and
      (((continuous_fst.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hη)).and
        (continuous_snd.continuousAt.eventually (closedBall_mem_nhds 0 hρ))))
  filter_upwards [hsmall, self_mem_nhdsWithin] with s ⟨hs₁, hs₂, hs₃⟩ ⟨hs₁', hs₂', _⟩
  have hs : s ∈ Icc 0 r₀ ×ˢ closedBall (0 : ℝ × EuclideanSpace ℝ (Fin n)) ρ :=
    ⟨⟨hs₁'.le, hs₁.le⟩, hs₃⟩
  have hes := he ⟨s, hs⟩ hs₁'
  obtain ⟨⟨v, hv, hvε, hvs, hva⟩, w', hw', hw's, hw'f, hw'a⟩ := hpairs s.2 hs₃ _ hes
  obtain ⟨hgε, w, hw, hwp, hwf, hwg⟩ := hgpts _ hvs
  obtain ⟨hsrc, -, -, hpass, -⟩ := mem_splitGluingPairs.1 hes
  obtain ⟨m, hm, hma⟩ := hreal s.2.1 hs₂' hs₂ v hv hvε _ hgε w hw hwp hwf hwg w' hw' hw's hw'f
    (by rwa [hva]) (by rw [hva, ← hpass]; exact hw'a.symm)
  exact ⟨m, hm, hs, hma.trans (Prod.ext hva hw'a)⟩

/-- **The corner chart of the trajectories near a twice-broken one.** The level triples of the
trajectories from `p` to `q₃` near `(y₁, y₂, y₄)`, and their limits, are read by a map `Ξ` with two
nonnegative coordinates and a third one in `ℝⁿ`. -/
private theorem exists_cornerChart (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {n : ℕ}
    (hpq₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₁ + 1)
    (hq₁q₂ : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = manifoldMorseIndex 𝓘(ℝ, E) f q₂ + 1)
    (hq₂q₃ : manifoldMorseIndex 𝓘(ℝ, E) f q₂ = manifoldMorseIndex 𝓘(ℝ, E) f q₃ + n + 1) :
    ∃ V : Set (M × M × M), IsOpen V ∧ (y₁, y₂, y₄) ∈ V ∧
      ∃ Ξ : M × M × M → (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin n),
        ContinuousOn Ξ (closure (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄)) ∩ V) ∧
        InjOn Ξ (closure (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄)) ∩ V) ∧
        Ξ (y₁, y₂, y₄) = 0 ∧
        (∀ m ∈ closure (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄)) ∩ V,
          (∀ i, 0 ≤ (Ξ m).1 i) ∧
          ((Ξ m).1 0 = 0 ↔ m.2.1 ∈ hX.flow.unstableSet q₁) ∧
          ((Ξ m).1 1 = 0 ↔ m.2.1 ∈ hX.flow.stableSet q₂)) ∧
        ∃ μ, Tendsto μ (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝 (y₁, y₂, y₄)) ∧
          ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0,
            μ s ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄) ∧ Ξ (μ s) = s := by
  obtain ⟨K, hK, hKc, hΨ, hinj⟩ := B.exists_compact_injOn_reading h hf hpq₁ hq₁q₂ hq₂q₃
  obtain ⟨P, D, e, h₀, hD, hz₀, hco, hGD, hreal⟩ :=
    B.exists_gluingChart h hf hpq₁ hq₁q₂ hq₂q₃ hK
  have hne : (𝓝[Ioi 0 ×ˢ (Ioi 0 ×ˢ univ)] (0 : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_prod_eq, closure_Ioi,
      closure_univ]
    exact ⟨self_mem_Ici, self_mem_Ici, mem_univ _⟩
  have hzero : ∀ᶠ m : M × M × M in 𝓝 (y₁, y₂, y₄), _ :=
    (Continuous.continuousAt (by fun_prop) : ContinuousAt (fun m : M × M × M ↦ m.2.1) _).eventually
      B.eventually_eq_zero_iff
  obtain ⟨-, W, hWV, hW, hyW, Ξ, hΞc, hΞi, hΞ₀, hΞe, μ, hμ, hΞμ⟩ :=
    exists_chart_closure_of_reading hK hKc (hΨ.mono inter_subset_right) hinj hD e ⟨0, h₀⟩ hz₀
      (hGD.mono fun m hm hmG ↦ (hm hmG).1) nhdsWithin_le_nhds hreal
      (inter_mem hGD (inter_mem (B.eventually_continuousAt_readings univ_mem) hzero))
  -- Near the broken trajectory, the second parameter of a level triple is `‖a.fst‖ / ε`.
  have hfst : EqOn (fun m ↦ (Ξ m).2.1) (fun m ↦ ‖(euclideanExit φ₁ ε m.2.1).fst‖ / ε)
      (closure (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₄)) ∩ W) := by
    refine eqOn_closure_inter_of_isOpen hW
      ((continuous_fst.comp continuous_snd).comp_continuousOn hΞc) ?_ fun m ⟨hmG, hmW⟩ ↦ ?_
    · exact (((WithLp.continuous_fst 2 _ _).comp_continuousOn (continuousOn_of_forall_continuousAt
        fun m hm ↦ (hWV hm).2.1.2.1.2.2.2.1)).norm.div_const ε).mono inter_subset_right
    · obtain ⟨hm, hΞm⟩ := hΞe m ⟨subset_closure hmG, hmW⟩
      exact (congrArg (fun z ↦ z.2.1) hΞm).trans ((hWV hmW).1 hmG).2
  refine ⟨W, hW, hyW, exists_reorder_chart hΞc hΞi hΞ₀ (fun m hm ↦ ?_) (fun m hm ↦ ?_) hμ hΞμ⟩
  · obtain ⟨hmD, hΞm⟩ := hΞe m hm
    rw [hΞm, hco, div_eq_zero_iff, or_iff_left B.δ_pos.ne', norm_eq_zero, (hWV hm.2).2.2.2]
    exact ⟨div_nonneg (norm_nonneg _) B.δ_pos.le, Iff.rfl⟩
  · rw [show (Ξ m).2.1 = _ from hfst hm, div_eq_zero_iff, or_iff_left B.ε_pos.ne', norm_eq_zero,
      (hWV hm.2).2.2.1]
    exact ⟨div_nonneg (norm_nonneg _) B.ε_pos.le, Iff.rfl⟩

end TwiceBrokenBoxes

/-- **A corner chart near a twice-broken trajectory, in three level points.** Let
`ind p = ind q₁ + 1 = ind q₂ + 2` and `ind q₂ = ind q₃ + n + 1`, and let `a₁`, `a₂`, `a₃` be points
of trajectories from `p` to `q₁`, from `q₁` to `q₂` and from `q₂` to `q₃`. There are points `y₁`,
`y₂`, `y₃` on their orbits for which, near `(y₁, y₂, y₃)`, the closure of the set of triples of
points of one trajectory from `p` to `q₃` on the levels of `y₁`, `y₂` and `y₃` is read by a
continuous injective map `Ξ` into `[0, ∞)² × ℝⁿ`, with `Ξ (y₁, y₂, y₃) = 0`. The first coordinate
vanishes exactly when the middle point lies on `W^u(q₁)`, that is, when the trajectory breaks at
`q₁`, and the second one exactly when it lies on `W^s(q₂)`, when the trajectory breaks at `q₂`.
Conversely every `s ∈ (0, ∞)² × ℝⁿ` near `0` is the reading of a triple `μ s` of points of one
trajectory from `p` to `q₃`, which tends to `(y₁, y₂, y₃)` as `s` tends to `0`. -/
public theorem IsMorseSmale.exists_cornerChart_closure_levelTriples (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q₁ q₂ q₃ a₁ a₂ a₃ : M} {n : ℕ}
    (hpq₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₁ + 1)
    (hq₁q₂ : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = manifoldMorseIndex 𝓘(ℝ, E) f q₂ + 1)
    (hq₂q₃ : manifoldMorseIndex 𝓘(ℝ, E) f q₂ = manifoldMorseIndex 𝓘(ℝ, E) f q₃ + n + 1)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂)
    (ha₃ : a₃ ∈ hX.flow.unstableSet q₂ ∩ hX.flow.stableSet q₃) :
    ∃ y₁ y₂ y₃ : M, (∃ t, hX.flow t a₁ = y₁) ∧ (∃ t, hX.flow t a₂ = y₂) ∧
      (∃ t, hX.flow t a₃ = y₃) ∧
      ∃ V : Set (M × M × M), IsOpen V ∧ (y₁, y₂, y₃) ∈ V ∧
        ∃ Ξ : M × M × M → (Fin 2 → ℝ) × EuclideanSpace ℝ (Fin n),
          ContinuousOn Ξ (closure (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₃)) ∩ V) ∧
          InjOn Ξ (closure (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₃)) ∩ V) ∧
          Ξ (y₁, y₂, y₃) = 0 ∧
          (∀ m ∈ closure (hX.levelTriples p q₃ (f y₁) (f y₂) (f y₃)) ∩ V,
            (∀ i, 0 ≤ (Ξ m).1 i) ∧
            ((Ξ m).1 0 = 0 ↔ m.2.1 ∈ hX.flow.unstableSet q₁) ∧
            ((Ξ m).1 1 = 0 ↔ m.2.1 ∈ hX.flow.stableSet q₂)) ∧
          ∃ μ, Tendsto μ (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝 (y₁, y₂, y₃)) ∧
            ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0,
              μ s ∈ hX.levelTriples p q₃ (f y₁) (f y₂) (f y₃) ∧ Ξ (μ s) = s := by
  have hne {q q' : M} (hlt : manifoldMorseIndex 𝓘(ℝ, E) f q' < manifoldMorseIndex 𝓘(ℝ, E) f q) :
      q ≠ q' := by
    rintro rfl
    exact hlt.false
  obtain ⟨φ₁, φ₂, ε, δ, -, -, T₁, T₂, T, T₄, y₁, y₂, _, y₄, hφ₁, hφ₂, hε, hδ, -, -, hε₂, hδ₂, -, -,
    ht₁, ht₂, rfl, ht₄, hm₁, hs₁, hl₁, hn₁, hm₂, hs₂, hl₂, hn₂, hs₃, hl₃, hn₃, hm₄, hs₄, hl₄,
    hn₄⟩ :=
    hX.exists_morseBoxes_of_twiceBroken hf (hne (by omega)) (hne (by omega)) (hne (by omega))
      ha₁ ha₂ ha₃
  have B : TwiceBrokenBoxes hX p q₃ φ₁ φ₂ ε δ T y₁ y₂ y₄ :=
    ⟨hne (by omega), hne (by omega), hne (by omega), hne (by omega), hne (by omega), hφ₁, hφ₂, hε,
      hδ, hε₂, hδ₂, hm₁, hs₁, hl₁, hn₁, hm₂, hs₂, hl₂, hn₂, hs₃, hl₃, hn₃, hm₄, hs₄, hl₄, hn₄⟩
  exact ⟨y₁, y₂, y₄, ⟨T₁, ht₁⟩, ⟨T₂, ht₂⟩, ⟨T₄, ht₄⟩,
    B.exists_cornerChart h hf hpq₁ hq₁q₂ hq₂q₃⟩

end IsAdaptedPseudoGradient

end TauCeti
