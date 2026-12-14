/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar
public import TauCeti.Geometry.Manifold.Morse.Gluing.EntranceGraph
import TauCeti.Topology.Order.OrderClosed

/-!
# Local collars of the Latour cells at half-trajectories stopping at a critical point

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. Representing cell chain systems of the Latour cells
(`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`) ask for the boundary
`∂Ū(x)` of each Latour cell (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`) to be
collared in `Ū(x)`, and by Brown's collaring theorem (`TauCeti.IsLocallyCollared.isCollared`) it
suffices to collar it near each of its points. This file treats the points that run along a
trajectory `a` from `x` to a critical point `z` with `ind x = ind z + 1` and stop at `z`: the
concatenations `w = a ⋆ t` with the trivial half-trajectory `t` at `z`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`). Near `w` the boundary consists of the
concatenations `a ⋆ b` with `b` an unbroken half-trajectory leaving `z` and ending on the unstable
manifold of `z` near `z`, and the main theorem
(`exists_isCollar_morseLatourCellComp_morseLatourCellBase` in `IsMorseSmale`) collars it there.

The collar is read off a Morse box at `z`, in the split coordinates `(u, v)` of a Morse chart in
which `X` is linear, `u` contracting and `v` expanding. A point of `Ū(x)` near `w` is determined
by its end, and the reading `(‖u‖ / ε, v)` of the end is a half-ball chart in which the boundary is
the face of depth `0`.

* The boundary points near `w` are the concatenations `a ⋆ b` with `b` unbroken: the faces of the
  other critical points and the concatenations at `z` of the other trajectories form a closed set
  missing `w`. Their ends lie on the unstable manifold of `z`, which in the box is the plane
  `u = 0`.
* The orbits of `W^u(x)` near `a` enter the box along a graph `v ↦ (g v, v)` of the entrance face
  `‖u‖ = ε`, by the transversality of `W^u(x)` and `W^s(z)`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_entranceFace_graph`). An unbroken
  half-trajectory near `w` ends at a point `(u, v)` with `u ≠ 0` whose orbit entered the box at
  the point `(g (σ v), σ v)` of the graph, `σ = ‖u‖ / ε`, at the time `-log σ` before, since an
  orbit crosses the entrance face once
  (`TauCeti.IsAdaptedPseudoGradient.fst_ne_zero_and_splitEntryTime_mem_graph`). So the reading is
  injective near `w` (`TauCeti.MorseChart.eq_of_splitEntryTime_mem_graph`).
* Conversely, flowing the point of the graph over `σ v` for the time `-log σ` gives, for every
  small `σ > 0` and `v`, an unbroken half-trajectory with reading `(σ, v)`, and these converge to
  `w` as `(σ, v)` tends to `0`
  (`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_toChart_symm_graph`).

Since `Ū(x)` is compact, an injective continuous reading whose image fills the half-ball near `0`
is a half-ball chart (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn`), and pushing the face
of depth `0` into the half-ball is the collar
(`TauCeti.exists_isCollar_of_homeomorph_Ico_prod_ball`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase`: the boundary of the
  Latour cell of `x` is locally collared at the half-trajectories that run along a trajectory to a
  critical point `z` with `ind x = ind z + 1` and stop at `z`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  and their fundamental chains).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (the collaring theorem).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X}

section Cells

variable {ι : Type*} {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

include hc in
/-- **Near the trivial half-trajectory at `z`, a face is cut out by a closed set.** Let
`ind x = ind z + 1`, and let `a` be a trajectory from `x` to `z`, for levels dense between the
critical values. The boundary points of `Ū(x)` outside a closed set `B` not containing `a ⋆ t`,
for the trivial half-trajectory `t` at `z`, are the concatenations `a ⋆ b` with `b` unbroken: `B`
is the union of the faces of the other critical points and of the concatenations at `z` of the
other trajectories, finitely many. -/
private theorem IsMorseSmale.exists_isClosed_notMem_morseLatourCellComp_base [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (a : hX.morseBrokenTrajectorySpace c x z) :
    ∃ B : Set (hX.morseLatourCell c x), IsClosed B ∧
      hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z) ∉ B ∧
      ∀ ρ ∈ hX.morseLatourCellBoundary c x, ρ ∉ B →
        ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a, b) = ρ := by
  have := hf.finite_criticalPoints.to_subtype
  have := h.finite_morseBrokenTrajectorySpace_of_eq_add_one hf (c := c) hxz
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x z
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) z
  have hbd := h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf (c := c) hxz.le
  -- The trivial half-trajectory is unbroken.
  have hbase : hX.morseLatourCellBase c z ∉ hX.morseLatourCellBoundary c z :=
    notMem_morseLatourCellBoundary.2 <| by
      rw [coe_morseLatourCellBase]
      exact hX.mem_morseUnstableRecords.2 ⟨hX.mem_unstableSet_self z.property,
        fun i ↦ (hX.upperLevelPoint_of_le i.property.le).symm⟩
  refine ⟨(⋃ (z' : criticalPoints 𝓘(ℝ, E) f) (_ : z' ≠ z),
      range (hX.morseLatourCellComp hc x z')) ∪
      hX.morseLatourCellComp hc x z '' ({a}ᶜ ×ˢ univ), ?_, ?_, fun ρ hρ hρB ↦ ?_⟩
  · refine (isClosed_iUnion_of_finite fun z' ↦ isClosed_iUnion_of_finite fun _ ↦
      h.isClosed_range_morseLatourCellComp (hc := hc) (hf := hf) x z').union ?_
    exact ((((Set.toFinite _).isClosed).prod isClosed_univ).isCompact.image
      (map_continuous _)).isClosed
  · rintro (hw | ⟨⟨a', b'⟩, ⟨ha', -⟩, hab⟩)
    · obtain ⟨z', hz', hw⟩ := mem_iUnion₂.1 hw
      refine disjoint_left.1 (hX.disjoint_range_morseLatourCellComp_image hc hdense hz') hw
        ⟨(a, _), ⟨by rw [hbd]; exact notMem_empty a, hbase⟩, rfl⟩
    · exact ha' (congrArg Prod.fst (hX.injective_morseLatourCellComp hc x z hab))
  · -- Off the other faces, `ρ` is a concatenation at `z` of unbroken factors, and its first
    -- factor is `a`.
    have hρ' : ρ ∈ hX.morseLatourCellBoundary c x \
        ⋃ (z' : criticalPoints 𝓘(ℝ, E) f) (_ : z' ≠ z), range (hX.morseLatourCellComp hc x z') :=
      ⟨hρ, fun h' ↦ hρB (Or.inl h')⟩
    rw [← hX.image_morseLatourCellComp_compl_prod_compl hc hdense] at hρ'
    obtain ⟨⟨a', b⟩, ⟨-, hb⟩, rfl⟩ := hρ'
    obtain rfl : a' = a := by
      by_contra ha'
      exact hρB (Or.inr ⟨(a', b), ⟨ha', mem_univ _⟩, rfl⟩)
    exact ⟨b, hb, rfl⟩

/-- **The points of the orbits of nearby unbroken half-trajectories on a level converge.** Let
`w` be a point of `Ū(x)` with end `z` whose record on a level `c j₀` is a point `a₀` of a
trajectory from `x` to `z`, and `y₁ = φ_t(a₀)` the point of that trajectory on a level between
`f z` and `f x`. As unbroken half-trajectories converge to `w`, the points of their orbits on the
level of `y₁` converge to `y₁`. -/
private theorem tendsto_upperLevelPoint_morseLatourCell {x z a₀ y₁ : M}
    {w : hX.morseLatourCell c x} {j₀ : c ⁻¹' Iio (f x)}
    (hwz : (w : M × (c ⁻¹' Iio (f x) → M)).1 = z) (hwj : (w : M × (c ⁻¹' Iio (f x) → M)).2 j₀ = a₀)
    (ha₀ : a₀ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) {t : ℝ} (ht : hX.flow t a₀ = y₁)
    (hzy : f z < f y₁) (hyx : f y₁ < f x) :
    Tendsto (fun ρ : ↥(hX.morseLatourCellBoundary c x)ᶜ ↦
        hX.upperLevelPoint (f y₁) ((ρ : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)).1)
      (comap (fun ρ : ↥(hX.morseLatourCellBoundary c x)ᶜ ↦ (ρ : hX.morseLatourCell c x)) (𝓝 w))
      (𝓝 y₁) := by
  -- The record of an unbroken half-trajectory is that of its end.
  have hrec (ρ : ↥(hX.morseLatourCellBoundary c x)ᶜ) :=
    hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 ρ.property)
  have hlim : Tendsto (fun ρ : ↥(hX.morseLatourCellBoundary c x)ᶜ ↦
      ((ρ : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)))
      (comap (fun ρ : ↥(hX.morseLatourCellBoundary c x)ᶜ ↦ (ρ : hX.morseLatourCell c x)) (𝓝 w))
      (𝓝 (w : M × (c ⁻¹' Iio (f x) → M))) :=
    (continuous_subtypeVal.tendsto _).comp tendsto_comap
  -- The points on the level `c j₀` lie on the orbits of the ends, and converge to `a₀`.
  choose s hs using fun ρ : ↥(hX.morseLatourCellBoundary c x)ᶜ ↦ hX.exists_flow_upperLevelPoint_eq
    (c j₀) ((ρ : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)).1
  refine hX.tendsto_upperLevelPoint_of_tendsto_flow ha₀ hzy hyx hyx ht rfl
    (fun ρ ↦ (hrec ρ).1) (s := fun ρ ↦ -s ρ) ?_ ?_
  · have h₂ := ((continuous_apply j₀).comp continuous_snd).continuousAt.tendsto.comp hlim
    simp only [Function.comp_def, hwj] at h₂
    refine h₂.congr fun ρ ↦ ?_
    rw [← hs ρ, Flow.map_neg_apply_map]
    exact (hrec ρ).2 j₀
  · have h₁ := ((hX.mdifferentiable.continuous.comp continuous_fst).continuousAt
      (x := (w : M × (c ⁻¹' Iio (f x) → M)))).tendsto.comp hlim
    simp only [Function.comp_def, hwz] at h₁
    exact h₁.eventually (gt_mem_nhds hzy)

include hc in
/-- **Unbroken half-trajectories converging to the trivial half-trajectory at `z`.** Let `a` be a
trajectory from `x` to `z` through `p₁`, and `e` a family of points of `W^u(x)` tending to `z`
whose orbits pass through points tending to the point `y₁ = φ_{T₁}(p₁)` of `a`. Then the records
of the unbroken half-trajectories ending at `e` tend to the record of `a ⋆ t`, for the trivial
half-trajectory `t` at `z`: above `f z` their points follow `a`, below it they are their ends. -/
private theorem tendsto_morseUnstableRecords_morseLatourCellComp_base
    {x z : criticalPoints 𝓘(ℝ, E) f} (a : hX.morseBrokenTrajectorySpace c x z) {p₁ : M}
    (hp₁ : p₁ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z)
    (hap : ∀ i, f ((a : c ⁻¹' Ioo (f z) (f x) → M) i) = c i ∧
      ∃ t, hX.flow t p₁ = (a : c ⁻¹' Ioo (f z) (f x) → M) i)
    {T₁ : ℝ} {α : Type*} {l : Filter α} {e : α → M} (he : ∀ s, e s ∈ hX.flow.unstableSet x)
    (hez : Tendsto e l (𝓝 z)) {T : α → ℝ}
    (heT : Tendsto (fun s ↦ hX.flow (T s) (e s)) l (𝓝 (hX.flow T₁ p₁))) :
    Tendsto (fun s ↦ ((e s, fun i : c ⁻¹' Iio (f x) ↦ hX.upperLevelPoint (c i) (e s)) :
        M × (c ⁻¹' Iio (f x) → M))) l
      (𝓝 (hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z) :
        M × (c ⁻¹' Iio (f x) → M))) := by
  have hy₁ := hX.flow.isInvariant_unstableSet_inter_stableSet x z T₁ hp₁
  have hfe := (hX.mdifferentiable.continuous.tendsto _).comp hez
  rw [coe_morseLatourCellComp_apply, coe_morseLatourCellBase]
  refine hez.prodMk_nhds (tendsto_pi_nhds.2 fun i ↦ ?_)
  rcases lt_or_gt_of_ne (hc i z) with hiz | hzi
  · -- Below `f z` the record of `e s` is eventually `e s` itself.
    rw [concatUnstableRecords_of_gt _ _ _ hiz]
    refine hez.congr' ((hfe.eventually (lt_mem_nhds hiz)).mono fun s hs ↦ ?_)
    exact (hX.upperLevelPoint_of_le hs.le).symm
  · -- Above `f z` it is the point of the orbit on the level, which tends to the point of `a`.
    rw [concatUnstableRecords_of_lt _ _ _ hzi]
    obtain ⟨hfa, t, ht⟩ := hap ⟨i, hzi, i.property⟩
    refine hX.tendsto_upperLevelPoint_of_tendsto_flow hy₁ hzi i.property i.property
      (t := t - T₁) ?_ hfa he heT (hfe.eventually (gt_mem_nhds hzi))
    rw [← ht, ← Flow.map_add, sub_add_cancel]

include hc in
/-- **The reading of a Latour cell by the end in a Morse box is injective near `a ⋆ t`.** On a set
`O₁` of points of `Ū(x)` ending in a Morse chart at `z`, let the boundary points be concatenations
`a ⋆ b` with `b` unbroken, ending on the unstable set `u = 0` of `z`, and let the unbroken points
end off it, on orbits entering the box along the graph of `g`. Then the reading `(‖u‖ / ε, v)` of
the end, in the split coordinates `(u, v)`, is injective on `O₁`. -/
private theorem injOn_reading {x z : criticalPoints 𝓘(ℝ, E) f}
    (a : hX.morseBrokenTrajectorySpace c x z) (φ : MorseChart E f z) {ε : ℝ} (hε : 0 < ε)
    {g : ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)}
    {O₁ : Set (hX.morseLatourCell c x)}
    (hsrc : ∀ ρ ∈ O₁, (ρ : M × (c ⁻¹' Iio (f x) → M)).1 ∈ φ.toChart.source)
    (hbd : ∀ ρ ∈ O₁, ρ ∈ hX.morseLatourCellBoundary c x →
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst = 0 ∧
        ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a, b) = ρ)
    (hint : ∀ ρ ∈ O₁, ρ ∉ hX.morseLatourCellBoundary c x →
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst ≠ 0 ∧
        (splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)))).fst =
        g (splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)))).snd) :
    InjOn (fun ρ : hX.morseLatourCell c x ↦
      (‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ / ε,
        (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd)) O₁ := by
  intro ρ hρ ρ' hρ' hΞ
  have h₁ : ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ =
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ' : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ :=
    (div_left_inj₀ hε.ne').1 (congrArg Prod.fst hΞ)
  have h₂ := congrArg Prod.snd hΞ
  -- Two points with the same end are equal, if their last factors are unbroken.
  have hrec {p : M} {σ σ' : hX.morseLatourCell c p} (hb : σ ∉ hX.morseLatourCellBoundary c p)
      (hb' : σ' ∉ hX.morseLatourCellBoundary c p)
      (he : (σ : M × (c ⁻¹' Iio (f p) → M)).1 = (σ' : M × (c ⁻¹' Iio (f p) → M)).1) : σ = σ' := by
    have h₁ := hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hb)
    have h₂ := hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hb')
    exact Subtype.ext (Prod.ext he (funext fun i ↦ by rw [h₁.2 i, h₂.2 i, he]))
  by_cases hb : ρ ∈ hX.morseLatourCellBoundary c x <;>
    by_cases hb' : ρ' ∈ hX.morseLatourCellBoundary c x
  · -- Two boundary points `a ⋆ b`, `a ⋆ b'` with the same end on the unstable set of `z`.
    obtain ⟨hf0, b, hbz, rfl⟩ := hbd ρ hρ hb
    obtain ⟨hf0', b', hbz', rfl⟩ := hbd ρ' hρ' hb'
    have hΦ := WithLp.ofLp_injective 2 (Prod.ext (hf0.trans hf0'.symm) h₂)
    have he := ((φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart
      (hsrc _ hρ)).symm.trans ((congrArg (fun v ↦
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm v))) hΦ).trans
      (φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart (hsrc _ hρ'))))
    rw [coe_morseLatourCellComp_apply, coe_morseLatourCellComp_apply] at he
    rw [hrec hbz hbz' he]
  · exact absurd (norm_eq_zero.1 (h₁.symm.trans (by rw [(hbd ρ hρ hb).1, norm_zero])))
      (hint ρ' hρ' hb').1
  · exact absurd (norm_eq_zero.1 (h₁.trans (by rw [(hbd ρ' hρ' hb').1, norm_zero])))
      (hint ρ hρ hb).1
  · exact hrec hb hb' (φ.eq_of_splitEntryTime_mem_graph (hsrc _ hρ) (hsrc _ hρ')
      (hint ρ hρ hb).2 (hint ρ' hρ' hb').2 h₁ h₂)

include hc in
/-- **The boundary of a Latour cell is locally collared at the half-trajectories stopping at a
critical point of one index less.** Let `ind x = ind z + 1`, let `a` be a trajectory from `x` to
`z`, and let `w = a ⋆ t` be the point of `∂Ū(x)` that runs along `a` and stops at `z`, for the
trivial half-trajectory `t` at `z`. If the levels `c i` are dense between the critical values, the
inclusion of the boundary is collared near `w`: there is an open neighbourhood `U` of `w` in
`∂Ū(x)` with a collar, an open embedding `U × [0, 1) → Ū(x)` which is the inclusion at depth `0`
and meets the boundary only at depth `0`. This is the local collar of Brown's collaring theorem
(`TauCeti.IsLocallyCollared`) at these points. -/
theorem IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (a : hX.morseBrokenTrajectorySpace c x z) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ r, ψ r ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (r.2 : ℝ) = 0 := by
  set w := hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z) with hwdef
  have hxz' : (x : M) ≠ z := fun h' ↦ by rw [h'] at hxz; omega
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  -- The trajectory `a`, through a point `p₁`.
  have ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z := by
    rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf hxz.le]
    exact notMem_empty a
  obtain ⟨p₁, hp₁, hap⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  -- A Morse box at `z`, whose entrance face the trajectory crosses at `y₁`.
  obtain ⟨φ, ρb, hφ, hρb, hT, hloc⟩ :=
    hX.exists_morseChart_box hf (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε < ρb := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos hρb))]
      with ε hε hερ
    exact ⟨hε, by linarith⟩
  obtain ⟨ε, ⟨T₁, hy₁φ, hy₁s, hy₁f⟩, hε, hερ⟩ :=
    ((hX.eventually_exists_flow_mem_entranceFace φ hφ hρb (fun w hw hwρ ↦ (hloc w hw hwρ).1)
      hxz' hp₁).and hsmall).exists
  have hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦ hT z (by linarith)
  have hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦ hε₂ z (by linarith)
  have hy₁ := hX.flow.isInvariant_unstableSet_inter_stableSet x z T₁ hp₁
  have hfy₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz' hy₁
  obtain ⟨hnear₁, -⟩ := hX.eventually_of_morseBox_entranceFace φ hε hερ
    (fun w hw hwρ ↦ (hloc w hw hwρ).1) hy₁φ hy₁s hy₁f
  -- The trace of `W^u(x)` on the entrance face, a graph over the expanding factor.
  obtain ⟨δ, hδ, K, g, hg, hg₀, hgpts, hgraph⟩ :=
    h.exists_entranceFace_graph hf hxz φ hφ hε hε₂ hy₁ hy₁φ hy₁s hy₁f hnear₁
  have hy₁g : φ.splitCoord (φ.coord (φ.toChart (hX.flow T₁ p₁))) = WithLp.toLp 2 (g 0, 0) :=
    WithLp.ofLp_injective 2 (Prod.ext (by simpa using hg₀.symm) (by simpa using hy₁s))
  -- A radius `r` of a cube around `z` in which the ends are read.
  obtain ⟨r, hr0, hrε, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ Module.finrank ℝ E * r ^ 2 < ε ^ 2 := by
    have h₂ : ∀ᶠ r in 𝓝 (0 : ℝ), r < ε ∧ Module.finrank ℝ E * r ^ 2 < ε ^ 2 :=
      ((continuous_id.tendsto' 0 0 rfl).eventually (gt_mem_nhds hε)).and
        (((continuous_const.mul (continuous_pow 2)).tendsto' 0 0 (by simp)).eventually
          (gt_mem_nhds (by positivity)))
    have h₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr0, hr⟩ := (h₁.and (nhdsWithin_le_nhds h₂)).exists
    exact ⟨r, hr0, hr⟩
  have hrρ : r < ρb := by linarith
  have h2θ : 2 * (r / 2) = r := by ring
  -- The points near `y₁` on its level where the entry points of `W^u(x)` lie on the graph.
  have hsnd := (WithLp.continuous_snd 2 _ _).norm.continuousAt.comp
    (φ.continuousAt_splitCoord_coord_toChart hy₁φ)
  have hV : ∀ᶠ w in 𝓝 (hX.flow T₁ p₁), w ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < r / 2 ∧
      (w ∈ hX.flow.unstableSet x → f w = f (hX.flow T₁ p₁) →
        (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
          (φ.splitCoord (φ.coord (φ.toChart w)))).fst =
        g (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
          (φ.splitCoord (φ.coord (φ.toChart w)))).snd) := by
    have h₀ : ((fun v ↦ ‖v.snd‖) ∘ fun w ↦ φ.splitCoord (φ.coord (φ.toChart w)))
        (hX.flow T₁ p₁) < r / 2 := by
      simpa [Function.comp_apply, hy₁s] using half_pos hr0
    filter_upwards [hnear₁, hgraph, hsnd.eventually (gt_mem_nhds h₀)] with w h₁ h₂ h₃
    exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₃, h₂⟩
  -- A level `c j` between `f z` and `f x`, which `a` crosses at `a₀`.
  obtain ⟨j, hj⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range (hfy₁.1.trans hfy₁.2) (hdense x z)
  obtain ⟨-, t₀, ht₀⟩ := hap ⟨j, hj⟩
  have ha₀ : (a : c ⁻¹' Ioo (f z) (f x) → M) ⟨j, hj⟩ ∈
      hX.flow.unstableSet x ∩ hX.flow.stableSet z :=
    ht₀ ▸ hX.flow.isInvariant_unstableSet_inter_stableSet x z t₀ hp₁
  have hwz : (w : M × (c ⁻¹' Iio (f x) → M)).1 = z := by
    rw [hwdef, coe_morseLatourCellComp_apply, coe_morseLatourCellBase]
  have hwj : (w : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, hj.2⟩ =
      (a : c ⁻¹' Ioo (f z) (f x) → M) ⟨j, hj⟩ := by
    rw [hwdef, coe_morseLatourCellComp_apply]
    exact concatUnstableRecords_of_lt (i := ⟨j, hj.2⟩) _ _ _ hj.1
  have hta : hX.flow (T₁ - t₀) ((a : c ⁻¹' Ioo (f z) (f x) → M) ⟨j, hj⟩) = hX.flow T₁ p₁ := by
    rw [← ht₀, ← Flow.map_add, sub_add_cancel]
  have hread := hX.tendsto_upperLevelPoint_morseLatourCell hwz hwj ha₀ hta hfy₁.1 hfy₁.2
  -- The closed set cutting out the face near `w`.
  obtain ⟨B, hBc, hwB, hBρ⟩ := h.exists_isClosed_notMem_morseLatourCellComp_base hc hf hdense hxz a
  -- Near `w`: ends in the cube of radius `r`, below `y₁`, off `B`, and the readings near `y₁`.
  have hend : Tendsto (fun ρ : hX.morseLatourCell c x ↦ (ρ : M × (c ⁻¹' Iio (f x) → M)).1)
      (𝓝 w) (𝓝 z) := hwz ▸ (continuous_fst.comp continuous_subtypeVal).tendsto w
  have hΦz : φ.splitCoord (φ.coord (φ.toChart z)) = 0 := by simp [φ.apply_self]
  have hΦc := (φ.continuousAt_splitCoord_coord_toChart φ.mem_source).tendsto.comp hend
  rw [hΦz] at hΦc
  have hP : ∀ᶠ ρ : hX.morseLatourCell c x in 𝓝 w,
      ((((ρ : M × (c ⁻¹' Iio (f x) → M)).1 ∈ φ.toChart.source ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ < r ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd‖ < r) ∧
      f (ρ : M × (c ⁻¹' Iio (f x) → M)).1 < f (hX.flow T₁ p₁)) ∧ ρ ∉ B) ∧
      (ρ ∉ hX.morseLatourCellBoundary c x →
        hX.upperLevelPoint (f (hX.flow T₁ p₁)) (ρ : M × (c ⁻¹' Iio (f x) → M)).1 ∈
          {w | w ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
            ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
            ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < r / 2 ∧
            (w ∈ hX.flow.unstableSet x → f w = f (hX.flow T₁ p₁) →
              (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
                (φ.splitCoord (φ.coord (φ.toChart w)))).fst =
              g (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
                (φ.splitCoord (φ.coord (φ.toChart w)))).snd)}) := by
    have e₆ := Filter.eventually_comap.1 (hread.eventually hV)
    filter_upwards [hend.eventually (φ.toChart.open_source.mem_nhds φ.mem_source),
      (((WithLp.continuous_fst 2 _ _).norm.tendsto _).comp hΦc).eventually
        (gt_mem_nhds (by simpa using hr0)),
      (((WithLp.continuous_snd 2 _ _).norm.tendsto _).comp hΦc).eventually
        (gt_mem_nhds (by simpa using hr0)),
      ((hX.mdifferentiable.continuous.tendsto _).comp hend).eventually (gt_mem_nhds hfy₁.1),
      hBc.isOpen_compl.mem_nhds hwB, e₆] with ρ h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄⟩, h₅⟩, fun hρ ↦ h₆ ⟨ρ, hρ⟩ rfl⟩
  obtain ⟨O₁, hO₁P, hO₁, hwO₁⟩ := eventually_nhds_iff.1 hP
  -- On `O₁`, the boundary points end on the unstable set of `z`, the others off it, on orbits
  -- entering the box along the graph of `g`.
  have hcoord (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) :
      ‖φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)‖ < ρb := by
    rw [← φ.max_norm_fst_norm_snd_splitCoord]
    exact max_lt ((hO₁P ρ hρ).1.1.1.2.1.trans hrρ) ((hO₁P ρ hρ).1.1.1.2.2.trans hrρ)
  have hbd (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) (hb : ρ ∈ hX.morseLatourCellBoundary c x) :
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst = 0 ∧
        ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a, b) = ρ := by
    obtain ⟨b, hb', rfl⟩ := hBρ ρ hb (hO₁P _ hρ).1.2
    refine ⟨(hloc _ (hO₁P _ hρ).1.1.1.1 (hcoord _ hρ)).2.1 ?_, b, hb', rfl⟩
    rw [coe_morseLatourCellComp_apply]
    exact (hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hb')).1
  have hint (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) (hb : ρ ∉ hX.morseLatourCellBoundary c x) :=
    fst_ne_zero_and_splitEntryTime_mem_graph hX hxz' φ hφ hε hε₂ hrε hr (by rw [h2θ]; exact hrε.le)
      (by rw [h2θ]; exact hr) hrρ (fun w hw hwρ ↦ (hloc w hw hwρ).2)
      (hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hb)).1
      (hO₁P _ hρ).1.1.1.1 (hO₁P _ hρ).1.1.1.2.1 (hO₁P _ hρ).1.1.1.2.2 (hO₁P _ hρ).1.1.2 hfy₁.2
      ((hO₁P _ hρ).2 hb)
  -- The reading of the cell by the end, at depth `‖u‖ / ε` and position `v`.
  set Ξ : hX.morseLatourCell c x → ℝ × ({i // ¬φ.weight i = 1} → ℝ) := fun ρ ↦
    (‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ / ε,
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd) with hΞdef
  have hcont : ContinuousOn Ξ O₁ := fun ρ hρ ↦ by
    have hΦ := (φ.continuousAt_splitCoord_coord_toChart (hO₁P ρ hρ).1.1.1.1).comp
      (f := fun ρ : hX.morseLatourCell c x ↦ (ρ : M × (c ⁻¹' Iio (f x) → M)).1)
      (continuous_fst.comp continuous_subtypeVal).continuousAt
    exact ((((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΦ).div_const ε).prodMk
      ((WithLp.continuous_snd 2 _ _).continuousAt.comp hΦ)).continuousWithinAt
  have hinj : InjOn Ξ O₁ := injOn_reading hc a φ hε (fun ρ hρ ↦ (hO₁P ρ hρ).1.1.1.1)
    hbd fun ρ hρ hb ↦ hint ρ hρ hb
  have hw0 : Ξ w = 0 := by
    simp only [hΞdef, hwz, hΦz, WithLp.zero_fst, WithLp.zero_snd, norm_zero, zero_div,
      Prod.mk_zero_zero]
  -- Points of `W^u(x)` with the prescribed reading, converging to `w`.
  obtain ⟨e, heu, hez, heT, hes⟩ :=
    hX.exists_tendsto_toChart_symm_graph φ hφ hε hε₁ hδ hg hgpts hy₁φ hy₁g hy₁.1
  have hΛ := hX.tendsto_morseUnstableRecords_morseLatourCellComp_base hc a hp₁ hap heu hez heT
  set Λ : ℝ × ({i // ¬φ.weight i = 1} → ℝ) → hX.morseLatourCell c x := fun s ↦
    ⟨(e s, fun i ↦ hX.upperLevelPoint (c i) (e s)),
      mem_morseLatourCell.2 (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords
        (fun i ↦ i.property) (hX.mem_morseUnstableRecords.2 ⟨heu s, fun _ ↦ rfl⟩))⟩ with hΛdef
  have hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, Ξ (Λ s) = s := by
    filter_upwards [hes, self_mem_nhdsWithin] with s hs hσ
    obtain ⟨-, hΦ, hg⟩ := hs
    simp only [hΞdef, hΛdef, hΦ]
    refine Prod.ext ?_ rfl
    simp only [WithLp.fst, norm_smul, Real.norm_of_nonneg (le_of_lt hσ), hg]
    field_simp
  obtain ⟨O, δ', χ, hO, hwO, hOO₁, hδ', hχ⟩ := exists_homeomorph_Ico_prod_ball_of_injOn hO₁ hwO₁
    hcont hinj (fun _ _ ↦ div_nonneg (norm_nonneg _) hε.le) hw0 (tendsto_subtype_rng.2 hΛ) hΞΛ
  -- The boundary is the face of depth `0`, so it has a collar.
  have hB : ∀ ρ : O, (ρ : hX.morseLatourCell c x) ∈ hX.morseLatourCellBoundary c x ↔
      (χ ρ : ℝ × ({i // ¬φ.weight i = 1} → ℝ)).1 = 0 := fun ρ ↦ by
    rw [hχ, hΞdef, div_eq_zero_iff, norm_eq_zero, or_iff_left hε.ne']
    exact ⟨fun hb ↦ (hbd _ (hOO₁ ρ.property) hb).1,
      fun h0 ↦ by_contra fun hb ↦ (hint _ (hOO₁ ρ.property) hb).1 h0⟩
  obtain ⟨col, hcol, hcol0⟩ := exists_isCollar_of_homeomorph_Ico_prod_ball hO hδ' χ hB
  exact ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtypeVal, hwO, col, hcol, hcol0⟩

end Cells

end IsAdaptedPseudoGradient

end TauCeti
