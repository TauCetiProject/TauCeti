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
import TauCeti.Topology.Separation.InvFunOn

/-!
# Local collars of the Latour cells at half-trajectories stopping at a critical point

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. Representing cell chain systems of the Latour cells
(`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`) ask for the boundary
`∂Ū(x)` of each Latour cell (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`) to be
collared in `Ū(x)`, and by Brown's collaring theorem (`TauCeti.IsLocallyCollared.isCollared`) it
suffices to collar it near each of its points. This file treats the points that run along an
unbroken trajectory `a` from `x` to a critical point `z ≠ x` and stop at `z`, in every index
difference `ind x = ind z + m + 1`: the concatenations `w = a ⋆ t` with the trivial
half-trajectory `t` at `z` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`). Near `w` the
boundary consists of the concatenations `a' ⋆ b` of unbroken trajectories `a'` from `x` to `z`
near `a` and unbroken half-trajectories `b` leaving `z` and ending on the unstable manifold of `z`
near `z`, and the main theorem (`exists_isCollar_morseLatourCellComp_morseLatourCellBase` in
`IsMorseSmale`) collars it there.

The collar is read off a Morse box at `z`, in the split coordinates `(u, v)` of a Morse chart in
which `X` is linear, `u` contracting and `v` expanding. The orbits of `W^u(x)` near `a` enter the
box along a family of graphs `v ↦ (g (s, v), v)` of the entrance face `‖u‖ = ε`, with a parameter
`s ∈ ℝ^m` for the trajectories from `x` to `z` near `a`, and the point `(g (s, v), v)` determines
`(s, v)` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_entranceFace_graph_prod`). A point
`ρ` of `Ū(x)` near `w` is read as `(‖u‖ / ε, s, v)`: its end gives the depth `‖u‖ / ε` and the
position `v`, and the parameter `s` is read through its record on a level `c j` between `f z` and
the entrance face. The orbit of that record meets the level of the entrance point of `a` at a point
`P ρ` near it, whose orbit enters the box at a point `(g (s, v'), v')` of the graphs; inverting
`(s, v') ↦ (g (s, v'), v')` on a closed ball gives `s` continuously. This is a half-ball chart in
which the boundary is the face of depth `0`.

* The boundary points near `w` are the concatenations `a' ⋆ b` of unbroken factors: the faces of
  the other critical points form a closed set missing `w`. Their ends lie on the unstable manifold
  of `z`, which in the box is the plane `u = 0`. Their points `P ρ` lie on `a'`, in the stable
  manifold `v = 0` of `z`, so `v' = 0`, and `a'` is read off `P ρ`.
* An unbroken half-trajectory near `w` ends at a point `(u, v)` with `u ≠ 0` whose orbit entered the
  box at the point `(g (s, σ v), σ v)`, `σ = ‖u‖ / ε`, at the time `-log σ` before, since an orbit
  crosses the entrance face once
  (`TauCeti.IsAdaptedPseudoGradient.fst_ne_zero_and_splitEntryTime_mem_graph`). So the reading is
  injective near `w`: on the unbroken points as for a single graph
  (`TauCeti.MorseChart.eq_of_splitEntryTime_mem_graph`), and on the boundary points because two
  points on one level whose model orbits meet are equal
  (`TauCeti.MorseChart.eq_of_splitQuadraticFlow_eq`).
* Conversely, flowing the point of the graph of `s` over `σ v` for the time `-log σ` gives, for
  every small `σ > 0`, `s` and `v`, an unbroken half-trajectory with reading `(σ, s, v)`, and these
  converge to `w` as `(σ, s, v)` tends to `0`
  (`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_toChart_symm_graph_prod`).

Since `Ū(x)` is compact, an injective continuous reading whose image fills the half-ball near `0`
is a half-ball chart, and pushing the face of depth `0` into the half-ball is the collar
(`TauCeti.exists_isCollar_of_injOn`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase`: the boundary of the
  Latour cell of `x` is locally collared at the half-trajectories that run along an unbroken
  trajectory to a critical point `z` and stop at `z`, in every index difference.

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
/-- **Near the trivial half-trajectory at `z`, a face is cut out by a closed set.** Let `a` be an
unbroken trajectory from `x` to `z`, for levels dense between the critical values. The boundary
points of `Ū(x)` outside a closed set `B` not containing `a ⋆ t`, for the trivial half-trajectory
`t` at `z`, are the concatenations `a' ⋆ b` at `z` of unbroken factors: `B` is the union of the
faces of the other critical points, finitely many. -/
private theorem IsMorseSmale.exists_isClosed_notMem_morseLatourCellComp_base [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z : criticalPoints 𝓘(ℝ, E) f} (a : hX.morseBrokenTrajectorySpace c x z)
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) :
    ∃ B : Set (hX.morseLatourCell c x), IsClosed B ∧
      hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z) ∉ B ∧
      ∀ ρ ∈ hX.morseLatourCellBoundary c x, ρ ∉ B →
        ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
          ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ := by
  have := hf.finite_criticalPoints.to_subtype
  -- The trivial half-trajectory is unbroken.
  have hbase : hX.morseLatourCellBase c z ∉ hX.morseLatourCellBoundary c z :=
    notMem_morseLatourCellBoundary.2 <| by
      rw [coe_morseLatourCellBase]
      exact hX.mem_morseUnstableRecords.2 ⟨hX.mem_unstableSet_self z.property,
        fun i ↦ (hX.upperLevelPoint_of_le i.property.le).symm⟩
  refine ⟨⋃ (z' : criticalPoints 𝓘(ℝ, E) f) (_ : z' ≠ z),
      range (hX.morseLatourCellComp hc x z'), isClosed_iUnion_of_finite fun z' ↦
        isClosed_iUnion_of_finite fun _ ↦
          h.isClosed_range_morseLatourCellComp (hc := hc) (hf := hf) x z', fun hw ↦ ?_,
      fun ρ hρ hρB ↦ ?_⟩
  · obtain ⟨z', hz', hw⟩ := mem_iUnion₂.1 hw
    exact disjoint_left.1 (hX.disjoint_range_morseLatourCellComp_image hc hdense hz') hw
      ⟨(a, _), ⟨ha, hbase⟩, rfl⟩
  · -- Off the other faces, `ρ` is a concatenation at `z` of unbroken factors.
    have hρ' : ρ ∈ hX.morseLatourCellBoundary c x \
        ⋃ (z' : criticalPoints 𝓘(ℝ, E) f) (_ : z' ≠ z), range (hX.morseLatourCellComp hc x z') :=
      ⟨hρ, hρB⟩
    rw [← hX.image_morseLatourCellComp_compl_prod_compl hc hdense] at hρ'
    obtain ⟨⟨a', b⟩, ⟨ha', hb⟩, rfl⟩ := hρ'
    exact ⟨a', ha', b, hb, rfl⟩

/-- **Reading a point that enters a Morse box on a family of graphs.** In the split model, let `z`
be the point `(σ g (s, σ v), v)`, with `σ > 0` and `‖g (s, σ v)‖ = ε`, whose orbit enters the box
of radius `ε` at `(g (s, σ v), σ v)`. If that entry point is also `(g (S, σ v), σ v)`, on a closed
ball where the point `(g s, s.2)` determines `s`, then the reading `(‖z.fst‖ / ε, S, z.snd)` of
`z` is `(σ, s, v)`. -/
private theorem reading_eq_of_entry_eq_graph {Eₛ Eᵤ P : Type*} [NormedAddCommGroup Eₛ]
    [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] [NormedAddCommGroup P]
    {g : P × Eᵤ → Eₛ} {δ ε σ : ℝ} {s S : P} {v : Eᵤ} {z : WithLp 2 (Eₛ × Eᵤ)} (hε : 0 < ε)
    (hσ : 0 < σ) (hz : z = WithLp.toLp 2 (σ • g (s, σ • v), v)) (hgε : ‖g (s, σ • v)‖ = ε)
    (hinj : ∀ s ∈ Metric.closedBall 0 δ, ∀ s' ∈ Metric.closedBall 0 δ, g s = g s' →
      s.2 = s'.2 → s = s')
    (hs : (s, σ • v) ∈ Metric.closedBall 0 δ) (hS : ‖S‖ ≤ δ)
    (hgr : (splitQuadraticFlow (splitEntryTime ε z) z).fst =
      g (S, (splitQuadraticFlow (splitEntryTime ε z) z).snd)) :
    (‖z.fst‖ / ε, S, z.snd) = (σ, s, v) := by
  have hnorm : ‖σ • g (s, σ • v)‖ = σ * ε := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le, hgε]
  subst hz
  have hne : (WithLp.toLp 2 (σ • g (s, σ • v), v)).fst ≠ 0 := by
    rw [WithLp.toLp_fst, ← norm_pos_iff, hnorm]
    positivity
  have h₁ : ε / (σ * ε) * σ = 1 := by field_simp
  have h₂ : σ * ε / ε = σ := by field_simp
  rw [splitQuadraticFlow_splitEntryTime hε hne] at hgr
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hnorm, smul_smul, h₁, one_smul, h₂] at hgr
  have hS' : (S, σ • v) ∈ Metric.closedBall 0 δ := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hS ((norm_snd_le (s, σ • v)).trans (mem_closedBall_zero_iff.1 hs))
  have hsS : s = S := congrArg Prod.fst (hinj _ hs _ hS' hgr rfl)
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [hnorm, h₂, hsS]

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
/-- **The reading of a Latour cell by the end in a Morse box is injective near `a ⋆ t`.** Let `φ`
be a Morse chart at `z`, and `O₁` a set of points of `Ū(x)` ending in it. For each `ρ ∈ O₁` let
`P ρ` be a point of the chart on a level `d` whose model orbit passes through the point
`(g (R ρ), (R ρ).2)` of a family of graphs on the entrance face. Let the boundary points of `O₁`
be concatenations `a' ⋆ b` at `z` of unbroken factors, ending on the unstable set `u = 0` of `z`,
with `(R ρ).2 = 0` and with `a'` read off `P (a' ⋆ b)`, and let the unbroken points end off it, on
orbits entering the box on the graph of the parameter `(R ρ).1`. Then the reading
`(‖u‖ / ε, (R ρ).1, v)` of the end, in the split coordinates `(u, v)`, is injective on `O₁`. -/
private theorem injOn_reading {x z : criticalPoints 𝓘(ℝ, E) f} {m : ℕ} (φ : MorseChart E f z)
    {ε : ℝ} (hε : 0 < ε)
    {g : EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)}
    {d : ℝ} {P : hX.morseLatourCell c x → M}
    {R : hX.morseLatourCell c x → EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ)}
    {O₁ : Set (hX.morseLatourCell c x)}
    (hsrc : ∀ ρ ∈ O₁, (ρ : M × (c ⁻¹' Iio (f x) → M)).1 ∈ φ.toChart.source)
    (hPV : ∀ ρ ∈ O₁, P ρ ∈ φ.toChart.source ∧ f (P ρ) = d ∧
      WithLp.toLp 2 (g (R ρ), (R ρ).2) =
        splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
          (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
    (hPa : ∀ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z, ∀ b i,
      (a' : c ⁻¹' Ioo (f z) (f x) → M) i =
        hX.levelPoint (c i) (P (hX.morseLatourCellComp hc x z (a', b))))
    (hbd : ∀ ρ ∈ O₁, ρ ∈ hX.morseLatourCellBoundary c x →
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst = 0 ∧
        (R ρ).2 = 0 ∧ ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
          ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ)
    (hint : ∀ ρ ∈ O₁, ρ ∉ hX.morseLatourCellBoundary c x →
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst ≠ 0 ∧
        (splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)))).fst =
        g ((R ρ).1, (splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)))).snd)) :
    InjOn (fun ρ : hX.morseLatourCell c x ↦
      (‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ / ε, (R ρ).1,
        (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd)) O₁ := by
  intro ρ hρ ρ' hρ' hΞ
  have h₁ : ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ =
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ' : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ :=
    (div_left_inj₀ hε.ne').1 (congrArg Prod.fst hΞ)
  have hR₁ : (R ρ).1 = (R ρ').1 := congrArg (fun p ↦ p.2.1) hΞ
  have h₂ : (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd =
      (φ.splitCoord (φ.coord (φ.toChart (ρ' : M × (c ⁻¹' Iio (f x) → M)).1))).snd :=
    congrArg (fun p ↦ p.2.2) hΞ
  by_cases hb : ρ ∈ hX.morseLatourCellBoundary c x <;>
    by_cases hb' : ρ' ∈ hX.morseLatourCellBoundary c x
  · -- Two boundary points `a' ⋆ b`, `a'' ⋆ b'` with the same end on the unstable set of `z`, so
    -- `b = b'`. Their points `P` enter the box at the same point, so they agree, and so do `a'`
    -- and `a''`, which are read off them.
    obtain ⟨hf0, hR0, a', ha', b, hbz, hab⟩ := hbd ρ hρ hb
    obtain ⟨hf0', hR0', a'', ha'', b', hbz', hab'⟩ := hbd ρ' hρ' hb'
    obtain ⟨hPs, hPd, hGR⟩ := hPV ρ hρ
    obtain ⟨hPs₂, hPd₂, hGR₂⟩ := hPV ρ' hρ'
    have hR : R ρ = R ρ' := Prod.ext hR₁ (hR0.trans hR0'.symm)
    have hPP : P ρ = P ρ' := φ.eq_of_splitQuadraticFlow_eq hPs hPs₂ (hPd.trans hPd₂.symm)
      (hGR.symm.trans (hR ▸ hGR₂))
    have hΦ := WithLp.ofLp_injective 2 (Prod.ext (hf0.trans hf0'.symm) h₂)
    have he := ((φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart
      (hsrc _ hρ)).symm.trans ((congrArg (fun v ↦
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm v))) hΦ).trans
      (φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart (hsrc _ hρ'))))
    subst hab hab'
    rw [coe_morseLatourCellComp_apply, coe_morseLatourCellComp_apply] at he
    have hbb' : b = b' := Subtype.ext (hX.injOn_fst_morseUnstableRecords _ _
      (notMem_morseLatourCellBoundary.1 hbz) (notMem_morseLatourCellBoundary.1 hbz') he)
    have ha'a'' : a' = a'' := Subtype.ext <| funext fun i ↦
      (hPa a' ha' b i).trans ((congrArg _ hPP).trans (hPa a'' ha'' b' i).symm)
    rw [ha'a'', hbb']
  · exact absurd (norm_eq_zero.1 (h₁.symm.trans (by rw [(hbd ρ hρ hb).1, norm_zero])))
      (hint ρ' hρ' hb').1
  · exact absurd (norm_eq_zero.1 (h₁.trans (by rw [(hbd ρ' hρ' hb').1, norm_zero])))
      (hint ρ hρ hb).1
  · -- Two unbroken points, whose orbits enter the box on the graph of the same parameter.
    have hgr' := (hint ρ' hρ' hb').2
    rw [← hR₁] at hgr'
    exact Subtype.ext (hX.injOn_fst_morseUnstableRecords _ _
      (notMem_morseLatourCellBoundary.1 hb) (notMem_morseLatourCellBoundary.1 hb')
      (φ.eq_of_splitEntryTime_mem_graph (g := fun v ↦ g ((R ρ).1, v)) (hsrc _ hρ) (hsrc _ hρ')
        (hint ρ hρ hb).2 hgr' h₁ h₂))

include hc in
/-- **The points on a level of the orbits of the records on `c j`.** Let `c j` be a level between
`f z` and `f x`, `d` a level between `c j` and `f x`, and `B` a set of points of `Ū(x)` off which
the boundary points are concatenations `a' ⋆ b` at `z` of unbroken factors. Let `P ρ` be the point
on `d` of the orbit of the record of `ρ` on `c j`. On the points `ρ` off `B` whose ends lie below
`c j`, `P ρ` depends continuously on `ρ` and lies on `W^u(x)`, on the level `d`. For unbroken `ρ`
it is the point on `d` of the orbit of the end, for a boundary point `ρ = a' ⋆ b` off `B` it lies
in the stable set of `z`, and an unbroken trajectory `a'` from `x` to `z` is read off
`P (a' ⋆ b)`. -/
private theorem upperLevelPoint_record {x z : criticalPoints 𝓘(ℝ, E) f}
    {B : Set (hX.morseLatourCell c x)}
    (hBρ : ∀ ρ ∈ hX.morseLatourCellBoundary c x, ρ ∉ B →
      ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
        ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ)
    {j : ι} (hj : c j ∈ Ioo (f z) (f x)) {d : ℝ} (hjd : c j ≤ d) (hdx : d < f x)
    {P : hX.morseLatourCell c x → M}
    (hP : P = fun ρ : hX.morseLatourCell c x ↦
      hX.upperLevelPoint d ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, hj.2⟩)) :
    ContinuousOn P {ρ | ρ ∉ B ∧ f (ρ : M × (c ⁻¹' Iio (f x) → M)).1 < c j} ∧
      (∀ ρ ∈ {ρ | ρ ∉ B ∧ f (ρ : M × (c ⁻¹' Iio (f x) → M)).1 < c j},
        P ρ ∈ hX.flow.unstableSet x ∧ f (P ρ) = d) ∧
      (∀ ρ ∉ hX.morseLatourCellBoundary c x,
        hX.upperLevelPoint d (ρ : M × (c ⁻¹' Iio (f x) → M)).1 = P ρ) ∧
      (∀ ρ ∈ hX.morseLatourCellBoundary c x, ρ ∉ B → P ρ ∈ hX.flow.stableSet z ∧
        ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
          ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ) ∧
      ∀ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z, ∀ b i,
        (a' : c ⁻¹' Ioo (f z) (f x) → M) i =
          hX.levelPoint (c i) (P (hX.morseLatourCellComp hc x z (a', b))) := by
  subst hP
  beta_reduce
  set j₀ : c ⁻¹' Iio (f x) := ⟨j, hj.2⟩
  -- The records on `c j` of the concatenations at `z` are those of their first factor.
  have hcomp (a' : hX.morseBrokenTrajectorySpace c x z) (b : hX.morseLatourCell c z) :
      (hX.morseLatourCellComp hc x z (a', b) : M × (c ⁻¹' Iio (f x) → M)).2 j₀ =
        (a' : c ⁻¹' Ioo (f z) (f x) → M) ⟨j, hj⟩ := by
    rw [coe_morseLatourCellComp_apply]
    exact concatUnstableRecords_of_lt (i := j₀) _ _ _ hj.1
  -- Off `B` and with ends below `c j`, the records on `c j` lie on `W^u(x)`, on the level `c j`.
  have hrec (ρ : hX.morseLatourCell c x)
      (hρ : ρ ∈ {ρ | ρ ∉ B ∧ f (ρ : M × (c ⁻¹' Iio (f x) → M)).1 < c j}) :
      (ρ : M × (c ⁻¹' Iio (f x) → M)).2 j₀ ∈ hX.flow.unstableSet x ∧
        f ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 j₀) = c j := by
    by_cases hb : ρ ∈ hX.morseLatourCellBoundary c x
    · obtain ⟨a', ha', b, -, rfl⟩ := hBρ ρ hb hρ.1
      have ha'r := notMem_morseBrokenTrajectorySpaceBoundary.1 ha'
      rw [hcomp]
      exact ⟨(hX.apply_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryRecords ha'r _).1,
        ((hX.mem_morseTrajectoryRecords.1 ha'r).choose_spec.2 _).1⟩
    · have he := hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hb
      rw [hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hb j₀]
      exact ⟨(hX.upperLevelPoint_mem_unstableSet_iff _ _).2 he,
        hX.apply_upperLevelPoint_of_mem_unstableSet he hj.2 hρ.2⟩
  refine ⟨(hX.continuousOn_upperLevelPoint hdx).comp
      ((continuous_apply j₀).comp (continuous_snd.comp continuous_subtypeVal)).continuousOn
      fun ρ hρ ↦ (hrec ρ hρ).1, fun ρ hρ ↦ ?_, fun ρ hb ↦ ?_, fun ρ hb hρB ↦ ?_,
    fun a' ha' b i ↦ ?_⟩
  · -- The record lies on `W^u(x)` at or below `d`, so its point on `d` lies on `d`.
    obtain ⟨hu, hfu⟩ := hrec ρ hρ
    exact ⟨(hX.upperLevelPoint_mem_unstableSet_iff _ _).2 hu,
      by rw [hX.apply_upperLevelPoint_eq_max hu hdx, hfu, max_eq_right hjd]⟩
  · -- For an unbroken `ρ`, the record on `c j` is the point on `c j` of the orbit of the end.
    rw [hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hb j₀,
      hX.upperLevelPoint_upperLevelPoint
        (hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hb) hjd hdx]
  · -- For a boundary point `a' ⋆ b`, the record lies on `a'`, in the stable set of `z`.
    obtain ⟨a', ha', b, hb', rfl⟩ := hBρ _ hb hρB
    refine ⟨?_, a', ha', b, hb', rfl⟩
    rw [hX.upperLevelPoint_mem_stableSet_iff, hcomp]
    exact (hX.apply_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryRecords
      (notMem_morseBrokenTrajectorySpaceBoundary.1 ha') _).2
  · -- The point on `d` of the orbit of a record of `a'` lies on that orbit.
    obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow d
      ((hX.morseLatourCellComp hc x z (a', b) : M × (c ⁻¹' Iio (f x) → M)).2 j₀)
    rw [ht, hcomp]
    exact hX.apply_eq_levelPoint_flow_of_mem_morseTrajectoryRecords
      (notMem_morseBrokenTrajectorySpaceBoundary.1 ha') _ i t

include hc in
/-- **The boundary of a Latour cell is collared near `a ⋆ t`, given a reading in a Morse box.**
Let `φ` be a Morse chart at `z` in which `X` is linear, `y₁ = φ_{T₁}(p₁)` the point of the
trajectory `a` on the entrance face `‖u‖ = ε` of its box, and `g` a family of graphs of the
entrance face through `y₁`, continuous on a closed ball on which `(g s, s.2)` determines `s`. Let
`O₁` be an open neighbourhood of `w = a ⋆ t` on which `P` is continuous: on `O₁` the ends lie in
a small cube around `z`, and `P ρ` is a point on the level of `y₁` near the entrance face whose
orbit enters the box on the graphs. For unbroken `ρ` it is the point of the orbit of the end on
that level, and a boundary point `ρ = a' ⋆ b` of `O₁` is a concatenation of unbroken factors with
`P ρ` in the stable set `v = 0` of `z` and `a'` read off `P ρ`. Then the reading
`(‖u‖ / ε, s, v)`, with `s` read through the entry point of `P ρ`, is a half-ball chart at `w` in
which the boundary is the face of depth `0`, and the boundary is collared near `w`. -/
private theorem exists_isCollar_of_reading {x z : criticalPoints 𝓘(ℝ, E) f}
    [CompactSpace (hX.morseLatourCell c x)] {m : ℕ} (hxz : (x : M) ≠ z)
    (a : hX.morseBrokenTrajectorySpace c x z) {p₁ : M}
    (hp₁ : p₁ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z)
    (hap : ∀ i, f ((a : c ⁻¹' Ioo (f z) (f x) → M) i) = c i ∧
      ∃ t, hX.flow t p₁ = (a : c ⁻¹' Ioo (f z) (f x) → M) i)
    (φ : MorseChart E f z)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ρb : ℝ} (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρb →
      (w ∈ hX.flow.stableSet z ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
        (w ∈ hX.flow.unstableSet z ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target) {T₁ : ℝ}
    (hy₁φ : hX.flow T₁ p₁ ∈ φ.toChart.source) {δ : ℝ} (hδ : 0 < δ)
    {g : EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)}
    (hg : ContinuousOn g (Metric.closedBall 0 δ))
    (hg₀ : φ.splitCoord (φ.coord (φ.toChart (hX.flow T₁ p₁))) = WithLp.toLp 2 (g 0, 0))
    (hgpts : ∀ s ∈ Metric.closedBall 0 δ, ‖g s‖ = ε ∧
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g s, s.2)))) ∈
        hX.flow.unstableSet x)
    (hginj : ∀ s ∈ Metric.closedBall 0 δ, ∀ s' ∈ Metric.closedBall 0 δ, g s = g s' →
      s.2 = s'.2 → s = s')
    {r : ℝ} (hrε : r < ε) (hr : Module.finrank ℝ E * r ^ 2 < ε ^ 2) (hrρ : r < ρb)
    {P : hX.morseLatourCell c x → M} {O₁ : Set (hX.morseLatourCell c x)} (hO₁ : IsOpen O₁)
    (hw : hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z) ∈
      hX.morseLatourCellBoundary c x)
    (hwO₁ : hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z) ∈ O₁)
    (hPc : ContinuousOn P O₁)
    (hPa : ∀ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z, ∀ b i,
      (a' : c ⁻¹' Ioo (f z) (f x) → M) i =
        hX.levelPoint (c i) (P (hX.morseLatourCellComp hc x z (a', b))))
    (hsrc : ∀ ρ ∈ O₁, (ρ : M × (c ⁻¹' Iio (f x) → M)).1 ∈ φ.toChart.source)
    (hfst : ∀ ρ ∈ O₁,
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ < r)
    (hsnd : ∀ ρ ∈ O₁,
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd‖ < r)
    (hlev : ∀ ρ ∈ O₁, f (ρ : M × (c ⁻¹' Iio (f x) → M)).1 < f (hX.flow T₁ p₁))
    (hPs : ∀ ρ ∈ O₁, P ρ ∈ φ.toChart.source)
    (hP0 : ∀ ρ ∈ O₁, 0 < ‖(φ.splitCoord (φ.coord (φ.toChart (P ρ)))).fst‖)
    (hP2 : ∀ ρ ∈ O₁, ‖(φ.splitCoord (φ.coord (φ.toChart (P ρ)))).fst‖ < 2 * ε)
    (hPr : ∀ ρ ∈ O₁, ‖(φ.splitCoord (φ.coord (φ.toChart (P ρ)))).snd‖ < r / 2)
    (hPf : ∀ ρ ∈ O₁, f (P ρ) = f (hX.flow T₁ p₁))
    (hPg : ∀ ρ ∈ O₁, ∃ s ∈ Metric.closedBall 0 δ, WithLp.toLp 2 (g s, s.2) =
      splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
        (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
    (hPint : ∀ ρ ∈ O₁, ρ ∉ hX.morseLatourCellBoundary c x →
      hX.upperLevelPoint (f (hX.flow T₁ p₁)) (ρ : M × (c ⁻¹' Iio (f x) → M)).1 = P ρ)
    (hPbd : ∀ ρ ∈ O₁, ρ ∈ hX.morseLatourCellBoundary c x →
      (φ.splitCoord (φ.coord (φ.toChart (P ρ)))).snd = 0 ∧
        ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
          ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z), hw⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ r, ψ r ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (r.2 : ℝ) = 0 := by
  set w := hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z)
  have hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦ hε₂ z (by linarith)
  have hfy₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz
    (hX.flow.isInvariant_unstableSet_inter_stableSet x z T₁ hp₁)
  have h2θ : 2 * (r / 2) = r := by ring
  -- The point `(g s, s.2)` determines `s`, continuously, on the closed ball of radius `δ`.
  set Gr : EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ) →
      WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) :=
    fun s ↦ WithLp.toLp 2 (g s, s.2) with hGrdef
  have hGrinj : InjOn Gr (Metric.closedBall 0 δ) := fun s hs s' hs' hss' ↦ by
    have h' := Prod.mk.inj (WithLp.toLp_injective 2 hss')
    exact hginj s hs s' hs' h'.1 h'.2
  have hGrc : ContinuousOn Gr (Metric.closedBall 0 δ) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
      (hg.prodMk continuous_snd.continuousOn)
  have hRc : ContinuousOn (invFunOn Gr (Metric.closedBall 0 δ)) (Gr '' Metric.closedBall 0 δ) :=
    ContinuousOn.continuousOn_invFunOn_image_of_isCompact hGrc (isCompact_closedBall 0 δ)
      subset_rfl hGrinj (by simp)
  have hcoord (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) :
      ‖φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)‖ < ρb := by
    rw [← φ.max_norm_fst_norm_snd_splitCoord]
    exact max_lt ((hfst ρ hρ).trans hrρ) ((hsnd ρ hρ).trans hrρ)
  -- On `O₁`, the entry point of `P ρ` is the point of the graphs over `R ρ`.
  set R : hX.morseLatourCell c x → EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ) :=
    fun ρ ↦ invFunOn Gr (Metric.closedBall 0 δ)
      (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
        (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
  have hPR (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) : R ρ ∈ Metric.closedBall 0 δ ∧
      Gr (R ρ) = splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
        (φ.splitCoord (φ.coord (φ.toChart (P ρ)))) :=
    ⟨invFunOn_mem (f := Gr) (hPg ρ hρ), invFunOn_eq (f := Gr) (hPg ρ hρ)⟩
  -- On `O₁`, the boundary points are concatenations `a' ⋆ b` of unbroken factors, ending on the
  -- unstable set `u = 0` of `z`, and the entry point of `P ρ` has no expanding coordinate.
  have hbd (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) (hb : ρ ∈ hX.morseLatourCellBoundary c x) :
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst = 0 ∧
        (R ρ).2 = 0 ∧ ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
          ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ := by
    obtain ⟨h0, a', ha', b, hb', rfl⟩ := hPbd ρ hρ hb
    refine ⟨(hloc _ (hsrc _ hρ) (hcoord _ hρ)).2.1 ?_, ?_, a', ha', b, hb', rfl⟩
    · rw [coe_morseLatourCellComp_apply]
      exact (hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hb')).1
    · have h2 := congrArg WithLp.snd (hPR _ hρ).2
      simp only [hGrdef, WithLp.toLp_snd, splitQuadraticFlow_apply] at h2
      rw [h2, h0, smul_zero]
  -- On `O₁`, the unbroken points end off the unstable set of `z`, on orbits entering the box on
  -- the graph of the parameter `(R ρ).1`.
  have hint (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) (hb : ρ ∉ hX.morseLatourCellBoundary c x) :
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst ≠ 0 ∧
        (splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)))).fst =
        g ((R ρ).1, (splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)))).snd) := by
    have hGR := (hPR ρ hρ).2
    refine fst_ne_zero_and_splitEntryTime_mem_graph hX hxz φ hφ hε hε₂ hrε hr (θ := r / 2)
      (by rw [h2θ]; exact hrε.le) (by rw [h2θ]; exact hr) hrρ (fun w hw hwρ ↦ (hloc w hw hwρ).2)
      (g := fun v ↦ g ((R ρ).1, v))
      (hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hb) (hsrc ρ hρ) (hfst ρ hρ)
      (hsnd ρ hρ) (hlev ρ hρ) hfy₁.2 ?_
    rw [hPint ρ hρ hb]
    refine ⟨hPs ρ hρ, hP0 ρ hρ, hP2 ρ hρ, hPr ρ hρ, fun _ _ ↦ ?_⟩
    rw [← hGR]
    simp only [hGrdef, WithLp.toLp_fst, WithLp.toLp_snd, Prod.mk.eta]
  -- The reading of the cell at depth `‖u‖ / ε`, parameter `(R ρ).1` and position `v`.
  set Ξ : hX.morseLatourCell c x →
      ℝ × (EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ)) := fun ρ ↦
    (‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ / ε,
      (R ρ).1, (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd)
    with hΞdef
  have hcont : ContinuousOn Ξ O₁ := fun ρ hρ ↦ by
    have hΦ := (φ.continuousAt_splitCoord_coord_toChart (hsrc ρ hρ)).comp
      (f := fun ρ : hX.morseLatourCell c x ↦ (ρ : M × (c ⁻¹' Iio (f x) → M)).1)
      (continuous_fst.comp continuous_subtypeVal).continuousAt
    have hE := (φ.continuousAt_splitQuadraticFlow_splitEntryTime hε (hPs ρ hρ)
      (norm_pos_iff.1 (hP0 ρ hρ))).comp_continuousWithinAt (hPc ρ hρ)
    have hR : ContinuousWithinAt R O₁ ρ :=
      ContinuousWithinAt.comp (x := ρ) (g := invFunOn Gr (Metric.closedBall 0 δ))
        (hRc _ ⟨_, (hPR ρ hρ).1, (hPR ρ hρ).2⟩) hE
        fun ρ' (hρ' : ρ' ∈ O₁) ↦ ⟨_, (hPR ρ' hρ').1, (hPR ρ' hρ').2⟩
    exact (((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΦ).div_const
      ε).continuousWithinAt.prodMk ((continuous_fst.continuousAt.comp_continuousWithinAt hR).prodMk
        ((WithLp.continuous_snd 2 _ _).continuousAt.comp hΦ).continuousWithinAt)
  -- The reading is injective on `O₁`.
  have hinj : InjOn Ξ O₁ := injOn_reading hc φ hε (d := f (hX.flow T₁ p₁)) hsrc
    (fun ρ hρ ↦ ⟨hPs ρ hρ, hPf ρ hρ, (hPR ρ hρ).2⟩) hPa hbd hint
  -- Points of `W^u(x)` with the prescribed reading, converging to `w`.
  obtain ⟨e, heu, hez, heT, hes⟩ := hX.exists_tendsto_toChart_symm_graph_prod φ hφ hε hε₁ hδ
    (hg.continuousWithinAt (Metric.mem_closedBall_self hδ.le)) hgpts hy₁φ hg₀
  have hΛ := hX.tendsto_morseUnstableRecords_morseLatourCellComp_base hc a hp₁ hap heu hez heT
  set Λ : ℝ × (EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ)) →
      hX.morseLatourCell c x := fun s ↦ hX.morseLatourCellOfMemUnstableSet c (heu s) with hΛdef
  have hΛw : Tendsto Λ (𝓝[{s | 0 < s.1}] 0) (𝓝 w) :=
    tendsto_subtype_rng.2 (by simpa only [hΛdef, coe_morseLatourCellOfMemUnstableSet])
  have hsδ : ∀ᶠ s in 𝓝[{s | 0 < s.1}]
      (0 : ℝ × (EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ))),
      ((s.2.1, s.1 • s.2.2) : EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ)) ∈
        Metric.closedBall 0 δ :=
    nhdsWithin_le_nhds (((continuous_snd.fst.prodMk
      (continuous_fst.smul continuous_snd.snd)).tendsto' 0 0 (by simp)).eventually
        (Metric.closedBall_mem_nhds 0 hδ))
  have hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, Ξ (Λ s) = s := by
    filter_upwards [hes, self_mem_nhdsWithin, hΛw.eventually (hO₁.mem_nhds hwO₁), hsδ]
      with s hs hσ hsO hsδ
    have hΛe : ((Λ s : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)).1 = e s := by
      simp only [hΛdef, coe_morseLatourCellOfMemUnstableSet]
    have hgr := (hint (Λ s) hsO
      (hX.morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary c (heu s))).2
    rw [hΛe] at hgr
    simp only [hΞdef]
    rw [hΛe]
    exact reading_eq_of_entry_eq_graph hε hσ hs.2.1 hs.2.2 hginj hsδ
      ((norm_fst_le _).trans (mem_closedBall_zero_iff.1 (hPR (Λ s) hsO).1)) hgr
  -- On a closed, hence compact, neighbourhood of `w` inside `O₁`, the boundary is the face of
  -- depth `0`.
  obtain ⟨N, hNw, hNcl, hNO⟩ := exists_mem_nhds_isClosed_subset (hO₁.mem_nhds hwO₁)
  refine exists_isCollar_of_injOn (w := ⟨w, hw⟩) hNw hNcl.isCompact (hcont.mono hNO)
    (hinj.mono hNO) (fun _ _ ↦ div_nonneg (norm_nonneg _) hε.le) (fun ρ hρ ↦ ?_) hΛw hΞΛ
  rw [hΞdef, div_eq_zero_iff, norm_eq_zero, or_iff_left hε.ne']
  exact ⟨fun hb ↦ (hbd ρ (hNO hρ) hb).1, fun h0 ↦ by_contra fun hb ↦ (hint ρ (hNO hρ) hb).1 h0⟩

include hc in
/-- **The boundary of a Latour cell is locally collared at the half-trajectories stopping at a
critical point.** Let `a` be an unbroken trajectory from `x` to a critical point `z ≠ x`, in any
index difference `ind x = ind z + m + 1`, and let `w = a ⋆ t` be the point of `∂Ū(x)` that runs
along `a` and stops at `z`, for the trivial half-trajectory `t` at `z`. If the levels `c i` are
dense between the critical values, the inclusion of the boundary is collared near `w`: there is an
open neighbourhood `U` of `w` in `∂Ū(x)` with a collar, an open embedding `U × [0, 1) → Ū(x)`
which is the inclusion at depth `0` and meets the boundary only at depth `0`. This is the local
collar of Brown's collaring theorem (`TauCeti.IsLocallyCollared`) at these points. -/
theorem IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z : criticalPoints 𝓘(ℝ, E) f} (hxz : (x : M) ≠ z)
    (a : hX.morseBrokenTrajectorySpace c x z)
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ r, ψ r ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (r.2 : ℝ) = 0 := by
  set w := hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z) with hwdef
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  -- The trajectory `a`, through a point `p₁`.
  obtain ⟨p₁, hp₁, hap⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  -- The index drops along `a`, by some `m + 1`.
  obtain ⟨m, hind⟩ : ∃ m : ℕ,
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + m + 1 :=
    have := h.manifoldMorseIndex_lt hf hxz ⟨p₁, hp₁⟩
    ⟨manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f z - 1, by omega⟩
  -- A Morse box at `z`, whose entrance face the trajectory crosses at `y₁`.
  obtain ⟨φ, ρb, hφ, hρb, hT, hloc⟩ :=
    hX.exists_morseChart_box hf (mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 2 * ε < ρb := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (half_pos hρb))]
      with ε hε hερ
    exact ⟨hε, by linarith⟩
  obtain ⟨ε, ⟨T₁, hy₁φ, hy₁s, hy₁f⟩, hε, hερ⟩ :=
    ((hX.eventually_exists_flow_mem_entranceFace φ hφ hρb (fun w hw hwρ ↦ (hloc w hw hwρ).1)
      hxz hp₁).and hsmall).exists
  have hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦ hT z (by linarith)
  have hy₁ := hX.flow.isInvariant_unstableSet_inter_stableSet x z T₁ hp₁
  have hfy₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz hy₁
  obtain ⟨hnear₁, -⟩ := hX.eventually_of_morseBox_entranceFace φ hε hερ
    (fun w hw hwρ ↦ (hloc w hw hwρ).1) hy₁φ hy₁s hy₁f
  -- The trace of `W^u(x)` on the entrance face, a family of graphs over the expanding factor
  -- with a parameter `s ∈ ℝ^m` for the trajectories from `x` to `z` near `a`.
  obtain ⟨δ, hδ, K, g, hg, hg₀, hgpts, hginj, hgraph⟩ :=
    h.exists_entranceFace_graph_prod hf hind φ hφ hε hε₂ hy₁ hy₁φ hy₁s hy₁f hnear₁
  -- A radius `r` of a cube around `z` in which the ends are read.
  obtain ⟨r, hr0, hrε, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ Module.finrank ℝ E * r ^ 2 < ε ^ 2 := by
    have h₂ : ∀ᶠ r in 𝓝 (0 : ℝ), r < ε ∧ Module.finrank ℝ E * r ^ 2 < ε ^ 2 :=
      ((continuous_id.tendsto' 0 0 rfl).eventually (gt_mem_nhds hε)).and
        (((continuous_const.mul (continuous_pow 2)).tendsto' 0 0 (by simp)).eventually
          (gt_mem_nhds (by positivity)))
    have h₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr0, hr⟩ := (h₁.and (nhdsWithin_le_nhds h₂)).exists
    exact ⟨r, hr0, hr⟩
  -- The points near `y₁` where the entry points of the orbits of `W^u(x)` lie on the graphs.
  set V : Set M := {w | w ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < r / 2 ∧
      (w ∈ hX.flow.stableSet z ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet x → f w = f (hX.flow T₁ p₁) → ∃ s ∈ Metric.closedBall 0 δ,
        WithLp.toLp 2 (g s, s.2) =
          splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
            (φ.splitCoord (φ.coord (φ.toChart w))))}
  have hV : ∀ᶠ w in 𝓝 (hX.flow T₁ p₁), w ∈ V := by
    have h₀ : ((fun v ↦ ‖v.snd‖) ∘ fun w ↦ φ.splitCoord (φ.coord (φ.toChart w)))
        (hX.flow T₁ p₁) < r / 2 := by
      simpa [Function.comp_apply, hy₁s] using half_pos hr0
    filter_upwards [hnear₁, hgraph, ((WithLp.continuous_snd 2 _ _).norm.continuousAt.comp
      (φ.continuousAt_splitCoord_coord_toChart hy₁φ)).eventually (gt_mem_nhds h₀)] with w h₁ h₂ h₃
    exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₃, h₁.2.2.2.2,
      fun hu hl ↦ (h₂ hu hl).imp fun _ hs ↦ ⟨hs.1, hs.2.symm⟩⟩
  -- A level `c j` between `f z` and `f y₁`, which `a` crosses at `a₀`.
  obtain ⟨j, hj⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hfy₁.1
    ((Ioo_subset_Ioo_right hfy₁.2.le).trans (hdense x z))
  have hj' : c j ∈ Ioo (f z) (f x) := ⟨hj.1, hj.2.trans hfy₁.2⟩
  set j₀ : c ⁻¹' Iio (f x) := ⟨j, hj'.2⟩
  obtain ⟨hfa₀, t₀, ht₀⟩ := hap ⟨j, hj'⟩
  have ha₀ : (a : c ⁻¹' Ioo (f z) (f x) → M) ⟨j, hj'⟩ ∈
      hX.flow.unstableSet x ∩ hX.flow.stableSet z :=
    ht₀ ▸ hX.flow.isInvariant_unstableSet_inter_stableSet x z t₀ hp₁
  have hwz : (w : M × (c ⁻¹' Iio (f x) → M)).1 = z := by
    rw [hwdef, coe_morseLatourCellComp_apply, coe_morseLatourCellBase]
  -- The closed set cutting out the face near `w`.
  obtain ⟨B, hBc, hwB, hBρ⟩ := h.exists_isClosed_notMem_morseLatourCellComp_base hc hf hdense a ha
  -- The point `P ρ` on the level of `y₁` of the orbit of the record on `c j`, continuous on the
  -- open set `W₀` of points off `B` with ends below `c j`.
  set W₀ : Set (hX.morseLatourCell c x) :=
    {ρ | ρ ∉ B ∧ f (ρ : M × (c ⁻¹' Iio (f x) → M)).1 < c j}
  have hW₀ : IsOpen W₀ := hBc.isOpen_compl.inter (isOpen_lt
    (hX.mdifferentiable.continuous.comp (continuous_fst.comp continuous_subtypeVal))
    continuous_const)
  set P : hX.morseLatourCell c x → M := fun ρ ↦
    hX.upperLevelPoint (f (hX.flow T₁ p₁)) ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 j₀) with hPdef
  obtain ⟨hPc, hPuf, hPint, hPbd, hPa⟩ :=
    upperLevelPoint_record hc hBρ hj' hj.2.le hfy₁.2 hPdef
  have hPw : P w = hX.flow T₁ p₁ := by
    -- The record of `w` on `c j` is that of `a`.
    have hw₀ :
        (w : M × (c ⁻¹' Iio (f x) → M)).2 j₀ = (a : c ⁻¹' Ioo (f z) (f x) → M) ⟨j, hj'⟩ := by
      rw [hwdef, coe_morseLatourCellComp_apply]
      exact concatUnstableRecords_of_lt (i := j₀) _ _ _ hj'.1
    simp only [hPdef]
    rw [hw₀]
    refine hX.upperLevelPoint_eq_of_flow_eq ha₀.1 hfy₁.2 (by rw [hfa₀]; exact hj.2) rfl
      (t := -(T₁ - t₀)) ?_
    rw [← ht₀, ← Flow.map_add]
    congr 1
    ring
  have hwW₀ : w ∈ W₀ := ⟨hwB, by rw [hwz]; exact hj.1⟩
  -- Near `w`: ends in the cube of radius `r`, in `W₀`, with `P ρ` near `y₁`.
  have hend : Tendsto (fun ρ : hX.morseLatourCell c x ↦ (ρ : M × (c ⁻¹' Iio (f x) → M)).1)
      (𝓝 w) (𝓝 z) := hwz ▸ (continuous_fst.comp continuous_subtypeVal).tendsto w
  have hΦc := (φ.continuousAt_splitCoord_coord_toChart φ.mem_source).tendsto.comp hend
  rw [show φ.splitCoord (φ.coord (φ.toChart z)) = 0 by simp [φ.apply_self]] at hΦc
  have hP : ∀ᶠ ρ : hX.morseLatourCell c x in 𝓝 w,
      (ρ : M × (c ⁻¹' Iio (f x) → M)).1 ∈ φ.toChart.source ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ < r ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd‖ < r ∧
      ρ ∈ W₀ ∧ P ρ ∈ V := by
    filter_upwards [hend.eventually (φ.toChart.open_source.mem_nhds φ.mem_source),
      (((WithLp.continuous_fst 2 _ _).norm.tendsto _).comp hΦc).eventually
        (gt_mem_nhds (by simpa using hr0)),
      (((WithLp.continuous_snd 2 _ _).norm.tendsto _).comp hΦc).eventually
        (gt_mem_nhds (by simpa using hr0)),
      hW₀.mem_nhds hwW₀, (hPw ▸ (hPc.continuousAt (hW₀.mem_nhds hwW₀)).tendsto).eventually hV]
      with ρ h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨O₁, hO₁P, hO₁, hwO₁⟩ := eventually_nhds_iff.1 hP
  -- Split the conditions on `O₁`, and those defining `V`, into separately named facts.
  simp only [forall₂_and] at hO₁P
  obtain ⟨hsrc, hfst, hsnd, hO₁W₀, hO₁V⟩ := hO₁P
  simp only [V, mem_ofPred_eq, forall₂_and] at hO₁V
  obtain ⟨hPs, hP0, hP2, hPr, hPst, hPg⟩ := hO₁V
  -- The reading by the end and the entry point of `P` is a half-ball chart at `w`.
  exact exists_isCollar_of_reading hc hxz a hp₁ hap φ hφ hloc hε hε₂ hy₁φ hδ hg.continuousOn hg₀
    hgpts hginj hrε hr (by linarith) hO₁
    (hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _) hwO₁
    (hPc.mono fun ρ hρ ↦ hO₁W₀ ρ hρ) hPa hsrc hfst hsnd (fun ρ hρ ↦ (hO₁W₀ ρ hρ).2.trans hj.2)
    hPs hP0 hP2 hPr (fun ρ hρ ↦ (hPuf ρ (hO₁W₀ ρ hρ)).2)
    (fun ρ hρ ↦ (hPuf ρ (hO₁W₀ ρ hρ)).elim (hPg ρ hρ)) (fun ρ _ hb ↦ hPint ρ hb)
    fun ρ hρ hb ↦ (hPbd ρ hb (hO₁W₀ ρ hρ).1).imp_left (hPst ρ hρ).1

end Cells

end IsAdaptedPseudoGradient

end TauCeti
