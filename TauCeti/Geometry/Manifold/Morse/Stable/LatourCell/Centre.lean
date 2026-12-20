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
unbroken trajectory `a` from `x` to a critical point `z` and stop at `z`, in every index difference
`ind x - ind z = m + 1`: the concatenations `w = a ⋆ t` with the trivial half-trajectory `t` at `z`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`). Near `w` the boundary consists of the
concatenations `a' ⋆ b` with `a'` an unbroken trajectory from `x` to `z` near `a` and `b` an
unbroken half-trajectory leaving `z` and ending on the unstable manifold of `z` near `z`, and the
main theorem (`exists_isCollar_morseLatourCellComp_morseLatourCellBase` in `IsMorseSmale`) collars
it there.

The collar is read off a Morse box at `z`, in the split coordinates `(u, v)` of a Morse chart in
which `X` is linear, `u` contracting and `v` expanding. A point of `Ū(x)` near `w` is determined by
its end and by a parameter `s ∈ ℝ^m` of the trajectories from `x` to `z` near `a`, and the reading
`(‖u‖ / ε, s, v)` is a half-ball chart in which the boundary is the face of depth `0`.

* The boundary points near `w` are the concatenations `a' ⋆ b` with `a'` and `b` unbroken: the
  faces of the other critical points form a closed set missing `w`. Their ends lie on the unstable
  manifold of `z`, which in the box is the plane `u = 0`.
* The orbits of `W^u(x)` near `a` enter the box along the graphs `v ↦ (g (s, v), v)` of the
  entrance face `‖u‖ = ε`, by the transversality of `W^u(x)` and `W^s(z)`
  (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_entranceFace_graph_prod`), and the point
  `(g (s, v), v)` determines `(s, v)`. The map `(s, v) ↦ (g (s, v), v)` is injective on a compact
  ball, so its inverse is continuous on its image
  (`ContinuousOn.continuousOn_invFunOn_image_of_isCompact`). The parameter of a point of `Ū(x)` near
  `w` is read from its record on a level `c j` just above `f z`: moved up the orbit to the level
  of the point `y₁` where `a` enters the box, and on to the entrance face, it is a point
  `(g (s, v), v)` of the trace, with `v = 0` for the boundary points, whose records follow `a'`.
* An unbroken half-trajectory near `w` ends at a point `(u, v)` with `u ≠ 0`, and its orbit enters
  the box where its point on the level of `y₁` does
  (`TauCeti.IsAdaptedPseudoGradient.fst_ne_zero_and_splitEntryTime_eq_upperLevelPoint`), at the
  point `(g (s, σ v), σ v)`, `σ = ‖u‖ / ε`. So the reading `(σ, s, v)` determines the entry point
  and the end (`TauCeti.MorseChart.eq_of_splitEntryTime_eq`). On the boundary, the parameter
  determines the first factor `a'`, which crosses each level once, and `v` determines the end of
  `b`. So the reading is injective near `w`.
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
  trajectory to a critical point `z` and stop at `z`.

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
/-- **Near the trivial half-trajectory at `z`, the face of `z` is cut out by a closed set.** Let
`a` be an unbroken trajectory from `x` to `z`, for levels dense between the critical values. The
union `B` of the faces of the critical points other than `z`, finitely many, is closed and misses
`a ⋆ t`, for the trivial half-trajectory `t` at `z`, and the boundary points of `Ū(x)` outside `B`
are the concatenations `a' ⋆ b` of an unbroken trajectory `a'` from `x` to `z` and an unbroken
half-trajectory `b`. -/
private theorem IsMorseSmale.exists_isClosed_notMem_morseLatourCellComp_base [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z : criticalPoints 𝓘(ℝ, E) f} {a : hX.morseBrokenTrajectorySpace c x z}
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
  refine ⟨⋃ (z' : criticalPoints 𝓘(ℝ, E) f) (_ : z' ≠ z), range (hX.morseLatourCellComp hc x z'),
    isClosed_iUnion_of_finite fun z' ↦ isClosed_iUnion_of_finite fun _ ↦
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

include hc in
/-- **The records above `f z` of the points near `a ⋆ t` lie on `W^u(x)`.** On a level `c j`
between `f z` and `f x`, the record of an unbroken half-trajectory from `x`, and that of a
concatenation `a' ⋆ b` at `z` with `a'` unbroken, lie on the unstable manifold of `x`. -/
private theorem snd_mem_unstableSet_of_morseLatourCellComp {x z : criticalPoints 𝓘(ℝ, E) f}
    {j : c ⁻¹' Iio (f x)} (hj : f z < c j) {ρ : hX.morseLatourCell c x}
    (hρ : ρ ∉ hX.morseLatourCellBoundary c x ∨
      ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
        ∃ b : hX.morseLatourCell c z, hX.morseLatourCellComp hc x z (a', b) = ρ) :
    (ρ : M × (c ⁻¹' Iio (f x) → M)).2 j ∈ hX.flow.unstableSet x := by
  rcases hρ with hρ | ⟨a', ha', b, rfl⟩
  · rw [hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hρ j]
    obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow (c j) (ρ : M × (c ⁻¹' Iio (f x) → M)).1
    rw [ht]
    exact (Flow.apply_mem_unstableSet_iff _ t).2
      (hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hρ)
  · simp only [coe_morseLatourCellComp_apply]
    rw [concatUnstableRecords_of_lt _ _ _ hj]
    obtain ⟨p', hp', hap'⟩ :=
      hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha')
    obtain ⟨-, t, ht⟩ := hap' ⟨j, hj, j.property⟩
    rw [← ht]
    exact (hX.flow.isInvariant_unstableSet_inter_stableSet x z t hp').1

/-- **A point of the image of a graph is determined by its parameter and its second coordinate.**
For `G s = (g s, s.2)`, two points of the image of `G` on a set `K` with the same second coordinate,
whose preimages chosen by `invFunOn G K` have the same first component, are equal. -/
private theorem eq_of_fst_invFunOn_eq {A B C : Type*} [Nonempty (A × B)] {g : A × B → C}
    {K : Set (A × B)} {e e' : WithLp 2 (C × B)}
    (he : e ∈ (fun s ↦ WithLp.toLp 2 (g s, s.2)) '' K)
    (he' : e' ∈ (fun s ↦ WithLp.toLp 2 (g s, s.2)) '' K)
    (hfst : (invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) K e).1 =
      (invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) K e').1)
    (hsnd : e.snd = e'.snd) : e = e' := by
  have h₁ := invFunOn_eq (f := fun s ↦ WithLp.toLp 2 (g s, s.2)) he
  have h₂ := invFunOn_eq (f := fun s ↦ WithLp.toLp 2 (g s, s.2)) he'
  -- The second component of the preimage is the second coordinate of the point.
  have hs : invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) K e =
      invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) K e' := by
    refine Prod.ext hfst ?_
    have h₁' := congrArg WithLp.snd h₁
    have h₂' := congrArg WithLp.snd h₂
    simp only [WithLp.toLp_snd] at h₁' h₂'
    rw [h₁', h₂', hsnd]
  rw [← h₁, ← h₂, hs]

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

variable (hX) in
/-- **An unbroken trajectory near `a` is determined by where it enters a Morse box.** Let `φ` be a
Morse chart at `z` in which `X` is linear, and `a'`, `a''` unbroken trajectories from `x` to `z`
whose points `q'`, `q''` on a level `ℓ`, moved up from their points on a lower level `c j`, lie near
the entrance face of the box of radius `ε`, with the stable set of `z` the plane `v = 0` there. If
the model entry points of `q'` and `q''` lie on the image of `G (s, v) = (g (s, v), v)` on a set
`K`, and their preimages under `invFunOn G K` have the same first component `s`, then `a' = a''`:
the entry points lie on `v = 0`, so they agree, and so do `q'` and `q''`, whose orbit crosses the
level `c j` once. -/
private theorem eq_of_fst_invFunOn_splitEntryTime_upperLevelPoint_eq
    {x z : criticalPoints 𝓘(ℝ, E) f} (φ : MorseChart E f z)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {A : Type*} [Nonempty (A × ({i // ¬φ.weight i = 1} → ℝ))]
    {g : A × ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)}
    {K : Set (A × ({i // ¬φ.weight i = 1} → ℝ))} {ℓ : ℝ} (hℓ : ℓ < f x)
    {j : c ⁻¹' Ioo (f z) (f x)} (hjℓ : c j < ℓ) {a' a'' : hX.morseBrokenTrajectorySpace c x z}
    (ha' : a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z)
    (ha'' : a'' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z)
    (hq : ∀ q ∈ ({hX.upperLevelPoint ℓ ((a' : c ⁻¹' Ioo (f z) (f x) → M) j),
        hX.upperLevelPoint ℓ ((a'' : c ⁻¹' Ioo (f z) (f x) → M) j)} : Set M),
      q ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart q))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q))).snd‖ < ε ∧
      (q ∈ hX.flow.stableSet z ↔ (φ.splitCoord (φ.coord (φ.toChart q))).snd = 0) ∧
      splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart q))))
        (φ.splitCoord (φ.coord (φ.toChart q))) ∈ (fun s ↦ WithLp.toLp 2 (g s, s.2)) '' K)
    (hS : (invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) K (splitQuadraticFlow (splitEntryTime ε
        (φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint ℓ
          ((a' : c ⁻¹' Ioo (f z) (f x) → M) j))))))
        (φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint ℓ
          ((a' : c ⁻¹' Ioo (f z) (f x) → M) j))))))).1 =
      (invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) K (splitQuadraticFlow (splitEntryTime ε
        (φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint ℓ
          ((a'' : c ⁻¹' Ioo (f z) (f x) → M) j))))))
        (φ.splitCoord (φ.coord (φ.toChart (hX.upperLevelPoint ℓ
          ((a'' : c ⁻¹' Ioo (f z) (f x) → M) j))))))).1) :
    a' = a'' := by
  obtain ⟨p', -, hap'⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha')
  obtain ⟨p'', -, hap''⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha'')
  have hm' := hX.apply_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryRecords
    (notMem_morseBrokenTrajectorySpaceBoundary.1 ha') j
  have hm'' := hX.apply_mem_unstableSet_inter_stableSet_of_mem_morseTrajectoryRecords
    (notMem_morseBrokenTrajectorySpaceBoundary.1 ha'') j
  obtain ⟨h₁, h₁0, h₁f, h₁s, h₁st, h₁G⟩ := hq _ (Or.inl rfl)
  obtain ⟨h₂, h₂0, h₂f, h₂s, h₂st, h₂G⟩ := hq _ (Or.inr rfl)
  -- On `W^s(z)` the entry points have `v = 0`, so they agree.
  have hE := eq_of_fst_invFunOn_eq h₁G h₂G hS <| by
    rw [snd_splitQuadraticFlow_splitEntryTime hε (norm_pos_iff.1 h₁0),
      snd_splitQuadraticFlow_splitEntryTime hε (norm_pos_iff.1 h₂0),
      h₁st.1 (hX.upperLevelPoint_mem_unstableSet_inter_stableSet hm' ℓ).2,
      h₂st.1 (hX.upperLevelPoint_mem_unstableSet_inter_stableSet hm'' ℓ).2, smul_zero, smul_zero]
  -- So the points on the level `ℓ` agree, and so do the points of their orbit on `c j`.
  have hPP := hX.eq_of_splitEntryTime_eq_of_apply_eq φ hφ hε hε₂ ⟨h₁, h₁f, h₁s⟩ ⟨h₂, h₂f, h₂s⟩ hE
    ((hX.apply_upperLevelPoint_of_mem_unstableSet hm'.1 hℓ ((hap' j).1.trans_lt hjℓ)).trans
      (hX.apply_upperLevelPoint_of_mem_unstableSet hm''.1 hℓ ((hap'' j).1.trans_lt hjℓ)).symm)
  obtain ⟨t₁, ht₁⟩ := hX.exists_flow_upperLevelPoint_eq ℓ ((a' : c ⁻¹' Ioo (f z) (f x) → M) j)
  obtain ⟨t₂, ht₂⟩ := hX.exists_flow_upperLevelPoint_eq ℓ ((a'' : c ⁻¹' Ioo (f z) (f x) → M) j)
  have hflow : hX.flow (t₂ - t₁) ((a' : c ⁻¹' Ioo (f z) (f x) → M) j) =
      (a'' : c ⁻¹' Ioo (f z) (f x) → M) j := by
    rw [← ht₁, ← Flow.map_add, sub_add_cancel, hPP, ht₂]
  exact eq_of_apply_eq_of_notMem_morseBrokenTrajectorySpaceBoundary ha' ha''
    ((hX.flow_eq_self_of_apply_flow_eq (by rw [hflow, (hap'' j).1, (hap' j).1])).symm.trans hflow)

include hc in
/-- **The points of `Ū(x)` near the half-trajectory `a ⋆ t` stopping at `z`.** Let `a` be an
unbroken trajectory from `x` to `z` through `p₁`, `y₁ = φ_{T₁}(p₁)` a point of it, and `c j` a level
between `f z` and `f y₁`, for levels dense between the critical values. Near `a ⋆ t`, every point
`ρ` of `Ū(x)` ends in a given neighbourhood `W` of `z`, below `y₁`; if it lies on the boundary, it
is a concatenation `a' ⋆ b` at `z` of unbroken factors; and its record on `c j` lies on `W^u(x)`
below `y₁`, with upper level point on the level of `y₁` in a given neighbourhood `V` of `y₁`. -/
private theorem IsMorseSmale.eventually_nhds_morseLatourCellComp_base [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z : criticalPoints 𝓘(ℝ, E) f} {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) {p₁ : M}
    (hp₁ : p₁ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z)
    (hap : ∀ i, f ((a : c ⁻¹' Ioo (f z) (f x) → M) i) = c i ∧
      ∃ t, hX.flow t p₁ = (a : c ⁻¹' Ioo (f z) (f x) → M) i)
    {T₁ : ℝ} {j : c ⁻¹' Ioo (f z) (f x)} (hj : c j < f (hX.flow T₁ p₁)) {V W : Set M}
    (hV : V ∈ 𝓝 (hX.flow T₁ p₁)) (hW : W ∈ 𝓝 (z : M)) :
    ∀ᶠ ρ : hX.morseLatourCell c x in
        𝓝 (hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z)),
      (ρ : M × (c ⁻¹' Iio (f x) → M)).1 ∈ W ∧
      f (ρ : M × (c ⁻¹' Iio (f x) → M)).1 < f (hX.flow T₁ p₁) ∧
      (ρ ∈ hX.morseLatourCellBoundary c x → ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
        ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ) ∧
      (ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩ ∈ hX.flow.unstableSet x ∧
      f ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩) < f (hX.flow T₁ p₁) ∧
      hX.upperLevelPoint (f (hX.flow T₁ p₁))
        ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩) ∈ V := by
  set w := hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z) with hwdef
  have hxz' : (x : M) ≠ z := ne_of_apply_ne f (j.property.1.trans j.property.2).ne'
  have hfy₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz'
    (hX.flow.isInvariant_unstableSet_inter_stableSet x z T₁ hp₁)
  obtain ⟨haj, t₀, ht₀⟩ := hap j
  -- The record of `w` on `c j` is the point of `a`, whose upper level point is `y₁`.
  have hwj : (w : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩ = hX.flow t₀ p₁ := by
    rw [ht₀, hwdef]
    simp only [coe_morseLatourCellComp_apply]
    exact concatUnstableRecords_of_lt _ _ _ j.property.1
  have hPw : hX.upperLevelPoint (f (hX.flow T₁ p₁))
      ((w : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩) = hX.flow T₁ p₁ := by
    rw [hwj]
    exact hX.upperLevelPoint_eq_of_flow_eq ((Flow.apply_mem_unstableSet_iff _ t₀).2 hp₁.1)
      hfy₁.2 (by rw [ht₀, haj]; exact hj) rfl (t := t₀ - T₁)
      (by rw [← Flow.map_add, sub_add_cancel])
  -- Off the faces of the other critical points, the records on `c j` lie on `W^u(x)`.
  obtain ⟨B, hBc, hwB, hBρ⟩ := h.exists_isClosed_notMem_morseLatourCellComp_base hc hf hdense ha
  have hrec : ∀ ρ ∉ B, (ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩ ∈
      hX.flow.unstableSet x := fun ρ hρB ↦ snd_mem_unstableSet_of_morseLatourCellComp hc
    j.property.1 <| by
      by_cases hb : ρ ∈ hX.morseLatourCellBoundary c x
      · obtain ⟨a', ha', b, -, hab⟩ := hBρ ρ hb hρB
        exact Or.inr ⟨a', ha', b, hab⟩
      · exact Or.inl hb
  have hrecc : Continuous fun ρ : hX.morseLatourCell c x ↦
      (ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩ :=
    (continuous_apply _).comp (continuous_snd.comp continuous_subtypeVal)
  have hPt : Tendsto (fun ρ : hX.morseLatourCell c x ↦ hX.upperLevelPoint (f (hX.flow T₁ p₁))
      ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩)) (𝓝 w) (𝓝 (hX.flow T₁ p₁)) := by
    have := (((hX.continuousOn_upperLevelPoint hfy₁.2).comp hrecc.continuousOn
      fun ρ hρ ↦ hrec ρ hρ).continuousAt (hBc.isOpen_compl.mem_nhds hwB)).tendsto
    rwa [Function.comp_apply, hPw] at this
  have hwz : (w : M × (c ⁻¹' Iio (f x) → M)).1 = z := by
    rw [hwdef, coe_morseLatourCellComp_apply, coe_morseLatourCellBase]
  have hend : Tendsto (fun ρ : hX.morseLatourCell c x ↦ (ρ : M × (c ⁻¹' Iio (f x) → M)).1)
      (𝓝 w) (𝓝 z) := hwz ▸ (continuous_fst.comp continuous_subtypeVal).tendsto w
  have hrecf := ((hX.mdifferentiable.continuous.comp hrecc).tendsto w).eventually
    (gt_mem_nhds (show f ((w : M × (c ⁻¹' Iio (f x) → M)).2 ⟨j, j.property.2⟩) < f (hX.flow T₁ p₁)
      by rw [hwj, ht₀, haj]; exact hj))
  filter_upwards [hend.eventually hW,
    ((hX.mdifferentiable.continuous.tendsto _).comp hend).eventually (gt_mem_nhds hfy₁.1),
    hBc.isOpen_compl.mem_nhds hwB, hrecf, hPt.eventually hV] with ρ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, fun hb ↦ hBρ ρ hb h₃, hrec ρ h₃, h₄, h₅⟩

include hc in
/-- **The reading of a Latour cell by the end in a Morse box and a trajectory parameter is
injective near `a ⋆ t`.** On a set `O₁` of points of `Ū(x)` ending in a Morse chart at `z`, let the
boundary points be concatenations `a' ⋆ b` with `a'` and `b` unbroken, ending on the unstable set
`u = 0` of `z`, and let the unbroken points end off it. Let `S` be a parameter on `O₁` that
determines the first factor `a'` of a boundary point, and such that the model entry point of the
end of an unbroken point lies on the image of `G (s, v) = (g (s, v), v)` on a set `K`, with `S`
the first component of its preimage under `invFunOn G K`. Then the reading
`(‖u‖ / ε, S, v)` of the end in the split coordinates is injective on `O₁`. -/
private theorem injOn_reading {x z : criticalPoints 𝓘(ℝ, E) f} (φ : MorseChart E f z) {ε : ℝ}
    (hε : 0 < ε) {F : Type*} {S : hX.morseLatourCell c x → F} {O₁ : Set (hX.morseLatourCell c x)}
    (hsrc : ∀ ρ ∈ O₁, (ρ : M × (c ⁻¹' Iio (f x) → M)).1 ∈ φ.toChart.source)
    (hbd : ∀ ρ ∈ O₁, ρ ∈ hX.morseLatourCellBoundary c x →
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst = 0 ∧
        ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
          ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ)
    (hint : ∀ ρ ∈ O₁, ρ ∉ hX.morseLatourCellBoundary c x →
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst ≠ 0)
    (hSbd : ∀ a' a'' b b', a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z →
      a'' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z →
      hX.morseLatourCellComp hc x z (a', b) ∈ O₁ → hX.morseLatourCellComp hc x z (a'', b') ∈ O₁ →
      S (hX.morseLatourCellComp hc x z (a', b)) = S (hX.morseLatourCellComp hc x z (a'', b')) →
      a' = a'')
    [Nonempty (F × ({i // ¬φ.weight i = 1} → ℝ))]
    {g : F × ({i // ¬φ.weight i = 1} → ℝ) → ({i // φ.weight i = 1} → ℝ)}
    {K : Set (F × ({i // ¬φ.weight i = 1} → ℝ))}
    (hSint : ∀ ρ ∈ O₁, ρ ∉ hX.morseLatourCellBoundary c x →
      splitQuadraticFlow (splitEntryTime ε
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
        (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))) ∈
          (fun s ↦ WithLp.toLp 2 (g s, s.2)) '' K ∧
      S ρ = (invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) K (splitQuadraticFlow (splitEntryTime ε
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
        (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))).1) :
    InjOn (fun ρ : hX.morseLatourCell c x ↦
      (‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ / ε, S ρ,
        (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd)) O₁ := by
  intro ρ hρ ρ' hρ' hΞ
  have h₁ : ‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ =
      ‖(φ.splitCoord (φ.coord (φ.toChart (ρ' : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ :=
    (div_left_inj₀ hε.ne').1 (congrArg Prod.fst hΞ)
  have hS := congrArg (fun r ↦ r.2.1) hΞ
  have h₂ := congrArg (fun r ↦ r.2.2) hΞ
  simp only at hS h₂
  by_cases hb : ρ ∈ hX.morseLatourCellBoundary c x <;>
    by_cases hb' : ρ' ∈ hX.morseLatourCellBoundary c x
  · -- Two boundary points `a' ⋆ b`, `a'' ⋆ b'`: the parameter gives `a' = a''`, and then the two
    -- unbroken half-trajectories `b`, `b'` have the same end on the unstable set of `z`.
    obtain ⟨hf0, a', ha', b, hbz, rfl⟩ := hbd ρ hρ hb
    obtain ⟨hf0', a'', ha'', b', hbz', rfl⟩ := hbd ρ' hρ' hb'
    obtain rfl := hSbd a' a'' b b' ha' ha'' hρ hρ' hS
    have hΦ := WithLp.ofLp_injective 2 (Prod.ext (hf0.trans hf0'.symm) h₂)
    have he := ((φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart
      (hsrc _ hρ)).symm.trans ((congrArg (fun v ↦
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm v))) hΦ).trans
      (φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart (hsrc _ hρ'))))
    rw [coe_morseLatourCellComp_apply, coe_morseLatourCellComp_apply] at he
    -- Two points with the same end are equal, if they are unbroken.
    rw [Subtype.ext (hX.injOn_fst_morseUnstableRecords _ _ (notMem_morseLatourCellBoundary.1 hbz)
      (notMem_morseLatourCellBoundary.1 hbz') he)]
  · exact absurd (norm_eq_zero.1 (h₁.symm.trans (by rw [(hbd ρ hρ hb).1, norm_zero])))
      (hint ρ' hρ' hb')
  · exact absurd (norm_eq_zero.1 (h₁.trans (by rw [(hbd ρ' hρ' hb').1, norm_zero])))
      (hint ρ hρ hb)
  · -- Two unbroken points enter the box at the same point of the graph of `g`, and have the same
    -- `‖u‖`, so they have the same end.
    have hsnd : (splitQuadraticFlow (splitEntryTime ε
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
        (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1)))).snd =
        (splitQuadraticFlow (splitEntryTime ε
          (φ.splitCoord (φ.coord (φ.toChart (ρ' : M × (c ⁻¹' Iio (f x) → M)).1))))
        (φ.splitCoord (φ.coord (φ.toChart (ρ' : M × (c ⁻¹' Iio (f x) → M)).1)))).snd := by
      rw [snd_splitQuadraticFlow_splitEntryTime hε (hint ρ hρ hb),
        snd_splitQuadraticFlow_splitEntryTime hε (hint ρ' hρ' hb'), h₁, h₂]
    have hE := eq_of_fst_invFunOn_eq (hSint ρ hρ hb).1 (hSint ρ' hρ' hb').1
      ((hSint ρ hρ hb).2.symm.trans (hS.trans (hSint ρ' hρ' hb').2)) hsnd
    exact Subtype.ext (hX.injOn_fst_morseUnstableRecords _ _ (notMem_morseLatourCellBoundary.1 hb)
      (notMem_morseLatourCellBoundary.1 hb') (φ.eq_of_splitEntryTime_eq (hsrc _ hρ)
        (hsrc _ hρ') hE h₁))

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **The parameter read off the entry points is continuous.** Let `P` be continuous on `O`, with
values in a Morse chart at `z` off the plane `u = 0`, whose model entry points lie on the image of
a map `G` on a set `K` on which the inverse `invFunOn G K` is continuous. Then the first component
of that inverse at the entry point of `P ρ` is continuous on `O`. -/
private theorem continuousOn_fst_invFunOn_splitEntryTime {α A : Type*} [TopologicalSpace α]
    [TopologicalSpace A] {z : M} (φ : MorseChart E f z) {ε : ℝ} (hε : 0 < ε)
    [Nonempty (A × ({i // ¬φ.weight i = 1} → ℝ))]
    {G : A × ({i // ¬φ.weight i = 1} → ℝ) →
      WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    {K : Set (A × ({i // ¬φ.weight i = 1} → ℝ))} (hGinv : ContinuousOn (invFunOn G K) (G '' K))
    {P : α → M} {O : Set α} (hP : ContinuousOn P O)
    (hPs : ∀ ρ ∈ O, P ρ ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart (P ρ)))).fst‖)
    (hPG : ∀ ρ ∈ O, splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
      (φ.splitCoord (φ.coord (φ.toChart (P ρ)))) ∈ G '' K) :
    ContinuousOn (fun ρ ↦ (invFunOn G K (splitQuadraticFlow
      (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
      (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))).1) O := fun ρ hρ ↦ by
  have h₂ : ContinuousWithinAt (fun ρ' ↦ splitQuadraticFlow
      (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ')))))
      (φ.splitCoord (φ.coord (φ.toChart (P ρ'))))) O ρ :=
    ContinuousAt.comp_continuousWithinAt (f := P) (x := ρ)
      (φ.continuousAt_splitQuadraticFlow_splitEntryTime hε (hPs ρ hρ).1
        (norm_pos_iff.1 (hPs ρ hρ).2)) (hP ρ hρ)
  exact continuous_fst.continuousAt.comp_continuousWithinAt
    (ContinuousWithinAt.comp (g := invFunOn G K) (hGinv _ (hPG ρ hρ)) h₂ fun ρ' hρ' ↦ hPG ρ' hρ')

include hc in
/-- **Unbroken points with a prescribed reading near `a ⋆ t`.** Let `a` be a trajectory from `x`
to `z` through `p₁`, entering a Morse box at `z` at the point `y₁ = φ_{T₁}(p₁)` of the graph of `g`
over `0`, where the orbits of `W^u(x)` enter along the graphs `v ↦ (g (s, v), v)`. Let `S` be a
parameter of the unbroken points near `a ⋆ t`, read off their model entry points through
`invFunOn G K`, `G (s, v) = (g (s, v), v)`. Then there are unbroken points `Λ (σ, s, v)` of `Ū(x)`,
converging to `a ⋆ t` as `(σ, s, v)` tends to `0` with `σ > 0`, whose reading
`(‖u‖ / ε, S, v)` is `(σ, s, v)`: they end at the points with split coordinates
`(σ g (s, σ v), v)`. -/
private theorem exists_tendsto_reading_eq {x z : criticalPoints 𝓘(ℝ, E) f}
    (a : hX.morseBrokenTrajectorySpace c x z) {p₁ : M}
    (hp₁ : p₁ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z)
    (hap : ∀ i, f ((a : c ⁻¹' Ioo (f z) (f x) → M) i) = c i ∧
      ∃ t, hX.flow t p₁ = (a : c ⁻¹' Ioo (f z) (f x) → M) i)
    (φ : MorseChart E f z)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target) (hδ : 0 < δ)
    {m : ℕ} {g : EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ) →
      ({i // φ.weight i = 1} → ℝ)} (hg : ContinuousOn g (Metric.closedBall 0 δ))
    (hgpts : ∀ s ∈ Metric.closedBall 0 δ, ‖g s‖ = ε ∧
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g s, s.2)))) ∈
        hX.flow.unstableSet x)
    (hginj : InjOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) (Metric.closedBall 0 δ)) {T₁ : ℝ}
    (hy₁φ : hX.flow T₁ p₁ ∈ φ.toChart.source)
    (hg₀ : φ.splitCoord (φ.coord (φ.toChart (hX.flow T₁ p₁))) = WithLp.toLp 2 (g 0, 0))
    {S : hX.morseLatourCell c x → EuclideanSpace ℝ (Fin m)} {O₁ : Set (hX.morseLatourCell c x)}
    (hO₁ : O₁ ∈ 𝓝 (hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z)))
    (hS : ∀ ρ ∈ O₁, ρ ∉ hX.morseLatourCellBoundary c x → S ρ =
      (invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) (Metric.closedBall 0 δ) (splitQuadraticFlow
        (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
        (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))).1) :
    ∃ Λ : ℝ × (EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ)) → hX.morseLatourCell c x,
      Tendsto Λ (𝓝[{s | 0 < s.1}] 0)
        (𝓝 (hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z))) ∧
      ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0,
        (‖(φ.splitCoord (φ.coord (φ.toChart (Λ s : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ / ε,
          S (Λ s), (φ.splitCoord (φ.coord (φ.toChart (Λ s : M × (c ⁻¹' Iio (f x) → M)).1))).snd) =
        s := by
  obtain ⟨e, heu, hez, heT, hes⟩ := hX.exists_tendsto_toChart_symm_graph_prod φ hφ hε hε₁ hδ
    (hg.continuousWithinAt (Metric.mem_closedBall_self hδ.le)) hgpts hy₁φ hg₀
  have hΛw : Tendsto (fun s ↦ hX.morseLatourCellOfMemUnstableSet c (heu s)) (𝓝[{s | 0 < s.1}] 0)
      (𝓝 (hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z))) :=
    tendsto_subtype_rng.2 (by simpa only [coe_morseLatourCellOfMemUnstableSet] using
      hX.tendsto_morseUnstableRecords_morseLatourCellComp_base hc a hp₁ hap heu hez heT)
  refine ⟨_, hΛw, ?_⟩
  have hK : ∀ᶠ s in 𝓝[{s | 0 < s.1}]
      (0 : ℝ × (EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ))),
      ((s.2.1, s.1 • s.2.2) : EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ)) ∈
        Metric.closedBall 0 δ :=
    nhdsWithin_le_nhds <| ((continuous_snd.fst.prodMk (continuous_fst.smul
      continuous_snd.snd)).tendsto' 0 0 (by simp)).eventually (Metric.closedBall_mem_nhds 0 hδ)
  filter_upwards [hes, self_mem_nhdsWithin, hΛw.eventually hO₁, hK] with s hs hσ hsO hsK
  obtain ⟨-, hΦ, hgε⟩ := hs
  -- The end of `Λ s` enters the box at `G (s.2.1, σ s.2.2)`, so its parameter is `s.2.1`.
  have hend : ((hX.morseLatourCellOfMemUnstableSet c (heu s) : hX.morseLatourCell c x) :
      M × (c ⁻¹' Iio (f x) → M)).1 = e s := by
    simp only [coe_morseLatourCellOfMemUnstableSet]
  have hinv : invFunOn (fun s ↦ WithLp.toLp 2 (g s, s.2)) (Metric.closedBall 0 δ)
      (WithLp.toLp 2 (g (s.2.1, s.1 • s.2.2), s.1 • s.2.2)) = (s.2.1, s.1 • s.2.2) :=
    hginj.leftInvOn_invFunOn hsK
  rw [hS _ hsO (hX.morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary c (heu s)), hend,
    hΦ, ← splitPassage_symm_apply, splitPassage_symm_toLp_smul _ hgε hε hσ, hinv, WithLp.toLp_fst,
    WithLp.toLp_snd, norm_smul, Real.norm_of_nonneg (le_of_lt hσ), hgε,
    mul_div_cancel_right₀ _ hε.ne']

include hc in
/-- **The boundary of a Latour cell is locally collared at the half-trajectories stopping at a
critical point.** Let `a` be an unbroken trajectory from `x` to a critical point `z`, and let
`w = a ⋆ t` be the point of `∂Ū(x)` that runs along `a` and stops at `z`, for the trivial
half-trajectory `t` at `z`. If the levels `c i` are dense between the critical values, the
inclusion of the boundary is collared near `w`: there is an open neighbourhood `U` of `w` in
`∂Ū(x)` with a collar, an open embedding `U × [0, 1) → Ū(x)` which is the inclusion at depth `0`
and meets the boundary only at depth `0`. This is the local collar of Brown's collaring theorem
(`TauCeti.IsLocallyCollared`) at these points. -/
theorem IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {x z : criticalPoints 𝓘(ℝ, E) f} {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) :
    ∃ U : Set (hX.morseLatourCellBoundary c x), IsOpen U ∧
      ⟨hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z),
        hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩ ∈ U ∧
      ∃ ψ : U × Ico (0 : ℝ) 1 → hX.morseLatourCell c x,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseLatourCellBoundary c x)) ψ ∧
          ∀ r, ψ r ∈ range (Subtype.val : hX.morseLatourCellBoundary c x → _) →
            (r.2 : ℝ) = 0 := by
  -- The proof builds a reading `Ξ = (‖u‖ / ε, S, v)` of `Ū(x)` near `w = a ⋆ t`, for a parameter
  -- `S` of the trajectories near `a`, and checks the hypotheses of the half-ball collar theorem
  -- `TauCeti.exists_isCollar_of_injOn` for it.
  set w := hX.morseLatourCellComp hc x z (a, hX.morseLatourCellBase c z)
  have hxz' : (x : M) ≠ z :=
    fun h' ↦ (h' ▸ value_lt_of_mem_morseBrokenTrajectorySpace a.property).false
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  -- The trajectory `a`, through a point `p₁`, of index difference `m + 1`.
  obtain ⟨p₁, hp₁, hap⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  have hind := h.manifoldMorseIndex_lt hf hxz' ⟨p₁, hp₁⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, manifoldMorseIndex 𝓘(ℝ, E) f x =
      manifoldMorseIndex 𝓘(ℝ, E) f z + m + 1 :=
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
      hxz' hp₁).and hsmall).exists
  have hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦ hT z (by linarith)
  have hy₁ := hX.flow.isInvariant_unstableSet_inter_stableSet x z T₁ hp₁
  have hfy₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz' hy₁
  obtain ⟨hnear₁, -⟩ := hX.eventually_of_morseBox_entranceFace φ hε hερ
    (fun w hw hwρ ↦ (hloc w hw hwρ).1) hy₁φ hy₁s hy₁f
  -- The trace of `W^u(x)` on the entrance face, the graphs `v ↦ (g (s, v), v)` over the expanding
  -- factor, indexed by a parameter `s ∈ ℝ^m`. The map `G (s, v) = (g (s, v), v)` onto these entry
  -- points has a continuous inverse.
  obtain ⟨δ, hδ, K, g, hg, hg₀, hgpts, hginj, hgraph⟩ :=
    h.exists_entranceFace_graph_prod hf hm φ hφ hε hε₂ hy₁ hy₁φ hy₁s hy₁f hnear₁
  set G : EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ) →
      WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) :=
    fun s ↦ WithLp.toLp 2 (g s, s.2) with hGdef
  have hGinj : InjOn G (Metric.closedBall 0 δ) := fun s hs s' hs' hss' ↦ by
    have h₁ := congrArg (fun e ↦ e.fst) hss'
    have h₂ := congrArg (fun e ↦ e.snd) hss'
    simp only [hGdef, WithLp.toLp_fst, WithLp.toLp_snd] at h₁ h₂
    exact hginj s hs s' hs' h₁ h₂
  have hGinv := ((WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn (hg.continuousOn.prodMk
    continuous_snd.continuousOn) : ContinuousOn G _).continuousOn_invFunOn_image_of_isCompact
      (isCompact_closedBall 0 δ) subset_rfl hGinj (by simp)
  -- A radius `r` of a cube around `z` in which the ends are read.
  obtain ⟨r, hr0, hrε, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ Module.finrank ℝ E * r ^ 2 < ε ^ 2 := by
    have h₂ : ∀ᶠ r in 𝓝 (0 : ℝ), r < ε ∧ Module.finrank ℝ E * r ^ 2 < ε ^ 2 :=
      ((continuous_id.tendsto' 0 0 rfl).eventually (gt_mem_nhds hε)).and
        (((continuous_const.mul (continuous_pow 2)).tendsto' 0 0 (by simp)).eventually
          (gt_mem_nhds (by positivity)))
    exact (Eventually.and (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)
      (nhdsWithin_le_nhds h₂)).exists
  have hrρ : r < ρb := by linarith
  -- A level `c j` between `f z` and `f y₁`. The parameter `S ρ` of a point `ρ` near `w`: its record
  -- on `c j`, moved up to the point `P ρ` on the level of `y₁` and on to the entrance face, is a
  -- point `G (S ρ, v)` of the trace.
  obtain ⟨j, hj⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range hfy₁.1
    ((Ioo_subset_Ioo_right hfy₁.2.le).trans (hdense x z))
  set jj : c ⁻¹' Ioo (f z) (f x) := ⟨j, hj.1, hj.2.trans hfy₁.2⟩
  set P : hX.morseLatourCell c x → M := fun ρ ↦ hX.upperLevelPoint (f (hX.flow T₁ p₁))
    ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨jj, jj.property.2⟩)
  set S : hX.morseLatourCell c x → EuclideanSpace ℝ (Fin m) := fun ρ ↦
    (invFunOn G (Metric.closedBall 0 δ) (splitQuadraticFlow
      (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
      (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))).1
  have hPapp (ρ : hX.morseLatourCell c x) : P ρ = hX.upperLevelPoint (f (hX.flow T₁ p₁))
      ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨jj, jj.property.2⟩) := rfl
  have hSapp (ρ : hX.morseLatourCell c x) : S ρ = (invFunOn G (Metric.closedBall 0 δ)
      (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
        (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))).1 := rfl
  -- The points near `y₁` where the entry points of `W^u(x)` lie on the trace, and the cube of
  -- radius `r` around `z`.
  set V : Set M := {q | q ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart q))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q))).snd‖ < r / 2 ∧
      (q ∈ hX.flow.stableSet z ↔ (φ.splitCoord (φ.coord (φ.toChart q))).snd = 0) ∧
      (q ∈ hX.flow.unstableSet x → f q = f (hX.flow T₁ p₁) →
        splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart q))))
          (φ.splitCoord (φ.coord (φ.toChart q))) ∈ G '' Metric.closedBall 0 δ)}
  have hV : V ∈ 𝓝 (hX.flow T₁ p₁) := by
    have h₀ : ((fun v ↦ ‖v.snd‖) ∘ fun w ↦ φ.splitCoord (φ.coord (φ.toChart w)))
        (hX.flow T₁ p₁) < r / 2 := by
      simpa [Function.comp_apply, hy₁s] using half_pos hr0
    filter_upwards [hnear₁, hgraph, ((WithLp.continuous_snd 2 _ _).norm.continuousAt.comp
      (φ.continuousAt_splitCoord_coord_toChart hy₁φ)).eventually (gt_mem_nhds h₀)] with q h₁ h₂ h₃
    refine ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₃, h₁.2.2.2.2, fun hu hl ↦ ?_⟩
    obtain ⟨s, hs, hs'⟩ := h₂ hu hl
    exact ⟨s, hs, hs'.symm⟩
  have hΦz : φ.splitCoord (φ.coord (φ.toChart z)) = 0 := by simp [φ.apply_self]
  have hW : {q | q ∈ φ.toChart.source ∧ ‖(φ.splitCoord (φ.coord (φ.toChart q))).fst‖ < r ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q))).snd‖ < r} ∈ 𝓝 (z : M) := by
    have hΦc := φ.continuousAt_splitCoord_coord_toChart φ.mem_source
    rw [ContinuousAt, hΦz] at hΦc
    filter_upwards [φ.toChart.open_source.mem_nhds φ.mem_source,
      (((WithLp.continuous_fst 2 _ _).norm.tendsto _).comp hΦc).eventually
        (gt_mem_nhds (by simpa using hr0)),
      (((WithLp.continuous_snd 2 _ _).norm.tendsto _).comp hΦc).eventually
        (gt_mem_nhds (by simpa using hr0))] with q h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  -- An open neighbourhood `O₁` of `w` on which the points end in the cube, and `P` lies in `V`.
  obtain ⟨O₁, hO₁P, hO₁, hwO₁⟩ := eventually_nhds_iff.1
    (h.eventually_nhds_morseLatourCellComp_base hc hf hdense ha hp₁ hap (j := jj) hj.2 hV hW)
  have hPu (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) : P ρ ∈ hX.flow.unstableSet x := by
    obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow (f (hX.flow T₁ p₁))
      ((ρ : M × (c ⁻¹' Iio (f x) → M)).2 ⟨jj, jj.property.2⟩)
    rw [hPapp, ht]
    exact (Flow.apply_mem_unstableSet_iff _ t).2 (hO₁P ρ hρ).2.2.2.1
  have hEG (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) :
      splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
        (φ.splitCoord (φ.coord (φ.toChart (P ρ)))) ∈ G '' Metric.closedBall 0 δ :=
    (hO₁P ρ hρ).2.2.2.2.2.2.2.2.2.2 (hPu ρ hρ) (hX.apply_upperLevelPoint_of_mem_unstableSet
      (hO₁P ρ hρ).2.2.2.1 hfy₁.2 (hO₁P ρ hρ).2.2.2.2.1)
  -- The boundary points end on the unstable set of `z`; the others end off it, and enter the box
  -- where their point `P ρ` does.
  have hbd (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) (hb : ρ ∈ hX.morseLatourCellBoundary c x) :
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst = 0 ∧
        ∃ a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z,
          ∃ b ∉ hX.morseLatourCellBoundary c z, hX.morseLatourCellComp hc x z (a', b) = ρ := by
    obtain ⟨⟨hsrc, hfst, hsnd⟩, -, hBρ, -⟩ := hO₁P ρ hρ
    obtain ⟨a', ha', b, hb', rfl⟩ := hBρ hb
    have hcoord : ‖φ.coord (φ.toChart (hX.morseLatourCellComp hc x z (a', b) :
        M × (c ⁻¹' Iio (f x) → M)).1)‖ < ρb := by
      rw [← φ.max_norm_fst_norm_snd_splitCoord]
      exact max_lt (hfst.trans hrρ) (hsnd.trans hrρ)
    refine ⟨(hloc _ hsrc hcoord).2.1 ?_, a', ha', b, hb', rfl⟩
    rw [coe_morseLatourCellComp_apply]
    exact (hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hb')).1
  have hint (ρ : hX.morseLatourCell c x) (hρ : ρ ∈ O₁) (hb : ρ ∉ hX.morseLatourCellBoundary c x) :
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst ≠ 0 ∧
        splitQuadraticFlow (splitEntryTime ε
            (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))))
          (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))) =
        splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart (P ρ)))))
          (φ.splitCoord (φ.coord (φ.toChart (P ρ)))) := by
    obtain ⟨⟨hsrc, hfst, hsnd⟩, hlev, -, -, -, hPV⟩ := hO₁P ρ hρ
    have heu := hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hb
    -- `P ρ` is the point of the orbit of the end on the level of `y₁`.
    have hPe : P ρ = hX.upperLevelPoint (f (hX.flow T₁ p₁)) (ρ : M × (c ⁻¹' Iio (f x) → M)).1 := by
      rw [hPapp, hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hb]
      exact hX.upperLevelPoint_upperLevelPoint heu hj.2.le hfy₁.2
    rw [← hPapp, hPe] at hPV
    rw [hPe]
    exact hX.fst_ne_zero_and_splitEntryTime_eq_upperLevelPoint hxz' φ hφ hε hε₂ hrε hr
      (by linarith) (by rwa [show 2 * (r / 2) = r by ring]) hrρ (fun w hw hwρ ↦ (hloc w hw hwρ).2)
      heu hsrc hfst hsnd hlev hfy₁.2 ⟨hPV.1, hPV.2.1, hPV.2.2.1, hPV.2.2.2.1⟩
  -- The parameter determines the first factor of a boundary point.
  have hSbd : ∀ a' a'' b b', a' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z →
      a'' ∉ hX.morseBrokenTrajectorySpaceBoundary c x z →
      hX.morseLatourCellComp hc x z (a', b) ∈ O₁ → hX.morseLatourCellComp hc x z (a'', b') ∈ O₁ →
      S (hX.morseLatourCellComp hc x z (a', b)) = S (hX.morseLatourCellComp hc x z (a'', b')) →
      a' = a'' := by
    intro a' a'' b b' ha' ha'' hρ hρ' hS
    have hrecj (a₁ : hX.morseBrokenTrajectorySpace c x z) (b₁ : hX.morseLatourCell c z) :
        (hX.morseLatourCellComp hc x z (a₁, b₁) : M × (c ⁻¹' Iio (f x) → M)).2
          ⟨jj, jj.property.2⟩ = (a₁ : c ⁻¹' Ioo (f z) (f x) → M) jj := by
      simp only [coe_morseLatourCellComp_apply]
      exact concatUnstableRecords_of_lt _ _ _ jj.property.1
    have key (a₁ : hX.morseBrokenTrajectorySpace c x z) (b₁ : hX.morseLatourCell c z)
        (hρ₁ : hX.morseLatourCellComp hc x z (a₁, b₁) ∈ O₁) :
        let q := hX.upperLevelPoint (f (hX.flow T₁ p₁)) ((a₁ : c ⁻¹' Ioo (f z) (f x) → M) jj)
        q ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart q))).fst‖ ∧
          ‖(φ.splitCoord (φ.coord (φ.toChart q))).fst‖ < 2 * ε ∧
          ‖(φ.splitCoord (φ.coord (φ.toChart q))).snd‖ < ε ∧
          (q ∈ hX.flow.stableSet z ↔ (φ.splitCoord (φ.coord (φ.toChart q))).snd = 0) ∧
          splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart q))))
            (φ.splitCoord (φ.coord (φ.toChart q))) ∈ G '' Metric.closedBall 0 δ := by
      have hPV := (hO₁P _ hρ₁).2.2.2.2.2
      have hG := hEG _ hρ₁
      rw [hrecj] at hPV
      rw [hPapp, hrecj] at hG
      exact ⟨hPV.1, hPV.2.1, hPV.2.2.1, hPV.2.2.2.1.trans (by linarith), hPV.2.2.2.2.1, hG⟩
    rw [hSapp, hSapp, hPapp, hPapp, hrecj, hrecj] at hS
    exact eq_of_fst_invFunOn_splitEntryTime_upperLevelPoint_eq hX φ hφ hε hε₂ hfy₁.2 hj.2 ha' ha''
      (by rintro q (rfl | rfl); exacts [key a' b hρ, key a'' b' hρ']) hS
  -- The reading of the cell by the end, at depth `‖u‖ / ε`, parameter `S` and position `v`.
  set Ξ : hX.morseLatourCell c x →
      ℝ × (EuclideanSpace ℝ (Fin m) × ({i // ¬φ.weight i = 1} → ℝ)) := fun ρ ↦
    (‖(φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).fst‖ / ε, S ρ,
      (φ.splitCoord (φ.coord (φ.toChart (ρ : M × (c ⁻¹' Iio (f x) → M)).1))).snd) with hΞdef
  have hScont : ContinuousOn S O₁ :=
    continuousOn_fst_invFunOn_splitEntryTime φ hε hGinv
      ((hX.continuousOn_upperLevelPoint hfy₁.2).comp ((continuous_apply _).comp
        (continuous_snd.comp continuous_subtypeVal)).continuousOn fun ρ hρ ↦ (hO₁P ρ hρ).2.2.2.1)
      (fun ρ hρ ↦ ⟨(hO₁P ρ hρ).2.2.2.2.2.1, (hO₁P ρ hρ).2.2.2.2.2.2.1⟩) hEG
  have hcont : ContinuousOn Ξ O₁ := fun ρ hρ ↦ by
    have hΦ := (φ.continuousAt_splitCoord_coord_toChart (hO₁P ρ hρ).1.1).comp
      (f := fun ρ : hX.morseLatourCell c x ↦ (ρ : M × (c ⁻¹' Iio (f x) → M)).1)
      (continuous_fst.comp continuous_subtypeVal).continuousAt
    exact (((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΦ).div_const
      ε).continuousWithinAt.prodMk ((hScont ρ hρ).prodMk
        ((WithLp.continuous_snd 2 _ _).continuousAt.comp hΦ).continuousWithinAt)
  have hinj : InjOn Ξ O₁ := injOn_reading hc φ hε (fun ρ hρ ↦ (hO₁P ρ hρ).1.1) hbd
    (fun ρ hρ hb ↦ (hint ρ hρ hb).1) hSbd (g := g) (K := Metric.closedBall 0 δ) fun ρ hρ hb ↦ by
      rw [hSapp, (hint ρ hρ hb).2]
      exact ⟨hEG ρ hρ, rfl⟩
  -- Points of `W^u(x)` with the prescribed reading, converging to `w`.
  obtain ⟨Λ, hΛw, hΞΛ⟩ := exists_tendsto_reading_eq hc a hp₁ hap φ hφ hε
    (fun z hz ↦ hε₂ z (by linarith)) hδ hg.continuousOn hgpts hGinj hy₁φ hg₀ (hO₁.mem_nhds hwO₁)
    (S := S) fun ρ hρ hb ↦ by rw [hSapp, (hint ρ hρ hb).2]
  -- A closed, hence compact, neighbourhood of `w` inside `O₁`, on which the boundary is the face
  -- of depth `0`.
  obtain ⟨N, hNw, hNcl, hNO⟩ := exists_mem_nhds_isClosed_subset (hO₁.mem_nhds hwO₁)
  exact exists_isCollar_of_injOn (B := hX.morseLatourCellBoundary c x) hNw hNcl.isCompact
    (hcont.mono hNO) (hinj.mono hNO) (fun _ _ ↦ div_nonneg (norm_nonneg _) hε.le)
    (fun ρ hρ ↦ by
      rw [hΞdef, div_eq_zero_iff, norm_eq_zero, or_iff_left hε.ne']
      exact ⟨fun hb ↦ (hbd _ (hNO hρ) hb).1,
        fun h0 ↦ by_contra fun hb ↦ (hint _ (hNO hρ) hb).1 h0⟩) hΛw hΞΛ

end Cells

end IsAdaptedPseudoGradient

end TauCeti
