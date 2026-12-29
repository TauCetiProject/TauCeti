/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.PDE.YangMills.GaugeComponent
import TauCeti.Analysis.Sobolev.GraphStep.Local
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sobolev maps into a closed subgroup of `U(n)`

Let `G` be a closed subgroup of the unitary group `U(n)`, not necessarily connected. Gauge
transformations of Sobolev regularity are maps `O` from an open set `Ω` of a finite-dimensional
space into the matrices, of Sobolev class `W^{k,p}`, with values in `G` almost everywhere:

* `G.MemWkp k p Ω O μ`, the class `G^{k,p}(Ω)`: `O ∈ W^{k,p}(Ω; M_n(𝕜))` (`TauCeti.MemWkp`) and
  `O x ∈ G` for almost every `x ∈ Ω`;
* `G.MemWkpLoc k p Ω O μ`, the class `G^{k,p}_loc(Ω)`: `O ∈ W^{k,p}(W; M_n(𝕜))` for every open `W`
  whose closure is compact and contained in `Ω`, and `O x ∈ G` for almost every `x ∈ Ω`. With
  balls in place of such `W` this is the same class
  (`ClosedSubgroup.memWkpLoc_iff_forall_closedBall_subset`).

At the critical exponent `p = d/k` these maps need not be continuous, so the group structure
of `G` has to be recovered from their values almost everywhere. This file supplies the basic
properties of both classes. Their elements are bounded, with Frobenius norm `√(card n)` almost
everywhere (`ClosedSubgroup.MemWkpLoc.ae_norm_eq`, `ClosedSubgroup.MemWkpLoc.memLp_top`). The
classes contain restrictions to smaller open sets, constant maps, and smooth `G`-valued maps: on a
neighbourhood of the compact closure of the domain for `G^{k,p}`
(`ClosedSubgroup.memWkp_of_contDiffOn`), and on the domain itself for `G^{k,p}_loc`
(`ClosedSubgroup.memWkpLoc_of_contDiffOn`). Membership in `G^{k,p}_loc` is local: it holds on the
union of an open cover exactly when it holds on every member
(`ClosedSubgroup.memWkpLoc_iSup_iff`). Finally, for `k ≥ 1` and `p ≥ 1` an element of
`G^{k,p}_loc` on a connected domain takes values almost everywhere in a single connected component
of `G` (`ClosedSubgroup.MemWkpLoc.exists_ae_mem_image_connectedComponent`), and for a totally
disconnected `G`, for instance a finite one, the class consists exactly of the maps that are almost
everywhere constant on each connected component of the domain
(`ClosedSubgroup.memWkpLoc_iff_forall_exists_ae_eq`, and
`ClosedSubgroup.memWkpLoc_iff_exists_ae_eq_of_isPreconnected` on a connected domain).

The matrices carry the Frobenius norm `Matrix.Norms.Frobenius`; any other norm on the matrices
gives the same Sobolev classes.

## Main declarations

* `ClosedSubgroup.MemWkp`, `ClosedSubgroup.MemWkpLoc`: the classes `G^{k,p}` and `G^{k,p}_loc`.
* `ClosedSubgroup.MemWkpLoc.ae_norm_eq`, `ClosedSubgroup.MemWkpLoc.memLp_top`: boundedness.
* `ClosedSubgroup.memWkpLoc_iff_forall_closedBall_subset`: the class is detected on balls.
* `ClosedSubgroup.memWkpLoc_iSup_iff`: the sheaf property.
* `ClosedSubgroup.memWkp_of_contDiffOn`, `ClosedSubgroup.memWkpLoc_of_contDiffOn`,
  `ClosedSubgroup.memWkp_const`, `ClosedSubgroup.memWkpLoc_const`: smooth and constant maps.
* `ClosedSubgroup.MemWkpLoc.memW1pLoc`: for `k ≥ 1`, membership in the local class
  `W^{1,p}_loc`; `ClosedSubgroup.memWkpLoc_one_iff` is the characterization at `k = 1`.
* `ClosedSubgroup.MemWkpLoc.exists_ae_mem_image_connectedComponent`: values in one component.
* `ClosedSubgroup.memWkpLoc_iff_forall_exists_ae_eq`,
  `ClosedSubgroup.memWkpLoc_iff_exists_ae_eq_of_isPreconnected`: the class for a totally
  disconnected, for instance finite, group.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal Matrix.Norms.Frobenius

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E]

section Defs

variable (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- `G.MemWkp k p Ω O μ` says that `O` lies in `G^{k,p}(Ω)`: it is in the Sobolev space
`W^{k,p}(Ω; M_n(𝕜))` of matrix-valued maps (`TauCeti.MemWkp`), and takes values in `G` almost
everywhere on `Ω`. -/
def MemWkp (k : ℕ) (p : ℝ≥0∞) (Ω : Opens E) (O : E → Matrix n n 𝕜)
    (μ : Measure E := by volume_tac) : Prop :=
  TauCeti.MemWkp k p Ω O μ ∧
    ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G

/-- `G.MemWkpLoc k p Ω O μ` says that `O` lies in `G^{k,p}_loc(Ω)`: it is in the Sobolev space
`W^{k,p}(W; M_n(𝕜))` on every open `W` whose closure is compact and contained in `Ω`, and takes
values in `G` almost everywhere on `Ω`. No integrability is required near the boundary of `Ω`. -/
def MemWkpLoc (k : ℕ) (p : ℝ≥0∞) (Ω : Opens E) (O : E → Matrix n n 𝕜)
    (μ : Measure E := by volume_tac) : Prop :=
  (∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.MemWkp k p W O μ) ∧
    ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G

end Defs

variable {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {k j : ℕ} {p : ℝ≥0∞} {Ω Ω' : Opens E}
  {O O' : E → Matrix n n 𝕜} {μ : Measure E}

/-! ### Characterization and elementary properties -/

/-- The constructor-and-eliminator form of `ClosedSubgroup.MemWkp`. -/
theorem memWkp_iff : G.MemWkp k p Ω O μ ↔ TauCeti.MemWkp k p Ω O μ ∧
    ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G :=
  Iff.rfl

/-- The constructor-and-eliminator form of `ClosedSubgroup.MemWkpLoc`. -/
theorem memWkpLoc_iff : G.MemWkpLoc k p Ω O μ ↔
    (∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TauCeti.MemWkp k p W O μ) ∧
    ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G :=
  Iff.rfl

/-- An element of `G^{k,p}(Ω)` lies in `W^{k,p}(Ω; M_n(𝕜))`. -/
theorem MemWkp.memWkp (h : G.MemWkp k p Ω O μ) : TauCeti.MemWkp k p Ω O μ :=
  h.1

/-- An element of `G^{k,p}(Ω)` takes values in `G` almost everywhere on `Ω`. -/
theorem MemWkp.ae_mem (h : G.MemWkp k p Ω O μ) :
    ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G :=
  h.2

/-- An element of `G^{k,p}_loc(Ω)` lies in `W^{k,p}(W; M_n(𝕜))` on every open `W` whose closure is
compact and contained in `Ω`. -/
theorem MemWkpLoc.memWkp (h : G.MemWkpLoc k p Ω O μ) {W : Opens E}
    (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TauCeti.MemWkp k p W O μ :=
  h.1 W hW hWΩ

/-- An element of `G^{k,p}_loc(Ω)` takes values in `G` almost everywhere on `Ω`. -/
theorem MemWkpLoc.ae_mem (h : G.MemWkpLoc k p Ω O μ) :
    ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G :=
  h.2

/-- An element of `G^{k,p}_loc(Ω)` lies in `G^{k,p}(W)` on every open `W` whose closure is compact
and contained in `Ω`. -/
theorem MemWkpLoc.memWkp_of_isCompact_closure (h : G.MemWkpLoc k p Ω O μ) {W : Opens E}
    (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    G.MemWkp k p W O μ :=
  ⟨h.memWkp hW hWΩ, ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWΩ) h.ae_mem⟩

/-- `G^{k,p}(Ω) ⊆ G^{k,p}_loc(Ω)`. -/
theorem MemWkp.memWkpLoc (h : G.MemWkp k p Ω O μ) : G.MemWkpLoc k p Ω O μ :=
  ⟨fun _ _ hWΩ => h.memWkp.mono (subset_closure.trans hWΩ), h.ae_mem⟩

/-- **Restriction.** An element of `G^{k,p}(Ω)` lies in `G^{k,p}(Ω')` for every open `Ω' ⊆ Ω`. -/
theorem MemWkp.mono (h : G.MemWkp k p Ω O μ) (hΩ : Ω' ≤ Ω) : G.MemWkp k p Ω' O μ :=
  ⟨h.memWkp.mono hΩ, ae_restrict_of_ae_restrict_of_subset hΩ h.ae_mem⟩

/-- **Restriction.** An element of `G^{k,p}_loc(Ω)` lies in `G^{k,p}_loc(Ω')` for every open
`Ω' ⊆ Ω`. -/
theorem MemWkpLoc.mono (h : G.MemWkpLoc k p Ω O μ) (hΩ : Ω' ≤ Ω) : G.MemWkpLoc k p Ω' O μ :=
  ⟨fun _ hW hWΩ => h.memWkp hW (hWΩ.trans hΩ),
    ae_restrict_of_ae_restrict_of_subset hΩ h.ae_mem⟩

/-- `G^{k,p}(Ω) ⊆ G^{j,p}(Ω)` for `j ≤ k`. -/
theorem MemWkp.of_le (h : G.MemWkp k p Ω O μ) (hjk : j ≤ k) : G.MemWkp j p Ω O μ :=
  ⟨h.memWkp.of_le hjk, h.ae_mem⟩

/-- `G^{k,p}_loc(Ω) ⊆ G^{j,p}_loc(Ω)` for `j ≤ k`. -/
theorem MemWkpLoc.of_le (h : G.MemWkpLoc k p Ω O μ) (hjk : j ≤ k) : G.MemWkpLoc j p Ω O μ :=
  ⟨fun _ hW hWΩ => (h.memWkp hW hWΩ).of_le hjk, h.ae_mem⟩

/-- Membership in `G^{k,p}(Ω)` only depends on the almost-everywhere class of `O` on `Ω`. -/
theorem MemWkp.congr_ae (h : G.MemWkp k p Ω O μ) (hO : O =ᵐ[μ.restrict Ω] O') :
    G.MemWkp k p Ω O' μ :=
  ⟨h.memWkp.congr_ae hO, (h.ae_mem.and hO).mono fun _ hx => hx.2 ▸ hx.1⟩

/-- Membership in `G^{k,p}_loc(Ω)` only depends on the almost-everywhere class of `O` on `Ω`. -/
theorem MemWkpLoc.congr_ae (h : G.MemWkpLoc k p Ω O μ) (hO : O =ᵐ[μ.restrict Ω] O') :
    G.MemWkpLoc k p Ω O' μ :=
  ⟨fun _ hW hWΩ => (h.memWkp hW hWΩ).congr_ae
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWΩ) hO),
    (h.ae_mem.and hO).mono fun _ hx => hx.2 ▸ hx.1⟩

/-! ### Boundedness -/

/-- **Elements of `G^{k,p}_loc` have Frobenius norm `√(card n)`** almost everywhere, as
`G ⊆ U(n)`. -/
theorem MemWkpLoc.ae_norm_eq (h : G.MemWkpLoc k p Ω O μ) :
    ∀ᵐ x ∂μ.restrict Ω, ‖O x‖ = √(Fintype.card n) :=
  h.ae_mem.mono fun _ ⟨g, _, hg⟩ => hg ▸ Matrix.frobenius_norm_of_mem_unitaryGroup _ g.property

/-- **Elements of `G^{k,p}` have Frobenius norm `√(card n)`** almost everywhere, as
`G ⊆ U(n)`. -/
theorem MemWkp.ae_norm_eq (h : G.MemWkp k p Ω O μ) :
    ∀ᵐ x ∂μ.restrict Ω, ‖O x‖ = √(Fintype.card n) :=
  h.memWkpLoc.ae_norm_eq

/-- Elements of `G^{k,p}(Ω)` are essentially bounded on `Ω`. -/
theorem MemWkp.memLp_top (h : G.MemWkp k p Ω O μ) : MemLp O ∞ (μ.restrict Ω) :=
  memLp_top_of_bound h.memWkp.memLp.aestronglyMeasurable _ (h.ae_norm_eq.mono fun _ hx => hx.le)

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BorelSpace E]

omit [BorelSpace E] in
/-- Elements of `G^{k,p}_loc(Ω)` are essentially bounded on `Ω`. -/
theorem MemWkpLoc.memLp_top (h : G.MemWkpLoc k p Ω O μ) : MemLp O ∞ (μ.restrict Ω) :=
  memLp_top_of_bound (locallyIntegrableOn_iff_forall_isCompact_closure.2 fun _ hW hWΩ =>
      (h.memWkp hW hWΩ).locallyIntegrableOn).aestronglyMeasurable _
    (h.ae_norm_eq.mono fun _ hx => hx.le)

/-- **`G^{k,p}_loc` is locally first-order Sobolev.** For `k ≥ 1`, an element of
`G^{k,p}_loc(Ω)` lies in the local class `W^{1,p}_loc(Ω; M_n(𝕜))` (`TauCeti.MemW1pLoc`): it has a
weak derivative on `Ω`, and every weak derivative is locally `Lᵖ` on `Ω`
(`TauCeti.MemW1pLoc.memLpLoc_of_hasWeakFDerivOn`). -/
theorem MemWkpLoc.memW1pLoc (h : G.MemWkpLoc k p Ω O μ) (hk : 1 ≤ k) :
    TauCeti.MemW1pLoc p Ω O μ :=
  TauCeti.memW1pLoc_iff_forall_memWkp_one.2 fun _ hW hWΩ => (h.memWkp hW hWΩ).of_le hk

/-- `G^{1,p}_loc(Ω)` consists of the maps in the local class `W^{1,p}_loc(Ω; M_n(𝕜))` with values in
`G` almost everywhere on `Ω`. -/
theorem memWkpLoc_one_iff : G.MemWkpLoc 1 p Ω O μ ↔ TauCeti.MemW1pLoc p Ω O μ ∧
    ∀ᵐ x ∂μ.restrict Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G := by
  rw [memWkpLoc_iff, TauCeti.memW1pLoc_iff_forall_memWkp_one]

/-! ### Locality -/

/-- **`G^{k,p}_loc` is detected on balls.** A map lies in `G^{k,p}_loc(Ω)` exactly when it lies in
`G^{k,p}(B)` on every open ball `B` whose closed ball is contained in `Ω`. -/
theorem memWkpLoc_iff_forall_closedBall_subset : G.MemWkpLoc k p Ω O μ ↔
    ∀ (x : E) (r : ℝ), Metric.closedBall x r ⊆ Ω →
      G.MemWkp k p ⟨Metric.ball x r, Metric.isOpen_ball⟩ O μ := by
  refine ⟨fun h x r hr => h.memWkp_of_isCompact_closure
    ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall)
    (Metric.closure_ball_subset_closedBall.trans hr), fun h => ⟨fun W hW hWΩ => ?_, ?_⟩⟩
  · refine TauCeti.memWkp_of_forall_mem_closure hW fun x hx => ?_
    obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds (hWΩ hx))
    exact ⟨_, Metric.mem_ball_self hr, (h x r hrΩ).memWkp⟩
  · choose r hr hrΩ using fun y : Ω =>
      Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds y.property)
    exact TauCeti.ae_restrict_of_subset_iUnion_isOpen (t := fun y : Ω => Metric.ball (y : E) (r y))
      (fun _ => Metric.isOpen_ball)
      (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩)
      fun y => (h y (r y) (hrΩ y)).ae_mem

/-- **The sheaf property.** A map lies in `G^{k,p}_loc` on the union of a family of open sets
exactly when it lies in `G^{k,p}_loc` on each of them. -/
theorem memWkpLoc_iSup_iff {ι : Type*} (V : ι → Opens E) :
    G.MemWkpLoc k p (⨆ i, V i) O μ ↔ ∀ i, G.MemWkpLoc k p (V i) O μ := by
  refine ⟨fun h i => h.mono (le_iSup V i), fun h => ⟨fun W hW hWΩ => ?_, ?_⟩⟩
  · refine TauCeti.memWkp_of_forall_mem_closure hW fun x hx => ?_
    obtain ⟨i, hxi⟩ : ∃ i, x ∈ V i := by
      simpa only [← SetLike.mem_coe, Opens.coe_iSup, mem_iUnion] using hWΩ hx
    obtain ⟨U, hUo, hxU, hUV, hUc⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton (V i).isOpen (singleton_subset_iff.2 hxi)
    exact ⟨⟨U, hUo⟩, hxU rfl, (h i).memWkp hUc hUV⟩
  · refine TauCeti.ae_restrict_of_subset_iUnion_isOpen (fun i => (V i).isOpen) ?_
      fun i => (h i).ae_mem
    simp only [Opens.coe_iSup, subset_rfl]

end FiniteDimensional

/-! ### Smooth and constant maps -/

section Smooth

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **Smooth `G`-valued maps lie in `G^{k,p}`.** If `O` is `Cᵏ` on an open neighbourhood `U` of the
compact closure of `Ω` and takes values in `G` on `Ω`, then `O ∈ G^{k,p}(Ω)` for every `p`. -/
theorem memWkp_of_contDiffOn {U : Set E} (hO : ContDiffOn ℝ k O U) (hU : IsOpen U)
    (hΩ : IsCompact (closure (Ω : Set E))) (hΩU : closure (Ω : Set E) ⊆ U)
    (hG : ∀ x ∈ Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    G.MemWkp k p Ω O μ :=
  ⟨hO.memWkp hU hΩ hΩU, ae_restrict_of_forall_mem Ω.isOpen.measurableSet hG⟩

/-- **Smooth `G`-valued maps lie in `G^{k,p}_loc`.** If `O` is `Cᵏ` on `Ω` and takes values in `G`
there, then `O ∈ G^{k,p}_loc(Ω)` for every `p`. -/
theorem memWkpLoc_of_contDiffOn (hO : ContDiffOn ℝ k O Ω)
    (hG : ∀ x ∈ Ω, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    G.MemWkpLoc k p Ω O μ :=
  ⟨fun _ hW hWΩ => hO.memWkp Ω.isOpen hW hWΩ, ae_restrict_of_forall_mem Ω.isOpen.measurableSet hG⟩

/-- Constant maps with value in `G` lie in `G^{k,p}_loc(Ω)`. -/
theorem memWkpLoc_const (g : G) :
    G.MemWkpLoc k p Ω (fun _ => ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) μ :=
  memWkpLoc_of_contDiffOn contDiffOn_const fun _ _ => mem_image_of_mem _ g.property

end Smooth

/-- Constant maps with value in `G` lie in `G^{k,p}(Ω)` on every open `Ω` of finite measure. -/
theorem memWkp_const [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] (g : G)
    (hΩ : μ Ω ≠ ∞) :
    G.MemWkp k p Ω (fun _ => ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) μ :=
  ⟨TauCeti.memWkp_const _ hΩ,
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun _ _ => mem_image_of_mem _ g.property⟩

/-! ### Connected components -/

section Component

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **An element of `G^{k,p}_loc` stays in one connected component of `G`.** If `k ≥ 1` and
`O ∈ G^{k,p}_loc(Ω)` on a preconnected open set `Ω`, then for some `g ∈ G` the map `O` takes values
almost everywhere in the connected component of `g` in `G`. -/
theorem MemWkpLoc.exists_ae_mem_image_connectedComponent
    (h : G.MemWkpLoc k p Ω O μ) (hk : 1 ≤ k) (hΩ : IsPreconnected (Ω : Set E)) :
    ∃ g : G, ∀ᵐ x ∂μ.restrict Ω,
      O x ∈ (fun h : G => ((h : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) ''
        connectedComponent g :=
  let ⟨_, hD, _⟩ := (h.memW1pLoc hk).exists_hasWeakFDerivOn
  G.exists_ae_mem_image_connectedComponent_of_hasWeakFDerivOn hD hΩ h.ae_mem

/-- **`G^{k,p}_loc` for a totally disconnected group on a connected domain.** If `G` is totally
disconnected, for instance finite, `k ≥ 1` and `Ω` is preconnected, a map lies in `G^{k,p}_loc(Ω)`
exactly when it is almost everywhere equal on `Ω` to a constant in `G`. -/
theorem memWkpLoc_iff_exists_ae_eq_of_isPreconnected [TotallyDisconnectedSpace G] (hk : 1 ≤ k)
    (hΩ : IsPreconnected (Ω : Set E)) :
    G.MemWkpLoc k p Ω O μ ↔
      ∃ g : G, O =ᵐ[μ.restrict Ω] fun _ => ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := by
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => (memWkpLoc_const g).congr_ae hg.symm⟩
  obtain ⟨g, hg⟩ := h.exists_ae_mem_image_connectedComponent hk hΩ
  refine ⟨g, hg.mono fun x hx => ?_⟩
  rwa [connectedComponent_eq_singleton, image_singleton, mem_singleton_iff] at hx

/-- **`G^{k,p}_loc` for a totally disconnected group.** If `G` is totally disconnected, for
instance finite, and `k ≥ 1`, a map lies in `G^{k,p}_loc(Ω)` exactly when on each connected
component of `Ω` it is almost everywhere equal to a constant in `G`. -/
theorem memWkpLoc_iff_forall_exists_ae_eq [TotallyDisconnectedSpace G] (hk : 1 ≤ k) :
    G.MemWkpLoc k p Ω O μ ↔ ∀ x ∈ Ω, ∃ g : G,
      O =ᵐ[μ.restrict (connectedComponentIn (Ω : Set E) x)]
        fun _ => ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := by
  -- The connected components of `Ω` are open and cover it.
  let C : Ω → Opens E := fun x => ⟨_, Ω.isOpen.connectedComponentIn (x := (x : E))⟩
  have hC (x : Ω) : G.MemWkpLoc k p (C x) O μ ↔ ∃ g : G,
      O =ᵐ[μ.restrict (connectedComponentIn (Ω : Set E) x)]
        fun _ => ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) :=
    memWkpLoc_iff_exists_ae_eq_of_isPreconnected hk isPreconnected_connectedComponentIn
  refine ⟨fun h x hx => (hC ⟨x, hx⟩).1 (h.mono (connectedComponentIn_subset _ _)), fun h => ?_⟩
  refine ((memWkpLoc_iSup_iff C).2 fun x => (hC x).2 (h x x.property)).mono fun x hx => ?_
  exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, mem_connectedComponentIn hx⟩

end Component

end ClosedSubgroup
