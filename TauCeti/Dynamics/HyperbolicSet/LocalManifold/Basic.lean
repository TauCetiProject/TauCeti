/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Dynamics.LocalProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Local stable manifolds of an invariant set

Let `f` be a map of a manifold `M` which maps a set `Λ` into itself, and let `P x` be a subspace of
`T_xM` for every `x ∈ Λ`. A *family of local stable manifolds* tangent to `P`
(`TauCeti.IsLocalStableManifoldFamily`) consists of `C¹` parametrisations `φ x : P x → M`, embedding
the closed ball of a fixed radius `r₀` of `P x`, with `φ x 0 = x` and derivative at zero the
inclusion of `P x`. The *plaque* of radius `r` at `x` is the image of the closed ball of radius `r`
(`TauCeti.localPlaque`). The map `f` sends the plaque of radius `r` at `x` into that of radius `λr`
at `f x`, the iterates `fⁿ` contract distances on a plaque by `C λⁿ`, and the plaques are
characterised by the dynamics, up to a constant `K` in the radius: with
`W_ε(x) = {y | d(fⁿ x, fⁿ y) ≤ ε for all n ≥ 0}`, the plaque of radius `r` at `x` contains
`W_(r/K)(x)` and is contained in `W_(Kr)(x)`.

The balls are those of a Riemannian metric `g`, which may differ from the one that defines the
distance of `M`; for a hyperbolic set `g` is an adapted metric. Families of local unstable manifolds
of a diffeomorphism are the families of local stable manifolds of its inverse.

The distance of `M` is an extended distance, so that `M` may have several components. The conditions
on the orbits are unchanged if it is replaced by its truncation `min 1 d`, as long as `2 K r₀ < 1`.

Existence for hyperbolic sets is proved in
`TauCeti.Dynamics.HyperbolicSet.LocalManifold.Existence`.

## Main definitions

* `TauCeti.localPlaque`: the plaque of radius `r`.
* `TauCeti.IsGraphInCharts`: the parametrisations are graph parametrisations in charts.
* `TauCeti.IsLocalStableManifoldFamily`: families of local stable manifolds.

## Main results

* `TauCeti.IsLocalStableManifoldFamily.isEmbedding`: the parametrisations are embeddings of the
  closed balls.
* `TauCeti.IsLocalStableManifoldFamily.tendsto_edist_iterate`: the orbits of two points of a plaque
  are asymptotic.
* `TauCeti.IsLocalStableManifoldFamily.localStableSet_subset_localPlaque`,
  `TauCeti.IsLocalStableManifoldFamily.localPlaque_subset_localStableSet`: the dynamical
  characterisation, in terms of `TauCeti.localStableSet`, when the distance of `M` is finite.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

open Bundle Filter Function Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M] {Λ : Set M}

/-- The plaque of radius `r` at `x`: the image under the parametrisation `φ x : P x → M` of the
closed ball of radius `r` of the subspace `P x` of `T_xM`, for the Riemannian metric `g`. -/
def localPlaque (g : RiemannianMetric (TangentSpace I : M → Type _))
    {P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))} (φ : ∀ x : Λ, P x → M) (x : Λ) (r : ℝ) :
    Set M :=
  φ x '' {v | √(g.inner x v v) ≤ r}

section Plaque

variable {g : RiemannianMetric (TangentSpace I : M → Type _)}
  {P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))} {φ : ∀ x : Λ, P x → M} {x : Λ} {r s : ℝ}
  {y : M}

theorem mem_localPlaque_iff :
    y ∈ localPlaque g φ x r ↔ ∃ v : P x, √(g.inner x v v) ≤ r ∧ φ x v = y :=
  Iff.rfl

theorem localPlaque_mono (h : r ≤ s) : localPlaque g φ x r ⊆ localPlaque g φ x s :=
  image_mono fun _ hv ↦ hv.trans h

/-- The closed balls of a Riemannian metric in a subspace of a tangent space are compact. -/
theorem isCompact_setOf_sqrt_inner_le [FiniteDimensional ℝ E]
    (g : RiemannianMetric (TangentSpace I : M → Type _)) {x : M}
    (p : Submodule ℝ (TangentSpace I x)) (r : ℝ) : IsCompact {v : p | √(g.inner x v v) ≤ r} := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : ProperSpace p := FiniteDimensional.proper_real p
  convert isCompact_closedBall (0 : p) r using 1
  ext v
  rw [mem_closedBall_zero_iff, ← Submodule.norm_coe, RiemannianMetric.norm_eq_sqrt_inner g]
  rfl

/-- `IsGraphInCharts g P Q r₀ φ` says that the maps `φ x : P x → M` are graph parametrisations in
charts around the points of `Λ`: for every `x ∈ Λ` there is an extended chart `ψ` whose source
contains `x` such that, for `v ∈ P x` with `|v| ≤ r₀`, the point `φ x v` lies in the source and
`ψ (φ x v) = ψ x + Dψ_x (v + w)` for some `w ∈ Q x` with `|w| ≤ |v|`. The norms are those of `g`. -/
def IsGraphInCharts (g : RiemannianMetric (TangentSpace I : M → Type _))
    (P Q : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))) (r₀ : ℝ) (φ : ∀ x : Λ, P x → M) : Prop :=
  ∀ x : Λ, ∃ p : M, (x : M) ∈ (extChartAt I p).source ∧ ∀ v : P x, √(g.inner x v v) ≤ r₀ →
    φ x v ∈ (extChartAt I p).source ∧ ∃ w ∈ Q x, √(g.inner x w w) ≤ √(g.inner x v v) ∧
      extChartAt I p (φ x v) = extChartAt I p x + mvfderiv I (extChartAt I p) x (v + w)

theorem isGraphInCharts_iff {Q : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))} :
    IsGraphInCharts g P Q r φ ↔ ∀ x : Λ, ∃ p : M, (x : M) ∈ (extChartAt I p).source ∧
      ∀ v : P x, √(g.inner x v v) ≤ r → φ x v ∈ (extChartAt I p).source ∧
        ∃ w ∈ Q x, √(g.inner x w w) ≤ √(g.inner x v v) ∧
          extChartAt I p (φ x v) = extChartAt I p x + mvfderiv I (extChartAt I p) x (v + w) :=
  Iff.rfl

/-- Graph parametrisations in charts on a ball are ones on every smaller ball. -/
theorem IsGraphInCharts.mono {Q : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))}
    (h : IsGraphInCharts g P Q s φ) (hrs : r ≤ s) : IsGraphInCharts g P Q r φ := fun x ↦
  let ⟨p, hp, H⟩ := h x
  ⟨p, hp, fun v hv ↦ H v (hv.trans hrs)⟩

end Plaque

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- `IsLocalStableManifoldFamily g hf P r₀ K C lam φ` says that the maps `φ x : P x → M`, for
`x ∈ Λ`, parametrise local stable manifolds of `f` tangent to the subspaces `P x`, of uniform size
`r₀` for the Riemannian metric `g`:

* `φ x` is `C¹` with injective derivative at the points of the closed ball of radius `r₀`, and
  injective on this ball; `φ x 0 = x`, and the derivative at `0` is the inclusion of `P x`;
* `f` maps the plaque of radius `r ≤ r₀` at `x` into the plaque of radius `lam * r` at `f x`, where
  `lam < 1`;
* `d (fⁿ y) (fⁿ y') ≤ C * lam ^ n * d y y'` for `y` and `y'` in the plaque of radius `r₀`;
* for `0 < r ≤ r₀`, the plaque of radius `r` contains the points `y` with `d (fⁿ x) (fⁿ y) ≤ r / K`
  for all `n`, and its points satisfy `d (fⁿ x) (fⁿ y) ≤ K * r` for all `n`.

The Riemannian metric registered on the tangent bundle only gives the topology and smooth structure
of the subspaces `P x`; it does not enter the estimates. -/
structure IsLocalStableManifoldFamily (g : RiemannianMetric (TangentSpace I : M → Type _))
    {f : M → M} (hf : MapsTo f Λ Λ) (P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M)))
    (r₀ : ℝ) (K C lam : ℝ≥0) (φ : ∀ x : Λ, P x → M) : Prop where
  radius_pos : 0 < r₀
  one_le_K : 1 ≤ K
  lam_lt_one : lam < 1
  map_zero : ∀ x, φ x 0 = x
  contMDiffAt : ∀ x, ∀ v : P x, √(g.inner x v v) ≤ r₀ → ContMDiffAt 𝓘(ℝ, P x) I 1 (φ x) v
  injective_mfderiv : ∀ x, ∀ v : P x, √(g.inner x v v) ≤ r₀ →
    Injective (mfderiv 𝓘(ℝ, P x) I (φ x) v)
  tangentMap_zero : ∀ x, ∀ v : P x,
    tangentMap 𝓘(ℝ, P x) I (φ x) ⟨0, v⟩ = (⟨x, v⟩ : TangentBundle I M)
  injOn : ∀ x, InjOn (φ x) {v | √(g.inner x v v) ≤ r₀}
  mapsTo : ∀ x, ∀ r ≤ r₀,
    MapsTo f (localPlaque g φ x r) (localPlaque g φ ⟨f x, hf x.property⟩ (lam * r))
  edist_iterate_le : ∀ x, ∀ y ∈ localPlaque g φ x r₀, ∀ y' ∈ localPlaque g φ x r₀, ∀ n : ℕ,
    edist (f^[n] y) (f^[n] y') ≤ (C * lam ^ n : ℝ≥0) * edist y y'
  mem_localPlaque : ∀ x : Λ, ∀ r, 0 < r → r ≤ r₀ → ∀ y,
    (∀ n : ℕ, edist (f^[n] x) (f^[n] y) ≤ ENNReal.ofReal (r / K)) → y ∈ localPlaque g φ x r
  edist_iterate_le_of_mem : ∀ x : Λ, ∀ r ≤ r₀, ∀ y ∈ localPlaque g φ x r, ∀ n : ℕ,
    edist (f^[n] x) (f^[n] y) ≤ ENNReal.ofReal (K * r)

namespace IsLocalStableManifoldFamily

variable {g : RiemannianMetric (TangentSpace I : M → Type _)} {f : M → M} {hf : MapsTo f Λ Λ}
  {P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))} {r₀ r : ℝ} {K C lam : ℝ≥0}
  {φ : ∀ x : Λ, P x → M}

/-- The point `x` lies in each plaque at `x` of radius `r ≥ 0`. -/
theorem self_mem_localPlaque (h : IsLocalStableManifoldFamily g hf P r₀ K C lam φ) (x : Λ)
    (hr : 0 ≤ r) : (x : M) ∈ localPlaque g φ x r :=
  mem_localPlaque_iff.2 ⟨0, by simpa using hr, h.map_zero x⟩

/-- A family of local stable manifolds is one for every smaller radius and larger constants. -/
theorem mono (h : IsLocalStableManifoldFamily g hf P r₀ K C lam φ) {r₁ : ℝ} {K' C' : ℝ≥0}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₀) (hK : K ≤ K') (hC : C ≤ C') :
    IsLocalStableManifoldFamily g hf P r₁ K' C' lam φ where
  radius_pos := hr₁
  one_le_K := h.one_le_K.trans hK
  lam_lt_one := h.lam_lt_one
  map_zero := h.map_zero
  contMDiffAt x v hv := h.contMDiffAt x v (hv.trans hr)
  injective_mfderiv x v hv := h.injective_mfderiv x v (hv.trans hr)
  tangentMap_zero := h.tangentMap_zero
  injOn x := (h.injOn x).mono fun _ hv ↦ le_trans hv hr
  mapsTo x r hr' := h.mapsTo x r (hr'.trans hr)
  edist_iterate_le x y hy y' hy' n :=
    (h.edist_iterate_le x y (localPlaque_mono hr hy) y' (localPlaque_mono hr hy') n).trans
      (by gcongr)
  mem_localPlaque x r hr₀ hr' y hy := by
    refine h.mem_localPlaque x r hr₀ (hr'.trans hr) y fun n ↦ (hy n).trans ?_
    have : (0 : ℝ) < K := by exact_mod_cast one_pos.trans_le h.one_le_K
    gcongr
  edist_iterate_le_of_mem x r hr' y hy n := by
    obtain ⟨v, hv, -⟩ := mem_localPlaque_iff.1 hy
    have : 0 ≤ r := (Real.sqrt_nonneg _).trans hv
    exact (h.edist_iterate_le_of_mem x r (hr'.trans hr) y hy n).trans (by gcongr)

/-- The orbits of two points of a plaque are asymptotic. -/
theorem tendsto_edist_iterate (h : IsLocalStableManifoldFamily g hf P r₀ K C lam φ) (x : Λ)
    {y y' : M} (hy : y ∈ localPlaque g φ x r₀) (hy' : y' ∈ localPlaque g φ x r₀) :
    Tendsto (fun n : ℕ ↦ edist (f^[n] y) (f^[n] y')) atTop (𝓝 0) := by
  have hyy' : edist y y' ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    ((edist_triangle_left y y' x).trans (add_le_add (h.edist_iterate_le_of_mem x r₀ le_rfl y hy 0)
      (h.edist_iterate_le_of_mem x r₀ le_rfl y' hy' 0)))
  have hlam : Tendsto (fun n : ℕ ↦ C * lam ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le (a := lam)) h.lam_lt_one).const_mul C
  have hlim : Tendsto (fun n : ℕ ↦ ((C * lam ^ n : ℝ≥0) : ℝ≥0∞) * edist y y') atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 hlam) (Or.inr hyy')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ h.edist_iterate_le x y hy y' hy' n

/-- The restriction of `φ x` to the closed ball of radius `r₀` is an embedding. -/
theorem isEmbedding [FiniteDimensional ℝ E]
    (h : IsLocalStableManifoldFamily g hf P r₀ K C lam φ) (x : Λ) :
    Topology.IsEmbedding fun v : {v : P x | √(g.inner x v v) ≤ r₀} ↦ φ x v := by
  have := I.t1Space M
  have := isCompact_iff_compactSpace.1 (isCompact_setOf_sqrt_inner_le g (P x) r₀)
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact continuousOn_iff_continuous_domRestrict.1
      fun v hv ↦ (h.contMDiffAt x v hv).continuousAt.continuousWithinAt
  · exact injOn_iff_injective.1 (h.injOn x)

end IsLocalStableManifoldFamily

section Dist

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M] {Λ : Set M}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {g : RiemannianMetric (TangentSpace I : M → Type _)} {f : M → M} {hf : MapsTo f Λ Λ}
  {P : ∀ x : Λ, Submodule ℝ (TangentSpace I (x : M))} {r₀ r : ℝ} {K C lam : ℝ≥0}
  {φ : ∀ x : Λ, P x → M}

/-- The local stable set of radius `r / K` lies in the plaque of radius `r`. -/
theorem IsLocalStableManifoldFamily.localStableSet_subset_localPlaque
    (h : IsLocalStableManifoldFamily g hf P r₀ K C lam φ) (x : Λ) (hr : 0 < r) (hr₀ : r ≤ r₀) :
    localStableSet f x (r / K) ⊆ localPlaque g φ x r := fun y hy ↦
  h.mem_localPlaque x r hr hr₀ y fun n ↦ by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (mem_localStableSet_iff.1 hy n)

/-- The plaque of radius `r` lies in the local stable set of radius `K r`. -/
theorem IsLocalStableManifoldFamily.localPlaque_subset_localStableSet
    (h : IsLocalStableManifoldFamily g hf P r₀ K C lam φ) (x : Λ) (hr₀ : r ≤ r₀) :
    localPlaque g φ x r ⊆ localStableSet f x (K * r) := fun y hy ↦ by
  obtain ⟨v, hv, -⟩ := mem_localPlaque_iff.1 hy
  have hr : 0 ≤ r := (Real.sqrt_nonneg _).trans hv
  refine mem_localStableSet_iff.2 fun n ↦ ?_
  have := h.edist_iterate_le_of_mem x r hr₀ y hy n
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg hr)] at this

end Dist

end TauCeti
