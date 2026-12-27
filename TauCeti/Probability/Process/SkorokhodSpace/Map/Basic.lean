/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import TauCeti.Probability.Process.SkorokhodSpace.Convergence
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Composing càdlàg paths with a map of the state space

For a map `f : E → F` of the state spaces, `TauCeti.Cadlag.map f x` is the path `t ↦ f (x t)`. It is
càdlàg when `f` is continuous; for other `f` the composition may fail to be càdlàg, and `map f x` is
then the constant path at `f (x 0)`. The coordinates of a path in a product are its images under the
two projections (`TauCeti.Cadlag.prodMk_map_fst_map_snd`).

For the J1 topologies, `TauCeti.Cadlag.map f` inherits the topological properties of `f`: it is
continuous when `f` is (`Continuous.cadlagMap`), and it is inducing, an embedding or a closed
embedding when `f` is (`Topology.IsInducing.cadlagMap`, `Topology.IsEmbedding.cadlagMap`,
`Topology.IsClosedEmbedding.cadlagMap`). A homeomorphism of the state spaces gives a homeomorphism
of the path spaces (`Homeomorph.cadlagMap`). In particular the J1 topology depends only on the
topology of the state space and not on its extended distance, although the distance
`TauCeti.Cadlag.j1EDist` is defined from it.

A continuous map need not be uniformly continuous, but the values of a path on a bounded interval
have compact closure, and near a compact set a continuous map is uniformly continuous. The time
changes that align a convergent family of paths therefore also align their images. For an inducing
map the same argument applies in the other direction.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Problem 13, p. 151, and §9, pp. 142–144.
-/

public section

open Filter Function Set Topology
open scoped NNReal

namespace TauCeti.Cadlag

section Map

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  {f : E → F}

/-- The path `t ↦ f (x t)`. It is càdlàg when `f` is continuous. If it is not càdlàg, `map f x` is
the constant path at `f (x 0)` (a junk value). -/
noncomputable def map (f : E → F) (x : Cadlag E) : Cadlag F :=
  ofFun (f ∘ x)

/-- The definition of `map` through `ofFun`, for maps `f` that need not be continuous. -/
theorem map_eq_ofFun (f : E → F) (x : Cadlag E) : map f x = ofFun (f ∘ x) := (rfl)

/-- The path `map f x` starts at `f (x 0)`, whether or not `f` is continuous. -/
@[simp] theorem map_apply_zero (f : E → F) (x : Cadlag E) : map f x 0 = f (x 0) := by
  rw [map_eq_ofFun, ofFun_apply_zero, comp_apply]

/-- For continuous `f`, the function underlying `map f x` is `f ∘ x`. -/
@[simp] theorem coe_map (x : Cadlag E) (hf : Continuous f) : ⇑(map f x) = f ∘ x :=
  coe_ofFun (x.isCadlag.continuous_comp hf)

/-- For continuous `f`, the value of `map f x` at `t` is `f (x t)`. -/
theorem map_apply (x : Cadlag E) (hf : Continuous f) (t : ℝ≥0) : map f x t = f (x t) := by
  rw [coe_map x hf, comp_apply]

/-- For continuous `g` and `h`, the path `(g * h) ∘ x` is the product of the paths `g ∘ x` and
`h ∘ x`. -/
@[to_additive /-- For continuous `g` and `h`, the path `(g + h) ∘ x` is the sum of the paths `g ∘ x`
and `h ∘ x`. -/]
theorem coe_map_mul [Mul F] [ContinuousMul F] {g h : E → F} (x : Cadlag E) (hg : Continuous g)
    (hh : Continuous h) : ⇑(map (g * h) x) = map g x * map h x := by
  rw [coe_map x (hg.mul hh), coe_map x hg, coe_map x hh, Pi.mul_comp]

/-- Composing with the identity does not change a path. -/
@[simp] theorem map_id (x : Cadlag E) : map id x = x := by
  rw [map_eq_ofFun, id_comp, ofFun_coe]

/-- The image of a constant path is constant, whether or not `f` is continuous. -/
@[simp] theorem map_const (f : E → F) (e : E) : map f (const e) = const (f e) := by
  have h : f ∘ const e = const (f e) := funext fun t ↦ by simp
  rw [map_eq_ofFun, h, ofFun_coe]

/-- Composing with a constant function gives a constant path. -/
@[simp] theorem map_fun_const (c : F) (x : Cadlag E) : map (fun _ ↦ c) x = const c :=
  ext fun t ↦ by rw [map_apply x continuous_const, const_apply]

/-- Composing with a continuous `f` and then with `g` is composing with `g ∘ f`. The map `g` need
not be continuous. -/
theorem map_map (x : Cadlag E) (g : F → G) (hf : Continuous f) :
    map g (map f x) = map (g ∘ f) x := by
  rw [map_eq_ofFun, coe_map x hf, map_eq_ofFun, comp_assoc]

/-- The first coordinate of the path `prodMk x y` is `x`. -/
@[simp] theorem map_fst_prodMk (x : Cadlag E) (y : Cadlag F) : map Prod.fst (prodMk x y) = x :=
  ext fun t ↦ by rw [map_apply _ continuous_fst, prodMk_apply]

/-- The second coordinate of the path `prodMk x y` is `y`. -/
@[simp] theorem map_snd_prodMk (x : Cadlag E) (y : Cadlag F) : map Prod.snd (prodMk x y) = y :=
  ext fun t ↦ by rw [map_apply _ continuous_snd, prodMk_apply]

/-- A path in a product is the pair of its coordinates. -/
@[simp] theorem prodMk_map_fst_map_snd (z : Cadlag (E × F)) :
    prodMk (map Prod.fst z) (map Prod.snd z) = z :=
  ext fun t ↦ by rw [prodMk_apply, map_apply _ continuous_fst, map_apply _ continuous_snd]

/-- Composition with an injective continuous map is injective on paths. -/
theorem _root_.Function.Injective.cadlagMap (hf : Injective f) (hc : Continuous f) :
    Injective (map f) := fun x y h ↦ ext fun t ↦ hf <| by
  rw [← map_apply x hc, h, map_apply y hc]

end Map

variable {E F ι : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F] {f : E → F}

/-- **Composition with a continuous map is J1-continuous** (Ethier–Kurtz, Chapter 3, Problem 13).
The map `f` need not be uniformly continuous. -/
@[fun_prop]
theorem _root_.Continuous.cadlagMap (hf : Continuous f) : Continuous (map f) := by
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  obtain ⟨r, hr, hx⟩ := tendsto_iff_exists_orderIso_tendstoLocallyUniformly.1
    (tendsto_id (x := 𝓝 y))
  refine tendsto_iff_exists_orderIso_tendstoLocallyUniformly.2 ⟨r, hr, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hx ⊢
  intro K hK
  simpa only [coe_map _ hf, comp_def, id_eq] using
    (y.isCadlag.isCompact_closure_image hK).comp_tendstoUniformlyOn_of_mapsTo
      (fun _ _ ↦ hf.continuousAt) (fun _ ht ↦ subset_closure (mem_image_of_mem _ ht)) (hx K hK)

/-- If `f` induces the topology of `E`, then paths converge in the J1 topology exactly when their
compositions with `f` do. -/
theorem _root_.Topology.IsInducing.tendsto_cadlagMap_iff (hf : IsInducing f) {l : Filter ι}
    {x : ι → Cadlag E} {y : Cadlag E} :
    Tendsto (fun i ↦ map f (x i)) l (𝓝 (map f y)) ↔ Tendsto x l (𝓝 y) := by
  refine ⟨fun h ↦ ?_, (hf.continuous.cadlagMap.tendsto y).comp⟩
  obtain ⟨r, hr, hx⟩ := tendsto_iff_exists_orderIso_tendstoLocallyUniformly.1 h
  refine tendsto_iff_exists_orderIso_tendstoLocallyUniformly.2 ⟨r, hr, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hx ⊢
  exact fun K hK ↦ (hf.tendstoUniformlyOn_comp_iff (y.isCadlag.isCompact_closure_image hK)
    fun _ ht ↦ subset_closure (mem_image_of_mem _ ht)).1
      (by simpa only [coe_map _ hf.continuous, comp_def] using hx K hK)

/-- If `f` induces the topology of `E`, then composition with `f` induces the J1 topology of the
paths in `E`. -/
theorem _root_.Topology.IsInducing.cadlagMap (hf : IsInducing f) : IsInducing (map f) :=
  isInducing_iff_nhds.2 fun y ↦ le_antisymm
    (hf.continuous.cadlagMap.tendsto y).le_comap (hf.tendsto_cadlagMap_iff.1 tendsto_comap)

/-- Composition with a topological embedding is a topological embedding for the J1 topologies. For
instance, the paths in a locally compact space embed into the paths in its one-point
compactification. -/
theorem _root_.Topology.IsEmbedding.cadlagMap (hf : IsEmbedding f) : IsEmbedding (map f) :=
  ⟨hf.isInducing.cadlagMap, hf.injective.cadlagMap hf.continuous⟩

/-- Composition with a closed embedding is a closed embedding for the J1 topologies: a J1-limit of
paths with values in a closed set has its values in that set. -/
theorem _root_.Topology.IsClosedEmbedding.cadlagMap (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (map f) := by
  refine ⟨hf.isEmbedding.cadlagMap, isClosed_iff_forall_filter.2 fun y l _ hl hy ↦ ?_⟩
  -- After time changes, the values of the paths converge at every time.
  obtain ⟨r, -, hr⟩ := tendsto_iff_exists_orderIso_tendstoLocallyUniformly.1 (tendsto_id'.2 hy)
  have hmem (t : ℝ≥0) : y t ∈ range f := by
    refine hf.isClosed_range.mem_of_tendsto
      (hr.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)) ?_
    filter_upwards [le_principal_iff.1 hl]
    rintro _ ⟨x, rfl⟩
    exact ⟨x (r _ t), (map_apply x hf.continuous _).symm⟩
  choose x hx using hmem
  have hfx : f ∘ x = y := funext hx
  have hxc : IsCadlag x := (hf.isInducing.isCadlag_comp_iff hf.isClosed_range).1 (hfx ▸ y.isCadlag)
  exact ⟨⟨x, hxc⟩, ext fun t ↦ by rw [map_apply _ hf.continuous, coe_mk, hx]⟩

/-- Composition with a homeomorphism of the state spaces, as a homeomorphism of the path spaces with
their J1 topologies. For two extended distances inducing the same topology and the identity map, it
says that the two J1 topologies agree. -/
noncomputable def _root_.Homeomorph.cadlagMap (e : E ≃ₜ F) : Cadlag E ≃ₜ Cadlag F where
  toFun := map e
  invFun := map e.symm
  left_inv x := by rw [map_map x e.symm e.continuous, e.symm_comp_self, map_id]
  right_inv x := by rw [map_map x e e.symm.continuous, e.self_comp_symm, map_id]
  continuous_toFun := e.continuous.cadlagMap
  continuous_invFun := e.symm.continuous.cadlagMap

/-- The homeomorphism of path spaces given by `e` is composition with `e`. -/
theorem _root_.Homeomorph.coe_cadlagMap (e : E ≃ₜ F) : ⇑e.cadlagMap = map e := (rfl)

/-- The homeomorphism of path spaces given by `e` applies `e` to every value of a path. -/
@[simp] theorem _root_.Homeomorph.cadlagMap_apply_apply (e : E ≃ₜ F) (x : Cadlag E) (t : ℝ≥0) :
    e.cadlagMap x t = e (x t) := by
  rw [e.coe_cadlagMap, map_apply x e.continuous]

/-- The inverse of the homeomorphism of path spaces given by `e` is the one given by `e.symm`. -/
@[simp] theorem _root_.Homeomorph.cadlagMap_symm (e : E ≃ₜ F) :
    e.cadlagMap.symm = e.symm.cadlagMap := (rfl)

end TauCeti.Cadlag
