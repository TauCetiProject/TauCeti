/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.ArrowCongr
public import TauCeti.LinearAlgebra.LinearPMap.Restrict
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Pulling back a partial linear map along two linear maps

Let `A : E' →ₗ.[R] F'` be a partial linear map, and let `a : E →ₗ[R] E'` and `c : F →ₗ[R] F'` be
linear maps with `c` injective. The **pullback** `A.comap a c : E →ₗ.[R] F` is the partial linear
map whose graph is the preimage of the graph of `A` under `a × c`. Its domain consists of the `x`
with `a x` in the domain of `A` and `A (a x)` in the range of `c`, and `A.comap a c x` is the vector
that `c` sends to `A (a x)`. It is the largest partial linear map that `a` and `c` intertwine with
`A` (`LinearPMap.le_comap_iff`).

Transport along linear equivalences (`LinearPMap.arrowCongr`) and restriction to submodules
(`LinearPMap.restrict`) are pullbacks. Unlike `LinearPMap.restrict`, the pullback needs no
invariance: vectors whose image leaves the range of `c` are left out of the domain.

## Main definitions

* `LinearPMap.comap`: the pullback of a partial linear map along two linear maps.

## Main results

* `LinearPMap.mem_graph_comap_iff`, `LinearPMap.mem_domain_comap_iff`, `LinearPMap.map_comap_apply`:
  the graph, the domain and the values of the pullback.
* `LinearPMap.mem_graph_comap_restrictScalars_iff`: the graph of the pullback along maps that are
  linear over a smaller ring.
* `LinearPMap.le_comap_iff`: the pullback is the largest partial linear map intertwined with `A`.
* `LinearPMap.comap_comap`: pullbacks compose.
* `LinearPMap.comap_symm_eq_arrowCongr`, `LinearPMap.comap_subtype_eq_restrict`: transports and
  restrictions are pullbacks.
-/

public section

noncomputable section

namespace LinearPMap

variable {R E F E' F' E'' F'' : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup E'] [Module R E'] [AddCommGroup F'] [Module R F']
  [AddCommGroup E''] [Module R E''] [AddCommGroup F''] [Module R F'']

/-- The **pullback** of a partial linear map `A` along linear maps `a` and `c`, for injective `c`:
the partial linear map whose graph consists of the pairs `(x, y)` with `(a x, c y)` on the graph of
`A`. When `c` is not injective these pairs need not form a graph, and the pullback has the junk
values of `Submodule.toLinearPMap`. -/
def comap (A : E' →ₗ.[R] F') (a : E →ₗ[R] E') (c : F →ₗ[R] F') : E →ₗ.[R] F :=
  (A.graph.comap (a.prodMap c)).toLinearPMap

variable {A B : E' →ₗ.[R] F'} {a : E →ₗ[R] E'} {c : F →ₗ[R] F'}

/-- The graph of the pullback is the preimage of the graph. -/
theorem graph_comap (A : E' →ₗ.[R] F') (a : E →ₗ[R] E') (hc : Function.Injective c) :
    (A.comap a c).graph = A.graph.comap (a.prodMap c) := by
  refine Submodule.toLinearPMap_graph_eq _ fun p hp hp₁ ↦ hc ?_
  rw [Submodule.mem_comap, LinearMap.prodMap_apply, hp₁, _root_.map_zero] at hp
  rw [A.graph_fst_eq_zero_snd hp rfl, _root_.map_zero]

/-- `(x, y)` lies on the graph of the pullback exactly when `(a x, c y)` lies on the graph. -/
theorem mem_graph_comap_iff (hc : Function.Injective c) {p : E × F} :
    p ∈ (A.comap a c).graph ↔ (a p.1, c p.2) ∈ A.graph := by
  rw [graph_comap A a hc, Submodule.mem_comap, LinearMap.prodMap_apply]

/-- For maps `a` and `c` linear over a smaller ring `S`, `(x, y)` lies on the graph of the pullback
of the restriction of scalars of `A` exactly when `(a x, c y)` lies on the graph of `A`. -/
theorem mem_graph_comap_restrictScalars_iff {S X Y : Type*} [Ring S] [SMul S R]
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    [Module S E'] [IsScalarTower S R E'] [Module S F'] [IsScalarTower S R F']
    {a : X →ₗ[S] E'} {c : Y →ₗ[S] F'} (hc : Function.Injective c) {p : X × Y} :
    p ∈ ((A.restrictScalars S).comap a c).graph ↔ (a p.1, c p.2) ∈ A.graph := by
  rw [mem_graph_comap_iff hc, restrictScalars_graph, Submodule.restrictScalars_mem]

/-- `x` lies in the domain of the pullback exactly when `a x` lies in the domain of `A` and
`A (a x)` lies in the range of `c`. -/
theorem mem_domain_comap_iff (hc : Function.Injective c) {x : E} :
    x ∈ (A.comap a c).domain ↔ ∃ h : a x ∈ A.domain, A ⟨a x, h⟩ ∈ LinearMap.range c := by
  simp only [mem_domain_iff (f := A.comap a c), mem_graph_comap_iff hc, LinearMap.mem_range]
  exact ⟨fun ⟨y, h⟩ ↦ ⟨mem_domain_of_mem_graph h, y, (image_iff _).2 h⟩,
    fun ⟨h, y, hy⟩ ↦ ⟨y, (image_iff h).1 hy⟩⟩

/-- `a` maps the domain of the pullback into the domain of `A`. -/
theorem map_mem_domain_of_comap (hc : Function.Injective c) (x : (A.comap a c).domain) :
    a x ∈ A.domain :=
  ((mem_domain_comap_iff hc).1 x.property).1

/-- `c` maps the value of the pullback at `x` to the value of `A` at `a x`. -/
theorem map_comap_apply (hc : Function.Injective c) (x : (A.comap a c).domain) :
    c (A.comap a c x) = A ⟨a x, map_mem_domain_of_comap hc x⟩ :=
  (image_iff _).2 ((mem_graph_comap_iff hc).1 ((A.comap a c).mem_graph x))

/-- **The pullback is the largest partial linear map intertwined with `A`.** It extends `T` exactly
when `a` and `c` map the graph of `T` into that of `A`. -/
theorem le_comap_iff (hc : Function.Injective c) {T : E →ₗ.[R] F} :
    T ≤ A.comap a c ↔ ∀ x : T.domain, (a x, c (T x)) ∈ A.graph := by
  rw [← le_graph_iff]
  refine ⟨fun h x ↦ (mem_graph_comap_iff hc).1 (h (T.mem_graph x)), fun h p hp ↦ ?_⟩
  obtain ⟨x, rfl⟩ := T.mem_graph_iff'.1 hp
  exact (mem_graph_comap_iff hc).2 (h x)

/-- Pullbacks preserve extensions. -/
theorem comap_mono (hc : Function.Injective c) (h : A ≤ B) : A.comap a c ≤ B.comap a c :=
  (le_comap_iff hc).2 fun x ↦
    le_graph_of_le h ((mem_graph_comap_iff hc).1 ((A.comap a c).mem_graph x))

/-- The kernel of the pullback is the preimage of the kernel. -/
theorem ker_comap (hc : Function.Injective c) : (A.comap a c).ker = A.ker.comap a := by
  ext x
  rw [Submodule.mem_comap, mem_ker_iff_mem_graph, mem_ker_iff_mem_graph, mem_graph_comap_iff hc]
  simp only [_root_.map_zero]

/-- The pullback along identity maps is the map itself. -/
@[simp]
theorem comap_id (A : E →ₗ.[R] F) : A.comap LinearMap.id LinearMap.id = A :=
  eq_of_eq_graph <| by
    ext p
    exact mem_graph_comap_iff Function.injective_id

/-- Pulling back twice is pulling back along the composites. -/
theorem comap_comap (A : E'' →ₗ.[R] F'') {a' : E' →ₗ[R] E''} {c' : F' →ₗ[R] F''}
    (hc' : Function.Injective c') (hc : Function.Injective c) :
    (A.comap a' c').comap a c = A.comap (a' ∘ₗ a) (c' ∘ₗ c) :=
  eq_of_eq_graph <| by
    ext p
    rw [mem_graph_comap_iff hc, mem_graph_comap_iff hc',
      mem_graph_comap_iff (by simpa using hc'.comp hc)]
    simp only [LinearMap.comp_apply]

/-- Pulling back along the inverses of two linear equivalences is transport along them. -/
theorem comap_symm_eq_arrowCongr (T : E →ₗ.[R] F) (e : E ≃ₗ[R] E') (f : F ≃ₗ[R] F') :
    T.comap (e.symm : E' →ₗ[R] E) (f.symm : F' →ₗ[R] F) = T.arrowCongr e f :=
  eq_of_eq_graph <| by rw [graph_comap _ _ f.symm.injective, graph_arrowCongr]

/-- When `A` maps the vectors of its domain that lie in `U` into `V`, its pullback along the
inclusions of `U` and `V` is its restriction. -/
theorem comap_subtype_eq_restrict {U : Submodule R E'} {V : Submodule R F'}
    (hUV : ∀ x : A.domain, (x : E') ∈ U → A x ∈ V) :
    A.comap U.subtype V.subtype = A.restrict hUV :=
  eq_of_eq_graph <| by rw [graph_comap _ _ V.injective_subtype, graph_restrict]

end LinearPMap
