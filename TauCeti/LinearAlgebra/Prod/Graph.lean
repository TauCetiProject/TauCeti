/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graphs of linear maps

This file collects properties of the graph `LinearMap.graph f` of a linear map `f : M → M₂` in
`M × M₂`: its rank (`LinearMap.finrank_graph`), its complementarity with the second axis
`0 × M₂ = ker fst` (`LinearMap.isCompl_graph_ker_fst`), its image under a product map
(`LinearMap.map_prodMap_graph`), and its position relative to the first axis `M × 0`.

For a linear map `f : M → M₂`, the graph of `f` and the axis `M × 0` of `M × M₂` meet in
`ker f × 0`, and their sum is `M × range f`, since the second coordinate of `(x, 0) + (y, f y)` is
`f y`. So the two submodules meet only in `0` exactly when `f` is injective, span `M × M₂` exactly
when `f` is surjective, and are complementary exactly when `f` is bijective. More generally the
graph of `f` and a product `A × B` span `M × M₂` exactly when `f (A)` and `B` span `M₂`: this is
transversality of a graph to a product of submanifolds.

This is the linear model of transversality to a zero section: in the tangent space of a vector
bundle at a zero vector, the zero section is the axis and the graph of a section through that zero
vector is the graph of its linearization. The complement on the other side,
`LinearMap.isCompl_graph_ker_fst`, holds for every `f`.

For two coordinate maps `e` and `f` into a common space, the graph of `D` is represented
by the range of `e + f ∘ D`. If `e x = f y` forces `x = 0`, a lower bound on the sum of
the dimensions of the intersections of `W` with this graph and the range of `f`
forces `D` to send the first slice of `W` into the second.

## Main results

* `LinearMap.mapsTo_comap_of_finrank_inf_range`: dimension bounds on the intersections force
  `D` to map `W.comap e` into `W.comap f`.
* `LinearMap.finrank_graph`: the graph of a linear map `M → M₂` has the dimension of `M`.
* `LinearMap.isCompl_graph_ker_fst`: the graph of a linear map `M → M₂` is a complement of
  `0 × M₂`.
* `LinearMap.map_prodMap_graph`: a product map `f × g` carries the graph of `φ` onto the graph of
  `ψ` when `f` is surjective and `g ∘ φ = ψ ∘ f`.
* `LinearMap.disjoint_range_inl_graph_iff`: `M × 0` and the graph of `f` meet only in `0` exactly
  when `f` is injective.
* `LinearMap.codisjoint_range_inl_graph_iff`: they span `M × M₂` exactly when `f` is surjective.
* `LinearMap.isCompl_range_inl_graph_iff`: they are complementary exactly when `f` is bijective.
* `LinearMap.codisjoint_graph_prod_iff`: the graph of `f` and a product `A × B` span `M × M₂`
  exactly when `f (A)` and `B` span `M₂`.
-/

public section

namespace LinearMap

/-- The graph of a linear map `f : M → M₂` has the dimension of `M`. -/
theorem finrank_graph {R M M₂ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M₂] [Module R M₂] (f : M →ₗ[R] M₂) :
    Module.finrank R (graph f) = Module.finrank R M := by
  rw [graph_eq_range_prod, finrank_range_of_inj]
  intro x y h
  exact congr(($h).1)

/-- The graph of a linear map `f` is spanned by the vectors `(b i, f (b i))` for a basis `b`. -/
theorem _root_.Module.Basis.span_range_prodMk_eq_graph {ι R M M₂ : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R M₂] (b : Module.Basis ι R M)
    (f : M →ₗ[R] M₂) : Submodule.span R (Set.range fun i ↦ (b i, f (b i))) = graph f := by
  rw [graph_eq_range_prod, ← Submodule.map_top, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The graph of a linear map `f : M → M₂` is a complement of the kernel `0 × M₂` of the first
projection: every `(x, y)` splits uniquely as `(x, f x) + (0, y - f x)`. -/
theorem isCompl_graph_ker_fst {R M M₂ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommGroup M₂] [Module R M₂] (f : M →ₗ[R] M₂) : IsCompl (graph f) (ker (fst R M M₂)) := by
  refine ⟨Submodule.disjoint_def.2 fun ⟨x, y⟩ hg hk ↦ ?_, codisjoint_iff.2 <| eq_top_iff.2
    fun ⟨x, y⟩ _ ↦ ?_⟩
  · simp only [mem_graph_iff, mem_ker, fst_apply] at hg hk
    simp [hk, hg]
  · have hxy : ((x, y) : M × M₂) = (x, f x) + (0, y - f x) := by simp
    rw [hxy]
    exact Submodule.add_mem_sup ((mem_graph_iff _ _).2 rfl) (by simp)

/-- A product map `f × g` carries the graph of `φ` onto the graph of `ψ` when `f` is surjective
and `g ∘ φ = ψ ∘ f`. For instance a surjective `f` acting diagonally, as `f × f`, carries the
diagonal `LinearMap.id.graph` onto the diagonal and the antidiagonal `(-LinearMap.id).graph` onto
the antidiagonal. -/
theorem map_prodMap_graph {R M₁ M₂ M₃ M₄ : Type*} [Semiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid M₄]
    [Module R M₄] {f : M₁ →ₗ[R] M₃} {g : M₂ →ₗ[R] M₄} {φ : M₁ →ₗ[R] M₂} {ψ : M₃ →ₗ[R] M₄}
    (hf : Function.Surjective f) (h : g ∘ₗ φ = ψ ∘ₗ f) :
    (graph φ).map (f.prodMap g) = graph ψ := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_map, mem_graph_iff, prodMap_apply, Prod.exists, Prod.mk.injEq]
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    exact LinearMap.congr_fun h x
  · obtain ⟨x, rfl⟩ := hf a
    exact ⟨x, φ x, rfl, rfl, (LinearMap.congr_fun h x).trans hb.symm⟩

variable {R M M₂ : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]

/-- The axis `M × 0` and the graph of a linear map `f : M → M₂` meet only at the origin exactly
when `f` is injective: their intersection is `ker f × 0`. -/
theorem disjoint_range_inl_graph_iff (f : M →ₗ[R] M₂) :
    Disjoint (range (inl R M M₂)) (graph f) ↔ Function.Injective f := by
  simp only [range_inl, Submodule.disjoint_def, mem_graph_iff,
    injective_iff_map_eq_zero, Prod.forall, Prod.mk_eq_zero]
  exact ⟨fun h x hx ↦ (h x 0 rfl hx.symm).1, fun h x y hy hxy ↦ ⟨h x (hxy ▸ hy), hy⟩⟩

/-- **The graph of `f` and a product `A × B` span `M × M₂` exactly when `f (A)` and `B` span
`M₂`.** A vector `(x, z)` is `(x + a, f (x + a)) + (-a, b)` when `z - f x = f a + b`. For
`A = M` and `B = 0`, where `A × B` is the axis `M × 0`, this is
`LinearMap.codisjoint_range_inl_graph_iff`. -/
theorem codisjoint_graph_prod_iff (f : M →ₗ[R] M₂) {A : Submodule R M} {B : Submodule R M₂} :
    Codisjoint (graph f) (A.prod B) ↔ Codisjoint (A.map f) B := by
  rw [Submodule.codisjoint_iff_exists_add_eq, Submodule.codisjoint_iff_exists_add_eq]
  refine ⟨fun h z ↦ ?_, fun h ⟨x, z⟩ ↦ ?_⟩
  · obtain ⟨⟨y, w⟩, ⟨a, b⟩, hw, hab, heq⟩ := h (0, z)
    rw [mem_graph_iff] at hw
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.1 hab
    refine ⟨f (-a), b, Submodule.mem_map_of_mem (neg_mem ha), hb, ?_⟩
    have h₁ : y + a = 0 := congrArg Prod.fst heq
    have h₂ : w + b = z := congrArg Prod.snd heq
    have hw' : w = f y := hw
    rw [← h₂, hw', eq_neg_of_add_eq_zero_left h₁]
  · obtain ⟨_, b, ⟨a, ha, rfl⟩, hb, heq⟩ := h (z - f x)
    refine ⟨(x + a, f (x + a)), (-a, b), (mem_graph_iff _ _).2 rfl,
      Submodule.mem_prod.2 ⟨neg_mem ha, hb⟩, Prod.ext (by simp) ?_⟩
    simp only [Prod.snd_add, map_add]
    rw [add_assoc, heq, add_sub_cancel]

/-- The axis `M × 0` and the graph of a linear map `f : M → M₂` span `M × M₂` exactly when `f` is
surjective: this is `LinearMap.codisjoint_graph_prod_iff` for the product `M × 0`. -/
theorem codisjoint_range_inl_graph_iff (f : M →ₗ[R] M₂) :
    Codisjoint (range (inl R M M₂)) (graph f) ↔ Function.Surjective f := by
  rw [range_eq_map, Submodule.map_inl, codisjoint_comm, codisjoint_graph_prod_iff,
    Submodule.map_top, codisjoint_bot, range_eq_top]

/-- **The axis `M × 0` and the graph of `f` are complementary exactly when `f` is bijective.** -/
theorem isCompl_range_inl_graph_iff (f : M →ₗ[R] M₂) :
    IsCompl (range (inl R M M₂)) (graph f) ↔ Function.Bijective f := by
  rw [isCompl_iff, disjoint_range_inl_graph_iff, codisjoint_range_inl_graph_iff, Function.Bijective]

section Graph

open Module Submodule

variable {K U T V : Type*} [DivisionRing K] [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T] [AddCommGroup V] [Module K V]
  {W : Submodule K V} [FiniteDimensional K W]

/-- If the intersections with the second coordinate space and a graph have dimensions
adding up to at least that of `W`, the graph map sends the first slice of `W` into its
second slice. The two coordinate maps need not span the ambient space. -/
theorem mapsTo_comap_of_finrank_inf_range
    {e : U →ₗ[K] V} {f : T →ₗ[K] V} {D : U →ₗ[K] T}
    (hef : ∀ x y, e x = f y → x = 0)
    (hd : finrank K W ≤ finrank K ↥(W ⊓ range (e + f.comp D)) + finrank K ↥(W ⊓ range f)) :
    Set.MapsTo D (W.comap e) (W.comap f) := by
  let G := e + f.comp D
  have hG (x : U) : G x = e x + f (D x) := by
    simp only [G, LinearMap.add_apply, LinearMap.comp_apply]
  have hdis : Disjoint (W ⊓ range G) (W ⊓ range f) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨_, x, rfl⟩ ⟨_, y, hxy⟩
    rw [hG] at hxy
    have hx : x = 0 := hef x (y - D x) (by rw [map_sub, hxy, add_sub_cancel_right])
    rw [hx, map_zero]
  have hsum : (W ⊓ range G) ⊔ (W ⊓ range f) = W := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
    have := finiteDimensional_of_le (inf_le_left : W ⊓ range G ≤ W)
    have := finiteDimensional_of_le (inf_le_left : W ⊓ range f ≤ W)
    have hdim : finrank K W ≤ finrank K ↥(W ⊓ range G) + finrank K ↥(W ⊓ range f) := hd
    rwa [← finrank_sup_add_finrank_inf_eq, hdis.eq_bot, finrank_bot, add_zero] at hdim
  intro x hx
  rw [SetLike.mem_coe, Submodule.mem_comap] at hx ⊢
  have hw : e x ∈ (W ⊓ range G) ⊔ (W ⊓ range f) := by rw [hsum]; exact hx
  obtain ⟨_, ⟨hu, u, rfl⟩, _, ⟨_, v, rfl⟩, heq⟩ := Submodule.mem_sup.mp hw
  rw [hG] at heq
  have hux : x = u := by
    apply sub_eq_zero.mp
    apply hef _ (D u + v)
    rw [map_sub, map_add, ← heq, add_assoc, add_sub_cancel_left]
  subst x
  rw [hG] at hu
  exact (W.add_mem_iff_right hx).mp hu

end Graph

end LinearMap
