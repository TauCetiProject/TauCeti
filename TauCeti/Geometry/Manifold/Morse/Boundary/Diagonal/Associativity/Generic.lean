/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Associativity.Transverse
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Generic
import Mathlib.Tactic.Abel
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.MFDeriv.Prod.ChartedSpaceProd
import TauCeti.Geometry.Manifold.Measure.OrderedFlowFamily
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic
import TauCeti.Geometry.Manifold.Morse.Stable.Tangent
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph
import TauCeti.Geometry.Manifold.TangentCone.Prod

/-!
# Metric flow trees with generic leaves are transverse

Let `f₀`, `f₁`, `f₂` and `f₃` be Morse functions on a compact boundaryless manifold `M`, with
adapted pseudo-gradients `X₀`, `X₁`, `X₂` and `X₃`, and let `Y` and `Y'` be two further adapted
pseudo-gradients. The associativity of the Morse cup product and its naturality under a change of
Morse data are proved by counting metric flow trees with root `X₀`, leaves `X₁`, `X₂`, `X₃` and
internal edges `Y`, `Y'`, under the condition that these data are Morse–Smale for trees
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTree`). This file shows that the condition can always
be reached by moving the leaves by diffeomorphisms arbitrarily close to the identity, keeping the
root and the internal edges fixed.

**Moving three leaves.** Let `Ψ i s`, `s ∈ S`, be families of diffeomorphisms of `M` that move
points independently of one another: for all points `x i`, the vectors `∂ₛ (Ψ i s (x i))` can be
prescribed for all `i` at once. Then for almost every `s` the data with root `X₀`, leaves
`(Ψ i s)^* X₁`, `(Ψ j s)^* X₂` and `(Ψ k s)^* X₃`, for distinct `i`, `j` and `k`, and internal edges
`Y` and `Y'` are Morse–Smale for trees (`isNullSet_setOf_not_isMorseSmaleTree_mpullback`). Nothing
is assumed about `X₀`, `Y` and `Y'` relative to one another.

**Moving two leaves.** The trees that compare two cup products have a third leaf `X₃` which is also
the second internal edge, and which cannot be moved on its own. If `(X₀, X₃)` is a Morse–Smale pair,
moving the other two leaves is enough
(`IsMorseSmalePair.isNullSet_setOf_not_isMorseSmaleTree_mpullback`). Moving both leaves of a
Y-shaped flow line at once makes them transverse as well
(`isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback`).

**The argument.** A tree of positive length `t` with root vertex `v` satisfies `v ∈ W^u_{X₀}(a)` and
`(Ψ i s v, Ψ j s (Φ_{Y'}^t v), Ψ k s (Φ_{Y'}^t v)) ∈ W^s_{X₁}(b) × W^s_{X₂}(c) × W^s_{X₃}(d)`. The
left side is a family of maps `ℝ × W^u_{X₀}(a) → M × M × M` whose derivative in `s` is onto, and the
right side is a stable manifold of the product pseudo-gradient
(`TauCeti.IsAdaptedPseudoGradient.prod`). So the parametric transversality theorem
(`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_exists_not_transverse_stableSet`) makes almost
every member of the family transverse to it. Solving for the root component shows that this is the
transversality of the tree map in `E × E × E × E`. Trees of negative length are treated in the same
way, and for those of length zero `ℝ` is replaced by the zero subspace. If the third leaf is fixed
and equal to `Y'`, its stable manifolds are invariant under `Φ_{Y'}^t`, so that all trees have their
root vertex on the manifold `W^u_{X₀}(a) ∩ W^s_{X₃}(d)`, and the remaining two conditions take
values in `M × M`.

**Existence.** The ordered flows of finitely many vector fields spanning the tangent spaces, with
separate times for each leaf, move points independently for small times, so there are times
arbitrarily close to zero for which the leaves are generic
(`TauCeti.frequently_orderedFlowDiffeomorph_of_forall_isNullSet`). Since a finite union of null sets
is null, the transversality of the trees can be reached together with that of the Y-shaped flow
lines at their vertices. The two existence theorems below list the transversality conditions used
by the associativity of the cup product and by its naturality.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isNullSet_setOf_not_isMorseSmaleTree_mpullback`: for almost every parameter, moving the three
  leaves by independent families of diffeomorphisms gives Morse–Smale tree data.
* `IsMorseSmalePair.isNullSet_setOf_not_isMorseSmaleTree_mpullback`: the same moving only the first
  two leaves, when the third leaf is the second internal edge and forms a Morse–Smale pair with the
  root.
* `isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback`: for almost every parameter, moving
  both leaves of a triple gives a Morse–Smale triple.
* `exists_frequently_isMorseSmaleTree_mpullback_orderedFlowDiffeomorph`: arbitrarily small motions
  of the leaves give Morse–Smale tree data whose four vertices are Morse–Smale triples.
* `exists_frequently_isMorseSmaleTree_and_isMorseSmaleTree_mpullback_orderedFlowDiffeomorph`:
  arbitrarily small motions give the two sets of trees that compare the cup products of two
  Morse–Smale triples.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (transversality of perturbed flow
  trees).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem).
-/

public section

open Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Linear algebra of tree maps -/

section LinearAlgebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : ℝ × E →ₗ[ℝ] E} {e₁ e₂ e₃ : E →ₗ[ℝ] E}
  {P : Submodule ℝ ℝ} {A B C C' T W : Submodule ℝ E}

/-- **Solving for the root component.** Let `e₁`, `e₂` and `e₃` be injective. If the map
`(τ, w) ↦ (e₁ w, e₂ (D (τ, w)), e₃ (D (τ, w)))` on `P × A` is transverse to `e₁ B × e₂ C × e₃ C'`,
then the map `(τ, w) ↦ (w, w, D (τ, w), D (τ, w))` on `P × E` is transverse to
`A × B × C × C'`. -/
private theorem map_treeMap_sup_eq_top (h₁ : Injective e₁) (h₂ : Injective e₂)
    (h₃ : Injective e₃)
    (h : (P.prod A).map ((e₁ ∘ₗ LinearMap.snd ℝ ℝ E).prod ((e₂ ∘ₗ D).prod (e₃ ∘ₗ D))) ⊔
      (B.map e₁).prod ((C.map e₂).prod (C'.map e₃)) = ⊤) :
    (P.prod ⊤).map ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod (D.prod D))) ⊔
      A.prod (B.prod (C.prod C')) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨a, b, c, d⟩ -
  -- Solve for the root component by a vector `w` of `A`, translating the other three by `a`.
  obtain ⟨_, ⟨⟨τ, w⟩, ⟨hτ, hw⟩, rfl⟩, ⟨_, _, _⟩,
    ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, rfl⟩, z₃, hz₃, rfl⟩, hsum⟩ := Submodule.mem_sup.1
      (h.ge (Submodule.mem_top (x := (e₁ (b - a), e₂ (c - D (0, a)), e₃ (d - D (0, a))))))
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, LinearMap.snd_apply,
    Prod.mk_add_mk, ← map_add, Prod.mk.injEq, h₁.eq_iff, h₂.eq_iff, h₃.eq_iff] at hsum
  have hD : D (τ, a + w) = D (0, a) + D (τ, w) := by simp [← map_add]
  refine Submodule.mem_sup.2 ⟨_, ⟨(τ, a + w), ⟨hτ, Submodule.mem_top⟩, rfl⟩, (-w, z₁, z₂, z₃),
    ⟨neg_mem hw, hz₁, hz₂, hz₃⟩, ?_⟩
  simp [hD, add_assoc, hsum]

/-- **Solving for two root components.** Let `A + W = E` and `T ≤ A ∩ W`. If the map
`(τ, w) ↦ (e₁ (D (τ, w)), e₂ (D (τ, w)))` on `P × T` is transverse to `e₁ B × e₂ C`, then the map
`(τ, w) ↦ (w, w, D (τ, w), D (τ, w))` on `P × E` is transverse to `A × W × B × C`. -/
private theorem map_treeMap_sup_eq_top_of_root (h₁ : Injective e₁) (h₂ : Injective e₂)
    (hTA : T ≤ A) (hTW : T ≤ W) (hAW : A ⊔ W = ⊤)
    (h : (P.prod T).map ((e₁ ∘ₗ D).prod (e₂ ∘ₗ D)) ⊔ (B.map e₁).prod (C.map e₂) = ⊤) :
    (P.prod ⊤).map ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod (D.prod D))) ⊔
      A.prod (W.prod (B.prod C)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨a, d, b, c⟩ -
  -- `v` differs from `a` by a vector of `A` and from `d` by a vector of `W`.
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hAW.ge (Submodule.mem_top (x := a - d)))
  obtain ⟨_, ⟨⟨τ, w⟩, ⟨hτ, hw⟩, rfl⟩, ⟨_, _⟩, ⟨⟨z₁, hz₁, rfl⟩, z₂, hz₂, rfl⟩, hsum⟩ :=
    Submodule.mem_sup.1
      (h.ge (Submodule.mem_top (x := (e₁ (b - D (0, a - x)), e₂ (c - D (0, a - x))))))
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.comp_apply,
    Prod.mk_add_mk, ← map_add, Prod.mk.injEq, h₁.eq_iff, h₂.eq_iff] at hsum
  have hD : D (τ, a - x + w) = D (0, a - x) + D (τ, w) := by simp [← map_add]
  refine Submodule.mem_sup.2 ⟨_, ⟨(τ, a - x + w), ⟨hτ, Submodule.mem_top⟩, rfl⟩,
    (x - w, -y - w, z₁, z₂), ⟨sub_mem hx (hTA hw), sub_mem (neg_mem hy) (hTW hw), hz₁, hz₂⟩, ?_⟩
  have hd : a - x - y = d := by rw [sub_sub, hxy, sub_sub_cancel]
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.snd_apply, Prod.mk_add_mk, hD,
    add_assoc, hsum, add_sub_cancel, Prod.mk.injEq, and_true]
  exact ⟨by abel, by rw [← hd]; abel⟩

/-- **Solving for the root and an invariant inner component.** Let `A + W = E` and `T ≤ A ∩ W`, let
`D` map `0 × E` onto `E` and `P × W` into `W'`. If the map `(τ, w) ↦ (e₁ w, e₂ (D (τ, w)))` on
`P × T` is transverse to `e₁ B × e₂ C`, then the map `(τ, w) ↦ (w, w, D (τ, w), D (τ, w))` on
`P × E` is transverse to `A × B × C × W'`. -/
private theorem map_treeMap_sup_eq_top_of_inner {W' : Submodule ℝ E} (h₁ : Injective e₁)
    (h₂ : Injective e₂) (hTA : T ≤ A) (hTW : T ≤ W) (hAW : A ⊔ W = ⊤)
    (hD : ∀ d, ∃ v, D (0, v) = d) (hDW : ∀ τ ∈ P, ∀ w ∈ W, D (τ, w) ∈ W')
    (h : (P.prod T).map ((e₁ ∘ₗ LinearMap.snd ℝ ℝ E).prod (e₂ ∘ₗ D)) ⊔
      (B.map e₁).prod (C.map e₂) = ⊤) :
    (P.prod ⊤).map ((LinearMap.snd ℝ ℝ E).prod ((LinearMap.snd ℝ ℝ E).prod (D.prod D))) ⊔
      A.prod (B.prod (C.prod W')) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨a, b, c, d⟩ -
  -- `a - x = v + y` differs from `a` by a vector of `A` and from `v`, with `D (0, v) = d`, by a
  -- vector of `W`.
  obtain ⟨v, rfl⟩ := hD d
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hAW.ge (Submodule.mem_top (x := a - v)))
  obtain ⟨_, ⟨⟨τ, w⟩, ⟨hτ, hw⟩, rfl⟩, ⟨_, _⟩, ⟨⟨z₁, hz₁, rfl⟩, z₂, hz₂, rfl⟩, hsum⟩ :=
    Submodule.mem_sup.1
      (h.ge (Submodule.mem_top (x := (e₁ (b - (a - x)), e₂ (c - D (0, a - x))))))
  simp only [LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, LinearMap.snd_apply,
    Prod.mk_add_mk, ← map_add, Prod.mk.injEq, h₁.eq_iff, h₂.eq_iff] at hsum
  have hD : D (τ, a - x + w) = D (0, a - x) + D (τ, w) := by simp [← map_add]
  refine Submodule.mem_sup.2 ⟨_, ⟨(τ, a - x + w), ⟨hτ, Submodule.mem_top⟩, rfl⟩,
    (x - w, z₁, z₂, -D (τ, y + w)),
    ⟨sub_mem hx (hTA hw), hz₁, hz₂, neg_mem (hDW τ hτ _ (add_mem hy (hTW hw)))⟩, ?_⟩
  have hv : a - x = v + y := by rw [sub_eq_iff_eq_add, add_assoc, add_comm y, hxy, add_sub_cancel]
  have hd : D (τ, a - x + w) + -D (τ, y + w) = D (0, v) := by
    rw [← sub_eq_add_neg, ← map_sub, hv]
    congr 1
    ext <;> simp [add_assoc]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ hd))
  · simp
  · simp [add_assoc, hsum]
  · simp [hD, add_assoc, hsum]

/-- If `w ↦ (e₁ w, e₂ w)` on `A` is transverse to `e₁ B × e₂ C`, for `e₁` and `e₂` injective, then
`A`, `B` and `C` are in general position. -/
private theorem sup_eq_top_and_inf_sup_eq_top (h₁ : Injective e₁) (h₂ : Injective e₂)
    (h : (P.prod A).map ((e₁ ∘ₗ LinearMap.snd ℝ ℝ E).prod (e₂ ∘ₗ LinearMap.snd ℝ ℝ E)) ⊔
      (B.map e₁).prod (C.map e₂) = ⊤) : A ⊔ B = ⊤ ∧ A ⊓ B ⊔ C = ⊤ := by
  have key (b c : E) : ∃ w ∈ A, ∃ z₁ ∈ B, ∃ z₂ ∈ C, w + z₁ = b ∧ w + z₂ = c := by
    obtain ⟨_, ⟨⟨τ, w⟩, ⟨-, hw⟩, rfl⟩, ⟨_, _⟩, ⟨⟨z₁, hz₁, rfl⟩, z₂, hz₂, rfl⟩, hsum⟩ :=
      Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := (e₁ b, e₂ c))))
    simp only [LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, LinearMap.snd_apply,
      Prod.mk_add_mk, ← map_add, Prod.mk.injEq, h₁.eq_iff, h₂.eq_iff] at hsum
    exact ⟨w, hw, z₁, hz₁, z₂, hz₂, hsum⟩
  refine ⟨eq_top_iff.2 fun b _ ↦ ?_, eq_top_iff.2 fun c _ ↦ ?_⟩
  · obtain ⟨w, hw, z₁, hz₁, -, -, hb, -⟩ := key b 0
    exact hb ▸ Submodule.add_mem_sup hw hz₁
  · obtain ⟨w, hw, z₁, hz₁, z₂, hz₂, hb, hc⟩ := key 0 c
    obtain rfl : w = -z₁ := eq_neg_iff_add_eq_zero.2 hb
    exact hc ▸ Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hw, neg_mem hz₁⟩) hz₂

end LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Tree maps with leaves moved by diffeomorphisms -/

section TreeMap

variable {Φ : ℝ × M → M} {P : Submodule ℝ ℝ} {A B C C' W : Set M} {x : ℝ × M}
  {σ₁ σ₂ σ₃ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

/-- The chain rule for a diffeomorphism after a tree map, read on the model spaces. -/
private theorem mfderiv_diffeomorph_comp (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x) :
    ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ σ (Φ x)) x).toLinearMap : ℝ × E →ₗ[ℝ] E) =
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ (Φ x)).toLinearMap : E →ₗ[ℝ] E) ∘ₗ
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x).toLinearMap : ℝ × E →ₗ[ℝ] E) :=
  LinearMap.ext fun u ↦ mfderiv_comp_apply x (σ.mdifferentiable (by simp) (Φ x)) hΦ u

/-- The derivative of `(t, v) ↦ σ v`, read on the model spaces. -/
private theorem mfderiv_diffeomorph_comp_snd (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x : ℝ × M ↦ σ x.2) x).toLinearMap :
        ℝ × E →ₗ[ℝ] E) =
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ x.2).toLinearMap : E →ₗ[ℝ] E) ∘ₗ LinearMap.snd ℝ ℝ E :=
  LinearMap.ext fun u ↦ DFunLike.congr_fun (mfderiv_comp_snd (I := 𝓘(ℝ)) σ x) u

/-- **Tree maps with three moved leaves.** If `(t, v) ↦ (σ₁ v, σ₂ (Φ (t, v)), σ₃ (Φ (t, v)))` on
`P × A` is transverse at `x` to `B × C × C'`, then the tree map of `Φ` is transverse at `x` to
`A × σ₁⁻¹ B × σ₂⁻¹ C × σ₃⁻¹ C'`. -/
private theorem isTreeTransverseAt_of_leaves
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x)
    (h : ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2))).map
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x : ℝ × M ↦ σ₁ x.2) x).toLinearMap.prod
            ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ σ₂ (Φ x)) x).toLinearMap.prod
              (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ σ₃ (Φ x)) x).toLinearMap)) :
              Submodule ℝ (E × E × E)) ⊔
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B (σ₁ x.2))).prod
            ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (σ₂ (Φ x)))).prod
              (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C' (σ₃ (Φ x))))) = ⊤) :
    IsTreeTransverseAt E Φ P A (σ₁ ⁻¹' B) (σ₂ ⁻¹' C) (σ₃ ⁻¹' C') x := by
  rw [mfderiv_diffeomorph_comp_snd, mfderiv_diffeomorph_comp σ₂ hΦ, mfderiv_diffeomorph_comp σ₃ hΦ,
    ← σ₁.map_span_mtangentConeAt_preimage (by simp),
    ← σ₂.map_span_mtangentConeAt_preimage (by simp),
    ← σ₃.map_span_mtangentConeAt_preimage (by simp)] at h
  exact isTreeTransverseAt_iff.2 (map_treeMap_sup_eq_top
    (σ₁.isInvertible_mfderiv (by simp)).injective (σ₂.isInvertible_mfderiv (by simp)).injective
    (σ₃.isInvertible_mfderiv (by simp)).injective h)

/-- **Tree maps with two moved leaves at the inner vertex.** Let `A` and `W` be transverse at `x.2`.
If `(t, v) ↦ (σ₁ (Φ (t, v)), σ₂ (Φ (t, v)))` on `P × (A ∩ W)` is transverse at `x` to `B × C`, then
the tree map of `Φ` is transverse at `x` to `A × W × σ₁⁻¹ B × σ₂⁻¹ C`. -/
private theorem isTreeTransverseAt_of_leaves_root
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x)
    (hAW : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) W x.2) = ⊤)
    (h : ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (A ∩ W) x.2))).map
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ σ₁ (Φ x)) x).toLinearMap.prod
            (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ σ₂ (Φ x)) x).toLinearMap) :
              Submodule ℝ (E × E)) ⊔
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B (σ₁ (Φ x)))).prod
            (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (σ₂ (Φ x)))) = ⊤) :
    IsTreeTransverseAt E Φ P A W (σ₁ ⁻¹' B) (σ₂ ⁻¹' C) x := by
  rw [mfderiv_diffeomorph_comp σ₁ hΦ, mfderiv_diffeomorph_comp σ₂ hΦ,
    ← σ₁.map_span_mtangentConeAt_preimage (by simp),
    ← σ₂.map_span_mtangentConeAt_preimage (by simp)] at h
  exact isTreeTransverseAt_iff.2 (map_treeMap_sup_eq_top_of_root
    (σ₁.isInvertible_mfderiv (by simp)).injective (σ₂.isInvertible_mfderiv (by simp)).injective
    (Submodule.span_mono (mtangentConeAt_mono inter_subset_left _))
    (Submodule.span_mono (mtangentConeAt_mono inter_subset_right _)) hAW h)

/-- **Tree maps with one moved leaf at each vertex.** Let `A` and `W` be transverse at `x.2`, and
let `Φ` preserve `W` for the lengths in `P`, with derivative onto in the direction of `M`. If
`(t, v) ↦ (σ₁ v, σ₂ (Φ (t, v)))` on `P × (A ∩ W)` is transverse at `x` to `B × C`, then the tree map
of `Φ` is transverse at `x` to `A × σ₁⁻¹ B × σ₂⁻¹ C × W`. -/
private theorem isTreeTransverseAt_of_leaves_inner
    (hΦ : MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x)
    (hdΦ : ∀ d : E, ∃ v : E, mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) Φ x ((0 : ℝ), v) = d)
    (hxP : x.1 ∈ P) (hxW : x.2 ∈ W) (hΦW : ∀ y : ℝ × M, y.1 ∈ P → y.2 ∈ W → Φ y ∈ W)
    (hAW : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A x.2) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) W x.2) = ⊤)
    (h : ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (A ∩ W) x.2))).map
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x : ℝ × M ↦ σ₁ x.2) x).toLinearMap.prod
            (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ σ₂ (Φ x)) x).toLinearMap) :
              Submodule ℝ (E × E)) ⊔
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) B (σ₁ x.2))).prod
            (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) C (σ₂ (Φ x)))) = ⊤) :
    IsTreeTransverseAt E Φ P A (σ₁ ⁻¹' B) (σ₂ ⁻¹' C) W x := by
  rw [mfderiv_diffeomorph_comp_snd, mfderiv_diffeomorph_comp σ₂ hΦ,
    ← σ₁.map_span_mtangentConeAt_preimage (by simp),
    ← σ₂.map_span_mtangentConeAt_preimage (by simp)] at h
  refine isTreeTransverseAt_iff.2 (map_treeMap_sup_eq_top_of_inner
    (σ₁.isInvertible_mfderiv (by simp)).injective (σ₂.isInvertible_mfderiv (by simp)).injective
    (Submodule.span_mono (mtangentConeAt_mono inter_subset_left _))
    (Submodule.span_mono (mtangentConeAt_mono inter_subset_right _)) hAW hdΦ (fun τ hτ w hw ↦ ?_) h)
  -- `Φ` maps `P × W` to `W`, so its derivative maps the tangent space of `P × W` to that of `W`.
  have hmem : ((τ, w) : ℝ × E) ∈
      Submodule.span ℝ (mtangentConeAt (𝓘(ℝ).prod 𝓘(ℝ, E)) ((P : Set ℝ) ×ˢ W) x) := by
    rw [span_mtangentConeAt_prod (subset_closure hxP) (subset_closure hxW),
      mtangentConeAt_eq_tangentConeAt, P.tangentConeAt_eq P.isClosed_of_finiteDimensional hxP,
      Submodule.span_eq]
    exact ⟨hτ, hw⟩
  have himage : Φ '' ((P : Set ℝ) ×ˢ W) ⊆ W := image_subset_iff.2 fun y hy ↦ hΦW y hy.1 hy.2
  exact Submodule.span_mono (mtangentConeAt_mono himage _)
    (hΦ.hasMFDerivAt.hasMFDerivWithinAt.map_span_mtangentConeAt_le (Submodule.mem_map_of_mem hmem))

end TreeMap

/-! ### Independent families of diffeomorphisms -/

variable {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S]

section Independent

variable {κ : Type*} {Ψ : κ → S → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {i j k : κ}

/-- Each member of an independent family of diffeomorphisms moves every point in all directions. -/
private theorem surjective_mfderiv_single
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i) (i : κ) (y : M) (s : S) :
    Surjective (mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s y) s) := fun v ↦
  let ⟨w, hw⟩ := hsurj (fun _ ↦ y) s fun _ ↦ v
  ⟨w, hw i⟩

/-- There is a function with prescribed values at three distinct indices. -/
private theorem exists_apply_eq_triple {α : Type*} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : α) : ∃ x : κ → α, x i = a ∧ x j = b ∧ x k = c := by
  classical
  exact ⟨update (update (fun _ ↦ c) j b) i a, by simp, by simp [hij.symm],
    by simp [hik.symm, hjk.symm]⟩

/-- There is a function with prescribed values at two distinct indices. -/
private theorem exists_apply_eq_pair {α : Type*} (hij : i ≠ j) (a b : α) :
    ∃ x : κ → α, x i = a ∧ x j = b := by
  classical
  exact ⟨update (fun _ ↦ b) i a, by simp, by simp [hij.symm]⟩

/-- Two members of an independent family of diffeomorphisms move two points independently. -/
private theorem surjective_mfderiv_pair
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i)
    (hij : i ≠ j) (y₁ y₂ : M) (s : S) :
    Surjective ((mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s y₁) s).toLinearMap.prod
      (mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ j s y₂) s).toLinearMap : ES →ₗ[ℝ] E × E) := by
  rintro ⟨v₁, v₂⟩
  obtain ⟨x, rfl, rfl⟩ := exists_apply_eq_pair hij y₁ y₂
  obtain ⟨v, rfl, rfl⟩ := exists_apply_eq_pair hij v₁ v₂
  obtain ⟨w, hw⟩ := hsurj x s v
  exact ⟨w, Prod.ext (hw i) (hw j)⟩

/-- Three members of an independent family of diffeomorphisms move three points independently. -/
private theorem surjective_mfderiv_triple
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y₁ y₂ y₃ : M) (s : S) :
    Surjective ((mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s y₁) s).toLinearMap.prod
      ((mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ j s y₂) s).toLinearMap.prod
        (mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ k s y₃) s).toLinearMap) : ES →ₗ[ℝ] E × E × E) := by
  rintro ⟨v₁, v₂, v₃⟩
  obtain ⟨x, rfl, rfl, rfl⟩ := exists_apply_eq_triple hij hik hjk y₁ y₂ y₃
  obtain ⟨v, rfl, rfl, rfl⟩ := exists_apply_eq_triple hij hik hjk v₁ v₂ v₃
  obtain ⟨w, hw⟩ := hsurj x s v
  exact ⟨w, Prod.ext (hw i) (Prod.ext (hw j) (hw k))⟩

end Independent

/-! ### Transversality to several stable manifolds at once -/

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ ES] [MeasurableSpace ES] [BorelSpace ES] [IS.Boundaryless]
  {n : ℕ∞} [IsManifold IS n S]

/-- **Generic transversality to two stable manifolds at once.** Let `ι : N → M` be a `C^n` map and
`P` a subspace of `ℝ`, and let `Φ₁` and `Φ₂` be families of maps from `ℝ × M` to `N₁` and `N₂` whose
derivatives in the parameter are jointly onto. Then for almost every `s` the pair
`(Φ₁ (·, s), Φ₂ (·, s))`, restricted to `P × ι(N)`, is transverse to
`W^s_{Y₁}(c₁) × W^s_{Y₂}(c₂)`, a stable manifold of the product pseudo-gradient. -/
private theorem isNullSet_two_leaves {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [FiniteDimensional ℝ L] {N : Type*} [TopologicalSpace N] [ChartedSpace L N]
    [IsManifold 𝓘(ℝ, L) n N] [SecondCountableTopology N] {ι : N → M}
    (hι : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) n ι) (P : Submodule ℝ ℝ)
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace E₁ N₁] [IsManifold 𝓘(ℝ, E₁) ∞ N₁]
    [CompactSpace N₁] [T2Space N₁] {g₁ : N₁ → ℝ} {Y₁ : (x : N₁) → TangentSpace 𝓘(ℝ, E₁) x}
    (hY₁ : IsAdaptedPseudoGradient g₁ Y₁)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace E₂ N₂] [IsManifold 𝓘(ℝ, E₂) ∞ N₂]
    [CompactSpace N₂] [T2Space N₂] {g₂ : N₂ → ℝ} {Y₂ : (x : N₂) → TangentSpace 𝓘(ℝ, E₂) x}
    (hY₂ : IsAdaptedPseudoGradient g₂ Y₂)
    {Φ₁ : (ℝ × M) × S → N₁} {Φ₂ : (ℝ × M) × S → N₂}
    (hΦ₁ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) 𝓘(ℝ, E₁) n Φ₁)
    (hΦ₂ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) 𝓘(ℝ, E₂) n Φ₂)
    (hn : ((finrank ℝ P + finrank ℝ L + 1 : ℕ) : ℕ∞) ≤ n)
    (hsurj : ∀ x s, Surjective ((mfderiv IS 𝓘(ℝ, E₁) (fun s ↦ Φ₁ (x, s)) s).toLinearMap.prod
      (mfderiv IS 𝓘(ℝ, E₂) (fun s ↦ Φ₂ (x, s)) s).toLinearMap : ES →ₗ[ℝ] E₁ × E₂))
    (c₁ : N₁) (c₂ : N₂) :
    IsNullSet IS {s | ∃ x : ℝ × M, x.1 ∈ P ∧ x.2 ∈ range ι ∧ Φ₁ (x, s) ∈ hY₁.flow.stableSet c₁ ∧
      Φ₂ (x, s) ∈ hY₂.flow.stableSet c₂ ∧
        ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (range ι) x.2))).map
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E₁) (fun x ↦ Φ₁ (x, s)) x).toLinearMap.prod
            (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E₂) (fun x ↦ Φ₂ (x, s)) x).toLinearMap) :
              Submodule ℝ (E₁ × E₂)) ⊔
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E₁) (hY₁.flow.stableSet c₁) (Φ₁ (x, s)))).prod
            (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E₂) (hY₂.flow.stableSet c₂) (Φ₂ (x, s)))) ≠
          ⊤} := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := by
    have : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
    exact_mod_cast this
  have : IsManifold 𝓘(ℝ, P × L) n (P × N) := isManifold_chartedSpaceProd
  have hκ : ContMDiff 𝓘(ℝ, P × L) 𝓘(ℝ, ℝ × E) n fun q : P × N ↦ ((q.1 : ℝ), ι q.2) := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
    exact (P.subtypeL.contDiff.contMDiff.comp contMDiff_fst).prodMk (hι.comp contMDiff_snd)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ × E).prod IS) 𝓘(ℝ, E₁ × E₂) n fun p ↦ (Φ₁ p, Φ₂ p) := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
    exact hΦ₁.prodMk hΦ₂
  have hdim : ((finrank ℝ (P × L) - manifoldMorseIndex 𝓘(ℝ, E₁ × E₂)
      (g₁ ∘ Prod.fst + g₂ ∘ Prod.snd) (c₁, c₂) + 1 : ℕ) : ℕ∞) ≤ n := by
    refine le_trans (Nat.cast_le.2 ?_) hn
    rw [finrank_prod]
    omega
  refine ((hY₁.prod hY₂).isNullSet_setOf_exists_not_transverse_stableSet hκ hΦ (c₁, c₂) hdim
    fun q s _ v ↦ ?_).mono ?_
  · obtain ⟨w, hw⟩ := hsurj ((q.1 : ℝ), ι q.2) s v
    have hs : ContMDiff IS ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) n
        fun s : S ↦ ((((q.1 : ℝ), ι q.2) : ℝ × M), s) := contMDiff_const.prodMk contMDiff_id
    exact ⟨w, (LinearMap.congr_fun
      (((hΦ₁.comp hs).mdifferentiable hn0 s).mfderiv_prodMk_chartedSpaceProd
        ((hΦ₂.comp hs).mdifferentiable hn0 s)) w).trans hw⟩
  · rintro s ⟨⟨t, v⟩, ht, ⟨u, rfl⟩, h₁, h₂, hne⟩
    have hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) n
        fun x : ℝ × M ↦ (x, s) := contMDiff_id.prodMk contMDiff_const
    refine ⟨(t, ι u), ⟨⟨(⟨t, ht⟩, u), rfl⟩, ?_⟩, fun htop ↦ hne (eq_top_iff.2
      (htop.symm.le.trans (sup_le_sup ?_ ?_)))⟩
    · rw [hY₁.stableSet_prod hY₂]
      exact ⟨h₁, h₂⟩
    · -- `P × range ι` contains the range of `κ`, and `P` is its own tangent space.
      have hr : range (fun q : P × N ↦ ((q.1 : ℝ), ι q.2)) ⊆ (P : Set ℝ) ×ˢ range ι := by
        rintro _ ⟨q, rfl⟩
        exact ⟨q.1.property, q.2, rfl⟩
      rw [modelWithCornersSelf_prod (E := ℝ) (F := E),
        MDifferentiableAt.mfderiv_prodMk_chartedSpaceProd
        (f := fun x ↦ Φ₁ (x, s)) (g := fun x ↦ Φ₂ (x, s))
        ((hΦ₁.comp hs).mdifferentiable hn0 _) ((hΦ₂.comp hs).mdifferentiable hn0 _)]
      refine Submodule.map_mono (Submodule.span_le.2 fun v hv ↦ ?_)
      have hv' := mtangentConeAt_prod_subset (mtangentConeAt_mono hr _ hv)
      refine ⟨?_, Submodule.subset_span hv'.2⟩
      have h := hv'.1
      rwa [mtangentConeAt_eq_tangentConeAt, P.tangentConeAt_eq P.isClosed_of_finiteDimensional ht]
        at h
    · rw [hY₁.stableSet_prod hY₂, modelWithCornersSelf_prod]
      exact (span_mtangentConeAt_prod (subset_closure h₁) (subset_closure h₂)).le

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

/-- **Generic transversality to three stable manifolds at once**: the version of
`isNullSet_two_leaves` for three families of maps. -/
private theorem isNullSet_three_leaves {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [FiniteDimensional ℝ L] {N : Type*} [TopologicalSpace N] [ChartedSpace L N]
    [IsManifold 𝓘(ℝ, L) n N] [SecondCountableTopology N] {ι : N → M}
    (hι : ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) n ι) (P : Submodule ℝ ℝ) {g₁ g₂ g₃ : M → ℝ}
    {Y₁ Y₂ Y₃ : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY₁ : IsAdaptedPseudoGradient g₁ Y₁)
    (hY₂ : IsAdaptedPseudoGradient g₂ Y₂) (hY₃ : IsAdaptedPseudoGradient g₃ Y₃)
    {Φ₁ Φ₂ Φ₃ : (ℝ × M) × S → M}
    (hΦ₁ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) 𝓘(ℝ, E) n Φ₁)
    (hΦ₂ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) 𝓘(ℝ, E) n Φ₂)
    (hΦ₃ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) 𝓘(ℝ, E) n Φ₃)
    (hn : ((finrank ℝ P + finrank ℝ L + 1 : ℕ) : ℕ∞) ≤ n)
    (hsurj : ∀ x s, Surjective ((mfderiv IS 𝓘(ℝ, E) (fun s ↦ Φ₁ (x, s)) s).toLinearMap.prod
      ((mfderiv IS 𝓘(ℝ, E) (fun s ↦ Φ₂ (x, s)) s).toLinearMap.prod
        (mfderiv IS 𝓘(ℝ, E) (fun s ↦ Φ₃ (x, s)) s).toLinearMap) : ES →ₗ[ℝ] E × E × E))
    (c₁ c₂ c₃ : M) :
    IsNullSet IS {s | ∃ x : ℝ × M, x.1 ∈ P ∧ x.2 ∈ range ι ∧ Φ₁ (x, s) ∈ hY₁.flow.stableSet c₁ ∧
      Φ₂ (x, s) ∈ hY₂.flow.stableSet c₂ ∧ Φ₃ (x, s) ∈ hY₃.flow.stableSet c₃ ∧
        ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (range ι) x.2))).map
          ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ Φ₁ (x, s)) x).toLinearMap.prod
            ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ Φ₂ (x, s)) x).toLinearMap.prod
              (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ Φ₃ (x, s)) x).toLinearMap)) :
              Submodule ℝ (E × E × E)) ⊔
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hY₁.flow.stableSet c₁) (Φ₁ (x, s)))).prod
            ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hY₂.flow.stableSet c₂) (Φ₂ (x, s)))).prod
              (Submodule.span ℝ
                (mtangentConeAt 𝓘(ℝ, E) (hY₃.flow.stableSet c₃) (Φ₃ (x, s))))) ≠ ⊤} := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := by
    have : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hn)
    exact_mod_cast this
  have hΦ : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) 𝓘(ℝ, E × E) n fun p ↦ (Φ₂ p, Φ₃ p) := by
    rw [modelWithCornersSelf_prod (E := E) (F := E)]
    exact hΦ₂.prodMk hΦ₃
  refine (isNullSet_two_leaves hι P hY₁ (hY₂.prod hY₃) hΦ₁ hΦ hn (fun x s ↦ ?_) c₁
    (c₂, c₃)).mono ?_
  · have hs : ContMDiff IS ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) n fun s : S ↦ (x, s) :=
      contMDiff_const.prodMk contMDiff_id
    rw [MDifferentiableAt.mfderiv_prodMk_chartedSpaceProd (f := fun s ↦ Φ₂ (x, s))
      (g := fun s ↦ Φ₃ (x, s)) ((hΦ₂.comp hs).mdifferentiable hn0 s)
      ((hΦ₃.comp hs).mdifferentiable hn0 s)]
    exact hsurj x s
  · rintro s ⟨x, hx, hxι, h₁, h₂, h₃, hne⟩
    have hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) n
        fun x : ℝ × M ↦ (x, s) := contMDiff_id.prodMk contMDiff_const
    refine ⟨x, hx, hxι, h₁, ?_, ?_⟩
    · rw [hY₂.stableSet_prod hY₃]
      exact ⟨h₂, h₃⟩
    · rw [MDifferentiableAt.mfderiv_prodMk_chartedSpaceProd (f := fun x ↦ Φ₂ (x, s))
        (g := fun x ↦ Φ₃ (x, s)) ((hΦ₂.comp hs).mdifferentiable hn0 _)
        ((hΦ₃.comp hs).mdifferentiable hn0 _), hY₂.stableSet_prod hY₃,
        modelWithCornersSelf_prod (E := E) (F := E),
        span_mtangentConeAt_prod (subset_closure h₂) (subset_closure h₃)]
      exact hne

/-! ### Generic leaves -/

section Leaves

variable {κ : Type*} {Ψ : κ → S → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {i j k : κ}
  {f₀ f₁ f₂ f₃ g g' : M → ℝ} {X₀ X₁ X₂ X₃ Y Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **Generic leaves for trees of one shape.** Let `G : ℝ × M → M` be a smooth map carrying the root
vertex of a tree to its inner vertex. For almost every `s`, the tree map of `G` with lengths in `P`
is transverse to `W^u_{X₀}(a)` and the stable manifolds of `(Ψ i s)^* X₁` at the root vertex, and
those of `(Ψ j s)^* X₂` and `(Ψ k s)^* X₃` at the inner vertex. -/
private theorem isNullSet_setOf_not_isTreeTransverseAt {G : ℝ × M → M}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) (P : Submodule ℝ ℝ)
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hΨ : ∀ i, ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ i p.2 p.1)
    (hn : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ n)
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsNullSet IS {s | ∃ (a b c d : M) (x : ℝ × M), x.1 ∈ P ∧ x.2 ∈ hX₀.flow.unstableSet a ∧
      x.2 ∈ (hX₁.mpullback (Ψ i s)).flow.stableSet b ∧
      G x ∈ (hX₂.mpullback (Ψ j s)).flow.stableSet c ∧
      G x ∈ (hX₃.mpullback (Ψ k s)).flow.stableSet d ∧
      ¬ IsTreeTransverseAt E G P (hX₀.flow.unstableSet a)
        ((hX₁.mpullback (Ψ i s)).flow.stableSet b) ((hX₂.mpullback (Ψ j s)).flow.stableSet c)
        ((hX₃.mpullback (Ψ k s)).flow.stableSet d) x} := by
  have hle : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- A failure happens at four critical points, of which there are finitely many.
  refine (IsNullSet.biUnion (s := fun q : M × M × M × M ↦ {s | ∃ x : ℝ × M, x.1 ∈ P ∧
      x.2 ∈ hX₀.flow.unstableSet q.1 ∧ Ψ i s x.2 ∈ hX₁.flow.stableSet q.2.1 ∧
      Ψ j s (G x) ∈ hX₂.flow.stableSet q.2.2.1 ∧ Ψ k s (G x) ∈ hX₃.flow.stableSet q.2.2.2 ∧
      ¬ IsTreeTransverseAt E G P (hX₀.flow.unstableSet q.1)
        (Ψ i s ⁻¹' hX₁.flow.stableSet q.2.1) (Ψ j s ⁻¹' hX₂.flow.stableSet q.2.2.1)
        (Ψ k s ⁻¹' hX₃.flow.stableSet q.2.2.2) x})
    (hf₀.finite_setOf_mfderiv_eq_zero.prod (hf₁.finite_setOf_mfderiv_eq_zero.prod
      (hf₂.finite_setOf_mfderiv_eq_zero.prod hf₃.finite_setOf_mfderiv_eq_zero))).countable
      fun q hq ↦ ?_).mono ?_
  · obtain ⟨L, -, ι, hι, hr, -, -⟩ := hX₀.exists_isSmoothEmbedding_unstableSet hf₀ hq.1
    have hdim : ((finrank ℝ P + finrank ℝ L + 1 : ℕ) : ℕ∞) ≤ n := by
      refine le_trans (Nat.cast_le.2 ?_) hn
      have hP := P.finrank_le
      rw [finrank_self] at hP
      have := Submodule.finrank_le L
      omega
    have hG' : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) (𝓘(ℝ, E).prod IS) n
        fun p : (ℝ × M) × S ↦ (G p.1, p.2) :=
      ((hG.of_le hle).comp contMDiff_fst).prodMk contMDiff_snd
    refine (isNullSet_three_leaves (hι.contMDiff.of_le hle) P hX₁ hX₂ hX₃
      ((hΨ i).comp (contMDiff_fst.snd.prodMk contMDiff_snd)) ((hΨ j).comp hG') ((hΨ k).comp hG')
      hdim (fun x s ↦ surjective_mfderiv_triple hsurj hij hik hjk x.2 (G x) (G x) s)
      q.2.1 q.2.2.1 q.2.2.2).mono ?_
    rintro s ⟨x, hxP, hx, h₁, h₂, h₃, hne⟩
    refine ⟨x, hxP, hr ▸ hx, h₁, h₂, h₃, fun h ↦ hne ?_⟩
    rw [hr] at h
    exact isTreeTransverseAt_of_leaves (hG.mdifferentiable (by simp) x) h
  · rintro s ⟨a, b, c, d, x, hxP, ha, hb, hc, hd, hne⟩
    rw [stableSet_mpullback hX₁] at hb hne
    rw [stableSet_mpullback hX₂] at hc hne
    rw [stableSet_mpullback hX₃] at hd hne
    exact mem_biUnion (x := (a, Ψ i s b, Ψ j s c, Ψ k s d))
      ⟨hX₀.mfderiv_eq_zero_of_mem_unstableSet ha, hX₁.mfderiv_eq_zero_of_mem_stableSet hb,
        hX₂.mfderiv_eq_zero_of_mem_stableSet hc, hX₃.mfderiv_eq_zero_of_mem_stableSet hd⟩
      ⟨x, hxP, ha, hb, hc, hd, hne⟩

/-- **Metric flow trees with three generic leaves are transverse.** Let `f₀`, `f₁`, `f₂` and `f₃` be
Morse functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients `X₀`, `X₁`,
`X₂` and `X₃`, and let `Y` and `Y'` be adapted pseudo-gradients. Let `Ψ i s` be families of
diffeomorphisms of `M` over a boundaryless finite-dimensional manifold `S`, of class `C^n` jointly
in the point and in `s` with `n ≥ dim M + 2`, which move points independently: for all points `x i`,
the derivatives of `s ↦ Ψ i s (x i)` are jointly onto. Then for distinct `i`, `j` and `k` the
parameters `s` for which the data with root `X₀`, leaves `(Ψ i s)^* X₁`, `(Ψ j s)^* X₂` and
`(Ψ k s)^* X₃`, and internal edges `Y` and `Y'` are not Morse–Smale for trees form a null set. -/
theorem isNullSet_setOf_not_isMorseSmaleTree_mpullback
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hY : IsAdaptedPseudoGradient g Y) (hY' : IsAdaptedPseudoGradient g' Y')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hΨ : ∀ i, ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ i p.2 p.1)
    (hn : finrank ℝ E + 2 ≤ n)
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsNullSet IS {s | ¬ IsMorseSmaleTree hX₀ (hX₁.mpullback (Ψ i s)) (hX₂.mpullback (Ψ j s))
      (hX₃.mpullback (Ψ k s)) hY hY'} := by
  have hn : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast hn
  -- The three shapes: negative length, positive length, and the four-valent vertex.
  refine (((isNullSet_setOf_not_isTreeTransverseAt hY.contMDiff_flow_neg_fst ⊤ hX₀ hX₃ hX₁ hX₂
    hf₀ hf₃ hf₁ hf₂ hΨ hn hsurj hik.symm hjk.symm hij).union
    (isNullSet_setOf_not_isTreeTransverseAt hY'.contMDiff_flow_uncurry ⊤ hX₀ hX₁ hX₂ hX₃
      hf₀ hf₁ hf₂ hf₃ hΨ hn hsurj hij hik hjk)).union
    (isNullSet_setOf_not_isTreeTransverseAt contMDiff_snd ⊥ hX₀ hX₁ hX₂ hX₃
      hf₀ hf₁ hf₂ hf₃ hΨ hn hsurj hij hik hjk)).mono fun s hs ↦ ?_
  by_contra hgood
  refine hs (isMorseSmaleTree_iff.2 fun a b c d x hx ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩)
  · obtain ⟨h₀, h₃, h₁, h₂⟩ := (mk_mem_morseTreeSlice_iff_of_nonpos _ _ _ _ _ _ ht.le).1 hx
    by_contra hne
    exact hgood (Or.inl (Or.inl ⟨a, d, b, c, x, Submodule.mem_top, h₀, h₃, h₁, h₂, hne⟩))
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := (mk_mem_morseTreeSlice_iff_of_nonneg _ _ _ _ _ _ ht.le).1 hx
    by_contra hne
    exact hgood (Or.inl (Or.inr ⟨a, b, c, d, x, Submodule.mem_top, h₀, h₁, h₂, h₃, hne⟩))
  · obtain ⟨t, v⟩ := x
    obtain rfl : t = 0 := ht
    obtain ⟨h₀, h₁, h₂, h₃⟩ := (mk_zero_mem_morseTreeSlice_iff _ _ _ _ _ _).1 hx
    by_contra hne
    exact hgood (Or.inr ⟨a, b, c, d, (0, v), Submodule.zero_mem _, h₀, h₁, h₂, h₃, hne⟩)

/-- **Two generic leaves along a Morse–Smale pair.** Let `(X₀, X₃)` be a Morse–Smale pair and let
`G₁` and `G₂` be smooth maps `ℝ × M → M`. For almost every `s`, the map
`(t, v) ↦ (Ψ i s (G₁ (t, v)), Ψ j s (G₂ (t, v)))`, restricted to `P × (W^u_{X₀}(a) ∩ W^s_{X₃}(d))`,
is transverse to `W^s_{X₁}(b) × W^s_{X₂}(c)`. -/
private theorem isNullSet_setOf_not_transverse_inter {G₁ G₂ : ℝ × M → M}
    (hG₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G₁)
    (hG₂ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G₂) (P : Submodule ℝ ℝ)
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
    (h : IsMorseSmalePair hX₀ hX₃)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hΨ : ∀ i, ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ i p.2 p.1)
    (hn : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ n)
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i) (hij : i ≠ j) :
    IsNullSet IS {s | ∃ (a b c d : M) (x : ℝ × M), x.1 ∈ P ∧
      x.2 ∈ hX₀.flow.unstableSet a ∩ hX₃.flow.stableSet d ∧
      Ψ i s (G₁ x) ∈ hX₁.flow.stableSet b ∧ Ψ j s (G₂ x) ∈ hX₂.flow.stableSet c ∧
      ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          (hX₀.flow.unstableSet a ∩ hX₃.flow.stableSet d) x.2))).map
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ Ψ i s (G₁ x)) x).toLinearMap.prod
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ Ψ j s (G₂ x)) x).toLinearMap) :
            Submodule ℝ (E × E)) ⊔
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet b) (Ψ i s (G₁ x)))).prod
          (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet c) (Ψ j s (G₂ x)))) ≠
        ⊤} := by
  have hle : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  -- A failure happens at four critical points, of which there are finitely many.
  refine (IsNullSet.biUnion (s := fun q : M × M × M × M ↦ {s | ∃ x : ℝ × M, x.1 ∈ P ∧
      x.2 ∈ hX₀.flow.unstableSet q.1 ∩ hX₃.flow.stableSet q.2.2.2 ∧
      Ψ i s (G₁ x) ∈ hX₁.flow.stableSet q.2.1 ∧ Ψ j s (G₂ x) ∈ hX₂.flow.stableSet q.2.2.1 ∧
      ((P.prod (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          (hX₀.flow.unstableSet q.1 ∩ hX₃.flow.stableSet q.2.2.2) x.2))).map
        ((mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ Ψ i s (G₁ x)) x).toLinearMap.prod
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun x ↦ Ψ j s (G₂ x)) x).toLinearMap) :
            Submodule ℝ (E × E)) ⊔
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q.2.1) (Ψ i s (G₁ x)))).prod
          (Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) (hX₂.flow.stableSet q.2.2.1) (Ψ j s (G₂ x)))) ≠ ⊤})
    (hf₀.finite_setOf_mfderiv_eq_zero.prod (hf₁.finite_setOf_mfderiv_eq_zero.prod
      (hf₂.finite_setOf_mfderiv_eq_zero.prod hf₃.finite_setOf_mfderiv_eq_zero))).countable
      fun q _ ↦ ?_).mono ?_
  · rcases (hX₀.flow.unstableSet q.1 ∩ hX₃.flow.stableSet q.2.2.2).eq_empty_or_nonempty with
      he | hne
    · refine isNullSet_empty.mono ?_
      rintro s ⟨x, -, hx, -⟩
      exact (he.subset hx).elim
    · -- The intersection is a submanifold; apply parametric transversality to its inclusion.
      obtain ⟨L, -, C, hL, hval⟩ := h.exists_unstableSet_inter_stableSet_isManifold hf₀ hne
      have : IsManifold 𝓘(ℝ, L) n
        ↥(hX₀.flow.unstableSet q.1 ∩ hX₃.flow.stableSet q.2.2.2) := IsManifold.of_le hle
      have hG {G : ℝ × M → M} (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G) :
          ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) (𝓘(ℝ, E).prod IS) n
            fun p : (ℝ × M) × S ↦ (G p.1, p.2) :=
        ((hG.of_le hle).comp contMDiff_fst).prodMk contMDiff_snd
      have hdim : ((finrank ℝ P + finrank ℝ L + 1 : ℕ) : ℕ∞) ≤ n := by
        refine le_trans (Nat.cast_le.2 ?_) hn
        have hP := P.finrank_le
        rw [finrank_self] at hP
        have := Submodule.finrank_le L
        omega
      have hnull := isNullSet_two_leaves (hval.of_le hle) P hX₁ hX₂
        ((hΨ i).comp (hG hG₁)) ((hΨ j).comp (hG hG₂)) hdim
        (fun x s ↦ surjective_mfderiv_pair hsurj hij (G₁ x) (G₂ x) s) q.2.1 q.2.2.1
      rwa [Subtype.range_coe] at hnull
  · rintro s ⟨a, b, c, d, x, hxP, hx, hb, hc, hne⟩
    exact mem_biUnion (x := (a, b, c, d))
      ⟨hX₀.mfderiv_eq_zero_of_mem_unstableSet hx.1, hX₁.mfderiv_eq_zero_of_mem_stableSet hb,
        hX₂.mfderiv_eq_zero_of_mem_stableSet hc, hX₃.mfderiv_eq_zero_of_mem_stableSet hx.2⟩
      ⟨x, hxP, hx, hb, hc, hne⟩

/-- **Metric flow trees with two generic leaves are transverse, when the third leaf is an internal
edge.** Let `f₀`, `f₁`, `f₂` and `f₃` be Morse functions on a compact boundaryless manifold `M`,
with adapted pseudo-gradients `X₀`, `X₁`, `X₂` and `X₃` such that `(X₀, X₃)` is a Morse–Smale pair,
and let `Y` be an adapted pseudo-gradient. For families of diffeomorphisms `Ψ i s` as in
`isNullSet_setOf_not_isMorseSmaleTree_mpullback` and `i ≠ j`, the parameters `s` for which the data
with root `X₀`, leaves `(Ψ i s)^* X₁`, `(Ψ j s)^* X₂` and `X₃`, and internal edges `Y` and `X₃` are
not Morse–Smale for trees form a null set. -/
theorem IsMorseSmalePair.isNullSet_setOf_not_isMorseSmaleTree_mpullback
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₃ : IsAdaptedPseudoGradient f₃ X₃}
    (h : IsMorseSmalePair hX₀ hX₃) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hY : IsAdaptedPseudoGradient g Y)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃)
    (hΨ : ∀ i, ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ i p.2 p.1)
    (hn : finrank ℝ E + 2 ≤ n)
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i) (hij : i ≠ j) :
    IsNullSet IS {s | ¬ IsMorseSmaleTree hX₀ (hX₁.mpullback (Ψ i s)) (hX₂.mpullback (Ψ j s))
      hX₃ hY hX₃} := by
  have hn : ((finrank ℝ E + 2 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast hn
  have hG := hY.contMDiff_flow_neg_fst
  have hG' := hX₃.contMDiff_flow_uncurry
  -- The three shapes: negative length, positive length, and the four-valent vertex.
  refine (((isNullSet_setOf_not_transverse_inter hG hG ⊤ hX₁ hX₂ h hf₀ hf₁ hf₂ hf₃ hΨ hn hsurj
    hij).union (isNullSet_setOf_not_transverse_inter contMDiff_snd hG' ⊤ hX₁ hX₂ h hf₀ hf₁ hf₂ hf₃
      hΨ hn hsurj hij)).union (isNullSet_setOf_not_transverse_inter contMDiff_snd contMDiff_snd ⊥
        hX₁ hX₂ h hf₀ hf₁ hf₂ hf₃ hΨ hn hsurj hij)).mono fun s hs ↦ ?_
  by_contra hgood
  refine hs (isMorseSmaleTree_iff.2 fun a b c d x hx ↦ ?_)
  simp only [stableSet_mpullback hX₁, stableSet_mpullback hX₂]
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨h₀, h₃, h₁, h₂⟩ := (mk_mem_morseTreeSlice_iff_of_nonpos _ _ _ _ _ _ ht.le).1 hx
    rw [stableSet_mpullback hX₁] at h₁
    rw [stableSet_mpullback hX₂] at h₂
    refine isTreeTransverseAt_of_leaves_root (hG.mdifferentiable (by simp) x)
      (isMorseSmalePair_iff.1 h ⟨h₀, h₃⟩) (not_not.1 fun hne ↦ ?_)
    exact hgood (Or.inl (Or.inl ⟨a, _, _, d, x, Submodule.mem_top, ⟨h₀, h₃⟩, h₁, h₂, hne⟩))
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := (mk_mem_morseTreeSlice_iff_of_nonneg _ _ _ _ _ _ ht.le).1 hx
    rw [stableSet_mpullback hX₁] at h₁
    rw [stableSet_mpullback hX₂] at h₂
    have h₃' := (Flow.apply_mem_stableSet_iff _ _).1 h₃
    refine isTreeTransverseAt_of_leaves_inner (hG'.mdifferentiable (by simp) x) (fun e ↦ ?_)
      Submodule.mem_top h₃' (fun y _ hy ↦ (Flow.apply_mem_stableSet_iff _ _).2 hy)
      (isMorseSmalePair_iff.1 h ⟨h₀, h₃'⟩) (not_not.1 fun hne ↦ ?_)
    · -- The time-`t` map of the flow is a diffeomorphism.
      obtain ⟨v, hv⟩ := ((hX₃.flowDiffeomorph x.1).isInvertible_mfderiv (by simp)
        (x := x.2)).surjective e
      refine ⟨v, ((hG'.mdifferentiable (by simp) x).mfderiv_uncurry_apply_zero_mk
        (f := fun t v ↦ hX₃.flow t v) v).trans ?_⟩
      rw [← hv]
      congr 2
      exact funext fun y ↦ (hX₃.flowDiffeomorph_apply x.1 y).symm
    · exact hgood (Or.inl (Or.inr ⟨a, _, _, d, x, Submodule.mem_top, ⟨h₀, h₃'⟩, h₁, h₂, hne⟩))
  · obtain ⟨t, v⟩ := x
    obtain rfl : t = 0 := ht
    obtain ⟨h₀, h₁, h₂, h₃⟩ := (mk_zero_mem_morseTreeSlice_iff _ _ _ _ _ _).1 hx
    rw [stableSet_mpullback hX₁] at h₁
    rw [stableSet_mpullback hX₂] at h₂
    refine isTreeTransverseAt_of_leaves_inner mdifferentiableAt_snd
      (fun e ↦ ⟨e, mfderiv_snd_apply _ ((0 : ℝ), e)⟩) (Submodule.zero_mem _) h₃ (fun y _ hy ↦ hy)
      (isMorseSmalePair_iff.1 h ⟨h₀, h₃⟩) (not_not.1 fun hne ↦ ?_)
    exact hgood (Or.inr ⟨a, _, _, d, (0, v), Submodule.zero_mem _, ⟨h₀, h₃⟩, h₁, h₂, hne⟩)

/-- **Y-shaped flow lines with two generic leaves are transverse.** Let `f₀`, `f₁` and `f₂` be Morse
functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients `X₀`, `X₁` and `X₂`.
For families of diffeomorphisms `Ψ i s` as in `isNullSet_setOf_not_isMorseSmaleTree_mpullback`, but
only of class `C^n` with `n ≥ dim M + 1`, and `i ≠ j`, the parameters `s` for which
`(X₀, (Ψ i s)^* X₁, (Ψ j s)^* X₂)` is not a Morse–Smale triple form a null set. In contrast to
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.isNullSet_setOf_not_isMorseSmaleTriple_mpullback`,
which moves one leaf, no pair is assumed to be Morse–Smale. -/
theorem isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hΨ : ∀ i, ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ i p.2 p.1)
    (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i) (hij : i ≠ j) :
    IsNullSet IS {s | ¬ IsMorseSmaleTriple hX₀ (hX₁.mpullback (Ψ i s))
      (hX₂.mpullback (Ψ j s))} := by
  have hn : ((finrank ℝ E + 1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast hn
  have hle : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- A failure happens at three critical points, of which there are finitely many.
  refine (IsNullSet.biUnion (s := fun q : M × M × M ↦ {s | ∃ y ∈ hX₀.flow.unstableSet q.1,
      Ψ i s y ∈ hX₁.flow.stableSet q.2.1 ∧ Ψ j s y ∈ hX₂.flow.stableSet q.2.2 ∧
      ¬ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet q.1) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ i s ⁻¹' hX₁.flow.stableSet q.2.1) y) = ⊤ ∧
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet q.1) y) ⊓
            Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ i s ⁻¹' hX₁.flow.stableSet q.2.1) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ j s ⁻¹' hX₂.flow.stableSet q.2.2) y) = ⊤)})
    (hf₀.finite_setOf_mfderiv_eq_zero.prod (hf₁.finite_setOf_mfderiv_eq_zero.prod
      hf₂.finite_setOf_mfderiv_eq_zero)).countable fun q hq ↦ ?_).mono fun s hs ↦ ?_
  · obtain ⟨L, -, ι, hι, hr, -, -⟩ := hX₀.exists_isSmoothEmbedding_unstableSet hf₀ hq.1
    have hG : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, E)).prod IS) (𝓘(ℝ, E).prod IS) n
        fun p : (ℝ × M) × S ↦ (p.1.2, p.2) := contMDiff_fst.snd.prodMk contMDiff_snd
    -- A Y-shaped flow line has no length, so the lengths range over `⊥`.
    have hdim : ((finrank ℝ (⊥ : Submodule ℝ ℝ) + finrank ℝ L + 1 : ℕ) : ℕ∞) ≤ n := by
      rw [finrank_bot, zero_add]
      exact le_trans (Nat.cast_le.2 (Nat.add_le_add_right (Submodule.finrank_le L) 1)) hn
    refine (isNullSet_two_leaves (hι.contMDiff.of_le hle) ⊥ hX₁ hX₂ ((hΨ i).comp hG)
      ((hΨ j).comp hG) hdim (fun x s ↦ surjective_mfderiv_pair hsurj hij x.2 x.2 s) q.2.1
        q.2.2).mono ?_
    rintro s ⟨y, hy, h₁, h₂, hne⟩
    refine ⟨((0 : ℝ), y), Submodule.zero_mem _, hr ▸ hy, h₁, h₂, fun h ↦ hne ?_⟩
    rw [hr] at h
    simp only [comp_def] at h
    rw [mfderiv_diffeomorph_comp_snd, mfderiv_diffeomorph_comp_snd,
      ← (Ψ i s).map_span_mtangentConeAt_preimage (by simp),
      ← (Ψ j s).map_span_mtangentConeAt_preimage (by simp)] at h
    exact sup_eq_top_and_inf_sup_eq_top ((Ψ i s).isInvertible_mfderiv (by simp)).injective
      ((Ψ j s).isInvertible_mfderiv (by simp)).injective h
  · simp only [mem_ofPred_eq, isMorseSmaleTriple_iff, not_forall] at hs
    obtain ⟨a, b, c, y, hy, hne⟩ := hs
    obtain ⟨ha, hb, hc⟩ := (hX₀.mem_morseYSlice _ _).1 hy
    rw [stableSet_mpullback hX₁] at hb hne
    rw [stableSet_mpullback hX₂] at hc hne
    exact mem_biUnion (x := (a, Ψ i s b, Ψ j s c)) ⟨hX₀.mfderiv_eq_zero_of_mem_unstableSet ha,
      hX₁.mfderiv_eq_zero_of_mem_stableSet hb, hX₂.mfderiv_eq_zero_of_mem_stableSet hc⟩
      ⟨y, ha, hb, hc, hne⟩

end Leaves

/-! ### Transverse trees arbitrarily close to given data -/

variable {f₀ f₁ f₂ f₃ g g' g₀ g₁ g₂ l l' : M → ℝ}
  {X₀ X₁ X₂ X₃ Y Y' Y₀ Y₁ Y₂ Z Z' : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **Transverse trees for the associativity of the cup product.** Let `f₀`, `f₁`, `f₂`, `f₃`, `g`
and `g'` be Morse functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients
`X₀`, `X₁`, `X₂`, `X₃`, `Y` and `Y'` such that `(X₀, Y)` and `(X₀, Y')` are Morse–Smale pairs. There
are finitely many complete smooth vector fields `V` on `M` such that, for times `t 0`, `t 1` and
`t 2` arbitrarily close to `0`, replacing the leaves `X₁`, `X₂` and `X₃` by their pullbacks under
the ordered flows of `V` for the times `t 0`, `t 1` and `t 2` gives Morse–Smale tree data with
internal edges `Y` and `Y'`, whose vertices `(X₀; Y, X₃)`, `(Y; X₁, X₂)`, `(X₀; X₁, Y')` and
`(Y'; X₂, X₃)` are Morse–Smale triples. For the times `0` the ordered flow is the identity
(`TauCeti.orderedFlowDiffeomorph_zero`). -/
theorem exists_frequently_isMorseSmaleTree_mpullback_orderedFlowDiffeomorph
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hY : IsAdaptedPseudoGradient g Y}
    {hY' : IsAdaptedPseudoGradient g' Y'} (h : IsMorseSmalePair hX₀ hY)
    (h' : IsMorseSmalePair hX₀ hY') (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hX₃ : IsAdaptedPseudoGradient f₃ X₃)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hf₃ : IsMorse 𝓘(ℝ, E) f₃) (hg : IsMorse 𝓘(ℝ, E) g) (hg' : IsMorse 𝓘(ℝ, E) g') :
    ∃ (k : ℕ) (V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
      (hc : ∀ i, IsCompleteVectorField (V i)),
      ∃ᶠ t in 𝓝 (0 : Fin 3 → Fin k → ℝ),
        IsMorseSmaleTree hX₀ (hX₁.mpullback (orderedFlowDiffeomorph le_top hV hc (t 0)))
            (hX₂.mpullback (orderedFlowDiffeomorph le_top hV hc (t 1)))
            (hX₃.mpullback (orderedFlowDiffeomorph le_top hV hc (t 2))) hY hY' ∧
          IsMorseSmaleTriple hX₀ hY (hX₃.mpullback (orderedFlowDiffeomorph le_top hV hc (t 2))) ∧
          IsMorseSmaleTriple hY (hX₁.mpullback (orderedFlowDiffeomorph le_top hV hc (t 0)))
            (hX₂.mpullback (orderedFlowDiffeomorph le_top hV hc (t 1))) ∧
          IsMorseSmaleTriple hX₀ (hX₁.mpullback (orderedFlowDiffeomorph le_top hV hc (t 0))) hY' ∧
          IsMorseSmaleTriple hY' (hX₂.mpullback (orderedFlowDiffeomorph le_top hV hc (t 1)))
            (hX₃.mpullback (orderedFlowDiffeomorph le_top hV hc (t 2))) := by
  obtain ⟨k, V, hV, hsurj⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E)) (M := M)
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  refine ⟨k, V, hV, hc, frequently_orderedFlowDiffeomorph_of_forall_isNullSet
    (P := fun σ : Fin 3 → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M ↦
      IsMorseSmaleTree hX₀ (hX₁.mpullback (σ 0)) (hX₂.mpullback (σ 1)) (hX₃.mpullback (σ 2)) hY
          hY' ∧
        IsMorseSmaleTriple hX₀ hY (hX₃.mpullback (σ 2)) ∧
        IsMorseSmaleTriple hY (hX₁.mpullback (σ 0)) (hX₂.mpullback (σ 1)) ∧
        IsMorseSmaleTriple hX₀ (hX₁.mpullback (σ 0)) hY' ∧
        IsMorseSmaleTriple hY' (hX₂.mpullback (σ 1)) (hX₃.mpullback (σ 2)))
    le_top hV hc hsurj fun Ψ hΨ hs ↦ ?_⟩
  have h₀₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
  have hs' := surjective_mfderiv_single hs
  have hR : IsNullSet 𝓘(ℝ, Fin 3 → Fin k → ℝ)
      {s | ¬ IsMorseSmaleTriple hX₀ (hX₁.mpullback (Ψ 0 s)) hY'} :=
    (h'.isNullSet_setOf_not_isMorseSmaleTriple_mpullback hX₁ hf₀ hg' hf₁ (n := ⊤) (hΨ 0) le_top
      (hs' 0)).mono fun _ hn hT ↦ hn hT.swap
  simp only [not_and_or, ofPred_or]
  exact (isNullSet_setOf_not_isMorseSmaleTree_mpullback hX₀ hX₁ hX₂ hX₃ hY hY' hf₀ hf₁ hf₂ hf₃
      (n := ⊤) hΨ le_top hs h₀₁ h₀₂ h₁₂).union <|
    (h.isNullSet_setOf_not_isMorseSmaleTriple_mpullback hX₃ hf₀ hg hf₃ (n := ⊤) (hΨ 2) le_top
      (hs' 2)).union <|
    (isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback hY hX₁ hX₂ hg hf₁ hf₂ (n := ⊤) hΨ
      le_top hs h₀₁).union <|
    hR.union <|
    isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback hY' hX₂ hX₃ hg' hf₂ hf₃ (n := ⊤) hΨ
      le_top hs h₁₂

/-- **Transverse trees for the naturality of the cup product.** On a compact boundaryless manifold
`M`, let `(X₀; X₁, X₂)` be a Morse–Smale triple with `X₂` Morse–Smale, and `(X₀, Y₀)` a Morse–Smale
pair, and let `Y₁`, `Y₂`, `Z` and `Z'` be further pseudo-gradients, all adapted to Morse functions.
There are finitely many complete smooth vector fields `V` on `M` such that, for times `t i`
arbitrarily close to `0`, after replacing `Y₁`, `Y₂`, `Z` and `Z'` by their pullbacks under the
ordered flows of `V` for the times `t 0`, `t 1`, `t 2` and `t 3`,

* the trees with root `X₀`, leaves `Y₁`, `Y₂`, `Z` and internal edges `Y₀`, `X₂`, and
* the trees with root `X₀`, leaves `Y₁`, `Z'`, `X₂` and internal edges `X₁`, `X₂`

are Morse–Smale, and `(Y₀; Y₁, Y₂)`, `(X₀; Y₀, Z)`, `(X₁; Y₁, Z')`, `(X₂; Y₂, Z)` and
`(X₂; Z', X₂)` are Morse–Smale triples. -/
theorem exists_frequently_isMorseSmaleTree_and_isMorseSmaleTree_mpullback_orderedFlowDiffeomorph
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
    {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {hY₀ : IsAdaptedPseudoGradient g₀ Y₀}
    (hX : IsMorseSmaleTriple hX₀ hX₁ hX₂) (h₂ : hX₂.IsMorseSmale) (h : IsMorseSmalePair hX₀ hY₀)
    (hY₁ : IsAdaptedPseudoGradient g₁ Y₁) (hY₂ : IsAdaptedPseudoGradient g₂ Y₂)
    (hZ : IsAdaptedPseudoGradient l Z) (hZ' : IsAdaptedPseudoGradient l' Z')
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hg₀ : IsMorse 𝓘(ℝ, E) g₀) (hg₁ : IsMorse 𝓘(ℝ, E) g₁) (hg₂ : IsMorse 𝓘(ℝ, E) g₂)
    (hl : IsMorse 𝓘(ℝ, E) l) (hl' : IsMorse 𝓘(ℝ, E) l') :
    ∃ (k : ℕ) (V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
      (hc : ∀ i, IsCompleteVectorField (V i)),
      ∃ᶠ t in 𝓝 (0 : Fin 4 → Fin k → ℝ),
        let σ (i : Fin 4) := orderedFlowDiffeomorph le_top hV hc (t i)
        IsMorseSmaleTree hX₀ (hY₁.mpullback (σ 0)) (hY₂.mpullback (σ 1)) (hZ.mpullback (σ 2)) hY₀
            hX₂ ∧
          IsMorseSmaleTree hX₀ (hY₁.mpullback (σ 0)) (hZ'.mpullback (σ 3)) hX₂ hX₁ hX₂ ∧
          IsMorseSmaleTriple hY₀ (hY₁.mpullback (σ 0)) (hY₂.mpullback (σ 1)) ∧
          IsMorseSmaleTriple hX₀ hY₀ (hZ.mpullback (σ 2)) ∧
          IsMorseSmaleTriple hX₁ (hY₁.mpullback (σ 0)) (hZ'.mpullback (σ 3)) ∧
          IsMorseSmaleTriple hX₂ (hY₂.mpullback (σ 1)) (hZ.mpullback (σ 2)) ∧
          IsMorseSmaleTriple hX₂ (hZ'.mpullback (σ 3)) hX₂ := by
  obtain ⟨k, V, hV, hsurj⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E)) (M := M)
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  refine ⟨k, V, hV, hc, frequently_orderedFlowDiffeomorph_of_forall_isNullSet
    (P := fun σ : Fin 4 → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M ↦
      IsMorseSmaleTree hX₀ (hY₁.mpullback (σ 0)) (hY₂.mpullback (σ 1)) (hZ.mpullback (σ 2)) hY₀
          hX₂ ∧
        IsMorseSmaleTree hX₀ (hY₁.mpullback (σ 0)) (hZ'.mpullback (σ 3)) hX₂ hX₁ hX₂ ∧
        IsMorseSmaleTriple hY₀ (hY₁.mpullback (σ 0)) (hY₂.mpullback (σ 1)) ∧
        IsMorseSmaleTriple hX₀ hY₀ (hZ.mpullback (σ 2)) ∧
        IsMorseSmaleTriple hX₁ (hY₁.mpullback (σ 0)) (hZ'.mpullback (σ 3)) ∧
        IsMorseSmaleTriple hX₂ (hY₂.mpullback (σ 1)) (hZ.mpullback (σ 2)) ∧
        IsMorseSmaleTriple hX₂ (hZ'.mpullback (σ 3)) hX₂)
    le_top hV hc hsurj fun Ψ hΨ hs ↦ ?_⟩
  have h₀₁ : (0 : Fin 4) ≠ 1 := by decide
  have h₀₂ : (0 : Fin 4) ≠ 2 := by decide
  have h₀₃ : (0 : Fin 4) ≠ 3 := by decide
  have h₁₂ : (1 : Fin 4) ≠ 2 := by decide
  have hs' := surjective_mfderiv_single hs
  simp only [not_and_or, ofPred_or]
  exact (isNullSet_setOf_not_isMorseSmaleTree_mpullback hX₀ hY₁ hY₂ hZ hY₀ hX₂ hf₀ hg₁ hg₂ hl
      (n := ⊤) hΨ le_top hs h₀₁ h₀₂ h₁₂).union <|
    (hX.isMorseSmalePair_right.isNullSet_setOf_not_isMorseSmaleTree_mpullback hY₁ hZ' hX₁ hf₀ hg₁
      hl' hf₂ (n := ⊤) hΨ le_top hs h₀₃).union <|
    (isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback hY₀ hY₁ hY₂ hg₀ hg₁ hg₂ (n := ⊤)
      hΨ le_top hs h₀₁).union <|
    (h.isNullSet_setOf_not_isMorseSmaleTriple_mpullback hZ hf₀ hg₀ hl (n := ⊤) (hΨ 2) le_top
      (hs' 2)).union <|
    (isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback hX₁ hY₁ hZ' hf₁ hg₁ hl' (n := ⊤)
      hΨ le_top hs h₀₃).union <|
    (isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback hX₂ hY₂ hZ hf₂ hg₂ hl (n := ⊤)
      hΨ le_top hs h₁₂).union <|
    (((isMorseSmalePair_self_iff hX₂).2 h₂).isNullSet_setOf_not_isMorseSmaleTriple_mpullback hZ'
      hf₂ hf₂ hl' (n := ⊤) (hΨ 3) le_top (hs' 3)).mono fun _ hn hT ↦ hn hT.swap

end IsAdaptedPseudoGradient

end TauCeti
