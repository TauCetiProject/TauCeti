/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Gluing
public import TauCeti.AlgebraicTopology.Singular.Cubical.TotallyDisconnected

/-!
# Cubical homology relative to a totally disconnected subspace

Let `A` be a totally disconnected subspace of a space `X`, such as a finite set of points of a
Hausdorff space. Then `A` has no normalized cubical chains of positive dimension
(`TauCeti.isZero_homology_succ_of_totallyDisconnectedSpace`). So in the long exact sequence of the
pair `(X, A)` the map `Hₙ(X) ⟶ Hₙ(X, A)` from absolute to relative cubical homology is an
isomorphism in every degree `n ≥ 2`
(`TopPair.isIso_homologyMap_cokernel_π_of_totallyDisconnectedSpace`).

Two consequences concern the top degree of a compact connected manifold `Y` of dimension `d ≥ 2`
relative to such a subspace `A`.

* A class of `H_d(Y, A)` is detected in the local homology `H_d(Y, Y ∖ {x})` at any single point
  `x ∉ A` (`TauCeti.injective_homologyMap_ofSubsetMap_compl_singleton`): through the isomorphism
  with `H_d(Y)` this is the detection of top-dimensional classes of a compact connected manifold by
  their local images (`TauCeti.cubicalHomology_ext_of_localHomology`). In particular a class whose
  local image at one point generates the local homology generates `H_d(Y, A)`.
* A map `θ : X ⟶ X` homotopic to the identity and carrying a subspace `A` into a totally
  disconnected subspace `B` carries a generator of `H_d(X, A)` to a generator of `H_d(X, B)`, for
  `d ≥ 2` (`TauCeti.span_homologyMap_ofSubsetMap_eq_top_of_homotopic`). The homotopy need not
  respect the subspaces: on `H_d(X)` the map `θ` induces the identity, and every class of
  `H_d(X, B)` comes from `H_d(X)`.

For the unit sphere `Sⁿ`, `n ≥ 2`, relative to its two poles or to one of them, these say that
the relative top homology injects into the local homology at every other point, and that a map
collapsing the poles to one of them and homotopic to the identity carries a generator relative
to the poles to a generator relative to that pole. This is how a fundamental class of the
trajectories of the height function on the sphere, swept out between the poles, is compared with
the class of the top cell.

## Main results

* `TopPair.isIso_homologyMap_cokernel_π_of_totallyDisconnectedSpace`: `Hₙ(X) ≅ Hₙ(X, A)` for
  `n ≥ 2`.
* `TopPair.surjective_homologyMap_cokernel_π_ofSubset`: for a totally disconnected subset `A`,
  every class of `Hₙ(X, A)`, `n ≥ 2`, comes from `Hₙ(X)`.
* `TauCeti.injective_homologyMap_ofSubsetMap_compl_singleton`: `H_d(Y, A) ⟶ H_d(Y, Y ∖ {x})` is
  injective on a compact connected `d`-manifold, `d ≥ 2`.
* `TauCeti.span_homologyMap_ofSubsetMap_eq_top_of_homotopic`: a map homotopic to the identity
  carries generators of `H_d(X, A)` to generators of `H_d(X, B)`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1 (the long exact
  sequence of a pair) and Section 3.3, Lemma 3.27.
-/

public section

noncomputable section

open CategoryTheory Limits Set HomologicalComplex

universe u

namespace TopPair

open TauCeti

variable (k : Type u) [Ring k]

/-- **Homology relative to a totally disconnected subspace.** If the subspace `A` of a pair
`(X, A)` is totally disconnected, then the map `Hₙ(X) ⟶ Hₙ(X, A)` from absolute to relative cubical
homology is an isomorphism in every degree `n ≥ 2`: in the long exact sequence of the pair it sits
between `Hₙ(A)` and `Hₙ₋₁(A)`, which vanish. -/
theorem isIso_homologyMap_cokernel_π_of_totallyDisconnectedSpace (P : TopPair.{u})
    [TotallyDisconnectedSpace P.snd] (n : ℕ) :
    IsIso (homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map)) (n + 2)) := by
  have hS := shortExact_cubicalChainComplexShortComplex k P
  have hmono : Mono (homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map))
      (n + 2)) :=
    (hS.homology_exact₂ (n + 2)).mono_g
      ((isZero_homology_succ_of_totallyDisconnectedSpace k P.snd (n + 1)).eq_of_src _ _)
  have hepi : Epi (homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map))
      (n + 2)) :=
    (hS.homology_exact₃ (n + 2) (n + 1) (by simp)).epi_f
      ((isZero_homology_succ_of_totallyDisconnectedSpace k P.snd n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **Relative classes over a totally disconnected subset are absolute.** If the subset `A ⊆ X` is
totally disconnected, then every class of `Hₙ(X, A)`, `n ≥ 2`, is the image of a class of
`Hₙ(X)`. -/
theorem surjective_homologyMap_cokernel_π_ofSubset {X : TopCat.{u}} (A : Set X)
    [TotallyDisconnectedSpace A] (n : ℕ) :
    Function.Surjective (homologyMap (cokernel.π
      ((normalizedCubicalChainComplex k).map (TopPair.ofSubset A).map)) (n + 2)).hom := by
  -- The second space of `TopPair.ofSubset A` is `A` itself, by definition.
  have : TotallyDisconnectedSpace (TopPair.ofSubset A).snd := ‹TotallyDisconnectedSpace A›
  have := isIso_homologyMap_cokernel_π_of_totallyDisconnectedSpace k (TopPair.ofSubset A) n
  exact (ConcreteCategory.bijective_of_isIso _).2

end TopPair

namespace TauCeti

section Local

variable {k : Type u} [Ring k] {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [PathConnectedSpace Y] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E Y] {d : ℕ}

/-- **Top homology relative to a totally disconnected subspace is detected at one point.** Let `Y`
be a compact, Hausdorff, path-connected space modelled on a real normed space of dimension
`d ≥ 2`, and `A ⊆ Y` a totally disconnected subspace missing the point `x`. Then the map
`H_d(Y, A) ⟶ H_d(Y, Y ∖ {x})` to the local cubical homology at `x` is injective. -/
theorem injective_homologyMap_ofSubsetMap_compl_singleton (hd : Module.finrank ℝ E = d)
    (hd₂ : 2 ≤ d) {A : Set (TopCat.of Y)} [TotallyDisconnectedSpace A] {x : TopCat.of Y}
    (hx : MapsTo (𝟙 (TopCat.of Y)) A ({x}ᶜ : Set (TopCat.of Y))) :
    Function.Injective (homologyMap (TopPair.cubicalChainComplexMap k
      (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) hx)) d).hom := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  -- Every relative class comes from an absolute class, whose local images detect it.
  intro α β hαβ
  obtain ⟨α', rfl⟩ := TopPair.surjective_homologyMap_cokernel_π_ofSubset k A m α
  obtain ⟨β', rfl⟩ := TopPair.surjective_homologyMap_cokernel_π_ofSubset k A m β
  have hcomp := congrArg (fun f ↦ homologyMap f (m + 2))
    (TopPair.π_cubicalChainComplexMap_ofSubsetMap_id k hx)
  simp only [homologyMap_comp] at hcomp
  refine congrArg _ (cubicalHomology_ext_of_localHomology (E := E) hd (D := {x})
    (fun y ↦ ⟨x, rfl, PathConnectedSpace.joined x y⟩) fun z hz ↦ ?_)
  rw [mem_singleton_iff] at hz
  subst hz
  exact (ConcreteCategory.congr_hom hcomp α').symm.trans
    (hαβ.trans (ConcreteCategory.congr_hom hcomp β'))

end Local

section Homotopic

variable {k : Type u} [Ring k] {X : TopCat.{u}}

/-- **A map homotopic to the identity carries relative generators to relative generators.** Let
`θ : X ⟶ X` be homotopic to the identity and carry `A ⊆ X` into a totally disconnected subspace
`B`. In every degree `d ≥ 2`, if `ζ` generates `H_d(X, A)`, then its image under `θ` generates
`H_d(X, B)`. The homotopy need not respect the subspaces. -/
theorem span_homologyMap_ofSubsetMap_eq_top_of_homotopic {A B : Set X}
    [TotallyDisconnectedSpace B] {θ : X ⟶ X} (hθ : θ.hom.Homotopic (ContinuousMap.id X))
    (hAB : MapsTo θ A B) {d : ℕ} (hd₂ : 2 ≤ d)
    {ζ : ((TopPair.ofSubset A).cubicalChainComplex k).homology d}
    (hζ : Submodule.span k {ζ} = ⊤) :
    Submodule.span k {(homologyMap (TopPair.cubicalChainComplexMap k
      (TopPair.ofSubsetMap θ hAB)) d).hom ζ} = ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  -- A class `τ` of `H_d(X, B)` is the image of an absolute class `α`. The image of `α` in
  -- `H_d(X, A)` is a multiple `c • ζ`, and `θ` carries it to `τ`.
  refine Submodule.eq_top_iff'.2 fun τ ↦ ?_
  obtain ⟨α, rfl⟩ := TopPair.surjective_homologyMap_cokernel_π_ofSubset k B m τ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hζ ▸ Submodule.mem_top :
    (homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset A).map))
      (m + 2)).hom α ∈ _)
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  -- On the ambient space, `θ` induces the identity, being homotopic to it.
  have hid : homologyMap ((normalizedCubicalChainComplex k).map
      (TopPair.Hom.fst (TopPair.ofSubsetMap θ hAB))) (m + 2) = 𝟙 _ := by
    rw [TopPair.ofSubsetMap_fst]
    exact (TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex (k := k) (f := θ)
      (g := 𝟙 X) hθ.some (m + 2)).trans
        -- The first space of `TopPair.ofSubset A` is `X` itself, by definition, so the two
        -- identities agree by `rfl` (neither `rw` nor `simp` unfolds that definition).
        (by rw [CategoryTheory.Functor.map_id, homologyMap_id]; rfl)
  have hnat := congrArg (fun f ↦ homologyMap f (m + 2))
    (TopPair.π_cubicalChainComplexMap k (TopPair.ofSubsetMap θ hAB))
  simp only [homologyMap_comp] at hnat
  rw [hid] at hnat
  rw [← map_smul, hc]
  -- `hnat` composes with the identity of `H_d(X)`, through which the application reduces.
  exact ConcreteCategory.congr_hom hnat α

end Homotopic

end TauCeti
