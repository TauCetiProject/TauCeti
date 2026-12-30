/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver
public import TauCeti.AlgebraicTopology.Singular.Triple

/-!
# Local homology along a fibre over a base punctured onto a subspace

Let `p : E ⟶ B` be a map, `b` a point of `B` with fibre `F = p⁻¹(b)`, and `A ⊆ B` a subspace
missing `b`, such that the pair `(E ∖ F, p⁻¹(A))` is acyclic. Then the identity of `E` induces
isomorphisms

`Hₖ(E, p⁻¹(A); M) ≅ Hₖ(E, E ∖ F; M)`

in every degree (`TauCeti.TopCat.isIso_singularHomologyMap_preimageToComplFiber`): it is the
quotient map of the triple `(E, E ∖ F, p⁻¹(A))`.

The acyclicity holds when `p` is a Serre fibration and the punctured base `B ∖ {b}` deforms into
`A` relative to `A`: the identity of `B ∖ {b}` is homotopic, relative to `A`, to a map with values
in `A` (`TauCeti.TopCat.isZero_singularHomology_complFiber_of_homotopyRel`). The pair
`(E ∖ F, p⁻¹(A))` is then the pullback of `(B ∖ {b}, A)`, which deforms into its subspace, so it is
acyclic (`TauCeti.TopCat.isZero_singularHomology_preimage_of_homotopyRel`). For instance, `A` is
the sublevel set just below a nondegenerate strict maximum `b` of a function on a closed manifold
(`TauCeti.exists_lt_forall_homotopyRel_sublevel`). The lower skeleton of a CW structure on `B`
with a single top cell centred at `b` is another instance, treated in
`TauCeti.AlgebraicTopology.Singular.Fibration.TopCell`, where the acyclicity is proved in two
deformation steps.

Barraud, Damian, Humilière and Oancea read the shriek map of the inclusion of `b` as the composite
`Hₖ(E) ⟶ Hₖ(E, p⁻¹(Bₙ₋₁)) ≅ Hₖ₋ₙ(F)` for a model of the base with one top cell (their Lemma 2.9),
while `TauCeti.LivesOverFundamentalClass` localizes at the fibre, `Hₖ(E) ⟶ Hₖ(E, E ∖ F)`. The
isomorphism shows that the two detect the same classes: a class of `Hₖ(E)` lives over the
fundamental class at `b` exactly when its image in `Hₖ(E, p⁻¹(A))` is nonzero
(`TauCeti.TopCat.livesOverFundamentalClass_iff_singularHomologyπ_ne_zero_of_isZero`), that is,
exactly when it does not come from the part of `E` over `A`
(`TauCeti.TopCat.livesOverFundamentalClass_iff_notMem_range_of_isZero`). The form with local
coefficients is in `TauCeti.AlgebraicTopology.Singular.Fibration.PuncturedBase.Twisted`.

## Main definitions

* `TauCeti.TopCat.preimageToComplFiber`: the map of pairs `(E, p⁻¹(A)) ⟶ (E, E ∖ p⁻¹(b))` given
  by the identity of `E`, for `b ∉ A`.

## Main results

* `TauCeti.TopCat.isZero_singularHomology_complFiber_of_homotopyRel`: over a base punctured onto
  `A`, the pair `(E ∖ p⁻¹(b), p⁻¹(A))` of a Serre fibration is acyclic.
* `TauCeti.TopCat.isIso_singularHomologyMap_preimageToComplFiber`: if `(E ∖ p⁻¹(b), p⁻¹(A))` is
  acyclic, then `Hₖ(E, p⁻¹(A)) ≅ Hₖ(E, E ∖ p⁻¹(b))`.
* `TauCeti.TopCat.livesOverFundamentalClass_iff_singularHomologyπ_ne_zero_of_isZero`,
  `TauCeti.TopCat.livesOverFundamentalClass_iff_notMem_range_of_isZero`: and then a class lives
  over the fundamental class at `b` exactly when it does not come from the part over `A`; the
  `_of_homotopyRel` forms specialize these to a Serre fibration over a base punctured onto `A`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Proposition 2.6 and
  Lemma 2.9.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {b : B} {A : Set B}

/-- The part of `E` over a subspace missing `b` misses the fibre over `b`: this is the condition
for the identity of `E` to be a map of pairs `(E, p⁻¹(A)) ⟶ (E, E ∖ p⁻¹(b))`. -/
lemma preimage_subset_compl_fiber (hbA : b ∉ A) : p ⁻¹' A ⊆ (p ⁻¹' {b})ᶜ :=
  fun _ hx h ↦ hbA (mem_singleton_iff.1 h ▸ hx)

variable (p) in
/-- The map of pairs `(E, p⁻¹(A)) ⟶ (E, E ∖ p⁻¹(b))` given by the identity of `E`, for a subspace
`A` of the base missing `b`. -/
abbrev preimageToComplFiber (hbA : b ∉ A) :
    TopPair.ofSubset (X := E) (p ⁻¹' A) ⟶ TopPair.ofSubset (p ⁻¹' {b})ᶜ :=
  TopPair.ofSubsetMap (𝟙 E) (preimage_subset_compl_fiber hbA)

variable (hp : serreFibrations p) (hbA : b ∉ A)
  (hA : ∃ (g : C(({b}ᶜ : Set B), ({b}ᶜ : Set B)))
    (_ : (ContinuousMap.id _).HomotopyRel g (Subtype.val ⁻¹' A)), ∀ x, (g x : B) ∈ A)
  {R : Type*} [Ring R] (M : ModuleCat.{u} R)

/-! ### An acyclic pair off the fibre -/

section IsZero

variable (hz : ∀ m, IsZero ((TopPair.ofInclusion (X := E)
  (preimage_subset_compl_fiber (p := p) hbA)).singularHomology M m))
include hz

/-- **If the part of `E` off the fibre is acyclic modulo the part over `A`, the homology relative
to the part over `A` is the local homology along the fibre.** Let `p : E ⟶ B` be a map and
`A ⊆ B` a subspace missing `b`, such that `Hₘ(E ∖ p⁻¹(b), p⁻¹(A); M) = 0` for every `m`. Then the
identity of `E` induces isomorphisms `Hₖ(E, p⁻¹(A); M) ≅ Hₖ(E, E ∖ p⁻¹(b); M)` in every
degree. -/
theorem isIso_singularHomologyMap_preimageToComplFiber (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (preimageToComplFiber p hbA) M k) := by
  -- The pair `(E ∖ p⁻¹(b), p⁻¹(A))` is acyclic, so the triple's outer map is an isomorphism.
  have := TopTriple.isIso_singularHomologyMap_totalToOuter_of_isZero
    (TopTriple.ofSubset (X := E) (preimage_subset_compl_fiber (p := p) hbA)) M k (hz k)
    fun m _ ↦ hz m
  rw [TopTriple.totalToOuter_app_ofSubset] at this
  exact this

/-- **Living over the fundamental class through an acyclic pair off the fibre**: the nonvanishing
criterion corresponding to Lemma 2.9 of Barraud–Damian–Humilière–Oancea. Let `p : E ⟶ B` be a map
and `A ⊆ B` a subspace missing `b`, such that `Hₘ(E ∖ p⁻¹(b), p⁻¹(A); M) = 0` for every `m`. A
class `α ∈ Hₖ(E; M)` lives over the fundamental class at `b` exactly when its image in
`Hₖ(E, p⁻¹(A); M)` is nonzero. -/
theorem livesOverFundamentalClass_iff_singularHomologyπ_ne_zero_of_isZero {k : ℕ}
    (α : ((_root_.TopCat.toSSet.obj E).homology M k : ModuleCat.{u} R)) :
    LivesOverFundamentalClass M p b α ↔
      ((TopPair.ofSubset (X := E) (p ⁻¹' A)).singularHomologyπ M k).hom α ≠ 0 := by
  have := isIso_singularHomologyMap_preimageToComplFiber hbA M hz k
  -- The localization at the fibre factors through the quotient by the part over `A`.
  have h' : (TopPair.singularHomologyMap (preimageToComplFiber p hbA) M k).hom
        (((TopPair.ofSubset (p ⁻¹' A)).singularHomologyπ M k).hom α) =
      (fiberLocalization M p b k).hom α :=
    congrArg (fun g ↦ g.hom α) (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id M
      (preimage_subset_compl_fiber (p := p) hbA) k)
  rw [livesOverFundamentalClass_iff, ← h', not_iff_not]
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance).eq_iff' (map_zero _)

/-- **Living over the fundamental class and the part over a subspace**: the form of Proposition 2.6
of Barraud–Damian–Humilière–Oancea for an acyclic pair off the fibre. Let `p : E ⟶ B` be a map and
`A ⊆ B` a subspace missing `b`, such that `Hₘ(E ∖ p⁻¹(b), p⁻¹(A); M) = 0` for every `m`. A class
`α ∈ Hₖ(E; M)` lives over the fundamental class at `b` exactly when it does not come from the
homology of the part of `E` over `A`. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_isZero {k : ℕ}
    (α : ((_root_.TopCat.toSSet.obj E).homology M k : ModuleCat.{u} R)) :
    LivesOverFundamentalClass M p b α ↔
      α ∉ LinearMap.range (SSet.homologyMap (_root_.TopCat.toSSet.map
        (TopPair.ofSubset (X := E) (p ⁻¹' A)).map) M k).hom := by
  -- By exactness of the sequence of the pair, the image is the kernel of the map to the quotient.
  rw [livesOverFundamentalClass_iff_singularHomologyπ_ne_zero_of_isZero hbA M hz, not_iff_not,
    ((TopPair.ofSubset (p ⁻¹' A)).singularHomology_exact_space M k).moduleCat_range_eq_ker]
  exact LinearMap.mem_ker.symm

end IsZero

/-! ### A Serre fibration over a base punctured onto a subspace -/

section HomotopyRel

include hp hbA hA

/-- **A Serre fibration over a base punctured onto a subspace has acyclic preimage pair.** Let
`p : E ⟶ B` be a Serre fibration and `A ⊆ B` a subspace missing `b`, such that `B ∖ {b}` deforms
into `A` relative to `A`. Then `Hₘ(E ∖ p⁻¹(b), p⁻¹(A); M) = 0` for every `m` and every module
`M`. -/
theorem isZero_singularHomology_complFiber_of_homotopyRel (m : ℕ) :
    IsZero ((TopPair.ofInclusion (X := E)
      (preimage_subset_compl_fiber (p := p) hbA)).singularHomology M m) := by
  obtain ⟨g, H, hg⟩ := hA
  exact (TopPair.isZero_singularHomology_ofInclusion_congr M
    (preimage_mono (f := p) (subset_compl_singleton_iff.2 hbA)) (preimage_subset_compl_fiber hbA)
    preimage_compl rfl m).1 (isZero_singularHomology_preimage_of_homotopyRel
      (mem_serreFibrations_restrictPreimage hp _) (subset_compl_singleton_iff.2 hbA) H hg M m)

/-- **Living over the fundamental class through a punctured base**: the nonvanishing criterion
corresponding to Lemma 2.9 of Barraud–Damian–Humilière–Oancea. Let `p : E ⟶ B` be a Serre fibration
and `A ⊆ B` a subspace missing `b`, such that `B ∖ {b}` deforms into `A` relative to `A`. A class
`α ∈ Hₖ(E; M)` lives over the fundamental class at `b` exactly when its image in
`Hₖ(E, p⁻¹(A); M)` is nonzero. -/
theorem livesOverFundamentalClass_iff_singularHomologyπ_ne_zero_of_homotopyRel {k : ℕ}
    (α : ((_root_.TopCat.toSSet.obj E).homology M k : ModuleCat.{u} R)) :
    LivesOverFundamentalClass M p b α ↔
      ((TopPair.ofSubset (X := E) (p ⁻¹' A)).singularHomologyπ M k).hom α ≠ 0 :=
  livesOverFundamentalClass_iff_singularHomologyπ_ne_zero_of_isZero hbA M
    (isZero_singularHomology_complFiber_of_homotopyRel hp hbA hA M) α

/-- **Living over the fundamental class and the part over a subspace**: the form of Proposition 2.6
of Barraud–Damian–Humilière–Oancea for a base punctured onto a subspace. Let `p : E ⟶ B` be a Serre
fibration and `A ⊆ B` a subspace missing `b`, such that `B ∖ {b}` deforms into `A` relative to `A`.
A class `α ∈ Hₖ(E; M)` lives over the fundamental class at `b` exactly when it does not come from
the homology of the part of `E` over `A`. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_homotopyRel {k : ℕ}
    (α : ((_root_.TopCat.toSSet.obj E).homology M k : ModuleCat.{u} R)) :
    LivesOverFundamentalClass M p b α ↔
      α ∉ LinearMap.range (SSet.homologyMap (_root_.TopCat.toSSet.map
        (TopPair.ofSubset (X := E) (p ⁻¹' A)).map) M k).hom :=
  livesOverFundamentalClass_iff_notMem_range_of_isZero hbA M
    (isZero_singularHomology_complFiber_of_homotopyRel hp hbA hA M) α

end HomotopyRel

end TopCat

end TauCeti
