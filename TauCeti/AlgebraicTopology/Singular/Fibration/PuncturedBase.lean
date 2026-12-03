/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton.Twisted
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LivesOver
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple

/-!
# Local homology along a fibre over a base punctured onto a subspace

Let `p : E ⟶ B` be a Serre fibration, `b` a point of `B` with fibre `F = p⁻¹(b)`, and `A ⊆ B` a
subspace missing `b` such that the punctured base `B ∖ {b}` deforms into `A` relative to `A`: the
identity of `B ∖ {b}` is homotopic, relative to `A`, to a map with values in `A`. For instance, `A`
is the lower skeleton of a CW structure on `B` with a single top cell centred at `b`, or the
sublevel set just below a nondegenerate strict maximum `b` of a function on a closed manifold
(`TauCeti.exists_lt_forall_homotopyRel_sublevel`). Then the identity of `E` induces isomorphisms

`Hₖ(E, p⁻¹(A); M) ≅ Hₖ(E, E ∖ F; M)`

in every degree, with coefficients in every module `M`
(`TauCeti.TopCat.isIso_singularHomologyMap_preimageToComplFiber`), and more generally with
coefficients in every local coefficient system `K` on `E`
(`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_of_homotopyRel`). The pair
`(E ∖ F, p⁻¹(A))` is the pullback of `(B ∖ {b}, A)`, which deforms into its subspace, so it is
acyclic (`TauCeti.TopCat.isZero_singularHomology_preimage_of_homotopyRel`), and the isomorphism
is the quotient map of the triple `(E, E ∖ F, p⁻¹(A))`.

Barraud, Damian, Humilière and Oancea read the shriek map of the inclusion of `b` as the composite
`Hₖ(E) ⟶ Hₖ(E, p⁻¹(Bₙ₋₁)) ≅ Hₖ₋ₙ(F)` for a model of the base with one top cell (their Lemma 2.9),
while `TauCeti.LivesOverFundamentalClass` localizes at the fibre, `Hₖ(E) ⟶ Hₖ(E, E ∖ F)`. The
isomorphism shows that the two detect the same classes: a class of `Hₖ(E)` lives over the
fundamental class at `b` exactly when its image in `Hₖ(E, p⁻¹(A))` is nonzero, that is, exactly
when it does not come from the part of `E` over `A`
(`TauCeti.TopCat.livesOverFundamentalClass_iff_notMem_range_of_homotopyRel`,
`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range_of_homotopyRel`). For a
system `p*L` pulled back from the base and a chart of dimension `r` at `b`, the local homology along
`F` is the shifted homology of the fibre, so `Hₘ(E, p⁻¹(A); p*L) ≅ H_q(F; L_b)` for `m = q + r`
(`TauCeti.TopCat.twistedHomologyPreimageFiberIso`).

The single top cell of a CW structure is the case treated in
`TauCeti.AlgebraicTopology.Singular.Fibration.TopCell` and its twisted form; this file isolates the
deformation of the punctured base as the only input.

## Main definitions

* `TauCeti.TopCat.preimageToComplFiber`: the map of pairs `(E, p⁻¹(A)) ⟶ (E, E ∖ p⁻¹(b))` given
  by the identity of `E`, for `b ∉ A`.
* `TauCeti.TopCat.twistedHomologyPreimageFiberIso`: for a system pulled back from the base and a
  chart of dimension `r` at `b`, `Hₘ(E, p⁻¹(A); p*L) ≅ H_q(p⁻¹(b); L_b)` for `m = q + r`.

## Main results

* `TauCeti.TopCat.isIso_singularHomologyMap_preimageToComplFiber`,
  `TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_of_homotopyRel`:
  `Hₖ(E, p⁻¹(A)) ≅ Hₖ(E, E ∖ p⁻¹(b))`, with constant and with local coefficients.
* `TauCeti.TopCat.livesOverFundamentalClass_iff_notMem_range_of_homotopyRel`,
  `TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range_of_homotopyRel`: a
  class lives over the fundamental class at `b` exactly when it does not come from the part over
  `A`.
* `livesOverFundamentalClass_iff_twistedHomologyPreimageFiberIso_hom_ne_zero`, in the namespace
  `TauCeti.LocalCoefficientSystem`: and, for a pulled-back system, exactly when its image in the
  shifted homology of the fibre is nonzero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Proposition 2.6 and
  Lemma 2.9.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Module Set Topology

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
  {R : Type*} [Ring R]

include hp hbA hA

/-! ### Constant coefficients -/

section Constant

variable (M : ModuleCat.{u} R)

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
    preimage_compl rfl m).1 (isZero_singularHomology_preimage_of_homotopyRel hp
      (subset_compl_singleton_iff.2 hbA) H hg M m)

/-- **Over a base punctured onto a subspace, the homology relative to the part over the subspace is
the local homology along the fibre.** Let `p : E ⟶ B` be a Serre fibration and `A ⊆ B` a subspace
missing `b`, such that `B ∖ {b}` deforms into `A` relative to `A`. Then the identity of `E` induces
isomorphisms `Hₖ(E, p⁻¹(A); M) ≅ Hₖ(E, E ∖ p⁻¹(b); M)` in every degree, with coefficients in every
module `M`. -/
theorem isIso_singularHomologyMap_preimageToComplFiber (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (preimageToComplFiber p hbA) M k) := by
  have hz (m : ℕ) := isZero_singularHomology_complFiber_of_homotopyRel hp hbA hA M m
  -- The pair `(E ∖ p⁻¹(b), p⁻¹(A))` is acyclic, so the triple's outer map is an isomorphism.
  have := TopTriple.isIso_singularHomologyMap_totalToOuter_of_isZero
    (TopTriple.ofSubset (X := E) (preimage_subset_compl_fiber (p := p) hbA)) M k (hz k)
    fun m _ ↦ hz m
  rw [TopTriple.totalToOuter_app_ofSubset] at this
  exact this

/-- **Living over the fundamental class through a punctured base**: the nonvanishing criterion
corresponding to Lemma 2.9 of Barraud–Damian–Humilière–Oancea. Let `p : E ⟶ B` be a Serre fibration
and `A ⊆ B` a subspace missing `b`, such that `B ∖ {b}` deforms into `A` relative to `A`. A class
`α ∈ Hₖ(E; M)` lives over the fundamental class at `b` exactly when its image in
`Hₖ(E, p⁻¹(A); M)` is nonzero. -/
theorem livesOverFundamentalClass_iff_singularHomologyπ_ne_zero_of_homotopyRel {k : ℕ}
    (α : ((_root_.TopCat.toSSet.obj E).homology M k : ModuleCat.{u} R)) :
    LivesOverFundamentalClass M p b α ↔
      ((TopPair.ofSubset (X := E) (p ⁻¹' A)).singularHomologyπ M k).hom α ≠ 0 := by
  have := isIso_singularHomologyMap_preimageToComplFiber hp hbA hA M k
  -- The localization at the fibre factors through the quotient by the part over `A`.
  have h' : (TopPair.singularHomologyMap (preimageToComplFiber p hbA) M k).hom
        (((TopPair.ofSubset (p ⁻¹' A)).singularHomologyπ M k).hom α) =
      (fiberLocalization M p b k).hom α :=
    congrArg (fun g ↦ g.hom α) (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id M
      (preimage_subset_compl_fiber (p := p) hbA) k)
  rw [livesOverFundamentalClass_iff, ← h', not_iff_not]
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance).eq_iff' (map_zero _)

/-- **Living over the fundamental class and the part over a subspace**: the form of Proposition 2.6
of Barraud–Damian–Humilière–Oancea for a base punctured onto a subspace. Let `p : E ⟶ B` be a Serre
fibration and `A ⊆ B` a subspace missing `b`, such that `B ∖ {b}` deforms into `A` relative to `A`.
A class `α ∈ Hₖ(E; M)` lives over the fundamental class at `b` exactly when it does not come from
the homology of the part of `E` over `A`. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_homotopyRel {k : ℕ}
    (α : ((_root_.TopCat.toSSet.obj E).homology M k : ModuleCat.{u} R)) :
    LivesOverFundamentalClass M p b α ↔
      α ∉ LinearMap.range (SSet.homologyMap (_root_.TopCat.toSSet.map
        (TopPair.ofSubset (X := E) (p ⁻¹' A)).map) M k).hom := by
  -- By exactness of the sequence of the pair, the image is the kernel of the map to the quotient.
  rw [livesOverFundamentalClass_iff_singularHomologyπ_ne_zero_of_homotopyRel hp hbA hA M,
    not_iff_not,
    ((TopPair.ofSubset (p ⁻¹' A)).singularHomology_exact_space M k).moduleCat_range_eq_ker]
  exact LinearMap.mem_ker.symm

end Constant

/-! ### Local coefficients -/

/-- **A Serre fibration over a base punctured onto a subspace has acyclic preimage pair, with local
coefficients.** Let `p : E ⟶ B` be a Serre fibration and `A ⊆ B` a subspace missing `b`, such that
`B ∖ {b}` deforms into `A` relative to `A`. Then `Hₘ(E ∖ p⁻¹(b), p⁻¹(A); K) = 0` for every `m` and
every local coefficient system `K` on `E ∖ p⁻¹(b)`. -/
theorem isZero_twistedHomology_complFiber_of_homotopyRel (m : ℕ)
    (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
      (preimage_subset_compl_fiber (p := p) hbA)).fst) :
    IsZero ((TopPair.ofInclusion (X := E)
      (preimage_subset_compl_fiber (p := p) hbA)).twistedHomology.{_, _, u} K m) := by
  obtain ⟨g, H, hg⟩ := hA
  exact (isZero_twistedHomology_preimage_of_homotopyRel hp
    (subset_compl_singleton_iff.2 hbA) H hg m _).of_iso
      (asIso (TopPair.twistedHomologyMap.{_, _, u} (eqToHom (TopPair.ofInclusion_congr
        (preimage_mono (f := p) (subset_compl_singleton_iff.2 hbA))
        (preimage_subset_compl_fiber (p := p) hbA) rfl preimage_compl)) K m)).symm

/-- **Over a base punctured onto a subspace, the homology relative to the part over the subspace is
the local homology along the fibre, with local coefficients.** Let `p : E ⟶ B` be a Serre fibration
and `A ⊆ B` a subspace missing `b`, such that `B ∖ {b}` deforms into `A` relative to `A`. Then the
quotient map `Hₖ(E, p⁻¹(A); K) ⟶ Hₖ(E, E ∖ p⁻¹(b); K)` of the triple `(E, E ∖ p⁻¹(b), p⁻¹(A))` is
an isomorphism in every degree, for every local coefficient system `K` on `E`. -/
theorem isIso_twistedHomologyTotalToOuter_of_homotopyRel
    (K : LocalCoefficientSystem.{_, u, u} R E) (k : ℕ) :
    IsIso ((TopTriple.ofSubset (X := E)
      (preimage_subset_compl_fiber (p := p) hbA)).twistedHomologyTotalToOuter.{_, _, u} K k) :=
  TopTriple.isIso_twistedHomologyTotalToOuter_of_isZero
    (TopTriple.ofSubset (X := E) (preimage_subset_compl_fiber (p := p) hbA)) K k
    (isZero_twistedHomology_complFiber_of_homotopyRel hp hbA hA k _)
    fun m _ ↦ isZero_twistedHomology_complFiber_of_homotopyRel hp hbA hA m _

end TopCat

namespace LocalCoefficientSystem

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {b : B} {A : Set B}
  (hp : TopCat.serreFibrations p) (hbA : b ∉ A)
  (hA : ∃ (g : C(({b}ᶜ : Set B), ({b}ᶜ : Set B)))
    (_ : (ContinuousMap.id _).HomotopyRel g (Subtype.val ⁻¹' A)), ∀ x, (g x : B) ∈ A)
  {R : Type*} [Ring R]
include hp hbA hA

/-- **Living over the fundamental class through a punctured base, with local coefficients**: the
nonvanishing criterion corresponding to Lemma 2.9 of Barraud–Damian–Humilière–Oancea over a base
which need not be orientable. Let `p : E ⟶ B` be a Serre fibration and `A ⊆ B` a subspace missing
`b`, such that `B ∖ {b}` deforms into `A` relative to `A`. For a local coefficient system `K` on
`E`, a class `α ∈ Hₖ(E; K)` lives over the fundamental class at `b` exactly when its image in
`Hₖ(E, p⁻¹(A); K)` is nonzero. -/
theorem livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_homotopyRel
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p b α ↔
      ((TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomologyπ.{_, _, u} K k).hom α ≠ 0 := by
  let T := TopTriple.ofSubset (X := E) (TopCat.preimage_subset_compl_fiber (p := p) hbA)
  have := TopCat.isIso_twistedHomologyTotalToOuter_of_homotopyRel hp hbA hA K k
  -- The localization at the fibre factors through the quotient by the part over `A`.
  have h : (TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomologyπ.{_, _, u} K k ≫
      T.twistedHomologyTotalToOuter.{_, _, u} K k = K.fiberLocalization p b k :=
    T.twistedHomologyπ_comp_totalToOuter K k
  rw [livesOverFundamentalClass_iff, ← h, not_iff_not]
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance).eq_iff'
    (map_zero (T.twistedHomologyTotalToOuter.{_, _, u} K k).hom)

/-- **Living over the fundamental class and the part over a subspace, with local coefficients**:
the form of Proposition 2.6 of Barraud–Damian–Humilière–Oancea for a base punctured onto a
subspace, which need not be orientable. Let `p : E ⟶ B` be a Serre fibration and `A ⊆ B` a subspace
missing `b`, such that `B ∖ {b}` deforms into `A` relative to `A`. For a local coefficient system
`K` on `E`, a class `α ∈ Hₖ(E; K)` lives over the fundamental class at `b` exactly when it does not
come from the homology of the part of `E` over `A`, with coefficients in the restriction of `K`. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_homotopyRel
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p b α ↔
      α ∉ LinearMap.range (twistedHomologyMap.{_, _, u}
        (TopPair.ofSubset (X := E) (p ⁻¹' A)).map K k).hom := by
  -- By exactness of the sequence of the pair, the image is the kernel of the map to the quotient.
  rw [livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_homotopyRel hp hbA hA, not_iff_not,
    ((TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomology_exact_space K k).moduleCat_range_eq_ker]
  exact LinearMap.mem_ker.symm

end LocalCoefficientSystem

/-! ### The quotient by the part over the subspace as the shifted homology of the fibre -/

namespace TopCat

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E B : _root_.TopCat.{u}} [T1Space B] {p : E ⟶ B} {b : B} {A : Set B} {R : Type*} [Ring R]
  (L : LocalCoefficientSystem.{_, u, u} R B) (e : OpenPartialHomeomorph B V) (hb : b ∈ e.source)
  {ε : ℝ} (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε) (hp : serreFibrations p) (hbA : b ∉ A)
  (hA : ∃ (g : C(({b}ᶜ : Set B), ({b}ᶜ : Set B)))
    (_ : (ContinuousMap.id _).HomotopyRel g (Subtype.val ⁻¹' A)), ∀ x, (g x : B) ∈ A)

include hA in
/-- **Over a base punctured onto a subspace, the quotient by the part over the subspace is the
shifted homology of the fibre, with local coefficients**: the form with local coefficients of
Lemma 2.9 of Barraud–Damian–Humilière–Oancea. Let `p : E ⟶ B` be a Serre fibration over a `T₁`
space, `A ⊆ B` a subspace missing `b` such that `B ∖ {b}` deforms into `A` relative to `A`, `b` in
the source of an open partial homeomorphism `e : B → V` to a real normed space of finite dimension
`r`, and `L` a local coefficient system on `B`. Then `Hₘ(E, p⁻¹(A); p*L) ≅ H_q(p⁻¹(b); L_b)` for
`m = q + r`, where `L_b` is the fibre of `L` over `b`.

It is the quotient map of the triple `(E, E ∖ p⁻¹(b), p⁻¹(A))`
(`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_of_homotopyRel`) followed by
`TauCeti.TopCat.twistedHomologyComplFiberIso`. For `L` the orientation system of a manifold base,
the composite `Hₘ(E; p*L) ⟶ H_q(p⁻¹(b); L_b)` with the quotient map is the twisted shriek map of
the inclusion of `b`. -/
def twistedHomologyPreimageFiberIso (q m : ℕ) (h : q + finrank ℝ V = m) :
    (TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomology.{_, _, u}
        ((LocalCoefficientSystem.pullback p.hom).obj L) m ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) :=
  -- The isomorphism instance is passed explicitly: instance search does not find it for this
  -- target, even as a local instance.
  @asIso _ _ _ _ _ (isIso_twistedHomologyTotalToOuter_of_homotopyRel hp hbA hA
    ((LocalCoefficientSystem.pullback p.hom).obj L) m) ≪≫
    twistedHomologyComplFiberIso L e hb hε hε₀ hp q m h

/-- `TauCeti.TopCat.twistedHomologyPreimageFiberIso` is the quotient map of the triple
`(E, E ∖ p⁻¹(b), p⁻¹(A))` followed by `TauCeti.TopCat.twistedHomologyComplFiberIso`. -/
lemma twistedHomologyPreimageFiberIso_hom (q m : ℕ) (h : q + finrank ℝ V = m) :
    (twistedHomologyPreimageFiberIso L e hb hε hε₀ hp hbA hA q m h).hom =
      (TopTriple.ofSubset (X := E)
        (preimage_subset_compl_fiber (p := p) hbA)).twistedHomologyTotalToOuter.{_, _, u}
          ((LocalCoefficientSystem.pullback p.hom).obj L) m ≫
        (twistedHomologyComplFiberIso L e hb hε hε₀ hp q m h).hom :=
  (rfl)

end TopCat

namespace LocalCoefficientSystem

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E B : _root_.TopCat.{u}} [T1Space B] {p : E ⟶ B} {b : B} {A : Set B} {R : Type*} [Ring R]
  {L : LocalCoefficientSystem.{_, u, u} R B} (e : OpenPartialHomeomorph B V) (hb : b ∈ e.source)
  {ε : ℝ} (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε) (hp : TopCat.serreFibrations p)
  (hbA : b ∉ A)
  (hA : ∃ (g : C(({b}ᶜ : Set B), ({b}ᶜ : Set B)))
    (_ : (ContinuousMap.id _).HomotopyRel g (Subtype.val ⁻¹' A)), ∀ x, (g x : B) ∈ A)

/-- **Living over the fundamental class through the twisted shriek map of a punctured base**: the
form with local coefficients of Lemma 2.9 of Barraud–Damian–Humilière–Oancea. Let `p : E ⟶ B` be a
Serre fibration over a `T₁` space, `A ⊆ B` a subspace missing `b` such that `B ∖ {b}` deforms into
`A` relative to `A`, `b` in the source of a chart `e` of dimension `r`, and `L` a local system on
`B`. A class `α ∈ H_{q+r}(E; p*L)` lives over the fundamental class at `b` exactly when its image
under `H_{q+r}(E; p*L) ⟶ H_{q+r}(E, p⁻¹(A); p*L) ≅ H_q(p⁻¹(b); L_b)` is nonzero. -/
theorem livesOverFundamentalClass_iff_twistedHomologyPreimageFiberIso_hom_ne_zero {q m : ℕ}
    (h : q + finrank ℝ V = m) (α : ((pullback p.hom).obj L).twistedHomology m) :
    ((pullback p.hom).obj L).LivesOverFundamentalClass p b α ↔
      (TopCat.twistedHomologyPreimageFiberIso L e hb hε hε₀ hp hbA hA q m h).hom.hom
        (((TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomologyπ.{_, _, u}
          ((pullback p.hom).obj L) m).hom α) ≠ 0 := by
  rw [livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_homotopyRel hp hbA hA, not_iff_not]
  exact (TopCat.twistedHomologyPreimageFiberIso L e hb hε hε₀ hp hbA hA q m
    h).toLinearEquiv.map_eq_zero_iff.symm

end LocalCoefficientSystem

end TauCeti
