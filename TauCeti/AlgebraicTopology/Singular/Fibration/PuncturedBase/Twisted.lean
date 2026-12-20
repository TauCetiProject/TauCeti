/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.PuncturedBase
public import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton.Twisted
public import TauCeti.AlgebraicTopology.Singular.Twisted.LivesOver.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple

/-!
# Local homology along a fibre over a base punctured onto a subspace, with local coefficients

Let `p : E ⟶ B` be a map, `b` a point of `B` with fibre `F = p⁻¹(b)`, and `A ⊆ B` a subspace
missing `b`, such that the pair `(E ∖ F, p⁻¹(A))` is acyclic with all local coefficients. This file
proves the results of `TauCeti.AlgebraicTopology.Singular.Fibration.PuncturedBase` with
coefficients in an arbitrary local coefficient system `K` on `E`: the quotient map of the triple
`(E, E ∖ F, p⁻¹(A))` is an isomorphism

`Hₖ(E, p⁻¹(A); K) ≅ Hₖ(E, E ∖ F; K)`

(`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber`), so a class lives over the
fundamental class at `b` exactly when it does not come from the part of `E` over `A`
(`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range_of_isZero`). For a
system `p*L` pulled back from the base and a chart of dimension `r` at `b`, the local homology along
`F` is the shifted homology of the fibre, so `Hₘ(E, p⁻¹(A); p*L) ≅ H_q(F; L_b)` for `m = q + r`
(`TauCeti.TopCat.twistedHomologyPreimageFiberIso`).

This is the form needed over a base which is not orientable. The acyclicity holds when `p` is a
Serre fibration and `B ∖ {b}` deforms into `A` relative to `A`
(`TauCeti.TopCat.isZero_twistedHomology_complFiber_of_homotopyRel`), as for the sublevel set just
below a nondegenerate strict maximum. The lower skeleton of a CW structure with a single top cell
is treated in `TauCeti.AlgebraicTopology.Singular.Fibration.TopCell.Twisted`.

## Main definitions

* `TauCeti.TopCat.twistedHomologyPreimageFiberIso`: for a system pulled back from the base and a
  chart of dimension `r` at `b`, `Hₘ(E, p⁻¹(A); p*L) ≅ H_q(p⁻¹(b); L_b)` for `m = q + r`.

## Main results

* `TauCeti.TopCat.isZero_twistedHomology_complFiber_of_homotopyRel`: over a base punctured onto
  `A`, the pair `(E ∖ p⁻¹(b), p⁻¹(A))` of a Serre fibration is acyclic with all local coefficients.
* `TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber`: if that pair is acyclic with all
  local coefficients, then `Hₖ(E, p⁻¹(A); K) ≅ Hₖ(E, E ∖ p⁻¹(b); K)`.
* `TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_isZero`,
  `TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range_of_isZero`: and then a
  class lives over the fundamental class at `b` exactly when it does not come from the part over
  `A`; the `_of_homotopyRel` forms specialize these to a base punctured onto `A`.
* `livesOverFundamentalClass_iff_twistedHomologyPreimageFiberIso_hom_ne_zero`, in the namespace
  `TauCeti.LocalCoefficientSystem`: and, for a pulled-back system, exactly when its image in the
  shifted homology of the fibre is nonzero.
* `livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero_of_isZero` and
  `livesOverFundamentalClassRel_iff_twistedHomologyPreimageFiberIso_hom_ne_zero`, in the namespace
  `TauCeti.LocalCoefficientSystem`: the same two criteria for a base with boundary, for the classes
  of `Hₖ(E, E ∖ p⁻¹(U); K)` living over the fundamental class relative to an interior `U` whose
  complement lies in `A` (`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClassRel`).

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
  (hp : serreFibrations p) (hbA : b ∉ A)
  (hA : ∃ (g : C(({b}ᶜ : Set B), ({b}ᶜ : Set B)))
    (_ : (ContinuousMap.id _).HomotopyRel g (Subtype.val ⁻¹' A)), ∀ x, (g x : B) ∈ A)
  {R : Type*} [Ring R]

include hp hbA hA in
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

/-- **If the part of `E` off the fibre is acyclic modulo the part over `A` with all local
coefficients, the homology relative to the part over `A` is the local homology along the fibre.**
Let `p : E ⟶ B` be a map and `A ⊆ B` a subspace missing `b`, such that
`Hₘ(E ∖ p⁻¹(b), p⁻¹(A); K') = 0` for every `m` and every local coefficient system `K'`. Then the
quotient map `Hₖ(E, p⁻¹(A); K) ⟶ Hₖ(E, E ∖ p⁻¹(b); K)` of the triple `(E, E ∖ p⁻¹(b), p⁻¹(A))` is
an isomorphism in every degree, for every local coefficient system `K` on `E`. -/
theorem isIso_twistedHomologyTotalToOuter_complFiber
    (hz : ∀ m (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
      (preimage_subset_compl_fiber (p := p) hbA)).fst),
      IsZero ((TopPair.ofInclusion (X := E)
        (preimage_subset_compl_fiber (p := p) hbA)).twistedHomology.{_, _, u} K m))
    (K : LocalCoefficientSystem.{_, u, u} R E) (k : ℕ) :
    IsIso ((TopTriple.ofSubset (X := E)
      (preimage_subset_compl_fiber (p := p) hbA)).twistedHomologyTotalToOuter.{_, _, u} K k) :=
  TopTriple.isIso_twistedHomologyTotalToOuter_of_isZero
    (TopTriple.ofSubset (X := E) (preimage_subset_compl_fiber (p := p) hbA)) K k (hz k _)
    fun m _ ↦ hz m _

end TopCat

namespace LocalCoefficientSystem

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {b : B} {A : Set B}
  (hp : TopCat.serreFibrations p) (hbA : b ∉ A)
  (hA : ∃ (g : C(({b}ᶜ : Set B), ({b}ᶜ : Set B)))
    (_ : (ContinuousMap.id _).HomotopyRel g (Subtype.val ⁻¹' A)), ∀ x, (g x : B) ∈ A)
  {R : Type*} [Ring R]

section IsZero

variable (hz : ∀ m (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
    (TopCat.preimage_subset_compl_fiber (p := p) hbA)).fst),
    IsZero ((TopPair.ofInclusion (X := E)
      (TopCat.preimage_subset_compl_fiber (p := p) hbA)).twistedHomology.{_, _, u} K m))
include hz

/-- **Living over the fundamental class through an acyclic pair off the fibre, with local
coefficients**: the nonvanishing criterion corresponding to Lemma 2.9 of
Barraud–Damian–Humilière–Oancea over a base which need not be orientable. Let `p : E ⟶ B` be a map
and `A ⊆ B` a subspace missing `b`, such that `(E ∖ p⁻¹(b), p⁻¹(A))` is acyclic with all local
coefficients. For a local coefficient system `K` on `E`, a class `α ∈ Hₖ(E; K)` lives over the
fundamental class at `b` exactly when its image in `Hₖ(E, p⁻¹(A); K)` is nonzero. -/
theorem livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_isZero
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p b α ↔
      ((TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomologyπ.{_, _, u} K k).hom α ≠ 0 := by
  let T := TopTriple.ofSubset (X := E) (TopCat.preimage_subset_compl_fiber (p := p) hbA)
  have := TopCat.isIso_twistedHomologyTotalToOuter_complFiber hbA hz K k
  -- The localization at the fibre factors through the quotient by the part over `A`.
  have h : (TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomologyπ.{_, _, u} K k ≫
      T.twistedHomologyTotalToOuter.{_, _, u} K k = K.fiberLocalization p b k :=
    T.twistedHomologyπ_comp_totalToOuter K k
  rw [livesOverFundamentalClass_iff, ← h, not_iff_not]
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance).eq_iff'
    (map_zero (T.twistedHomologyTotalToOuter.{_, _, u} K k).hom)

/-- **Living over the fundamental class and the part over a subspace, with local coefficients**:
the form of Proposition 2.6 of Barraud–Damian–Humilière–Oancea for an acyclic pair off the fibre,
over a base which need not be orientable. Let `p : E ⟶ B` be a map and `A ⊆ B` a subspace missing
`b`, such that `(E ∖ p⁻¹(b), p⁻¹(A))` is acyclic with all local coefficients. For a local
coefficient system `K` on `E`, a class `α ∈ Hₖ(E; K)` lives over the fundamental class at `b`
exactly when it does not come from the homology of the part of `E` over `A`, with coefficients in
the restriction of `K`. -/
theorem livesOverFundamentalClass_iff_notMem_range_of_isZero
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p b α ↔
      α ∉ LinearMap.range (twistedHomologyMap.{_, _, u}
        (TopPair.ofSubset (X := E) (p ⁻¹' A)).map K k).hom := by
  -- By exactness of the sequence of the pair, the image is the kernel of the map to the quotient.
  rw [livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_isZero hbA hz, not_iff_not,
    ((TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomology_exact_space K k).moduleCat_range_eq_ker]
  exact LinearMap.mem_ker.symm

/-- **Living over the fundamental class of a base with boundary through an acyclic pair off the
fibre, with local coefficients**: the nonvanishing criterion corresponding to Lemma 2.9 of
Barraud–Damian–Humilière–Oancea for a base with boundary which need not be orientable. Let
`p : E ⟶ B` be a map and `A ⊆ B` a subspace missing `b`, such that `(E ∖ p⁻¹(b), p⁻¹(A))` is acyclic
with all local coefficients, and let `U ∋ b` be a subset of the base whose complement lies in `A`,
such as the interior of a base with boundary. For a local coefficient system `K` on `E`, a class
`α ∈ Hₖ(E, E ∖ p⁻¹(U); K)` lives over the fundamental class at `b` relative to `U` exactly when its
image under the quotient map `Hₖ(E, E ∖ p⁻¹(U); K) ⟶ Hₖ(E, p⁻¹(A); K)` is nonzero. -/
theorem livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero_of_isZero
    (K : LocalCoefficientSystem.{_, u, u} R E) {U : Set B} (hb : b ∈ U)
    (hUA : (p ⁻¹' U)ᶜ ⊆ p ⁻¹' A) {k : ℕ} (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K.LivesOverFundamentalClassRel p hb α ↔
      ((TopTriple.ofSubset (X := E) hUA).twistedHomologyTotalToOuter.{_, _, u} K k).hom α ≠ 0 := by
  have := TopCat.isIso_twistedHomologyTotalToOuter_complFiber hbA hz K k
  -- The restriction to the fibre factors through the quotient by the part over `A`, and the
  -- second factor is an isomorphism.
  have h : (TopTriple.ofSubset (X := E) hUA).twistedHomologyTotalToOuter.{_, _, u} K k ≫
      (TopTriple.ofSubset (X := E)
        (TopCat.preimage_subset_compl_fiber (p := p) hbA)).twistedHomologyTotalToOuter.{_, _, u}
        K k =
      K.twistedHomologyComplRestriction (preimage_mono (singleton_subset_iff.2 hb)) k := by
    rw [TopTriple.twistedHomologyTotalToOuter_ofSubset_comp,
      twistedHomologyComplRestriction_eq_twistedHomologyTotalToOuter]
  rw [livesOverFundamentalClassRel_iff, ← h, not_iff_not]
  -- The total pair of the second triple is the outer pair of the first only up to unfolding, so
  -- the composite is evaluated by unification rather than by `ModuleCat.comp_apply`.
  exact ((ModuleCat.mono_iff_injective _).1 inferInstance).eq_iff' (map_zero
    ((TopTriple.ofSubset (X := E)
      (TopCat.preimage_subset_compl_fiber (p := p) hbA)).twistedHomologyTotalToOuter.{_, _, u}
      K k).hom)

end IsZero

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
      ((TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomologyπ.{_, _, u} K k).hom α ≠ 0 :=
  livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_isZero hbA
    (TopCat.isZero_twistedHomology_complFiber_of_homotopyRel hp hbA hA) K α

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
        (TopPair.ofSubset (X := E) (p ⁻¹' A)).map K k).hom :=
  livesOverFundamentalClass_iff_notMem_range_of_isZero hbA
    (TopCat.isZero_twistedHomology_complFiber_of_homotopyRel hp hbA hA) K α

end LocalCoefficientSystem

/-! ### The quotient by the part over the subspace as the shifted homology of the fibre -/

namespace TopCat

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E B : _root_.TopCat.{u}} [T1Space B] {p : E ⟶ B} {b : B} {A : Set B} {R : Type*} [Ring R]
  (L : LocalCoefficientSystem.{_, u, u} R B) (e : OpenPartialHomeomorph B V) (hb : b ∈ e.source)
  {ε : ℝ} (hε : ball (e b) ε ⊆ e.target) (hε₀ : 0 < ε) (hp : serreFibrations p) (hbA : b ∉ A)
  (hz : ∀ m (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
    (preimage_subset_compl_fiber (p := p) hbA)).fst),
    IsZero ((TopPair.ofInclusion (X := E)
      (preimage_subset_compl_fiber (p := p) hbA)).twistedHomology.{_, _, u} K m))

/-- **If the part of `E` off the fibre is acyclic modulo the part over `A`, the quotient by the
part over `A` is the shifted homology of the fibre, with local coefficients**: the form with local
coefficients of Lemma 2.9 of Barraud–Damian–Humilière–Oancea. Let `p : E ⟶ B` be a Serre
fibration over a `T₁` space, `A ⊆ B` a subspace missing `b` such that `(E ∖ p⁻¹(b), p⁻¹(A))` is
acyclic with all local coefficients, `b` in the source of an open partial homeomorphism
`e : B → V` to a real normed space of finite dimension `r`, and `L` a local coefficient system on
`B`. Then `Hₘ(E, p⁻¹(A); p*L) ≅ H_q(p⁻¹(b); L_b)` for `m = q + r`, where `L_b` is the fibre of `L`
over `b`.

It is the quotient map of the triple `(E, E ∖ p⁻¹(b), p⁻¹(A))`
(`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber`) followed by
`TauCeti.TopCat.twistedHomologyComplFiberIso`. For `L` the orientation system of a manifold base,
the composite `Hₘ(E; p*L) ⟶ H_q(p⁻¹(b); L_b)` with the quotient map is the twisted shriek map of
the inclusion of `b`. The acyclicity holds over a base punctured onto `A`
(`TauCeti.TopCat.isZero_twistedHomology_complFiber_of_homotopyRel`), and for the lower skeleton
of a CW complex with a single top cell
(`TauCeti.TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT`). -/
def twistedHomologyPreimageFiberIso (q m : ℕ) (h : q + finrank ℝ V = m) :
    (TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomology.{_, _, u}
        ((LocalCoefficientSystem.pullback p.hom).obj L) m ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (L.obj (FundamentalGroupoid.mk b))).obj (_root_.TopCat.of (p ⁻¹' {b})) :=
  -- The isomorphism instance is passed explicitly: instance search does not find it for this
  -- target, even as a local instance.
  @asIso _ _ _ _ _ (isIso_twistedHomologyTotalToOuter_complFiber hbA hz
    ((LocalCoefficientSystem.pullback p.hom).obj L) m) ≪≫
    twistedHomologyComplFiberIso L e hb hε hε₀ hp q m h

/-- `TauCeti.TopCat.twistedHomologyPreimageFiberIso` is the quotient map of the triple
`(E, E ∖ p⁻¹(b), p⁻¹(A))` followed by `TauCeti.TopCat.twistedHomologyComplFiberIso`. -/
lemma twistedHomologyPreimageFiberIso_hom (q m : ℕ) (h : q + finrank ℝ V = m) :
    (twistedHomologyPreimageFiberIso L e hb hε hε₀ hp hbA hz q m h).hom =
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
  (hz : ∀ m (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
    (TopCat.preimage_subset_compl_fiber (p := p) hbA)).fst),
    IsZero ((TopPair.ofInclusion (X := E)
      (TopCat.preimage_subset_compl_fiber (p := p) hbA)).twistedHomology.{_, _, u} K m))

/-- **Living over the fundamental class through the twisted shriek map**: the form with local
coefficients of Lemma 2.9 of Barraud–Damian–Humilière–Oancea. Let `p : E ⟶ B` be a Serre fibration
over a `T₁` space, `A ⊆ B` a subspace missing `b` such that `(E ∖ p⁻¹(b), p⁻¹(A))` is acyclic with
all local coefficients, `b` in the source of a chart `e` of dimension `r`, and `L` a local system
on `B`. A class `α ∈ H_{q+r}(E; p*L)` lives over the fundamental class at `b` exactly when its
image under `H_{q+r}(E; p*L) ⟶ H_{q+r}(E, p⁻¹(A); p*L) ≅ H_q(p⁻¹(b); L_b)` is nonzero. -/
theorem livesOverFundamentalClass_iff_twistedHomologyPreimageFiberIso_hom_ne_zero {q m : ℕ}
    (h : q + finrank ℝ V = m) (α : ((pullback p.hom).obj L).twistedHomology m) :
    ((pullback p.hom).obj L).LivesOverFundamentalClass p b α ↔
      (TopCat.twistedHomologyPreimageFiberIso L e hb hε hε₀ hp hbA hz q m h).hom.hom
        (((TopPair.ofSubset (X := E) (p ⁻¹' A)).twistedHomologyπ.{_, _, u}
          ((pullback p.hom).obj L) m).hom α) ≠ 0 := by
  rw [livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_isZero hbA hz, not_iff_not]
  exact (TopCat.twistedHomologyPreimageFiberIso L e hb hε hε₀ hp hbA hz q m
    h).toLinearEquiv.map_eq_zero_iff.symm

/-- **Living over the fundamental class of a base with boundary through the twisted shriek map**:
the form with local coefficients of Lemma 2.9 of Barraud–Damian–Humilière–Oancea for a base with
boundary. Let `p : E ⟶ B` be a Serre fibration over a `T₁` space, `A ⊆ B` a subspace missing `b`
such that `(E ∖ p⁻¹(b), p⁻¹(A))` is acyclic with all local coefficients, `U ∋ b` a subset of the
base whose complement lies in `A`, `b` in the source of a chart `e` of dimension `r`, and `L` a
local system on `B`. A class `α ∈ H_{q+r}(E, E ∖ p⁻¹(U); p*L)` lives over the fundamental class at
`b` relative to `U` exactly when its image under
`H_{q+r}(E, E ∖ p⁻¹(U); p*L) ⟶ H_{q+r}(E, p⁻¹(A); p*L) ≅ H_q(p⁻¹(b); L_b)` is nonzero. For `L` the
orientation system of the base this is the twisted shriek map of the inclusion of `b`. -/
theorem livesOverFundamentalClassRel_iff_twistedHomologyPreimageFiberIso_hom_ne_zero {q m : ℕ}
    (h : q + finrank ℝ V = m) {U : Set B} (hbU : b ∈ U) (hUA : (p ⁻¹' U)ᶜ ⊆ p ⁻¹' A)
    (α : ((pullback p.hom).obj L).twistedLocalHomology (p ⁻¹' U) m) :
    ((pullback p.hom).obj L).LivesOverFundamentalClassRel p hbU α ↔
      (TopCat.twistedHomologyPreimageFiberIso L e hb hε hε₀ hp hbA hz q m h).hom.hom
        (((TopTriple.ofSubset (X := E) hUA).twistedHomologyTotalToOuter.{_, _, u}
          ((pullback p.hom).obj L) m).hom α) ≠ 0 := by
  rw [livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero_of_isZero hbA hz _ hbU
    hUA, not_iff_not]
  exact (TopCat.twistedHomologyPreimageFiberIso L e hb hε hε₀ hp hbA hz q m
    h).toLinearEquiv.map_eq_zero_iff.symm

end LocalCoefficientSystem

end TauCeti
