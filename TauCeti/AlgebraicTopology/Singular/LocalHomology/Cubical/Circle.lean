/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.AddCircle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Topology.Circle.AddCircle

/-!
# Fundamental chains of the circle and of the interval

The cubical–simplicial comparison carries the class of the circuit `t ↦ [t p]` of the circle
`ℝ / pℤ` (`AddCircle.circuitGenLoop`) to minus the circuit class `AddCircle.fundamentalClass p`, so
for `p > 0` it is a fundamental class of the circle
(`AddCircle.isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`):
the circuit is a fundamental cycle of the circle. Relative to the complement of any set `S`, every
class it represents generates the local homology at every point of `S`
(`AddCircle.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_circuitGenLoop`).

The `1`-cube `y ↦ y 0` of the unit interval, whose cubical boundary is `[0] - [1]`, is a
fundamental chain of `[0, 1]` relative to its endpoints: every class of `H₁([0, 1], {0, 1}; ℤ)` it
represents generates the local homology `H₁([0, 1], [0, 1] ∖ {t}; ℤ)` at every interior point `t`
(`TauCeti.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique`). The proof
closes the interval up into the circle `ℝ / ℤ`. The quotient map is an open embedding on
`(0, 1)` (`unitInterval.isOpenEmbedding_coe_addCircle_Ioo`), so it identifies the local homology of
the interval at `t` with that of the circle at `[t]`, and it carries the interval to the circuit,
whose local classes generate.

## Main results

* `AddCircle.isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`:
  for `p > 0` the cubical circuit is a fundamental class of the circle.
* `AddCircle.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_circuitGenLoop`: a
  relative class represented by the circuit generates the local homology at the points of `S`.
* `TauCeti.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique`: the interval
  is a fundamental chain of `[0, 1]` relative to its endpoints.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 (fundamental
  chains of manifolds with corners).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology TopPair TauCeti unitInterval HomologicalComplex
open scoped Topology.Homotopy

namespace AddCircle

variable (p : ℝ)

/-- **The circuit is a fundamental cycle of the circle.** For `p > 0`, the class of the cubical
circuit `t ↦ [t p]`, read in singular homology, is a fundamental class of `AddCircle p`. -/
theorem isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop
    [Fact (0 < p)] :
    IsFundamentalClass ((singularCubicalHomologyIso ℤ (TopCat.of (AddCircle p)) 1).inv
      (GenLoop.cubicalHurewicz ℤ (circuitGenLoop p))) := by
  rw [singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop]
  exact isFundamentalClass_neg_iff.2 (isFundamentalClass_fundamentalClass p)

variable {p}

/-- **The circuit is a fundamental chain of the circle relative to the complement of any set.**
For `p > 0` and a set `S` of `AddCircle p`, every class of `H₁(S¹, S¹ ∖ S; ℤ)` represented by the
circuit `t ↦ [t p]` generates the local homology `H₁(S¹, S¹ ∖ {x}; ℤ)` at every point `x` of `S`:
it is the image of a fundamental class of the circle. -/
theorem span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_circuitGenLoop
    [Fact (0 < p)] {S : Set (AddCircle p)}
    {μ : ((ofSubset (X := TopCat.of (AddCircle p)) Sᶜ).cubicalChainComplex ℤ).homology 1}
    (hμ : (ofSubset (X := TopCat.of (AddCircle p)) Sᶜ).IsCubicalRepresentative ℤ
      (NormalizedCubicalChain.ofCube (AddCircle p) ℤ
        (circuitGenLoop p : SingularCube (AddCircle p) 1)) μ)
    {x : AddCircle p} (hx : x ∈ S) :
    (ℤ ∙ localHomologyRestriction (ModuleCat.of ℤ ℤ) (singleton_subset_iff.2 hx) 1
      ((TopPair.singularCubicalHomologyIso ℤ _ 1).inv.hom μ)) = ⊤ := by
  -- The circuit is a cycle of the circle, so `μ` is the image of its absolute class.
  have hz := homologyMap_homologyπ_eq_of_isCubicalRepresentative ℤ _
    (GenLoop.cubicalCycle ℤ (circuitGenLoop p)) hμ ⟨0, by
      rw [map_zero, eq_comm]
      exact sub_eq_zero.2 (GenLoop.iCycles_cubicalCycle ℤ _)⟩
  convert (isFundamentalClass_iff _).1
    (isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop p) x using 3
  rw [← hz]
  -- `hz` applies `homologyπ` through `ModuleCat.Hom.hom`, while
  -- `GenLoop.homologyπ_eq_cubicalHurewicz` applies it through the `ConcreteCategory` coercion, at
  -- the space `(ofSubset Sᶜ).fst`, which is `TopCat.of (AddCircle p)` only by unfolding
  -- `TopPair.ofSubset`.
  erw [GenLoop.homologyπ_eq_cubicalHurewicz ℤ _ (GenLoop.iCycles_cubicalCycle ℤ _)]
  exact (congrArg _ (ConcreteCategory.congr_hom
    (TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv ℤ
      (ofSubset (X := TopCat.of (AddCircle p)) Sᶜ) 1) _)).trans
    (singularHomologyToLocalHomology_eq_localHomologyRestriction _ hx _).symm

end AddCircle

namespace TauCeti

/-- **The interval is a fundamental chain of `[0, 1]` relative to its endpoints.** Every class
of `H₁([0, 1], {0, 1}; ℤ)` represented by the `1`-cube `y ↦ y 0` of the unit interval generates the
local homology `H₁([0, 1], [0, 1] ∖ {t}; ℤ)` at every point `t` of `(0, 1)`. Here `{0, 1}` is the
complement of `(0, 1)`. -/
theorem span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique
    {μ : ((ofSubset (X := TopCat.of I)
      (range (Subtype.val : Ioo (0 : I) 1 → I))ᶜ).cubicalChainComplex ℤ).homology 1}
    (hμ : (ofSubset (X := TopCat.of I)
      (range (Subtype.val : Ioo (0 : I) 1 → I))ᶜ).IsCubicalRepresentative ℤ
        (NormalizedCubicalChain.ofCube I ℤ (Homeomorph.funUnique (Fin 1) I).toContinuousMap) μ)
    (t : Ioo (0 : I) 1) :
    (ℤ ∙ localHomologyRestriction (ModuleCat.of ℤ ℤ) (singleton_subset_iff.2 (mem_range_self t)) 1
      ((TopPair.singularCubicalHomologyIso ℤ _ 1).inv.hom μ)) = ⊤ := by
  let q : C(I, AddCircle (1 : ℝ)) := ⟨fun s ↦ ((s : ℝ) : AddCircle (1 : ℝ)), by fun_prop⟩
  let j : Ioo (0 : I) 1 → I := Subtype.val
  have hj : IsOpenEmbedding j := isOpen_Ioo.isOpenEmbedding_subtypeVal
  have h : q ⁻¹' {q (j t)} ⊆ {j t} := fun s hs ↦ eq_of_coe_addCircle_eq_of_mem_Ioo t.prop hs
  -- The quotient map identifies the local homology of the interval at `t` with that of the circle
  -- at `[t]`.
  have hiso := isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp (ModuleCat.of ℤ ℤ)
    (j := ⟨j, hj.continuous⟩) hj q isOpenEmbedding_coe_addCircle_Ioo t h 1
  rw [← ModuleCat.span_singleton_apply_eq_top_iff (localHomologyMap (ModuleCat.of ℤ ℤ) q h 1),
    ← ModuleCat.comp_apply, localHomologyRestriction_comp_localHomologyMap, localHomologyMap_def,
    ← ModuleCat.comp_apply, ← singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply]
  have hq : MapsTo (TopCat.ofHom (X := TopCat.of I) (Y := TopCat.of (AddCircle (1 : ℝ))) q)
      (range j)ᶜ {q (j t)}ᶜ := fun s hs hst ↦ hs ⟨t, (h hst).symm⟩
  -- The quotient map carries the interval to the circuit, so the image of `μ` in the local pair of
  -- the circle at `[t]` is represented by the circuit.
  have hc : q.comp (Homeomorph.funUnique (Fin 1) I).toContinuousMap =
      (AddCircle.circuitGenLoop 1 : SingularCube (AddCircle (1 : ℝ)) 1) := by
    ext y
    refine Eq.trans ?_ (AddCircle.circuitGenLoop_apply 1 y).symm
    simp [q]
  have hμq : (ofSubset (X := TopCat.of (AddCircle (1 : ℝ))) {q (j t)}ᶜ).IsCubicalRepresentative ℤ
      (NormalizedCubicalChain.ofCube (AddCircle (1 : ℝ)) ℤ
        (AddCircle.circuitGenLoop 1 : SingularCube (AddCircle (1 : ℝ)) 1))
      ((homologyMap (cubicalChainComplexMap ℤ (ofSubsetMap (TopCat.ofHom q) hq)) 1).hom μ) := by
    have h' := hμ.map (ofSubsetMap (TopCat.ofHom q) hq)
    rw [ofSubsetMap_fst] at h'
    rw [← hc, ← NormalizedCubicalChain.map_ofCube]
    exact h'
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  simpa using
    AddCircle.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_circuitGenLoop hμq
      (mem_singleton (q (j t)))

end TauCeti
