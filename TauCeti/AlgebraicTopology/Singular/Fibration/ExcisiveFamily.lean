/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Excision
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Excisive.Family
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative
public import TauCeti.AlgebraicTopology.Singular.Fibration.TwistedExcisiveFamily
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# The preimages of subcomplexes under a Serre fibration form an excisive family

For a Serre fibration over a Hausdorff space, preimages of an arbitrary family of subcomplexes
of a relative CW complex form an excisive family. The constant local system comparison sends
each summand indexed by a small simplex to the corresponding twisted summand. Thus the twisted
excision theorem applies to ordinary chains with any module of coefficients. For projective
coefficients the resulting quasi-isomorphism is a chain homotopy equivalence.

## Main results

* `TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_iUnion`: the
  preimages of a family of subcomplexes under a Serre fibration form an excisive family.
* `TauCeti.TopCat.homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage_iUnion`:
  the same, as a chain homotopy equivalence, with projective coefficients.
* `TauCeti.TopCat.quasiIso_chainComplexMap_homOfLE_preimage_iUnion` and
  `TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplexPairToSubset_preimage_iUnion`: the
  same inside the singular simplicial set of `E`, and for relative chains.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 4, Section 6, excisive couples.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5, the multiplicative structure of the Serre spectral sequence.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.LocalCoefficientSystem

open Simplicial

/-- For constant coefficients, the small twisted chains include by a quasi-isomorphism exactly
when the ordinary small chains do. The comparison preserves the summand of each simplex. -/
lemma quasiIso_smallTwistedChainComplexι_constant_iff {k : Type v} [Ring k]
    {X : TopCat.{u}} (M : ModuleCat.{u} k) {ι : Type*} (U : ι → Set X) :
    QuasiIso (smallTwistedChainComplexι ((constantFunctor X).obj M) U) ↔
      QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι M) := by
  let L := (constantFunctor X).obj M
  let g := SSet.chainComplexMap (X.smallSingularSubcomplex U).ι M ≫
    (twistedChainComplexConstantIso X M).inv
  have summand (n : ℕ) (σ : (X.smallSingularSubcomplex U : SSet) _⦋n⦌) :
      SSet.ιChainComplex (X.smallSingularSubcomplex U) (R := M) σ ≫ g.f n =
        ιTwistedChainComplex L n σ.val := by
    -- The ordinary singular complex unfolds to the chains on the singular simplicial set.
    unfold g
    erw [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc]
    exact ι_twistedChainComplexConstantIso_inv_f X M n σ.val
  have hg (n : ℕ) : LinearMap.range (g.f n).hom ≤ smallTwistedChains L U n := by
    let quotient := ModuleCat.ofHom (smallTwistedChains L U n).mkQ
    have zero : g.f n ≫ quotient = 0 := by
      refine SSet.chainComplex_hom_ext fun σ ↦ ?_
      rw [← Category.assoc, summand, comp_zero]
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2
        (ιTwistedChainComplex_mem_smallTwistedChains L U σ.property x)
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 (ConcreteCategory.congr_hom zero x)
  have iso : IsIso (smallTwistedChainComplexLift g hg) := by
    refine isIso_smallTwistedChainComplexLift g hg (fun n ↦ ?_) fun n ↦ ?_
    · unfold g
      erw [HomologicalComplex.comp_f]
      refine @mono_comp _ _ _ _ _ _ inferInstance _ ?_
      exact inferInstanceAs (Mono ((HomologicalComplex.eval _ _ n).map
        (twistedChainComplexConstantIso X M).inv))
    · simpa only [Submodule.comap_id] using smallTwistedChains_le_comap L U LinearMap.id
        (LinearMap.range (g.f n).hom) fun σ hσ x ↦ by
          rw [← summand n ⟨σ, hσ⟩]
          exact ⟨_, rfl⟩
  rw [← quasiIso_iff_comp_left (smallTwistedChainComplexLift g hg),
    smallTwistedChainComplexLift_ι]
  exact quasiIso_iff_comp_right _ (twistedChainComplexConstantIso X M).inv

end TauCeti.LocalCoefficientSystem

namespace TauCeti.TopCat

open Topology Topology.RelCWComplex

open LocalCoefficientSystem

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {C D : Set B} [RelCWComplex C D]

variable [T2Space B]

/-- **The preimages of subcomplexes form an excisive family.**
Let `B` be a Hausdorff space,
`p : E ⟶ B` a Serre fibration and `A` a family of subcomplexes of a relative CW
complex `C ⊆ B`, for
instance finitely many
subcomplexes `A₁, …, Aₘ`. In the part `⋃ᵢ p⁻¹(Aᵢ)` of `E` over their union, the chains of the
singular simplices lying in some `p⁻¹(Aᵢ)` include into all singular chains by a quasi-isomorphism
`∑ᵢ C(p⁻¹(Aᵢ)) ⟶ C(p⁻¹(⋃ᵢ Aᵢ))`, with coefficients in any module `R`. -/
theorem quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_iUnion
    (hp : serreFibrations p) {ι : Type*} (A : ι → Subcomplex C) {k : Type v} [Ring k]
    (R : ModuleCat.{u} k) :
    QuasiIso (SSet.chainComplexMap
      ((_root_.TopCat.of ↥(⋃ i, p ⁻¹' (A i : Set B))).smallSingularSubcomplex
        fun i ↦ Subtype.val ⁻¹' (p ⁻¹' A i)).ι R) :=
  (quasiIso_smallTwistedChainComplexι_constant_iff R _).1
    (quasiIso_smallTwistedChainComplexι_preimage_iUnion hp A _)

/-- **Singular simplices over a family of subcomplexes, in the total space.**
Let `B` be a Hausdorff space,
`p : E ⟶ B` a Serre fibration and `A` a family of subcomplexes of a relative CW
complex `C ⊆ B`. Among the
singular simplices of `E`, those lying in some `p⁻¹(Aᵢ)` include into those lying in `⋃ᵢ p⁻¹(Aᵢ)`
by a quasi-isomorphism on chains, with coefficients in any module `R`. -/
theorem quasiIso_chainComplexMap_homOfLE_preimage_iUnion (hp : serreFibrations p) {ι : Type*}
    (A : ι → Subcomplex C) {k : Type v} [Ring k] (R : ModuleCat.{u} k) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (E.smallSingularSubcomplex_le_range (fun i ↦ p ⁻¹' (A i : Set B))
        (Set.subset_iUnion _))) R) :=
  (_root_.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_iff_homOfLE R _ _ _).1
    (quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_iUnion hp A R)

/-- **The excisive family of preimages of subcomplexes, with projective coefficients.** Under the
hypotheses of
`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_iUnion`, with
coefficients in a projective module `R`, the chains of the singular simplices of `⋃ᵢ p⁻¹(Aᵢ)` lying
in some `p⁻¹(Aᵢ)` include into the singular chains of `⋃ᵢ p⁻¹(Aᵢ)` by a chain homotopy
equivalence. -/
theorem homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage_iUnion
    (hp : serreFibrations p) {ι : Type*} (A : ι → Subcomplex C) {k : Type v} [Ring k]
    (R : ModuleCat.{u} k) [Projective R] :
    HomologicalComplex.homotopyEquivalences _ _ (SSet.chainComplexMap
      ((_root_.TopCat.of ↥(⋃ i, p ⁻¹' (A i : Set B))).smallSingularSubcomplex
        fun i ↦ Subtype.val ⁻¹' (p ⁻¹' A i)).ι R) :=
  have := quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_iUnion hp A R
  (ChainComplex.quasiIso_iff_of_projective _).1 this

/-- **The relative chains of the preimages of a family of subcomplexes.**
Let `B` be a Hausdorff space,
`p : E ⟶ B` a Serre fibration and `A` a family of subcomplexes of a relative CW
complex `C ⊆ B`.
The map from the chains of `E` relative to the singular simplices lying in some `p⁻¹(Aᵢ)` to the
relative chains of `(E, ⋃ᵢ p⁻¹(Aᵢ))` is a quasi-isomorphism, with coefficients in any module
`R`. -/
theorem quasiIso_chainComplexMap_smallSingularSubcomplexPairToSubset_preimage_iUnion
    (hp : serreFibrations p) {ι : Type*} (A : ι → Subcomplex C) {k : Type v} [Ring k]
    (R : ModuleCat.{u} k) :
    QuasiIso (SSetPair.chainComplexMap
      (E.smallSingularSubcomplexPairToSubset (fun i ↦ p ⁻¹' (A i : Set B))
        (Set.subset_iUnion _)) R) :=
  _root_.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplexPairToSubset_of_quasiIso R _ _ _
    ((_root_.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplexToSubset_iff_homOfLE R _ _ _).2
      (quasiIso_chainComplexMap_homOfLE_preimage_iUnion hp A R))

end TauCeti.TopCat
