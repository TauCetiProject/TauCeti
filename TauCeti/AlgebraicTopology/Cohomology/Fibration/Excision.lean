/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Singular.Fibration.Excision

/-!
# Relative cup products of preimages of subcomplexes under a Serre fibration

Let `p : E ⟶ B` be a Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW complex
`C ⊆ B`. The preimages `p⁻¹(A₁)` and `p⁻¹(A₂)` are in general not open in their union, so the
small-chain theorem does not apply to them. They still form an excisive couple: the chains
`C(p⁻¹(A₁)) + C(p⁻¹(A₂))` of the singular simplices lying in one of them include into the singular
chains of `p⁻¹(A₁ ∪ A₂)` by a chain homotopy equivalence, with projective chain coefficients
(`TauCeti.TopCat.homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup`).
Applying `Hom(-, M)`, restricting the cochains of `E` relative to `p⁻¹(A₁ ∪ A₂)` to the cochains
of `E` relative to the singular simplices lying in `p⁻¹(A₁)` or in `p⁻¹(A₂)` is a
quasi-isomorphism
(`TauCeti.TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion_preimage_sup`).

This is the hypothesis of the relative cup product `TopCat.singularRelativeCup`, which therefore
gives the products

`Hⁱ(E, p⁻¹(A₁)) × Hʲ(E, p⁻¹(A₂)) ⟶ Hⁿ(E, p⁻¹(A₁) ∪ p⁻¹(A₂))`, `i + j = n`,

for every pairing of coefficients, with projective chain coefficients in the target, such as the
ground ring. The products of a Serre spectral sequence are built from relative products of this
kind on the preimages of subcomplexes of the base. Two consequences on absolute cohomology:

* the cup product of a class of `Hⁱ(E)` vanishing on `p⁻¹(A₁)` and a class of `Hʲ(E)` vanishing on
  `p⁻¹(A₂)` vanishes on `p⁻¹(A₁) ∪ p⁻¹(A₂)`, being the image of a class of
  `Hⁿ(E, p⁻¹(A₁) ∪ p⁻¹(A₂))`
  (`TauCeti.TopCat.singularCup_mem_range_singularCohomologyπ_preimage_sup`);
* if `A₁` and `A₂` cover `B`, such a cup product is `0`
  (`TauCeti.TopCat.singularCup_eq_zero_of_preimage_union_eq_univ`), the fibred form of the vanishing
  of cup products of classes restricting to `0` on the two sets of an open cover
  (`TopCat.singularCup_eq_zero_of_union_eq_univ`).

## Main results

* `TauCeti.TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion_preimage_sup`: the
  preimages of two subcomplexes under a Serre fibration are an excisive couple for cochains with
  projective chain coefficients.
* `TauCeti.TopCat.singularCup_mem_range_singularCohomologyπ_preimage_sup`: cup products of classes
  vanishing on the two preimages vanish on their union.
* `TauCeti.TopCat.singularCup_eq_zero_of_preimage_union_eq_univ`: they are zero when the two
  subcomplexes cover the base.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 4, Section 6, excisive couples,
  and Chapter 5, Section 6, the relative cup product of an excisive couple.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, relative cup products.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5, the multiplicative structure of the Serre spectral sequence.
-/

public section

open CategoryTheory MonoidalCategory Topology Topology.RelCWComplex

universe v u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- Transport of a chain homotopy equivalence of small chains along an equality of subspaces, from
the preimages of `U` and `V` in a subspace `W` equal to `U ∪ V` to their traces on `U ∪ V`. -/
private theorem homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_of_eq
    {X : _root_.TopCat.{u}} {U V W : Set X} (hW : W = U ∪ V) {A : Type v} [Ring A]
    (R : ModuleCat.{u} A)
    (h : HomologicalComplex.homotopyEquivalences _ _ (SSet.chainComplexMap
      ((_root_.TopCat.of W).smallSingularSubcomplex
        ![Subtype.val ⁻¹' U, Subtype.val ⁻¹' V]).ι R)) :
    HomologicalComplex.homotopyEquivalences _ _ (SSet.chainComplexMap
      ((_root_.TopCat.of ↥(U ∪ V)).smallSingularSubcomplex
        (fun i ↦ _root_.TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V)) ⁻¹' ![U, V] i)).ι R) := by
  subst hW
  have hfam : (fun i ↦ _root_.TopCat.ofHom (ContinuousMap.subtypeVal (U ∪ V)) ⁻¹' ![U, V] i) =
      ![Subtype.val ⁻¹' U, Subtype.val ⁻¹' V] := by
    funext i
    fin_cases i <;> rfl
  rw [hfam]
  exact h

/-- **Preimages of two subcomplexes under a Serre fibration are an excisive couple for cochains.**
Let `p : E ⟶ B` be a Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW complex
`C ⊆ B`. With coefficients in a projective module `R`, restricting the cochains of `E` relative to
`p⁻¹(A₁) ∪ p⁻¹(A₂)`, with values in any module `M`, to the cochains of `E` relative to its singular
simplices lying in `p⁻¹(A₁)` or in `p⁻¹(A₂)` is a quasi-isomorphism. This is the hypothesis of the
relative cup product `TopCat.singularRelativeCup` for the couple `p⁻¹(A₁)`, `p⁻¹(A₂)`. -/
theorem quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion_preimage_sup
    (hp : serreFibrations p) (A₁ A₂ : Subcomplex C) {A : Type v} [Ring A] (R : ModuleCat.{u} A)
    [Projective R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} A)] (M : ModuleCat.{u} A) :
    QuasiIso (SSetPair.cochainComplexMap (R := R) (k := k) (M := M)
      (_root_.TopCat.smallSingularSubcomplexPairToUnion (p ⁻¹' A₁) (p ⁻¹' A₂))) :=
  _root_.TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion_of_quasiIso R k M _ _
    (_root_.TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexToUnion_of_homotopyEquivalences
      R k M _ _ (homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_of_eq
        (by rw [Subcomplex.coe_sup, Set.preimage_union]) R
        (homotopyEquivalences_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup hp A₁ A₂ R)))

section Cup

variable {K : Type u} [CommRing K] (k : Type*) [CommRing k] [Linear k (ModuleCat.{u} K)]
  [MonoidalLinear k (ModuleCat.{u} K)] {R S T M N L : ModuleCat.{u} K} [Projective T]

/-- **Cup products of classes vanishing on the preimages of two subcomplexes.** Let `p : E ⟶ B` be a
Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW complex `C ⊆ B`. If `x ∈ Hⁱ(E)` comes
from `Hⁱ(E, p⁻¹(A₁))` and `y ∈ Hʲ(E)` comes from `Hʲ(E, p⁻¹(A₂))`, then their cup product, with
projective chain coefficients `T`, comes from `Hⁿ(E, p⁻¹(A₁) ∪ p⁻¹(A₂))`: it is the image of their
relative cup product `TopCat.singularRelativeCup`. -/
theorem singularCup_mem_range_singularCohomologyπ_preimage_sup (hp : serreFibrations p)
    (A₁ A₂ : Subcomplex C) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {i j n : ℕ} (h : i + j = n)
    {x : E.singularCohomology R k M i} {y : E.singularCohomology S k N j}
    (hx : x ∈ Set.range ((TopPair.ofSubset (p ⁻¹' A₁)).singularCohomologyπ R k M i))
    (hy : y ∈ Set.range ((TopPair.ofSubset (p ⁻¹' A₂)).singularCohomologyπ S k N j)) :
    E.singularCup k u μ i j n h x y ∈
      Set.range ((TopPair.ofSubset (p ⁻¹' A₁ ∪ p ⁻¹' A₂)).singularCohomologyπ T k L n) :=
  _root_.TopCat.singularCup_mem_range_singularCohomologyπ k u μ
    (quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion_preimage_sup hp A₁ A₂ T k L) h
    hx hy

/-- **Cup products of classes vanishing over a cover by two subcomplexes are zero.** Let
`p : E ⟶ B` be a Serre fibration and `A₁`, `A₂` subcomplexes of a relative CW complex `C ⊆ B`
which cover `B`. If `x ∈ Hⁱ(E)` restricts to `0` on `p⁻¹(A₁)` and `y ∈ Hʲ(E)` restricts to `0` on
`p⁻¹(A₂)`, then `x ⌣ y = 0`, with projective chain coefficients `T` in the product. -/
theorem singularCup_eq_zero_of_preimage_union_eq_univ (hp : serreFibrations p)
    {A₁ A₂ : Subcomplex C} (hA : (A₁ : Set B) ∪ A₂ = Set.univ) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    {i j n : ℕ} (h : i + j = n) {x : E.singularCohomology R k M i}
    {y : E.singularCohomology S k N j}
    (hx : _root_.TopCat.singularCohomologyMap
      (_root_.TopCat.ofHom ⟨((↑) : p ⁻¹' A₁ → E), continuous_subtypeVal⟩) i x = 0)
    (hy : _root_.TopCat.singularCohomologyMap
      (_root_.TopCat.ofHom ⟨((↑) : p ⁻¹' A₂ → E), continuous_subtypeVal⟩) j y = 0) :
    E.singularCup k u μ i j n h x y = 0 :=
  TopPair.eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ
    (by rw [← Set.preimage_union, hA, Set.preimage_univ])
    (singularCup_mem_range_singularCohomologyπ_preimage_sup k hp A₁ A₂ u μ h
      ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
        ((TopPair.ofSubset (p ⁻¹' A₁)).singularCohomology_exact_space R k M i) hx)
      ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).1
        ((TopPair.ofSubset (p ⁻¹' A₂)).singularCohomology_exact_space S k N j) hy))

end Cup

end TauCeti.TopCat
