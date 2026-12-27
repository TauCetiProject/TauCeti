/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Excision
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Excisive.Family
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excisive
import TauCeti.Topology.CWComplex.Classical.CompactSupport

/-!
# The preimages of subcomplexes under a Serre fibration form an excisive family

Let `B` be a Hausdorff space,
`p : E ⟶ B` a Serre fibration and `A₁, …, Aₘ` finitely many subcomplexes of a relative CW
complex `C ⊆ B`. For `m = 2`, the chains `C(p⁻¹(A₁)) + C(p⁻¹(A₂))` of the
singular simplices lying
in one of the two preimages include into the singular chains of `p⁻¹(A₁ ∪ A₂)` by a
quasi-isomorphism
(`TauCeti.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup`). This file
iterates the statement over the family: the inclusion

`C(p⁻¹(A₁)) + ⋯ + C(p⁻¹(Aₘ)) ⟶ C(p⁻¹(A₁) ∪ ⋯ ∪ p⁻¹(Aₘ))`

is a quasi-isomorphism, with coefficients in any module, and a chain homotopy equivalence with
projective coefficients. No subset has to be open. The iteration is possible because the
subcomplexes of `C` form a distributive lattice and taking preimages preserves intersections: the
simplices lying over `A₁` and over one of `A₂, …, Aₘ` are those lying over one of the subcomplexes
`A₁ ∩ A₂, …, A₁ ∩ Aₘ` (`TauCeti.SSet.quasiIso_chainComplexMap_homOfLE_finsetSup'`).

The statements hold for an arbitrary family of subcomplexes, because the image in `B` of a singular
simplex is compact. If it lies in the union of the family, it lies in the union of finitely many
members
(`TauCeti.exists_finset_subset_biUnion_subcomplex_of_isCompact`). The finite case suffices for the
products of a Serre spectral sequence, where the filtration of a product of two CW complexes by
skeleta is a finite union `⋃_{s + t = m} Xₛ × Yₜ` in each degree.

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

open CategoryTheory

universe v u

namespace TauCeti.TopCat

open Topology Topology.RelCWComplex

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {C D : Set B} [RelCWComplex C D]

variable (p C) in
/-- The singular simplices of `E` lying over a subcomplex of `C`, as a map of lattices preserving
intersections. -/
private noncomputable def simplicesOver :
    InfHom (Subcomplex C) (_root_.TopCat.toSSet.obj E).Subcomplex where
  toFun A := SSet.Subcomplex.range
    (_root_.TopCat.toSSet.map (_root_.TopCat.ofHom (ContinuousMap.subtypeVal (p ⁻¹' A))))
  map_inf' A₁ A₂ := by
    rw [Subcomplex.coe_inf, Set.preimage_inter]
    exact (_root_.TopCat.bicartSq_range_toSSet_subtypeVal (p ⁻¹' A₁) (p ⁻¹' A₂)).inf_eq.symm

private lemma simplicesOver_apply (A : Subcomplex C) :
    simplicesOver p C A = SSet.Subcomplex.range
      (_root_.TopCat.toSSet.map (_root_.TopCat.ofHom (ContinuousMap.subtypeVal (p ⁻¹' A)))) :=
  rfl

variable [T2Space B]

/-- The singular simplices lying over `A₁` or over `A₂` include into those lying over `A₁ ⊔ A₂` by a
quasi-isomorphism on chains: the preimages of `A₁` and `A₂` form an excisive couple. -/
private lemma exists_quasiIso_chainComplexMap_simplicesOver_sup (hp : serreFibrations p)
    {k : Type v} [Ring k] (R : ModuleCat.{u} k) (A₁ A₂ : Subcomplex C) :
    ∃ h : simplicesOver p C A₁ ⊔ simplicesOver p C A₂ ≤ simplicesOver p C (A₁ ⊔ A₂),
      QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) R) := by
  have hle : simplicesOver p C A₁ ⊔ simplicesOver p C A₂ ≤ simplicesOver p C (A₁ ⊔ A₂) :=
    sup_le (OrderHomClass.mono _ le_sup_left) (OrderHomClass.mono _ le_sup_right)
  rw [simplicesOver_apply, simplicesOver_apply, simplicesOver_apply,
    (_root_.TopCat.bicartSq_range_toSSet_subtypeVal (p ⁻¹' A₁) (p ⁻¹' A₂)).sup_eq] at hle ⊢
  refine ⟨hle, ?_⟩
  have hfam : (fun i ↦ (Subtype.val ⁻¹' ![p ⁻¹' (A₁ : Set B), p ⁻¹' A₂] i :
      Set ↥(p ⁻¹' (A₁ ⊔ A₂ : Subcomplex C)))) =
        ![Subtype.val ⁻¹' (p ⁻¹' A₁), Subtype.val ⁻¹' (p ⁻¹' A₂)] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [← _root_.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_iff_homOfLE, hfam]
  exact quasiIso_chainComplexMap_smallSingularSubcomplex_ι_preimage_sup hp A₁ A₂ R

/-- The case of a finite family of
`TauCeti.TopCat.quasiIso_chainComplexMap_homOfLE_preimage_iUnion`. -/
private lemma quasiIso_chainComplexMap_homOfLE_preimage_iUnion_of_finite (hp : serreFibrations p)
    {ι : Type*} [Finite ι] (A : ι → Subcomplex C) {k : Type v} [Ring k] (R : ModuleCat.{u} k) :
    QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE
      (E.smallSingularSubcomplex_le_range (fun i ↦ p ⁻¹' (A i : Set B))
        (Set.subset_iUnion _))) R) := by
  have hle := E.smallSingularSubcomplex_le_range (fun i ↦ p ⁻¹' (A i : Set B))
    (Set.subset_iUnion _)
  cases isEmpty_or_nonempty ι
  · -- There are no singular simplices on either side.
    have hge : SSet.Subcomplex.range (_root_.TopCat.toSSet.map (_root_.TopCat.ofHom
        (ContinuousMap.subtypeVal (⋃ i, p ⁻¹' (A i : Set B))))) ≤
          E.smallSingularSubcomplex fun i ↦ p ⁻¹' (A i : Set B) := by
      intro n σ hσ
      have h := (_root_.TopCat.mem_range_toSSet_subtypeVal_iff _ n σ).1 hσ
      rw [Set.iUnion_of_empty, Set.subset_empty_iff] at h
      exact absurd h (Set.range_nonempty _).ne_empty
    have : IsIso (SSet.Subcomplex.homOfLE hle) :=
      (SSet.Subcomplex.eqToIso (hle.antisymm hge)).isIso_hom
    have : IsIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE hle) R) := Functor.map_isIso _ _
    exact quasiIso_of_isIso _
  · have := Fintype.ofFinite ι
    have h := TauCeti.SSet.quasiIso_chainComplexMap_homOfLE_finsetSup' R (simplicesOver p C)
      (fun a b ↦ (exists_quasiIso_chainComplexMap_simplicesOver_sup hp R a b).choose_spec)
      Finset.univ_nonempty A
    have hA : ((Finset.univ.sup' Finset.univ_nonempty A : Subcomplex C) : Set B) = ⋃ i, A i :=
      (Finset.apply_sup'_eq_sup'_comp _ SetLike.coe Subcomplex.coe_sup).trans
        (Finset.sup'_univ_eq_ciSup _)
    refine (TauCeti.SSet.quasiIso_chainComplexMap_homOfLE_congr R ?_ ?_).1 h
    · rw [Finset.sup'_univ_eq_ciSup, _root_.TopCat.smallSingularSubcomplex_eq_iSup]
      exact iSup_congr fun i ↦ simplicesOver_apply (A i)
    · rw [simplicesOver_apply, hA, Set.preimage_iUnion]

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
        (Set.subset_iUnion _))) R) := by
  -- The family is replaced by its set of members, to stay in the universe of `B`.
  have h := E.quasiIso_chainComplexMap_homOfLE_iUnion_of_finset R
    (fun a : Set.range A ↦ p ⁻¹' (a.val : Set B)) (fun K hK hKA ↦ ?_) fun s ↦
      quasiIso_chainComplexMap_homOfLE_preimage_iUnion_of_finite hp (fun a : s ↦ a.val.val) R
  · have h₁ : (E.smallSingularSubcomplex fun a : Set.range A ↦ p ⁻¹' (a.val : Set B)) =
        E.smallSingularSubcomplex fun i ↦ p ⁻¹' (A i : Set B) := by
      simp only [_root_.TopCat.smallSingularSubcomplex_eq_iSup, ← simplicesOver_apply]
      exact iSup_range' _ A
    have h₂ : ⋃ a : Set.range A, p ⁻¹' (a.val : Set B) = ⋃ i, p ⁻¹' (A i : Set B) :=
      iSup_range' (fun a : Subcomplex C ↦ p ⁻¹' (a : Set B)) A
    exact (TauCeti.SSet.quasiIso_chainComplexMap_homOfLE_congr R h₁ (by rw [h₂])).1 h
  · obtain ⟨s, hs⟩ := exists_finset_subset_biUnion_subcomplex_of_isCompact
      (Subtype.val : Set.range A → _)
      (hK.image p.hom.continuous) (by
        rw [Set.image_subset_iff, Set.preimage_iUnion]
        exact hKA)
    refine ⟨s, ?_⟩
    rw [Set.image_subset_iff, Set.preimage_iUnion₂] at hs
    exact hs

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
  (_root_.TopCat.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_iff_homOfLE R _ _ _).2
    (quasiIso_chainComplexMap_homOfLE_preimage_iUnion hp A R)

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
