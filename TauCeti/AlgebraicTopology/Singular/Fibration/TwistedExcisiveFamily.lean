/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.Twisted.Small.Excisive
public import TauCeti.Topology.CWComplex.Classical.RadialNeighborhood
public import TauCeti.Topology.Homotopy.DeformationRetract
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Preimages of families of subcomplexes, with local coefficients

Let `p : E ⟶ B` be a Serre fibration, `A` a family of subcomplexes of a relative CW complex `C ⊆
B` in a Hausdorff space,
and `L` a local coefficient system on `E`. The preimages `p⁻¹(Aᵢ)` are in general not open in their
union, but they form an excisive family for `L`: the inclusion

`∑ᵢ C(p⁻¹(Aᵢ); L) ⟶ C(⋃ᵢ p⁻¹(Aᵢ); L)`

of the twisted chains supported on the singular simplices lying in some `p⁻¹(Aᵢ)` is a
quasi-isomorphism. For two subcomplexes this is
`TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_sup`. The family may be infinite, and
`C` may have infinitely many cells in every dimension. Finite families occur in the products of a
Serre spectral sequence, where the filtration of a product of two CW complexes by skeleta is a
finite union `⋃_{s + t = m} Xₛ × Yₜ` in each degree.

The radial neighbourhoods of the subcomplexes `Aᵢ` are open in `C`, and the intersection of finitely
many of them is the radial neighbourhood of the intersection of the subcomplexes, which deformation
retracts onto it. Over a Serre fibration the inclusions of the preimages are again weak homotopy
equivalences, so the criterion for families
(`TauCeti.LocalCoefficientSystem.quasiIso_smallTwistedChainComplexι_of_nhds_family`) applies.

The map `p` has to be a fibration. For `p : [-1, 1] ⟶ [0, 1]`, `p(x) = 1/2 + (x/2) sin(1/x)` with
`p(0) = 1/2`, and the subcomplexes `[0, 1/2]` and `[1/2, 1]` of `[0, 1]`, the point `0` is a path
component of both preimages, so the subordinate chains do not connect it to the other points
of `[-1, 1]`.

## Main results

* `TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_family`: the preimages of subsets with
  open neighbourhoods covering `B`, weakly equivalent on finite intersections, form an excisive
  family.
* `TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_of_iUnion_eq`: the preimages of
  subcomplexes covering `C` form an excisive family in the part of the total space over `C`.
* `TauCeti.TopCat.quasiIso_smallTwistedChainComplexι_preimage_iUnion`: the preimages of any family
  of subcomplexes form an excisive family in their union.
* `TauCeti.TopCat.quasiIso_smallTwistedChainComplexInclusion_preimage_iUnion`: the same inside the
  twisted chains of `E`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 4, Section 6, excisive couples.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H, local
  coefficients, and the Appendix, Proposition A.5, for neighbourhoods of subcomplexes.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5, the multiplicative structure of the Serre spectral sequence.
-/

public section

open CategoryTheory TauCeti.LocalCoefficientSystem

universe v u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {ι : Type*}

/-- **Preimages under a Serre fibration of a family of subsets with weakly equivalent
neighbourhoods form an excisive family for local coefficients.** Let `p : E ⟶ B` be a Serre
fibration and `A i ⊆ U i` subsets of `B` with the `U i` open and covering `B`, such that for every
nonempty finite set `s` of indices the inclusion `⋂_{i ∈ s} A i ⊆ ⋂_{i ∈ s} U i` is a weak homotopy
equivalence. Then for every local coefficient system `L` on `E`, the twisted chains supported on the
singular simplices of `E` lying in some `p⁻¹(A i)` include into the twisted singular chains of `E`
by a quasi-isomorphism. -/
theorem quasiIso_smallTwistedChainComplexι_preimage_family (hp : serreFibrations p)
    {A U : ι → Set B} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
    (hAU : ∀ i, A i ⊆ U i)
    (hw : ∀ s : Finset ι, s.Nonempty → (ContinuousMap.inclusion
      (Set.iInter₂_mono fun i (_ : i ∈ s) ↦ hAU i)).IsWeakHomotopyEquivalence)
    {k : Type v} [Ring k] (L : LocalCoefficientSystem.{v, u, u} k E) :
    QuasiIso (smallTwistedChainComplexι L fun i ↦ p ⁻¹' A i) := by
  refine quasiIso_smallTwistedChainComplexι_of_nhds_family (U := fun i ↦ p ⁻¹' U i)
    (fun i ↦ Set.preimage_mono (hAU i)) (fun i ↦ (hU i).preimage p.hom.continuous)
    (by rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]) fun s hs ↦ ?_
  have key {S T : Set E} (hST : S ⊆ T) (hS : S = p ⁻¹' ⋂ i ∈ s, A i)
      (hT : T = p ⁻¹' ⋂ i ∈ s, U i) : QuasiIso (subsetTwistedChainComplexMap L hST) := by
    subst hS hT
    exact (isWeakHomotopyEquivalence_inclusion_preimage hp _
      (hw s hs)).quasiIso_subsetTwistedChainComplexMap L
  exact key _ Set.preimage_iInter₂.symm Set.preimage_iInter₂.symm

section Subcomplex

open Topology Topology.RelCWComplex

variable [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- **Preimages of subcomplexes covering a CW complex form an excisive family for local
coefficients.** Let `p : E ⟶ B` be a Serre fibration, `C ⊆ B` a relative CW complex in a
Hausdorff space, and `A` a
family of subcomplexes with union `C`. For every local coefficient system `L` on the part `p⁻¹(C)`
of `E` over `C`, the twisted chains supported on the singular simplices lying in some `p⁻¹(A i)`
include into the twisted singular chains of `p⁻¹(C)` by a quasi-isomorphism. -/
theorem quasiIso_smallTwistedChainComplexι_preimage_of_iUnion_eq (hp : serreFibrations p)
    {A : ι → Subcomplex C} (hA : ⋃ i, (A i : Set B) = C) {k : Type v} [Ring k]
    (L : LocalCoefficientSystem.{v, u, u} k (_root_.TopCat.of (p ⁻¹' C))) :
    QuasiIso (smallTwistedChainComplexι L fun i ↦ Subtype.val ⁻¹' (p ⁻¹' A i)) := by
  refine quasiIso_smallTwistedChainComplexι_preimage_family
    (A := fun i ↦ (Subtype.val ⁻¹' (A i : Set B) : Set C))
    (U := fun i ↦ Subtype.val ⁻¹' (A i).radialNeighborhood)
    (mem_serreFibrations_restrictPreimage hp C)
    (fun i ↦ (A i).isOpen_preimage_val_radialNeighborhood) ?_
    (fun i ↦ Set.preimage_mono (A i).subset_radialNeighborhood) (fun s hs ↦ ?_) L
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hA.symm ▸ x.property : x.val ∈ ⋃ i, (A i : Set B))
    exact Set.mem_iUnion.2 ⟨i, (A i).subset_radialNeighborhood hi⟩
  · have h₁ : ((s.inf' hs A : Subcomplex C) : Set B) = ⋂ i ∈ s, (A i : Set B) :=
      (Finset.apply_inf'_eq_inf'_comp hs SetLike.coe Subcomplex.coe_inf).trans
        ((Finset.inf'_eq_inf hs _).trans (Finset.inf_eq_iInf _ _))
    have h₂ : (s.inf' hs A).radialNeighborhood = ⋂ i ∈ s, (A i).radialNeighborhood :=
      (Finset.apply_inf'_eq_inf'_comp hs _ Subcomplex.radialNeighborhood_inf).trans
        ((Finset.inf'_eq_inf hs _).trans (Finset.inf_eq_iInf _ _))
    have key {S T : Set C} (hST : S ⊆ T) (hS : S = Subtype.val ⁻¹' ⋂ i ∈ s, (A i : Set B))
        (hT : T = Subtype.val ⁻¹' ⋂ i ∈ s, (A i).radialNeighborhood) :
        (ContinuousMap.inclusion hST).IsWeakHomotopyEquivalence := by
      subst hS hT
      exact Subcomplex.isWeakHomotopyEquivalence_inclusion_preimage_val_radialNeighborhood
        (s.inf' hs A) h₁ h₂
        (Set.iInter₂_mono fun i _ ↦ (A i).subset_radialNeighborhood)
    exact key _ Set.preimage_iInter₂.symm Set.preimage_iInter₂.symm

/-- **Preimages of a family of subcomplexes form an excisive family for local coefficients.** Let
`p : E ⟶ B` be a Serre fibration and `A` a family of subcomplexes of a relative CW complex `C ⊆
B` in a Hausdorff space,
for instance finitely many subcomplexes. For every local coefficient system `L` on the part
`⋃ᵢ p⁻¹(Aᵢ)` of `E` over their union, the twisted chains supported on the singular simplices lying
in some `p⁻¹(Aᵢ)` include into the twisted singular chains of `⋃ᵢ p⁻¹(Aᵢ)` by a
quasi-isomorphism. -/
theorem quasiIso_smallTwistedChainComplexι_preimage_iUnion (hp : serreFibrations p)
    (A : ι → Subcomplex C) {k : Type v} [Ring k]
    (L : LocalCoefficientSystem.{v, u, u} k (_root_.TopCat.of ↥(⋃ i, p ⁻¹' (A i : Set B)))) :
    QuasiIso (smallTwistedChainComplexι L fun i ↦ Subtype.val ⁻¹' (p ⁻¹' A i)) := by
  cases isEmpty_or_nonempty ι
  · exact quasiIso_smallTwistedChainComplexι L _ isEmptyElim <|
      Set.eq_univ_of_forall fun x ↦ (Set.mem_iUnion.1 x.property).elim fun i ↦ isEmptyElim i
  · obtain ⟨S, hS⟩ := Subcomplex.exists_coe_eq_iUnion A
    have hAS i : A i ≤ S := by
      rw [← SetLike.coe_subset_coe, hS]
      exact Set.subset_iUnion (fun i ↦ (A i : Set B)) i
    have key {T : Set E} (hT : p ⁻¹' (S : Set B) = T)
        (L : LocalCoefficientSystem.{v, u, u} k (_root_.TopCat.of ↥T)) :
        QuasiIso (smallTwistedChainComplexι L fun i ↦ Subtype.val ⁻¹' (p ⁻¹' A i)) := by
      subst hT
      have h := quasiIso_smallTwistedChainComplexι_preimage_of_iUnion_eq
        (A := fun i ↦ Subcomplex.ofLE (hAS i)) hp (by simp only [Subcomplex.coe_ofLE, hS]) L
      rwa [funext fun i ↦ congrArg (fun V : Set B ↦ (Subtype.val ⁻¹' (p ⁻¹' V) : Set (p ⁻¹' S)))
        (Subcomplex.coe_ofLE (hAS i))] at h
    exact key (by rw [hS, Set.preimage_iUnion]) L

/-- **The excisive family of preimages of subcomplexes, inside the total space.** Let `p : E ⟶ B` be
a Serre fibration and `A` a family of subcomplexes of a relative CW complex `C ⊆ B` in a
Hausdorff space. For every local
coefficient system `L` on `E`, the twisted chains of `E` supported on the singular simplices lying
in some `p⁻¹(Aᵢ)` include into those supported on the simplices lying in `⋃ᵢ p⁻¹(Aᵢ)` by a
quasi-isomorphism. -/
theorem quasiIso_smallTwistedChainComplexInclusion_preimage_iUnion (hp : serreFibrations p)
    (A : ι → Subcomplex C) {k : Type v} [Ring k] (L : LocalCoefficientSystem.{v, u, u} k E) :
    QuasiIso (smallTwistedChainComplexInclusion (V := fun _ : Unit ↦ ⋃ i, p ⁻¹' (A i : Set B))
      fun n ↦ smallTwistedChains_mono L (fun i ↦ p ⁻¹' (A i : Set B)) _ (fun _ ↦ ())
        (Set.subset_iUnion _) n) :=
  (quasiIso_smallTwistedChainComplexInclusion_iff_subspace L _ (Set.subset_iUnion _)).2
    (quasiIso_smallTwistedChainComplexι_preimage_iUnion hp A _)

end Subcomplex

end TauCeti.TopCat
