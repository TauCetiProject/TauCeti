/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Fiber
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Hom
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Sites.Hypercover.Zero.IsMonHom

/-!
# Rigidity of homomorphisms between groups of multiplicative type

Two homomorphisms between groups of multiplicative type over a preconnected scheme agree if
they agree on one fibre (`TauCeti.GroupScheme.IsMultiplicativeType.hom_eq_of_eq_fiber`).
More generally, agreement after base change to any nonempty scheme suffices.
For instance, distinct power maps of the multiplicative group over the integers stay distinct
on every fibre.

Over an arbitrary base the locus of fibrewise equality is open and closed. It detects equality
even over nonreduced schemes: the two homomorphisms become equal after a base change exactly
when the image of the new base lies in the locus. For diagonalizable groups this follows from
the description of homomorphisms by locally constant maps in
`TauCeti.GroupScheme.diagonalizableMapLocallyConstantEquiv`. Both properties descend from an
fppf splitting cover, since its maps are open and pullbacks along them jointly detect equality.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. IX, 5.1 and 5.3.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Over

universe u

namespace TauCeti.GroupScheme

variable {S T : Scheme.{u}} {G H : Grp (Over S)}

/-- Two homomorphisms of diagonalizable groups agree on the fibre at a point exactly when
their locally constant maps on character groups have the same value there. -/
theorem mem_fiberEqLocus_diagonalizable_iff {M N : Type u}
    [AddCommGroup M] [AddGroup.FG M] [AddCommGroup N] [AddGroup.FG N]
    (φ ψ : diagonalizable S M ⟶ diagonalizable S N) (s : S) :
    s ∈ fiberEqLocus φ.hom.hom ψ.hom.hom ↔ (diagonalizableMapLocallyConstantEquiv S M N).symm φ s =
      (diagonalizableMapLocallyConstantEquiv S M N).symm ψ s := by
  let t := S.fromSpecResidueField s
  let e := (diagonalizableBaseChangeIso M t).homCongr (diagonalizableBaseChangeIso N t)
  rw [Grp.mem_fiberEqLocus_iff, ← e.injective.eq_iff,
    ← (diagonalizableMapLocallyConstantEquiv _ M N).symm.injective.eq_iff]
  simp only [e, t, Iso.homCongr_apply, diagonalizableMapLocallyConstantEquiv_symm_comap]
  simp [LocallyConstant.ext_iff, LocallyConstant.coe_comap_apply]

private theorem rigidity_of_isDiagonalizable (hG : IsDiagonalizable G) (hH : IsDiagonalizable H)
    (φ ψ : G ⟶ H) :
    IsClopen (fiberEqLocus φ.hom.hom ψ.hom.hom) ∧
      (fiberEqLocus φ.hom.hom ψ.hom.hom = Set.univ → φ = ψ) := by
  obtain ⟨M, _, _, ⟨e⟩⟩ := isDiagonalizable_iff.mp hG
  obtain ⟨N, _, _, ⟨e'⟩⟩ := isDiagonalizable_iff.mp hH
  let E := (e.homCongr e').trans (diagonalizableMapLocallyConstantEquiv S M N).symm
  have h : fiberEqLocus φ.hom.hom ψ.hom.hom = {s | E φ s = E ψ s} := by
    ext s
    simp only [Set.mem_ofPred, E, Equiv.trans_apply, ← mem_fiberEqLocus_diagonalizable_iff]
    simp only [Iso.homCongr_apply, Grp.comp_hom_hom, fiberEqLocus_comp_left_of_isIso,
      fiberEqLocus_comp_right_of_isIso]
  rw [h]
  constructor
  · have hl := (E φ).isLocallyConstant.comp₂ (E ψ).isLocallyConstant Eq
    simpa using hl.isClopen_fiber True
  · exact fun h ↦ E.injective (LocallyConstant.ext (Set.eq_univ_iff_forall.mp h))

private theorem rigidity_of_cover (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage S) (φ ψ : G ⟶ H)
    (h : ∀ i,
      let φ' := (Over.pullback (𝒰.f i)).mapGrp.map φ
      let ψ' := (Over.pullback (𝒰.f i)).mapGrp.map ψ
      IsClopen (fiberEqLocus φ'.hom.hom ψ'.hom.hom) ∧
        (fiberEqLocus φ'.hom.hom ψ'.hom.hom = Set.univ → φ' = ψ')) :
    IsClopen (fiberEqLocus φ.hom.hom ψ.hom.hom) ∧
      (fiberEqLocus φ.hom.hom ψ.hom.hom = Set.univ → φ = ψ) := by
  have hc (i : 𝒰.I₀) : IsClopen (𝒰.f i ⁻¹' fiberEqLocus φ.hom.hom ψ.hom.hom) := by
    rw [preimage_fiberEqLocus]
    exact (h i).1
  refine ⟨⟨⟨𝒰.isOpen_iff_of_fppf.mpr fun i ↦ (hc i).compl.isOpen⟩,
    𝒰.isOpen_iff_of_fppf.mpr fun i ↦ (hc i).isOpen⟩, ?_⟩
  refine fun he ↦ 𝒰.grp_hom_ext fun i ↦ (h i).2 ?_
  exact (preimage_fiberEqLocus φ.hom.hom ψ.hom.hom (𝒰.f i)).symm.trans
    (by rw [he, Set.preimage_univ])

variable (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H) (φ ψ : G ⟶ H)

include hG hH

private theorem rigidity :
    IsClopen (fiberEqLocus φ.hom.hom ψ.hom.hom) ∧
      (fiberEqLocus φ.hom.hom ψ.hom.hom = Set.univ → φ = ψ) := by
  obtain ⟨𝒰, h𝒰⟩ := isMultiplicativeType_iff.mp hG
  refine rigidity_of_cover 𝒰 φ ψ fun i ↦ ?_
  obtain ⟨𝒱, h𝒱⟩ := isMultiplicativeType_iff.mp (hH.baseChange (𝒰.f i))
  refine rigidity_of_cover 𝒱 _ _ fun j ↦ ?_
  exact rigidity_of_isDiagonalizable ((h𝒰 i).baseChange _) (h𝒱 j) _ _

/-- The locus where two homomorphisms of groups of multiplicative type agree on the fibre
is open and closed in the base. -/
theorem IsMultiplicativeType.isClopen_fiberEqLocus :
    IsClopen (fiberEqLocus φ.hom.hom ψ.hom.hom) :=
  (rigidity hG hH φ ψ).1

/-- Two homomorphisms of groups of multiplicative type agree exactly when they agree on
every fibre, even over a nonreduced base. -/
theorem IsMultiplicativeType.fiberEqLocus_eq_univ_iff :
    fiberEqLocus φ.hom.hom ψ.hom.hom = Set.univ ↔ φ = ψ :=
  ⟨(rigidity hG hH φ ψ).2, fun h ↦ h ▸ fiberEqLocus_self φ.hom.hom⟩

/-- Two homomorphisms of groups of multiplicative type agree after base change precisely
when the image of the new base lies in their fibrewise equality locus. -/
theorem IsMultiplicativeType.map_eq_iff_range_subset_fiberEqLocus (f : T ⟶ S) :
    (Over.pullback f).mapGrp.map φ = (Over.pullback f).mapGrp.map ψ ↔
      Set.range f ⊆ fiberEqLocus φ.hom.hom ψ.hom.hom := by
  rw [← Set.preimage_eq_univ_iff, preimage_fiberEqLocus]
  exact ((hG.baseChange f).fiberEqLocus_eq_univ_iff (hH.baseChange f) _ _).symm

/-- Over a preconnected base, base change to any nonempty scheme detects equality of
homomorphisms between groups of multiplicative type. -/
theorem IsMultiplicativeType.hom_eq_of_map_eq [PreconnectedSpace S] [Nonempty T] (f : T ⟶ S)
    (h : (Over.pullback f).mapGrp.map φ = (Over.pullback f).mapGrp.map ψ) : φ = ψ := by
  have hs := (hG.map_eq_iff_range_subset_fiberEqLocus hH φ ψ f).mp h
  exact (hG.fiberEqLocus_eq_univ_iff hH φ ψ).mp
    ((hG.isClopen_fiberEqLocus hH φ ψ).eq_univ ((Set.range_nonempty f).mono hs))

/-- **Rigidity over a preconnected base** (SGA 3, Exp. IX, 5.3). Two homomorphisms of groups
of multiplicative type agreeing on one fibre are equal. -/
theorem IsMultiplicativeType.hom_eq_of_eq_fiber [PreconnectedSpace S] (s : S)
    (h : (Over.pullback (S.fromSpecResidueField s)).mapGrp.map φ =
      (Over.pullback (S.fromSpecResidueField s)).mapGrp.map ψ) : φ = ψ :=
  hG.hom_eq_of_map_eq hH φ ψ (S.fromSpecResidueField s) h

end TauCeti.GroupScheme
