/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.PartialIso
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Over
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Maximal extensions of partial isomorphisms over a base

Let `φ` be an `S`-isomorphism between dense opens of reduced schemes separated over `S`.
Its maximal representative restricts to an isomorphism over the original target open
(`AlgebraicGeometry.Scheme.PartialIso.isIso_morphismRestrict_toPartialMapOver`).
The maximal representatives of `φ` and `φ.symm` induce an isomorphism between the preimages
of each other's domains (`AlgebraicGeometry.Scheme.PartialIso.isoOnPreimageDomainOver`).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

section InteriorIso

variable {X' X S : Scheme.{u}} (sX' : X' ⟶ S) (sX : X ⟶ S)

/-- The source of an `S`-partial isomorphism is contained in `φ.toRationalMap.domainOver sX' sX`. -/
theorem PartialIso.source_le_domainOver (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    φ.source ≤ φ.toRationalMap.domainOver sX' sX :=
  have := hφ.toPartialMap
  φ.toPartialMap.le_domainOver_toRationalMap sX' sX

/-- The maximal representative of `φ` is defined on its original source. -/
theorem PartialIso.source_le_toPartialMapOver_domain [IsReduced X'] [IsSeparated sX]
    (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) [φ.toRationalMap.IsOver sX' sX] :
    φ.source ≤ (φ.toRationalMap.toPartialMapOver sX' sX).domain := by
  rw [RationalMap.toPartialMapOver_domain]
  exact φ.source_le_domainOver sX' sX hφ

/-- The maximal representative of `φ` agrees with `φ` on its original source. -/
theorem PartialIso.homOfLE_comp_toPartialMapOver_hom [IsReduced X'] [IsSeparated sX]
    (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) [φ.toRationalMap.IsOver sX' sX] :
    X'.homOfLE (φ.source_le_toPartialMapOver_domain sX' sX hφ) ≫
      (φ.toRationalMap.toPartialMapOver sX' sX).hom = φ.iso.hom ≫ φ.target.ι := by
  have := hφ.toPartialMap
  exact (φ.toPartialMap.hom_eq_homOfLE_comp_toPartialMapOver sX' sX
    (f := φ.toRationalMap) rfl (φ.source_le_toPartialMapOver_domain sX' sX hφ)).symm.trans
    φ.toPartialMap_hom

/-- The preimage of `φ.target` under the maximal extension of an `S`-partial isomorphism `φ` is
`φ.source`. -/
theorem PartialIso.preimage_target_toPartialMapOver [IsReduced X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] :
    (φ.toRationalMap.toPartialMapOver sX' sX).hom ⁻¹ᵁ φ.target =
      (φ.toRationalMap.toPartialMapOver sX' sX).domain.ι ⁻¹ᵁ φ.source := by
  exact preimage_eq_of_comp_eq_id sX' sX φ.dense_source
    (φ.source_le_toPartialMapOver_domain sX' sX hφ) hφ.symm φ.iso.hom_inv_id
    ((φ.toRationalMap.toPartialMapOver sX' sX).over sX' sX)
    (φ.homOfLE_comp_toPartialMapOver_hom sX' sX hφ)

/-- The preimage of the complement of `φ.target` under the maximal extension of `φ` is the
complement of `φ.source` inside the maximal domain. -/
theorem PartialIso.preimage_compl_target_toPartialMapOver [IsReduced X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] :
    (φ.toRationalMap.toPartialMapOver sX' sX).hom.base ⁻¹' (φ.target : Set X)ᶜ =
      (φ.toRationalMap.toPartialMapOver sX' sX).domain.ι.base ⁻¹' (φ.source : Set X')ᶜ := by
  rw [Set.preimage_compl, Set.preimage_compl]
  congr 1
  exact congrArg SetLike.coe (φ.preimage_target_toPartialMapOver sX' sX hφ)

/-- The maximal extension of an `S`-partial isomorphism `φ` restricts to an isomorphism over
`φ.target`. -/
theorem PartialIso.isIso_morphismRestrict_toPartialMapOver [IsReduced X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] :
    IsIso ((φ.toRationalMap.toPartialMapOver sX' sX).hom ∣_ φ.target) := by
  exact isIso_morphismRestrict_of_isIso sX' sX φ.dense_source
    (φ.source_le_toPartialMapOver_domain sX' sX hφ)
    ((φ.toRationalMap.toPartialMapOver sX' sX).over sX' sX)
    (φ.homOfLE_comp_toPartialMapOver_hom sX' sX hφ)

end InteriorIso

section TwoSided

variable {X' X S : Scheme.{u}} (sX' : X' ⟶ S) (sX : X ⟶ S)
  [IsReduced X'] [IsSeparated sX'] [IsReduced X] [IsSeparated sX]

private theorem restriction_comp_eq_of_partialIso (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] [φ.symm.toRationalMap.IsOver sX sX'] :
    let P := φ.toRationalMap.toPartialMapOver sX' sX
    let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
    (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι := by
  let P := φ.toRationalMap.toPartialMapOver sX' sX
  let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
  have hPdom : φ.source ≤ P.domain := φ.source_le_toPartialMapOver_domain sX' sX hφ
  have hQdom : φ.target ≤ Q.domain := φ.symm.source_le_toPartialMapOver_domain sX sX' hφ.symm
  have hext : X'.homOfLE hPdom ≫ P.hom =
      (φ.iso.hom ≫ X.homOfLE hQdom) ≫ Q.domain.ι := by
    rw [Category.assoc, Scheme.homOfLE_ι]
    exact φ.homOfLE_comp_toPartialMapOver_hom sX' sX hφ
  refine morphismRestrict_comp_eq_ι sX' sX φ.dense_source hPdom (Q.over sX sX') ?_
    (P.over sX' sX) hext
  have hQ : X.homOfLE hQdom ≫ Q.hom = φ.iso.inv ≫ φ.source.ι :=
    φ.symm.homOfLE_comp_toPartialMapOver_hom sX sX' hφ.symm
  rw [Category.assoc, hQ, Iso.hom_inv_id_assoc]

omit [IsReduced X'] [IsReduced X] in
private theorem range_morphismRestrict_subset_of_comp_eq {V' : X'.Opens} {V : X.Opens}
    {f : V'.toScheme ⟶ X} {g : V.toScheme ⟶ X'}
    (h : (f ∣_ V) ≫ g = (f ⁻¹ᵁ V).ι ≫ V'.ι) :
    Set.range (f ∣_ V) ⊆ Set.range (g ⁻¹ᵁ V').ι := by
  rw [Opens.range_ι, ← Set.image_univ]
  apply Set.image_subset_iff.mpr
  change (Set.univ : Set (f ⁻¹ᵁ V).toScheme) ⊆ ((f ∣_ V) ⁻¹ᵁ g ⁻¹ᵁ V' : Set _)
  rw [← Scheme.Hom.comp_preimage, h, Scheme.Hom.comp_preimage, Opens.ι_preimage_self,
    Scheme.Hom.preimage_top]
  exact le_rfl

/-- **Two-sided open isomorphism of a partial isomorphism between reduced separated schemes:**
letting `P` and `Q` be the maximal `S`-extensions of `φ` and `φ⁻¹`, the opens `P.hom ⁻¹ᵁ Q.domain`
and `Q.hom ⁻¹ᵁ P.domain` are canonically isomorphic over `S` via `P.hom` and `Q.hom`. -/
noncomputable def PartialIso.isoOnPreimageDomainOver (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] [φ.symm.toRationalMap.IsOver sX sX'] :
    ((φ.toRationalMap.toPartialMapOver sX' sX).hom ⁻¹ᵁ
      (φ.symm.toRationalMap.toPartialMapOver sX sX').domain).toScheme ≅
    ((φ.symm.toRationalMap.toPartialMapOver sX sX').hom ⁻¹ᵁ
      (φ.toRationalMap.toPartialMapOver sX' sX).domain).toScheme := by
  set P := φ.toRationalMap.toPartialMapOver sX' sX
  set Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
  have : φ.symm.symm.toRationalMap.IsOver sX' sX := ‹_›
  have hPQ : (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι :=
    restriction_comp_eq_of_partialIso sX' sX φ hφ
  have hQP : (Q.hom ∣_ P.domain) ≫ P.hom = (Q.hom ⁻¹ᵁ P.domain).ι ≫ Q.domain.ι :=
    restriction_comp_eq_of_partialIso sX sX' φ.symm hφ.symm
  have hrange1 := range_morphismRestrict_subset_of_comp_eq hPQ
  have hrange2 := range_morphismRestrict_subset_of_comp_eq hQP
  let f := IsOpenImmersion.lift (Q.hom ⁻¹ᵁ P.domain).ι (P.hom ∣_ Q.domain) hrange1
  let g := IsOpenImmersion.lift (P.hom ⁻¹ᵁ Q.domain).ι (Q.hom ∣_ P.domain) hrange2
  have hfι : f ≫ (Q.hom ⁻¹ᵁ P.domain).ι = P.hom ∣_ Q.domain := IsOpenImmersion.lift_fac _ _ _
  have hgι : g ≫ (P.hom ⁻¹ᵁ Q.domain).ι = Q.hom ∣_ P.domain := IsOpenImmersion.lift_fac _ _ _
  refine ⟨f, g, ?_, ?_⟩
  · rw [← cancel_mono ((P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι), Category.id_comp, Category.assoc f g,
      reassoc_of% hgι, morphismRestrict_ι, ← Category.assoc f, hfι, hPQ]
  · rw [← cancel_mono ((Q.hom ⁻¹ᵁ P.domain).ι ≫ Q.domain.ι), Category.id_comp, Category.assoc g f,
      reassoc_of% hfι, morphismRestrict_ι, ← Category.assoc g, hgι, hQP]

/-- The forward map is the restriction of the maximal representative of `φ`. -/
@[reassoc (attr := simp)]
theorem PartialIso.isoOnPreimageDomainOver_hom_ι (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] [φ.symm.toRationalMap.IsOver sX sX'] :
    let P := φ.toRationalMap.toPartialMapOver sX' sX
    let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
    (φ.isoOnPreimageDomainOver sX' sX hφ).hom ≫ (Q.hom ⁻¹ᵁ P.domain).ι = P.hom ∣_ Q.domain := by
  dsimp only [PartialIso.isoOnPreimageDomainOver]
  exact IsOpenImmersion.lift_fac _ _ _

/-- The inverse map is the restriction of the maximal representative of `φ.symm`. -/
@[reassoc (attr := simp)]
theorem PartialIso.isoOnPreimageDomainOver_inv_ι (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX)
    [φ.toRationalMap.IsOver sX' sX] [φ.symm.toRationalMap.IsOver sX sX'] :
    let P := φ.toRationalMap.toPartialMapOver sX' sX
    let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
    (φ.isoOnPreimageDomainOver sX' sX hφ).inv ≫ (P.hom ⁻¹ᵁ Q.domain).ι = Q.hom ∣_ P.domain := by
  dsimp only [PartialIso.isoOnPreimageDomainOver]
  exact IsOpenImmersion.lift_fac _ _ _

end TwoSided

end AlgebraicGeometry.Scheme
