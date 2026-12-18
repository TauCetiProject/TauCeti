/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.PartialIso
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Over
import TauCeti.AlgebraicGeometry.Morphisms.Separated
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
    (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    φ.source ≤ (φ.toRationalMap.toPartialMapOver sX' sX).domain := by
  have := hφ.toRationalMap
  rw [RationalMap.toPartialMapOver_domain]
  exact φ.source_le_domainOver sX' sX hφ

/-- The maximal representative of `φ` agrees with `φ` on its original source. -/
@[reassoc]
theorem PartialIso.homOfLE_comp_toPartialMapOver_hom [IsReduced X'] [IsSeparated sX]
    (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    X'.homOfLE (φ.source_le_toPartialMapOver_domain sX' sX hφ) ≫
      (φ.toRationalMap.toPartialMapOver sX' sX).hom = φ.iso.hom ≫ φ.target.ι := by
  have := hφ.toPartialMap
  have := hφ.toRationalMap
  exact (φ.toPartialMap.homOfLE_comp_toPartialMapOver_hom sX' sX
    (f := φ.toRationalMap) rfl (φ.source_le_toPartialMapOver_domain sX' sX hφ)).trans
    φ.toPartialMap_hom

/-- The preimage of `φ.target` under the maximal extension of an `S`-partial isomorphism `φ` is
`φ.source`. -/
theorem PartialIso.preimage_target_toPartialMapOver [IsReduced X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    (φ.toRationalMap.toPartialMapOver sX' sX).hom ⁻¹ᵁ φ.target =
      (φ.toRationalMap.toPartialMapOver sX' sX).domain.ι ⁻¹ᵁ φ.source := by
  have := hφ.toRationalMap
  exact preimage_eq_of_comp_eq_id sX' sX
    (φ.source_le_toPartialMapOver_domain sX' sX hφ)
    (Opens.isDominant_homOfLE φ.dense_source _) hφ.symm φ.iso.hom_inv_id
    ((φ.toRationalMap.toPartialMapOver sX' sX).over sX' sX)
    (φ.homOfLE_comp_toPartialMapOver_hom sX' sX hφ)

/-- The preimage of the complement of `φ.target` under the maximal extension of `φ` is the
complement of `φ.source` inside the maximal domain. -/
theorem PartialIso.preimage_compl_target_toPartialMapOver [IsReduced X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    (φ.toRationalMap.toPartialMapOver sX' sX).hom.base ⁻¹' (φ.target : Set X)ᶜ =
      (φ.toRationalMap.toPartialMapOver sX' sX).domain.ι.base ⁻¹' (φ.source : Set X')ᶜ := by
  have := hφ.toRationalMap
  exact preimage_compl_eq_of_comp_eq_id sX' sX
    (φ.source_le_toPartialMapOver_domain sX' sX hφ)
    (Opens.isDominant_homOfLE φ.dense_source _) hφ.symm φ.iso.hom_inv_id
    ((φ.toRationalMap.toPartialMapOver sX' sX).over sX' sX)
    (φ.homOfLE_comp_toPartialMapOver_hom sX' sX hφ)

/-- The maximal extension of an `S`-partial isomorphism `φ` restricts to an isomorphism over
`φ.target`. -/
theorem PartialIso.isIso_morphismRestrict_toPartialMapOver [IsReduced X'] [IsSeparated sX']
    [IsSeparated sX] (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    IsIso ((φ.toRationalMap.toPartialMapOver sX' sX).hom ∣_ φ.target) := by
  have := hφ.toRationalMap
  exact isIso_morphismRestrict_of_extends_isIso sX' sX
    (φ.source_le_toPartialMapOver_domain sX' sX hφ)
    (Opens.isDominant_homOfLE φ.dense_source _)
    ((φ.toRationalMap.toPartialMapOver sX' sX).over sX' sX)
    (φ.homOfLE_comp_toPartialMapOver_hom sX' sX hφ)

end InteriorIso

section TwoSided

variable {X' X : Scheme.{u}}

/-- Lift the restriction of `P.hom` to the open on which `Q.hom` maps back into `P.domain`. -/
private noncomputable def liftRestrict {P : X'.PartialMap X} {Q : X.PartialMap X'}
    (hPQ : (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι) :
    (P.hom ⁻¹ᵁ Q.domain).toScheme ⟶ (Q.hom ⁻¹ᵁ P.domain).toScheme :=
  IsOpenImmersion.lift (Q.hom ⁻¹ᵁ P.domain).ι (P.hom ∣_ Q.domain)
    (range_morphismRestrict_subset_of_comp_eq hPQ)

@[reassoc]
private theorem liftRestrict_ι {P : X'.PartialMap X} {Q : X.PartialMap X'}
    (hPQ : (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι) :
    liftRestrict hPQ ≫ (Q.hom ⁻¹ᵁ P.domain).ι = P.hom ∣_ Q.domain :=
  IsOpenImmersion.lift_fac _ _ _

private theorem liftRestrict_comp {P : X'.PartialMap X} {Q : X.PartialMap X'}
    (hPQ : (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι)
    (hQP : (Q.hom ∣_ P.domain) ≫ P.hom = (Q.hom ⁻¹ᵁ P.domain).ι ≫ Q.domain.ι) :
    liftRestrict hPQ ≫ liftRestrict hQP = 𝟙 _ := by
  rw [← cancel_mono ((P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι)]
  simp only [Category.assoc, liftRestrict_ι_assoc, morphismRestrict_ι, hPQ, Category.id_comp]

variable {S : Scheme.{u}} (sX' : X' ⟶ S) (sX : X ⟶ S)
  [IsReduced X'] [IsSeparated sX'] [IsReduced X] [IsSeparated sX]

private theorem restriction_comp_eq_of_partialIso (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    haveI := hφ.symm.toRationalMap
    let P := φ.toRationalMap.toPartialMapOver sX' sX
    let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
    (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι := by
  have := hφ.toRationalMap
  have := hφ.symm.toRationalMap
  let P := φ.toRationalMap.toPartialMapOver sX' sX
  let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
  have hPdom : φ.source ≤ P.domain := φ.source_le_toPartialMapOver_domain sX' sX hφ
  have hQdom : φ.target ≤ Q.domain := φ.symm.source_le_toPartialMapOver_domain sX sX' hφ.symm
  have hext : X'.homOfLE hPdom ≫ P.hom =
      (φ.iso.hom ≫ X.homOfLE hQdom) ≫ Q.domain.ι := by
    rw [Category.assoc, Scheme.homOfLE_ι]
    exact φ.homOfLE_comp_toPartialMapOver_hom sX' sX hφ
  refine morphismRestrict_comp_eq_ι sX' sX hPdom (Opens.isDominant_homOfLE φ.dense_source hPdom)
    (Q.over sX sX') ?_ (P.over sX' sX) hext
  have hQ : X.homOfLE hQdom ≫ Q.hom = φ.iso.inv ≫ φ.source.ι :=
    φ.symm.homOfLE_comp_toPartialMapOver_hom sX sX' hφ.symm
  rw [Category.assoc, hQ, Iso.hom_inv_id_assoc]

/-- **Two-sided open isomorphism of a partial isomorphism between reduced schemes separated over `S`:**
letting `P` and `Q` be the maximal `S`-extensions of `φ` and `φ⁻¹`, the opens `P.hom ⁻¹ᵁ Q.domain`
and `Q.hom ⁻¹ᵁ P.domain` are canonically isomorphic over `S` via `P.hom` and `Q.hom`. -/
noncomputable def PartialIso.isoOnPreimageDomainOver (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    haveI := hφ.symm.toRationalMap
    ((φ.toRationalMap.toPartialMapOver sX' sX).hom ⁻¹ᵁ
      (φ.symm.toRationalMap.toPartialMapOver sX sX').domain).toScheme ≅
    ((φ.symm.toRationalMap.toPartialMapOver sX sX').hom ⁻¹ᵁ
      (φ.toRationalMap.toPartialMapOver sX' sX).domain).toScheme :=
  haveI := hφ.toRationalMap
  haveI := hφ.symm.toRationalMap
  let P := φ.toRationalMap.toPartialMapOver sX' sX
  let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
  let hPQ : (P.hom ∣_ Q.domain) ≫ Q.hom = (P.hom ⁻¹ᵁ Q.domain).ι ≫ P.domain.ι :=
    restriction_comp_eq_of_partialIso sX' sX φ hφ
  let hQP : (Q.hom ∣_ P.domain) ≫ P.hom = (Q.hom ⁻¹ᵁ P.domain).ι ≫ Q.domain.ι :=
    restriction_comp_eq_of_partialIso sX sX' φ.symm hφ.symm
  { hom := liftRestrict hPQ
    inv := liftRestrict hQP
    hom_inv_id := liftRestrict_comp hPQ hQP
    inv_hom_id := liftRestrict_comp hQP hPQ }

/-- The forward map is the restriction of the maximal representative of `φ`. -/
@[reassoc (attr := simp)]
theorem PartialIso.isoOnPreimageDomainOver_hom_ι (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    haveI := hφ.symm.toRationalMap
    let P := φ.toRationalMap.toPartialMapOver sX' sX
    let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
    (φ.isoOnPreimageDomainOver sX' sX hφ).hom ≫ (Q.hom ⁻¹ᵁ P.domain).ι = P.hom ∣_ Q.domain :=
  liftRestrict_ι (restriction_comp_eq_of_partialIso sX' sX φ hφ)

/-- The inverse map is the restriction of the maximal representative of `φ.symm`. -/
@[reassoc (attr := simp)]
theorem PartialIso.isoOnPreimageDomainOver_inv_ι (φ : X'.PartialIso X) (hφ : φ.IsOver sX' sX) :
    haveI := hφ.toRationalMap
    haveI := hφ.symm.toRationalMap
    let P := φ.toRationalMap.toPartialMapOver sX' sX
    let Q := φ.symm.toRationalMap.toPartialMapOver sX sX'
    (φ.isoOnPreimageDomainOver sX' sX hφ).inv ≫ (P.hom ⁻¹ᵁ Q.domain).ι = Q.hom ∣_ P.domain :=
  liftRestrict_ι (restriction_comp_eq_of_partialIso sX sX' φ.symm hφ.symm)

end TwoSided

end AlgebraicGeometry.Scheme
