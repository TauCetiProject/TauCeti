/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.RegularChart
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray

/-!
# Toric boundary divisors and strict normal crossings

This file constructs the global ray ideal sheaves, boundary divisor, strict normal crossings datum,
and boundary strata on the toric scheme of a finite fan `Φ`, and proves that the toric boundary
of a regular fan over any field is a strict normal crossings divisor:

* `TauCeti.Toric.Fan.rayIdealSheaf`: the global ideal sheaf of a ray `ρ : Φ.Ray`, glued from its
  local ray ideals on cones containing `ρ` and `⊤` elsewhere.
* `TauCeti.Toric.Fan.boundarySNCData`, `TauCeti.Toric.Fan.boundaryIdealSheaf`, and
  `TauCeti.Toric.Fan.boundaryStratum`: the boundary SNC datum, boundary divisor ideal sheaf, and
  boundary strata `D_J = ⨆ ρ ∈ J, D_ρ`, stable under arbitrary ring base change.
* `TauCeti.Toric.Fan.IsRegular.isTransverse_boundarySNCData` and
  `TauCeti.Toric.Fan.IsRegular.isStrictNormalCrossings_boundaryIdealSheaf`: over any field, the
  toric boundary of a regular fan is a strict normal crossings divisor.
-/

public section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

universe u

section RaySheaf

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) (R : Type u) [CommRing R]

private noncomputable def rayChartIdealOnCone (ρ : Φ.Ray) (σ : Φ.cones) :
    Ideal (affineChartRing R Φ.lattice σ.val) :=
  letI := Classical.dec (ρ.toCone ≤ σ)
  if h : ρ.toCone ≤ σ then
    rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ h)
  else ⊤

private theorem map_faceAffineChartRingMap_rayChartIdealOnCone (ρ : Φ.Ray)
    {τ σ : Φ.cones} (hτσ : τ.val.IsFaceOf σ.val) :
    Ideal.map (faceAffineChartRingMap R Φ.lattice hτσ) (rayChartIdealOnCone Φ R ρ σ) =
      rayChartIdealOnCone Φ R ρ τ := by
  classical
  by_cases hρτ : ρ.toCone ≤ τ
  · have hρσ : ρ.toCone ≤ σ := hρτ.trans hτσ.le
    simp only [rayChartIdealOnCone, hρσ, hρτ, ↓reduceDIte]
    have hemb : ToricRay.faceEmbedding hτσ (ρ.toToricRay Φ τ hρτ) = ρ.toToricRay Φ σ hρσ :=
      ToricRay.toPointedCone_injective ((ToricRay.toPointedCone_faceEmbedding hτσ _).trans
        ((Fan.Ray.toPointedCone_toToricRay Φ ρ τ hρτ).trans
          (Fan.Ray.toPointedCone_toToricRay Φ ρ σ hρσ).symm))
    obtain ⟨a, ha⟩ :=
      (Φ.isToricCone σ.property).rational.exists_isLocalization_away_faceAffineChartRingMap
        R Φ.lattice hτσ
    let _ := (faceAffineChartRingMap R Φ.lattice hτσ).toRingHom.toAlgebra
    have : IsLocalization (Submonoid.powers (single a (1 : R)))
        (affineChartRing R Φ.lattice τ.val) := ha
    rw [← hemb, ← comap_faceAffineChartRingMap_rayChartIdeal Φ.lattice
      (Φ.isToricCone σ.property) R hτσ (ρ.toToricRay Φ τ hρτ)]
    exact IsLocalization.map_under (Submonoid.powers (single a (1 : R))) _ _
  · by_cases hρσ : ρ.toCone ≤ σ
    · simp only [rayChartIdealOnCone, hρσ, hρτ, ↓reduceDIte]
      obtain ⟨m, hm, hτeq⟩ :=
        (Φ.isToricCone σ.property).rational.exists_mem_dualSemigroup_inf_ker_eq Φ.lattice hτσ
      have hpos : 0 < m ρ.primitiveGenerator :=
        Φ.apply_primitiveGenerator_pos_of_inf_ker_eq_face hm (by convert hτeq) hρσ hρτ
      have hmem : single (⟨m, hm⟩ : dualSemigroup Φ.lattice σ.val) (1 : R) ∈
          rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ hρσ) := by
        rw [single_mem_rayChartIdeal_iff, Fan.Ray.primitiveGenerator_toToricRay]; exact Or.inr hpos
      have hm_neg : (-m : N →+ ℤ) ∈ dualSemigroup Φ.lattice τ.val :=
        hτeq ▸ neg_mem_dualSemigroup_inf_ker Φ.lattice σ.val
          (⟨m, hm⟩ : dualSemigroup Φ.lattice σ.val)
      have hmul₁ : faceAffineChartRingMap R Φ.lattice hτσ
          (single (⟨m, hm⟩ : dualSemigroup Φ.lattice σ.val) (1 : R)) *
          single (⟨-m, hm_neg⟩ : dualSemigroup Φ.lattice τ.val) (1 : R) = 1 := by
        rw [faceAffineChartRingMap_single, single_mul_single, one_mul]
        exact congrArg (single · (1 : R)) (Subtype.ext (add_neg_cancel m))
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem)
        ⟨⟨_, single ⟨-m, hm_neg⟩ 1, hmul₁, (mul_comm _ _).trans hmul₁⟩, rfl⟩
    · simp only [rayChartIdealOnCone, hρσ, hρτ, ↓reduceDIte, Ideal.map_top]

private noncomputable def rayChartIdealSheafData (ρ : Φ.Ray) (σ : Φ.cones) :
    (affineChart R Φ.lattice σ.val).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((rayChartIdealOnCone Φ R ρ σ).map (Scheme.ΓSpecIso (.of _)).inv.hom)

private theorem rayChartIdealSheafData_compat (ρ : Φ.Ray) {τ σ : Φ.cones}
    (f : τ ⟶ σ) :
    (rayChartIdealSheafData Φ R ρ σ).comap ((Φ.affineChartOpenCover R).trans f) =
      rayChartIdealSheafData Φ R ρ τ := by
  dsimp only [rayChartIdealSheafData]
  rw [Φ.affineChartOpenCover_trans R f, faceAffineChartMap_def]
  have hface := Φ.isFaceOf_of_le σ.property τ.property (leOfHom f)
  change (Scheme.IdealSheafData.ofIdealTop
      ((rayChartIdealOnCone Φ R ρ σ).map (Scheme.ΓSpecIso (.of _)).inv.hom)).comap
      (Spec.map (CommRingCat.ofHom (faceAffineChartRingMap R Φ.lattice hface).toRingHom)) = _
  rw [Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
    AlgHom.toRingHom_eq_coe, map_faceAffineChartRingMap_rayChartIdealOnCone Φ R ρ hface]

/-- The global ideal sheaf of a ray `ρ : Φ.Ray` on `Φ.finiteFanScheme R`, glued from the local
ray ideals on cones containing `ρ` and `⊤` elsewhere. -/
noncomputable def Fan.rayIdealSheaf (ρ : Φ.Ray) : (Φ.finiteFanScheme R).IdealSheafData :=
  Scheme.IdealSheafData.glueOfLocallyDirected (Φ.affineChartOpenCover R)
    (rayChartIdealSheafData Φ R ρ) (rayChartIdealSheafData_compat Φ R ρ)

/-- On a chart containing a ray `ρ`, the inverse image of `rayIdealSheaf R ρ` is the chart ray
ideal. -/
theorem Fan.comap_affineChartι_rayIdealSheaf_of_le (ρ : Φ.Ray) (σ : Φ.cones)
    (h : ρ.toCone ≤ σ) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ h)).map
          (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  classical
  have hgl := Scheme.IdealSheafData.comap_glueOfLocallyDirected (Φ.affineChartOpenCover R)
    (rayChartIdealSheafData Φ R ρ) (rayChartIdealSheafData_compat Φ R ρ) σ
  change (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) = rayChartIdealSheafData Φ R ρ σ at hgl
  simpa [rayChartIdealSheafData, rayChartIdealOnCone, h] using hgl

/-- On a chart not containing a ray `ρ`, the inverse image of `rayIdealSheaf R ρ` is `⊤`. -/
theorem Fan.comap_affineChartι_rayIdealSheaf_of_not_le (ρ : Φ.Ray) (σ : Φ.cones)
    (h : ¬ ρ.toCone ≤ σ) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) = ⊤ := by
  classical
  have hgl := Scheme.IdealSheafData.comap_glueOfLocallyDirected (Φ.affineChartOpenCover R)
    (rayChartIdealSheafData Φ R ρ) (rayChartIdealSheafData_compat Φ R ρ) σ
  change (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) = rayChartIdealSheafData Φ R ρ σ at hgl
  rw [hgl]
  ext U : 2
  simp [rayChartIdealSheafData, rayChartIdealOnCone, h, Ideal.map_top]

private lemma map_mapRingHom_rayChartIdeal (S : Type u) [CommRing S] [Algebra R S]
    (ρ : Φ.Ray) (σ : Φ.cones) (h : ρ.toCone ≤ σ) :
    Ideal.map (AddMonoidAlgebra.mapRingHom (dualSemigroup Φ.lattice σ.val) (algebraMap R S))
        (rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ h)) =
      rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) S (ρ.toToricRay Φ σ h) := by
  refine le_antisymm ?_ ?_
  · refine Ideal.map_le_iff_le_comap.mpr ((rayChartIdeal_le_iff _ _ _ _ _).mpr fun m hm ↦ ?_)
    rw [Ideal.mem_comap, mapRingHom_single, map_one, single_mem_rayChartIdeal_iff]
    exact Or.inr hm
  · refine (rayChartIdeal_le_iff _ _ _ _ _).mpr fun m hm ↦ ?_
    have hmR : single m (1 : R) ∈
        rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ h) :=
      (single_mem_rayChartIdeal_iff Φ.lattice (Φ.isToricCone σ.property) R
        (ρ.toToricRay Φ σ h) m 1).mpr (Or.inr hm)
    simpa [mapRingHom_single, map_one] using
      Ideal.mem_map_of_mem (AddMonoidAlgebra.mapRingHom _ (algebraMap R S)) hmR

/-- Pulling back a ray ideal sheaf along a ring base change `R →+* S` yields the ray ideal sheaf
over `S`. -/
theorem Fan.comap_finiteFanSchemeMap_rayIdealSheaf (S : Type u) [CommRing S] [Algebra R S]
    (ρ : Φ.Ray) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.finiteFanSchemeMap R S) = Φ.rayIdealSheaf S ρ := by
  classical
  refine (Scheme.IdealSheafData.eq_glueOfLocallyDirected_iff (Φ.affineChartOpenCover S)
    (rayChartIdealSheafData Φ S ρ) (rayChartIdealSheafData_compat Φ S ρ)).2 fun (σ : Φ.cones) ↦ ?_
  change ((Φ.rayIdealSheaf R ρ).comap (Φ.finiteFanSchemeMap R S)).comap (Φ.affineChartι S σ) =
    rayChartIdealSheafData Φ S ρ σ
  rw [← Scheme.IdealSheafData.comap_comp, Φ.affineChartι_finiteFanSchemeMap R S σ,
    Scheme.IdealSheafData.comap_comp]
  by_cases h : ρ.toCone ≤ σ
  · rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ h, Spec.algebraMap,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
      AddMonoidAlgebra.algebraMap_def, map_mapRingHom_rayChartIdeal Φ R S ρ σ h]
    simp only [rayChartIdealSheafData, rayChartIdealOnCone, h, ↓reduceDIte]
  · rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ h, Scheme.IdealSheafData.comap_top]
    ext U : 2
    simp [rayChartIdealSheafData, rayChartIdealOnCone, h, Ideal.map_top]

end RaySheaf

section StrataDivisor

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) (R : Type u) [CommRing R]

/-- An enumeration of `Φ.Ray` lifted to universe `u`. -/
@[expose] noncomputable def Fan.rayCardEquiv : ULift.{u} (Fin (Nat.card Φ.Ray)) ≃ Φ.Ray :=
  Equiv.ulift.trans (Finite.equivFin Φ.Ray).symm

/-- The boundary stratum ideal sheaf `⨆ ρ ∈ J, D_ρ` associated to a finite set `J` of rays. -/
@[expose] noncomputable def Fan.boundaryStratum (J : Finset Φ.Ray) :
    (Φ.finiteFanScheme R).IdealSheafData :=
  ⨆ ρ ∈ J, Φ.rayIdealSheaf R ρ

/-- The strict normal crossings datum on `Φ.finiteFanScheme R` indexed by
`ULift.{u} (Fin (Nat.card Φ.Ray))`. -/
@[expose] noncomputable def Fan.boundarySNCData : (Φ.finiteFanScheme R).SNCData where
  ι := ULift.{u} (Fin (Nat.card Φ.Ray))
  comp j := Φ.rayIdealSheaf R (Φ.rayCardEquiv j)

/-- The toric boundary divisor ideal sheaf on `Φ.finiteFanScheme R`, equal to the product of the
global ray ideal sheaves. -/
@[expose] noncomputable def Fan.boundaryIdealSheaf : (Φ.finiteFanScheme R).IdealSheafData :=
  (Φ.boundarySNCData R).divisor

/-- The rays of a cone `σ` belonging to a subset `J : Finset Φ.Ray`. -/
noncomputable def Fan.raySlice (J : Finset Φ.Ray) (σ : Φ.cones) [Fintype (ToricRay σ.val)] :
    Finset (ToricRay σ.val) :=
  letI := Classical.decEq Φ.Ray
  Finset.univ.filter fun τ : ToricRay σ.val ↦ Fan.Ray.ofToricRay Φ σ τ ∈ J

/-- When every ray in `J` lies in `σ`, `raySlice J σ` has the same cardinality as `J`. -/
theorem Fan.card_raySlice {J : Finset Φ.Ray} {σ : Φ.cones} [Fintype (ToricRay σ.val)]
    (h : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    (Φ.raySlice J σ).card = J.card := by
  classical
  refine Finset.card_bij (fun τ _ ↦ Fan.Ray.ofToricRay Φ σ τ)
    (fun τ hτ ↦ by simpa [Fan.raySlice] using hτ)
    (fun τ₁ _ τ₂ _ hτ ↦ ToricRay.toPointedCone_injective
      (by simpa [Fan.Ray.toCone_ofToricRay] using congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.val) hτ)) ?_
  intro ρ hρ
  refine ⟨ρ.toToricRay Φ σ (h ρ hρ), ?_, Fan.Ray.ofToricRay_toToricRay Φ ρ σ (h ρ hρ)⟩
  simp [Fan.raySlice, hρ, Fan.Ray.ofToricRay_toToricRay]

/-- On a cone containing every ray of `J`, `boundaryStratum R J` restricts to the supremum of
the corresponding chart ray ideals. -/
theorem Fan.comap_affineChartι_boundaryStratum_of_forall_le (J : Finset Φ.Ray) (σ : Φ.cones)
    [Fintype (ToricRay σ.val)] (h : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((⨆ τ ∈ Φ.raySlice J σ, rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ).map
          (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  classical
  rw [Fan.boundaryStratum]
  have hgc : (⨆ ρ ∈ J, Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) =
      ⨆ ρ ∈ J, (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) :=
    (Scheme.IdealSheafData.map_gc (Φ.affineChartι R σ)).l_iSup₂
      (f := fun ρ (_ : ρ ∈ J) ↦ Φ.rayIdealSheaf R ρ)
  let e := Scheme.IdealSheafData.equivOfIsAffine (X := affineChart R Φ.lattice σ.val)
  have he : Scheme.IdealSheafData.ofIdealTop
        ((⨆ τ ∈ Φ.raySlice J σ, rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ).map
          (Scheme.ΓSpecIso (.of _)).inv.hom) =
      ⨆ τ ∈ Φ.raySlice J σ, Scheme.IdealSheafData.ofIdealTop
        ((rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ).map
          (Scheme.ΓSpecIso (.of _)).inv.hom) := by
    simp_rw [Ideal.map_iSup, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply]
    exact map_iSup₂ e.symm.toOrderIso (fun τ _ ↦ _)
  rw [hgc, he]
  refine le_antisymm (iSup₂_le fun ρ hρ ↦ ?_) (iSup₂_le fun τ hτ ↦ ?_)
  · have hτ : ρ.toToricRay Φ σ (h ρ hρ) ∈ Φ.raySlice J σ := by
      simp [Fan.raySlice, hρ, Fan.Ray.ofToricRay_toToricRay]
    rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ (h ρ hρ)]
    exact le_iSup₂ (f := fun τ (_ : τ ∈ Φ.raySlice J σ) ↦ Scheme.IdealSheafData.ofIdealTop
      ((rayChartIdeal _ _ R τ).map (Scheme.ΓSpecIso (.of _)).inv.hom)) _ hτ
  · have hρ : Fan.Ray.ofToricRay Φ σ τ ∈ J := by simpa [Fan.raySlice] using hτ
    have hle : (Fan.Ray.ofToricRay Φ σ τ).toCone ≤ σ := Fan.Ray.toCone_ofToricRay_le Φ σ τ
    have heq : (Fan.Ray.ofToricRay Φ σ τ).toToricRay Φ σ hle = τ :=
      ToricRay.toPointedCone_injective ((Fan.Ray.toPointedCone_toToricRay Φ _ σ hle).trans
        (Fan.Ray.toCone_ofToricRay Φ σ τ))
    have hstep := le_iSup₂ (f := fun ρ' (_ : ρ' ∈ J) ↦
      (Φ.rayIdealSheaf R ρ').comap (Φ.affineChartι R σ)) _ hρ
    change (Φ.rayIdealSheaf R (Fan.Ray.ofToricRay Φ σ τ)).comap (Φ.affineChartι R σ) ≤ _ at hstep
    rwa [Φ.comap_affineChartι_rayIdealSheaf_of_le R _ σ hle, heq] at hstep

/-- On a cone omitting some ray of `J`, `boundaryStratum R J` restricts to `⊤`. -/
theorem Fan.comap_affineChartι_boundaryStratum_of_exists_not_le (J : Finset Φ.Ray) (σ : Φ.cones)
    (h : ∃ ρ ∈ J, ¬ ρ.toCone ≤ σ) :
    (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) = ⊤ := by
  obtain ⟨ρ, hρ, hnot⟩ := h
  have hle : Φ.rayIdealSheaf R ρ ≤ Φ.boundaryStratum R J :=
    le_biSup (fun ρ' ↦ Φ.rayIdealSheaf R ρ') hρ
  have hcomap := Scheme.IdealSheafData.comap_mono (Φ.affineChartι R σ) hle
  change (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) ≤
    (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) at hcomap
  rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ hnot, top_le_iff] at hcomap
  exact hcomap

/-- On any affine chart, the boundary divisor ideal sheaf restricts to the product of the chart's
ray ideals. -/
theorem Fan.comap_affineChartι_boundaryIdealSheaf (σ : Φ.cones) [Fintype (ToricRay σ.val)] :
    (Φ.boundaryIdealSheaf R).comap (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((∏ ρ : ToricRay σ.val,
          rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ρ).map
            (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  have hdiv : Φ.boundaryIdealSheaf R = ∏ ρ : Φ.Ray, Φ.rayIdealSheaf R ρ := by
    rw [Fan.boundaryIdealSheaf, Scheme.SNCData.divisor_def]
    exact Fintype.prod_equiv (Φ.rayCardEquiv)
      (fun j ↦ (Φ.boundarySNCData R).comp j) (fun ρ ↦ Φ.rayIdealSheaf R ρ) fun _ ↦ rfl
  rw [hdiv, Scheme.IdealSheafData.comap_prod,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ)]
  have hother : ∏ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ¬ ρ.toCone ≤ σ),
      (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) = ⊤ :=
    Finset.prod_eq_one fun ρ hρ ↦
      Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ (Finset.mem_filter.mp hρ).2
  rw [hother, ← Scheme.IdealSheafData.one_eq_top, mul_one]
  have hsub : ∏ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ),
      (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) =
      ∏ τ : ToricRay σ.val, Scheme.IdealSheafData.ofIdealTop
        ((rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ).map
          (Scheme.ΓSpecIso (.of _)).inv.hom) :=
    Finset.prod_bij (fun ρ hρ ↦ ρ.toToricRay Φ σ (Finset.mem_filter.mp hρ).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext <| Subtype.ext <| by
        simpa [Fan.Ray.toPointedCone_toToricRay] using
          congrArg (fun τ : ToricRay σ.val ↦ τ.toPointedCone) h)
      (fun τ _ ↦ ⟨Fan.Ray.ofToricRay Φ σ τ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fan.Ray.toCone_ofToricRay_le Φ σ τ⟩,
        ToricRay.toPointedCone_injective
          ((Fan.Ray.toPointedCone_toToricRay Φ _ σ _).trans (Fan.Ray.toCone_ofToricRay Φ σ τ))⟩)
      (fun ρ hρ ↦ Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ (Finset.mem_filter.mp hρ).2)
  have hmap_prod : Ideal.map (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).inv.hom
      (∏ τ : ToricRay σ.val, rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ) =
      ∏ τ : ToricRay σ.val, Ideal.map (Scheme.ΓSpecIso (.of _)).inv.hom
        (rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ) :=
    map_prod (Ideal.mapHom (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).inv.hom)
      (fun τ ↦ rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ) Finset.univ
  rw [hsub, hmap_prod, Scheme.IdealSheafData.ofIdealTop_prod]

/-- Pulling back `boundaryStratum R J` along a ring base change `R →+* S` yields
`boundaryStratum S J`. -/
theorem Fan.comap_finiteFanSchemeMap_boundaryStratum (S : Type u) [CommRing S] [Algebra R S]
    (J : Finset Φ.Ray) :
    (Φ.boundaryStratum R J).comap (Φ.finiteFanSchemeMap R S) = Φ.boundaryStratum S J := by
  rw [Fan.boundaryStratum, Fan.boundaryStratum]
  have hgc : (⨆ ρ ∈ J, Φ.rayIdealSheaf R ρ).comap (Φ.finiteFanSchemeMap R S) =
      ⨆ ρ ∈ J, (Φ.rayIdealSheaf R ρ).comap (Φ.finiteFanSchemeMap R S) :=
    (Scheme.IdealSheafData.map_gc (Φ.finiteFanSchemeMap R S)).l_iSup₂
      (f := fun ρ (_ : ρ ∈ J) ↦ Φ.rayIdealSheaf R ρ)
  rw [hgc]
  simp_rw [Φ.comap_finiteFanSchemeMap_rayIdealSheaf R S]

/-- Pulling back the toric boundary divisor along a ring base change yields the boundary divisor
over `S`. -/
theorem Fan.comap_finiteFanSchemeMap_boundaryIdealSheaf (S : Type u) [CommRing S] [Algebra R S] :
    (Φ.boundaryIdealSheaf R).comap (Φ.finiteFanSchemeMap R S) = Φ.boundaryIdealSheaf S := by
  rw [Fan.boundaryIdealSheaf, Fan.boundaryIdealSheaf, Scheme.SNCData.divisor_def,
    Scheme.SNCData.divisor_def, Scheme.IdealSheafData.comap_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    Φ.comap_finiteFanSchemeMap_rayIdealSheaf R S (Φ.rayCardEquiv j)

end StrataDivisor

section RegularMain

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

private lemma exists_sncData_stratum_comap (k : Type u) [Field k]
    (K : Finset (Φ.boundarySNCData k).ι) (hK : K.Nonempty) (σ : Φ.cones)
    (hσ : IsRegularCone i σ.val)
    (hle : ∀ j ∈ K, (Φ.rayCardEquiv j).toCone ≤ σ) [Fintype (ToricRay σ.val)]
    {l : ℕ} {b : Module.Basis (ToricRay σ.val ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ)))
    (e : Fin (Fintype.card (ToricRay σ.val)) ≃ ToricRay σ.val) :
    let Rσ : CommRingCat.{u} := .of (affineChartRing k Φ.lattice σ.val)
    let c : SmoothPair.AlgebraicChart k (algebraMap k Rσ)
        (∏ ρ : ToricRay σ.val, rayChartIdeal Φ.lattice hσ.toIsToricCone k ρ) :=
      regularAlgebraicChart k Φ.lattice hσ hb e
    ∃ K' : Finset c.sncData.ι, K'.Nonempty ∧ K'.card = K.card ∧
      ((Φ.boundarySNCData k).stratum K).comap (Φ.affineChartι k σ) = c.sncData.stratum K' := by
  classical
  intro Rσ c
  let f : K → c.sncData.ι := fun j ↦
    ⟨e.symm ((Φ.rayCardEquiv j.val).toToricRay Φ σ (hle j.val j.property))⟩
  have hf : Function.Injective f := fun j₁ j₂ hj ↦ Subtype.ext <| (Φ.rayCardEquiv).injective <|
    Subtype.ext <| Subtype.ext <| by
      have := congrArg (fun z : c.sncData.ι ↦ (e z.down).toPointedCone) hj
      simpa [f, Fan.Ray.toPointedCone_toToricRay] using this
  have hcomp_eq (j : (Φ.boundarySNCData k).ι) (hj : j ∈ K) :
      ((Φ.boundarySNCData k).comp j).comap (Φ.affineChartι k σ) =
        c.sncData.comp (f ⟨j, hj⟩) := by
    change (Φ.rayIdealSheaf k (Φ.rayCardEquiv j)).comap (Φ.affineChartι k σ) = _
    rw [Φ.comap_affineChartι_rayIdealSheaf_of_le k _ σ (hle j hj), c.sncData_comp]
    dsimp only [c, f, Rσ]
    rw [ideal_span_regularAlgebraicChart_boundaryCoord, Equiv.apply_symm_apply]
  have hstrat : ((Φ.boundarySNCData k).stratum K).comap (Φ.affineChartι k σ) =
      c.sncData.stratum (Finset.univ.image f) := by
    rw [Scheme.SNCData.stratum_def, Scheme.SNCData.stratum_def,
      (Scheme.IdealSheafData.map_gc (Φ.affineChartι k σ)).l_iSup₂
        (f := fun j (_ : j ∈ K) ↦ (Φ.boundarySNCData k).comp j)]
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun j' hj' ↦ ?_)
    · rw [hcomp_eq j hj]
      exact le_iSup₂ (f := fun i (_ : i ∈ Finset.univ.image f) ↦ c.sncData.comp i) _
        (Finset.mem_image_of_mem f (Finset.mem_univ (⟨j, hj⟩ : K)))
    · obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp hj'
      rw [← hcomp_eq j hj]
      exact le_iSup₂ (f := fun j' (_ : j' ∈ K) ↦
        ((Φ.boundarySNCData k).comp j').comap (Φ.affineChartι k σ)) _ hj
  exact ⟨Finset.univ.image f,
    ⟨f ⟨hK.choose, hK.choose_spec⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩,
    by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe], hstrat⟩

/-- Over any field `k`, the global boundary SNC datum on `Φ.finiteFanScheme k` is transverse. -/
theorem Fan.IsRegular.isTransverse_boundarySNCData (hΦ : Φ.IsRegular) (k : Type u) [Field k] :
    (Φ.boundarySNCData k).IsTransverse := by
  classical
  let _ := Fan.IsRegular.smooth_finiteFanSchemeToSpec k hΦ
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Φ.finiteFanSchemeToSpec k)
  rw [Scheme.SNCData.isTransverse_iff_stalkIdeal]
  intro K hK x hx
  obtain ⟨σ, y, hy⟩ := (Φ.affineChartOpenCover k).exists_eq x
  let σ₀ : Φ.cones := σ
  let y₀ : affineChart k Φ.lattice σ₀.val := y
  have hy₀ : Φ.affineChartι k σ₀ y₀ = x := hy
  subst hy₀
  have hy : y₀ ∈ (((Φ.boundarySNCData k).stratum K).comap (Φ.affineChartι k σ₀)).support := by
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap]; exact hx
  have hle : ∀ j ∈ K, (Φ.rayCardEquiv j).toCone ≤ σ₀ := fun j hj ↦ by
    by_contra hnot
    have hcom := Scheme.IdealSheafData.comap_mono (Φ.affineChartι k σ₀)
      (le_iSup₂ (f := fun j (_ : j ∈ K) ↦ (Φ.boundarySNCData k).comp j) _ hj)
    change (Φ.rayIdealSheaf k (Φ.rayCardEquiv j)).comap (Φ.affineChartι k σ₀) ≤ _ at hcom
    rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le k _ σ₀ hnot, top_le_iff] at hcom
    dsimp only at hcom
    rw [← Scheme.SNCData.stratum_def] at hcom
    rw [hcom, Scheme.IdealSheafData.support_top] at hy
    exact hy
  let hσ := Fan.isRegular_iff.mp hΦ σ₀.val σ₀.property
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  let _ := ToricRay.finite_of_fg hσ.fg
  let _ := Fintype.ofFinite (ToricRay σ₀.val)
  let e := (Fintype.equivFin (ToricRay σ₀.val)).symm
  let Rσ : CommRingCat.{u} := .of (affineChartRing k Φ.lattice σ₀.val)
  let c : SmoothPair.AlgebraicChart k (algebraMap k Rσ)
      (∏ ρ : ToricRay σ₀.val, rayChartIdeal Φ.lattice hσ.toIsToricCone k ρ) :=
    regularAlgebraicChart k Φ.lattice hσ hb e
  obtain ⟨K', hK', hcard, hstrat⟩ := exists_sncData_stratum_comap k K hK σ₀ hσ hle hb e
  have hy' : y₀ ∈ (c.sncData.stratum K').support := hstrat ▸ hy
  let sIso := (asIso ((Φ.affineChartι k σ₀).stalkMap y₀)).commRingCatIsoToRingEquiv
  have hid : (c.sncData.stratum K').stalkIdeal y₀ =
      (((Φ.boundarySNCData k).stratum K).stalkIdeal
        (Φ.affineChartι k σ₀ y₀)).map (sIso : _ →+* _) := by
    rw [← hstrat, Scheme.IdealSheafData.stalkIdeal_comap]; rfl
  have := c.isTransverse_sncData.isRegularLocalRing_quotient hK' hy'
  let qIso := Ideal.quotientEquiv _ _ sIso hid
  exact ⟨IsRegularLocalRing.of_ringEquiv qIso.symm, by
    rw [ringKrullDim_eq_of_ringEquiv sIso, c.isTransverse_sncData.ringKrullDim_stalk hK' hy',
      ← ringKrullDim_eq_of_ringEquiv qIso, hcard]⟩

/-- Over any field `k`, the boundary divisor of a regular fan is strict normal crossings. -/
theorem Fan.IsRegular.isStrictNormalCrossings_boundaryIdealSheaf (hΦ : Φ.IsRegular)
    (k : Type u) [Field k] :
    (Φ.boundaryIdealSheaf k).IsStrictNormalCrossings :=
  Scheme.IdealSheafData.isStrictNormalCrossings_iff.mpr
    ⟨Φ.boundarySNCData k, rfl,
      fun x _ ↦ (Fan.IsRegular.isRegular_finiteFanScheme k hΦ).isRegularLocalRing_stalk x,
      hΦ.isTransverse_boundarySNCData k⟩

end RegularMain

end TauCeti.Toric
