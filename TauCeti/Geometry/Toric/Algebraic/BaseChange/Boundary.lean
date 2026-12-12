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

## References

* W. Fulton, *Introduction to Toric Varieties*, §3.1.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.2 and 4.1.

Related prior formalization of global ray divisor ideal sheaves for regular fans over a field
appears in `QPainleve/Geometry/Toric/Fan/Boundary/Ideal.lean` in the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), constructed as reduced closures of
codimension-one points; the construction here instead glues the local ray ideals of
`TauCeti.Geometry.Toric.Algebraic.BaseChange.RayIdeal` directly over an arbitrary commutative
ring and finite fan, and proves strict normal crossings via `SmoothPair.AlgebraicChart`.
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
  -- Unfold `(Φ.affineChartOpenCover R).X` to `Spec (.of (affineChartRing ...))`.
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

private theorem comap_affineChartι_rayIdealSheaf (ρ : Φ.Ray) (σ : Φ.cones) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) = rayChartIdealSheafData Φ R ρ σ := by
  rw [← Φ.affineChartOpenCover_f R σ]
  exact Scheme.IdealSheafData.comap_glueOfLocallyDirected (Φ.affineChartOpenCover R)
    (rayChartIdealSheafData Φ R ρ) (rayChartIdealSheafData_compat Φ R ρ) σ

/-- On a chart containing a ray `ρ`, the inverse image of `rayIdealSheaf R ρ` is the chart ray
ideal. -/
theorem Fan.comap_affineChartι_rayIdealSheaf_of_le (ρ : Φ.Ray) (σ : Φ.cones)
    (h : ρ.toCone ≤ σ) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (ρ.toToricRay Φ σ h)).map
          (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  classical
  rw [comap_affineChartι_rayIdealSheaf]
  simp [rayChartIdealSheafData, rayChartIdealOnCone, h]

/-- On a chart not containing a ray `ρ`, the inverse image of `rayIdealSheaf R ρ` is `⊤`. -/
theorem Fan.comap_affineChartι_rayIdealSheaf_of_not_le (ρ : Φ.Ray) (σ : Φ.cones)
    (h : ¬ ρ.toCone ≤ σ) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) = ⊤ := by
  classical
  rw [comap_affineChartι_rayIdealSheaf]
  ext U : 2
  simp [rayChartIdealSheafData, rayChartIdealOnCone, h, Ideal.map_top]

/-- Pulling back a ray ideal sheaf along a ring base change `R →+* S` yields the ray ideal sheaf
over `S`. -/
@[simp]
theorem Fan.comap_finiteFanSchemeMap_rayIdealSheaf (S : Type u) [CommRing S] [Algebra R S]
    (ρ : Φ.Ray) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.finiteFanSchemeMap R S) = Φ.rayIdealSheaf S ρ := by
  classical
  refine (Scheme.IdealSheafData.eq_glueOfLocallyDirected_iff (Φ.affineChartOpenCover S)
    (rayChartIdealSheafData Φ S ρ) (rayChartIdealSheafData_compat Φ S ρ)).2 fun (σ : Φ.cones) ↦ ?_
  -- Unfold `(Φ.affineChartOpenCover S).X σ` and `.f σ` to `affineChart` and `Φ.affineChartι S σ`.
  change ((Φ.rayIdealSheaf R ρ).comap (Φ.finiteFanSchemeMap R S)).comap (Φ.affineChartι S σ) =
    rayChartIdealSheafData Φ S ρ σ
  rw [← Scheme.IdealSheafData.comap_comp,
    Φ.affineChartι_finiteFanSchemeMap R S σ, Scheme.IdealSheafData.comap_comp]
  by_cases h : ρ.toCone ≤ σ
  · rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ h, Spec.algebraMap,
      Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
      AddMonoidAlgebra.algebraMap_def,
      map_mapRingHom_rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (algebraMap R S) _]
    simp only [rayChartIdealSheafData, rayChartIdealOnCone, h, ↓reduceDIte]
  · rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ h, Scheme.IdealSheafData.comap_top]
    ext U : 2
    simp [rayChartIdealSheafData, rayChartIdealOnCone, h, Ideal.map_top]

end RaySheaf

section StrataDivisor

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) (R : Type u) [CommRing R]

/-- An enumeration of `Φ.Ray` lifted to universe `u`. -/
noncomputable def Fan.rayCardEquiv : ULift.{u} (Fin (Nat.card Φ.Ray)) ≃ Φ.Ray :=
  Equiv.ulift.trans (Finite.equivFin Φ.Ray).symm

/-- The boundary stratum ideal sheaf `⨆ ρ ∈ J, D_ρ` associated to a finite set `J` of rays. -/
noncomputable def Fan.boundaryStratum (J : Finset Φ.Ray) :
    (Φ.finiteFanScheme R).IdealSheafData :=
  ⨆ ρ ∈ J, Φ.rayIdealSheaf R ρ

/-- Definitional expansion of `Fan.boundaryStratum` as a supremum of ray ideal sheaves. -/
theorem Fan.boundaryStratum_def (J : Finset Φ.Ray) :
    Φ.boundaryStratum R J = ⨆ ρ ∈ J, Φ.rayIdealSheaf R ρ :=
  (rfl)

/-- Pulling back a boundary stratum along any scheme morphism distributes over its ray
components. -/
theorem Fan.comap_boundaryStratum {X : Scheme.{u}} (f : X ⟶ Φ.finiteFanScheme R)
    (J : Finset Φ.Ray) :
    (Φ.boundaryStratum R J).comap f = ⨆ ρ ∈ J, (Φ.rayIdealSheaf R ρ).comap f := by
  rw [Fan.boundaryStratum_def]
  exact (Scheme.IdealSheafData.map_gc f).l_iSup₂
    (f := fun ρ (_ : ρ ∈ J) ↦ Φ.rayIdealSheaf R ρ)

/-- The strict normal crossings datum on `Φ.finiteFanScheme R` indexed by
`ULift.{u} (Fin (Nat.card Φ.Ray))`. -/
-- Expose the body so that `(Φ.boundarySNCData R).ι` reduces to `ULift.{u} (Fin (Nat.card Φ.Ray))`
-- in importing modules, as in `SmoothPair.AlgebraicChart.sncData`.
@[expose] noncomputable def Fan.boundarySNCData : (Φ.finiteFanScheme R).SNCData where
  ι := ULift.{u} (Fin (Nat.card Φ.Ray))
  comp j := Φ.rayIdealSheaf R (Φ.rayCardEquiv j)

/-- The index type of `Fan.boundarySNCData`. -/
theorem Fan.boundarySNCData_ι :
    (Φ.boundarySNCData R).ι = ULift.{u} (Fin (Nat.card Φ.Ray)) :=
  (rfl)

/-- The `j`-th component of `Fan.boundarySNCData` is the ray ideal sheaf of `Φ.rayCardEquiv j`. -/
@[simp]
theorem Fan.boundarySNCData_comp (j : (Φ.boundarySNCData R).ι) :
    (Φ.boundarySNCData R).comp j = Φ.rayIdealSheaf R (Φ.rayCardEquiv j) :=
  (rfl)

/-- The SNC strata of `Fan.boundarySNCData` agree with `Fan.boundaryStratum` under
`Φ.rayCardEquiv`. -/
theorem Fan.boundarySNCData_stratum (K : Finset (Φ.boundarySNCData R).ι) :
    (Φ.boundarySNCData R).stratum K =
      Φ.boundaryStratum R (K.map Φ.rayCardEquiv.toEmbedding) := by
  rw [Scheme.SNCData.stratum_def, Fan.boundaryStratum_def, ← Finset.sup_eq_iSup,
    ← Finset.sup_eq_iSup]
  refine (Finset.sup_congr rfl fun j _ ↦ Φ.boundarySNCData_comp R j).trans ?_
  exact (Finset.sup_map K (Φ.rayCardEquiv.toEmbedding : (Φ.boundarySNCData R).ι ↪ Φ.Ray)
    (Φ.rayIdealSheaf R)).symm

/-- The toric boundary divisor ideal sheaf on `Φ.finiteFanScheme R`, equal to the product of the
global ray ideal sheaves. -/
noncomputable def Fan.boundaryIdealSheaf : (Φ.finiteFanScheme R).IdealSheafData :=
  (Φ.boundarySNCData R).divisor

/-- Definitional expansion of `Fan.boundaryIdealSheaf` as the divisor of `Fan.boundarySNCData`. -/
theorem Fan.boundaryIdealSheaf_def :
    Φ.boundaryIdealSheaf R = (Φ.boundarySNCData R).divisor :=
  (rfl)

/-- The toric boundary divisor ideal sheaf is the product of all global ray ideal sheaves. -/
theorem Fan.boundaryIdealSheaf_eq_prod [Fintype Φ.Ray] :
    Φ.boundaryIdealSheaf R = ∏ ρ : Φ.Ray, Φ.rayIdealSheaf R ρ := by
  rw [Fan.boundaryIdealSheaf_def, Scheme.SNCData.divisor_def]
  exact Fintype.prod_equiv Φ.rayCardEquiv
    (fun j ↦ (Φ.boundarySNCData R).comp j) (fun ρ ↦ Φ.rayIdealSheaf R ρ)
    fun j ↦ Φ.boundarySNCData_comp R j

/-- The rays of a cone `σ` belonging to a subset `J : Finset Φ.Ray`. -/
noncomputable def Fan.raySlice (J : Finset Φ.Ray) (σ : Φ.cones) [Fintype (ToricRay σ.val)] :
    Finset (ToricRay σ.val) :=
  letI := Classical.decEq Φ.Ray
  Finset.univ.filter fun τ : ToricRay σ.val ↦ Fan.Ray.ofToricRay Φ σ τ ∈ J

/-- A ray of `σ` belongs to `raySlice J σ` iff the corresponding fan ray belongs to `J`. -/
@[simp]
theorem Fan.mem_raySlice {J : Finset Φ.Ray} {σ : Φ.cones} [Fintype (ToricRay σ.val)]
    {τ : ToricRay σ.val} :
    τ ∈ Φ.raySlice J σ ↔ Fan.Ray.ofToricRay Φ σ τ ∈ J := by
  classical
  simp [Fan.raySlice]

/-- When every ray in `J` lies in `σ`, `raySlice J σ` has the same cardinality as `J`. -/
theorem Fan.card_raySlice {J : Finset Φ.Ray} {σ : Φ.cones} [Fintype (ToricRay σ.val)]
    (h : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    (Φ.raySlice J σ).card = J.card := by
  refine Finset.card_bij (fun τ _ ↦ Fan.Ray.ofToricRay Φ σ τ)
    (fun τ hτ ↦ (Φ.mem_raySlice).mp hτ)
    (fun _ _ _ _ hτ ↦ Fan.Ray.ofToricRay_injective Φ σ hτ) ?_
  intro ρ hρ
  exact ⟨ρ.toToricRay Φ σ (h ρ hρ), (Φ.mem_raySlice).mpr (by simpa using hρ),
    Fan.Ray.ofToricRay_toToricRay Φ ρ σ (h ρ hρ)⟩

private theorem ofIdealTop_map_biSup {A : Type u} [CommRing A] {ι : Type*} (s : Finset ι)
    (I : ι → Ideal A) :
    Scheme.IdealSheafData.ofIdealTop
        ((⨆ i ∈ s, I i).map (Scheme.ΓSpecIso (.of A)).inv.hom) =
      ⨆ i ∈ s, Scheme.IdealSheafData.ofIdealTop ((I i).map (Scheme.ΓSpecIso (.of A)).inv.hom) := by
  let e := Scheme.IdealSheafData.equivOfIsAffine (X := Spec (.of A))
  simp_rw [Ideal.map_iSup, ← Scheme.IdealSheafData.equivOfIsAffine_symm_apply]
  exact map_iSup₂ e.symm.toOrderIso (fun i _ ↦ _)

/-- On a cone containing every ray of `J`, `boundaryStratum R J` restricts to the supremum of
the corresponding chart ray ideals. -/
theorem Fan.comap_affineChartι_boundaryStratum_of_forall_le (J : Finset Φ.Ray) (σ : Φ.cones)
    [Fintype (ToricRay σ.val)] (h : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((⨆ τ ∈ Φ.raySlice J σ, rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ).map
          (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  classical
  rw [Φ.comap_boundaryStratum, ofIdealTop_map_biSup]
  refine le_antisymm (iSup₂_le fun ρ hρ ↦ ?_) (iSup₂_le fun τ hτ ↦ ?_)
  · rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ (h ρ hρ)]
    exact le_biSup (fun τ ↦ Scheme.IdealSheafData.ofIdealTop
      ((rayChartIdeal _ _ R τ).map (Scheme.ΓSpecIso (.of _)).inv.hom))
      ((Φ.mem_raySlice).mpr (by simpa using hρ))
  · have hρ : Fan.Ray.ofToricRay Φ σ τ ∈ J := (Φ.mem_raySlice).mp hτ
    have hle : (Fan.Ray.ofToricRay Φ σ τ).toCone ≤ σ := Fan.Ray.toCone_ofToricRay_le Φ σ τ
    have hstep := le_biSup (fun ρ' ↦ (Φ.rayIdealSheaf R ρ').comap (Φ.affineChartι R σ)) hρ
    rwa [Φ.comap_affineChartι_rayIdealSheaf_of_le R _ σ hle, Fan.Ray.toToricRay_ofToricRay] at hstep

/-- On a cone omitting some ray of `J`, `boundaryStratum R J` restricts to `⊤`. -/
theorem Fan.comap_affineChartι_boundaryStratum_of_exists_not_le (J : Finset Φ.Ray) (σ : Φ.cones)
    (h : ∃ ρ ∈ J, ¬ ρ.toCone ≤ σ) :
    (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) = ⊤ := by
  obtain ⟨ρ, hρ, hnot⟩ := h
  have hle : Φ.rayIdealSheaf R ρ ≤ Φ.boundaryStratum R J := by
    rw [Fan.boundaryStratum_def]
    exact le_biSup (fun ρ' ↦ Φ.rayIdealSheaf R ρ') hρ
  have hcomap : (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) ≤
      (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) :=
    Scheme.IdealSheafData.comap_mono (Φ.affineChartι R σ) hle
  rwa [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ hnot, top_le_iff] at hcomap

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
  rw [Φ.boundaryIdealSheaf_eq_prod R, Scheme.IdealSheafData.comap_prod,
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
      (fun _ h₁ _ h₂ h ↦ Fan.Ray.eq_of_toToricRay_eq Φ
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 h)
      (fun τ _ ↦ ⟨Fan.Ray.ofToricRay Φ σ τ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fan.Ray.toCone_ofToricRay_le Φ σ τ⟩,
        Fan.Ray.toToricRay_ofToricRay Φ σ τ⟩)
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
@[simp]
theorem Fan.comap_finiteFanSchemeMap_boundaryStratum (S : Type u) [CommRing S] [Algebra R S]
    (J : Finset Φ.Ray) :
    (Φ.boundaryStratum R J).comap (Φ.finiteFanSchemeMap R S) = Φ.boundaryStratum S J := by
  rw [Φ.comap_boundaryStratum, Fan.boundaryStratum_def]
  simp_rw [Φ.comap_finiteFanSchemeMap_rayIdealSheaf R S]

/-- Pulling back the boundary SNC datum along a ring base change `R →+* S` yields the boundary
SNC datum over `S`. -/
@[simp]
theorem Fan.comap_finiteFanSchemeMap_boundarySNCData (S : Type u) [CommRing S] [Algebra R S] :
    (Φ.boundarySNCData R).comap (Φ.finiteFanSchemeMap R S) = Φ.boundarySNCData S := by
  dsimp only [Scheme.SNCData.comap, Fan.boundarySNCData]
  congr 1
  funext j
  exact Φ.comap_finiteFanSchemeMap_rayIdealSheaf R S (Φ.rayCardEquiv j)

/-- Pulling back the toric boundary divisor along a ring base change yields the boundary divisor
over `S`. -/
@[simp]
theorem Fan.comap_finiteFanSchemeMap_boundaryIdealSheaf (S : Type u) [CommRing S] [Algebra R S] :
    (Φ.boundaryIdealSheaf R).comap (Φ.finiteFanSchemeMap R S) = Φ.boundaryIdealSheaf S := by
  rw [Fan.boundaryIdealSheaf_def, Fan.boundaryIdealSheaf_def, ← Scheme.SNCData.divisor_comap,
    Φ.comap_finiteFanSchemeMap_boundarySNCData]

end StrataDivisor

section RegularMain

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

private lemma exists_sncData_stratum_comap (k : Type u) [Field k]
    (K : Finset (Φ.boundarySNCData k).ι) (hK : K.Nonempty) (σ : Φ.cones)
    (hσ : IsRegularCone i σ.val)
    (hle : ∀ ρ ∈ K.map Φ.rayCardEquiv.toEmbedding, ρ.toCone ≤ σ) [Fintype (ToricRay σ.val)]
    {l : ℕ} {b : Module.Basis (ToricRay σ.val ⊕ Fin l) ℤ N}
    (hb : ∀ ρ, IsPrimitiveGenerator i ρ (b (Sum.inl ρ)))
    (e : Fin (Fintype.card (ToricRay σ.val)) ≃ ToricRay σ.val) :
    let Rσ : CommRingCat.{u} := .of (affineChartRing k Φ.lattice σ.val)
    let c : SmoothPair.AlgebraicChart k (algebraMap k Rσ)
        (∏ ρ : ToricRay σ.val, rayChartIdeal Φ.lattice hσ.toIsToricCone k ρ) :=
      regularAlgebraicChart k Φ.lattice hσ.toIsToricCone hb e
    ∃ K' : Finset c.sncData.ι, K'.Nonempty ∧ K'.card = K.card ∧
      ((Φ.boundarySNCData k).stratum K).comap (Φ.affineChartι k σ) = c.sncData.stratum K' := by
  classical
  intro Rσ c
  let J := K.map Φ.rayCardEquiv.toEmbedding
  let g : ToricRay σ.val ↪ c.sncData.ι :=
    ⟨fun τ ↦ ⟨e.symm τ⟩, fun _ _ h ↦ e.symm.injective (congrArg ULift.down h)⟩
  let K' : Finset c.sncData.ι := (Φ.raySlice J σ).map g
  have hcard : K'.card = K.card := by
    rw [Finset.card_map, Φ.card_raySlice hle]
    exact Finset.card_map (Φ.rayCardEquiv.toEmbedding : (Φ.boundarySNCData k).ι ↪ Φ.Ray)
  have hstrat : ((Φ.boundarySNCData k).stratum K).comap (Φ.affineChartι k σ) =
      c.sncData.stratum K' := by
    rw [Φ.boundarySNCData_stratum, Φ.comap_affineChartι_boundaryStratum_of_forall_le k J σ hle,
      ofIdealTop_map_biSup, Scheme.SNCData.stratum_def, ← Finset.sup_eq_iSup,
      ← Finset.sup_eq_iSup, Finset.sup_map]
    refine Finset.sup_congr rfl fun τ _ ↦ ?_
    dsimp only [Function.comp_apply]
    have hτ : Ideal.span {c.boundaryCoord (g τ).down} =
        rayChartIdeal Φ.lattice hσ.toIsToricCone k τ := by
      have h := ideal_span_regularAlgebraicChart_boundaryCoord k Φ.lattice hσ.toIsToricCone hb e
        (e.symm τ)
      rw [Equiv.apply_symm_apply] at h
      exact h
    rw [c.sncData_comp, hτ]
  exact ⟨K', Finset.card_pos.mp (hcard.symm ▸ hK.card_pos), hcard, hstrat⟩

/-- For a regular fan `Φ` and any field `k`, the global boundary SNC datum on
`Φ.finiteFanScheme k` is transverse. -/
theorem Fan.IsRegular.isTransverse_boundarySNCData (hΦ : Φ.IsRegular) (k : Type u) [Field k] :
    (Φ.boundarySNCData k).IsTransverse := by
  classical
  let _ := Fan.IsRegular.smooth_finiteFanSchemeToSpec k hΦ
  let _ := LocallyOfFiniteType.isLocallyNoetherian (Φ.finiteFanSchemeToSpec k)
  rw [Scheme.SNCData.isTransverse_iff_stalkIdeal]
  intro K hK x hx
  obtain ⟨σ₀, y₀, hy₀⟩ := Φ.exists_affineChartι_apply_eq k x
  subst hy₀
  let J := K.map Φ.rayCardEquiv.toEmbedding
  have hy : y₀ ∈ ((Φ.boundaryStratum k J).comap (Φ.affineChartι k σ₀)).support := by
    rw [← Φ.boundarySNCData_stratum, ← SetLike.mem_coe, Scheme.IdealSheafData.support_comap]
    exact hx
  have hle : ∀ ρ ∈ J, ρ.toCone ≤ σ₀ := fun ρ hρ ↦ by
    by_contra hnot
    have htop := Φ.comap_affineChartι_boundaryStratum_of_exists_not_le k J σ₀ ⟨ρ, hρ, hnot⟩
    rw [htop, Scheme.IdealSheafData.support_top] at hy
    exact hy
  let hσ := Fan.isRegular_iff.mp hΦ σ₀.val σ₀.property
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  let _ := ToricRay.finite_of_fg hσ.fg
  let _ := Fintype.ofFinite (ToricRay σ₀.val)
  let e := (Fintype.equivFin (ToricRay σ₀.val)).symm
  let Rσ : CommRingCat.{u} := .of (affineChartRing k Φ.lattice σ₀.val)
  let c : SmoothPair.AlgebraicChart k (algebraMap k Rσ)
      (∏ ρ : ToricRay σ₀.val, rayChartIdeal Φ.lattice hσ.toIsToricCone k ρ) :=
    regularAlgebraicChart k Φ.lattice hσ.toIsToricCone hb e
  obtain ⟨K', hK', hcard, hstrat⟩ := exists_sncData_stratum_comap k K hK σ₀ hσ hle hb e
  have hy' : y₀ ∈ (c.sncData.stratum K').support := by
    rw [← hstrat, ← SetLike.mem_coe, Scheme.IdealSheafData.support_comap]
    exact hx
  let sIso := (asIso ((Φ.affineChartι k σ₀).stalkMap y₀)).commRingCatIsoToRingEquiv
  have hid : (c.sncData.stratum K').stalkIdeal y₀ =
      (((Φ.boundarySNCData k).stratum K).stalkIdeal
        (Φ.affineChartι k σ₀ y₀)).map (sIso : _ →+* _) := by
    rw [← hstrat, Scheme.IdealSheafData.stalkIdeal_comap,
      CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom, asIso_hom]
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
    ⟨Φ.boundarySNCData k, Fan.boundaryIdealSheaf_def Φ k,
      fun x _ ↦ (Fan.IsRegular.isRegular_finiteFanScheme k hΦ).isRegularLocalRing_stalk x,
      hΦ.isTransverse_boundarySNCData k⟩

end RegularMain

end TauCeti.Toric
