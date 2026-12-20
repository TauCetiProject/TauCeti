/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.RegularChart
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray
public import TauCeti.Geometry.Toric.Algebraic.Fan.Point
import TauCeti.RingTheory.Ideal.Maps

/-!
# Toric boundary divisors and strict normal crossings

This file constructs the global ray ideal sheaves, boundary divisor, strict normal crossings datum,
and boundary strata on the toric scheme of a finite fan `Φ`. The relative and absolute strict
normal crossings theorems are in `Boundary.Strata`.

* `TauCeti.Toric.Fan.rayIdealSheaf`: the global ideal sheaf of a ray `ρ : Φ.Ray`, glued from its
  local ray ideals on cones containing `ρ` and `⊤` elsewhere.
* `TauCeti.Toric.Fan.boundaryIdealSheaf`, `TauCeti.Toric.Fan.boundarySNCData`, and
  `TauCeti.Toric.Fan.boundaryStratum`: the toric boundary ideal sheaf `⨅ ρ, D_ρ`, the boundary SNC
  datum, and boundary strata `D_J = ⨆ ρ ∈ J, D_ρ`, all stable under arbitrary ring base change.

## References

* W. Fulton, *Introduction to Toric Varieties*, §3.1.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.2 and 4.1.

Related prior formalization of global ray divisor ideal sheaves for regular fans over a field
appears in `QPainleve/Geometry/Toric/Fan/Boundary/Ideal.lean` in the QPainleve project
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0), constructed as reduced closures of
codimension-one points; the construction here instead glues the local ray ideals of
`TauCeti.Geometry.Toric.Algebraic.BaseChange.RayIdeal` directly over an arbitrary commutative
ring and finite fan.
-/

public section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

universe u

section RaySheaf

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) (R : Type u) [CommRing R]

/-- Ideal sheaves on the toric scheme agree if they agree on all affine cone charts. -/
theorem Fan.idealSheaf_ext_of_comap_affineChartι {I J : (Φ.finiteFanScheme R).IdealSheafData}
    (h : ∀ σ, I.comap (Φ.affineChartι R σ) = J.comap (Φ.affineChartι R σ)) : I = J := by
  refine Scheme.IdealSheafData.ext_of_comap_openCover (Φ.affineChartOpenCover R) fun σ ↦ ?_
  rw [Φ.affineChartOpenCover_f R σ]
  exact h σ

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
      let _ := (faceAffineChartRingMap R Φ.lattice hτσ).toRingHom.toAlgebra
      have : IsLocalization.Away (single (⟨m, hm⟩ : dualSemigroup Φ.lattice σ.val) (1 : R))
          (affineChartRing R Φ.lattice τ.val) := by
        rcases τ with ⟨τ, hτ⟩
        subst hτeq
        exact isLocalization_away_faceAffineChartRingMap_inf_ker R Φ.lattice
          (Φ.isToricCone σ.property).fg ⟨m, hm⟩
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem)
        (IsLocalization.Away.algebraMap_isUnit (S := affineChartRing R Φ.lattice τ.val)
          (single (⟨m, hm⟩ : dualSemigroup Φ.lattice σ.val) (1 : R)))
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
  rw [Scheme.IdealSheafData.comap_ofIdealSpec, CommRingCat.hom_ofHom,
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

/-- Pulling back the ideal sheaf of a chart ideal along coefficient change extends that ideal. -/
private theorem comap_chartIdealSheafData_algebraMap (S : Type u) [CommRing S] [Algebra R S]
    (σ : Φ.cones) (I : Ideal (affineChartRing R Φ.lattice σ.val)) :
    (Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of _)).inv.hom)).comap
        (Spec.algebraMap (affineChartRing R Φ.lattice σ.val)
          (affineChartRing S Φ.lattice σ.val)) =
      Scheme.IdealSheafData.ofIdealTop
        ((I.map (algebraMap (affineChartRing R Φ.lattice σ.val)
          (affineChartRing S Φ.lattice σ.val))).map (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  rw [Spec.algebraMap, Scheme.IdealSheafData.comap_ofIdealSpec,
    CommRingCat.hom_ofHom]

/-- Pulling back a ray ideal sheaf along a ring base change `R →+* S` yields the ray ideal sheaf
over `S`. -/
@[simp]
theorem Fan.comap_finiteFanSchemeMap_rayIdealSheaf (S : Type u) [CommRing S] [Algebra R S]
    (ρ : Φ.Ray) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.finiteFanSchemeMap R S) = Φ.rayIdealSheaf S ρ := by
  classical
  have hchart (σ : Φ.cones) :
      ((Φ.rayIdealSheaf R ρ).comap (Φ.finiteFanSchemeMap R S)).comap (Φ.affineChartι S σ) =
        rayChartIdealSheafData Φ S ρ σ := by
    rw [← Scheme.IdealSheafData.comap_comp,
      Φ.affineChartι_finiteFanSchemeMap R S σ, Scheme.IdealSheafData.comap_comp]
    by_cases h : ρ.toCone ≤ σ
    · rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ h,
        comap_chartIdealSheafData_algebraMap Φ R S σ,
        rayChartIdeal_map_algebraMap]
      simp only [rayChartIdealSheafData, rayChartIdealOnCone, h, ↓reduceDIte]
    · rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ h, Scheme.IdealSheafData.comap_top]
      ext U : 2
      simp [rayChartIdealSheafData, rayChartIdealOnCone, h, Ideal.map_top]
  refine (Scheme.IdealSheafData.eq_glueOfLocallyDirected_iff (Φ.affineChartOpenCover S)
    (rayChartIdealSheafData Φ S ρ) (rayChartIdealSheafData_compat Φ S ρ)).2 fun (σ : Φ.cones) ↦ ?_
  rw [Φ.affineChartOpenCover_f S σ]
  exact hchart σ

end RaySheaf

section StrataDivisor

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i) (R : Type u) [CommRing R]

/-- The boundary stratum ideal sheaf `⨆ ρ ∈ J, D_ρ` associated to a finite set `J` of rays. -/
noncomputable def Fan.boundaryStratum (J : Finset Φ.Ray) :
    (Φ.finiteFanScheme R).IdealSheafData :=
  ⨆ ρ ∈ J, Φ.rayIdealSheaf R ρ

/-- Definitional expansion of `Fan.boundaryStratum` as a supremum of ray ideal sheaves. -/
theorem Fan.boundaryStratum_def (J : Finset Φ.Ray) :
    Φ.boundaryStratum R J = ⨆ ρ ∈ J, Φ.rayIdealSheaf R ρ :=
  (rfl)

/-- The boundary stratum indexed by the empty set is the zero ideal sheaf. -/
@[simp]
theorem Fan.boundaryStratum_empty : Φ.boundaryStratum R ∅ = ⊥ := by
  rw [Fan.boundaryStratum_def, ← Finset.sup_eq_iSup, Finset.sup_empty]

/-- The boundary stratum indexed by a singleton is its ray ideal sheaf. -/
@[simp]
theorem Fan.boundaryStratum_singleton (ρ : Φ.Ray) :
    Φ.boundaryStratum R {ρ} = Φ.rayIdealSheaf R ρ := by
  rw [Fan.boundaryStratum_def, Finset.iSup_singleton]

/-- The boundary stratum indexed by two rays is the supremum of their ray ideal sheaves. -/
@[simp]
theorem Fan.boundaryStratum_pair [DecidableEq Φ.Ray] (ρ τ : Φ.Ray) :
    Φ.boundaryStratum R {ρ, τ} = Φ.rayIdealSheaf R ρ ⊔ Φ.rayIdealSheaf R τ := by
  rw [Fan.boundaryStratum_def, Finset.iSup_insert, Finset.iSup_singleton]

/-- Every ray ideal sheaf in `J` lies below the boundary stratum `boundaryStratum R J`. -/
theorem Fan.rayIdealSheaf_le_boundaryStratum {J : Finset Φ.Ray} {ρ : Φ.Ray} (hρ : ρ ∈ J) :
    Φ.rayIdealSheaf R ρ ≤ Φ.boundaryStratum R J := by
  rw [Fan.boundaryStratum_def]
  exact le_biSup (fun ρ' ↦ Φ.rayIdealSheaf R ρ') hρ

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

/-- The components of the boundary SNC datum are indexed by the rays of the fan. -/
noncomputable def Fan.boundarySNCIndexEquiv :
    (Φ.boundarySNCData R).ι ≃ Φ.Ray :=
  (Equiv.cast (Φ.boundarySNCData_ι R)).trans Φ.rayCardEquiv

@[simp] theorem Fan.boundarySNCIndexEquiv_apply (j : (Φ.boundarySNCData R).ι) :
    Φ.boundarySNCIndexEquiv R j = Φ.rayCardEquiv (cast (Φ.boundarySNCData_ι R) j) := by
  simp only [Fan.boundarySNCIndexEquiv, Equiv.trans_apply, Equiv.cast_apply]

/-- The `j`-th component of the boundary SNC datum is the ideal sheaf of its corresponding ray. -/
@[simp]
theorem Fan.boundarySNCData_comp (j : (Φ.boundarySNCData R).ι) :
    (Φ.boundarySNCData R).comp j = Φ.rayIdealSheaf R (Φ.boundarySNCIndexEquiv R j) :=
  (rfl)

/-- The SNC strata of `Fan.boundarySNCData` agree with `Fan.boundaryStratum` under
`Fan.boundarySNCIndexEquiv`. -/
theorem Fan.boundarySNCData_stratum (K : Finset (Φ.boundarySNCData R).ι) :
    (Φ.boundarySNCData R).stratum K =
      Φ.boundaryStratum R (K.map (Φ.boundarySNCIndexEquiv R).toEmbedding) := by
  rw [Scheme.SNCData.stratum_def, Fan.boundaryStratum_def, ← Finset.sup_eq_iSup,
    ← Finset.sup_eq_iSup]
  refine (Finset.sup_congr rfl fun j _ ↦ Φ.boundarySNCData_comp R j).trans ?_
  exact (Finset.sup_map K (Φ.boundarySNCIndexEquiv R).toEmbedding (Φ.rayIdealSheaf R)).symm

/-- The divisor of `Fan.boundarySNCData` is the product of all global ray ideal sheaves. -/
theorem Fan.boundarySNCData_divisor [Fintype Φ.Ray] :
    (Φ.boundarySNCData R).divisor = ∏ ρ : Φ.Ray, Φ.rayIdealSheaf R ρ := by
  rw [Scheme.SNCData.divisor_def]
  exact Fintype.prod_equiv (Φ.boundarySNCIndexEquiv R)
    (fun j ↦ (Φ.boundarySNCData R).comp j) (fun ρ ↦ Φ.rayIdealSheaf R ρ)
    fun j ↦ Φ.boundarySNCData_comp R j

/-- The toric boundary ideal sheaf on `Φ.finiteFanScheme R`, defined as the intersection of all
global ray ideal sheaves. On a regular fan this agrees with the product of the ray ideal sheaves
(`Fan.IsRegular.boundaryIdealSheaf_eq_prod`). -/
noncomputable def Fan.boundaryIdealSheaf : (Φ.finiteFanScheme R).IdealSheafData :=
  ⨅ ρ : Φ.Ray, Φ.rayIdealSheaf R ρ

/-- Definitional expansion of `Fan.boundaryIdealSheaf` as the intersection of all global ray ideal
sheaves. -/
theorem Fan.boundaryIdealSheaf_def :
    Φ.boundaryIdealSheaf R = ⨅ ρ : Φ.Ray, Φ.rayIdealSheaf R ρ :=
  (rfl)

/-- On a cone containing every ray of `J`, `boundaryStratum R J` restricts to the supremum of
the corresponding chart ray ideals. -/
theorem Fan.comap_affineChartι_boundaryStratum_of_forall_le (J : Finset Φ.Ray) (σ : Φ.cones)
    (h : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((⨆ τ ∈ Φ.raySlice J σ, rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ).map
          (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  classical
  rw [Φ.comap_boundaryStratum]
  simp_rw [Ideal.map_iSup, Scheme.IdealSheafData.ofIdealTop_iSup]
  refine le_antisymm (iSup₂_le fun ρ hρ ↦ ?_) (iSup₂_le fun τ hτ ↦ ?_)
  · rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ (h ρ hρ)]
    exact le_biSup (fun τ ↦ Scheme.IdealSheafData.ofIdealTop
      ((rayChartIdeal _ _ R τ).map (Scheme.ΓSpecIso (.of _)).inv.hom))
      ((Φ.mem_raySlice).mpr (by simpa using hρ))
  · have hρ : Fan.Ray.ofToricRay Φ σ τ ∈ J := (Φ.mem_raySlice).mp hτ
    have hle : (Fan.Ray.ofToricRay Φ σ τ).toCone ≤ σ := Fan.Ray.toCone_ofToricRay_le Φ σ τ
    have hstep := le_biSup (fun ρ' ↦ (Φ.rayIdealSheaf R ρ').comap (Φ.affineChartι R σ)) hρ
    rwa [Φ.comap_affineChartι_rayIdealSheaf_of_le R _ σ hle,
      Fan.Ray.toToricRay_ofToricRay Φ σ τ hle] at hstep

open _root_.AlgebraicGeometry.Scheme in
theorem Fan.comap_boundaryStratum_ne_top [Nontrivial R] (J : Finset Φ.Ray) (σ : Φ.cones)
    (hσ : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) ≠ ⊤ := by
  rw [Φ.comap_affineChartι_boundaryStratum_of_forall_le R J σ hσ]
  intro h
  exact biSup_rayChartIdeal_ne_top Φ.lattice (Φ.isToricCone σ.property) R _
    (IdealSheafData.ofIdealSpec_injective (h.trans IdealSheafData.ofIdealSpec_top.symm))

open _root_.AlgebraicGeometry.Scheme in
theorem Fan.comap_rayIdealSheaf_ne_top [Nontrivial R] (ρ : Φ.Ray) :
    (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R ρ.toCone) ≠ ⊤ := by
  simpa only [Φ.boundaryStratum_singleton] using
    Φ.comap_boundaryStratum_ne_top R {ρ} ρ.toCone (by simp)

/-- Over a nontrivial ring, every ray ideal sheaf `Φ.rayIdealSheaf R ρ` is proper. -/
theorem Fan.rayIdealSheaf_ne_top [Nontrivial R] (ρ : Φ.Ray) :
    Φ.rayIdealSheaf R ρ ≠ ⊤ := fun htop ↦
  Φ.comap_rayIdealSheaf_ne_top R ρ <| by rw [htop, Scheme.IdealSheafData.comap_top]

/-- Over a nontrivial ring, distinct rays define distinct global ray ideal sheaves. -/
theorem Fan.rayIdealSheaf_injective [Nontrivial R] :
    Function.Injective (Φ.rayIdealSheaf R) := fun ρ₁ ρ₂ h ↦ by
  have hle {a b : Φ.Ray} (hab : Φ.rayIdealSheaf R a = Φ.rayIdealSheaf R b) :
      b.toCone ≤ a.toCone := by_contra fun hnot ↦
    Φ.comap_rayIdealSheaf_ne_top R a <| by
      rw [hab, Φ.comap_affineChartι_rayIdealSheaf_of_not_le R b a.toCone hnot]
  exact Subtype.ext (le_antisymm (hle h.symm) (hle h))

/-- On a cone omitting some ray of `J`, `boundaryStratum R J` restricts to `⊤`. -/
theorem Fan.comap_affineChartι_boundaryStratum_of_exists_not_le (J : Finset Φ.Ray) (σ : Φ.cones)
    (h : ∃ ρ ∈ J, ¬ ρ.toCone ≤ σ) :
    (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) = ⊤ := by
  obtain ⟨ρ, hρ, hnot⟩ := h
  have hcomap : (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) ≤
      (Φ.boundaryStratum R J).comap (Φ.affineChartι R σ) :=
    Scheme.IdealSheafData.comap_mono (Φ.affineChartι R σ) (Φ.rayIdealSheaf_le_boundaryStratum R hρ)
  rwa [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ hnot, top_le_iff] at hcomap

/-- On any affine chart, the toric boundary ideal sheaf restricts to the intersection of the
chart's ray ideals. -/
theorem Fan.comap_affineChartι_boundaryIdealSheaf (σ : Φ.cones) :
    (Φ.boundaryIdealSheaf R).comap (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((⨅ ρ : ToricRay σ.val,
          rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ρ).map
            (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  classical
  let e :=
    (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).symm.commRingCatIsoToRingEquiv
  have he : (e : affineChartRing R Φ.lattice σ.val →+* _) =
      (Scheme.ΓSpecIso (.of _)).inv.hom := by
    rw [Iso.commRingCatIsoToRingEquiv_toRingHom, Iso.symm_hom]
  rw [Fan.boundaryIdealSheaf_def, Scheme.IdealSheafData.comap_iInf_of_isOpenImmersion,
    ← he, ← Ideal.comap_symm e, Ideal.comap_iInf,
    Scheme.IdealSheafData.ofIdealTop_iInf]
  simp_rw [Ideal.comap_symm e, he]
  refine le_antisymm (le_iInf fun τ ↦ ?_) (le_iInf fun ρ ↦ ?_)
  · have hle : (Fan.Ray.ofToricRay Φ σ τ).toCone ≤ σ := Fan.Ray.toCone_ofToricRay_le Φ σ τ
    exact (iInf_le _ (Fan.Ray.ofToricRay Φ σ τ)).trans_eq
      (by rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R _ σ hle,
        Fan.Ray.toToricRay_ofToricRay Φ σ τ hle])
  · by_cases h : ρ.toCone ≤ σ
    · rw [Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ σ h]
      exact iInf_le _ (ρ.toToricRay Φ σ h)
    · rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ h]
      exact le_top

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

/-- Pulling back the toric boundary ideal sheaf along a ring base change yields the boundary ideal
sheaf over `S`. -/
@[simp]
theorem Fan.comap_finiteFanSchemeMap_boundaryIdealSheaf (S : Type u) [CommRing S] [Algebra R S] :
    (Φ.boundaryIdealSheaf R).comap (Φ.finiteFanSchemeMap R S) = Φ.boundaryIdealSheaf S := by
  have hchart (σ : Φ.cones) :
      ((Φ.boundaryIdealSheaf R).comap (Φ.finiteFanSchemeMap R S)).comap (Φ.affineChartι S σ) =
        (Φ.boundaryIdealSheaf S).comap (Φ.affineChartι S σ) := by
    rw [← Scheme.IdealSheafData.comap_comp,
      Φ.affineChartι_finiteFanSchemeMap R S σ, Scheme.IdealSheafData.comap_comp,
      Φ.comap_affineChartι_boundaryIdealSheaf R σ, Φ.comap_affineChartι_boundaryIdealSheaf S σ,
      comap_chartIdealSheafData_algebraMap Φ R S σ, AddMonoidAlgebra.algebraMap_def,
      map_mapRingHom_iInf_rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R (algebraMap R S)]
  exact Φ.idealSheaf_ext_of_comap_affineChartι S hchart

end StrataDivisor

/-- The toric boundary of the rank-zero torus `pointFan` is empty (`⊤`). -/
@[simp] theorem boundaryIdealSheaf_pointFan (R : Type) [CommRing R] :
    pointFan.boundaryIdealSheaf R = ⊤ :=
  by simp [Fan.boundaryIdealSheaf_def]

section RegularMain

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

/-- On the affine chart of a regular cone, the boundary ideal sheaf restricts to the product of
the chart's ray ideals. -/
theorem Fan.comap_affineChartι_boundaryIdealSheaf_of_isRegularCone (Φ : Fan i) (R : Type u)
    [CommRing R] (σ : Φ.cones) (hσ : IsRegularCone i σ.val) [Fintype (ToricRay σ.val)] :
    (Φ.boundaryIdealSheaf R).comap (Φ.affineChartι R σ) =
      Scheme.IdealSheafData.ofIdealTop
        ((∏ ρ : ToricRay σ.val,
          rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ρ).map
            (Scheme.ΓSpecIso (.of _)).inv.hom) := by
  rw [Φ.comap_affineChartι_boundaryIdealSheaf R σ, hσ.iInf_rayChartIdeal_eq_prod R Φ.lattice]

/-- On a regular fan, the toric boundary ideal sheaf equals the product of all global ray ideal
sheaves. -/
theorem Fan.IsRegular.boundaryIdealSheaf_eq_prod (hΦ : Φ.IsRegular) (R : Type u) [CommRing R]
    [Fintype Φ.Ray] :
    Φ.boundaryIdealSheaf R = ∏ ρ : Φ.Ray, Φ.rayIdealSheaf R ρ := by
  classical
  have hchart (σ : Φ.cones) :
      (Φ.boundaryIdealSheaf R).comap (Φ.affineChartι R σ) =
        (∏ ρ : Φ.Ray, Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) := by
    let _ := ToricRay.finite_of_fg (Φ.isToricCone σ.property).fg
    let _ := Fintype.ofFinite (ToricRay σ.val)
    have hfilter := Finset.prod_filter_of_ne (s := Finset.univ)
      (f := fun ρ ↦ (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ))
      (p := fun ρ ↦ ρ.toCone ≤ σ) fun ρ _ hρ ↦ by
        by_contra hle
        exact hρ (by rw [Φ.comap_affineChartι_rayIdealSheaf_of_not_le R ρ σ hle,
          Scheme.IdealSheafData.one_eq_top])
    rw [Φ.comap_affineChartι_boundaryIdealSheaf_of_isRegularCone R σ
      (Fan.isRegular_iff.mp hΦ σ.val σ.property), Scheme.IdealSheafData.comap_prod, ← hfilter]
    have hsub : ∏ ρ ∈ Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ),
        (Φ.rayIdealSheaf R ρ).comap (Φ.affineChartι R σ) =
        ∏ τ : ToricRay σ.val, Scheme.IdealSheafData.ofIdealTop
          ((rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R τ).map
            (Scheme.ΓSpecIso (.of _)).inv.hom) := by
      rw [Finset.prod_subtype (Finset.univ.filter (fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ))
        (p := fun ρ : Φ.Ray ↦ ρ.toCone ≤ σ) (fun _ ↦ by simp)]
      exact Fintype.prod_equiv (Φ.rayEquiv σ) _ _ fun ρ ↦ by
        simpa [Fan.rayEquiv_apply] using
          Φ.comap_affineChartι_rayIdealSheaf_of_le R ρ.val σ ρ.property
    rw [hsub, Ideal.map_finset_prod, Scheme.IdealSheafData.ofIdealTop_prod]
  exact Φ.idealSheaf_ext_of_comap_affineChartι R hchart

/-- On a regular fan, the toric boundary ideal sheaf equals the divisor of `Fan.boundarySNCData`. -/
theorem Fan.IsRegular.boundaryIdealSheaf_eq_boundarySNCData_divisor (hΦ : Φ.IsRegular)
    (R : Type u) [CommRing R] :
    Φ.boundaryIdealSheaf R = (Φ.boundarySNCData R).divisor := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [hΦ.boundaryIdealSheaf_eq_prod R, Φ.boundarySNCData_divisor R]

end RegularMain

end TauCeti.Toric
