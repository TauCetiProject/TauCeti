/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Recollement.TStructure
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Functor
import TauCeti.CategoryTheory.Adjunction.IsZero

/-!
# The heart of a glued t-structure

Let `i : Z ⥤ D` and `j : D ⥤ U` be triangulated functors in a recollement, with t-structures
`tZ` on `Z` and `tU` on `U`, and give `D` the glued t-structure. Each of the six functors of the
recollement induces a functor between the hearts, and the four adjunctions of the recollement
induce adjunctions `pj_! ⊣ pj^* ⊣ pj_*` and `pi^* ⊣ pi_* ⊣ pi^!` of these functors
(`Adjunction.heartFunctor`). This file proves the relations between them stated in
Proposition 1.4.17 of Beilinson, Bernstein and Deligne:

* the composites `pj^* ∘ pi_*`, `pi^* ∘ pj_!` and `pi^! ∘ pj_*` are zero;
* for an object `A` of the glued heart, the sequences
  `pj_! pj^* A ⟶ A ⟶ pi_* pi^* A ⟶ 0` and `0 ⟶ pi_* pi^! A ⟶ A ⟶ pj_* pj^* A`, built from the
  units and counits of the adjunctions on hearts, are exact;
* the essential image of `pi_*` consists of the objects `A` with `pj^* A = 0`.

For perverse sheaves on a space with a closed subspace and its open complement, the two sequences
exhibit `pi_* pi^* A` as a quotient and `pi_* pi^! A` as a subobject of `A` supported on the closed
part. These relations are the input for the intermediate extension `j_!*` and for the
classification of the simple objects of the glued heart.

Here `i = i_*`, `iL = i^*`, `iR = i^!`, `j = j^*`, `jL = j_!` and `jR = j_*`, and `p` denotes the
functor on hearts `Functor.heartFunctor`.

## Main results

* `TauCeti.CategoryTheory.Recollement.isZero_heartFunctor_j_obj_heartFunctor_i_obj`,
  `TauCeti.CategoryTheory.Recollement.isZero_heartFunctor_iL_obj_heartFunctor_jL_obj`,
  `TauCeti.CategoryTheory.Recollement.isZero_heartFunctor_iR_obj_heartFunctor_jR_obj`: the three
  vanishing composites.
* `TauCeti.CategoryTheory.Recollement.leftHeartShortComplex_exact`,
  `TauCeti.CategoryTheory.Recollement.epi_heartFunctor_unit_app_iL`: the sequence
  `pj_! pj^* A ⟶ A ⟶ pi_* pi^* A ⟶ 0` is exact.
* `TauCeti.CategoryTheory.Recollement.rightHeartShortComplex_exact`,
  `TauCeti.CategoryTheory.Recollement.mono_heartFunctor_counit_app_i`: the sequence
  `0 ⟶ pi_* pi^! A ⟶ A ⟶ pj_* pj^* A` is exact.
* `TauCeti.CategoryTheory.Recollement.isZero_heartFunctor_j_obj_iff`: `pj^* A` is zero if and only
  if `A` is in the essential image of `pi_*`.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Propositions 1.4.16 and 1.4.17, pp. 51-52.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

namespace TauCeti.CategoryTheory.Recollement

variable {Z D U : Type*} [Category* Z] [Category* D] [Category* U]
  [Preadditive Z] [Preadditive D] [Preadditive U]
  [HasZeroObject Z] [HasZeroObject D] [HasZeroObject U]
  [HasShift Z ℤ] [HasShift D ℤ] [HasShift U ℤ]
  [∀ n : ℤ, (shiftFunctor Z n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor U n).Additive]
  [Pretriangulated Z] [Pretriangulated D] [Pretriangulated U] [IsTriangulated D]
  {i : Z ⥤ D} {j : D ⥤ U} (r : Recollement i j)
  [i.CommShift ℤ] [i.IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated]
  (tZ : TStructure Z) (tU : TStructure U)

/-! ### The vanishing composites -/

/-- The composite `pj^* ∘ pi_*` of functors on hearts is zero. -/
theorem isZero_heartFunctor_j_obj_heartFunctor_i_obj (A : tZ.heart.FullSubcategory) :
    IsZero ((j.heartFunctor (r.gluedTStructure tZ tU) tU).obj
      ((i.heartFunctor tZ (r.gluedTStructure tZ tU)).obj A)) :=
  (tU.homologyZero.map_isZero (r.isZero_j_obj_i_obj A.obj)).of_iso
    ((i.heartFunctorCompIsoOfRightTExact j tZ (r.gluedTStructure tZ tU) tU).app A).symm

/-- The composite `pi^* ∘ pj_!` of functors on hearts is zero. -/
theorem isZero_heartFunctor_iL_obj_heartFunctor_jL_obj (B : tU.heart.FullSubcategory) :
    IsZero ((r.iL.heartFunctor (r.gluedTStructure tZ tU) tZ).obj
      ((r.jL.heartFunctor tU (r.gluedTStructure tZ tU)).obj B)) := by
  -- As left adjoints of triangulated functors, `iL` and `jL` are triangulated.
  let := r.adjI.adj₁.leftAdjointCommShift ℤ
  have := r.adjI.adj₁.commShift_of_rightAdjoint ℤ
  let := r.adjJ.adj₁.leftAdjointCommShift ℤ
  have := r.adjJ.adj₁.commShift_of_rightAdjoint ℤ
  exact (tZ.homologyZero.map_isZero (r.isZero_iL_obj_jL_obj B.obj)).of_iso
    ((r.jL.heartFunctorCompIsoOfRightTExact r.iL tU (r.gluedTStructure tZ tU) tZ).app B).symm

/-- The composite `pi^! ∘ pj_*` of functors on hearts is zero. -/
theorem isZero_heartFunctor_iR_obj_heartFunctor_jR_obj (B : tU.heart.FullSubcategory) :
    IsZero ((r.iR.heartFunctor (r.gluedTStructure tZ tU) tZ).obj
      ((r.jR.heartFunctor tU (r.gluedTStructure tZ tU)).obj B)) := by
  -- As right adjoints of triangulated functors, `iR` and `jR` are triangulated.
  let := r.adjI.adj₂.rightAdjointCommShift ℤ
  have := r.adjI.adj₂.commShift_of_leftAdjoint ℤ
  let := r.adjJ.adj₂.rightAdjointCommShift ℤ
  have := r.adjJ.adj₂.commShift_of_leftAdjoint ℤ
  exact (tZ.homologyZero.map_isZero (r.isZero_iR_obj_jR_obj B.obj)).of_iso
    ((r.jR.heartFunctorCompIsoOfLeftTExact r.iR tU (r.gluedTStructure tZ tU) tZ).app B)

/-! ### The essential image of `pi_*` -/

/-- **The kernel of `pj^*`.** An object `A` of the glued heart has `pj^* A = 0` if and only if it
is in the essential image of `pi_*`. -/
theorem isZero_heartFunctor_j_obj_iff (A : (r.gluedTStructure tZ tU).heart.FullSubcategory) :
    IsZero ((j.heartFunctor (r.gluedTStructure tZ tU) tU).obj A) ↔
      (i.heartFunctor tZ (r.gluedTStructure tZ tU)).essImage A := by
  refine ⟨fun h ↦ ?_, fun ⟨B, ⟨e⟩⟩ ↦
    (r.isZero_heartFunctor_j_obj_heartFunctor_i_obj tZ tU B).of_iso
      ((j.heartFunctor _ tU).mapIso e).symm⟩
  have := r.full_i
  have := r.faithful_i
  -- `j A` is zero, so `A` is `i z` for some `z`, which lies in the heart of `tZ` because
  -- `z ≅ iL (i z)` is `≤ 0` and `z ≅ iR (i z)` is `≥ 0`.
  have hj : IsZero (j.obj A.obj) :=
    (tU.heart.ι.map_isZero h).of_iso ((j.heartFunctorCompιIso _ tU).app A).symm
  obtain ⟨z, ⟨e⟩⟩ := (r.isZero_j_obj_iff A.obj).1 hj
  have : tZ.IsLE (r.iL.obj A.obj) 0 :=
    r.adjI.adj₁.isLE_obj_of_leftTExact (r.gluedTStructure tZ tU) tZ A.obj 0
  have : tZ.IsGE (r.iR.obj A.obj) 0 :=
    r.adjI.adj₂.isGE_obj_of_rightTExact tZ (r.gluedTStructure tZ tU) A.obj 0
  have hz : tZ.heart z := (tZ.mem_heart_iff z).2
    ⟨tZ.isLE_of_iso ((asIso (r.adjI.adj₁.counit.app z)).symm ≪≫ r.iL.mapIso e).symm 0,
      tZ.isGE_of_iso ((asIso (r.adjI.adj₂.unit.app z) : z ≅ _) ≪≫ r.iR.mapIso e).symm 0⟩
  exact ⟨⟨z, hz⟩, ⟨ObjectProperty.isoMk _
    ((i.heartFunctorCompιIso tZ (r.gluedTStructure tZ tU)).app ⟨z, hz⟩ ≪≫ e)⟩⟩

/-! ### The exact sequence `pj_! pj^* A ⟶ A ⟶ pi_* pi^* A ⟶ 0` -/

section Left

variable [r.iL.CommShift ℤ] [r.iL.IsTriangulated] [r.jL.CommShift ℤ] [r.jL.IsTriangulated]
  (A : (r.gluedTStructure tZ tU).heart.FullSubcategory)

/-- The counit `pj_! pj^* A ⟶ A` followed by the unit `A ⟶ pi_* pi^* A` is zero. -/
@[reassoc (attr := simp)]
theorem heartFunctor_counit_app_comp_unit_app_jL_iL :
    (r.adjJ.adj₁.heartFunctor tU (r.gluedTStructure tZ tU)).counit.app A ≫
      (r.adjI.adj₁.heartFunctor (r.gluedTStructure tZ tU) tZ).unit.app A = 0 :=
  (r.adjJ.adj₁.heartFunctor tU (r.gluedTStructure tZ tU)).eq_zero_of_isZero_right_obj
    (r.isZero_heartFunctor_j_obj_heartFunctor_i_obj tZ tU _) _

/-- The short complex `pj_! pj^* A ⟶ A ⟶ pi_* pi^* A` of the glued heart, given by the counit of
`pj_! ⊣ pj^*` and the unit of `pi^* ⊣ pi_*`. -/
noncomputable abbrev leftHeartShortComplex :
    ShortComplex (r.gluedTStructure tZ tU).heart.FullSubcategory :=
  ShortComplex.mk _ _ (r.heartFunctor_counit_app_comp_unit_app_jL_iL tZ tU A)

/-- The image under `H⁰` of the triangle `j_! j^* A ⟶ A ⟶ i_* i^* A ⟶ (j_! j^* A)⟦1⟧`. -/
private noncomputable abbrev leftHomologyZeroShortComplex :
    ShortComplex (r.gluedTStructure tZ tU).heart.FullSubcategory :=
  ShortComplex.mk ((r.gluedTStructure tZ tU).homologyZero.map (r.adjJ.adj₁.counit.app A.obj))
    ((r.gluedTStructure tZ tU).homologyZero.map (r.adjI.adj₁.unit.app A.obj)) (by
      -- The two morphisms are those of the distinguished triangle `r.leftTriangle.obj A.obj`.
      have h : r.adjJ.adj₁.counit.app A.obj ≫ r.adjI.adj₁.unit.app A.obj = 0 :=
        comp_distTriang_mor_zero₁₂ _ (r.leftTriangle_distinguished A.obj)
      rw [← Functor.map_comp, h, Functor.map_zero])

/-- `leftHomologyZeroShortComplex` is isomorphic to `leftHeartShortComplex`. -/
private noncomputable def leftHeartShortComplexIso :
    r.leftHomologyZeroShortComplex tZ tU A ≅ r.leftHeartShortComplex tZ tU A := by
  have := j.isLE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have := j.isGE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have hL : tZ.IsLE (r.iL.obj A.obj) 0 :=
    r.adjI.adj₁.isLE_obj_of_leftTExact (r.gluedTStructure tZ tU) tZ A.obj 0
  have := r.adjJ.adj₁.isLE_obj_of_leftTExact tU (r.gluedTStructure tZ tU) (j.obj A.obj) 0
  have := r.adjJ.adj₁.isLE_obj_of_leftTExact tU (r.gluedTStructure tZ tU)
    (tU.homologyZero.obj (j.obj A.obj)).obj 0
  have := i.isLE_obj tZ (r.gluedTStructure tZ tU) (r.iL.obj A.obj) 0
  have : (r.gluedTStructure tZ tU).IsLE ((r.iL ⋙ i).obj A.obj) 0 := this
  have := i.isLE_obj tZ (r.gluedTStructure tZ tU) (tZ.homologyZero.obj (r.iL.obj A.obj)).obj 0
  have := i.isGE_obj tZ (r.gluedTStructure tZ tU) (tZ.homologyZero.obj (r.iL.obj A.obj)).obj 0
  refine ShortComplex.isoMk
    ((r.gluedTStructure tZ tU).homologyZero.mapIso
      (r.jL.mapIso (asIso (tU.toHomologyZero (j.obj A.obj)))))
    ((r.gluedTStructure tZ tU).heartιCompHomologyZeroIso.app A)
    ((i.homologyZeroCompIsoOfRightTExact tZ (r.gluedTStructure tZ tU)).app
      ⟨r.iL.obj A.obj, hL.le⟩) ?_ ?_
  · refine ((r.gluedTStructure tZ tU).homologyZeroHomEquivOfIsLE (r.jL.obj (j.obj A.obj))
      A).injective ?_
    simp only [TStructure.homologyZeroHomEquivOfIsLE_apply,
      ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_hom, asIso_hom, Iso.app_hom,
      TStructure.heartιCompHomologyZeroIso_hom_app_hom]
    dsimp only [Functor.comp_obj, ObjectProperty.ι_obj]
    rw [← TStructure.toHomologyZero_naturality_assoc,
      Adjunction.toHomologyZero_heartFunctor_counit_app_hom, ← Functor.map_comp_assoc,
      TStructure.toHomologyZero_fromHomologyZero, CategoryTheory.Functor.map_id, Category.id_comp,
      TStructure.toHomologyZero_map_fromHomologyZero]
  · refine ((r.gluedTStructure tZ tU).homologyZeroHomEquivOfIsLE A.obj _).injective ?_
    simp only [TStructure.homologyZeroHomEquivOfIsLE_apply,
      ObjectProperty.FullSubcategory.comp_hom, Iso.app_hom,
      Functor.homologyZeroCompIsoOfRightTExact_hom_app,
      TStructure.heartιCompHomologyZeroIso_hom_app_hom,
      TStructure.toHomologyZero_fromHomologyZero_assoc]
    rw [← TStructure.toHomologyZero_naturality_assoc, ← TStructure.toHomologyZero_naturality,
      ← Adjunction.heartFunctor_unit_app_hom_fromHomologyZero_assoc,
      TStructure.fromHomologyZero_toHomologyZero]
    exact (Category.comp_id _).symm

/-- **The sequence `pj_! pj^* A ⟶ A ⟶ pi_* pi^* A` is exact** ([BBD][bbd-1982], 1.4.17), for the
counit of `pj_! ⊣ pj^*` and the unit of `pi^* ⊣ pi_*`. -/
theorem leftHeartShortComplex_exact : (r.leftHeartShortComplex tZ tU A).Exact :=
  -- By definition, the first two morphisms of `r.leftTriangle.obj A.obj` are the counit and the
  -- unit, so `H⁰` of its short complex is `leftHomologyZeroShortComplex`.
  ShortComplex.exact_of_iso (r.leftHeartShortComplexIso tZ tU A)
    ((r.gluedTStructure tZ tU).homologyZero.map_distinguished_exact _
      (r.leftTriangle_distinguished A.obj))

/-- **The unit `A ⟶ pi_* pi^* A` is an epimorphism** ([BBD][bbd-1982], 1.4.17): `pi^* A` is a
quotient of `A`. -/
instance epi_heartFunctor_unit_app_iL :
    Epi ((r.adjI.adj₁.heartFunctor (r.gluedTStructure tZ tU) tZ).unit.app A) := by
  have := j.isLE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have := r.adjJ.adj₁.isLE_obj_of_leftTExact tU (r.gluedTStructure tZ tU) (j.obj A.obj) 0
  have := (r.gluedTStructure tZ tU).epi_homologyZero_map_mor₂_of_isLE _
    (r.leftTriangle_distinguished A.obj) this
  exact ((ShortComplex.exact_and_epi_g_iff_of_iso (r.leftHeartShortComplexIso tZ tU A)).1
    ⟨(r.gluedTStructure tZ tU).homologyZero.map_distinguished_exact _
      (r.leftTriangle_distinguished A.obj), this⟩).2

end Left

/-! ### The exact sequence `0 ⟶ pi_* pi^! A ⟶ A ⟶ pj_* pj^* A` -/

section Right

variable (A : (r.gluedTStructure tZ tU).heart.FullSubcategory)

/-- The counit `pi_* pi^! A ⟶ A` followed by the unit `A ⟶ pj_* pj^* A` is zero. -/
@[reassoc (attr := simp)]
theorem heartFunctor_counit_app_comp_unit_app_i_j :
    (r.adjI.adj₂.heartFunctor tZ (r.gluedTStructure tZ tU)).counit.app A ≫
      (r.adjJ.adj₂.heartFunctor (r.gluedTStructure tZ tU) tU).unit.app A = 0 :=
  (r.adjJ.adj₂.heartFunctor (r.gluedTStructure tZ tU) tU).eq_zero_of_isZero_left_obj
    (r.isZero_heartFunctor_j_obj_heartFunctor_i_obj tZ tU _) _

/-- The short complex `pi_* pi^! A ⟶ A ⟶ pj_* pj^* A` of the glued heart, given by the counit of
`pi_* ⊣ pi^!` and the unit of `pj^* ⊣ pj_*`. -/
noncomputable abbrev rightHeartShortComplex :
    ShortComplex (r.gluedTStructure tZ tU).heart.FullSubcategory :=
  ShortComplex.mk _ _ (r.heartFunctor_counit_app_comp_unit_app_i_j tZ tU A)

/-- The image under `H⁰` of the triangle `i_* i^! A ⟶ A ⟶ j_* j^* A ⟶ (i_* i^! A)⟦1⟧`. -/
private noncomputable abbrev rightHomologyZeroShortComplex :
    ShortComplex (r.gluedTStructure tZ tU).heart.FullSubcategory :=
  ShortComplex.mk ((r.gluedTStructure tZ tU).homologyZero.map (r.adjI.adj₂.counit.app A.obj))
    ((r.gluedTStructure tZ tU).homologyZero.map (r.adjJ.adj₂.unit.app A.obj)) (by
      -- The two morphisms are those of the distinguished triangle `r.rightTriangle.obj A.obj`.
      have h : r.adjI.adj₂.counit.app A.obj ≫ r.adjJ.adj₂.unit.app A.obj = 0 :=
        comp_distTriang_mor_zero₁₂ _ (r.rightTriangle_distinguished A.obj)
      rw [← Functor.map_comp, h, Functor.map_zero])

/-- `rightHomologyZeroShortComplex` is isomorphic to `rightHeartShortComplex`. -/
private noncomputable def rightHeartShortComplexIso :
    r.rightHomologyZeroShortComplex tZ tU A ≅ r.rightHeartShortComplex tZ tU A := by
  have := j.isLE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have := j.isGE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have hR : tZ.IsGE (r.iR.obj A.obj) 0 :=
    r.adjI.adj₂.isGE_obj_of_rightTExact tZ (r.gluedTStructure tZ tU) A.obj 0
  have := i.isGE_obj tZ (r.gluedTStructure tZ tU) (r.iR.obj A.obj) 0
  have : (r.gluedTStructure tZ tU).IsGE ((r.iR ⋙ i).obj A.obj) 0 := this
  have := i.isLE_obj tZ (r.gluedTStructure tZ tU) (tZ.homologyZero.obj (r.iR.obj A.obj)).obj 0
  have := i.isGE_obj tZ (r.gluedTStructure tZ tU) (tZ.homologyZero.obj (r.iR.obj A.obj)).obj 0
  have := r.adjJ.adj₂.isGE_obj_of_rightTExact (r.gluedTStructure tZ tU) tU (j.obj A.obj) 0
  have : (r.gluedTStructure tZ tU).IsGE ((j ⋙ r.jR).obj A.obj) 0 := this
  have := r.adjJ.adj₂.isGE_obj_of_rightTExact (r.gluedTStructure tZ tU) tU
    (tU.homologyZero.obj (j.obj A.obj)).obj 0
  refine ShortComplex.isoMk
    ((i.homologyZeroCompIsoOfLeftTExact tZ (r.gluedTStructure tZ tU)).app
      ⟨r.iR.obj A.obj, hR.ge⟩).symm
    ((r.gluedTStructure tZ tU).heartιCompHomologyZeroIso.app A)
    ((r.gluedTStructure tZ tU).homologyZero.mapIso
      (r.jR.mapIso (asIso (tU.toHomologyZero (j.obj A.obj))))) ?_ ?_
  · rw [← Iso.eq_inv_comp]
    refine ((r.gluedTStructure tZ tU).homologyZeroHomEquivOfIsLE
      (i.obj (tZ.homologyZero.obj (r.iR.obj A.obj)).obj) A).injective ?_
    simp only [TStructure.homologyZeroHomEquivOfIsLE_apply,
      ObjectProperty.FullSubcategory.comp_hom, Iso.symm_inv, Iso.app_hom,
      Functor.homologyZeroCompIsoOfLeftTExact_hom_app,
      TStructure.heartιCompHomologyZeroIso_hom_app_hom]
    rw [Adjunction.toHomologyZero_heartFunctor_counit_app_hom,
      TStructure.fromHomologyZero_naturality]
    exact ((r.gluedTStructure tZ tU).toHomologyZero_map_fromHomologyZero_assoc
      (i.map (tZ.fromHomologyZero (r.iR.obj A.obj))) _).symm
  · have : (r.gluedTStructure tZ tU).IsGE ((𝟭 D).obj A.obj) 0 :=
      inferInstanceAs ((r.gluedTStructure tZ tU).IsGE A.obj 0)
    refine ((r.gluedTStructure tZ tU).homologyZeroHomEquivOfIsGE _
      (r.jR.obj (tU.homologyZero.obj (j.obj A.obj)).obj)).injective ?_
    simp only [TStructure.homologyZeroHomEquivOfIsGE_apply,
      ObjectProperty.FullSubcategory.comp_hom, Iso.app_hom, Functor.mapIso_hom, asIso_hom,
      TStructure.heartιCompHomologyZeroIso_hom_app_hom, Category.assoc]
    rw [Adjunction.heartFunctor_unit_app_hom_fromHomologyZero,
      TStructure.fromHomologyZero_naturality, TStructure.fromHomologyZero_naturality_assoc]
    -- The two sides differ only in writing `A.obj` as `(𝟭 D).obj A.obj`.
    rfl

/-- **The sequence `pi_* pi^! A ⟶ A ⟶ pj_* pj^* A` is exact** ([BBD][bbd-1982], 1.4.17), for the
counit of `pi_* ⊣ pi^!` and the unit of `pj^* ⊣ pj_*`. -/
theorem rightHeartShortComplex_exact : (r.rightHeartShortComplex tZ tU A).Exact :=
  -- By definition, the first two morphisms of `r.rightTriangle.obj A.obj` are the counit and the
  -- unit, so `H⁰` of its short complex is `rightHomologyZeroShortComplex`.
  ShortComplex.exact_of_iso (r.rightHeartShortComplexIso tZ tU A)
    ((r.gluedTStructure tZ tU).homologyZero.map_distinguished_exact _
      (r.rightTriangle_distinguished A.obj))

/-- **The counit `pi_* pi^! A ⟶ A` is a monomorphism** ([BBD][bbd-1982], 1.4.17): `pi^! A` is a
subobject of `A`. -/
instance mono_heartFunctor_counit_app_i :
    Mono ((r.adjI.adj₂.heartFunctor tZ (r.gluedTStructure tZ tU)).counit.app A) := by
  have := j.isGE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have := r.adjJ.adj₂.isGE_obj_of_rightTExact (r.gluedTStructure tZ tU) tU (j.obj A.obj) 0
  have := (r.gluedTStructure tZ tU).mono_homologyZero_map_mor₁_of_isGE _
    (r.rightTriangle_distinguished A.obj) this
  exact ((ShortComplex.exact_and_mono_f_iff_of_iso (r.rightHeartShortComplexIso tZ tU A)).1
    ⟨(r.gluedTStructure tZ tU).homologyZero.map_distinguished_exact _
      (r.rightTriangle_distinguished A.obj), this⟩).2

end Right

end TauCeti.CategoryTheory.Recollement
