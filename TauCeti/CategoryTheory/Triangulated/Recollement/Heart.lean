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
  exact (r.adjJ.adj₁.heartFunctor tU _).isZero_comp_left_obj (r.adjI.adj₁.heartFunctor _ tZ)
    (r.isZero_heartFunctor_j_obj_heartFunctor_i_obj tZ tU) B

/-- The composite `pi^! ∘ pj_*` of functors on hearts is zero. -/
theorem isZero_heartFunctor_iR_obj_heartFunctor_jR_obj (B : tU.heart.FullSubcategory) :
    IsZero ((r.iR.heartFunctor (r.gluedTStructure tZ tU) tZ).obj
      ((r.jR.heartFunctor tU (r.gluedTStructure tZ tU)).obj B)) :=
  (r.adjJ.adj₂.heartFunctor (r.gluedTStructure tZ tU) tU).isZero_comp_right_obj
    (r.adjI.adj₂.heartFunctor tZ (r.gluedTStructure tZ tU))
    (r.isZero_heartFunctor_j_obj_heartFunctor_i_obj tZ tU) B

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

/-- `H⁰` of the short complex of the triangle `j_! j^* A ⟶ A ⟶ i_* i^* A ⟶ (j_! j^* A)⟦1⟧` is
isomorphic to `leftHeartShortComplex`. -/
private noncomputable def leftHeartShortComplexIso :
    (shortComplexOfDistTriangle _ (r.leftTriangle_distinguished A.obj)).map
        (r.gluedTStructure tZ tU).homologyZero ≅
      r.leftHeartShortComplex tZ tU A := by
  have := j.isLE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have := j.isGE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have hL : tZ.IsLE (r.iL.obj A.obj) 0 :=
    r.adjI.adj₁.isLE_obj_of_leftTExact (r.gluedTStructure tZ tU) tZ A.obj 0
  -- In each square, `simp` rewrites the unit or counit on hearts by
  -- `Adjunction.heartFunctor_unit_app` or `Adjunction.heartFunctor_counit_app`. The isomorphisms
  -- left over then cancel, but `simp` cannot cancel them: the objects of the triangle and of the
  -- unit and counit are written `(F ⋙ G).obj _` and `(𝟭 _).obj _`, so the remaining goal matches
  -- `Iso.inv_hom_id_assoc` and its variants only up to unfolding `Functor.comp_obj` and
  -- `Functor.id_obj`, which `exact` does.
  refine ShortComplex.isoMk
    ((r.gluedTStructure tZ tU).homologyZero.mapIso
      (r.jL.mapIso (asIso (tU.fromHomologyZero (j.obj A.obj))))).symm
    ((r.gluedTStructure tZ tU).heartιCompHomologyZeroIso.app A)
    ((i.homologyZeroCompIsoOfRightTExact tZ (r.gluedTStructure tZ tU)).app
      ⟨r.iL.obj A.obj, hL.le⟩) ?_ ?_
  · -- The counit of `pj_! ⊣ pj^*` is `H⁰` of `jL (H⁰ (j A)) ⟶ jL (j A) ⟶ A`, and
    -- `j A ⟶ H⁰ (j A) ⟶ j A` is the identity since `j A` is in the heart.
    simp only [ShortComplex.map_f, shortComplexOfDistTriangle_f, leftTriangle_obj_mor₁, Iso.app_hom,
      Adjunction.heartFunctor_counit_app, Functor.map_comp, Category.assoc]
    -- The isomorphisms cancel, up to unfolding `Functor.comp_obj` and `Functor.id_obj` (see above).
    exact Iso.inv_hom_id_assoc ((r.gluedTStructure tZ tU).homologyZero.mapIso
      (r.jL.mapIso (asIso (tU.fromHomologyZero (j.obj A.obj))))) _
  · -- The unit of `pi^* ⊣ pi_*` is `H⁰` of `A ⟶ i (iL A) ⟶ i (H⁰ (iL A))`.
    simp only [ShortComplex.map_g, shortComplexOfDistTriangle_g, leftTriangle_obj_mor₂, Iso.app_hom,
      Functor.homologyZeroCompIsoOfRightTExact_hom_app, Adjunction.heartFunctor_unit_app,
      Functor.map_comp]
    -- The isomorphisms cancel, up to unfolding `Functor.comp_obj` and `Functor.id_obj` (see above).
    exact Iso.hom_inv_id_app_assoc (r.gluedTStructure tZ tU).heartιCompHomologyZeroIso A _

/-- **The sequence `pj_! pj^* A ⟶ A ⟶ pi_* pi^* A` is exact** ([BBD][bbd-1982], 1.4.17), for the
counit of `pj_! ⊣ pj^*` and the unit of `pi^* ⊣ pi_*`. -/
theorem leftHeartShortComplex_exact : (r.leftHeartShortComplex tZ tU A).Exact :=
  ShortComplex.exact_of_iso (r.leftHeartShortComplexIso tZ tU A)
    ((r.gluedTStructure tZ tU).homologyZero.map_distinguished_exact _
      (r.leftTriangle_distinguished A.obj))

omit [r.jL.CommShift ℤ] [r.jL.IsTriangulated] in
/-- **The unit `A ⟶ pi_* pi^* A` is an epimorphism** ([BBD][bbd-1982], 1.4.17): `pi^* A` is a
quotient of `A`. -/
instance epi_heartFunctor_unit_app_iL :
    Epi ((r.adjI.adj₁.heartFunctor (r.gluedTStructure tZ tU) tZ).unit.app A) := by
  -- As the left adjoint of a triangulated functor, `jL` is triangulated.
  let := r.adjJ.adj₁.leftAdjointCommShift ℤ
  have := r.adjJ.adj₁.commShift_of_rightAdjoint ℤ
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

/-- `H⁰` of the short complex of the triangle `i_* i^! A ⟶ A ⟶ j_* j^* A ⟶ (i_* i^! A)⟦1⟧` is
isomorphic to `rightHeartShortComplex`. -/
private noncomputable def rightHeartShortComplexIso :
    (shortComplexOfDistTriangle _ (r.rightTriangle_distinguished A.obj)).map
        (r.gluedTStructure tZ tU).homologyZero ≅
      r.rightHeartShortComplex tZ tU A := by
  have := j.isLE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have := j.isGE_obj (r.gluedTStructure tZ tU) tU A.obj 0
  have hR : tZ.IsGE (r.iR.obj A.obj) 0 :=
    r.adjI.adj₂.isGE_obj_of_rightTExact tZ (r.gluedTStructure tZ tU) A.obj 0
  -- In each square, `simp` rewrites the unit or counit on hearts by
  -- `Adjunction.heartFunctor_unit_app` or `Adjunction.heartFunctor_counit_app`. The isomorphisms
  -- left over then cancel, but `simp` cannot cancel them: the objects of the triangle and of the
  -- unit and counit are written `(F ⋙ G).obj _` and `(𝟭 _).obj _`, so the remaining goal matches
  -- `Iso.inv_hom_id_assoc` and its variants only up to unfolding `Functor.comp_obj` and
  -- `Functor.id_obj`, which `exact` does.
  refine ShortComplex.isoMk
    ((i.homologyZeroCompIsoOfLeftTExact tZ (r.gluedTStructure tZ tU)).app
      ⟨r.iR.obj A.obj, hR.ge⟩).symm
    ((r.gluedTStructure tZ tU).heartιCompHomologyZeroIso.app A)
    ((r.gluedTStructure tZ tU).homologyZero.mapIso
      (r.jR.mapIso (asIso (tU.toHomologyZero (j.obj A.obj))))) ?_ ?_
  · -- The counit of `pi_* ⊣ pi^!` is `H⁰` of `i (H⁰ (iR A)) ⟶ i (iR A) ⟶ A`.
    simp only [ShortComplex.map_f, shortComplexOfDistTriangle_f, rightTriangle_obj_mor₁,
      Iso.app_hom, Iso.symm_hom, Iso.app_inv, Adjunction.heartFunctor_counit_app, Functor.map_comp,
      Category.assoc]
    rw [← Functor.homologyZeroCompIsoOfLeftTExact_hom_app _ _ _ ⟨r.iR.obj A.obj, hR.ge⟩]
    -- The isomorphisms cancel, up to unfolding `Functor.comp_obj` and `Functor.id_obj` (see above).
    exact Iso.inv_hom_id_app_assoc (i.homologyZeroCompIsoOfLeftTExact tZ (r.gluedTStructure tZ tU))
      ⟨r.iR.obj A.obj, hR.ge⟩ _
  · -- The unit of `pj^* ⊣ pj_*` is `H⁰` of `A ⟶ jR (j A) ⟶ jR (H⁰ (j A))`.
    simp only [ShortComplex.map_g, shortComplexOfDistTriangle_g, rightTriangle_obj_mor₂,
      Iso.app_hom, Adjunction.heartFunctor_unit_app, Functor.map_comp]
    -- The isomorphisms cancel, up to unfolding `Functor.comp_obj` and `Functor.id_obj` (see above).
    exact Iso.hom_inv_id_app_assoc (r.gluedTStructure tZ tU).heartιCompHomologyZeroIso A _

/-- **The sequence `pi_* pi^! A ⟶ A ⟶ pj_* pj^* A` is exact** ([BBD][bbd-1982], 1.4.17), for the
counit of `pi_* ⊣ pi^!` and the unit of `pj^* ⊣ pj_*`. -/
theorem rightHeartShortComplex_exact : (r.rightHeartShortComplex tZ tU A).Exact :=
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
