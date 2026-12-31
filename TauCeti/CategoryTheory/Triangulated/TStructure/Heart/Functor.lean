/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.CategoryTheory.Adjunction.Triple
public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Basic
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The functor on hearts induced by a t-exact functor

Let `C` and `D` have t-structures `t₁` and `t₂`. A functor `T : C ⥤ D` induces the functor
`pT = H⁰ ∘ T ∘ ι` from the heart of `t₁` to the heart of `t₂`. This file proves
Proposition 1.3.17 of Beilinson, Bernstein and Deligne: one-sided t-exactness of `T` gives
one-sided exactness of `pT`, and `pT` is compatible with `H⁰`, with adjunctions and with
composition.

## Main definitions

* `CategoryTheory.Functor.heartFunctor`: the functor `pT` on hearts.
* `CategoryTheory.Functor.heartFunctorCompιIso`: for `T` t-exact, `pT` is the restriction of `T`.
* `CategoryTheory.Functor.homologyZeroCompIsoOfRightTExact`: for `T` right t-exact,
  `H⁰ (T K) ≅ pT (H⁰ K)`, naturally in `K ≤ 0`.
* `CategoryTheory.Functor.homologyZeroCompIsoOfLeftTExact`: for `T` left t-exact,
  `pT (H⁰ K) ≅ H⁰ (T K)`, naturally in `K ≥ 0`.
* `CategoryTheory.Functor.heartFunctorCompIsoOfRightTExact`,
  `CategoryTheory.Functor.heartFunctorCompIsoOfLeftTExact`: `p(T₁ ⋙ T₂)` is `pT₁ ⋙ pT₂`.
* `CategoryTheory.Adjunction.heartFunctor`: an adjunction `L ⊣ R` with `L` right t-exact induces
  an adjunction `pL ⊣ pR`.
* `CategoryTheory.Adjunction.Triple.standardToCostandard`: for `F ⊣ G ⊣ H` with `F` fully
  faithful, the comparison `pF ⟶ pH` on hearts.
* `CategoryTheory.Adjunction.standardRestriction` and
  `CategoryTheory.Adjunction.costandardRestriction`: for a single adjunction with one fully faithful
  adjoint and the other triangulated and t-exact, the composite on hearts is the identity
  up to natural isomorphism.

## Main results

* `CategoryTheory.Functor.preservesFiniteColimits_heartFunctor`: `pT` is right exact if `T` is
  right t-exact.
* `CategoryTheory.Functor.preservesFiniteLimits_heartFunctor`: `pT` is left exact if `T` is left
  t-exact.
* `CategoryTheory.Adjunction.heartFunctor_unit_app`,
  `CategoryTheory.Adjunction.heartFunctor_counit_app`: the unit and counit of `pL ⊣ pR` are `H⁰`
  of the unit and counit of `L ⊣ R`, composed with the canonical morphisms to and from `H⁰`.
* `Adjunction.Triple.heartFunctor_map_standardToCostandard_app_costandardRestriction_hom_app`:
  for a triple with `F` fully faithful and `G` triangulated and t-exact, the restriction
  isomorphisms identify the image of the comparison under `pG` with the identity.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.17 and §1.4
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  VI.7.5 and VI.7.9.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor E n).Additive]
  [Pretriangulated C] [Pretriangulated D] [Pretriangulated E]

namespace CategoryTheory.Functor

section

variable (T : C ⥤ D) (t₁ : TStructure C) (t₂ : TStructure D)

-- This is an `abbrev`, like Mathlib's `TStructure.truncGELE`, so that the instances and the
-- `simp` lemmas for composites of functors apply to it in this file and in the files that use it.
/-- The functor `pT` on hearts induced by a functor `T` ([BBD][bbd-1982], 1.3.17): the inclusion
of the heart of `t₁`, followed by `T` and by the zeroth homology of `t₂`. -/
noncomputable abbrev heartFunctor : t₁.heart.FullSubcategory ⥤ t₂.heart.FullSubcategory :=
  t₁.heart.ι ⋙ T ⋙ t₂.homologyZero

variable [T.CommShift ℤ] [T.IsTriangulated]

/-- **The functor on hearts induced by a t-exact functor is its restriction.** The components are
the canonical morphisms, see `heartFunctorCompιIso_hom_app` and `heartFunctorCompιIso_inv_app`. -/
noncomputable def heartFunctorCompιIso [T.TExact t₁ t₂] :
    T.heartFunctor t₁ t₂ ⋙ t₂.heart.ι ≅ t₁.heart.ι ⋙ T :=
  -- This is `heartιCompHomologyZeroIso` whiskered along the lift of `t₁.heart.ι ⋙ T` to the heart
  -- of `t₂`: the lift followed by `t₂.heart.ι` unfolds to `t₁.heart.ι ⋙ T` by definition.
  isoWhiskerRight (isoWhiskerLeft (t₂.heart.lift (t₁.heart.ι ⋙ T) fun X ↦
    (t₂.mem_heart_iff _).2 ⟨T.isLE_obj t₁ t₂ X.obj 0, T.isGE_obj t₁ t₂ X.obj 0⟩)
      t₂.heartιCompHomologyZeroIso) t₂.heart.ι

/-- The inverse of `heartFunctorCompιIso` is the canonical morphism `T X ⟶ H⁰ (T X)`. -/
@[simp]
lemma heartFunctorCompιIso_inv_app [T.TExact t₁ t₂] (X : t₁.heart.FullSubcategory)
 :
    haveI := T.isLE_obj t₁ t₂ X.obj 0
    (T.heartFunctorCompιIso t₁ t₂).inv.app X = t₂.toHomologyZero (T.obj X.obj) := by
  have := T.isLE_obj t₁ t₂ X.obj 0
  have := T.isGE_obj t₁ t₂ X.obj 0
  -- By definition, the component of `heartFunctorCompιIso` (a whiskering of
  -- `heartιCompHomologyZeroIso`) at `X` is the `hom` of the component of
  -- `heartιCompHomologyZeroIso` at the lifted object `⟨T.obj X.obj, _⟩` of the heart of `t₂`.
  exact t₂.heartιCompHomologyZeroIso_inv_app_hom
    ⟨T.obj X.obj, (t₂.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩

/-- The components of `heartFunctorCompιIso` are the canonical morphisms `H⁰ (T X) ⟶ T X`. -/
@[simp]
lemma heartFunctorCompιIso_hom_app [T.TExact t₁ t₂] (X : t₁.heart.FullSubcategory) :
    haveI := T.isGE_obj t₁ t₂ X.obj 0
    (T.heartFunctorCompιIso t₁ t₂).hom.app X = t₂.fromHomologyZero (T.obj X.obj) := by
  have := T.isLE_obj t₁ t₂ X.obj 0
  have := T.isGE_obj t₁ t₂ X.obj 0
  -- By definition, the component of the whiskered isomorphism `heartFunctorCompιIso` at `X` is that
  -- of `heartιCompHomologyZeroIso` at the lifted object, as in `heartFunctorCompιIso_inv_app`.
  exact t₂.heartιCompHomologyZeroIso_hom_app_hom
    ⟨T.obj X.obj, (t₂.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩

section RightTExact

variable [T.RightTExact t₁ t₂]

/-- If `T` is right t-exact, then `H⁰ ∘ T` inverts `K ⟶ τ^{≥ 0} K`. -/
instance isIso_homologyZero_map_map_truncGEπ_app [CategoryTheory.IsTriangulated D] (K : C) :
    IsIso (t₂.homologyZero.map (T.map ((t₁.truncGEπ 0).app K))) :=
  t₂.isIso_homologyZero_map_of_isIso_truncGE_map _

/-- If `T` is right t-exact, then `H⁰ ∘ T` inverts `K ⟶ H⁰ K` for `K ≤ 0`. -/
instance isIso_homologyZero_map_map_toHomologyZero (K : C) [t₁.IsLE K 0] :
    IsIso (t₂.homologyZero.map (T.map (t₁.toHomologyZero K))) := by
  have h := congr_arg (fun f ↦ (t₂.truncGE 0).map (T.map f)) (t₁.truncLEι_app_toHomologyZero K)
  simp only [Functor.map_comp] at h
  have : IsIso ((t₂.truncGE 0).map (T.map (t₁.toHomologyZero K))) := IsIso.of_isIso_fac_left h
  have := T.isLE_obj t₁ t₂ K 0
  have := T.isLE_obj t₁ t₂ (t₁.homologyZero.obj K).obj 0
  exact t₂.isIso_homologyZero_map_of_isIso_truncGE_map_of_isLE _

/-- **For `T` right t-exact, `H⁰ (T K) ≅ pT (H⁰ K)`, naturally in `K ≤ 0`** ([BBD][bbd-1982],
1.3.17 (ii)). It is induced by the canonical morphism `K ⟶ H⁰ K`. -/
noncomputable def homologyZeroCompIsoOfRightTExact :
    (t₁.le 0).ι ⋙ T ⋙ t₂.homologyZero ≅
      (t₁.le 0).ι ⋙ t₁.homologyZero ⋙ T.heartFunctor t₁ t₂ :=
  NatIso.ofComponents (fun K ↦ (asIso (t₂.homologyZero.map (T.map (t₁.toHomologyZero K.obj))) :))
    fun {K K'} f ↦ by
      simp only [Functor.comp_map, ObjectProperty.ι_map, asIso_hom, ← Functor.map_comp,
        t₁.toHomologyZero_naturality f.hom]

/-- The comparison is `H⁰ ∘ T` applied to the canonical morphism `K ⟶ H⁰ K`. -/
@[simp]
lemma homologyZeroCompIsoOfRightTExact_hom_app (K : (t₁.le 0).FullSubcategory) :
    (T.homologyZeroCompIsoOfRightTExact t₁ t₂).hom.app K =
      t₂.homologyZero.map (T.map (t₁.toHomologyZero K.obj)) :=
  (rfl)

/-- **The functor on hearts induced by a right t-exact functor is right exact**
([BBD][bbd-1982], 1.3.17 (i)). -/
instance preservesFiniteColimits_heartFunctor [CategoryTheory.IsTriangulated C]
    [CategoryTheory.IsTriangulated D] :
    PreservesFiniteColimits (T.heartFunctor t₁ t₂) := by
  refine ((T.heartFunctor t₁ t₂).preservesFiniteColimits_tfae.out 1 4).1 fun S hS ↦ ?_
  let := t₁.hasHeartFullSubcategory
  obtain ⟨δ, hδ⟩ := t₁.exists_distTriang_of_shortExact hS
  have hT := T.map_distinguished _ hδ
  -- `t₁.ιHeart` is `t₁.heart.ι` by definition for `hasHeartFullSubcategory`, so applying `H⁰` to
  -- the short complex of the image triangle gives `S.map (T.heartFunctor t₁ t₂)` by definition.
  exact ⟨t₂.homologyZero.map_distinguished_exact _ hT,
    t₂.epi_homologyZero_map_mor₂_of_isLE _ hT (T.isLE_obj t₁ t₂ S.X₁.obj 0)⟩

end RightTExact

section LeftTExact

variable [T.LeftTExact t₁ t₂]

/-- If `T` is left t-exact, then `H⁰ ∘ T` inverts `τ^{≤ 0} K ⟶ K`. -/
instance isIso_homologyZero_map_map_truncLEι_app (K : C) :
    IsIso (t₂.homologyZero.map (T.map ((t₁.truncLEι 0).app K))) :=
  t₂.isIso_homologyZero_map_of_isIso_truncLE_map _

/-- If `T` is left t-exact, then `H⁰ ∘ T` inverts `H⁰ K ⟶ K` for `K ≥ 0`. -/
instance isIso_homologyZero_map_map_fromHomologyZero (K : C) [t₁.IsGE K 0] :
    IsIso (t₂.homologyZero.map (T.map (t₁.fromHomologyZero K))) := by
  have h := congr_arg (fun f ↦ (t₂.truncLE 0).map (T.map f)) (t₁.truncGEπ_app_fromHomologyZero K)
  simp only [← Category.assoc, Functor.map_comp] at h
  have : IsIso ((t₂.truncLE 0).map (T.map (t₁.fromHomologyZero K))) := IsIso.of_isIso_fac_left h
  exact t₂.isIso_homologyZero_map_of_isIso_truncLE_map _

/-- **For `T` left t-exact, `pT (H⁰ K) ≅ H⁰ (T K)`, naturally in `K ≥ 0`** ([BBD][bbd-1982],
1.3.17 (ii)). It is induced by the canonical morphism `H⁰ K ⟶ K`. -/
noncomputable def homologyZeroCompIsoOfLeftTExact :
    (t₁.ge 0).ι ⋙ t₁.homologyZero ⋙ T.heartFunctor t₁ t₂ ≅
      (t₁.ge 0).ι ⋙ T ⋙ t₂.homologyZero :=
  NatIso.ofComponents (fun K ↦ (asIso (t₂.homologyZero.map (T.map (t₁.fromHomologyZero K.obj))) :))
    fun {K K'} f ↦ by
      simp only [Functor.comp_map, ObjectProperty.ι_map, asIso_hom, ← Functor.map_comp,
        t₁.fromHomologyZero_naturality f.hom]

/-- The comparison is `H⁰ ∘ T` applied to the canonical morphism `H⁰ K ⟶ K`. -/
@[simp]
lemma homologyZeroCompIsoOfLeftTExact_hom_app (K : (t₁.ge 0).FullSubcategory) :
    (T.homologyZeroCompIsoOfLeftTExact t₁ t₂).hom.app K =
      t₂.homologyZero.map (T.map (t₁.fromHomologyZero K.obj)) :=
  (rfl)

/-- **The functor on hearts induced by a left t-exact functor is left exact**
([BBD][bbd-1982], 1.3.17 (i)). -/
instance preservesFiniteLimits_heartFunctor [CategoryTheory.IsTriangulated C]
    [CategoryTheory.IsTriangulated D] :
    PreservesFiniteLimits (T.heartFunctor t₁ t₂) := by
  refine ((T.heartFunctor t₁ t₂).preservesFiniteLimits_tfae.out 1 4).1 fun S hS ↦ ?_
  let := t₁.hasHeartFullSubcategory
  obtain ⟨δ, hδ⟩ := t₁.exists_distTriang_of_shortExact hS
  have hT := T.map_distinguished _ hδ
  -- `t₁.ιHeart` is `t₁.heart.ι` by definition for `hasHeartFullSubcategory`, so applying `H⁰` to
  -- the short complex of the image triangle gives `S.map (T.heartFunctor t₁ t₂)` by definition.
  exact ⟨t₂.homologyZero.map_distinguished_exact _ hT,
    t₂.mono_homologyZero_map_mor₁_of_isGE _ hT (T.isGE_obj t₁ t₂ S.X₃.obj 0)⟩

end LeftTExact

end

section Comp

variable (T₁ : C ⥤ D) (T₂ : D ⥤ E) [T₁.CommShift ℤ] [T₁.IsTriangulated]
  [T₂.CommShift ℤ] [T₂.IsTriangulated] (t₁ : TStructure C) (t₂ : TStructure D) (t₃ : TStructure E)

/-- **For right t-exact functors, `p(T₁ ⋙ T₂) ≅ pT₁ ⋙ pT₂`** ([BBD][bbd-1982], 1.3.17 (iv)). It is
induced by the canonical morphism `T₁ X ⟶ H⁰ (T₁ X)`. -/
noncomputable def heartFunctorCompIsoOfRightTExact [T₁.RightTExact t₁ t₂] [T₂.RightTExact t₂ t₃] :
    (T₁ ⋙ T₂).heartFunctor t₁ t₃ ≅ T₁.heartFunctor t₁ t₂ ⋙ T₂.heartFunctor t₂ t₃ :=
  -- The two sides agree with this whiskered isomorphism up to definitional equality:
  -- `(t₂.le 0).lift F _ ⋙ (t₂.le 0).ι` unfolds to `F`, and composition of functors is
  -- associative by `rfl`.
  isoWhiskerLeft ((t₂.le 0).lift (t₁.heart.ι ⋙ T₁) fun X ↦ (T₁.isLE_obj t₁ t₂ X.obj 0).le)
    (T₂.homologyZeroCompIsoOfRightTExact t₂ t₃)

/-- The comparison is `H⁰ ∘ T₂` applied to the canonical morphism `T₁ X ⟶ H⁰ (T₁ X)`. -/
@[simp]
lemma heartFunctorCompIsoOfRightTExact_hom_app [T₁.RightTExact t₁ t₂] [T₂.RightTExact t₂ t₃]
    (X : t₁.heart.FullSubcategory) :
    haveI := T₁.isLE_obj t₁ t₂ X.obj 0
    (T₁.heartFunctorCompIsoOfRightTExact T₂ t₁ t₂ t₃).hom.app X =
      t₃.homologyZero.map (T₂.map (t₂.toHomologyZero (T₁.obj X.obj))) :=
  (rfl)

/-- **For left t-exact functors, `pT₁ ⋙ pT₂ ≅ p(T₁ ⋙ T₂)`** ([BBD][bbd-1982], 1.3.17 (iv)). It is
induced by the canonical morphism `H⁰ (T₁ X) ⟶ T₁ X`. -/
noncomputable def heartFunctorCompIsoOfLeftTExact [T₁.LeftTExact t₁ t₂] [T₂.LeftTExact t₂ t₃] :
    T₁.heartFunctor t₁ t₂ ⋙ T₂.heartFunctor t₂ t₃ ≅ (T₁ ⋙ T₂).heartFunctor t₁ t₃ :=
  -- The two sides agree with this whiskered isomorphism up to definitional equality:
  -- `(t₂.ge 0).lift F _ ⋙ (t₂.ge 0).ι` unfolds to `F`, and composition of functors is
  -- associative by `rfl`.
  isoWhiskerLeft ((t₂.ge 0).lift (t₁.heart.ι ⋙ T₁) fun X ↦ (T₁.isGE_obj t₁ t₂ X.obj 0).ge)
    (T₂.homologyZeroCompIsoOfLeftTExact t₂ t₃)

/-- The comparison is `H⁰ ∘ T₂` applied to the canonical morphism `H⁰ (T₁ X) ⟶ T₁ X`. -/
@[simp]
lemma heartFunctorCompIsoOfLeftTExact_hom_app [T₁.LeftTExact t₁ t₂] [T₂.LeftTExact t₂ t₃]
    (X : t₁.heart.FullSubcategory) :
    haveI := T₁.isGE_obj t₁ t₂ X.obj 0
    (T₁.heartFunctorCompIsoOfLeftTExact T₂ t₁ t₂ t₃).hom.app X =
      t₃.homologyZero.map (T₂.map (t₂.fromHomologyZero (T₁.obj X.obj))) :=
  (rfl)

end Comp

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ] [L.IsTriangulated]
  (t₁ : TStructure C) (t₂ : TStructure D) [L.RightTExact t₁ t₂]

/-- **An adjunction `L ⊣ R` with `L` right t-exact induces an adjunction `pL ⊣ pR` between the
hearts** ([BBD][bbd-1982], 1.3.17 (iii)). If `R` is known to be left t-exact, then `L` is right
t-exact by `Adjunction.rightTExact_iff_leftTExact`. -/
noncomputable def heartFunctor : L.heartFunctor t₁ t₂ ⊣ R.heartFunctor t₂ t₁ :=
  Adjunction.mkOfHomEquiv
    { homEquiv A B :=
        have := L.isLE_obj t₁ t₂ A.obj 0
        have := adj.isGE_obj_of_rightTExact t₁ t₂ B.obj 0
        (t₂.homologyZeroHomEquivOfIsLE (L.obj A.obj) B).trans <|
          (adj.homEquiv A.obj B.obj).trans (t₁.homologyZeroHomEquivOfIsGE A (R.obj B.obj)).symm
      homEquiv_naturality_left_symm {A' A B} f g := by
        have := L.isLE_obj t₁ t₂ A.obj 0
        have := L.isLE_obj t₁ t₂ A'.obj 0
        have := adj.isGE_obj_of_rightTExact t₁ t₂ B.obj 0
        refine (t₂.homologyZeroHomEquivOfIsLE (L.obj A'.obj) B).injective ?_
        simp [-TStructure.homologyZero_map_hom, adj.homEquiv_naturality_left_symm,
          ← t₂.toHomologyZero_naturality_assoc (L.map f.hom)]
      homEquiv_naturality_right {A B B'} f g := by
        have := L.isLE_obj t₁ t₂ A.obj 0
        have := adj.isGE_obj_of_rightTExact t₁ t₂ B.obj 0
        have := adj.isGE_obj_of_rightTExact t₁ t₂ B'.obj 0
        refine (t₁.homologyZeroHomEquivOfIsGE A (R.obj B'.obj)).injective ?_
        simp [-TStructure.homologyZero_map_hom, adj.homEquiv_naturality_right,
          t₁.fromHomologyZero_naturality (R.map g.hom)] }

/-- The bijection on morphisms of `pL ⊣ pR` is the one of `L ⊣ R`, through the canonical morphisms
`L A ⟶ H⁰ (L A)` and `H⁰ (R B) ⟶ R B`. -/
@[reassoc]
lemma heartFunctor_homEquiv_hom_fromHomologyZero (A : t₁.heart.FullSubcategory)
    (B : t₂.heart.FullSubcategory)
    (g : (L.heartFunctor t₁ t₂).obj A ⟶ B) :
    haveI := L.isLE_obj t₁ t₂ A.obj 0
    haveI := adj.isGE_obj_of_rightTExact t₁ t₂ B.obj 0
    ((adj.heartFunctor t₁ t₂).homEquiv A B g).hom ≫ t₁.fromHomologyZero (R.obj B.obj) =
      adj.homEquiv A.obj B.obj (t₂.toHomologyZero (L.obj A.obj) ≫ g.hom) := by
  simp [heartFunctor]

/-- The inverse of the bijection on morphisms of `pL ⊣ pR` is the one of `L ⊣ R`, through the
canonical morphisms `L A ⟶ H⁰ (L A)` and `H⁰ (R B) ⟶ R B`. -/
@[reassoc]
lemma toHomologyZero_heartFunctor_homEquiv_symm_hom (A : t₁.heart.FullSubcategory)
    (B : t₂.heart.FullSubcategory)
    (f : A ⟶ (R.heartFunctor t₂ t₁).obj B) :
    haveI := L.isLE_obj t₁ t₂ A.obj 0
    haveI := adj.isGE_obj_of_rightTExact t₁ t₂ B.obj 0
    t₂.toHomologyZero (L.obj A.obj) ≫ (((adj.heartFunctor t₁ t₂).homEquiv A B).symm f).hom =
      (adj.homEquiv A.obj B.obj).symm (f.hom ≫ t₁.fromHomologyZero (R.obj B.obj)) := by
  simp [heartFunctor]

/-- The unit of `pL ⊣ pR` is induced by the unit of `L ⊣ R`. -/
@[reassoc]
lemma heartFunctor_unit_app_hom_fromHomologyZero (A : t₁.heart.FullSubcategory) :
    haveI := L.isLE_obj t₁ t₂ A.obj 0
    haveI := adj.isGE_obj_of_rightTExact t₁ t₂ (t₂.homologyZero.obj (L.obj A.obj)).obj 0
    ((adj.heartFunctor t₁ t₂).unit.app A).hom ≫
        t₁.fromHomologyZero (R.obj (t₂.homologyZero.obj (L.obj A.obj)).obj) =
      adj.unit.app A.obj ≫ R.map (t₂.toHomologyZero (L.obj A.obj)) := by
  simpa [homEquiv_unit] using adj.heartFunctor_homEquiv_hom_fromHomologyZero t₁ t₂ A
    (t₂.homologyZero.obj (L.obj A.obj)) (𝟙 _)

/-- The counit of `pL ⊣ pR` is induced by the counit of `L ⊣ R`. -/
@[reassoc]
lemma toHomologyZero_heartFunctor_counit_app_hom (B : t₂.heart.FullSubcategory) :
    haveI := adj.isGE_obj_of_rightTExact t₁ t₂ B.obj 0
    haveI := L.isLE_obj t₁ t₂ (t₁.homologyZero.obj (R.obj B.obj)).obj 0
    t₂.toHomologyZero (L.obj (t₁.homologyZero.obj (R.obj B.obj)).obj) ≫
        ((adj.heartFunctor t₁ t₂).counit.app B).hom =
      L.map (t₁.fromHomologyZero (R.obj B.obj)) ≫ adj.counit.app B.obj := by
  simpa [homEquiv_counit] using adj.toHomologyZero_heartFunctor_homEquiv_symm_hom t₁ t₂
    (t₁.homologyZero.obj (R.obj B.obj)) B (𝟙 _)

/-- The unit of `pL ⊣ pR` is `H⁰` of the composite `A ⟶ R (L A) ⟶ R (H⁰ (L A))`, through the
identification `A ≅ H⁰ A` on the heart. -/
lemma heartFunctor_unit_app (A : t₁.heart.FullSubcategory) :
    haveI := L.isLE_obj t₁ t₂ A.obj 0
    (adj.heartFunctor t₁ t₂).unit.app A =
      t₁.heartιCompHomologyZeroIso.inv.app A ≫
        t₁.homologyZero.map (adj.unit.app A.obj ≫ R.map (t₂.toHomologyZero (L.obj A.obj))) := by
  have := adj.isGE_obj_of_rightTExact t₁ t₂ (t₂.homologyZero.obj (L.obj A.obj)).obj 0
  refine (t₁.homologyZeroHomEquivOfIsGE A
    (R.obj (t₂.homologyZero.obj (L.obj A.obj)).obj)).injective ?_
  simp only [TStructure.homologyZeroHomEquivOfIsGE_apply, ObjectProperty.FullSubcategory.comp_hom,
    TStructure.heartιCompHomologyZeroIso_inv_app_hom, Category.assoc,
    TStructure.toHomologyZero_map_fromHomologyZero]
  exact adj.heartFunctor_unit_app_hom_fromHomologyZero t₁ t₂ A

/-- The counit of `pL ⊣ pR` is `H⁰` of the composite `L (H⁰ (R B)) ⟶ L (R B) ⟶ B`, through the
identification `H⁰ B ≅ B` on the heart. -/
lemma heartFunctor_counit_app (B : t₂.heart.FullSubcategory) :
    haveI := adj.isGE_obj_of_rightTExact t₁ t₂ B.obj 0
    (adj.heartFunctor t₁ t₂).counit.app B =
      t₂.homologyZero.map (L.map (t₁.fromHomologyZero (R.obj B.obj)) ≫ adj.counit.app B.obj) ≫
        t₂.heartιCompHomologyZeroIso.hom.app B := by
  have := L.isLE_obj t₁ t₂ (t₁.homologyZero.obj (R.obj B.obj)).obj 0
  refine (t₂.homologyZeroHomEquivOfIsLE (L.obj (t₁.homologyZero.obj (R.obj B.obj)).obj)
    B).injective ?_
  simp only [TStructure.homologyZeroHomEquivOfIsLE_apply, ObjectProperty.FullSubcategory.comp_hom,
    TStructure.heartιCompHomologyZeroIso_hom_app_hom,
    TStructure.toHomologyZero_map_fromHomologyZero]
  exact adj.toHomologyZero_heartFunctor_counit_app_hom t₁ t₂ B

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (t₁ : TStructure C) (t₂ : TStructure D)

section

variable [L.Full] [L.Faithful] [R.CommShift ℤ] [R.IsTriangulated] [R.TExact t₂ t₁]

/-- For a fully faithful `L` and a triangulated t-exact `R`, the functor on hearts induced
by `R` retracts the functor induced by its left adjoint `L`. -/
noncomputable def standardRestriction :
    L.heartFunctor t₁ t₂ ⋙ R.heartFunctor t₂ t₁ ≅ 𝟭 _ :=
  letI := adj.leftAdjointCommShift ℤ
  haveI := adj.commShift_of_rightAdjoint ℤ
  haveI := adj.isTriangulated_leftAdjoint
  haveI := (adj.rightTExact_iff_leftTExact t₁ t₂).2 inferInstance
  haveI := (adj.heartFunctor t₁ t₂).isIso_unit_of_iso
    ((L.heartFunctorCompIsoOfRightTExact R t₁ t₂ t₁).symm ≪≫
      (Functor.isoWhiskerLeft t₁.heart.ι
        (Functor.isoWhiskerRight (asIso adj.unit) t₁.homologyZero)).symm ≪≫
      Functor.isoWhiskerLeft t₁.heart.ι (Functor.leftUnitor t₁.homologyZero) ≪≫
      t₁.heartιCompHomologyZeroIso)
  (asIso (adj.heartFunctor t₁ t₂).unit).symm

/-- The inverse restriction is the unit on hearts. Use this explicitly to keep the
restriction isomorphism visible to the simplifier. -/
theorem standardRestriction_inv :
    letI := adj.leftAdjointCommShift ℤ
    haveI := adj.commShift_of_rightAdjoint ℤ
    haveI := adj.isTriangulated_leftAdjoint
    haveI := (adj.rightTExact_iff_leftTExact t₁ t₂).2 inferInstance
    (adj.standardRestriction t₁ t₂).inv = (adj.heartFunctor t₁ t₂).unit := by
  unfold standardRestriction
  rfl

end

section

variable [R.Full] [R.Faithful] [L.CommShift ℤ] [L.IsTriangulated] [L.TExact t₁ t₂]

/-- For a fully faithful `R` and a triangulated t-exact `L`, the functor on hearts induced
by `L` retracts the functor induced by its right adjoint `R`. -/
noncomputable def costandardRestriction :
    R.heartFunctor t₂ t₁ ⋙ L.heartFunctor t₁ t₂ ≅ 𝟭 _ :=
  letI := adj.rightAdjointCommShift ℤ
  haveI := adj.commShift_of_leftAdjoint ℤ
  haveI := adj.isTriangulated_rightAdjoint
  haveI := (adj.rightTExact_iff_leftTExact t₁ t₂).1 inferInstance
  haveI := (adj.heartFunctor t₁ t₂).isIso_counit_of_iso
    (R.heartFunctorCompIsoOfLeftTExact L t₂ t₁ t₂ ≪≫
      Functor.isoWhiskerLeft t₂.heart.ι
        (Functor.isoWhiskerRight (asIso adj.counit) t₂.homologyZero) ≪≫
      Functor.isoWhiskerLeft t₂.heart.ι (Functor.leftUnitor t₂.homologyZero) ≪≫
      t₂.heartιCompHomologyZeroIso)
  asIso (adj.heartFunctor t₁ t₂).counit

/-- The costandard restriction is the counit on hearts. Use this explicitly so that
simp can first reduce the restricted comparison. -/
theorem costandardRestriction_hom :
    (adj.costandardRestriction t₁ t₂).hom = (adj.heartFunctor t₁ t₂).counit := by
  unfold costandardRestriction
  rfl

end

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction.Triple

variable {F H : C ⥤ D} {G : D ⥤ C} (T : Triple F G H) [F.Full] [F.Faithful]
  (tU : TStructure C) (t : TStructure D)

/-- For an adjoint triple `F ⊣ G ⊣ H` with `F` fully faithful, the canonical comparison
between the two outer functors induces a natural transformation on hearts. -/
noncomputable def standardToCostandard :
    F.heartFunctor tU t ⟶ H.heartFunctor tU t :=
  Functor.whiskerLeft tU.heart.ι (Functor.whiskerRight T.leftToRight t.homologyZero)

variable (A : tU.heart.FullSubcategory)

/-- The comparison at a heart object is zeroth cohomology of the canonical map.
This is an expansion into the ambient category, so it is not a simp rule. -/
theorem standardToCostandard_app :
    (T.standardToCostandard tU t).app A = t.homologyZero.map (T.leftToRight.app A.obj) :=
  (rfl)

variable [G.CommShift ℤ] [G.IsTriangulated] [G.TExact t tU]

/-- Under the standard and costandard restriction isomorphisms the comparison
restricts to the identity on the heart of `tU`. We write the map of the heart functor
in its simp normal form. -/
@[reassoc (attr := simp)]
theorem heartFunctor_map_standardToCostandard_app_costandardRestriction_hom_app :
    have := (T.fullyFaithfulEquiv (Functor.FullyFaithful.ofFullyFaithful F)).full
    have := (T.fullyFaithfulEquiv (Functor.FullyFaithful.ofFullyFaithful F)).faithful
    tU.homologyZero.map (G.map ((T.standardToCostandard tU t).app A).hom) ≫
      (T.adj₂.costandardRestriction t tU).hom.app A =
        (T.adj₁.standardRestriction tU t).hom.app A := by
  have := (T.fullyFaithfulEquiv (Functor.FullyFaithful.ofFullyFaithful F)).full
  have := (T.fullyFaithfulEquiv (Functor.FullyFaithful.ofFullyFaithful F)).faithful
  let := T.adj₁.leftAdjointCommShift ℤ
  have := T.adj₁.commShift_of_rightAdjoint ℤ
  have := T.adj₁.isTriangulated_leftAdjoint
  have := (T.adj₁.rightTExact_iff_leftTExact tU t).2 inferInstance
  have := F.isLE_obj tU t A.obj 0
  have := T.adj₂.isGE_obj_of_rightTExact t tU A.obj 0
  have := G.isGE_obj t tU (t.homologyZero.obj (F.obj A.obj)).obj 0
  have := G.isGE_obj t tU (t.homologyZero.obj (H.obj A.obj)).obj 0
  have := G.isLE_obj t tU (t.homologyZero.obj (H.obj A.obj)).obj 0
  rw [← cancel_epi ((T.adj₁.standardRestriction tU t).inv.app A), Iso.inv_hom_id_app,
    T.adj₁.standardRestriction_inv, T.adj₂.costandardRestriction_hom,
    standardToCostandard_app]
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
  -- Factor the ambient comparison through zeroth cohomology. The outer factors
  -- then give the unit and counit on hearts.
  have h := T.adj₁_unit_app_map_leftToRight_app_adj₂_counit_app A.obj
  rw [← t.toHomologyZero_map_fromHomologyZero (T.leftToRight.app A.obj),
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← T.adj₂.toHomologyZero_heartFunctor_counit_app_hom t tU A,
    ← Category.assoc, ← T.adj₁.heartFunctor_unit_app_hom_fromHomologyZero tU t A,
    Category.assoc, ← tU.fromHomologyZero_naturality_assoc,
    tU.fromHomologyZero_toHomologyZero_assoc] at h
  exact h

end CategoryTheory.Adjunction.Triple
