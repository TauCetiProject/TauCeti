/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Braided
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Free
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Pivotal
public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Simple
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Trace
public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.SelfDualTwist
public import TauCeti.CategoryTheory.Monoidal.Braided.Modular.SMatrix
public import TauCeti.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Monoidal.Pivotal.OfBalanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily

/-!
# Canonical modular data of braided pointed categories

This is the basic categorical layer of the pointed modular-data API. It computes the canonical
twist, pivotal traces, and modular matrices of a braided pointed category
`VecTwisted k G σ.toTwistingCocycle`. The formulas retain the arbitrary
associator represented by the abelian cocycle `σ`; in particular, the cancellation between the
coevaluation scalar and the canonical pivotal comparison is not obtained by replacing `σ.ω` by
the trivial cocycle. Bicharacter algebra, categorical nondegeneracy, and concrete consumers live
in the sibling `ModularData.Algebra`, `ModularData.Nondegenerate`, and `ModularData.Examples`
modules.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, §§4.7, 8.10, 8.13.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory

universe u

namespace TauCeti.VecTwisted

variable {R G : Type u} [CommRing R] [CommGroup G] [DecidableEq G]
  (σ : GradedObject.AbelianCocycle (Additive G) R)

/-- The degreewise quadratic-form automorphism of the identity functor. -/
def quadraticTwist :
    𝟭 (VecTwisted R G σ.toTwistingCocycle) ≅ 𝟭 (VecTwisted R G σ.toTwistingCocycle) :=
  gaugeNatIso (.refl σ.toTwistingCocycle) (.refl σ.toTwistingCocycle) σ.quadraticForm

omit [DecidableEq G] in
/-- The quadratic twist acts in degree `g` by `q(g) = σ.c(g,g)`. -/
@[simp]
theorem quadraticTwist_hom_app_hom (X : VecTwisted R G σ.toTwistingCocycle)
    (g : Additive G) :
    ((quadraticTwist σ).hom.app X).hom g =
      (σ.quadraticForm g : R) • 𝟙 (X.obj g) :=
  gaugeNatIso_hom_app_hom _ _ _ _ _

omit [DecidableEq G] in
/-- The inverse quadratic twist acts in degree `g` by `q(g)⁻¹`. -/
@[simp]
theorem quadraticTwist_inv_app_hom (X : VecTwisted R G σ.toTwistingCocycle)
    (g : Additive G) :
    ((quadraticTwist σ).inv.app X).hom g =
      (((σ.quadraticForm g)⁻¹ : Rˣ) : R) • 𝟙 (X.obj g) :=
  gaugeNatIso_inv_app_hom _ _ _ _ _

/-- The balanced structure whose twist is the quadratic form of the abelian cocycle. -/
@[instance_reducible]
def quadraticBalancedCategory :
    letI := braidedCategory σ
    BalancedCategory (VecTwisted R G σ.toTwistingCocycle) := by
  letI := braidedCategory σ
  exact
    { twist := quadraticTwist σ
      twist_tensor := fun X Y ↦ by
        apply ObjectProperty.hom_ext
        apply CategoryTheory.GradedObject.hom_ext
        intro n
        apply ModuleCat.hom_ext
        apply linearMap_ext_tmul
        intro i j hij x y
        simp only [Functor.id_obj, ObjectProperty.FullSubcategory.comp_hom,
          TwistedGradedObject.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
        rw [tensorHom_hom_tmul]
        simp only [quadraticTwist_hom_app_hom, ModuleCat.hom_smul,
          LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, map_smul, smul_smul]
        have hb := congr(($(ι_braiding_hom_braiding_hom_hom X Y i j n hij)).hom
          (x ⊗ₜ[R] y))
        simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
          ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
          LinearMap.smul_apply] at hb
        rw [tmul_def, hb]
        subst n
        rw [σ.quadraticForm_add i j]
        rw [smul_smul]
        congr 1
        simp only [Units.val_mul]
        ring }

omit [DecidableEq G] in
/-- The self-braiding and opposite-degree braiding scalars cancel the associator scalar which
defines the canonical pivotal comparison. -/
lemma quadraticForm_mul_c_neg (g : Additive G) :
    σ.quadraticForm g * σ.c g (-g) = σ.ω g (-g) g := by
  have h := σ.c_add_right g g (-g)
  simp only [add_neg_cancel, σ.c_zero_right] at h
  have hw := congrArg (· * σ.ω g (-g) g) h
  simpa [σ.quadraticForm_apply, mul_assoc] using hw.symm

variable {σ}

/-- The braiding of `VecTwisted R G σ.toTwistingCocycle` determined by the abelian cocycle `σ`,
made available to the statements of this section. -/
local instance braidedCategoryOfAbelianCocycle :
    BraidedCategory (VecTwisted R G σ.toTwistingCocycle) :=
  braidedCategory σ

/-- Pairing the Drinfeld comparison with a homogeneous element of the right dual contributes
exactly the braiding scalar `σ.c i j`. -/
private theorem homForm_drinfeldIso_hom (X : VecTwisted R G σ.toTwistingCocycle)
    {i j : Additive G} (h : i + j = 0) (h' : j + i = 0) (x : X.obj i) (φ : (Xᘁ).obj j) :
    homForm (ε_ (Xᘁ) ((Xᘁ)ᘁ)) h (((drinfeldIso X).hom.hom i).hom x) φ =
      (σ.c i j : R) * homForm (ε_ X Xᘁ) h' φ x := by
  rw [← homForm_whiskerRight_comp]
  rw [drinfeldIso_hom_comp_evaluation]
  rw [homForm_apply, homForm_apply]
  simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  have hb := congr(($(ι_braiding_hom_hom X Xᘁ i j 0 h)).hom (x ⊗ₜ[R] φ))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] at hb
  rw [tmul_def, hb]
  rw [map_smul]
  let z := ((ε_ X Xᘁ).hom 0).hom
    ((GradedObject.Monoidal.ιTensorObj Xᘁ.obj X.obj j i 0 h').hom (φ ⊗ₜ[R] x))
  change unitCoeff ((σ.c i j : R) • z) =
    (σ.c i j : R) * unitCoeff (((ε_ X Xᘁ).hom 0).hom (tmul Xᘁ X h' φ x))
  calc
    unitCoeff ((σ.c i j : R) • z) = (σ.c i j : R) • unitCoeff z := map_smul _ _ _
    _ = (σ.c i j : R) * unitCoeff z := smul_eq_mul _ _
    _ = _ := by rw [tmul_def]

/-- The pivotal structure obtained from the quadratic twist is the canonical pivotal structure.
This identifies the twist induced by the existing canonical pivotal structure on every object,
not only on the graded lines. -/
theorem pivotalOf_quadraticBalancedCategory_eq_canonical :
    letI := braidedCategory σ
    letI := quadraticBalancedCategory σ
    pivotalOfBalanced (VecTwisted R G σ.toTwistingCocycle) =
      canonicalPivotalCategory σ.toTwistingCocycle := by
  let _ := braidedCategory σ
  let _ := quadraticBalancedCategory σ
  refine PivotalCategory.ext (Iso.ext (NatTrans.ext (funext fun X ↦ ?_)))
  have hl : (pivotalOfBalanced (VecTwisted R G σ.toTwistingCocycle)).pivotalIso.hom.app X =
      BalancedCategory.twist.hom.app X ≫ (drinfeldIso X).hom := by
    exact (@pivotalIso_hom_app (VecTwisted R G σ.toTwistingCocycle) _ _ _
      (pivotalOfBalanced (VecTwisted R G σ.toTwistingCocycle)) X).trans
        (pivotalOfBalanced_pivotalIsoApp_hom
          (C := VecTwisted R G σ.toTwistingCocycle) X)
  have hr := congrArg
    (fun e : 𝟭 (VecTwisted R G σ.toTwistingCocycle) ≅
        doubleRightDualFunctor (VecTwisted R G σ.toTwistingCocycle) ↦ e.hom.app X)
    (canonicalPivotalCategory_pivotalIso σ.toTwistingCocycle)
  rw [hl, hr]
  apply ExactPairing.rightHom_ext (X := Xᘁ)
  apply homForm_ext
  intro i j h x φ
  obtain rfl : j = -i := eq_neg_of_add_eq_zero_right h
  change X.obj i at x
  have h' : -i + i = 0 := neg_add_cancel i
  rw [homForm_whiskerRight_comp]
  simp only [doubleRightDualNatIso_hom_app, ObjectProperty.FullSubcategory.comp_hom,
    TwistedGradedObject.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [homForm_drinfeldIso_hom X h h', homForm_whiskerRight_comp]
  change (σ.c i (-i) : R) * homForm (ε_ X Xᘁ) h' φ
      ((((quadraticTwist σ).hom.app X).hom i).hom x) =
    homForm (ε_ (Xᘁ) ((Xᘁ)ᘁ)) h
      (((doubleRightDualIso (fun n ↦ σ.ω n (-n) n) X).hom.hom i).hom x) φ
  rw [quadraticTwist_hom_app_hom]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, map_smul]
  rw [homForm_doubleRightDualIso_hom (fun n ↦ σ.ω n (-n) n) X h h']
  simp only [smul_eq_mul]
  have hx : (𝟙 (X.obj i) : X.obj i ⟶ X.obj i).hom x = x := rfl
  rw [hx]
  have hu := congrArg (fun z : Rˣ ↦ (z : R)) (quadraticForm_mul_c_neg σ i)
  simp only [Units.val_mul] at hu
  calc
    _ = ((σ.quadraticForm i : R) * (σ.c i (-i) : R)) *
        homForm (ε_ X Xᘁ) h' φ x := by ring
    _ = _ := by rw [hu]

variable (σ)

/-- The balanced structure induced by the canonical pivotal structure is the quadratic twist. -/
theorem balancedOfBraidedPivotal_canonical_eq_quadratic :
    letI := braidedCategory σ
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    balancedOfBraidedPivotal (VecTwisted R G σ.toTwistingCocycle) =
      quadraticBalancedCategory σ := by
  let _ := braidedCategory σ
  rw [← balancedOfBraidedPivotal_pivotalOfBalanced (quadraticBalancedCategory σ)]
  congr 1
  exact (pivotalOf_quadraticBalancedCategory_eq_canonical (σ := σ)).symm

-- The next two statements are deliberately not `@[simp]`. Their left-hand sides are not in simp
-- normal form: `balancedOfBraidedPivotal_twist_hom_app` rewrites the balanced twist into the
-- composite of the pivotal comparison with the inverse Drinfeld isomorphism, so simp would
-- destroy the pattern before either lemma could fire. In simp normal form the same value is
-- supplied by `quadraticTwist_hom_app_hom` and `quadraticTwist_inv_app_hom`, which apply after
-- rewriting with `balancedOfBraidedPivotal_canonical_eq_quadratic`; the statements below remain
-- the `rw`-level interface to the canonical twist.
/-- The twist induced by the canonical pivotal structure acts in degree `g` by `q(g)`. -/
theorem canonicalTwist_hom_app_hom (X : VecTwisted R G σ.toTwistingCocycle)
    (g : Additive G) :
    letI := braidedCategory σ
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    (((balancedOfBraidedPivotal (VecTwisted R G σ.toTwistingCocycle)).twist.hom.app X).hom g) =
      (σ.quadraticForm g : R) • 𝟙 (X.obj g) := by
  let _ := braidedCategory σ
  let _ := canonicalPivotalCategory σ.toTwistingCocycle
  rw [balancedOfBraidedPivotal_canonical_eq_quadratic]
  exact quadraticTwist_hom_app_hom σ X g

/-- The inverse canonical twist acts in degree `g` by `q(g)⁻¹`. -/
theorem canonicalTwist_inv_app_hom (X : VecTwisted R G σ.toTwistingCocycle)
    (g : Additive G) :
    letI := braidedCategory σ
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    (((balancedOfBraidedPivotal (VecTwisted R G σ.toTwistingCocycle)).twist.inv.app X).hom g) =
      (((σ.quadraticForm g)⁻¹ : Rˣ) : R) • 𝟙 (X.obj g) := by
  let _ := braidedCategory σ
  let _ := canonicalPivotalCategory σ.toTwistingCocycle
  rw [balancedOfBraidedPivotal_canonical_eq_quadratic]
  exact quadraticTwist_inv_app_hom σ X g

/-- On a graded line, the canonical forward twist is the quadratic scalar times the identity. -/
theorem canonicalTwist_hom_app_delta (g : G) :
    letI := braidedCategory σ
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    (balancedOfBraidedPivotal (VecTwisted R G σ.toTwistingCocycle)).twist.hom.app
        (delta (c := σ.toTwistingCocycle) g) =
      (σ.quadraticForm (.ofMul g) : R) • 𝟙 (delta g) := by
  let _ := braidedCategory σ
  let _ := canonicalPivotalCategory σ.toTwistingCocycle
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  by_cases hn : n = .ofMul g
  · subst n
    rw [canonicalTwist_hom_app_hom]
    rfl
  · exact (isZero_delta_obj_of_ne g hn).eq_of_src _ _

/-- On a graded line, the inverse canonical twist is the inverse quadratic scalar times the
identity. -/
theorem canonicalTwist_inv_app_delta (g : G) :
    letI := braidedCategory σ
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    (balancedOfBraidedPivotal (VecTwisted R G σ.toTwistingCocycle)).twist.inv.app
        (delta (c := σ.toTwistingCocycle) g) =
      (((σ.quadraticForm (.ofMul g))⁻¹ : Rˣ) : R) • 𝟙 (delta g) := by
  let _ := braidedCategory σ
  let _ := canonicalPivotalCategory σ.toTwistingCocycle
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  by_cases hn : n = .ofMul g
  · subst n
    rw [canonicalTwist_inv_app_hom]
    rfl
  · exact (isZero_delta_obj_of_ne g hn).eq_of_src _ _

private theorem braiding_delta_comp_braiding_delta_at_mul (g h : G) :
    letI := braidedCategory σ
    (((β_ (delta (c := σ.toTwistingCocycle) g)
        (delta (c := σ.toTwistingCocycle) h)).hom ≫
        (β_ (delta (c := σ.toTwistingCocycle) h)
          (delta (c := σ.toTwistingCocycle) g)).hom).hom
      (.ofMul g + .ofMul h)) =
    (((σ.bicharacter (.ofMul g) (.ofMul h) : R) •
      𝟙 (delta (c := σ.toTwistingCocycle) g ⊗ delta h)).hom
        (.ofMul g + .ofMul h)) := by
  let _ := braidedCategory σ
  let ι := GradedObject.Monoidal.ιTensorObj
    (delta (c := σ.toTwistingCocycle) g).obj
    (delta (c := σ.toTwistingCocycle) h).obj
    (.ofMul g) (.ofMul h) (.ofMul g + .ofMul h) rfl
  let e : (delta (c := σ.toTwistingCocycle) g ⊗ delta h).obj
        (.ofMul g + .ofMul h) ≅
      (delta (c := σ.toTwistingCocycle) (g * h)).obj (.ofMul g + .ofMul h) :=
    { hom := (deltaTensorIso (c := σ.toTwistingCocycle) g h).hom.hom _
      inv := (deltaTensorIso (c := σ.toTwistingCocycle) g h).inv.hom _
      hom_inv_id := congrArg (fun f ↦ f.hom (.ofMul g + .ofMul h))
        (deltaTensorIso (c := σ.toTwistingCocycle) g h).hom_inv_id
      inv_hom_id := congrArg (fun f ↦ f.hom (.ofMul g + .ofMul h))
        (deltaTensorIso (c := σ.toTwistingCocycle) g h).inv_hom_id }
  let _ : IsIso e.hom := e.isIso_hom
  let _ : IsIso (ι ≫ e.hom) := by
    rw [show ι ≫ e.hom =
      ((deltaObjIso g _ rfl).hom ⊗ₘ (deltaObjIso h _ rfl).hom) ≫
        (λ_ (ModuleCat.of R R)).hom ≫ (deltaObjIso (g * h) _ rfl).inv from
      ι_deltaTensorIso_hom_hom (c := σ.toTwistingCocycle) g h]
    infer_instance
  let _ : IsIso ι := IsIso.of_isIso_comp_right ι e.hom
  apply (cancel_epi ι).mp
  change ι ≫ (((β_ (delta (c := σ.toTwistingCocycle) g)
      (delta (c := σ.toTwistingCocycle) h)).hom ≫
      (β_ (delta (c := σ.toTwistingCocycle) h)
        (delta (c := σ.toTwistingCocycle) g)).hom).hom
        (.ofMul g + .ofMul h)) = _
  rw [ι_braiding_hom_braiding_hom_hom]
  simp only [ObjectProperty.smul_hom, TwistedGradedObject.smul_apply,
    Linear.comp_smul, ObjectProperty.FullSubcategory.id_hom, TwistedGradedObject.id_apply]
  change (σ.bicharacter (.ofMul g) (.ofMul h) : R) • ι =
    ((σ.bicharacter (.ofMul g) (.ofMul h) : R) • ι) ≫ 𝟙 _
  exact (Category.comp_id _).symm

/-- The double braiding of two graded lines is multiplication by the bicharacter. -/
theorem braiding_delta_comp_braiding_delta (g h : G) :
    letI := braidedCategory σ
    (β_ (delta (c := σ.toTwistingCocycle) g)
        (delta (c := σ.toTwistingCocycle) h)).hom ≫
        (β_ (delta (c := σ.toTwistingCocycle) h)
          (delta (c := σ.toTwistingCocycle) g)).hom =
      (σ.bicharacter (.ofMul g) (.ofMul h) : R) •
        𝟙 (delta (c := σ.toTwistingCocycle) g ⊗ delta h) := by
  let _ := braidedCategory σ
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  by_cases hn : n = .ofMul g + .ofMul h
  · subst n
    exact braiding_delta_comp_braiding_delta_at_mul σ g h
  · have hn' : n ≠ .ofMul (g * h) := by simpa only [ofMul_mul] using hn
    let e : (delta (c := σ.toTwistingCocycle) g ⊗ delta h).obj n ≅
        (delta (c := σ.toTwistingCocycle) (g * h)).obj n :=
      { hom := (deltaTensorIso (c := σ.toTwistingCocycle) g h).hom.hom n
        inv := (deltaTensorIso (c := σ.toTwistingCocycle) g h).inv.hom n
        hom_inv_id := congrArg (fun f ↦ f.hom n)
          (deltaTensorIso (c := σ.toTwistingCocycle) g h).hom_inv_id
        inv_hom_id := congrArg (fun f ↦ f.hom n)
          (deltaTensorIso (c := σ.toTwistingCocycle) g h).inv_hom_id }
    have hz := (isZero_delta_obj_of_ne (c := σ.toTwistingCocycle) (g * h) hn').of_iso e
    exact hz.eq_of_src _ _

/-- The quadratic twist is compatible with right duals. The proof is on all objects: after
expanding the evaluation pairing, the two sides act by `q(-g)` and `q(g)`, respectively. -/
theorem quadraticRibbonCategory :
    letI := braidedCategory σ
    letI := quadraticBalancedCategory σ
    RibbonCategory (VecTwisted R G σ.toTwistingCocycle) := by
  let _ := braidedCategory σ
  let _ := quadraticBalancedCategory σ
  rw [BalancedCategory.ribbonCategory_iff_forall_hasSelfDualTwist]
  intro X
  rw [BalancedCategory.hasSelfDualTwist_iff_evaluation (Xᘁ :
    VecTwisted R G σ.toTwistingCocycle)]
  apply homForm_ext
  intro i j h φ x
  change (Xᘁ).obj i at φ
  rw [homForm_whiskerRight_comp]
  rw [homForm_whiskerLeft_comp (BalancedCategory.twist.hom.app X) (ε_ X Xᘁ) h φ x]
  change homForm (ε_ X Xᘁ) h
      ((((quadraticTwist σ).hom.app Xᘁ).hom i).hom φ) x =
    homForm (ε_ X Xᘁ) h φ ((((quadraticTwist σ).hom.app X).hom j).hom x)
  rw [quadraticTwist_hom_app_hom, quadraticTwist_hom_app_hom]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, map_smul]
  obtain rfl : i = -j := eq_neg_of_add_eq_zero_left h
  change (σ.quadraticForm (-j) : R) • homForm (ε_ X Xᘁ) h φ x =
    (σ.quadraticForm j : R) • homForm (ε_ X Xᘁ) h φ x
  rw [σ.quadraticForm_neg]

/-- The twist induced by the canonical pivotal structure is ribbon. -/
theorem canonicalRibbonCategory :
    letI := braidedCategory σ
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    letI := balancedOfBraidedPivotal (VecTwisted R G σ.toTwistingCocycle)
    RibbonCategory (VecTwisted R G σ.toTwistingCocycle) := by
  let _ := braidedCategory σ
  let _ := canonicalPivotalCategory σ.toTwistingCocycle
  let B := @balancedOfBraidedPivotal (VecTwisted R G σ.toTwistingCocycle) _ _ _ _
    (canonicalPivotalCategory σ.toTwistingCocycle)
  let _ := B
  have hB : B = quadraticBalancedCategory σ :=
    balancedOfBraidedPivotal_canonical_eq_quadratic σ
  refine { twist_rightDual := fun X ↦ ?_ }
  change B.twist.hom.app Xᘁ = (B.twist.hom.app X)ᘁ
  rw [hB]
  exact @RibbonCategory.twist_rightDual (VecTwisted R G σ.toTwistingCocycle) _ _
    (braidedCategory σ) _ (quadraticBalancedCategory σ) (quadraticRibbonCategory σ) X

/-- The canonical pivotal structure on a braided pointed category is spherical. -/
theorem canonicalSphericalCategory :
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    SphericalCategory (VecTwisted R G σ.toTwistingCocycle) := by
  let _ := braidedCategory σ
  let _ := canonicalPivotalCategory σ.toTwistingCocycle
  exact sphericalCategory_of_ribbonCategory (canonicalRibbonCategory σ)

section Trace

variable [Fintype G]

omit [Fintype G] in
private theorem tensorUnit_categoricalTrace_apply
    (X : VecTwisted R G σ.toTwistingCocycle) (f : X ⟶ X) (i : Additive G)
    [ExactPairing (X.obj i) (Xᘁ.obj (-i))]
    (x : (𝟙_ (VecTwisted R G σ.toTwistingCocycle)).obj 0) :
    letI := braidedCategory σ
    (((GradedObject.Monoidal.tensorUnit₀
        (I := Additive G) (C := ModuleCat.{u} R)).hom ≫
      η_ (X.obj i) (Xᘁ.obj (-i)) ≫ (f.hom i ⊗ₘ 𝟙 (Xᘁ.obj (-i))) ≫
      𝟙 (X.obj i ⊗ Xᘁ.obj (-i)) ≫ (β_ (X.obj i) (Xᘁ.obj (-i))).hom ≫
      ε_ (X.obj i) (Xᘁ.obj (-i)) ≫ (GradedObject.Monoidal.tensorUnit₀
        (I := Additive G) (C := ModuleCat.{u} R)).inv).hom x) =
    LinearMap.projectiveTrace R (X.obj i) (f.hom i).hom • x := by
  let _ := braidedCategory σ
  apply (GradedObject.Monoidal.tensorUnit₀
    (I := Additive G) (C := ModuleCat.{u} R)).toLinearEquiv.injective
  repeat rw [ModuleCat.comp_apply]
  simp only [ModuleCat.hom_id, LinearMap.id_apply, map_smul]
  change ((GradedObject.Monoidal.tensorUnit₀
      (I := Additive G) (C := ModuleCat.{u} R)).hom.hom
    ((GradedObject.Monoidal.tensorUnit₀
      (I := Additive G) (C := ModuleCat.{u} R)).inv.hom _)) = _
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  let L : 𝟙_ (ModuleCat.{u} R) ⟶ 𝟙_ (ModuleCat.{u} R) :=
    η_ (X.obj i) (Xᘁ.obj (-i)) ≫ (f.hom i ⊗ₘ 𝟙 (Xᘁ.obj (-i))) ≫
      (β_ (X.obj i) (Xᘁ.obj (-i))).hom ≫ ε_ (X.obj i) (Xᘁ.obj (-i))
  change L.hom ((GradedObject.Monoidal.tensorUnit₀
    (I := Additive G) (C := ModuleCat.{u} R)).hom.hom x) = _
  have hL : L.hom 1 = LinearMap.projectiveTrace R (X.obj i) (f.hom i).hom := by
    dsimp only [L]
    rw [tensorHom_id]
    exact LinearMap.projectiveTrace_eq_categoricalTrace (f.hom i)
  calc
    L.hom ((GradedObject.Monoidal.tensorUnit₀
        (I := Additive G) (C := ModuleCat.{u} R)).hom.hom x) =
        L.hom (((GradedObject.Monoidal.tensorUnit₀
          (I := Additive G) (C := ModuleCat.{u} R)).hom.hom x) • (1 : R)) := by
          rw [smul_eq_mul, mul_one]
    _ = ((GradedObject.Monoidal.tensorUnit₀
        (I := Additive G) (C := ModuleCat.{u} R)).hom.hom x) • L.hom 1 := by
          rw [map_smul]
    _ = _ := by rw [hL, Iso.toLinearEquiv_apply, smul_eq_mul, smul_eq_mul, mul_comm]

omit [Fintype G] in
private theorem rightTrace_summand_eq_projectiveTrace
    (X : VecTwisted R G σ.toTwistingCocycle) (f : X ⟶ X) (i : Additive G)
    (x : (𝟙_ (VecTwisted R G σ.toTwistingCocycle)).obj 0) :
    letI (j : Additive G) : ExactPairing (X.obj j) (Xᘁ.obj (-j)) := by
      change ExactPairing (X.obj j) ((rightDual X).obj (-j))
      infer_instance
    letI := braidedCategory σ
    letI := quadraticBalancedCategory σ
    ((((σ.ω i (-i) i)⁻¹ : Rˣ) : R) •
      ((ε_ X Xᘁ).hom 0).hom
        (((β_ X Xᘁ).hom.hom 0).hom
          (((BalancedCategory.twist.hom.app X ▷ Xᘁ).hom 0).hom
            (((f ▷ Xᘁ).hom 0).hom
              ((GradedObject.Monoidal.ιTensorObj X.obj X.rightDual.obj
                i (-i) 0 (add_neg_cancel i)).hom
                ((η_ (X.obj i) (X.rightDual.obj (-i))).hom
                  ((GradedObject.Monoidal.tensorUnit₀
                    (I := Additive G) (C := ModuleCat.{u} R)).hom.hom x))))))) =
    LinearMap.projectiveTrace R (X.obj i) (f.hom i).hom • x := by
  let _ := braidedCategory σ
  let _ := quadraticBalancedCategory σ
  let _ (j : Additive G) : ExactPairing (X.obj j) (Xᘁ.obj (-j)) := by
    change ExactPairing (X.obj j) ((rightDual X).obj (-j))
    infer_instance
  repeat rw [← ModuleCat.comp_apply]
  rw [← tensorHom_id f Xᘁ, ← tensorHom_id (BalancedCategory.twist.hom.app X) Xᘁ,
    ι_tensorHom_hom_assoc, ι_tensorHom_hom_assoc]
  simp only [Functor.id_obj]; rw [ι_braiding_hom_hom_assoc]
  have heval : (ε_ X Xᘁ).hom = TwistedGradedObject.evaluation X.obj Xᘁ.obj :=
    rightDual_evaluation_hom X
  rw [heval]
  simp only [Linear.smul_comp, Category.assoc]
  have hev := TwistedGradedObject.ιTensorObj_evaluation_zero X.obj Xᘁ.obj (-i) i
    (neg_add_cancel i)
  rw [hev]
  have htw : ((BalancedCategory.twist.hom.app X).hom i) =
      (σ.quadraticForm i : R) • 𝟙 (X.obj i) := quadraticTwist_hom_app_hom σ X i
  rw [htw]
  simp only [ObjectProperty.FullSubcategory.id_hom, TwistedGradedObject.id_apply,
    eqToHom_refl, id_whiskerRight, Category.id_comp,
    MonoidalLinear.smul_whiskerRight, tensorHom_id, Linear.comp_smul, Linear.smul_comp]
  have hu := congrArg (fun z : Rˣ ↦ (z : R)) (quadraticForm_mul_c_neg σ i)
  simp only [Units.val_mul] at hu
  have hcu : (σ.c i (-i) : R) * (σ.quadraticForm i : R) =
      (σ.ω i (-i) i : R) := by rw [mul_comm, hu]
  simp only [smul_smul]
  rw [hcu]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, smul_smul, Units.inv_mul,
    one_smul]
  exact tensorUnit_categoricalTrace_apply σ X f i x

/-- The canonical right trace is the sum of the finite-projective traces of the homogeneous
components. The cancellation uses the actual associator cocycle. -/
theorem canonicalRightTrace_eq_sum_projectiveTrace
    (X : VecTwisted R G σ.toTwistingCocycle) (f : X ⟶ X) :
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    rightTrace f =
      (∑ g : G, LinearMap.projectiveTrace R (X.obj (.ofMul g)) (f.hom (.ofMul g)).hom) •
        𝟙 (𝟙_ (VecTwisted R G σ.toTwistingCocycle)) := by
  let _ := braidedCategory σ
  rw [← pivotalOf_quadraticBalancedCategory_eq_canonical (σ := σ)]
  let _ := quadraticBalancedCategory σ
  rw [rightTrace_pivotalOfBalanced]
  apply ObjectProperty.hom_ext
  apply CategoryTheory.GradedObject.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [rightDual_coevaluation_hom,
      TwistedGradedObject.coevaluation_zero (rightDual X).obj X.hasFiniteSupport Finset.univ
        (fun i hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
      ObjectProperty.smul_hom, TwistedGradedObject.smul_apply, ModuleCat.hom_smul,
      ObjectProperty.FullSubcategory.id_hom, map_sum, map_smul]
    rw [Fintype.sum_equiv Additive.ofMul
      (fun g : G ↦ LinearMap.projectiveTrace R (X.obj (.ofMul g)) (f.hom (.ofMul g)).hom)
      (fun i : Additive G ↦ LinearMap.projectiveTrace R (X.obj i) (f.hom i).hom)
      (fun _ ↦ rfl)]
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    let _ (j : Additive G) : ExactPairing (X.obj j) (Xᘁ.obj (-j)) := by
      change ExactPairing (X.obj j) ((rightDual X).obj (-j))
      infer_instance
    simpa only [ObjectProperty.FullSubcategory.id_hom, TwistedGradedObject.id_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using
      rightTrace_summand_eq_projectiveTrace σ X f i x
  · exact (isZero_tensorUnit_obj (c := σ.toTwistingCocycle) hn).eq_of_src _ _

/-- The canonical left trace has the same componentwise projective-trace formula. -/
theorem canonicalLeftTrace_eq_sum_projectiveTrace
    (X : VecTwisted R G σ.toTwistingCocycle) (f : X ⟶ X) :
    letI := canonicalPivotalCategory σ.toTwistingCocycle
    leftTrace f =
      (∑ g : G, LinearMap.projectiveTrace R (X.obj (.ofMul g)) (f.hom (.ofMul g)).hom) •
        𝟙 (𝟙_ (VecTwisted R G σ.toTwistingCocycle)) := by
  let _ := canonicalPivotalCategory σ.toTwistingCocycle
  let _ := canonicalSphericalCategory σ
  rw [SphericalCategory.leftTrace_eq_rightTrace]
  exact canonicalRightTrace_eq_sum_projectiveTrace σ X f

end Trace

section FieldTrace

variable {k : Type u} [Field k] [Fintype G]
  (τ : GradedObject.AbelianCocycle (Additive G) k)

/-- Over a field, the canonical right trace is the sum of the ordinary linear traces of the
homogeneous components. -/
theorem canonicalRightTrace_eq_sum_trace
    (X : VecTwisted k G τ.toTwistingCocycle) (f : X ⟶ X) :
    letI := canonicalPivotalCategory τ.toTwistingCocycle
    rightTrace f =
      (∑ g : G, LinearMap.trace k (X.obj (.ofMul g)) (f.hom (.ofMul g)).hom) •
        𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
  rw [canonicalRightTrace_eq_sum_projectiveTrace τ X f]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact LinearMap.congr_fun LinearMap.projectiveTrace_eq_trace _

/-- Over a field, the canonical left trace is the sum of the ordinary linear traces of the
homogeneous components. -/
theorem canonicalLeftTrace_eq_sum_trace
    (X : VecTwisted k G τ.toTwistingCocycle) (f : X ⟶ X) :
    letI := canonicalPivotalCategory τ.toTwistingCocycle
    leftTrace f =
      (∑ g : G, LinearMap.trace k (X.obj (.ofMul g)) (f.hom (.ofMul g)).hom) •
        𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
  rw [canonicalLeftTrace_eq_sum_projectiveTrace τ X f]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact LinearMap.congr_fun LinearMap.projectiveTrace_eq_trace _

/-- The canonical quantum dimension is the sum of the dimensions of the homogeneous
components. -/
theorem canonicalQuantumDim_eq_sum_finrank (X : VecTwisted k G τ.toTwistingCocycle) :
    letI := canonicalPivotalCategory τ.toTwistingCocycle
    letI := canonicalSphericalCategory τ
    quantumDim X =
      (∑ g : G, (Module.finrank k (X.obj (.ofMul g)) : k)) •
        𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
  let _ := canonicalPivotalCategory τ.toTwistingCocycle
  let _ := canonicalSphericalCategory τ
  rw [← trace_id, trace_eq_rightTrace, canonicalRightTrace_eq_sum_trace]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [ObjectProperty.FullSubcategory.id_hom, TwistedGradedObject.id_apply,
    ModuleCat.hom_id]
  rw [LinearMap.trace_id]

omit [Fintype G] in
/-- Every graded line has canonical quantum dimension one. -/
@[simp]
theorem canonicalQuantumDim_delta [Finite G] (g : G) :
    letI := canonicalPivotalCategory τ.toTwistingCocycle
    letI := canonicalSphericalCategory τ
    quantumDim (delta (c := τ.toTwistingCocycle) g) =
      𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
  let _ := Fintype.ofFinite G
  let _ := canonicalPivotalCategory τ.toTwistingCocycle
  let _ := canonicalSphericalCategory τ
  rw [canonicalQuantumDim_eq_sum_finrank]
  have hdiag : Module.finrank k
      ((delta (c := τ.toTwistingCocycle) g).obj (.ofMul g)) = 1 := by
    rw [(deltaObjIso (c := τ.toTwistingCocycle) g (.ofMul g) rfl).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  have hoff (h : G) (hh : h ≠ g) : Module.finrank k
      ((delta (c := τ.toTwistingCocycle) g).obj (.ofMul h)) = 0 := by
    let _ : Subsingleton ((delta (c := τ.toTwistingCocycle) g).obj (.ofMul h)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_delta_obj_of_ne g (Additive.ofMul.injective.ne hh))
    exact Module.finrank_zero_of_subsingleton
  rw [Fintype.sum_eq_single g (fun h hh ↦ by rw [hoff h hh, Nat.cast_zero])]
  rw [hdiag, Nat.cast_one, one_smul]

end FieldTrace

section Carrier

variable {k : Type u} [Field k]
  (c : GradedObject.TwistingCocycle (Additive G) k)

/-- The graded lines form a split simple family in the full pointed carrier over a field. This is
transported from the free carrier using the fact that finite projective vector spaces are free. -/
theorem isSplitSimpleFamily_delta :
    IsSplitSimpleFamily k (delta (c := c) : G → VecTwisted k G c) := by
  let _ : (free c).ι.EssSurj := ⟨fun X ↦ by
    have hX : free c X := by rw [free_eq_top]; trivial
    exact ⟨⟨X, hX⟩, ⟨Iso.refl X⟩⟩⟩
  exact (isSplitSimpleFamily_freeDelta (R := k) (c := c)).map (free c).ι

/-- The abelian structure on the pointed carrier, obtained from its split simple family. -/
instance abelianCategory : Abelian (VecTwisted k G c) :=
  (isSplitSimpleFamily_delta c).abelian

/-- The pointed carrier over a field is finite semisimple. -/
instance isFiniteSemisimpleCategory :
    IsFiniteSemisimpleCategory (VecTwisted k G c) :=
  (isSplitSimpleFamily_delta c).isFiniteSemisimpleCategory

omit [DecidableEq G] in
/-- Hom spaces of the pointed carrier are finite-dimensional, directly from the split simple
decomposition of the carrier. -/
instance finiteDimensional_hom (X Y : VecTwisted k G c) :
    FiniteDimensional k (X ⟶ Y) := by
  let _ := Classical.decEq G
  exact (isSplitSimpleFamily_delta c).moduleFinite_hom X Y

/-- The tensor unit is simple because it is the graded line in the neutral degree. -/
instance simple_tensorUnit : Simple (𝟙_ (VecTwisted k G c)) :=
  Simple.of_iso (tensorUnitIsoDelta (R := k) (c := c))

/-- For a finite grading group, its equivalence with the simple classes supplies their finite
indexing directly from the carrier. -/
noncomputable instance fintypeSimpleClasses [Fintype G] :
    Fintype (SimpleClasses (VecTwisted k G c)) :=
  Fintype.ofEquiv G (simpleClassesEquiv c)

end Carrier

section ModularMatrices

variable {k : Type u} [Field k] [IsAlgClosed k] [Fintype G]
  (τ : GradedObject.AbelianCocycle (Additive G) k)

/-- The S-matrix with simple classes reindexed by their grading degrees. -/
noncomputable def pointedSMatrix : Matrix G G k := by
  letI := braidedCategory τ
  letI := canonicalPivotalCategory τ.toTwistingCocycle
  exact (sMatrix k (VecTwisted k G τ.toTwistingCocycle)).submatrix
    (simpleClassesEquiv τ.toTwistingCocycle) (simpleClassesEquiv τ.toTwistingCocycle)

/-- The forward-twist matrix with simple classes reindexed by their grading degrees. -/
noncomputable def pointedThetaMatrix : Matrix G G k := by
  letI := braidedCategory τ
  letI := canonicalPivotalCategory τ.toTwistingCocycle
  exact (thetaMatrix k (VecTwisted k G τ.toTwistingCocycle)).submatrix
    (simpleClassesEquiv τ.toTwistingCocycle) (simpleClassesEquiv τ.toTwistingCocycle)

/-- The inverse-twist matrix with simple classes reindexed by their grading degrees. -/
noncomputable def pointedTMatrix : Matrix G G k := by
  letI := braidedCategory τ
  letI := canonicalPivotalCategory τ.toTwistingCocycle
  exact (tMatrix k (VecTwisted k G τ.toTwistingCocycle)).submatrix
    (simpleClassesEquiv τ.toTwistingCocycle) (simpleClassesEquiv τ.toTwistingCocycle)

/-- The charge-conjugation matrix with simple classes reindexed by grading degrees. -/
noncomputable def pointedDualMatrix : Matrix G G k :=
  (dualMatrix k (VecTwisted k G τ.toTwistingCocycle)).submatrix
    (simpleClassesEquiv τ.toTwistingCocycle) (simpleClassesEquiv τ.toTwistingCocycle)

omit [Fintype G] in
/-- The reindexed S-matrix is the bicharacter matrix. -/
theorem pointedSMatrix_apply [Finite G] (g h : G) :
    pointedSMatrix τ g h = (τ.bicharacter (.ofMul g) (.ofMul h) : k) := by
  let _ := Fintype.ofFinite G
  let _ := braidedCategory τ
  let _ := canonicalPivotalCategory τ.toTwistingCocycle
  let _ := canonicalSphericalCategory τ
  rw [pointedSMatrix, Matrix.submatrix_apply, simpleClassesEquiv_apply,
    simpleClassesEquiv_apply]
  let eg := SimpleClasses.classOfReprIso (delta (c := τ.toTwistingCocycle) g)
  let eh := SimpleClasses.classOfReprIso (delta (c := τ.toTwistingCocycle) h)
  rw [eg.sMatrix_eq_of_iso eh, braiding_delta_comp_braiding_delta]
  have hdim : leftDim (delta (c := τ.toTwistingCocycle) g ⊗ delta h) =
      𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
    calc
      leftDim (delta (c := τ.toTwistingCocycle) g ⊗ delta h) =
          leftDim (delta (c := τ.toTwistingCocycle) (g * h)) :=
        leftDim_congr (deltaTensorIso g h)
      _ = quantumDim (delta (c := τ.toTwistingCocycle) (g * h)) :=
        (quantumDim_eq_leftDim _).symm
      _ = 𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) :=
        canonicalQuantumDim_delta τ (g * h)
  rw [leftTrace_smul, leftTrace_id, hdim]
  simp only [End.of_smul, End.of_id, map_smul, map_one, smul_eq_mul, mul_one]

omit [Fintype G] in
/-- The reindexed forward twist is diagonal with entries `q(g)`. -/
theorem pointedThetaMatrix_apply (g h : G) :
    pointedThetaMatrix τ g h =
      if g = h then (τ.quadraticForm (.ofMul g) : k) else 0 := by
  classical
  let _ := braidedCategory τ
  let _ := canonicalPivotalCategory τ.toTwistingCocycle
  rw [pointedThetaMatrix, Matrix.submatrix_apply, simpleClassesEquiv_apply,
    simpleClassesEquiv_apply]
  by_cases hgh : g = h
  · subst h
    simp only [ite_true]
    let e := SimpleClasses.classOfReprIso (delta (c := τ.toTwistingCocycle) g)
    rw [e.thetaMatrix_eq_of_iso]
    rw [canonicalTwist_hom_app_delta]
    exact (endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl
  · have hc : SimpleClasses.classOf (delta (c := τ.toTwistingCocycle) g) ≠
        SimpleClasses.classOf (delta h) := by
      simpa only [← simpleClassesEquiv_apply] using
        (simpleClassesEquiv τ.toTwistingCocycle).injective.ne hgh
    rw [thetaMatrix_apply_ne hc, ite_eq_right hgh]

omit [Fintype G] in
/-- The reindexed inverse twist is diagonal with entries `q(g)⁻¹`. -/
theorem pointedTMatrix_apply (g h : G) :
    pointedTMatrix τ g h =
      if g = h then (((τ.quadraticForm (.ofMul g))⁻¹ : kˣ) : k) else 0 := by
  classical
  let _ := braidedCategory τ
  let _ := canonicalPivotalCategory τ.toTwistingCocycle
  rw [pointedTMatrix, Matrix.submatrix_apply, simpleClassesEquiv_apply,
    simpleClassesEquiv_apply]
  by_cases hgh : g = h
  · subst h
    simp only [ite_true]
    let e := SimpleClasses.classOfReprIso (delta (c := τ.toTwistingCocycle) g)
    let θ := (balancedOfBraidedPivotal
      (VecTwisted k G τ.toTwistingCocycle)).twist.inv
    have he : tMatrix k (VecTwisted k G τ.toTwistingCocycle)
        (SimpleClasses.classOf (delta g)) (SimpleClasses.classOf (delta g)) =
        endAlgEquivOfSimple k (delta g) (End.of (θ.app (delta g))) := by
      have hnat : θ.app (SimpleClasses.classOf (delta g)).repr ≫ e.hom =
          e.hom ≫ θ.app (delta g) :=
        (θ.naturality e.hom).symm
      rw [tMatrix_apply_eq, ← e.endAlgEquivOfSimple_conj, hnat, e.inv_hom_id_assoc]
    rw [he]
    change endAlgEquivOfSimple k (delta g)
      (End.of ((balancedOfBraidedPivotal
        (VecTwisted k G τ.toTwistingCocycle)).twist.inv.app (delta g))) = _
    rw [canonicalTwist_inv_app_delta]
    exact (endAlgEquivOfSimple_apply_eq_iff _ _).2 rfl
  · have hc : SimpleClasses.classOf (delta (c := τ.toTwistingCocycle) g) ≠
        SimpleClasses.classOf (delta h) := by
      simpa only [← simpleClassesEquiv_apply] using
        (simpleClassesEquiv τ.toTwistingCocycle).injective.ne hgh
    rw [tMatrix_apply_ne (C := VecTwisted k G τ.toTwistingCocycle) hc,
      ite_eq_right hgh]

omit [IsAlgClosed k] [Fintype G] in
/-- The reindexed charge-conjugation matrix sends each degree to its inverse. -/
theorem pointedDualMatrix_apply (g h : G) :
    pointedDualMatrix τ g h = if g = h⁻¹ then 1 else 0 := by
  classical
  rw [pointedDualMatrix, Matrix.submatrix_apply, simpleClassesEquiv_apply,
    simpleClassesEquiv_apply, dualMatrix_apply]
  have hi : Nonempty
      ((SimpleClasses.classOf (delta (c := τ.toTwistingCocycle) g)).repr ≅
        ((SimpleClasses.classOf (delta h)).repr)ᘁ) ↔ g = h⁻¹ := by
    constructor
    · intro hdual
      have hc : SimpleClasses.classOf (delta (c := τ.toTwistingCocycle) g) =
          (SimpleClasses.classOf (delta h)).dual :=
        (SimpleClasses.eq_dual_iff _ _).2 hdual
      rw [SimpleClasses.dual_classOf] at hc
      have hc' : SimpleClasses.classOf (delta (c := τ.toTwistingCocycle) g) =
          SimpleClasses.classOf (delta h⁻¹) := hc.trans
        ((SimpleClasses.classOf_eq_iff_nonempty_iso _ _).2 ⟨rightDualDeltaIso h⟩)
      apply (simpleClassesEquiv τ.toTwistingCocycle).injective
      simp only [simpleClassesEquiv_apply]
      exact hc'
    · rintro rfl
      apply (SimpleClasses.eq_dual_iff _ _).1
      rw [SimpleClasses.dual_classOf]
      exact (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).2
        ⟨(rightDualDeltaIso h).symm⟩
  exact if_congr hi rfl rfl

omit [IsAlgClosed k] in
/-- The canonical global dimension of the pointed category is the cardinality of its grading
group. -/
theorem canonicalGlobalDim :
    letI := canonicalPivotalCategory τ.toTwistingCocycle
    letI := canonicalSphericalCategory τ
    globalDim (VecTwisted k G τ.toTwistingCocycle) =
      (Fintype.card G : k) • 𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
  let _ := canonicalPivotalCategory τ.toTwistingCocycle
  let _ := canonicalSphericalCategory τ
  rw [globalDim_eq_sum_quantumDim_comp_quantumDim]
  have hdim (g : G) :
      quantumDim ((simpleClassesEquiv τ.toTwistingCocycle g).repr) =
        𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
    rw [simpleClassesEquiv_apply]
    calc
      quantumDim ((SimpleClasses.classOf
          (delta (c := τ.toTwistingCocycle) g)).repr) =
          quantumDim (delta (c := τ.toTwistingCocycle) g) :=
        quantumDim_congr (SimpleClasses.classOfReprIso _)
      _ = 𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) :=
        canonicalQuantumDim_delta τ g
  calc
    (∑ S : SimpleClasses (VecTwisted k G τ.toTwistingCocycle),
        quantumDim S.repr ≫ quantumDim S.repr) =
        ∑ g : G, quantumDim ((simpleClassesEquiv τ.toTwistingCocycle g).repr) ≫
          quantumDim ((simpleClassesEquiv τ.toTwistingCocycle g).repr) :=
      (Fintype.sum_equiv (simpleClassesEquiv τ.toTwistingCocycle) _ _ fun _ ↦ rfl).symm
    _ = ∑ _g : G, 𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [hdim, Category.comp_id]
    _ = (Fintype.card G : k) •
        𝟙 (𝟙_ (VecTwisted k G τ.toTwistingCocycle)) := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]

end ModularMatrices
end TauCeti.VecTwisted
