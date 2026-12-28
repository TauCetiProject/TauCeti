/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Coherence
public import TauCeti.Algebra.Category.FrobeniusModuleCat.MarkedFiltered.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange
/-!
# Coefficient functor for marked filtered Frobenius modules

Given a commutative `k`-algebra `K` with a `k`-algebra automorphism `σ` and a finite tuple
`P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom` of projective graded pieces, base change
along `K → R ⊗[k] K` equips every commutative `k`-algebra `R` with the type
`MarkedFormalTypeClasses (gradedExtend P R)` of isomorphism classes of marked filtered modules over
`(R ⊗[k] K, id_R ⊗ σ)`. Functoriality in `R` defines the coefficient functor
`markedFormalTypeFunctor P : CommAlgCat.{u} k ⥤ Type u`, together with its natural
change-of-marking action `markingAction P R` of `(i : Fin n) → Aut (P i)`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), Definition 2.3.1, §3.1.2, and Appendices A.3 and A.6.
-/

public noncomputable section

open CategoryTheory Limits TensorProduct

universe u v w

section TensorCoefficients

variable {k : Type v} {K : Type u} [CommRing k] [CommRing K] [Algebra k K]

namespace TauCeti.FrobeniusModuleCat

open _root_.Algebra.TensorProduct (includeRightRingHom rTensor)
open TauCeti.Algebra.TensorProduct (baseChangeAutHom)

variable {σ : K ≃ₐ[k] K} {n : ℕ}

/-- Scalar extension of a graded tuple `P` from `K` to `R ⊗[k] K`. -/
abbrev gradedExtend (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    (R : CommAlgCat.{u} k) :
    Fin n → FrobeniusModuleCat (baseChangeAutHom R K σ).toRingEquiv.toRingHom :=
  fun i ↦
    (extendScalars (includeRightRingHom (R := k) (A := R) (B := K))
      (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R)).obj (P i)

/-- Canonical comparison isomorphism identifying base change of `gradedExtend P R i` along
`Algebra.TensorProduct.rTensor K f.hom` with `gradedExtend P S i`. -/
def gradedExtendMapIso (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : Fin n) :
    (extendScalars (rTensor K f.hom).toRingHom
      (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom)).obj (gradedExtend P R i) ≅
      gradedExtend P S i :=
  ((extendScalarsComp' (includeRightRingHom (R := k) (A := R) (B := K))
    (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R)
    (rTensor K f.hom).toRingHom (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom)
    (includeRightRingHom (R := k) (A := S) (B := K))
    (congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeRight f.hom (.id k K))).symm
    (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp S)).app (P i)).symm

@[simp]
theorem gradedExtendMapIso_hom_hom_f (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : Fin n) :
    (gradedExtendMapIso P f i).hom.hom.f =
      (ModuleCat.extendScalarsComp' (includeRightRingHom (R := k) (A := R) (B := K))
        (rTensor K f.hom).toRingHom (includeRightRingHom (R := k) (A := S) (B := K))
        (congrArg AlgHom.toRingHom
          (Algebra.TensorProduct.map_comp_includeRight f.hom (.id k K))).symm).inv.app
        (P i).carrier :=
  extendScalarsComp'_inv_app_hom_f _ _ _ _ _ _ _ _

@[simp]
theorem gradedExtendMapIso_inv_hom_f (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : Fin n) :
    (gradedExtendMapIso P f i).inv.hom.f =
      (ModuleCat.extendScalarsComp' (includeRightRingHom (R := k) (A := R) (B := K))
        (rTensor K f.hom).toRingHom (includeRightRingHom (R := k) (A := S) (B := K))
        (congrArg AlgHom.toRingHom
          (Algebra.TensorProduct.map_comp_includeRight f.hom (.id k K))).symm).hom.app
        (P i).carrier :=
  extendScalarsComp'_hom_app_hom_f _ _ _ _ _ _ _ _

/-- The base-change comparison is natural in morphisms between graded pieces. -/
@[reassoc]
theorem gradedExtendMapIso_naturality (P Q : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) {i : Fin n} (φ : P i ⟶ Q i) :
    (extendScalars (rTensor K f.hom).toRingHom
      (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom)).map
        ((extendScalars (includeRightRingHom (R := k) (A := R) (B := K))
          (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R)).map φ) ≫
      (gradedExtendMapIso Q f i).hom =
      (gradedExtendMapIso P f i).hom ≫
        (extendScalars (includeRightRingHom (R := k) (A := S) (B := K))
          (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp S)).map φ := by
  simpa only [gradedExtendMapIso, Functor.comp_map, Iso.symm_hom, Iso.app_inv] using
    (extendScalarsComp' (includeRightRingHom (R := k) (A := R) (B := K))
      (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R)
      (rTensor K f.hom).toRingHom (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom)
      (includeRightRingHom (R := k) (A := S) (B := K))
      (congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeRight f.hom (.id k K))).symm
      (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp S)).inv.naturality φ

/-- Applying the identity base-change comparison recovers the class unchanged. -/
private theorem mapGrading_gradedExtendMapIso_id
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] (R : CommAlgCat.{u} k)
    (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P (𝟙 R))
      (MarkedFormalTypeClasses.extendScalars (rTensor K (𝟙 R : R ⟶ R).hom).toRingHom
        (σ.rTensor_toRingHom_comp_baseChangeAutHom (𝟙 R : R ⟶ R).hom) x) = x := by
  -- Generalize the ring map so substitution can expose the identity for `extendScalars_id`.
  have haux (id₂ : R ⊗[k] K →+* R ⊗[k] K) (hid : id₂ = RingHom.id _)
      (hidσ : id₂.comp (baseChangeAutHom R K σ).toRingEquiv.toRingHom =
        (baseChangeAutHom R K σ).toRingEquiv.toRingHom.comp id₂)
      (hcomp : id₂.comp (includeRightRingHom (R := k) (A := R) (B := K)) =
        includeRightRingHom (R := k) (A := R) (B := K)) :
      MarkedFormalTypeClasses.mapGrading
        (P := fun i ↦ (extendScalars id₂ hidσ).obj (gradedExtend P R i))
        (Q := gradedExtend P R)
        (fun i ↦ ((extendScalarsComp' (includeRightRingHom (R := k) (A := R) (B := K))
        (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R)
        id₂ hidσ (includeRightRingHom (R := k) (A := R) (B := K)) hcomp.symm
        (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R)).app (P i)).symm)
        (MarkedFormalTypeClasses.extendScalars id₂ hidσ x) = x := by
    subst hid
    convert MarkedFormalTypeClasses.extendScalars_id
      (R := R ⊗[k] K) (σ := (baseChangeAutHom R K σ).toRingEquiv.toRingHom) rfl x using 2
    funext i; exact Iso.ext (extendScalarsComp'_comp_id_inv_app _ _ (P i))
  exact haux _
    (congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_id (R := k) (A := R) (B := K))) _
    (congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeRight (.id k R) (.id k K)))

/-- Applying the base-change comparison is compatible with composition of algebra maps. -/
private theorem mapGrading_gradedExtendMapIso_comp
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P (f ≫ g))
      (MarkedFormalTypeClasses.extendScalars (rTensor K (f ≫ g).hom).toRingHom
        (σ.rTensor_toRingHom_comp_baseChangeAutHom (f ≫ g).hom) x) =
      MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P g)
        (MarkedFormalTypeClasses.extendScalars (P := gradedExtend P S)
          (rTensor K g.hom).toRingHom (σ.rTensor_toRingHom_comp_baseChangeAutHom g.hom)
          (MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
            (MarkedFormalTypeClasses.extendScalars (P := gradedExtend P R)
              (rTensor K f.hom).toRingHom
              (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom) x))) := by
  rw [MarkedFormalTypeClasses.extendScalars_mapGrading, ← MarkedFormalTypeClasses.mapGrading_trans]
  -- Generalize the ring map so substitution exposes the composite for `extendScalars_comp`.
  have haux (gh : R ⊗[k] K →+* T ⊗[k] K)
      (hgh_eq : (rTensor K g.hom).toRingHom.comp (rTensor K f.hom).toRingHom = gh)
      (hgh : gh.comp (baseChangeAutHom R K σ).toRingEquiv.toRingHom =
        (baseChangeAutHom T K σ).toRingEquiv.toRingHom.comp gh)
      (hcomp : gh.comp (includeRightRingHom (R := k) (A := R) (B := K)) =
        includeRightRingHom (R := k) (A := T) (B := K)) :
      MarkedFormalTypeClasses.mapGrading
        (P := fun i ↦ (extendScalars gh hgh).obj (gradedExtend P R i))
        (Q := gradedExtend P T)
        (fun i ↦ ((extendScalarsComp' (includeRightRingHom (R := k) (A := R) (B := K))
        (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R) gh hgh
        (includeRightRingHom (R := k) (A := T) (B := K)) hcomp.symm
        (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp T)).app (P i)).symm)
        (MarkedFormalTypeClasses.extendScalars gh hgh x) =
      MarkedFormalTypeClasses.mapGrading (fun i ↦
        (extendScalars (rTensor K g.hom).toRingHom
          (σ.rTensor_toRingHom_comp_baseChangeAutHom g.hom)).mapIso
          (gradedExtendMapIso P f i)
          ≪≫ gradedExtendMapIso P g i)
        (MarkedFormalTypeClasses.extendScalars (rTensor K g.hom).toRingHom
          (σ.rTensor_toRingHom_comp_baseChangeAutHom g.hom)
          (MarkedFormalTypeClasses.extendScalars (P := gradedExtend P R)
            (rTensor K f.hom).toRingHom (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom) x)) := by
    subst hgh_eq
    rw [← MarkedFormalTypeClasses.extendScalars_comp (rTensor K f.hom).toRingHom
        (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom) (rTensor K g.hom).toRingHom
        (σ.rTensor_toRingHom_comp_baseChangeAutHom g.hom) hgh,
      ← MarkedFormalTypeClasses.mapGrading_trans]
    congr 1
    funext i
    exact Iso.ext (extendScalarsComp'_assoc_inv_app _ _ _ _ _ _ _
      (congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeRight f.hom (.id k K)))
      _ hgh _ hcomp _ (P i)).symm
  exact haux _ (congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.map_comp g.hom f.hom (AlgHom.id k K) (AlgHom.id k K))).symm _
    (congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeRight (f ≫ g).hom (.id k K)))

/-- The coefficient functor of marked filtered modules with graded tuple `P`. -/
@[expose] def markedFormalTypeFunctor (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] : CommAlgCat.{u} k ⥤ Type u where
  obj R := MarkedFormalTypeClasses (gradedExtend P R)
  map {R _} f := TypeCat.ofHom fun x ↦ MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
    (MarkedFormalTypeClasses.extendScalars (P := gradedExtend P R)
      (rTensor K f.hom).toRingHom (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom) x)
  map_id R := by ext x; exact mapGrading_gradedExtendMapIso_id P R x
  map_comp f g := by ext x; exact mapGrading_gradedExtendMapIso_comp P f g x

@[simp] theorem markedFormalTypeFunctor_obj
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] (R : CommAlgCat.{u} k) :
    (markedFormalTypeFunctor P).obj R = MarkedFormalTypeClasses (gradedExtend P R) := (rfl)

/-- The coefficient functor maps by extending scalars and transporting the marking. -/
@[simp] theorem markedFormalTypeFunctor_map_apply
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    (markedFormalTypeFunctor P).map f x =
      MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
        (MarkedFormalTypeClasses.extendScalars (P := gradedExtend P R)
          (rTensor K f.hom).toRingHom (σ.rTensor_toRingHom_comp_baseChangeAutHom f.hom) x) := (rfl)

/-- The coefficient functor sends the base point over `R` to the base point over `S`. -/
@[simp] theorem markedFormalTypeFunctor_map_basepoint
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (markedFormalTypeFunctor P).map f (MarkedFormalTypeClasses.basepoint (gradedExtend P R)) =
      MarkedFormalTypeClasses.basepoint (gradedExtend P S) := by
  rw [markedFormalTypeFunctor_map_apply, MarkedFormalTypeClasses.extendScalars_basepoint,
    MarkedFormalTypeClasses.mapGrading_basepoint]

/-- Extend a tuple of graded automorphisms along `K → R ⊗[k] K`. -/
def gradedExtendMapAut (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    (R : CommAlgCat.{u} k) : ((i : Fin n) → Aut (P i)) →*
      ((i : Fin n) → Aut (gradedExtend P R i)) :=
  let F := extendScalars (includeRightRingHom (R := k) (A := R) (B := K))
    (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R)
  MonoidHom.piMap fun i ↦ F.mapAut (P i)

@[simp]
theorem gradedExtendMapAut_apply (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    (R : CommAlgCat.{u} k) (h : (i : Fin n) → Aut (P i)) (i : Fin n) :
    gradedExtendMapAut P R h i =
      (extendScalars (includeRightRingHom (R := k) (A := R) (B := K))
        (σ.includeRightRingHom_comp_eq_baseChangeAutHom_comp R)).mapAut
        (P i) (h i) :=
  (rfl)

/-- Graded automorphisms act on marked formal types by changing the marking after base change. -/
instance markingAction (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] (R : CommAlgCat.{u} k) :
    MulAction ((i : Fin n) → Aut (P i)) ((markedFormalTypeFunctor P).obj R) :=
  MulAction.compHom (MarkedFormalTypeClasses (gradedExtend P R)) (gradedExtendMapAut P R)

/-- Changing the marking uses the extensions of the graded automorphisms. -/
@[simp] theorem markingAction_smul_def (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] (R : CommAlgCat.{u} k)
    (h : (i : Fin n) → Aut (P i)) (x : (markedFormalTypeFunctor P).obj R) :
    h • x =
      HSMul.hSMul (β := MarkedFormalTypeClasses (gradedExtend P R)) (gradedExtendMapAut P R h) x :=
  (rfl)

/-- The coefficient functor is equivariant for the change-of-marking action. -/
theorem markedFormalTypeFunctor_map_smul (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (h : (i : Fin n) → Aut (P i)) (x : (markedFormalTypeFunctor P).obj R) :
    (markedFormalTypeFunctor P).map f (h • x) = h • (markedFormalTypeFunctor P).map f x := by
  rw [markingAction_smul_def P S, markingAction_smul_def P R h x]
  rw [markedFormalTypeFunctor_map_apply P f, markedFormalTypeFunctor_map_apply P f x]
  -- Use the underlying class types to rewrite the scalar extension of `x`.
  change MarkedFormalTypeClasses (gradedExtend P R) at x
  change (_ : MarkedFormalTypeClasses (gradedExtend P S)) = _
  rw [MarkedFormalTypeClasses.extendScalars_smul, MarkedFormalTypeClasses.smul_def]
  refine Eq.trans ?_ (MarkedFormalTypeClasses.smul_def (P := gradedExtend P S)
    (gradedExtendMapAut P S h) _).symm
  rw [← MarkedFormalTypeClasses.mapGrading_trans, ← MarkedFormalTypeClasses.mapGrading_trans]
  congr 1
  funext i
  exact Iso.ext (gradedExtendMapIso_naturality P P f (h i).asIso.hom)

end TauCeti.FrobeniusModuleCat

end TensorCoefficients
