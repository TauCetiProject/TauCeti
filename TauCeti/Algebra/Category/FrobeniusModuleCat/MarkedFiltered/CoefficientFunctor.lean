/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Coherence
public import TauCeti.Algebra.Category.FrobeniusModuleCat.MarkedFiltered.Basic
/-!
# Coefficient functor for marked filtered Frobenius modules

Given a commutative `k`-algebra `K` with a `k`-algebra automorphism `σ` and a finite tuple
`P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom` of projective graded pieces, base change
along `K → R ⊗[k] K` equips every commutative `k`-algebra `R` with the type
`MarkedFormalTypeClasses (gradedExtend P R)` of isomorphism classes of marked filtered modules over
`(R ⊗[k] K, id_R ⊗ σ)`. Functoriality in `R` defines the coefficient functor
`markedFormalTypeFunctor P : CommAlgCat.{u} k ⥤ Type u`, together with its natural
change-of-marking action of `(i : Fin n) → Aut (P i)`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), Definition 2.3.1, §3.1.2, and Appendices A.3 and A.6.
-/

public noncomputable section

open CategoryTheory Limits TensorProduct

universe u

section TensorCoefficients

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]

local notation "includeRight(" A₀ ")" =>
  Algebra.TensorProduct.includeRightRingHom (R := k) (A := A₀) (B := K)

namespace AlgEquiv

/-- The coefficient-ring shift `id_R ⊗ σ` on `R ⊗[k] K`. -/
def coeffShift (σ : K ≃ₐ[k] K) (R : CommAlgCat.{u} k) : R ⊗[k] K ≃+* R ⊗[k] K :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R) σ).toRingEquiv
@[simp] theorem coeffShift_tmul (σ : K ≃ₐ[k] K) (R : CommAlgCat.{u} k) (r : R) (x : K) :
    coeffShift σ R (r ⊗ₜ[k] x) = r ⊗ₜ[k] σ x := (rfl)

/-- The right tensor inclusion intertwines `σ` with `coeffShift σ R`. -/
theorem includeRightRingHom_comp_shift (σ : K ≃ₐ[k] K) (R : CommAlgCat.{u} k) :
    (includeRight(R)).comp σ.toRingEquiv.toRingHom =
      (coeffShift σ R).toRingHom.comp (includeRight(R)) := by
  ext x
  simp only [RingHom.comp_apply, Algebra.TensorProduct.includeRightRingHom_apply]
  exact (coeffShift_tmul σ R 1 x).symm

end AlgEquiv

namespace CommAlgCat.Hom

/-- The induced ring homomorphism `f ⊗ id_K : R ⊗[k] K →+* S ⊗[k] K`. -/
def coeffMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) : R ⊗[k] K →+* S ⊗[k] K :=
  (Algebra.TensorProduct.rTensor K f.hom).toRingHom

@[simp] theorem coeffMap_tmul {R S : CommAlgCat.{u} k} (f : R ⟶ S) (r : R) (x : K) :
    coeffMap f (r ⊗ₜ[k] x) = f.hom r ⊗ₜ[k] x := (rfl)

/-- `coeffMap f` intertwines the coefficient-ring shifts. -/
theorem coeffMap_comp_shift {R S : CommAlgCat.{u} k} (f : R ⟶ S) (σ : K ≃ₐ[k] K) :
    (coeffMap (K := K) f).comp (σ.coeffShift R).toRingHom =
      (σ.coeffShift S).toRingHom.comp (coeffMap f) :=
  congrArg AlgHom.toRingHom
    ((Algebra.TensorProduct.map_comp f.hom (AlgHom.id k R) (AlgHom.id k K) σ.toAlgHom).symm.trans
      (Algebra.TensorProduct.map_comp (AlgHom.id k S) f.hom σ.toAlgHom (AlgHom.id k K)))

@[simp] theorem coeffMap_comp_includeRight {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (coeffMap (K := K) f).comp (includeRight(R)) = includeRight(S) :=
  congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp_includeRight f.hom (AlgHom.id k K))

theorem coeffMap_comp {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    coeffMap (K := K) (f ≫ g) = (coeffMap g).comp (coeffMap f) :=
  congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.map_comp g.hom f.hom (AlgHom.id k K) (AlgHom.id k K))

end CommAlgCat.Hom

@[simp] theorem CommAlgCat.coeffMap_id (R : CommAlgCat.{u} k) :
    CommAlgCat.Hom.coeffMap (K := K) (𝟙 R) = RingHom.id (R ⊗[k] K) :=
  congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_id (R := k) (A := R) (B := K))

namespace TauCeti.FrobeniusModuleCat

variable {σ : K ≃ₐ[k] K} {n : ℕ}

/-- Scalar extension of a graded tuple `P` from `K` to `R ⊗[k] K`. -/
abbrev gradedExtend (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    (R : CommAlgCat.{u} k) : Fin n → FrobeniusModuleCat (σ.coeffShift R).toRingHom :=
  fun i ↦ (extendScalars (includeRight(R)) (σ.includeRightRingHom_comp_shift R)).obj (P i)

/-- Canonical comparison isomorphism identifying base change of `gradedExtend P R i` along
`f.coeffMap` with `gradedExtend P S i`. -/
def gradedExtendMapIso (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : Fin n) :
    (extendScalars f.coeffMap (f.coeffMap_comp_shift σ)).obj (gradedExtend P R i) ≅
      gradedExtend P S i :=
  ((extendScalarsComp' (includeRight(R)) (σ.includeRightRingHom_comp_shift R)
    f.coeffMap (f.coeffMap_comp_shift σ) (includeRight(S)) f.coeffMap_comp_includeRight.symm
    (σ.includeRightRingHom_comp_shift S)).app (P i)).symm

@[simp]
theorem gradedExtendMapIso_hom_hom_f (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : Fin n) :
    (gradedExtendMapIso P f i).hom.hom.f =
      (ModuleCat.extendScalarsComp' (includeRight(R)) f.coeffMap (includeRight(S))
        f.coeffMap_comp_includeRight.symm).inv.app (P i).carrier :=
  extendScalarsComp'_inv_app_hom_f _ _ _ _ _ _ _ _

@[simp]
theorem gradedExtendMapIso_inv_hom_f (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : Fin n) :
    (gradedExtendMapIso P f i).inv.hom.f =
      (ModuleCat.extendScalarsComp' (includeRight(R)) f.coeffMap (includeRight(S))
        f.coeffMap_comp_includeRight.symm).hom.app (P i).carrier :=
  extendScalarsComp'_hom_app_hom_f _ _ _ _ _ _ _ _

/-- The base-change comparison is natural in morphisms between graded pieces. -/
theorem gradedExtendMapIso_naturality (P Q : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) {i : Fin n} (φ : P i ⟶ Q i) :
    (extendScalars f.coeffMap (f.coeffMap_comp_shift σ)).map
        ((extendScalars (includeRight(R)) (σ.includeRightRingHom_comp_shift R)).map φ) ≫
      (gradedExtendMapIso Q f i).hom =
      (gradedExtendMapIso P f i).hom ≫
        (extendScalars (includeRight(S)) (σ.includeRightRingHom_comp_shift S)).map φ := by
  simpa only [gradedExtendMapIso, Functor.comp_map, Iso.symm_hom, Iso.app_inv] using
    (extendScalarsComp' (includeRight(R)) (σ.includeRightRingHom_comp_shift R)
      f.coeffMap (f.coeffMap_comp_shift σ) (includeRight(S)) f.coeffMap_comp_includeRight.symm
      (σ.includeRightRingHom_comp_shift S)).inv.naturality φ

/-- Applying the identity base-change comparison recovers the class unchanged. -/
theorem mapGrading_gradedExtendMapIso_id (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] (R : CommAlgCat.{u} k)
    (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P (𝟙 R))
      (MarkedFormalTypeClasses.extendScalars (CommAlgCat.Hom.coeffMap (K := K) (𝟙 R))
        (CommAlgCat.Hom.coeffMap_comp_shift (𝟙 R) σ) x) = x := by
  have haux (id₂ : R ⊗[k] K →+* R ⊗[k] K) (hid : id₂ = RingHom.id _)
      (hidσ : id₂.comp (σ.coeffShift R).toRingHom = (σ.coeffShift R).toRingHom.comp id₂)
      (hcomp : id₂.comp (includeRight(R)) = includeRight(R)) :
      MarkedFormalTypeClasses.mapGrading
        (P := fun i ↦ (extendScalars id₂ hidσ).obj (gradedExtend P R i))
        (Q := gradedExtend P R)
        (fun i ↦ ((extendScalarsComp' (includeRight(R))
        (σ.includeRightRingHom_comp_shift R) id₂ hidσ (includeRight(R)) hcomp.symm
        (σ.includeRightRingHom_comp_shift R)).app (P i)).symm)
        (MarkedFormalTypeClasses.extendScalars id₂ hidσ x) = x := by
    subst hid
    convert MarkedFormalTypeClasses.extendScalars_id
      (R := R ⊗[k] K) (σ := (σ.coeffShift R).toRingHom) rfl x using 2
    funext i; exact Iso.ext (extendScalarsComp'_inv_app_id _ _ (RingHom.id _) rfl hidσ hcomp (P i))
  exact haux _ (R.coeffMap_id) _ (CommAlgCat.Hom.coeffMap_comp_includeRight (𝟙 R))

/-- Applying the base-change comparison is compatible with composition of algebra maps. -/
theorem mapGrading_gradedExtendMapIso_comp (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P (f ≫ g))
      (MarkedFormalTypeClasses.extendScalars (CommAlgCat.Hom.coeffMap (K := K) (f ≫ g))
        (CommAlgCat.Hom.coeffMap_comp_shift (f ≫ g) σ) x) =
      MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P g)
        (MarkedFormalTypeClasses.extendScalars g.coeffMap (g.coeffMap_comp_shift σ)
          (MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
            (MarkedFormalTypeClasses.extendScalars f.coeffMap
              (f.coeffMap_comp_shift σ) x))) := by
  rw [MarkedFormalTypeClasses.extendScalars_mapGrading, ← MarkedFormalTypeClasses.mapGrading_trans]
  have haux (gh : R ⊗[k] K →+* T ⊗[k] K) (hgh_eq : g.coeffMap.comp f.coeffMap = gh)
      (hgh : gh.comp (σ.coeffShift R).toRingHom = (σ.coeffShift T).toRingHom.comp gh)
      (hcomp : gh.comp (includeRight(R)) = includeRight(T)) :
      MarkedFormalTypeClasses.mapGrading
        (P := fun i ↦ (extendScalars gh hgh).obj (gradedExtend P R i))
        (Q := gradedExtend P T)
        (fun i ↦ ((extendScalarsComp' (includeRight(R))
        (σ.includeRightRingHom_comp_shift R) gh hgh (includeRight(T)) hcomp.symm
        (σ.includeRightRingHom_comp_shift T)).app (P i)).symm)
        (MarkedFormalTypeClasses.extendScalars gh hgh x) =
      MarkedFormalTypeClasses.mapGrading (fun i ↦
        (extendScalars g.coeffMap (g.coeffMap_comp_shift σ)).mapIso (gradedExtendMapIso P f i)
          ≪≫ gradedExtendMapIso P g i)
        (MarkedFormalTypeClasses.extendScalars g.coeffMap (g.coeffMap_comp_shift σ)
          (MarkedFormalTypeClasses.extendScalars f.coeffMap (f.coeffMap_comp_shift σ) x)) := by
    subst hgh_eq
    rw [← MarkedFormalTypeClasses.extendScalars_comp f.coeffMap (f.coeffMap_comp_shift σ)
        g.coeffMap (g.coeffMap_comp_shift σ) hgh, ← MarkedFormalTypeClasses.mapGrading_trans]
    congr 1; funext i; exact Iso.ext (extendScalarsComp'_inv_app_assoc _ _ _ _ _ _ _
      f.coeffMap_comp_includeRight _ _ rfl hgh _ hcomp _ (P i)).symm
  exact haux _ (f.coeffMap_comp g).symm _ (CommAlgCat.Hom.coeffMap_comp_includeRight (f ≫ g))

/-- The coefficient functor of marked filtered modules with graded tuple `P`. -/
@[expose] def markedFormalTypeFunctor (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] : CommAlgCat.{u} k ⥤ Type u where
  obj R := MarkedFormalTypeClasses (gradedExtend P R)
  map f := TypeCat.ofHom fun x ↦ MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
    (MarkedFormalTypeClasses.extendScalars f.coeffMap (f.coeffMap_comp_shift σ) x)
  map_id R := by ext x; exact mapGrading_gradedExtendMapIso_id P R x
  map_comp f g := by ext x; exact mapGrading_gradedExtendMapIso_comp P f g x

@[simp] theorem markedFormalTypeFunctor_obj
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] (R : CommAlgCat.{u} k) :
    (markedFormalTypeFunctor P).obj R = MarkedFormalTypeClasses (gradedExtend P R) := (rfl)
theorem markedFormalTypeFunctor_map_apply
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    (markedFormalTypeFunctor P).map f x =
      MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
        (MarkedFormalTypeClasses.extendScalars f.coeffMap (f.coeffMap_comp_shift σ) x) := (rfl)
@[simp] theorem markedFormalTypeFunctor_map_basepoint
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (markedFormalTypeFunctor P).map f (MarkedFormalTypeClasses.basepoint (gradedExtend P R)) =
      MarkedFormalTypeClasses.basepoint (gradedExtend P S) := by
  rw [markedFormalTypeFunctor_map_apply, MarkedFormalTypeClasses.extendScalars_basepoint,
    MarkedFormalTypeClasses.mapGrading_basepoint]

/-- The induced change-of-marking automorphism tuple over `R ⊗[k] K`. -/
def markingAction (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    (R : CommAlgCat.{u} k) : ((i : Fin n) → Aut (P i)) →*
      ((i : Fin n) → Aut (gradedExtend P R i)) :=
  let F := extendScalars (includeRight(R)) (σ.includeRightRingHom_comp_shift R)
  MonoidHom.piMap fun i ↦ F.mapAut (P i)

@[simp]
theorem markingAction_apply (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    (R : CommAlgCat.{u} k) (h : (i : Fin n) → Aut (P i)) (i : Fin n) :
    markingAction P R h i =
      (extendScalars (includeRight(R)) (σ.includeRightRingHom_comp_shift R)).mapAut (P i) (h i) :=
  (rfl)

/-- The coefficient functor is equivariant for the change-of-marking action. -/
theorem markedFormalTypeFunctor_map_smul (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (h : (i : Fin n) → Aut (P i)) (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    (markedFormalTypeFunctor P).map f (markingAction P R h • x) =
      @SMul.smul _ (MarkedFormalTypeClasses (gradedExtend P S)) _
        (markingAction P S h) ((markedFormalTypeFunctor P).map f x) := by
  rw [markedFormalTypeFunctor_map_apply, markedFormalTypeFunctor_map_apply,
    MarkedFormalTypeClasses.extendScalars_smul, MarkedFormalTypeClasses.smul_def]
  refine Eq.trans ?_ (MarkedFormalTypeClasses.smul_def (P := gradedExtend P S)
    (markingAction P S h) _).symm
  rw [← MarkedFormalTypeClasses.mapGrading_trans, ← MarkedFormalTypeClasses.mapGrading_trans]
  congr 1
  funext i
  exact Iso.ext (gradedExtendMapIso_naturality P P f (h i).asIso.hom)

end TauCeti.FrobeniusModuleCat

end TensorCoefficients
