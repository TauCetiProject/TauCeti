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
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Coefficient functor and block-matrix models for marked filtered Frobenius modules

Given a commutative `k`-algebra `K` with a `k`-algebra automorphism `σ` and a finite tuple
`P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom` of projective graded pieces, base change
along `K → R ⊗[k] K` equips every commutative `k`-algebra `R` with the type
`MarkedFormalTypeClasses (gradedExtend P R)` of isomorphism classes of marked filtered modules over
`(R ⊗[k] K, id_R ⊗ σ)`. Functoriality in `R` defines the coefficient functor
`markedFormalTypeFunctor P : CommAlgCat.{u} k ⥤ Type u`, together with its natural
change-of-marking action of `(i : Fin n) → Aut (P i)`.

When each graded piece `P i` carries a finite basis `b i` indexed by `α i` over a commutative ring
`S` with an automorphism `τ`, marked filtered modules with graded tuple `P` correspond to block
upper triangular matrices over `Σ i, α i` whose diagonal blocks are the system matrices of `P i`
(`MarkedFilteredModule.ofBlockTriangular`, `exists_iso_ofBlockTriangular`), modulo block upper
unitriangular gauge equivalence (`nonempty_iso_ofBlockTriangular_iff`).

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), Definition 2.3.1, §3.1.2, and Appendices A.3 and A.6.
-/

public noncomputable section

open CategoryTheory Limits TensorProduct Matrix

universe u

namespace TauCeti.FrobeniusModuleCat

/-! ### Coefficient functor on commutative `k`-algebras -/

section CoefficientFunctor

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]

/-- The coefficient-ring shift `id_R ⊗ σ` on `R ⊗[k] K`. -/
def coeffShift (σ : K ≃ₐ[k] K) (R : CommAlgCat.{u} k) : R ⊗[k] K ≃+* R ⊗[k] K :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R) σ).toRingEquiv
@[simp] theorem coeffShift_tmul (σ : K ≃ₐ[k] K) (R : CommAlgCat.{u} k) (r : R) (x : K) :
    coeffShift σ R (r ⊗ₜ[k] x) = r ⊗ₜ[k] σ x := (rfl)
/-- The canonical ring homomorphism `K →+* R ⊗[k] K` sending `x` to `1 ⊗ x`. -/
def coeffIncludeRight (R : CommAlgCat.{u} k) : K →+* R ⊗[k] K :=
  (Algebra.TensorProduct.includeRight : K →ₐ[k] R ⊗[k] K).toRingHom
@[simp] theorem coeffIncludeRight_apply (R : CommAlgCat.{u} k) (x : K) :
    coeffIncludeRight (k := k) R x = (1 : R) ⊗ₜ[k] x := (rfl)
/-- `coeffIncludeRight R` intertwines `σ` with `coeffShift σ R`. -/
theorem coeffIncludeRight_comp_shift (σ : K ≃ₐ[k] K) (R : CommAlgCat.{u} k) :
    (coeffIncludeRight (k := k) (K := K) R).comp σ.toRingEquiv.toRingHom =
      (coeffShift σ R).toRingHom.comp (coeffIncludeRight R) := RingHom.ext fun _ ↦ rfl
/-- The induced ring homomorphism `f ⊗ id_K : R ⊗[k] K →+* S ⊗[k] K`. -/
def coeffMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) : R ⊗[k] K →+* S ⊗[k] K :=
  (Algebra.TensorProduct.map f.hom (AlgHom.id k K)).toRingHom
@[simp] theorem coeffMap_tmul {R S : CommAlgCat.{u} k} (f : R ⟶ S) (r : R) (x : K) :
    coeffMap f (r ⊗ₜ[k] x) = f.hom r ⊗ₜ[k] x := (rfl)
/-- `coeffMap f` intertwines the coefficient-ring shifts. -/
theorem coeffMap_comp_shift (σ : K ≃ₐ[k] K) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (coeffMap (K := K) f).comp (coeffShift σ R).toRingHom =
      (coeffShift σ S).toRingHom.comp (coeffMap f) :=
  congrArg AlgHom.toRingHom (Algebra.TensorProduct.ext (by ext; rfl) (by ext; rfl) :
    (Algebra.TensorProduct.map f.hom (AlgHom.id k K)).comp
        (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R) σ).toAlgHom =
      (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[k] S) σ).toAlgHom.comp
        (Algebra.TensorProduct.map f.hom (AlgHom.id k K)))
theorem coeffMap_comp_includeRight {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (coeffMap (K := K) f).comp (coeffIncludeRight R) = coeffIncludeRight S := by ext x; simp
theorem coeffMap_id (R : CommAlgCat.{u} k) :
    coeffMap (K := K) (𝟙 R) = RingHom.id (R ⊗[k] K) :=
  congrArg AlgHom.toRingHom (Algebra.TensorProduct.ext (by ext; rfl) (by ext; rfl) :
    Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k K) = AlgHom.id k (R ⊗[k] K))
theorem coeffMap_comp {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    coeffMap (K := K) (f ≫ g) = (coeffMap g).comp (coeffMap f) :=
  congrArg AlgHom.toRingHom (Algebra.TensorProduct.ext (by ext; rfl) (by ext; rfl) :
    Algebra.TensorProduct.map (g.hom.comp f.hom) (AlgHom.id k K) =
      (Algebra.TensorProduct.map g.hom (AlgHom.id k K)).comp
        (Algebra.TensorProduct.map f.hom (AlgHom.id k K)))

variable {σ : K ≃ₐ[k] K} {n : ℕ}

/-- Scalar extension of a graded tuple `P` from `K` to `R ⊗[k] K`. -/
abbrev gradedExtend (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    (R : CommAlgCat.{u} k) : Fin n → FrobeniusModuleCat (coeffShift σ R).toRingHom :=
  fun i ↦ (extendScalars (coeffIncludeRight R) (coeffIncludeRight_comp_shift σ R)).obj (P i)

section ExtendComp
variable {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
  {σ₁ : R₁ →+* R₁} {σ₂ : R₂ →+* R₂} {σ₃ : R₃ →+* R₃} {σ₄ : R₄ →+* R₄}

private def extendCompInvApp (f : R₁ →+* R₂) (hf : f.comp σ₁ = σ₂.comp f)
    (g : R₂ →+* R₃) (hg : g.comp σ₂ = σ₃.comp g) (fg : R₁ →+* R₃) (h : g.comp f = fg)
    (hfg : fg.comp σ₁ = σ₃.comp fg) (M : FrobeniusModuleCat σ₁) :
    (extendScalars g hg).obj ((extendScalars f hf).obj M) ≅ (extendScalars fg hfg).obj M := by
  subst h; exact ((extendScalarsComp f hf g hg hfg).app M).symm
private lemma extendCompInvApp_naturality (f : R₁ →+* R₂) (hf : f.comp σ₁ = σ₂.comp f)
    (g : R₂ →+* R₃) (hg : g.comp σ₂ = σ₃.comp g) (fg : R₁ →+* R₃) (h : g.comp f = fg)
    (hfg : fg.comp σ₁ = σ₃.comp fg) {M N : FrobeniusModuleCat σ₁} (φ : M ⟶ N) :
    (extendScalars g hg).map ((extendScalars f hf).map φ) ≫
        (extendCompInvApp f hf g hg fg h hfg N).hom =
      (extendCompInvApp f hf g hg fg h hfg M).hom ≫ (extendScalars fg hfg).map φ := by
  subst h
  simpa only [extendCompInvApp, Iso.symm_hom, Iso.app_inv, Functor.comp_map] using
    (extendScalarsComp f hf g hg hfg).inv.naturality φ
private lemma extendCompInvApp_id (f : R₁ →+* R₂) (hf : f.comp σ₁ = σ₂.comp f)
    (id₂ : R₂ →+* R₂) (hid : id₂ = RingHom.id R₂) (hidσ : id₂.comp σ₂ = σ₂.comp id₂)
    (hcomp : id₂.comp f = f) (M : FrobeniusModuleCat σ₁) :
    (extendCompInvApp f hf id₂ hidσ f hcomp hf M).hom =
      (by subst hid
          exact (extendScalarsId (σ := σ₂) rfl).hom.app ((extendScalars f hf).obj M)) := by
  subst hid
  exact (((extendScalarsComp f hf (RingHom.id R₂) rfl hf).app M).inv_comp_eq).mpr
    (extendScalars_comp_id_app f hf M).symm
private lemma extendCompInvApp_assoc (f : R₁ →+* R₂) (hf : f.comp σ₁ = σ₂.comp f)
    (g : R₂ →+* R₃) (hg : g.comp σ₂ = σ₃.comp g) (h : R₃ →+* R₄) (hh : h.comp σ₃ = σ₄.comp h)
    (fg : R₁ →+* R₃) (hfg_eq : g.comp f = fg) (hfg : fg.comp σ₁ = σ₃.comp fg)
    (gh : R₂ →+* R₄) (hgh_eq : h.comp g = gh) (hgh : gh.comp σ₂ = σ₄.comp gh)
    (fgh : R₁ →+* R₄) (hfgh_eq : gh.comp f = fgh) (hfgh : fgh.comp σ₁ = σ₄.comp fgh)
    (M : FrobeniusModuleCat σ₁) :
    (extendScalarsComp g hg h hh (hgh_eq.symm ▸ hgh)).hom.app ((extendScalars f hf).obj M) ≫
      (extendScalars h hh).map (extendCompInvApp f hf g hg fg hfg_eq hfg M).hom ≫
      (extendCompInvApp fg hfg h hh fgh
        (by rw [← hfg_eq, ← RingHom.comp_assoc, hgh_eq, hfgh_eq]) hfgh M).hom =
      (hgh_eq.symm ▸ (extendCompInvApp f hf gh hgh fgh hfgh_eq hfgh M).hom) := by
  subst hfg_eq; subst hgh_eq; subst hfgh_eq
  simp only [extendCompInvApp, Iso.symm_hom, Iso.app_inv]
  have hassoc := extendScalars_assoc_app f g h hf hg hh M
  rw [← cancel_epi ((extendScalarsComp f hf (h.comp g) _ hfgh).hom.app M), Iso.hom_inv_id_app,
    ← Category.assoc, ← hassoc, Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]
  rfl
end ExtendComp

/-- Canonical comparison isomorphism identifying base change of `gradedExtend P R i` along
`coeffMap f` with `gradedExtend P S i`. -/
def gradedExtendMapIso (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) (i : Fin n) :
    (extendScalars (coeffMap f) (coeffMap_comp_shift σ f)).obj (gradedExtend P R i) ≅
      gradedExtend P S i :=
  extendCompInvApp (coeffIncludeRight R) (coeffIncludeRight_comp_shift σ R)
    (coeffMap f) (coeffMap_comp_shift σ f) (coeffIncludeRight S) (coeffMap_comp_includeRight f)
    (coeffIncludeRight_comp_shift σ S) (P i)

/-- Naturality of `gradedExtendMapIso` in the graded piece `P i`. -/
theorem gradedExtendMapIso_naturality (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    {R S : CommAlgCat.{u} k} (f : R ⟶ S) {i : Fin n} (φ : P i ⟶ P i) :
    (extendScalars (coeffMap f) (coeffMap_comp_shift σ f)).map
        ((extendScalars (coeffIncludeRight R) (coeffIncludeRight_comp_shift σ R)).map φ) ≫
      (gradedExtendMapIso P f i).hom =
      (gradedExtendMapIso P f i).hom ≫
        (extendScalars (coeffIncludeRight S) (coeffIncludeRight_comp_shift σ S)).map φ :=
  extendCompInvApp_naturality _ _ _ _ _ _ _ φ

/-- Applying the identity base-change comparison recovers the class unchanged. -/
theorem mapGrading_gradedExtendMapIso_id (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] (R : CommAlgCat.{u} k)
    (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P (𝟙 R))
      (MarkedFormalTypeClasses.extendScalars (coeffMap (K := K) (𝟙 R))
        (coeffMap_comp_shift σ (𝟙 R)) x) = x := by
  have haux (id₂ : R ⊗[k] K →+* R ⊗[k] K) (hid : id₂ = RingHom.id _)
      (hidσ : id₂.comp (coeffShift σ R).toRingHom = (coeffShift σ R).toRingHom.comp id₂)
      (hcomp : id₂.comp (coeffIncludeRight R) = coeffIncludeRight R) :
      MarkedFormalTypeClasses.mapGrading (fun i ↦ extendCompInvApp (coeffIncludeRight R)
        (coeffIncludeRight_comp_shift σ R) id₂ hidσ (coeffIncludeRight R) hcomp
        (coeffIncludeRight_comp_shift σ R) (P i))
        (MarkedFormalTypeClasses.extendScalars id₂ hidσ x) = x := by
    subst hid
    convert MarkedFormalTypeClasses.extendScalars_id
      (R := R ⊗[k] K) (σ := (coeffShift σ R).toRingHom) rfl x using 2
    funext i; exact Iso.ext (extendCompInvApp_id _ _ (RingHom.id _) rfl hidσ hcomp (P i))
  exact haux _ (coeffMap_id R) _ (coeffMap_comp_includeRight (𝟙 R))

/-- Applying the base-change comparison is compatible with composition of algebra maps. -/
theorem mapGrading_gradedExtendMapIso_comp (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P (f ≫ g))
      (MarkedFormalTypeClasses.extendScalars (coeffMap (K := K) (f ≫ g))
        (coeffMap_comp_shift σ (f ≫ g)) x) =
      MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P g)
        (MarkedFormalTypeClasses.extendScalars (coeffMap g) (coeffMap_comp_shift σ g)
          (MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
            (MarkedFormalTypeClasses.extendScalars (coeffMap f)
              (coeffMap_comp_shift σ f) x))) := by
  rw [MarkedFormalTypeClasses.extendScalars_mapGrading, ← MarkedFormalTypeClasses.mapGrading_trans]
  have haux (gh : R ⊗[k] K →+* T ⊗[k] K) (hgh_eq : (coeffMap g).comp (coeffMap f) = gh)
      (hgh : gh.comp (coeffShift σ R).toRingHom = (coeffShift σ T).toRingHom.comp gh)
      (hcomp : gh.comp (coeffIncludeRight R) = coeffIncludeRight T) :
      MarkedFormalTypeClasses.mapGrading (fun i ↦ extendCompInvApp (coeffIncludeRight R)
        (coeffIncludeRight_comp_shift σ R) gh hgh (coeffIncludeRight T) hcomp
        (coeffIncludeRight_comp_shift σ T) (P i))
        (MarkedFormalTypeClasses.extendScalars gh hgh x) =
      MarkedFormalTypeClasses.mapGrading (fun i ↦
        (extendScalars (coeffMap g) (coeffMap_comp_shift σ g)).mapIso (gradedExtendMapIso P f i)
          ≪≫ gradedExtendMapIso P g i)
        (MarkedFormalTypeClasses.extendScalars (coeffMap g) (coeffMap_comp_shift σ g)
          (MarkedFormalTypeClasses.extendScalars (coeffMap f) (coeffMap_comp_shift σ f) x)) := by
    subst hgh_eq
    rw [← MarkedFormalTypeClasses.extendScalars_comp (coeffMap f) (coeffMap_comp_shift σ f)
        (coeffMap g) (coeffMap_comp_shift σ g) hgh, ← MarkedFormalTypeClasses.mapGrading_trans]
    congr 1; funext i; exact Iso.ext (extendCompInvApp_assoc _ _ _ _ _ _ _
      (coeffMap_comp_includeRight f) _ _ rfl hgh _ hcomp _ (P i)).symm
  exact haux _ (coeffMap_comp f g).symm _ (coeffMap_comp_includeRight (f ≫ g))

/-- The coefficient functor of marked filtered modules with graded tuple `P`. -/
@[expose] def markedFormalTypeFunctor (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] : CommAlgCat.{u} k ⥤ Type u where
  obj R := MarkedFormalTypeClasses (gradedExtend P R)
  map f := TypeCat.ofHom fun x ↦ MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
    (MarkedFormalTypeClasses.extendScalars (coeffMap f) (coeffMap_comp_shift σ f) x)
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
        (MarkedFormalTypeClasses.extendScalars (coeffMap f) (coeffMap_comp_shift σ f) x) := (rfl)
theorem markedFormalTypeFunctor_map_basepoint
    (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (markedFormalTypeFunctor P).map f (MarkedFormalTypeClasses.basepoint (gradedExtend P R)) =
      MarkedFormalTypeClasses.basepoint (gradedExtend P S) := by
  rw [markedFormalTypeFunctor_map_apply, MarkedFormalTypeClasses.extendScalars_basepoint,
    MarkedFormalTypeClasses.mapGrading_basepoint]

/-- The induced change-of-marking automorphism tuple over `R ⊗[k] K`. -/
def markingAction (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    (R : CommAlgCat.{u} k) (h : (i : Fin n) → Aut (P i)) :
    (i : Fin n) → Aut (gradedExtend P R i) := fun i ↦ Aut.of <|
  (extendScalars (coeffIncludeRight R) (coeffIncludeRight_comp_shift σ R)).mapIso (h i).asIso

/-- The coefficient functor is equivariant for the change-of-marking action. -/
theorem markedFormalTypeFunctor_map_smul (P : Fin n → FrobeniusModuleCat σ.toRingEquiv.toRingHom)
    [∀ i, Module.Projective K (P i).carrier] {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (h : (i : Fin n) → Aut (P i)) (x : MarkedFormalTypeClasses (gradedExtend P R)) :
    (markedFormalTypeFunctor P).map f (markingAction P R h • x) =
      @SMul.smul _ (MarkedFormalTypeClasses (gradedExtend P S)) _
        (markingAction P S h) ((markedFormalTypeFunctor P).map f x) := by
  rw [markedFormalTypeFunctor_map_apply,
    show @SMul.smul _ (MarkedFormalTypeClasses (gradedExtend P S)) _ (markingAction P S h)
        ((markedFormalTypeFunctor P).map f x) =
      MarkedFormalTypeClasses.mapGrading (fun i ↦ (markingAction P S h i).asIso)
        (MarkedFormalTypeClasses.mapGrading (gradedExtendMapIso P f)
          (MarkedFormalTypeClasses.extendScalars (coeffMap f) (coeffMap_comp_shift σ f) x))
      from rfl, MarkedFormalTypeClasses.extendScalars_smul, MarkedFormalTypeClasses.smul_def,
    ← MarkedFormalTypeClasses.mapGrading_trans, ← MarkedFormalTypeClasses.mapGrading_trans]
  congr 1; funext i; exact Iso.ext (gradedExtendMapIso_naturality P f (h i).asIso.hom)

end CoefficientFunctor

/-! ### Block upper triangular matrix models for marked filtered modules -/

section BlockMatrix

variable {S : Type u} [CommRing S] {τ : S ≃+* S} {n : ℕ}
  {α : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- The leading index subtype `{p : Σ i, α i // p.fst.val < k.val}` for filtration step `k`. -/
abbrev LeadingIdx (α : Fin n → Type) (k : Fin (n + 1)) : Type :=
  {p : Σ i : Fin n, α i // p.fst.val < k.val}
private def leadingEquivLast (α : Fin n → Type) : LeadingIdx α (Fin.last n) ≃ Σ i : Fin n, α i :=
  ⟨Subtype.val, fun p ↦ ⟨p, p.fst.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private def leadingSumEquiv (i : Fin n) : LeadingIdx α i.castSucc ⊕ α i ≃ LeadingIdx α i.succ :=
  ⟨Sum.elim (fun p ↦ ⟨p.val, Nat.lt_succ_of_lt p.property⟩) (fun a ↦ ⟨⟨i, a⟩, Nat.lt_succ_self _⟩),
   fun q ↦ if h : q.val.fst.val < i.val then Sum.inl ⟨q.val, h⟩
           else Sum.inr ((Fin.ext (le_antisymm (Nat.lt_succ_iff.mp q.property) (not_lt.mp h)) :
             q.val.fst = i) ▸ q.val.snd),
   fun x ↦ by
     cases x with
     | inl p => have : p.val.fst.val < i.val := p.property; simp [this]
     | inr _ => simp,
   fun q ↦ by
     by_cases h : q.val.fst.val < i.val
     · simp [h]
     · cases q with | mk x hx => cases x with | mk j a =>
       have heq : j = i := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hx) (not_lt.mp h))
       subst heq; simp⟩

variable (P : Fin n → FrobeniusModuleCat τ.toRingHom) (b : ∀ i, Module.Basis (α i) S (P i).carrier)

private lemma isUnit_det_of_blockTriangular_of_diag_eq
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) :
    IsUnit A.det := by
  rw [hA.det]
  refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦ ?_
  let e : {p : Σ j : Fin n, α j // p.fst = i} ≃ α i :=
    ⟨fun p ↦ p.property ▸ p.val.snd, fun a ↦ ⟨⟨i, a⟩, rfl⟩,
      fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl, fun _ ↦ rfl⟩
  have hsub : (A.toSquareBlock Sigma.fst i).submatrix e.symm e.symm =
      ((P i).systemMatrix (b i)).val := Matrix.ext fun a₁ a₂ ↦ hdiag i a₁ a₂
  rw [← Matrix.det_submatrix_equiv_self e.symm, hsub]
  exact (Matrix.isUnit_iff_isUnit_det _).mp ((P i).systemMatrix (b i)).isUnit

/-- A block upper triangular matrix whose diagonal blocks equal the system matrices of `P i` is
invertible. -/
theorem isUnit_of_blockTriangular_of_diag_eq
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_of_blockTriangular_of_diag_eq P b hA hdiag)
private lemma isUnit_det_submatrix_of_diag_eq
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (k : Fin (n + 1)) :
    IsUnit (A.submatrix (Subtype.val : LeadingIdx α k → _) Subtype.val).det :=
  Matrix.toBlock_def A (fun p ↦ p.fst.val < k.val) (fun p ↦ p.fst.val < k.val) ▸
    hA.isUnit_det_toSquareBlockProp (isUnit_det_of_blockTriangular_of_diag_eq P b hA hdiag)
      fun _ _ hji hi ↦ lt_of_le_of_lt hji hi

/-- The invertible leading principal submatrix of `A` on filtration step `k`. -/
def leadingMatrix {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (k : Fin (n + 1)) : GL (LeadingIdx α k) S :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_submatrix_of_diag_eq P b hA hdiag k)).unit
@[simp] theorem leadingMatrix_val {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (k : Fin (n + 1)) :
    (leadingMatrix P b hA hdiag k).val = A.submatrix Subtype.val Subtype.val := (rfl)

/-- Construct a marked filtered module with graded tuple `P` from a block upper triangular matrix
whose diagonal blocks are the system matrices of `P i` in the bases `b i`. -/
-- Exposed so that `(ofBlockTriangular ...).step k` is definitionally `ofSystemMatrix ...`.
@[expose] def MarkedFilteredModule.ofBlockTriangular
    (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S) (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) :
    MarkedFilteredModule P :=
  let fL (i : Fin n) : (LeadingIdx α i.castSucc → S) →ₗ[S] (LeadingIdx α i.succ → S) :=
    { toFun := fun v p ↦ if h : p.val.fst.val < i.val then v ⟨p.val, h⟩ else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp }
  let gL (i : Fin n) : (LeadingIdx α i.succ → S) →ₗ[S] (P i).carrier :=
    (b i).equivFun.symm.toLinearMap.comp
      ({ toFun := fun v a ↦ v ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : (LeadingIdx α i.succ → S) →ₗ[S] (α i → S))
  let step (k : Fin (n + 1)) :=
    ofSystemMatrix τ.toRingHom (P := ModuleCat.of S (LeadingIdx α k → S))
      (Pi.basisFun S (LeadingIdx α k)) (leadingMatrix P b hA hdiag k)
  let inclHom (i : Fin n) : step i.castSucc ⟶ step i.succ :=
    homMk (ModuleCat.ofHom (fL i)) <|
      (map_comp_linearization_hom_iff_toMatrix (M := step i.castSucc) (N := step i.succ)
        (Pi.basisFun S _) (Pi.basisFun S _) (ModuleCat.ofHom (fL i))).mpr <| by
        have hm (q : LeadingIdx α i.succ) (p : LeadingIdx α i.castSucc) :
            LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) (fL i) q p =
              if q.val = p.val then 1 else 0 := by
          simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, fL,
            LinearMap.coe_mk, AddHom.coe_mk]
          by_cases h : q.val.fst.val < i.val
          · simp [h, Pi.single_apply, Subtype.ext_iff]
          · rw [dite_eq_right h, ite_eq_right fun heq : q.val = p.val ↦ h (heq ▸ p.property)]
        rw [systemMatrix_ofSystemMatrix, systemMatrix_ofSystemMatrix,
          leadingMatrix_val, leadingMatrix_val]
        change (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) (fL i)).map τ.toRingHom *
          _ = _ * LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) (fL i)
        ext q p
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, hm,
          apply_ite τ.toRingHom, map_one, map_zero, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (⟨p.val, Nat.lt_succ_of_lt p.property⟩ : LeadingIdx α i.succ)
          (fun r _ hr ↦ ite_eq_right fun h : r.val = p.val ↦ hr (Subtype.ext h))
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
        by_cases hlt : q.val.fst.val < i.val
        · rw [Finset.sum_eq_single (⟨q.val, hlt⟩ : LeadingIdx α i.castSucc)
            (fun r _ hr ↦ ite_eq_right fun h : q.val = r.val ↦ hr (Subtype.ext h.symm))
            (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
        · have hq_eq : q.val.fst = i :=
            Fin.ext (le_antisymm (Nat.lt_succ_iff.mp q.property) (not_lt.mp hlt))
          rw [Finset.sum_eq_zero (fun r _ ↦
            ite_eq_right fun h : q.val = r.val ↦ hlt (h ▸ r.property))]
          exact (hA (lt_of_lt_of_eq (Fin.lt_def.mpr p.property) hq_eq.symm)).symm
  let projHom (i : Fin n) : step i.succ ⟶ P i :=
    homMk (ModuleCat.ofHom (gL i)) <|
      (map_comp_linearization_hom_iff_toMatrix (M := step i.succ) (N := P i)
        (Pi.basisFun S _) (b i) (ModuleCat.ofHom (gL i))).mpr <| by
        have hm (a : α i) (p : LeadingIdx α i.succ) :
            LinearMap.toMatrix (Pi.basisFun S _) (b i) (gL i) a p =
              if p.val = ⟨i, a⟩ then 1 else 0 := by
          dsimp only [gL]
          rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
          simp [Pi.basisFun_apply, Pi.single_apply, Subtype.ext_iff, eq_comm]
        rw [systemMatrix_ofSystemMatrix, leadingMatrix_val]
        change (LinearMap.toMatrix (Pi.basisFun S _) (b i) (gL i)).map τ.toRingHom * _ =
          _ * LinearMap.toMatrix (Pi.basisFun S _) (b i) (gL i)
        ext a p
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, hm,
          apply_ite τ.toRingHom, map_one, map_zero, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩ : LeadingIdx α i.succ)
          (fun r _ hr ↦ ite_eq_right (Subtype.ext_iff.not.mp hr))
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
        by_cases hpi : p.val.fst = i
        · cases p with | mk x hx => cases x with | mk j c =>
          dsimp at hpi; subst hpi
          rw [Finset.sum_eq_single c (fun r _ hr ↦ ite_eq_right (by simp [hr.symm]))
            (fun h ↦ (h (Finset.mem_univ _)).elim)]; simpa using hdiag j a c
        · rw [hA (lt_of_le_of_ne (Fin.le_def.mpr (Nat.lt_succ_iff.mp p.property)) hpi),
            Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun heq : p.val = ⟨i, r⟩ ↦
              hpi (congrArg Sigma.fst heq)]
  let hcomp (i : Fin n) :
      (ModuleCat.ofHom (fL i) : ModuleCat.of S (LeadingIdx α i.castSucc → S) ⟶
        ModuleCat.of S (LeadingIdx α i.succ → S)) ≫ ModuleCat.ofHom (gL i) = 0 :=
    ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ (b i).equivFun.injective <| funext fun _ ↦ by
      simp [fL, gL]
  let hincl_f (i : Fin n) : (inclHom i).hom.f = ModuleCat.ofHom (fL i) := homMk_hom_f _ _
  let hproj_f (i : Fin n) : (projHom i).hom.f = ModuleCat.ofHom (gL i) := homMk_hom_f _ _
  let inclProjPf (i : Fin n) : inclHom i ≫ projHom i = 0 :=
    FrobeniusModuleCat.hom_ext <| by
      rw [comp_hom_f, zero_hom_f, hincl_f i, hproj_f i]; exact hcomp i
  { step, incl := inclHom, proj := projHom, incl_proj := inclProjPf
    isZero_zero := (forget τ.toRingHom).isZero_of_isZero_obj <|
      ModuleCat.isZero_iff_subsingleton.mpr <|
        have : IsEmpty (LeadingIdx α 0) := ⟨fun p ↦ Nat.not_lt_zero _ p.property⟩
        inferInstanceAs (Subsingleton (LeadingIdx α 0 → S))
    shortExact := fun i ↦ (CategoryTheory.ShortExact.shortExact_map_iff (forget τ.toRingHom)).mp <|
      let S_mod := ShortComplex.mk (ModuleCat.ofHom (fL i)) (ModuleCat.ofHom (gL i)) (hcomp i)
      let rMap : ModuleCat.of S (LeadingIdx α i.succ → S) ⟶
          ModuleCat.of S (LeadingIdx α i.castSucc → S) :=
        ModuleCat.ofHom ⟨⟨fun v p ↦ v ⟨p.val, Nat.lt_succ_of_lt p.property⟩, fun _ _ ↦ rfl⟩,
          fun _ _ ↦ rfl⟩
      let sMap : (P i).carrier ⟶ ModuleCat.of S (LeadingIdx α i.succ → S) :=
        ModuleCat.ofHom ((LinearMap.mk
          ⟨fun w p ↦ if h : p.val.fst = i then w (h ▸ p.val.snd) else 0,
            fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp⟩
          fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp).comp (b i).equivFun.toLinearMap)
      ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := S_mod)
        (S₂ := (ShortComplex.mk (inclHom i) (projHom i) (inclProjPf i)).map (forget τ.toRingHom))
        (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Iso.refl_hom]; change 𝟙 _ ≫ (forget τ.toRingHom).map (inclHom i) =
              ModuleCat.ofHom (fL i) ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id, forget_map]
            exact hincl_f i)
        (by rw [Iso.refl_hom, Iso.refl_hom]; change 𝟙 _ ≫ (forget τ.toRingHom).map (projHom i) =
              ModuleCat.ofHom (gL i) ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id, forget_map]
            exact hproj_f i))
        (ShortComplex.Splitting.shortExact
          { r := rMap, s := sMap
            f_r := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun p ↦ dite_eq_left p.property
            s_g := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ (b i).equivFun.injective <|
              funext fun _ ↦ by simp [S_mod, gL, sMap]
            id := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ funext fun p ↦ by
              simp only [S_mod, fL, gL, rMap, sMap, ModuleCat.hom_add, ModuleCat.hom_comp,
                ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply,
                LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap,
                LinearEquiv.apply_symm_apply, Pi.add_apply]
              by_cases h : p.val.fst.val < i.val
              · rw [dite_eq_left h, dite_eq_right fun e ↦ ne_of_lt h (congrArg Fin.val e), add_zero]
              · cases p with | mk x hx => cases x with | mk j a =>
                have heq : j = i := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hx) (not_lt.mp h))
                subst heq; simp }) }

@[simp] theorem MarkedFilteredModule.ofBlockTriangular_step_systemMatrix
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (k : Fin (n + 1)) :
    (((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).step k).systemMatrix
      (Pi.basisFun S (LeadingIdx α k))).val = A.submatrix Subtype.val Subtype.val := by
  dsimp [MarkedFilteredModule.ofBlockTriangular]
  rw [systemMatrix_ofSystemMatrix, leadingMatrix_val]
@[simp] theorem MarkedFilteredModule.ofBlockTriangular_incl_apply
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (v : LeadingIdx α i.castSucc → S) (p : LeadingIdx α i.succ) :
    ((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).incl i).hom.f v p =
      if h : p.val.fst.val < i.val then v ⟨p.val, h⟩ else 0 := by
  let M := MarkedFilteredModule.ofBlockTriangular P b A hA hdiag
  let fL : (LeadingIdx α i.castSucc → S) →ₗ[S] (LeadingIdx α i.succ → S) :=
    { toFun := fun v p ↦ if h : p.val.fst.val < i.val then v ⟨p.val, h⟩ else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by dsimp; split_ifs <;> simp }
  exact congrFun (congrArg (fun φ : ModuleCat.of S (LeadingIdx α i.castSucc → S) ⟶
    ModuleCat.of S (LeadingIdx α i.succ → S) ↦ φ v)
    (homMk_hom_f (M := M.step i.castSucc) (N := M.step i.succ) (ModuleCat.ofHom fL) _)) p
@[simp] theorem MarkedFilteredModule.ofBlockTriangular_proj_apply
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (i : Fin n) (v : LeadingIdx α i.succ → S) (a : α i) :
    (b i).repr (((MarkedFilteredModule.ofBlockTriangular P b A hA hdiag).proj i).hom.f v) a =
      v ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩ := by
  let M := MarkedFilteredModule.ofBlockTriangular P b A hA hdiag
  let gL : (LeadingIdx α i.succ → S) →ₗ[S] (P i).carrier := (b i).equivFun.symm.toLinearMap.comp
    ({ toFun := fun v a ↦ v ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : _ →ₗ[S] (α i → S))
  exact (congrArg (fun φ : ModuleCat.of S (LeadingIdx α i.succ → S) ⟶ (P i).carrier ↦
    (b i).repr (φ v) a)
    (homMk_hom_f (M := M.step i.succ) (N := P i) (ModuleCat.ofHom gL) _)).trans
    (congrFun ((b i).equivFun.apply_symm_apply _) a)

private lemma toMatrix_stepMap_comm_incl_entry
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (e : MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶
      MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂)
    (i : Fin n) (q : LeadingIdx α i.succ) (p : LeadingIdx α i.castSucc) :
    LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (e.stepMap i.succ).hom.f.hom q ⟨p.val, Nat.lt_succ_of_lt p.property⟩ =
      if hq : q.val.fst.val < i.val then
        LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
          (e.stepMap i.castSucc).hom.f.hom ⟨q.val, hq⟩ p
      else 0 := by
  have hc := congrArg (fun φ ↦
    φ.hom.f (Pi.basisFun S (LeadingIdx α i.castSucc) p) q) (e.comm_incl i)
  have hincl_basis : ((MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁).incl i).hom.f
      (Pi.basisFun S (LeadingIdx α i.castSucc) p) =
      Pi.basisFun S (LeadingIdx α i.succ) ⟨p.val, Nat.lt_succ_of_lt p.property⟩ := by
    funext r; rw [MarkedFilteredModule.ofBlockTriangular_incl_apply]
    by_cases hr : r.val.fst.val < i.val
    · rw [dite_eq_left hr]; simp [Pi.basisFun_apply, Pi.single_apply, Subtype.ext_iff]
    · rw [dite_eq_right hr]
      simp [Pi.basisFun_apply, Subtype.ext_iff, show r.val ≠ p.val from fun h ↦ hr (h ▸ p.property)]
  let f₁ : (LeadingIdx α i.succ → S) →ₗ[S] (LeadingIdx α i.succ → S) := (e.stepMap i.succ).hom.f.hom
  let f₀ : (LeadingIdx α i.castSucc → S) →ₗ[S] (LeadingIdx α i.castSucc → S) :=
    (e.stepMap i.castSucc).hom.f.hom
  let w : LeadingIdx α i.castSucc → S := f₀ (Pi.basisFun S _ p)
  change f₁ (((MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁).incl i).hom.f
      (Pi.basisFun S _ p)) q =
    ((MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂).incl i).hom.f w q at hc
  rw [hincl_basis, MarkedFilteredModule.ofBlockTriangular_incl_apply P b hA₂ hdiag₂ i w q] at hc
  change LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f₁ q _ =
    if hq : q.val.fst.val < i.val then
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f₀ ⟨q.val, hq⟩ p else 0
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  exact hc.trans (by split_ifs <;> simp [w])

private lemma leading_comm_step_and_vanish
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (e : MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶
      MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂) :
    let G := (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
      (e.stepMap (Fin.last n)).hom.f.hom).submatrix
      (leadingEquivLast α).symm (leadingEquivLast α).symm
    (∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (e.stepMap k).hom.f.hom q p = G q.val p.val) ∧ G.BlockTriangular Sigma.fst := by
  intro G
  have hstep : ∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (e.stepMap k).hom.f.hom q p = G q.val p.val := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last => intro _ _; rfl
    | cast i ih =>
      intro q p
      have h1 := toMatrix_stepMap_comm_incl_entry P b hA₁ hdiag₁ hA₂ hdiag₂ e i
        ⟨q.val, Nat.lt_succ_of_lt q.property⟩ p
      have hq_lt : q.val.fst.val < i.val := q.property
      rw [dite_eq_left hq_lt] at h1
      exact h1.symm.trans (ih ⟨q.val, Nat.lt_succ_of_lt q.property⟩
        ⟨p.val, Nat.lt_succ_of_lt p.property⟩)
  have hvanish : ∀ (k : Fin (n + 1)) (q p : Σ i : Fin n, α i),
      k.val ≤ q.fst.val → p.fst.val < k.val → G q p = 0 := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last => intro q _ hq; exact (not_lt_of_ge hq q.fst.isLt).elim
    | cast i ih =>
      intro q p hq hp
      by_cases hq_eq : q.fst.val = i.val
      · have hq_lt : q.fst.val < i.succ.val := Nat.lt_succ_of_le (le_of_eq hq_eq)
        have h1 := toMatrix_stepMap_comm_incl_entry P b hA₁ hdiag₁ hA₂ hdiag₂ e i
          ⟨q, hq_lt⟩ ⟨p, hp⟩
        rw [dite_eq_right (not_lt_of_ge hq : ¬ q.fst.val < i.val)] at h1
        exact (hstep i.succ ⟨q, hq_lt⟩ ⟨p, Nat.lt_succ_of_lt hp⟩).symm.trans h1
      · exact ih q p (Nat.succ_le_of_lt (lt_of_le_of_ne hq (Ne.symm hq_eq))) (Nat.lt_succ_of_lt hp)
  exact ⟨hstep, fun q p hpq ↦
    hvanish p.fst.succ q p (Nat.succ_le_of_lt hpq) (Nat.lt_succ_self p.fst.val)⟩

private lemma blockUnitriangular_of_leading_comm
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (e : MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶
      MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂) :
    let G := (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
      (e.stepMap (Fin.last n)).hom.f.hom).submatrix
      (leadingEquivLast α).symm (leadingEquivLast α).symm
    G.BlockUnitriangular Sigma.fst ∧ G.map τ * A₁ = A₂ * G := by
  intro G
  obtain ⟨hstep, htri⟩ := leading_comm_step_and_vanish P b hA₁ hdiag₁ hA₂ hdiag₂ e
  have hdiagG : ∀ ⦃q p : Σ i : Fin n, α i⦄, Sigma.fst q = Sigma.fst p →
      G q p = (1 : Matrix _ _ S) q p := by
    rintro ⟨i, a⟩ ⟨j, c⟩ heq; dsimp at heq; subst heq
    have hc := congrArg (fun φ ↦ (b i).repr (φ.hom.f
      (Pi.basisFun S (LeadingIdx α i.succ) ⟨⟨i, c⟩, Nat.lt_succ_self _⟩)) a) (e.comm_proj i)
    let f : (LeadingIdx α i.succ → S) →ₗ[S] (LeadingIdx α i.succ → S) :=
      (e.stepMap i.succ).hom.f.hom
    change (b i).repr (((MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂).proj i).hom.f
        (f (Pi.basisFun S _ ⟨⟨i, c⟩, _⟩))) a =
      (b i).repr (((MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁).proj i).hom.f
        (Pi.basisFun S _ ⟨⟨i, c⟩, _⟩)) a at hc
    rw [MarkedFilteredModule.ofBlockTriangular_proj_apply,
      MarkedFilteredModule.ofBlockTriangular_proj_apply] at hc
    dsimp only [G]
    rw [← hstep i.succ ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩ ⟨⟨i, c⟩, Nat.lt_succ_self i.val⟩]
    change LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _) f _ _ = _
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, hc]
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, Subtype.ext_iff]
  refine ⟨Matrix.blockUnitriangular_iff.mpr ⟨htri, hdiagG⟩, ?_⟩
  have hh := (map_comp_linearization_hom_iff_toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
    (e.stepMap (Fin.last n)).hom.f).mp (map_hom_f_comp_linearization_hom (e.stepMap (Fin.last n)))
  simp only [MarkedFilteredModule.ofBlockTriangular_step_systemMatrix] at hh
  ext q p
  have hqp := congrFun (congrFun hh ((leadingEquivLast α).symm q)) ((leadingEquivLast α).symm p)
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply] at hqp
  simp only [G, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (leadingEquivLast α).symm _).trans
    (hqp.trans (Equiv.sum_comp (leadingEquivLast α).symm _).symm)

private def homOfBlockUnitriangular
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S)
    (hG : G.BlockUnitriangular Sigma.fst) (hgauge : G.map τ * A₁ = A₂ * G) :
    MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ⟶
      MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂ :=
  let M₁ := MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁
  let M₂ := MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂
  let stepMap (k : Fin (n + 1)) : M₁.step k ⟶ M₂.step k :=
    homMk (ModuleCat.ofHom (Matrix.mulVecLin (G.submatrix Subtype.val Subtype.val))) <|
      (map_comp_linearization_hom_iff_toMatrix (Pi.basisFun S _) (Pi.basisFun S _) _).mpr <| by
        rw [MarkedFilteredModule.ofBlockTriangular_step_systemMatrix,
          MarkedFilteredModule.ofBlockTriangular_step_systemMatrix]
        change (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
            (Matrix.toLin (Pi.basisFun S _) (Pi.basisFun S _) (G.submatrix _ _))).map τ * _ =
          _ * LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
            (Matrix.toLin (Pi.basisFun S _) (Pi.basisFun S _) (G.submatrix _ _))
        rw [LinearMap.toMatrix_toLin]
        change (G.map τ).toBlock (fun p ↦ p.fst.val < k.val) (fun p ↦ p.fst.val < k.val) *
            A₁.toBlock (fun p ↦ p.fst.val < k.val) (fun p ↦ p.fst.val < k.val) =
          A₂.toBlock (fun p ↦ p.fst.val < k.val) (fun p ↦ p.fst.val < k.val) *
            G.toBlock (fun p ↦ p.fst.val < k.val) (fun p ↦ p.fst.val < k.val)
        have hdn : ∀ ⦃i j : Σ r : Fin n, α r⦄, j.fst ≤ i.fst → i.fst.val < k.val →
            j.fst.val < k.val := fun _ _ hji hi ↦ lt_of_le_of_lt hji hi
        rw [← hA₁.toSquareBlockProp_mul hdn, ← hG.blockTriangular.toSquareBlockProp_mul hdn, hgauge]
  let hstep (k : Fin (n + 1)) (v : LeadingIdx α k → S) :
      (stepMap k).hom.f v = (G.submatrix Subtype.val Subtype.val) *ᵥ v :=
    congrArg (fun φ : ModuleCat.of S (LeadingIdx α k → S) ⟶
      ModuleCat.of S (LeadingIdx α k → S) ↦ φ v) (homMk_hom_f (M := M₁.step k) (N := M₂.step k) _ _)
  { stepMap
    comm_incl := fun i ↦ hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦ funext fun q ↦ by
      let v' : LeadingIdx α i.castSucc → S := v
      let w : LeadingIdx α i.succ → S := (M₁.incl i).hom.f v'
      have h1 := congrFun (hstep i.succ w) q
      have h2 := congrArg (fun u : LeadingIdx α i.castSucc → S ↦ (M₂.incl i).hom.f u q)
        (hstep i.castSucc v')
      change (stepMap i.succ).hom.f w q = (M₂.incl i).hom.f ((stepMap i.castSucc).hom.f v') q
      rw [h1, h2, MarkedFilteredModule.ofBlockTriangular_incl_apply P b hA₂ hdiag₂ i
        ((G.submatrix Subtype.val Subtype.val) *ᵥ v') q]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        show ∀ p, w p = if h : p.val.fst.val < i.val then v' ⟨p.val, h⟩ else 0 from
          MarkedFilteredModule.ofBlockTriangular_incl_apply P b hA₁ hdiag₁ i v']
      by_cases hlt : q.val.fst.val < i.val
      · rw [dite_eq_left hlt]
        refine (Finset.sum_of_injOn (fun p : LeadingIdx α i.castSucc ↦
            ⟨p.val, Nat.lt_succ_of_lt p.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : LeadingIdx α i.succ ↦ x.val) h))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun p _ hp ↦ by rw [dite_eq_right (show ¬ p.val.fst.val < i.val from
            fun h ↦ hp ⟨⟨p.val, h⟩, Finset.mem_univ _, rfl⟩), mul_zero])
          (fun p _ ↦ by have hp : p.val.fst.val < i.val := p.property; rw [dite_eq_left hp])).symm
      · rw [dite_eq_right hlt]; exact Finset.sum_eq_zero fun p _ ↦ by
          by_cases hp : p.val.fst.val < i.val
          · rw [hG.blockTriangular (lt_of_lt_of_le hp (not_lt.mp hlt)), zero_mul]
          · rw [dite_eq_right hp, mul_zero]
    comm_proj := fun i ↦ hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦
      (b i).equivFun.injective <| funext fun a ↦ by
        let v' : LeadingIdx α i.succ → S := v
        have h1 := congrArg (fun w : LeadingIdx α i.succ → S ↦
          (b i).repr ((M₂.proj i).hom.f w) a) (hstep i.succ v')
        change (b i).repr ((M₂.proj i).hom.f ((stepMap i.succ).hom.f v')) a =
          (b i).repr ((M₁.proj i).hom.f v') a
        rw [h1, MarkedFilteredModule.ofBlockTriangular_proj_apply P b hA₂ hdiag₂ i
          ((G.submatrix Subtype.val Subtype.val) *ᵥ v') a,
          MarkedFilteredModule.ofBlockTriangular_proj_apply P b hA₁ hdiag₁ i v' a]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        rw [Finset.sum_eq_single ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩
          (fun p _ hp ↦ by
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp p.property) with hlt | heq
            · rw [hG.blockTriangular hlt, zero_mul]
            · rw [hG.apply_of_eq (show (⟨i, a⟩ : Σ j, α j).fst = p.val.fst from
                (Fin.ext heq).symm), Matrix.one_apply_ne fun h ↦ hp (Subtype.ext h.symm), zero_mul])
          (fun h ↦ (h (Finset.mem_univ _)).elim), hG.apply_of_eq rfl, Matrix.one_apply_eq,
          one_mul] }

/-- Two block upper triangular models are isomorphic as marked filtered modules precisely when
there is a block upper unitriangular gauge matrix intertwining them. -/
theorem nonempty_iso_ofBlockTriangular_iff
    {A₁ A₂ : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst)
    (hdiag₁ : ∀ i a₁ a₂, A₁ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (hA₂ : A₂.BlockTriangular Sigma.fst)
    (hdiag₂ : ∀ i a₁ a₂, A₂ ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂) :
    Nonempty (MarkedFilteredModule.ofBlockTriangular P b A₁ hA₁ hdiag₁ ≅
        MarkedFilteredModule.ofBlockTriangular P b A₂ hA₂ hdiag₂) ↔
      ∃ G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S,
        G.BlockUnitriangular Sigma.fst ∧ G.map τ * A₁ = A₂ * G :=
  ⟨fun ⟨e⟩ ↦ ⟨_, blockUnitriangular_of_leading_comm P b hA₁ hdiag₁ hA₂ hdiag₂ e.hom⟩,
   fun ⟨G, hG, hgauge⟩ ↦ Groupoid.isIsomorphic_iff_nonempty_hom.mpr
     ⟨homOfBlockUnitriangular P b hA₁ hdiag₁ hA₂ hdiag₂ G hG hgauge⟩⟩

private def isoOfCompatibleLeadingBases
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S} (hA : A.BlockTriangular Sigma.fst)
    (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂)
    (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hmat : ∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ ⟨p.val, Nat.lt_succ_of_lt p.property⟩)
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) = b i a) :
    MarkedFilteredModule.ofBlockTriangular P b A hA hdiag ≅ M := by
  let M₀ := MarkedFilteredModule.ofBlockTriangular P b A hA hdiag
  let isoStep (k : Fin (n + 1)) : M₀.step k ≅ M.step k :=
    isoMk ((Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _)).toModuleIso <|
      (map_comp_linearization_hom_iff_toMatrix (Pi.basisFun S _) (e k) _).mpr <| by
        have hm : LinearMap.toMatrix (Pi.basisFun S (LeadingIdx α k)) (e k)
            ((Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _)).toLinearMap = 1 := by
          ext r s; rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap,
            Module.Basis.equiv_apply, Equiv.refl_apply, (e k).repr_self,
            Finsupp.single_apply, Matrix.one_apply, eq_comm]
        change (LinearMap.toMatrix (Pi.basisFun S (LeadingIdx α k)) (e k)
            ((Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _)).toLinearMap).map τ * _ =
          _ * LinearMap.toMatrix (Pi.basisFun S (LeadingIdx α k)) (e k)
            ((Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _)).toLinearMap
        rw [hm, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
          MarkedFilteredModule.ofBlockTriangular_step_systemMatrix]
        ext q p; exact (hmat k q p).symm
  have hiso_apply (k : Fin (n + 1)) (v : LeadingIdx α k → S) :
      (isoStep k).hom.hom.f v = (Pi.basisFun S (LeadingIdx α k)).equiv (e k) (Equiv.refl _) v :=
    congrArg (fun φ : ModuleCat.of S (LeadingIdx α k → S) ⟶ (M.step k).carrier ↦ φ v)
      (isoMk_hom_hom_f (M := M₀.step k) (N := M.step k) _ _)
  refine MarkedFilteredModule.isoMk isoStep (fun i ↦ hom_ext <| ModuleCat.hom_ext <|
      (Pi.basisFun S (LeadingIdx α i.castSucc)).ext fun p ↦ by
    let w : LeadingIdx α i.succ → S := (M₀.incl i).hom.f (Pi.basisFun S _ p)
    have h1 := hiso_apply i.succ w
    have h2 := congrArg (M.incl i).hom.f (hiso_apply i.castSucc (Pi.basisFun S _ p))
    change (isoStep i.succ).hom.hom.f w =
      (M.incl i).hom.f ((isoStep i.castSucc).hom.hom.f (Pi.basisFun S _ p))
    rw [h1, h2, Module.Basis.equiv_apply, Equiv.refl_apply, hincl i p]
    have hw : w = Pi.basisFun S (LeadingIdx α i.succ) ⟨p.val, Nat.lt_succ_of_lt p.property⟩ := by
      funext q; dsimp only [w]; rw [MarkedFilteredModule.ofBlockTriangular_incl_apply]
      by_cases hq : q.val.fst.val < i.val
      · rw [dite_eq_left hq]; simp [Pi.basisFun_apply, Pi.single_apply, Subtype.ext_iff]
      · rw [dite_eq_right hq]; simp [Pi.basisFun_apply,
          show q ≠ ⟨p.val, Nat.lt_succ_of_lt p.property⟩ from fun h ↦ hq (h ▸ p.property)]
    rw [hw, Module.Basis.equiv_apply, Equiv.refl_apply])
    (fun i ↦ hom_ext <| ModuleCat.hom_ext <| (Pi.basisFun S (LeadingIdx α i.succ)).ext fun p ↦ by
      change (M.proj i).hom.f ((isoStep i.succ).hom.hom.f (Pi.basisFun S _ p)) =
        (M₀.proj i).hom.f (Pi.basisFun S _ p)
      rw [hiso_apply i.succ, Module.Basis.equiv_apply, Equiv.refl_apply]
      apply (b i).repr.injective; ext a
      rw [MarkedFilteredModule.ofBlockTriangular_proj_apply]
      by_cases hp : p.val.fst.val < i.val
      · have hz : (M.proj i).hom.f (e i.succ p) = 0 := by
          rw [← hincl i ⟨p.val, hp⟩]
          exact congrArg (fun φ ↦ φ (e i.castSucc ⟨p.val, hp⟩))
            (congrArg (fun f ↦ f.hom.f.hom) (M.incl_proj i))
        simp [hz, Pi.basisFun_apply, show (⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩ :
          LeadingIdx α i.succ) ≠ p from
          fun h ↦ ne_of_lt hp (congrArg (fun x ↦ x.val.fst.val) h.symm)]
      · cases p with | mk x hx => cases x with | mk j c =>
        have heq : j = i := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hx) (not_lt.mp hp))
        subst heq; rw [hproj j c]
        simp [Pi.basisFun_apply, Pi.single_apply, Finsupp.single_apply, Subtype.ext_iff, eq_comm])

private lemma toMatrix_systemMatrix_of_comm
    {M N : FrobeniusModuleCat τ.toRingHom} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (bM : Module.Basis ι S M.carrier) (bN : Module.Basis κ S N.carrier)
    (φ : M ⟶ N) (e : ι → κ) (he : ∀ i, φ.hom.f (bM i) = bN (e i))
    (he_inj : Function.Injective e) :
    ∀ i j, (M.systemMatrix bM).val i j = (N.systemMatrix bN).val (e i) (e j) := by
  have hmat (k : κ) (j : ι) :
      LinearMap.toMatrix bM bN φ.hom.f.hom k j = if k = e j then 1 else 0 := by
    simp [LinearMap.toMatrix_apply, he j, bN.repr_self, Finsupp.single_apply]
  have hcomm := (map_comp_linearization_hom_iff_toMatrix bM bN φ.hom.f).mp
    (map_hom_f_comp_linearization_hom φ)
  intro i j
  have h := congrFun (congrFun hcomm (e i)) j
  simp only [Matrix.mul_apply, Matrix.map_apply, hmat, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [he_inj.ne hr.symm])
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)] at h
  simpa using h
private lemma systemMatrix_reindex_apply {M : FrobeniusModuleCat τ.toRingHom}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (bM : Module.Basis ι S M.carrier) (e : ι ≃ κ) (q p : κ) :
    (M.systemMatrix (bM.reindex e)).val q p = (M.systemMatrix bM).val (e.symm q) (e.symm p) :=
  toMatrix_systemMatrix_of_comm (bM.reindex e) bM (𝟙 M) e.symm
    (fun k ↦ by change (bM.reindex e) k = bM (e.symm k); exact Module.Basis.reindex_apply bM e k)
    e.symm.injective q p
private def extendLeadingBasis (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier) :
    Module.Basis (LeadingIdx α i.succ) S (M.step i.succ).carrier :=
  let sp := (M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)
  let r : (M.step i.succ).carrier ⟶ (M.step i.castSucc).carrier := sp.r
  let s : (P i).carrier ⟶ (M.step i.succ).carrier := sp.s
  let eEquiv : ((M.step i.castSucc).carrier × (P i).carrier) ≃ₗ[S] (M.step i.succ).carrier :=
    LinearEquiv.ofLinearMap ((M.incl i).hom.f.hom.coprod s.hom) (r.hom.prod (M.proj i).hom.f.hom)
      (LinearMap.ext fun z ↦ by
        have hz := congrArg (fun φ ↦ φ z) sp.id
        dsimp only [ShortComplex.map_f, ShortComplex.map_g, forget_map, ModuleCat.hom_add,
          ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.id_apply] at hz
        exact hz)
      (LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
        (by
          have h1 : r ((M.incl i).hom.f x) = x := congrArg (fun φ ↦ φ x) sp.f_r
          have h2 : r (s y) = 0 := congrArg (fun φ ↦ φ y) sp.s_r
          change r ((M.incl i).hom.f x + s y) = x
          exact (r.hom.map_add _ _).trans (by rw [h1, h2, add_zero]))
        (by
          have h1 : (M.proj i).hom.f ((M.incl i).hom.f x) = 0 :=
            congrArg (fun φ ↦ φ x) (congrArg (fun f ↦ f.hom.f.hom) (M.incl_proj i))
          have h2 : (M.proj i).hom.f (s y) = y := congrArg (fun φ ↦ φ y) sp.s_g
          change (M.proj i).hom.f ((M.incl i).hom.f x + s y) = y
          exact ((M.proj i).hom.f.hom.map_add _ _).trans (by rw [h1, h2, zero_add])))
  ((ePrev.prod (b i)).map eEquiv).reindex (leadingSumEquiv i)

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma extendLeadingBasis_incl (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier)
    (p : LeadingIdx α i.castSucc) :
    (M.incl i).hom.f (ePrev p) =
      extendLeadingBasis P b M i ePrev ⟨p.val, Nat.lt_succ_of_lt p.property⟩ := by
  have hsymm : (leadingSumEquiv i).symm ⟨p.val, Nat.lt_succ_of_lt p.property⟩ = Sum.inl p :=
    dite_eq_left (p.property : p.val.fst.val < i.val)
  dsimp only [extendLeadingBasis]
  rw [Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply, Module.Basis.prod_apply]
  change (M.incl i).hom.f (ePrev p) = (M.incl i).hom.f (ePrev p) + _; simp
omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma extendLeadingBasis_proj (M : MarkedFilteredModule P) (i : Fin n)
    [Module.Projective S (P i).carrier]
    (ePrev : Module.Basis (LeadingIdx α i.castSucc) S (M.step i.castSucc).carrier) (a : α i) :
    (M.proj i).hom.f (extendLeadingBasis P b M i ePrev ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) =
      b i a := by
  let sp := (M.shortExact i).splittingMapFrobeniusModuleCatForgetOfProjective (hp := inferInstance)
  let s : (P i).carrier ⟶ (M.step i.succ).carrier := sp.s
  have hsymm : (leadingSumEquiv i).symm ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩ = Sum.inr a := by
    simp [leadingSumEquiv]
  dsimp only [extendLeadingBasis]
  rw [Module.Basis.reindex_apply, hsymm, Module.Basis.map_apply, Module.Basis.prod_apply]
  change (M.proj i).hom.f ((M.incl i).hom.f 0 + s (b i a)) = b i a
  rw [map_zero, zero_add]; exact congrArg (fun φ ↦ φ (b i a)) sp.s_g
omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
private lemma exists_compatible_leadingBases (M : MarkedFilteredModule P) :
    ∃ (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier),
      (∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
        (M.incl i).hom.f (e i.castSucc p) = e i.succ ⟨p.val, Nat.lt_succ_of_lt p.property⟩) ∧
      (∀ (i : Fin n) (a : α i),
        (M.proj i).hom.f (e i.succ ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) = b i a) := by
  have : ∀ i, Module.Projective S (P i).carrier := fun i ↦ Module.Projective.of_basis (b i)
  have hrec : ∀ (m : ℕ), m ≤ n →
      ∃ (e : ∀ (k : Fin (n + 1)), k.val ≤ m → Module.Basis (LeadingIdx α k) S (M.step k).carrier),
        (∀ (i : Fin n) (hi : i.val + 1 ≤ m) (p : LeadingIdx α i.castSucc),
          (M.incl i).hom.f (e i.castSucc (Nat.le_of_succ_le hi) p) =
            e i.succ hi ⟨p.val, Nat.lt_succ_of_lt p.property⟩) ∧
        (∀ (i : Fin n) (hi : i.val + 1 ≤ m) (a : α i),
          (M.proj i).hom.f (e i.succ hi ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) = b i a) := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨fun k hk ↦ ?_, fun _ hi ↦ by omega, fun _ hi ↦ by omega⟩
      have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero hk); subst hk0
      have := M.subsingleton_step_zero
      have : IsEmpty (LeadingIdx α 0) := ⟨fun p ↦ Nat.not_lt_zero _ p.property⟩
      exact Module.Basis.empty _
    | succ m ih =>
      intro hm; obtain ⟨e, hincl, hproj⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin n := ⟨m, hm⟩
      let eNew := extendLeadingBasis P b M i (e i.castSucc (le_refl m))
      refine ⟨fun k hk ↦ if h : k.val ≤ m then e k h else
          (Fin.ext (Nat.le_antisymm hk (Nat.succ_le_of_lt (not_le.mp h))) : k = i.succ) ▸ eNew,
        fun j hj p ↦ ?_, fun j hj a ↦ ?_⟩
      · by_cases hjm : j.val + 1 ≤ m
        · simp only [Fin.val_castSucc, Fin.val_succ, dite_eq_left (Nat.le_of_succ_le hjm),
            dite_eq_left hjm]; exact hincl j hjm p
        · have : j = i := Fin.ext (le_antisymm (Nat.le_of_succ_le_succ hj) (not_lt.mp hjm))
          subst this; simp only [i, Fin.val_castSucc, Fin.val_succ, dite_eq_left (le_refl m),
            dite_eq_right (Nat.not_succ_le_self m)]; exact extendLeadingBasis_incl P b M i _ p
      · by_cases hjm : j.val + 1 ≤ m
        · simp only [Fin.val_succ, dite_eq_left hjm]; exact hproj j hjm a
        · have : j = i := Fin.ext (le_antisymm (Nat.le_of_succ_le_succ hj) (not_lt.mp hjm))
          subst this; simp only [i, Fin.val_succ, dite_eq_right (Nat.not_succ_le_self m)]
          exact extendLeadingBasis_proj P b M i _ a
  obtain ⟨e, hincl, hproj⟩ := hrec n (le_refl n)
  exact ⟨fun k ↦ e k (Nat.le_of_lt_succ k.isLt), fun i p ↦ hincl i (Nat.succ_le_of_lt i.isLt) p,
    fun i a ↦ hproj i (Nat.succ_le_of_lt i.isLt) a⟩

private lemma blockTriangular_of_compatible_leadingBases (M : MarkedFilteredModule P)
    (e : ∀ k : Fin (n + 1), Module.Basis (LeadingIdx α k) S (M.step k).carrier)
    (hincl : ∀ (i : Fin n) (p : LeadingIdx α i.castSucc),
      (M.incl i).hom.f (e i.castSucc p) = e i.succ ⟨p.val, Nat.lt_succ_of_lt p.property⟩)
    (hproj : ∀ (i : Fin n) (a : α i),
      (M.proj i).hom.f (e i.succ ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩) = b i a) :
    let A := ((M.step (Fin.last n)).systemMatrix
      ((e (Fin.last n)).reindex (leadingEquivLast α))).val
    (∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val) ∧
      A.BlockTriangular Sigma.fst ∧
      ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂ := by
  intro A
  have hstep_mat : ∀ (k : Fin (n + 1)) (q p : LeadingIdx α k),
      ((M.step k).systemMatrix (e k)).val q p = A q.val p.val := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last =>
      intro q p
      exact (systemMatrix_reindex_apply (e (Fin.last n)) (leadingEquivLast α) q.val p.val).symm
    | cast i ih =>
      intro q p
      exact (toMatrix_systemMatrix_of_comm (e i.castSucc) (e i.succ) (M.incl i)
        (fun r ↦ ⟨r.val, Nat.lt_succ_of_lt r.property⟩) (hincl i)
        (fun _ _ h ↦ Subtype.ext (congrArg (fun x : LeadingIdx α i.succ ↦ x.val) h)) q p).trans
        (ih ⟨q.val, Nat.lt_succ_of_lt q.property⟩ ⟨p.val, Nat.lt_succ_of_lt p.property⟩)
  have hproj_mat (i : Fin n) (a : α i) (p : LeadingIdx α i.succ) :
      LinearMap.toMatrix (e i.succ) (b i) (M.proj i).hom.f.hom a p =
        if p.val = ⟨i, a⟩ then 1 else 0 := by
    by_cases hp : p.val.fst.val < i.val
    · have hz : (M.proj i).hom.f (e i.succ p) = 0 := by
        rw [← hincl i ⟨p.val, hp⟩]
        exact congrArg (fun f ↦ f.hom.f.hom (e i.castSucc ⟨p.val, hp⟩)) (M.incl_proj i)
      simp [LinearMap.toMatrix_apply, hz,
        show p.val ≠ ⟨i, a⟩ from fun heq ↦ ne_of_lt hp (congrArg (fun x ↦ x.fst.val) heq)]
    · cases p with | mk x hx => cases x with | mk j c =>
      have heq : j = i := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hx) (not_lt.mp hp))
      subst heq
      simp [LinearMap.toMatrix_apply, hproj j c, (b j).repr_self, Finsupp.single_apply,
        Sigma.mk.injEq, eq_comm]
  have hA_proj (i : Fin n) (a : α i) (p : LeadingIdx α i.succ) : A ⟨i, a⟩ p.val =
      if h : p.val.fst = i then ((P i).systemMatrix (b i)).val a (h ▸ p.val.snd) else 0 := by
    have h := congrFun (congrFun ((map_comp_linearization_hom_iff_toMatrix (e i.succ) (b i)
      (M.proj i).hom.f).mp (map_hom_f_comp_linearization_hom (M.proj i))) a) p
    simp only [Matrix.mul_apply, Matrix.map_apply, hproj_mat, mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single ⟨⟨i, a⟩, Nat.lt_succ_self i.val⟩
      (fun r _ hr ↦ by simp [Subtype.ext_iff.not.mp hr])
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)] at h
    simp only [↓reduceIte, map_one, one_mul, hstep_mat] at h; rw [h]
    by_cases hpi : p.val.fst = i
    · rw [dite_eq_left hpi]; cases p with | mk x hx => cases x with | mk j c =>
      dsimp at hpi; subst hpi
      rw [Finset.sum_eq_single c (fun r _ hr ↦ by rw [ite_eq_right (by simp [hr.symm])])
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim), ite_eq_left rfl]
    · rw [dite_eq_right hpi]; exact Finset.sum_eq_zero fun r _ ↦
        ite_eq_right fun heq ↦ hpi (congrArg Sigma.fst (heq : p.val = ⟨i, r⟩))
  exact ⟨hstep_mat, fun q p hpq ↦ by
    have h := hA_proj q.fst q.snd ⟨p, Nat.lt_succ_of_lt hpq⟩
    rwa [dite_eq_right (ne_of_lt hpq)] at h,
    fun i a₁ a₂ ↦ by simpa using hA_proj i a₁ ⟨⟨i, a₂⟩, Nat.lt_succ_self i.val⟩⟩

/-- Every marked filtered module with free graded pieces is isomorphic to a block upper triangular
model. -/
theorem exists_iso_ofBlockTriangular (M : MarkedFilteredModule P) :
    ∃ (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S) (hA : A.BlockTriangular Sigma.fst)
      (hdiag : ∀ i a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = ((P i).systemMatrix (b i)).val a₁ a₂),
      Nonempty (MarkedFilteredModule.ofBlockTriangular P b A hA hdiag ≅ M) := by
  obtain ⟨e, hincl, hproj⟩ := exists_compatible_leadingBases P b M
  obtain ⟨hstep_mat, hA, hdiag⟩ := blockTriangular_of_compatible_leadingBases P b M e hincl hproj
  exact ⟨_, hA, hdiag, ⟨isoOfCompatibleLeadingBases P b hA hdiag M e hstep_mat hincl hproj⟩⟩

end BlockMatrix

end TauCeti.FrobeniusModuleCat
