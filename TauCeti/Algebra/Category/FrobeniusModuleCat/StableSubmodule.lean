/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Category.FrobeniusModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Restriction of difference modules to stable submodules

On a stable submodule the Frobenius restricts to a semilinear equivalence over the coefficient
ring. Horizontal maps restrict to these submodules, and the inclusion induces a comparison
from the scalar extension of the restricted module to the original module.

For a nonzero finite-dimensional difference module over a field endomorphism, simplicity
is equivalent to having only zero and the whole space as forward-invariant subspaces.
The implication from this subspace criterion to simplicity holds in any dimension
and for any field endomorphism.
-/

public noncomputable section

open CategoryTheory Function
open scoped ChangeOfRings ModuleCat.Algebra

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section StableSubmodule

variable {K : Type u} [CommRing K] {τ : K ≃+* K}
variable {R : Type u} [CommRing R] [Algebra R K]
variable {M : FrobeniusModuleCat (τ : K →+* K)} {ρ : R ≃+* R}
variable (hρ : Semiconj (algebraMap R K) ρ τ)

variable (M) in
include hρ in
/-- The Frobenius restricts to a semilinear automorphism of any submodule stable under both
the Frobenius and its inverse. -/
def restrictFrobeniusEquiv (L : Submodule R M.carrier)
    (hF : Set.MapsTo M.frobenius L L) (hFinv : Set.MapsTo M.frobeniusEquiv.symm L L) :
    L ≃ₛₗ[(ρ : R →+* R)] L where
  toFun x := ⟨M.frobenius x, hF x.property⟩
  invFun x := ⟨M.frobeniusEquiv.symm x, hFinv x.property⟩
  left_inv x := Subtype.ext (M.frobeniusEquiv_symm_frobenius x)
  right_inv x := Subtype.ext (M.frobenius_frobeniusEquiv_symm x)
  map_add' x y := Subtype.ext (M.frobenius.map_add x y)
  map_smul' r x := Subtype.ext (by
    simp only [Submodule.coe_smul]
    calc
      M.frobenius (r • (x : M.carrier)) = τ (algebraMap R K r) • M.frobenius x := by
        rw [← algebraMap_smul K r (x : M.carrier), LinearMap.map_smulₛₗ, RingHom.coe_coe]
      _ = ρ r • M.frobenius x := by rw [← hρ r, algebraMap_smul])

variable (M) in
/-- The restricted Frobenius agrees with the ambient Frobenius on elements of the submodule. -/
@[simp]
theorem coe_restrictFrobeniusEquiv_apply (L : Submodule R M.carrier)
    (hF : Set.MapsTo M.frobenius L L) (hFinv : Set.MapsTo M.frobeniusEquiv.symm L L) (x : L) :
    (M.restrictFrobeniusEquiv hρ L hF hFinv x : M.carrier) = M.frobenius x :=
  (rfl)

variable (M) in
/-- The inverse of the restricted Frobenius agrees with the ambient inverse on the submodule. -/
@[simp]
theorem coe_restrictFrobeniusEquiv_symm_apply (L : Submodule R M.carrier)
    (hF : Set.MapsTo M.frobenius L L) (hFinv : Set.MapsTo M.frobeniusEquiv.symm L L) (x : L) :
    ((M.restrictFrobeniusEquiv hρ L hF hFinv).symm x : M.carrier) = M.frobeniusEquiv.symm x :=
  (rfl)

variable (M) in
/-- The difference module over `R` carried by a submodule preserved by the Frobenius and its
inverse. -/
-- Expose the definition so the carrier reduces to the submodule.
@[expose]
def restrictToSubmodule (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    FrobeniusModuleCat (ρ : R →+* R) :=
  letI : Algebra R K := f.toAlgebra
  let F : ModuleCat.of R L ≃ₛₗ[(ρ : R →+* R)] ModuleCat.of R L :=
    M.restrictFrobeniusEquiv (DFunLike.congr_fun hf) L hF hFinv
  have := ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap ρ
    (M := ModuleCat.of R L) (N := ModuleCat.of R L) F
  ofFrobenius (ModuleCat.of R L) F.toLinearMap

variable (M) in
omit [Algebra R K] in
/-- The carrier of the restricted difference module is the stable submodule. -/
@[simp] theorem restrictToSubmodule_carrier
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    (M.restrictToSubmodule f hf L hF hFinv).carrier = ModuleCat.of R L := (rfl)

variable (M) in
omit [Algebra R K] in
/-- The Frobenius of a stable submodule is the restriction of the ambient Frobenius. -/
@[simp] theorem restrictToSubmodule_frobenius_val
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L)
    (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    ((M.restrictToSubmodule f hf L hF hFinv).frobenius v).val = M.frobenius v.val := by
  let : Algebra R K := f.toAlgebra
  simp only [restrictToSubmodule, frobenius_ofFrobenius]
  exact coe_restrictFrobeniusEquiv_apply M (DFunLike.congr_fun hf) L hF hFinv v

variable (M) in
omit [Algebra R K] in
/-- The inverse Frobenius of a stable submodule is the restriction of the ambient inverse. -/
@[simp] theorem restrictToSubmodule_frobeniusEquiv_symm_val
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L)
    (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    ((M.restrictToSubmodule f hf L hF hFinv).frobeniusEquiv.symm v).val =
      M.frobeniusEquiv.symm v.val := by
  let : Algebra R K := f.toAlgebra
  dsimp only [restrictToSubmodule]
  have hρ' : Semiconj f ρ τ := DFunLike.congr_fun hf
  exact (congrArg (fun F ↦ (F.symm v).val)
    (frobeniusEquiv_ofFrobenius (ModuleCat.of R L) (M.restrictFrobeniusEquiv hρ' L hF hFinv))).trans
      (coe_restrictFrobeniusEquiv_symm_apply M hρ' L hF hFinv v)

omit [Algebra R K] in
private abbrev restrictToSubmoduleLinearMap {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    (φ : M ⟶ N) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L') : L →ₗ[R] L' :=
  LinearMap.restrict ((ModuleCat.restrictScalars f).map φ.hom.f).hom
    (p := L) (q := L') (fun _ hv ↦ hφ hv)

omit [Algebra R K] in
private theorem restrictToSubmoduleLinearMap_val {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    (φ : M ⟶ N) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L')
    (v : L) : (restrictToSubmoduleLinearMap f φ hφ v).val = φ.hom.f v.val :=
  (LinearMap.coe_restrict_apply _ v).trans (ModuleCat.restrictScalars.map_apply f φ.hom.f v.val)

omit [Algebra R K] in
/-- A horizontal map that preserves two stable submodules restricts to a horizontal map
between the corresponding difference modules. -/
def restrictToSubmoduleMap {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L}
    {hF' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobenius v ∈ L'}
    {hFinv' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobeniusEquiv.symm v ∈ L'}
    (φ : M ⟶ N) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L') :
    M.restrictToSubmodule f hf L hF hFinv ⟶ N.restrictToSubmodule f hf L' hF' hFinv' :=
  let g := restrictToSubmoduleLinearMap f φ hφ
  have hg (v : L) : (g v).val = φ.hom.f v.val := restrictToSubmoduleLinearMap_val f φ hφ v
  homMkOfFrobenius (ModuleCat.ofHom g) fun v ↦ Subtype.ext <| by
    -- The bundled `ModuleCat.ofHom g` in the horizontality goal acts as the linear map `g`.
    change (g ((M.restrictToSubmodule f hf L hF hFinv).frobenius v)).val =
      ((N.restrictToSubmodule f hf L' hF' hFinv').frobenius (g v)).val
    exact (hg _).trans <|
      (congrArg φ.hom.f (M.restrictToSubmodule_frobenius_val f hf L hF hFinv v)).trans <|
      (map_frobenius φ v.val).trans <|
      ((N.restrictToSubmodule_frobenius_val f hf L' hF' hFinv' (g v)).trans
        (congrArg N.frobenius (hg v))).symm

omit [Algebra R K] in
private theorem restrictToSubmoduleMap_hom_f {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L}
    {hF' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobenius v ∈ L'}
    {hFinv' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobeniusEquiv.symm v ∈ L'}
    (φ : M ⟶ N) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L') :
    (restrictToSubmoduleMap f hf (hF := hF) (hFinv := hFinv)
      (hF' := hF') (hFinv' := hFinv') φ hφ).hom.f =
        ModuleCat.ofHom (restrictToSubmoduleLinearMap f φ hφ) :=
  homMkOfFrobenius_hom_f _ _

omit [Algebra R K] in
/-- A restricted horizontal map acts on the submodule by the original map. -/
@[simp] theorem restrictToSubmoduleMap_val {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L}
    {hF' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobenius v ∈ L'}
    {hFinv' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobeniusEquiv.symm v ∈ L'}
    (φ : M ⟶ N) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L')
    (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    ((restrictToSubmoduleMap f hf (hF := hF) (hFinv := hFinv)
      (hF' := hF') (hFinv' := hFinv') φ hφ).hom.f v).val = φ.hom.f v.val := by
  -- The carrier of the restricted module is `L`, which is the bundled source of `ofHom`.
  erw [restrictToSubmoduleMap_hom_f, ModuleCat.ofHom_apply]
  exact restrictToSubmoduleLinearMap_val f φ hφ v

omit [Algebra R K] in
/-- The identity on a difference module restricts to the identity on the stable submodule. -/
@[simp] theorem restrictToSubmoduleMap_id
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L} :
    restrictToSubmoduleMap f hf (𝟙 M) (fun _ hv ↦ by simpa only [id_hom_f, ModuleCat.id_apply]
      using hv) = 𝟙 (M.restrictToSubmodule f hf L hF hFinv) := by
  apply hom_ext
  apply ConcreteCategory.ext_apply
  intro v
  apply Subtype.ext
  -- The carrier from `hom_ext` is the underlying module of the restriction, definitionally `L`.
  erw [restrictToSubmoduleMap_val, id_hom_f, ModuleCat.id_apply, ModuleCat.id_apply]

omit [Algebra R K] in
/-- Restriction to stable submodules commutes with composition of horizontal maps. -/
@[simp, reassoc] theorem restrictToSubmoduleMap_comp {N P : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    {L'' : Submodule R ((ModuleCat.restrictScalars f).obj P.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L}
    {hF' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobenius v ∈ L'}
    {hFinv' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobeniusEquiv.symm v ∈ L'}
    {hF'' : ∀ ⦃v : P.carrier⦄, v ∈ L'' → P.frobenius v ∈ L''}
    {hFinv'' : ∀ ⦃v : P.carrier⦄, v ∈ L'' → P.frobeniusEquiv.symm v ∈ L''}
    (φ : M ⟶ N) (ψ : N ⟶ P) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L')
    (hψ : ∀ ⦃v : N.carrier⦄, v ∈ L' → ψ.hom.f v ∈ L'') :
    restrictToSubmoduleMap f hf (hF := hF) (hFinv := hFinv) (hF' := hF') (hFinv' := hFinv') φ hφ ≫
      restrictToSubmoduleMap f hf (hF' := hF'') (hFinv' := hFinv'') ψ hψ =
        restrictToSubmoduleMap f hf (φ ≫ ψ)
          (fun _ hv ↦ by simpa only [comp_hom_f, ModuleCat.comp_apply] using hψ (hφ hv)) := by
  apply hom_ext
  apply ConcreteCategory.ext_apply
  intro v
  apply Subtype.ext
  -- Application of each composite is typed on the bundled carriers of the restricted modules.
  erw [comp_hom_f, ModuleCat.comp_apply, restrictToSubmoduleMap_val, restrictToSubmoduleMap_val,
    restrictToSubmoduleMap_val, comp_hom_f, ModuleCat.comp_apply]

variable (M) in
omit [Algebra R K] in
private def restrictToSubmoduleLift
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    M.restrictToSubmodule f hf L hF hFinv ⟶ (restrictScalars f hf).obj M :=
  let e : (ModuleCat.restrictScalars f).obj M.carrier ⟶ ((restrictScalars f hf).obj M).carrier :=
    (restrictScalarsCompForgetIso f hf).inv.app M
  let i := ModuleCat.ofHom (X := (M.restrictToSubmodule f hf L hF hFinv).carrier)
    (Y := (ModuleCat.restrictScalars f).obj M.carrier) L.subtype
  have hi (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) : (i ≫ e) v = e v.val := by
    rw [ModuleCat.comp_apply]
    exact congrArg e ((ModuleCat.ofHom_apply L.subtype v).trans (Submodule.subtype_apply v))
  homMkOfFrobenius (i ≫ e) fun v ↦
    (hi ((M.restrictToSubmodule f hf L hF hFinv).frobenius v)).trans <|
      (congrArg e (M.restrictToSubmodule_frobenius_val f hf L hF hFinv v)).trans <|
      (restrictScalarsCompForgetIso_inv_app_frobenius f hf M v.val).symm.trans <|
      congrArg ((restrictScalars f hf).obj M).frobenius (hi v).symm

variable (M) in
omit [Algebra R K] in
private theorem restrictToSubmoduleLift_hom_f_apply
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L)
    (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    (M.restrictToSubmoduleLift f hf L hF hFinv).hom.f v =
      (restrictScalarsCompForgetIso f hf).inv.app M v.val := by
  unfold restrictToSubmoduleLift
  -- The submodule inclusion uses `ModuleCat.ofHom` on the carrier of the restricted module.
  erw [homMkOfFrobenius_hom_f, ModuleCat.comp_apply]

variable (M) in
omit [Algebra R K] in
/-- The comparison from scalar extension of the restricted module to the original module,
obtained by transposing the inclusion of the stable submodule. -/
def restrictToSubmoduleComparison
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    (extendScalars f hf).obj (M.restrictToSubmodule f hf L hF hFinv) ⟶ M :=
  ((extendRestrictScalarsAdj f hf).homEquiv _ M).symm (M.restrictToSubmoduleLift f hf L hF hFinv)

variable (M) in
omit [Algebra R K] in
/-- The scalar extension comparison sends a pure tensor to scalar multiplication. -/
@[simp] theorem restrictToSubmoduleComparison_tmul
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L)
    (a : K) (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    (M.restrictToSubmoduleComparison f hf L hF hFinv).hom.f (a ⊗ₜ[R, f] v) = a • v.val := by
  let e := (restrictScalarsCompForgetIso f hf).app M
  let E := ((extendScalars f hf).obj (M.restrictToSubmodule f hf L hF hFinv)).carrier
  let tensor : E := (1 : K) ⊗ₜ[R, f] v
  let c := M.restrictToSubmoduleComparison f hf L hF hFinv
  have hv := extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul
    f hf _ M (M.restrictToSubmoduleLift f hf L hF hFinv) v
  have hlift := M.restrictToSubmoduleLift_hom_f_apply f hf L hF hFinv v
  have hone : c.hom.f tensor = v.val :=
    hv.trans ((congrArg e.hom hlift).trans (e.inv_hom_id_apply _))
  exact (congrArg (fun x : E ↦ c.hom.f x)
    (ModuleCat.ExtendScalars.smul_one_tmul f a v).symm).trans <|
      (map_smul c.hom.f.hom a tensor).trans (congrArg (fun x : M.carrier ↦ a • x) hone)

variable (M) in
/-- The comparison for a stable submodule is invertible exactly when its inclusion
exhibits the ambient module as a base change. -/
theorem isIso_restrictToSubmoduleComparison_iff
    (hf : (algebraMap R K).comp (ρ : R →+* R) = (τ : K →+* K).comp (algebraMap R K))
    (L : Submodule R M.carrier)
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    IsIso (M.restrictToSubmoduleComparison (algebraMap R K) hf L hF hFinv) ↔
      IsBaseChange K L.subtype := by
  rw [← isIso_iff_of_reflects_iso _ (forget _), forget_map]
  let c := M.restrictToSubmoduleComparison (algebraMap R K) hf L hF hFinv
  let N := M.restrictToSubmodule (algebraMap R K) hf L hF hFinv
  let e := ModuleCat.extendScalarsAlgebraMapIso (S := K) N.carrier
  let φ : TensorProduct R K L →ₗ[K] M.carrier := (e.inv ≫ c.hom.f).hom
  have he := (ConcreteCategory.isIso_iff_bijective e.inv).mp inferInstance
  refine (ConcreteCategory.isIso_iff_bijective c.hom.f).trans ?_
  refine (Function.Bijective.of_comp_iff _ he).symm.trans ?_
  refine (TensorProduct.isBaseChange R L K).bijective_iff_of_comp_eq (g := L.subtype) φ ?_
  intro v
  have ht := M.restrictToSubmoduleComparison_tmul (algebraMap R K) hf L hF hFinv 1 v
  -- The canonical comparison identifies the two tensor products on pure tensors.
  change (e.inv ≫ c.hom.f) ((1 : K) ⊗ₜ[R] (v : N.carrier)) = v.val
  erw [ModuleCat.comp_apply, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
  exact ht.trans (one_smul _ _)

omit [Algebra R K] in
/-- The scalar extension comparison is natural for horizontal maps preserving the submodules. -/
@[reassoc] theorem restrictToSubmoduleComparison_naturality
    {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L}
    {hF' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobenius v ∈ L'}
    {hFinv' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobeniusEquiv.symm v ∈ L'}
    (φ : M ⟶ N) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L') :
    (extendScalars f hf).map (restrictToSubmoduleMap f hf φ hφ) ≫
        N.restrictToSubmoduleComparison f hf L' hF' hFinv' =
      M.restrictToSubmoduleComparison f hf L hF hFinv ≫ φ := by
  apply hom_ext
  refine ModuleCat.ExtendScalars.hom_ext fun v ↦ ?_
  simp only [comp_hom_f]
  -- The generators are typed on the underlying module of the Frobenius scalar extension.
  erw [ModuleCat.comp_apply (M.restrictToSubmoduleComparison f hf L hF hFinv).hom.f φ.hom.f,
    ModuleCat.comp_apply, extendScalars_map_hom_f_tmul,
    restrictToSubmoduleComparison_tmul, restrictToSubmoduleComparison_tmul, one_smul, one_smul,
    restrictToSubmoduleMap_val]

omit [Algebra R K] in
/-- Extending scalars and composing with the comparison into the ambient module
distinguishes maps into a stable submodule. -/
theorem injective_extendScalars_map_comp_restrictToSubmoduleComparison
    {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier))
    (hF : ∀ ⦃v : N.carrier⦄, v ∈ L → N.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : N.carrier⦄, v ∈ L → N.frobeniusEquiv.symm v ∈ L)
    {P : FrobeniusModuleCat (ρ : R →+* R)} :
    Function.Injective (fun g : P ⟶ N.restrictToSubmodule f hf L hF hFinv ↦
      (extendScalars f hf).map g ≫ N.restrictToSubmoduleComparison f hf L hF hFinv) := by
  let c := N.restrictToSubmoduleComparison f hf L hF hFinv
  have eval (g : P ⟶ N.restrictToSubmodule f hf L hF hFinv) (v : P.carrier) :
      ((extendScalars f hf).map g ≫ c).hom.f ((1 : K) ⊗ₜ[R,f] v) = (g.hom.f v).val := by
    rw [comp_hom_f]
    -- Unfold the restricted carrier and the extension-of-scalars morphism on pure tensors.
    erw [ModuleCat.comp_apply, extendScalars_map_hom_f_tmul f hf g]
    exact (restrictToSubmoduleComparison_tmul N f hf L hF hFinv 1 _).trans (one_smul _ _)
  intro g h e
  apply hom_ext
  apply ConcreteCategory.ext_apply
  intro v
  apply Subtype.ext
  exact (eval g v).symm.trans ((congrArg (fun φ : (extendScalars f hf).obj P ⟶ N ↦
    φ.hom.f ((1 : K) ⊗ₜ[R,f] v)) e).trans (eval h v))

end StableSubmodule

/-- A nonzero finite-dimensional forward-invariant subspace of a simple module is full. -/
theorem eq_top_of_mapsTo_frobenius {K : Type*} [Field K] {σ : K →+* K}
    (M : FrobeniusModuleCat σ) [Simple M] (W : Submodule K M.carrier)
    [FiniteDimensional K W]
    (hW : Set.MapsTo M.frobenius W W) (hn : W ≠ ⊥) : W = ⊤ := by
  let V := ModuleCat.of K W
  let F : V →ₛₗ[σ] V := M.frobenius.restrict (fun _ hx ↦ hW hx)
  let j : V ⟶ M.carrier := ModuleCat.ofHom W.subtype
  let L := (ModuleCat.extendScalarsHomEquivSemilinearMap σ V V).symm F
  have : IsIso L := by
    -- The linearized inclusion is injective by flatness, so the restriction is injective.
    have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.Flat.of_isField (Field.toIsField K) σ)
    have : Mono j := ModuleCat.mono_as_hom'_subtype W
    have hc : (ModuleCat.extendScalars σ).map j ≫ M.linearization.hom = L ≫ j := by
      rw [M.linearization_hom_eq]
      exact (ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff
        σ j j F M.frobenius).mpr fun _ ↦ rfl
    have : Mono L := mono_of_mono_fac hc.symm
    have hi := (ModuleCat.mono_iff_injective L).mp inferInstance
    have := ModuleCat.finite_extendScalars_obj σ V
    have he : Module.finrank K ((ModuleCat.extendScalars σ).obj V) = Module.finrank K V := by
      let := σ.toAlgebra
      exact Module.finrank_baseChange (R := K) (S := K) (M' := V)
    exact (ConcreteCategory.isIso_iff_bijective L).mpr
      ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.hom) he).mp hi⟩
  let N := ofFrobenius V F
  let i : N ⟶ M := homMkOfFrobenius j (by
    intro w
    rw [show N.frobenius = F from frobenius_ofFrobenius V F]
    rfl)
  have hi' : ((FrobeniusModuleCat.forget σ).map i).hom = W.subtype := by
    simp only [i, FrobeniusModuleCat.forget_map]
    -- The source carrier is definitionally ModuleCat.of K W through ofFrobenius.
    erw [homMkOfFrobenius_hom_f]
    exact ModuleCat.hom_ofHom W.subtype
  have hi : Mono ((FrobeniusModuleCat.forget σ).map i) := by
    rw [← ModuleCat.ofHom_hom ((FrobeniusModuleCat.forget σ).map i), hi']
    exact ModuleCat.mono_as_hom'_subtype W
  have := (FrobeniusModuleCat.forget σ).mono_of_mono_map hi
  have : IsIso i := isIso_of_mono_of_ne_zero (by
    intro he
    have hh := congrArg (fun f : N ⟶ M => ((FrobeniusModuleCat.forget σ).map f).hom) he
    rw [hi', (FrobeniusModuleCat.forget σ).map_zero, ModuleCat.hom_zero] at hh
    exact hn ((Submodule.range_subtype W).symm.trans (LinearMap.range_eq_bot.mpr hh)))
  have hs := ModuleCat.range_eq_top_of_epi ((FrobeniusModuleCat.forget σ).map i)
  rw [hi'] at hs
  exact Submodule.range_subtype W |>.symm.trans hs

/-- A nonzero difference module whose only forward-invariant subspaces are zero and the whole
space is simple, in any dimension and for any field endomorphism. -/
theorem simple_of_forall_mapsTo_frobenius {K : Type*} [Field K] {σ : K →+* K}
    (M : FrobeniusModuleCat σ) (hM : ¬ Limits.IsZero M)
    (h : ∀ W : Submodule K M.carrier, Set.MapsTo M.frobenius W W → W = ⊥ ∨ W = ⊤) :
    Simple M := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.Flat.of_isField (Field.toIsField K) σ)
  constructor
  intro N f hf
  let F := FrobeniusModuleCat.forget σ
  constructor
  · intro hi he
    exact hM (Limits.IsZero.of_epi_eq_zero f he)
  · intro hn
    have hr : LinearMap.range f.hom.f.hom = ⊤ := by
      refine (h _ ?_).resolve_left ?_
      · rw [LinearMap.coe_range]
        exact Function.Semiconj.mapsTo_range (map_frobenius f)
      · intro hz
        exact hn (FrobeniusModuleCat.hom_ext (ModuleCat.hom_ext
          (LinearMap.range_eq_bot.mp hz)))
    have : Epi (F.map f) := (ModuleCat.epi_iff_range_eq_top _).mpr hr
    have := isIso_of_mono_of_epi (F.map f)
    exact isIso_of_reflects_iso f F

/-- A finite-dimensional difference module is simple exactly when it is nonzero
and its only forward-invariant subspaces are zero and the whole space. -/
theorem simple_iff {K : Type*} [Field K] {σ : K →+* K}
    (M : FrobeniusModuleCat σ) [FiniteDimensional K M.carrier] :
    Simple M ↔ ¬ Limits.IsZero M ∧
      ∀ W : Submodule K M.carrier, Set.MapsTo M.frobenius W W → W = ⊥ ∨ W = ⊤ := by
  refine ⟨fun _ ↦ ⟨Simple.not_isZero M, fun W hW ↦ ?_⟩,
    fun h ↦ M.simple_of_forall_mapsTo_frobenius h.1 h.2⟩
  exact or_iff_not_imp_left.mpr (M.eq_top_of_mapsTo_frobenius W hW)

end TauCeti.FrobeniusModuleCat
