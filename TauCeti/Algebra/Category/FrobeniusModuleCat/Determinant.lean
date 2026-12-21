/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExteriorPower
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.Dual

/-!
# Determinants of finite projective linearized Frobenius modules

For a finite projective linearized Frobenius module `M` over `(R, σ)` (of possibly varying local
rank), the determinant line `TauCeti.projectiveDeterminant R M.carrier` inherits a linearization
from `TauCeti.extendScalarsProjectiveDeterminantIso σ M.carrier` composed with the action of
`M.linearization` on determinant lines. This defines `TauCeti.FrobeniusModuleCat.det M`, which is
again finite projective and invertible over `R`.

This file establishes the standard API for `det`:

* compatibility with the inclusion `projectiveDeterminantOfExteriorPower` and projection
  `projectiveDeterminantComponent` on each rank piece, identifying `M.det` with `⋀ʳ M` in constant
  rank `r` (`detConstantRankIso`) and with `⋀^{finrank} M` for finite free carriers (`detFreeIso`);
* functoriality on equal-rank morphisms (`detMap`) and isomorphisms (`detIso`);
* comparisons for the tensor unit (`detTensorUnitIso`), duals (`detDualIso`), and scalar extension
  (`extendScalarsDetIso`).

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §2.1.1.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

section Def

variable {R : Type u} [CommRing R] {σ : R →+* R}
  (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier]

private lemma rankAtStalk_extendScalars_eq_of_linearization
    {R : Type u} [CommRing R] {σ : R →+* R} (M : FrobeniusModuleCat σ) :
    letI := σ.toAlgebra
    Module.rankAtStalk (R := R) ((ModuleCat.extendScalars σ).obj M.carrier) =
      Module.rankAtStalk (R := R) M.carrier :=
  Module.rankAtStalk_eq_of_equiv M.linearization.toLinearEquiv

/-- The determinant line of a finite projective linearized Frobenius module `M`, of possibly
varying local rank. Exposed so that its carrier reduces to `projectiveDeterminant R M.carrier`. -/
@[expose] noncomputable def det : FrobeniusModuleCat σ where
  carrier := ModuleCat.of R (projectiveDeterminant R M.carrier)
  linearization := by
    letI := σ.toAlgebra
    exact TauCeti.extendScalarsProjectiveDeterminantIso σ M.carrier ≪≫
      M.linearization.toLinearEquiv.projectiveDeterminantCongr.toModuleIso

/-- The underlying module of `M.det` is `projectiveDeterminant R M.carrier`. -/
@[simp]
theorem det_carrier : M.det.carrier = ModuleCat.of R (projectiveDeterminant R M.carrier) :=
  (rfl)

/-- The linearization of `M.det` is `extendScalarsProjectiveDeterminantIso` followed by the
determinant action of `M.linearization`. -/
theorem det_linearization_hom :
    letI := σ.toAlgebra
    M.det.linearization.hom =
      (TauCeti.extendScalarsProjectiveDeterminantIso σ M.carrier).hom ≫
        -- Delay elaboration until Lean knows the target M.det.carrier, definitionally
        -- the module of the projective determinant, and the extended source module.
        (by
          exact M.linearization.toLinearEquiv.projectiveDeterminantCongr.toModuleIso.hom) :=
  (rfl)

/-- The determinant of a finite projective linearized Frobenius module is finite projective. -/
theorem isFiniteProjective_det : isFiniteProjective σ M.det := by
  rw [isFiniteProjective_iff, det_carrier]
  exact ⟨inferInstanceAs (Module.Finite R (projectiveDeterminant R M.carrier)),
    inferInstanceAs (Module.Projective R (projectiveDeterminant R M.carrier))⟩

/-- The determinant module of a finite projective linearized Frobenius module is invertible. -/
instance instInvertibleDetCarrier : Module.Invertible R M.det.carrier := by
  rw [det_carrier]
  exact instInvertibleProjectiveDeterminant

private theorem det_linearization_hom_apply (t) :
    M.det.linearization.hom t =
      -- The expected type fixes the carrier of M.det before Lean unfolds it to
      -- projectiveDeterminant R M.carrier and identifies the scalar extensions.
      (by
        exact M.linearization.toLinearEquiv.projectiveDeterminantCongr
          ((TauCeti.extendScalarsProjectiveDeterminantIso σ M.carrier).hom t)) := by
  simp only [det_linearization_hom, LinearEquiv.toModuleIso_hom]
  exact ModuleCat.comp_apply _ _ t

omit [Module.Finite R M.carrier] [Module.Projective R M.carrier] in
private theorem exteriorPower_linearization_hom_apply (n : ℕ) (t) :
    ((exteriorPower σ n).obj M).linearization.hom t =
      ModuleCat.exteriorPower.map M.linearization.hom n
        ((TauCeti.extendScalarsExteriorPowerIso σ n M.carrier).hom t) := by
  rw [exteriorPower_linearization_hom]
  exact ModuleCat.comp_apply _ _ t

omit [Module.Finite R M.carrier] [Module.Projective R M.carrier] in
private theorem exteriorPower_frobenius_coe (n : ℕ) (x : ⋀[R]^n M.carrier) :
    ExteriorAlgebra.map M.linearization.toLinearEquiv.toLinearMap
        ((TauCeti.extendScalarsExteriorPowerIso σ n M.carrier).hom
          ((1 : R) ⊗ₜ x) : ⋀[R]^n ((ModuleCat.extendScalars σ).obj M.carrier)).val =
      (((exteriorPower σ n).obj M).frobenius x : ⋀[R]^n M.carrier).val :=
  (_root_.exteriorPower.coe_map M.linearization.hom.hom _).symm.trans
    (congrArg Subtype.val ((M.exteriorPower_linearization_hom_apply n _).symm.trans
      (frobenius_apply ((exteriorPower σ n).obj M) x).symm))

/-- Frobenius commutes with projection to the rank-`n` summand of `⋀ⁿ M` followed by
inclusion into the determinant. -/
@[simp]
theorem det_frobenius_projectiveDeterminantOfExteriorPower (n : ℕ) (x : ⋀[R]^n M.carrier) :
    M.det.frobenius (projectiveDeterminantOfExteriorPower n x) =
      projectiveDeterminantOfExteriorPower n (((exteriorPower σ n).obj M).frobenius x) := by
  have h1 :=
    TauCeti.extendScalarsProjectiveDeterminantIso_hom_tmul_ofExteriorPower σ n M.carrier 1 x
  refine (frobenius_apply M.det _).trans ((M.det_linearization_hom_apply _).trans ?_)
  refine (congrArg M.linearization.toLinearEquiv.projectiveDeterminantCongr h1).trans ?_
  apply Subtype.ext
  have hrid :=
    rankIdempotent_eq_of_rankAtStalk_eq (rankAtStalk_extendScalars_eq_of_linearization M) n
  refine (LinearEquiv.coe_projectiveDeterminantCongr_apply _ _).trans ?_
  refine (congrArg (ExteriorAlgebra.map M.linearization.toLinearEquiv.toLinearMap)
    (coe_projectiveDeterminantOfExteriorPower n _)).trans ((map_smul _ _ _).trans ?_)
  refine Eq.trans ?_ (coe_projectiveDeterminantOfExteriorPower n _).symm
  rw [hrid]
  exact congrArg (rankIdempotent R M.carrier n • ·)
    (M.exteriorPower_frobenius_coe n x)

/-- The degree-`n` component projection `M.det ⟶ ⋀ⁿ M` intertwines the Frobenii. -/
@[simp]
theorem projectiveDeterminantComponent_det_frobenius (n : ℕ)
    (x : projectiveDeterminant R M.carrier) :
    projectiveDeterminantComponent n (M.det.frobenius x) =
      ((exteriorPower σ n).obj M).frobenius (projectiveDeterminantComponent n x) := by
  have h1 := TauCeti.projectiveDeterminantComponent_extendScalarsProjectiveDeterminantIso_hom
    σ n M.carrier 1 x
  refine (congrArg (projectiveDeterminantComponent n)
    ((frobenius_apply M.det x).trans (M.det_linearization_hom_apply _))).trans ?_
  apply Subtype.ext
  have hrid := (rankIdempotent_eq_of_rankAtStalk_eq
    (rankAtStalk_extendScalars_eq_of_linearization M) n).symm
  rw [coe_projectiveDeterminantComponent, LinearEquiv.coe_projectiveDeterminantCongr_apply,
    hrid, ← map_smul, ← coe_projectiveDeterminantComponent]
  refine (congrArg (fun z : ⋀[R]^n ((ModuleCat.extendScalars σ).obj M.carrier) ↦
    ExteriorAlgebra.map M.linearization.toLinearEquiv.toLinearMap z.val) h1).trans ?_
  exact M.exteriorPower_frobenius_coe n _

/-- The canonical morphism `⋀ⁿ M ⟶ M.det` cutting out the rank-`n` locus. -/
noncomputable def projectiveDeterminantOfExteriorPowerHom (n : ℕ) :
    (exteriorPower σ n).obj M ⟶ M.det :=
  homMkOfFrobenius (ModuleCat.ofHom (projectiveDeterminantOfExteriorPower n))
    (fun x ↦ (M.det_frobenius_projectiveDeterminantOfExteriorPower n x).symm)

@[simp]
theorem projectiveDeterminantOfExteriorPowerHom_hom_f (n : ℕ) :
    (M.projectiveDeterminantOfExteriorPowerHom n).hom.f =
      ModuleCat.ofHom (projectiveDeterminantOfExteriorPower n) :=
  homMkOfFrobenius_hom_f _ _

/-- The canonical projection `M.det ⟶ ⋀ⁿ M` onto the rank-`n` locus. -/
noncomputable def projectiveDeterminantComponentHom (n : ℕ) :
    M.det ⟶ (exteriorPower σ n).obj M :=
  homMkOfFrobenius (ModuleCat.ofHom (projectiveDeterminantComponent n))
    (fun x ↦ M.projectiveDeterminantComponent_det_frobenius n x)

@[simp]
theorem projectiveDeterminantComponentHom_hom_f (n : ℕ) :
    (M.projectiveDeterminantComponentHom n).hom.f =
      ModuleCat.ofHom (projectiveDeterminantComponent n) :=
  homMkOfFrobenius_hom_f _ _

/-- When `M` has constant rank `r`, its determinant is canonically isomorphic to `⋀ʳ M`. -/
noncomputable def detConstantRankIso {r : ℕ}
    (hr : ∀ p, Module.rankAtStalk (R := R) M.carrier p = r) :
    M.det ≅ (exteriorPower σ r).obj M where
  hom := M.projectiveDeterminantComponentHom r
  inv := M.projectiveDeterminantOfExteriorPowerHom r
  hom_inv_id := hom_ext <| by
    rw [comp_hom_f, projectiveDeterminantComponentHom_hom_f,
      projectiveDeterminantOfExteriorPowerHom_hom_f, id_hom_f]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun (x : projectiveDeterminant R M.carrier) ↦
       (projectiveDeterminantOfExteriorPower_component r x).trans
      -- After removing the rank idempotent, the bundled identity evaluates to x.
      (by rw [rankIdempotent_eq_one_iff.mpr hr, one_smul]; rfl)
  inv_hom_id := hom_ext <| by
    rw [comp_hom_f, projectiveDeterminantOfExteriorPowerHom_hom_f,
      projectiveDeterminantComponentHom_hom_f, id_hom_f]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun (x : ⋀[R]^r M.carrier) ↦
       (projectiveDeterminantComponent_ofExteriorPower r x).trans
      -- The identity of the bundled exterior power is the identity on wedges.
      (by rw [rankIdempotent_eq_one_iff.mpr hr, one_smul]; rfl)

@[simp]
theorem detConstantRankIso_hom_hom_f {r : ℕ}
    (hr : ∀ p, Module.rankAtStalk (R := R) M.carrier p = r) :
    (M.detConstantRankIso hr).hom.hom.f = ModuleCat.ofHom (projectiveDeterminantComponent r) :=
  homMkOfFrobenius_hom_f _ _

@[simp]
theorem detConstantRankIso_inv_hom_f {r : ℕ}
    (hr : ∀ p, Module.rankAtStalk (R := R) M.carrier p = r) :
    (M.detConstantRankIso hr).inv.hom.f =
      ModuleCat.ofHom (projectiveDeterminantOfExteriorPower r) :=
  homMkOfFrobenius_hom_f _ _

end Def

section Free

variable {R : Type u} [CommRing R] {σ : R →+* R}
  (M : FrobeniusModuleCat σ) [Module.Free R M.carrier] [Module.Finite R M.carrier]

/-- A finite free linearized Frobenius module has its top exterior power as determinant. -/
noncomputable def detFreeIso :
    M.det ≅ (exteriorPower σ (Module.finrank R M.carrier)).obj M :=
  M.detConstantRankIso fun p ↦ by simp [Module.rankAtStalk_eq_finrank_of_free]

@[simp] theorem detFreeIso_hom_hom_f :
    M.detFreeIso.hom.hom.f =
      ModuleCat.ofHom (projectiveDeterminantComponent (Module.finrank R M.carrier)) :=
  M.detConstantRankIso_hom_hom_f _

@[simp] theorem detFreeIso_inv_hom_f :
    M.detFreeIso.inv.hom.f =
      ModuleCat.ofHom (projectiveDeterminantOfExteriorPower (Module.finrank R M.carrier)) :=
  M.detConstantRankIso_inv_hom_f _

end Free

section Functoriality

variable {R : Type u} [CommRing R] {σ : R →+* R}
  {M N P : FrobeniusModuleCat σ}
  [Module.Finite R M.carrier] [Module.Projective R M.carrier]
  [Module.Finite R N.carrier] [Module.Projective R N.carrier]
  [Module.Finite R P.carrier] [Module.Projective R P.carrier]

/-- The induced morphism on determinant lines of a morphism between finite projective linearized
Frobenius modules of equal local rank. -/
noncomputable def detMap (f : M ⟶ N)
    (h : Module.rankAtStalk (R := R) M.carrier = Module.rankAtStalk (R := R) N.carrier) :
    M.det ⟶ N.det :=
  homMk (ModuleCat.ofHom (f.hom.f.hom.projectiveDeterminantMap h)) <| by
    dsimp only [det, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc,
      TauCeti.extendScalarsProjectiveDeterminantIso_hom_naturality σ f.hom.f h,
      Category.assoc, Category.assoc]
    congr 1
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
      ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_projectiveDeterminantCongr_apply,
      LinearMap.coe_projectiveDeterminantMap_apply, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map]
    -- The horizontal square is stated in ModuleCat, but the exterior map uses linear maps.
    rw [show N.linearization.toLinearEquiv.toLinearMap.comp
        ((ModuleCat.extendScalars σ).map f.hom.f).hom =
      f.hom.f.hom.comp M.linearization.toLinearEquiv.toLinearMap from
      congrArg ModuleCat.Hom.hom f.hom.h]

@[simp]
theorem detMap_hom_f (f : M ⟶ N)
    (h : Module.rankAtStalk (R := R) M.carrier = Module.rankAtStalk (R := R) N.carrier) :
    (detMap f h).hom.f = ModuleCat.ofHom (f.hom.f.hom.projectiveDeterminantMap h) :=
  homMk_hom_f _ _

/-- The determinant map commutes with projection onto each rank component. -/
@[reassoc] theorem detMap_comp_projectiveDeterminantComponentHom (f : M ⟶ N)
    (h : Module.rankAtStalk (R := R) M.carrier = Module.rankAtStalk N.carrier) (n : ℕ) :
    detMap f h ≫ N.projectiveDeterminantComponentHom n =
      M.projectiveDeterminantComponentHom n ≫ (exteriorPower σ n).map f := by
  apply hom_ext
  rw [comp_hom_f, comp_hom_f, detMap_hom_f, projectiveDeterminantComponentHom_hom_f,
    projectiveDeterminantComponentHom_hom_f, exteriorPower_map_hom_f]
  exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    LinearMap.projectiveDeterminantComponent_projectiveDeterminantMap f.hom.f.hom h n x

/-- The determinant map commutes with the maps from exterior powers. -/
@[reassoc] theorem projectiveDeterminantOfExteriorPowerHom_comp_detMap (f : M ⟶ N)
    (h : Module.rankAtStalk (R := R) M.carrier = Module.rankAtStalk N.carrier) (n : ℕ) :
    M.projectiveDeterminantOfExteriorPowerHom n ≫ detMap f h =
      (exteriorPower σ n).map f ≫ N.projectiveDeterminantOfExteriorPowerHom n := by
  apply hom_ext
  rw [comp_hom_f, comp_hom_f, detMap_hom_f, projectiveDeterminantOfExteriorPowerHom_hom_f,
    projectiveDeterminantOfExteriorPowerHom_hom_f, exteriorPower_map_hom_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (x : ⋀[R]^n M.carrier)
  apply Subtype.ext
  -- Identify the bundled maps on carriers with the underlying exterior algebra maps.
  change (f.hom.f.hom.projectiveDeterminantMap h (projectiveDeterminantOfExteriorPower n x) :
    ExteriorAlgebra R N.carrier) =
      (projectiveDeterminantOfExteriorPower n (_root_.exteriorPower.map n f.hom.f.hom x) :
        ExteriorAlgebra R N.carrier)
  rw [LinearMap.coe_projectiveDeterminantMap_apply, coe_projectiveDeterminantOfExteriorPower,
    coe_projectiveDeterminantOfExteriorPower, map_smul, _root_.exteriorPower.coe_map,
    rankIdempotent_eq_of_rankAtStalk_eq h]

/-- At constant rank the determinant comparison is natural in morphisms. -/
@[reassoc] theorem detConstantRankIso_hom_naturality (f : M ⟶ N) {r : ℕ}
    (hM : ∀ p, Module.rankAtStalk (R := R) M.carrier p = r)
    (hN : ∀ p, Module.rankAtStalk (R := R) N.carrier p = r) :
    detMap f (funext fun p ↦ (hM p).trans (hN p).symm) ≫ (N.detConstantRankIso hN).hom =
      (M.detConstantRankIso hM).hom ≫ (exteriorPower σ r).map f :=
  detMap_comp_projectiveDeterminantComponentHom f _ r

@[simp]
theorem detMap_id (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier]
    [Module.Projective R M.carrier] : detMap (𝟙 M) rfl = 𝟙 M.det :=
  hom_ext <| ModuleCat.hom_ext <| by
    rw [detMap_hom_f, id_hom_f]; exact LinearMap.projectiveDeterminantMap_id

theorem detMap_comp (f : M ⟶ N) (g : N ⟶ P)
    (hf : Module.rankAtStalk (R := R) M.carrier = Module.rankAtStalk (R := R) N.carrier)
    (hg : Module.rankAtStalk (R := R) N.carrier = Module.rankAtStalk (R := R) P.carrier) :
    detMap (f ≫ g) (hf.trans hg) = detMap f hf ≫ detMap g hg :=
  hom_ext <| (detMap_hom_f (f ≫ g) _).trans <|
    (congrArg ModuleCat.ofHom <|
      LinearMap.projectiveDeterminantMap_comp g.hom.f.hom f.hom.f.hom hg hf).trans <|
      (congrArg₂ (· ≫ ·) (detMap_hom_f f hf).symm (detMap_hom_f g hg).symm).trans
        (comp_hom_f _ _).symm

/-- An isomorphism of finite projective linearized Frobenius modules induces an isomorphism on
their determinant lines. -/
noncomputable def detIso (e : M ≅ N) : M.det ≅ N.det where
  hom := detMap e.hom (Module.rankAtStalk_eq_of_equiv ((forget σ).mapIso e).toLinearEquiv)
  inv := detMap e.inv (Module.rankAtStalk_eq_of_equiv ((forget σ).mapIso e.symm).toLinearEquiv)
  hom_inv_id := by rw [← detMap_comp, Iso.hom_inv_id, detMap_id]
  inv_hom_id := by rw [← detMap_comp, Iso.inv_hom_id, detMap_id]

@[simp]
theorem detIso_hom_hom_f (e : M ≅ N) : (detIso e).hom.hom.f =
    ModuleCat.ofHom (e.hom.hom.f.hom.projectiveDeterminantMap
      (Module.rankAtStalk_eq_of_equiv ((forget σ).mapIso e).toLinearEquiv)) := homMk_hom_f _ _

@[simp]
theorem detIso_inv_hom_f (e : M ≅ N) : (detIso e).inv.hom.f =
    ModuleCat.ofHom (e.inv.hom.f.hom.projectiveDeterminantMap
      (Module.rankAtStalk_eq_of_equiv ((forget σ).mapIso e.symm).toLinearEquiv)) := homMk_hom_f _ _

/-- `detIso` sends the identity isomorphism to the identity on the determinant. -/
@[simp] theorem detIso_refl (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    detIso (Iso.refl M) = Iso.refl M.det :=
  Iso.ext (detMap_id M)

/-- `detIso` preserves composition of isomorphisms. -/
@[simp] theorem detIso_trans {M N P : FrobeniusModuleCat σ}
    [Module.Finite R M.carrier] [Module.Projective R M.carrier]
    [Module.Finite R N.carrier] [Module.Projective R N.carrier]
    [Module.Finite R P.carrier] [Module.Projective R P.carrier]
    (e₁ : M ≅ N) (e₂ : N ≅ P) :
    detIso (e₁ ≪≫ e₂) = detIso e₁ ≪≫ detIso e₂ :=
  Iso.ext <| detMap_comp e₁.hom e₂.hom
    (Module.rankAtStalk_eq_of_equiv ((forget σ).mapIso e₁).toLinearEquiv)
    (Module.rankAtStalk_eq_of_equiv ((forget σ).mapIso e₂).toLinearEquiv)

/-- `detIso` sends the inverse isomorphism to the inverse on determinant lines. -/
@[simp] theorem detIso_symm (e : M ≅ N) : detIso e.symm = (detIso e).symm :=
  Iso.ext rfl

end Functoriality

section Comparisons

variable {R : Type u} [CommRing R] {σ : R →+* R}

/-- The determinant of the tensor unit `(R, σ)` is canonically isomorphic to `(R, σ)`. -/
noncomputable def detTensorUnitIso (σ : R →+* R) :
    (𝟙_ (FrobeniusModuleCat σ)).det ≅ 𝟙_ (FrobeniusModuleCat σ) :=
  detConstantRankIso (𝟙_ (FrobeniusModuleCat σ)) (r := 1)
    (fun p ↦ by
      have := p.nontrivial
      exact congrFun (Module.rankAtStalk_self (R := R)) p) ≪≫
    (exteriorPowerOneIso σ).app (𝟙_ (FrobeniusModuleCat σ))

@[simp] theorem detTensorUnitIso_hom_hom_f (σ : R →+* R) :
    (detTensorUnitIso σ).hom.hom.f = ModuleCat.ofHom (projectiveDeterminantComponent 1) ≫
      (ModuleCat.exteriorPower.iso₁ (𝟙_ (FrobeniusModuleCat σ)).carrier).hom := by
  simp only [detTensorUnitIso, Iso.trans_hom, comp_hom_f, Iso.app_hom,
    exteriorPowerOneIso_hom_app_hom_f]
  exact congrArg (· ≫ _) (detConstantRankIso_hom_hom_f _ _)

@[simp] theorem detTensorUnitIso_inv_hom_f (σ : R →+* R) :
    (detTensorUnitIso σ).inv.hom.f =
      (ModuleCat.exteriorPower.iso₁ (𝟙_ (FrobeniusModuleCat σ)).carrier).inv ≫
        ModuleCat.ofHom (projectiveDeterminantOfExteriorPower 1) := by
  simp only [detTensorUnitIso, Iso.trans_inv, comp_hom_f, Iso.app_inv,
    exteriorPowerOneIso_inv_app_hom_f]
  exact congrArg (_ ≫ ·) (detConstantRankIso_inv_hom_f _ _)

private theorem projectiveDeterminantComponent_extendScalars_frobenius
    {S : Type u} [CommRing S] {σ' : S →+* S} (f : R →+* S) (h : f.comp σ = σ'.comp f)
    (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier]
    (n : ℕ) (x : projectiveDeterminant R M.carrier) :
    projectiveDeterminantComponent n
        ((TauCeti.extendScalarsProjectiveDeterminantIso f M.carrier).hom
          ((1 : S) ⊗ₜ[R, f] M.det.frobenius x)) =
      projectiveDeterminantComponent n
        (((extendScalars f h).obj M).det.frobenius
          ((TauCeti.extendScalarsProjectiveDeterminantIso f M.carrier).hom
            ((1 : S) ⊗ₜ[R, f] x))) := by
  have hL := TauCeti.projectiveDeterminantComponent_extendScalarsProjectiveDeterminantIso_hom
    f n M.carrier 1 (M.det.frobenius x)
  have hR := TauCeti.projectiveDeterminantComponent_extendScalarsProjectiveDeterminantIso_hom
    f n M.carrier 1 x
  have hm := map_frobenius (extendScalarsExteriorPowerIso f h n M).hom
    ((1 : S) ⊗ₜ[R, f] projectiveDeterminantComponent n x)
  rw [extendScalarsExteriorPowerIso_hom_hom_f] at hm
  have hmap := (congrArg (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).hom
    ((extendScalars_frobenius_tmul f h ((exteriorPower σ n).obj M) 1 _).trans
      (congrArg (· ⊗ₜ[R, f] _) (map_one σ')))).symm.trans hm
  refine hL.trans <| (congrArg (fun z ↦ (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).hom
    ((1 : S) ⊗ₜ[R, f] z)) (projectiveDeterminantComponent_det_frobenius M n x)).trans <|
    hmap.trans <| (congrArg (((exteriorPower σ' n).obj ((extendScalars f h).obj M)).frobenius)
      hR.symm).trans
      (projectiveDeterminantComponent_det_frobenius ((extendScalars f h).obj M) n _).symm

/-- Extension of scalars commutes with the determinant line of a finite projective linearized
Frobenius module. -/
noncomputable def extendScalarsDetIso {S : Type u} [CommRing S] {σ' : S →+* S}
    (f : R →+* S) (h : f.comp σ = σ'.comp f)
    (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (extendScalars f h).obj M.det ≅ ((extendScalars f h).obj M).det := by
  refine isoMkOfFrobenius (TauCeti.extendScalarsProjectiveDeterminantIso f M.carrier)
    (map_extendScalars_frobenius f h (M := M.det) (N := ((extendScalars f h).obj M).det)
      (TauCeti.extendScalarsProjectiveDeterminantIso f M.carrier).hom fun x ↦ ?_)
  exact projectiveDeterminant.ext_component fun n ↦
    projectiveDeterminantComponent_extendScalars_frobenius f h M n x

@[simp]
theorem extendScalarsDetIso_hom_hom_f {S : Type u} [CommRing S] {σ' : S →+* S}
    (f : R →+* S) (h : f.comp σ = σ'.comp f)
    (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (extendScalarsDetIso f h M).hom.hom.f =
      (TauCeti.extendScalarsProjectiveDeterminantIso f M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f _ _

@[simp]
theorem extendScalarsDetIso_inv_hom_f {S : Type u} [CommRing S] {σ' : S →+* S}
    (f : R →+* S) (h : f.comp σ = σ'.comp f)
    (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (extendScalarsDetIso f h M).inv.hom.f =
      (TauCeti.extendScalarsProjectiveDeterminantIso f M.carrier).inv :=
  isoMkOfFrobenius_inv_hom_f _ _

section Naturality

variable {S : Type u} [CommRing S] {τ : S →+* S}
  (f : R →+* S) (hf : f.comp σ = τ.comp f)
  {M N : FrobeniusModuleCat σ}
  [Module.Finite R M.carrier] [Module.Projective R M.carrier]
  [Module.Finite R N.carrier] [Module.Projective R N.carrier]

/-- Determinant base change is natural for morphisms between modules of equal local ranks. -/
@[reassoc] theorem extendScalarsDetIso_hom_naturality (g : M ⟶ N)
    (h : Module.rankAtStalk (R := R) M.carrier = Module.rankAtStalk N.carrier) :
    (extendScalars f hf).map (detMap g h) ≫ (extendScalarsDetIso f hf N).hom =
      (extendScalarsDetIso f hf M).hom ≫ detMap ((extendScalars f hf).map g)
        (Module.rankAtStalk_extendScalars_obj_eq f M.carrier N.carrier h) := by
  apply hom_ext
  simp only [comp_hom_f, extendScalars_map_hom_f, detMap_hom_f, extendScalarsDetIso_hom_hom_f]
  -- The target rank equality is transported through the extended module carrier.
  rw [detMap_hom_f (h := Module.rankAtStalk_extendScalars_obj_eq f M.carrier N.carrier h),
    extendScalars_map_hom_f]
  exact TauCeti.extendScalarsProjectiveDeterminantIso_hom_naturality f g.hom.f h

/-- Determinant base change is natural in isomorphisms. -/
@[reassoc] theorem extendScalarsDetIso_hom_naturality_iso (e : M ≅ N) :
    (extendScalars f hf).map (detIso e).hom ≫ (extendScalarsDetIso f hf N).hom =
      (extendScalarsDetIso f hf M).hom ≫ (detIso ((extendScalars f hf).mapIso e)).hom :=
  extendScalarsDetIso_hom_naturality f hf e.hom
    (Module.rankAtStalk_eq_of_equiv ((forget σ).mapIso e).toLinearEquiv)

end Naturality

/-- The determinant of the dual is canonically isomorphic to the dual of the determinant. -/
noncomputable def detDualIso (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    M.dual.det ≅ M.det.dual := by
  refine isoMkOfFrobenius (projectiveDeterminantDualEquiv R M.carrier).toModuleIso fun φ ↦ ?_
  refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe M.det.frobenius_dual) _).symm
  refine M.det.eq_dualFrobenius_iff.mpr fun x ↦ ?_
  refine (projectiveDeterminantDualEquiv_apply (M.dual.det.frobenius φ)
      (M.det.frobenius x)).trans <|
    Eq.trans ?_ (congrArg σ (projectiveDeterminantDualEquiv_apply φ x)).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  -- The carrier of M.dual.det reduces to the determinant of the dual module
  -- only after unfolding the bundled dual, beyond the transparency used by rw.
  erw [projectiveDeterminantComponent_det_frobenius M.dual n φ,
    projectiveDeterminantComponent_det_frobenius M n x]
  have hf := map_frobenius (exteriorPowerDualIso M n).hom (projectiveDeterminantComponent n φ)
  have hval := congrArg (fun l : Module.Dual R (((exteriorPower σ n).obj M).carrier) ↦
    l (((exteriorPower σ n).obj M).frobenius (projectiveDeterminantComponent n x))) hf
  rw [exteriorPowerDualIso_hom_hom_f, frobenius_dual] at hval
  rw [← _root_.exteriorPower.coe_pairingDualEquiv]
  exact hval.trans (dualFrobenius_apply_frobenius ((exteriorPower σ n).obj M) _ _)

@[simp]
theorem detDualIso_hom_hom_f (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (detDualIso M).hom.hom.f = (projectiveDeterminantDualEquiv R M.carrier).toModuleIso.hom :=
  isoMkOfFrobenius_hom_hom_f _ _

@[simp]
theorem detDualIso_inv_hom_f (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (detDualIso M).inv.hom.f = (projectiveDeterminantDualEquiv R M.carrier).toModuleIso.inv :=
  isoMkOfFrobenius_inv_hom_f _ _

end Comparisons

section DeterminantSquare

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* R} {τ : S →+* S} {υ : T →+* T}
  (f : R →+* S) (hf : f.comp σ = τ.comp f)
  (g : S →+* T) (hg : g.comp τ = υ.comp g)

private theorem exteriorPowerBaseChange_comp_aux (M : ModuleCat.{u} R) (n : ℕ)
    (x : M.exteriorPower n) :
    exteriorPowerBaseChange g n _ (exteriorPowerBaseChange f n M x) =
      ModuleCat.exteriorPower.map ((ModuleCat.extendScalarsComp f g).hom.app M) n
        (exteriorPowerBaseChange (g.comp f) n M x) := by
  let P (y : M.exteriorPower n) := exteriorPowerBaseChange g n _ (exteriorPowerBaseChange f n M y) =
    ModuleCat.exteriorPower.map ((ModuleCat.extendScalarsComp f g).hom.app M) n
      (exteriorPowerBaseChange (g.comp f) n M y)
  change P x
  have span : ∀ y : M.exteriorPower n,
      y ∈ Submodule.span R
        (Set.range (fun m : Fin n → M ↦ ModuleCat.exteriorPower.mk (M := M) m)) :=
    fun y ↦ _root_.exteriorPower.mem_span_ιMulti (R := R) (M := M) (n := n) y
  refine Submodule.span_induction (p := fun y _ ↦ P y) ?_ ?_ ?_ ?_ (span x)
  · rintro _ ⟨m, rfl⟩
    simp only [P, exteriorPowerBaseChange_mk]
    refine (exteriorPowerBaseChange_mk g n ((ModuleCat.extendScalars f).obj M)
      (fun i ↦ (1 : S) ⊗ₜ[R,f] m i)).trans ?_
    symm
    refine (ModuleCat.exteriorPower.map_mk ((ModuleCat.extendScalarsComp f g).hom.app M)
      (fun i ↦ (1 : T) ⊗ₜ[R,g.comp f] m i)).trans ?_
    exact congrArg (ModuleCat.exteriorPower.mk (M := (ModuleCat.extendScalars g).obj
      ((ModuleCat.extendScalars f).obj M))) (funext fun i ↦
        ModuleCat.extendScalarsComp_hom_app_one_tmul f g M (m i))
  · simp [P]
  · intro a b _ _ ha hb
    simp only [P] at *
    simp only [map_add, ha, hb]
  · intro a b _ hb
    simp only [P] at *
    simp only [map_smulₛₗ, RingHom.id_apply, RingHom.comp_apply, hb]

private noncomputable def detUnit (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (x : projectiveDeterminant R M) : projectiveDeterminant S ((ModuleCat.extendScalars f).obj M) :=
  (extendScalarsProjectiveDeterminantIso f M).hom ((1 : S) ⊗ₜ[R,f] x)

private theorem component_one (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (n : ℕ) (x : projectiveDeterminant R M) :
    projectiveDeterminantComponent n (detUnit f M x) =
    exteriorPowerBaseChange f n M (projectiveDeterminantComponent n x) :=
  by
    have h := projectiveDeterminantComponent_extendScalarsProjectiveDeterminantIso_hom f n M 1 x
    have e := exteriorPowerBaseChange_apply f n M (projectiveDeterminantComponent n x)
    exact h.trans e.symm

private theorem comp_on_generators
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S} {P Q : ModuleCat.{u} T}
    (a : (ModuleCat.extendScalars f).obj M ⟶ N)
    (b : (ModuleCat.extendScalars g).obj N ⟶ P)
    (c : (ModuleCat.extendScalars (g.comp f)).obj M ⟶ Q) (d : Q ⟶ P)
    (h : ∀ x : M, b ((1 : T) ⊗ₜ[S,g] a ((1 : S) ⊗ₜ[R,f] x)) =
      d (c ((1 : T) ⊗ₜ[R,g.comp f] x))) :
    (ModuleCat.extendScalarsComp f g).hom.app M ≫ (ModuleCat.extendScalars g).map a ≫ b =
      c ≫ d := by
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  have h1 := congrArg (fun z ↦ b ((ModuleCat.extendScalars g).map a z))
    (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M x)
  have h2 := congrArg b (ModuleCat.ExtendScalars.map_tmul g a 1 ((1 : S) ⊗ₜ[R,f] x))
  exact h1.trans (h2.trans (h x))

private theorem component_map {A B : ModuleCat.{u} T}
    [Module.Finite T A] [Module.Projective T A] [Module.Finite T B] [Module.Projective T B]
    (e : A ⟶ B) (h : Module.rankAtStalk (R := T) A = Module.rankAtStalk B)
    (n : ℕ) (y : projectiveDeterminant T A) :
    ModuleCat.exteriorPower.map e n (projectiveDeterminantComponent n y) =
      projectiveDeterminantComponent n (e.hom.projectiveDeterminantMap h y) :=
  (LinearMap.projectiveDeterminantComponent_projectiveDeterminantMap e.hom h n y).symm

private theorem det_comp_aux (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (h : Module.rankAtStalk (R := T) ((ModuleCat.extendScalars (g.comp f)).obj M) =
      Module.rankAtStalk ((ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M))) :
    (ModuleCat.extendScalarsComp f g).hom.app (ModuleCat.of R (projectiveDeterminant R M)) ≫
      (ModuleCat.extendScalars g).map (extendScalarsProjectiveDeterminantIso f M).hom ≫
      (extendScalarsProjectiveDeterminantIso g ((ModuleCat.extendScalars f).obj M)).hom =
    (extendScalarsProjectiveDeterminantIso (g.comp f) M).hom ≫
      ModuleCat.ofHom (LinearMap.projectiveDeterminantMap (Q := (ModuleCat.extendScalars g).obj
        ((ModuleCat.extendScalars f).obj M))
          ((ModuleCat.extendScalarsComp f g).hom.app M).hom h) := by
  refine comp_on_generators f g _ _ _ _ fun x ↦ ?_
  let N := (ModuleCat.extendScalars f).obj M
  refine projectiveDeterminant.ext_component fun n ↦ ?_
  have h3 := component_one g N n (detUnit f M x)
  let e : (ModuleCat.extendScalars (g.comp f)).obj M ⟶
      (ModuleCat.extendScalars g).obj N := (ModuleCat.extendScalarsComp f g).hom.app M
  let y := detUnit (g.comp f) M x
  have h4 := component_map (A := (ModuleCat.extendScalars (g.comp f)).obj M)
    (B := (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M))
    e h n y
  have h5 := (congrArg (exteriorPowerBaseChange g n N)
    (component_one f M n x))
  have h6 := (exteriorPowerBaseChange_comp_aux f g M n (projectiveDeterminantComponent n x))
  have h7 := congrArg (ModuleCat.exteriorPower.map ((ModuleCat.extendScalarsComp f g).hom.app M) n)
    (component_one (g.comp f) M n x).symm
  exact h3.trans (h5.trans (h6.trans (h7.trans h4)))

private theorem extendScalarsDetIso_comp_aux (hgf : (g.comp f).comp σ = υ.comp (g.comp f))
    (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (extendScalarsComp f hf g hg hgf).hom.app M.det ≫
      (extendScalars g hg).map (extendScalarsDetIso f hf M).hom ≫
      (extendScalarsDetIso g hg ((extendScalars f hf).obj M)).hom =
    (extendScalarsDetIso (g.comp f) hgf M).hom ≫
      (detIso (N := (extendScalars g hg).obj ((extendScalars f hf).obj M))
        ((extendScalarsComp f hf g hg hgf).app M)).hom := by
  apply hom_ext
  simp only [comp_hom_f, extendScalarsComp_hom_app_hom_f, extendScalars_map_hom_f,
    extendScalarsDetIso_hom_hom_f, detIso_hom_hom_f, Iso.app_hom]
  exact det_comp_aux f g M.carrier _

private theorem det_congr {f' : R →+* S} (hf' : f'.comp σ = τ.comp f') (e : f = f')
    (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    let E := eqToIso (extendScalars_congr (hf := hf) (hg := hf') e)
    E.hom.app M.det ≫ (extendScalarsDetIso f' hf' M).hom =
      (extendScalarsDetIso f hf M).hom ≫ (detIso (E.app M)).hom := by
  subst f'
  change 𝟙 _ ≫ _ = _ ≫ (detIso (Iso.refl ((extendScalars f hf).obj M))).hom
  rw [detIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]

variable {R' S' : Type u} [CommRing R'] [CommRing S']
  {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {hi : i.comp σ = σ'.comp i}
  {j : S →+* S'} {hj : j.comp τ = τ'.comp j}

/-- The two iterated determinant comparisons agree around a commuting square. -/
theorem extendScalarsDetIso_square (hsq : f'.comp i = j.comp f)
    (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    let E := extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq
    E.hom.app M.det ≫ (extendScalars j hj).map (extendScalarsDetIso f hf M).hom ≫
      (extendScalarsDetIso j hj ((extendScalars f hf).obj M)).hom =
    (extendScalars f' hf').map (extendScalarsDetIso i hi M).hom ≫
      (extendScalarsDetIso f' hf' ((extendScalars i hi).obj M)).hom ≫
        (detIso (M := (extendScalars f' hf').obj ((extendScalars i hi).obj M))
          (N := (extendScalars j hj).obj ((extendScalars f hf).obj M)) (E.app M)).hom := by
  let A := extendScalarsComp i hi f' hf' (RingHom.comp_intertwines hi hf')
  let B := extendScalarsComp f hf j hj (RingHom.comp_intertwines hf hj)
  let C := eqToIso (extendScalars_congr (hf := RingHom.comp_intertwines hi hf')
    (hg := RingHom.comp_intertwines hf hj) hsq)
  intro E
  have he (X : FrobeniusModuleCat σ) :
      A.app X ≪≫ E.app X = C.app X ≪≫ B.app X := by
    apply Iso.ext
    simp only [E, extendScalarsSquareIso_hom_app, Iso.trans_hom, Iso.app_hom,
      A, B, C, eqToIso.hom, eqToHom_app, Iso.hom_inv_id_app_assoc]
  apply (cancel_epi (A.app M.det).hom).mp
  have heh := congrArg Iso.hom (he M.det)
  simp only [Iso.trans_hom, Iso.app_hom] at heh
  rw [Iso.app_hom, ← Category.assoc, heh, Category.assoc]
  dsimp only [B, C, A]
  rw [extendScalarsDetIso_comp_aux, ← Category.assoc, det_congr _ _ _ hsq]
  rw [← Category.assoc _ (extendScalarsDetIso f' hf' _).hom, ← Category.assoc,
    extendScalarsDetIso_comp_aux, Category.assoc, Category.assoc]
  have hd := congrArg (fun e ↦ (detIso
    (M := (extendScalars (f'.comp i) (RingHom.comp_intertwines hi hf')).obj M)
    (N := (extendScalars j hj).obj ((extendScalars f hf).obj M)) e).hom) (he M)
  let : Module.Finite S' (((extendScalars i hi ⋙ extendScalars f' hf').obj M).carrier) :=
    inferInstanceAs (Module.Finite S' ((extendScalars f' hf').obj
      ((extendScalars i hi).obj M)).carrier)
  let : Module.Projective S' (((extendScalars i hi ⋙ extendScalars f' hf').obj M).carrier) :=
    inferInstanceAs (Module.Projective S' ((extendScalars f' hf').obj
      ((extendScalars i hi).obj M)).carrier)
  simp only [detIso_trans, Iso.trans_hom] at hd
  exact congrArg ((extendScalarsDetIso (f'.comp i) (RingHom.comp_intertwines hi hf') M).hom ≫ ·)
    hd.symm

end DeterminantSquare

end TauCeti.FrobeniusModuleCat
