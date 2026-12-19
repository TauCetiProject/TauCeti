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
  rank `r` (`detConstantRankIso`) and with `⋀^{finrank} M` over a field (`detFieldIso`);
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
    haveI := ModuleCat.finite_extendScalars_obj σ M.carrier
    haveI := ModuleCat.projective_extendScalars_obj σ M.carrier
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
        (by
          haveI := ModuleCat.finite_extendScalars_obj σ M.carrier
          haveI := ModuleCat.projective_extendScalars_obj σ M.carrier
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
      (by
        have := ModuleCat.finite_extendScalars_obj σ M.carrier
        have := ModuleCat.projective_extendScalars_obj σ M.carrier
        exact M.linearization.toLinearEquiv.projectiveDeterminantCongr
          ((TauCeti.extendScalarsProjectiveDeterminantIso σ M.carrier).hom t)) := by
  rw [det_linearization_hom]; rfl

omit [Module.Finite R M.carrier] [Module.Projective R M.carrier] in
private theorem exteriorPower_linearization_hom_apply (n : ℕ) (t) :
    ((exteriorPower σ n).obj M).linearization.hom t =
      ModuleCat.exteriorPower.map M.linearization.hom n
        ((TauCeti.extendScalarsExteriorPowerIso σ n M.carrier).hom t) := by
  rw [exteriorPower_linearization_hom]; rfl

/-- The Frobenius of `M.det` commutes with the inclusion `projectiveDeterminantOfExteriorPower n`
from `⋀ⁿ M`. -/
@[simp]
theorem det_frobenius_ofExteriorPower (n : ℕ) (x : ⋀[R]^n M.carrier) :
    M.det.frobenius (projectiveDeterminantOfExteriorPower n x) =
      projectiveDeterminantOfExteriorPower n (((exteriorPower σ n).obj M).frobenius x) := by
  have := ModuleCat.finite_extendScalars_obj σ M.carrier
  have := ModuleCat.projective_extendScalars_obj σ M.carrier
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
    ((_root_.exteriorPower.coe_map M.linearization.hom.hom _).symm.trans
      (congrArg Subtype.val ((M.exteriorPower_linearization_hom_apply n _).symm.trans
        (frobenius_apply ((exteriorPower σ n).obj M) x).symm)))

/-- The degree-`n` component projection `M.det ⟶ ⋀ⁿ M` intertwines the Frobenii. -/
@[simp]
theorem projectiveDeterminantComponent_det_frobenius (n : ℕ)
    (x : projectiveDeterminant R M.carrier) :
    projectiveDeterminantComponent n (M.det.frobenius x) =
      ((exteriorPower σ n).obj M).frobenius (projectiveDeterminantComponent n x) := by
  have := ModuleCat.finite_extendScalars_obj σ M.carrier
  have := ModuleCat.projective_extendScalars_obj σ M.carrier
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
  exact (_root_.exteriorPower.coe_map M.linearization.hom.hom _).symm.trans
    (congrArg Subtype.val ((M.exteriorPower_linearization_hom_apply n _).symm.trans
      (frobenius_apply ((exteriorPower σ n).obj M) _).symm))

/-- The canonical morphism `⋀ⁿ M ⟶ M.det` cutting out the rank-`n` locus. -/
noncomputable def projectiveDeterminantOfExteriorPowerHom (n : ℕ) :
    (exteriorPower σ n).obj M ⟶ M.det :=
  homMkOfFrobenius (ModuleCat.ofHom (projectiveDeterminantOfExteriorPower n))
    (fun x ↦ (M.det_frobenius_ofExteriorPower n x).symm)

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
  hom_inv_id := hom_ext <|
    (comp_hom_f _ _).trans <|
      (congrArg₂ (· ≫ ·) (projectiveDeterminantComponentHom_hom_f M r)
        (projectiveDeterminantOfExteriorPowerHom_hom_f M r)).trans <|
        (ModuleCat.hom_ext <| LinearMap.ext fun (x : projectiveDeterminant R M.carrier) ↦ by
          have h1 : rankIdempotent R M.carrier r = 1 := rankIdempotent_eq_one_iff.mpr hr
          -- Unfold the module-category hom composition to apply the round-trip lemma.
          change projectiveDeterminantOfExteriorPower r (projectiveDeterminantComponent r x) = x
          rw [projectiveDeterminantOfExteriorPower_component, h1, one_smul]).trans
          (id_hom_f M.det).symm
  inv_hom_id := hom_ext <|
    (comp_hom_f _ _).trans <|
      (congrArg₂ (· ≫ ·) (projectiveDeterminantOfExteriorPowerHom_hom_f M r)
        (projectiveDeterminantComponentHom_hom_f M r)).trans <|
        (ModuleCat.hom_ext <| LinearMap.ext fun (x : ⋀[R]^r M.carrier) ↦ by
          have h1 : rankIdempotent R M.carrier r = 1 := rankIdempotent_eq_one_iff.mpr hr
          -- Unfold the module-category hom composition to apply the round-trip lemma.
          change projectiveDeterminantComponent r (projectiveDeterminantOfExteriorPower r x) = x
          rw [projectiveDeterminantComponent_ofExteriorPower, h1, one_smul]).trans
          (id_hom_f ((exteriorPower σ r).obj M)).symm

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

section Field

variable {K : Type u} [Field K] {σ : K →+* K}
  (M : FrobeniusModuleCat σ) [FiniteDimensional K M.carrier]

/-- Over a field, the determinant of a finite-dimensional difference module is its top exterior
power `⋀^{finrank} M`. -/
noncomputable def detFieldIso :
    M.det ≅ (exteriorPower σ (Module.finrank K M.carrier)).obj M :=
  M.detConstantRankIso fun p ↦ by simp [Module.rankAtStalk_eq_finrank_of_free]

end Field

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
    rw [show N.linearization.toLinearEquiv.toLinearMap.comp
        ((ModuleCat.extendScalars σ).map f.hom.f).hom =
      f.hom.f.hom.comp M.linearization.toLinearEquiv.toLinearMap from
      congrArg ModuleCat.Hom.hom f.hom.h]

@[simp]
theorem detMap_hom_f (f : M ⟶ N)
    (h : Module.rankAtStalk (R := R) M.carrier = Module.rankAtStalk (R := R) N.carrier) :
    (detMap f h).hom.f = ModuleCat.ofHom (f.hom.f.hom.projectiveDeterminantMap h) :=
  homMk_hom_f _ _

@[simp]
theorem detMap_id (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier]
    [Module.Projective R M.carrier] : detMap (𝟙 M) rfl = 𝟙 M.det :=
  hom_ext <| ModuleCat.hom_ext <| by
    rw [detMap_hom_f, id_hom_f]; exact LinearMap.projectiveDeterminantMap_id

@[simp]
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

end Functoriality

section Comparisons

variable {R : Type u} [CommRing R] {σ : R →+* R}

instance instModuleFiniteTensorUnit : Module.Finite R (𝟙_ (FrobeniusModuleCat σ)).carrier :=
  inferInstanceAs (Module.Finite R R)

instance instModuleProjectiveTensorUnit : Module.Projective R (𝟙_ (FrobeniusModuleCat σ)).carrier :=
  inferInstanceAs (Module.Projective R R)

instance instModuleFiniteDual (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    Module.Finite R M.dual.carrier :=
  inferInstanceAs (Module.Finite R (Module.Dual R M.carrier))

instance instModuleProjectiveDual (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    Module.Projective R M.dual.carrier :=
  inferInstanceAs (Module.Projective R (Module.Dual R M.carrier))

instance instModuleFiniteExtendScalars {S : Type u} [CommRing S] {σ' : S →+* S}
    (f : R →+* S) (h : f.comp σ = σ'.comp f) (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] : Module.Finite S ((extendScalars f h).obj M).carrier :=
  ModuleCat.finite_extendScalars_obj f M.carrier

instance instModuleProjectiveExtendScalars {S : Type u} [CommRing S] {σ' : S →+* S}
    (f : R →+* S) (h : f.comp σ = σ'.comp f) (M : FrobeniusModuleCat σ)
    [Module.Projective R M.carrier] : Module.Projective S ((extendScalars f h).obj M).carrier :=
  ModuleCat.projective_extendScalars_obj f M.carrier

/-- The determinant of the tensor unit `(R, σ)` is canonically isomorphic to `(R, σ)`. -/
noncomputable def detTensorUnitIso (σ : R →+* R) :
    (𝟙_ (FrobeniusModuleCat σ)).det ≅ 𝟙_ (FrobeniusModuleCat σ) :=
  detConstantRankIso (𝟙_ (FrobeniusModuleCat σ)) (r := 1)
    (fun p ↦ by
      have : Nontrivial R := ⟨⟨0, 1, fun h ↦
        p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h ▸ p.asIdeal.zero_mem) isUnit_one)⟩⟩
      exact congrFun (Module.rankAtStalk_self (R := R)) p) ≪≫
    (exteriorPowerOneIso σ).app (𝟙_ (FrobeniusModuleCat σ))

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
  apply Subtype.ext
  have hsum (z : projectiveDeterminant S ((extendScalars f h).obj M).carrier) :
      (z : ExteriorAlgebra S ((extendScalars f h).obj M).carrier) =
        ∑ n ∈ (finite_range_rankAtStalk
          (R := S) (P := ((extendScalars f h).obj M).carrier)).toFinset,
          (projectiveDeterminantComponent n z : ExteriorAlgebra S _) :=
    (sum_rankIdempotent_smul (R := S) (P := ((extendScalars f h).obj M).carrier)
      (s := (finite_range_rankAtStalk
        (R := S) (P := ((extendScalars f h).obj M).carrier)).toFinset)
      (fun _ hmem ↦ (Set.Finite.mem_toFinset _).mpr hmem)
      (z.val : ExteriorAlgebra S ((extendScalars f h).obj M).carrier)).symm.trans
      (Finset.sum_congr rfl fun n _ ↦ (coe_projectiveDeterminantComponent n z).symm)
  exact (hsum _).trans ((Finset.sum_congr rfl fun n _ ↦
    congrArg Subtype.val (projectiveDeterminantComponent_extendScalars_frobenius f h M n x)).trans
    (hsum _).symm)

@[simp]
theorem extendScalarsDetIso_hom_hom_f {S : Type u} [CommRing S] {σ' : S →+* S}
    (f : R →+* S) (h : f.comp σ = σ'.comp f)
    (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    (extendScalarsDetIso f h M).hom.hom.f =
      (TauCeti.extendScalarsProjectiveDeterminantIso f M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f _ _

/-- The determinant of the dual is canonically isomorphic to the dual of the determinant. -/
noncomputable def detDualIso (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] :
    M.dual.det ≅ M.det.dual := by
  refine isoMkOfFrobenius (projectiveDeterminantDualEquiv R M.carrier).toModuleIso fun φ ↦ ?_
  let fD : projectiveDeterminant R (Module.Dual R M.carrier) →ₛₗ[σ]
      projectiveDeterminant R (Module.Dual R M.carrier) := M.dual.det.frobenius
  let fM : projectiveDeterminant R M.carrier →ₛₗ[σ] projectiveDeterminant R M.carrier :=
    M.det.frobenius
  refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe M.det.frobenius_dual) _).symm
  refine M.det.eq_dualFrobenius_iff.mpr fun x ↦ ?_
  refine (projectiveDeterminantDualEquiv_apply (fD φ) (fM x)).trans <|
    Eq.trans ?_ (congrArg σ (projectiveDeterminantDualEquiv_apply φ x)).symm
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show projectiveDeterminantComponent n (fD φ) = _ from
      projectiveDeterminantComponent_det_frobenius M.dual n φ,
    show projectiveDeterminantComponent n (fM x) = _ from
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

end Comparisons

end TauCeti.FrobeniusModuleCat
