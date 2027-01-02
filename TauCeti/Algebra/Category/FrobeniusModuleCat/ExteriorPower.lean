/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.LinearAlgebra.ExteriorPower.Semilinear

/-!
# Exterior powers of linearized Frobenius modules

Let `R` be a commutative ring with an endomorphism `σ : R →+* R`. For every `n : ℕ`, the `n`-th
exterior power `⋀ⁿ M` of a linearized Frobenius module `M` over `(R, σ)` inherits a linearization
from `TauCeti.extendScalarsExteriorPowerIso σ n M.carrier` composed with `⋀ⁿ M.linearization`.
Its Frobenius sends `m₁ ∧ ⋯ ∧ mₙ` to `F m₁ ∧ ⋯ ∧ F mₙ`
(`TauCeti.FrobeniusModuleCat.exteriorPower_frobenius_mk`), so it is the semilinear map
`exteriorPower.semilinearMap n F` (`TauCeti.FrobeniusModuleCat.exteriorPower_obj_frobenius`).

This yields the functor `TauCeti.FrobeniusModuleCat.exteriorPower σ n`, which lifts
`ModuleCat.exteriorPower.functor R n`, identifies degree `0` with the tensor unit and degree `1`
with the identity functor, preserves finite generation and finite projectivity, commutes with
extension of scalars along any intertwining ring homomorphism, and commutes with duals of finite
projective linearized Frobenius modules via `exteriorPower.pairingDualEquiv`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §2.1.1.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

section Functor

variable {R : Type u} [CommRing R] (σ : R →+* R)

/-- The `n`-th exterior power of a linearized Frobenius module `M`. Exposed so that its carrier
reduces to `M.carrier.exteriorPower n` in dependent morphism and basis statements. -/
@[expose] noncomputable def exteriorPowerObj (M : FrobeniusModuleCat σ) (n : ℕ) :
    FrobeniusModuleCat σ where
  carrier := M.carrier.exteriorPower n
  linearization :=
    TauCeti.extendScalarsExteriorPowerIso σ n M.carrier ≪≫
      (ModuleCat.exteriorPower.functor R n).mapIso M.linearization

/-- The `n`-th exterior power functor on linearized Frobenius modules over `(R, σ)`. Exposed so
that `((exteriorPower σ n).obj M).carrier` reduces to `M.carrier.exteriorPower n`. -/
@[expose] noncomputable def exteriorPower (n : ℕ) :
    FrobeniusModuleCat σ ⥤ FrobeniusModuleCat σ where
  obj M := exteriorPowerObj σ M n
  map {M N} f := homMk (ModuleCat.exteriorPower.map f.hom.f n) <| by
    dsimp only [exteriorPowerObj, ModuleCat.exteriorPower.functor]
    rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
      ← Category.assoc,
      TauCeti.extendScalarsExteriorPowerIso_hom_naturality, Category.assoc, Category.assoc]
    congr 1
    apply ModuleCat.exteriorPower.hom_ext
    ext m
    simp only [ModuleCat.AlternatingMap.postcomp_apply, ModuleCat.comp_apply,
      ModuleCat.exteriorPower.map_mk]
    have hf (i : Fin n) :
        N.linearization.hom (((ModuleCat.extendScalars σ).map f.hom.f) (m i)) =
          f.hom.f (M.linearization.hom (m i)) :=
      congrArg (fun φ : (ModuleCat.extendScalars σ).obj M.carrier ⟶ N.carrier ↦ φ (m i)) f.hom.h
    exact congrArg ModuleCat.exteriorPower.mk (funext hf)
  map_id M := hom_ext <| (homMk_hom_f _ _).trans <|
    ((ModuleCat.exteriorPower.functor R n).map_id M.carrier).trans
      (id_hom_f (exteriorPowerObj σ M n)).symm
  map_comp f g := hom_ext <| ((homMk_hom_f _ _).trans <|
    ((ModuleCat.exteriorPower.functor R n).map_comp f.hom.f g.hom.f)).trans <|
      (congrArg₂ (· ≫ ·) (homMk_hom_f _ _).symm (homMk_hom_f _ _).symm).trans
        (comp_hom_f _ _).symm

variable {σ}

/-- The underlying module of `(exteriorPower σ n).obj M` is `M.carrier.exteriorPower n`. -/
@[simp]
theorem exteriorPower_obj_carrier (M : FrobeniusModuleCat σ) (n : ℕ) :
    ((exteriorPower σ n).obj M).carrier = M.carrier.exteriorPower n :=
  (rfl)

/-- On morphisms, `exteriorPower σ n` acts by `ModuleCat.exteriorPower.map`. -/
@[simp]
theorem exteriorPower_map_hom_f {M N : FrobeniusModuleCat σ} (f : M ⟶ N) (n : ℕ) :
    ((exteriorPower σ n).map f).hom.f = ModuleCat.exteriorPower.map f.hom.f n :=
  homMk_hom_f _ _

/-- The linearization of `(exteriorPower σ n).obj M`. -/
theorem exteriorPower_linearization_hom (M : FrobeniusModuleCat σ) (n : ℕ) :
    ((exteriorPower σ n).obj M).linearization.hom =
      (TauCeti.extendScalarsExteriorPowerIso σ n M.carrier).hom ≫
        ModuleCat.exteriorPower.map M.linearization.hom n :=
  (rfl)

/-- The Frobenius of `exteriorPowerObj σ M n`, typed directly on `⋀[R]^n M.carrier` so that
rewrites with `map_add`, `map_smulₛₗ`, and `ιMulti` work at implicit transparency. -/
private noncomputable def exteriorPowerFrob (M : FrobeniusModuleCat σ) (n : ℕ) :
    ⋀[R]^n M.carrier →ₛₗ[σ] ⋀[R]^n M.carrier :=
  (exteriorPowerObj σ M n).frobenius

private theorem exteriorPowerFrob_mk (M : FrobeniusModuleCat σ) (n : ℕ)
    (m : Fin n → M.carrier) :
    exteriorPowerFrob M n (_root_.exteriorPower.ιMulti R n m) =
      _root_.exteriorPower.ιMulti R n (fun i ↦ M.frobenius (m i)) := by
  have h1 := TauCeti.extendScalarsExteriorPowerIso_hom_tmul_mk σ n M.carrier 1 m
  rw [one_smul] at h1
  have h2 := congrArg (ModuleCat.exteriorPower.map M.linearization.hom n) h1
  have h3 := h2.trans (ModuleCat.exteriorPower.map_mk M.linearization.hom _)
  exact (frobenius_apply (exteriorPowerObj σ M n) (ModuleCat.exteriorPower.mk m)).trans
    (h3.trans (congrArg ModuleCat.exteriorPower.mk (funext fun i ↦ (frobenius_apply M (m i)).symm)))

/-- The Frobenius of `⋀ⁿ M` sends `m₁ ∧ ⋯ ∧ mₙ` to `F m₁ ∧ ⋯ ∧ F mₙ`. -/
@[simp]
theorem exteriorPower_frobenius_mk (M : FrobeniusModuleCat σ) (n : ℕ)
    (m : Fin n → M.carrier) :
    ((exteriorPower σ n).obj M).frobenius (ModuleCat.exteriorPower.mk m) =
      ModuleCat.exteriorPower.mk (fun i ↦ M.frobenius (m i)) :=
  exteriorPowerFrob_mk M n m

/-- The Frobenius of `⋀ⁿ M` is the semilinear map induced by the Frobenius of `M`. This is not a
simp lemma, because it would rewrite the left side of `exteriorPower_frobenius_mk`. -/
theorem exteriorPower_obj_frobenius (M : FrobeniusModuleCat σ) (n : ℕ) :
    ((exteriorPower σ n).obj M).frobenius = _root_.exteriorPower.semilinearMap n M.frobenius :=
  LinearMap.ext_on_range (_root_.exteriorPower.ιMulti_span R n M.carrier) fun m ↦
    (exteriorPower_frobenius_mk M n m).trans
      (_root_.exteriorPower.semilinearMap_ιMulti n M.frobenius m).symm

/-- For a ring automorphism `σ`, the inverse Frobenius of `⋀ⁿ M` sends `m₁ ∧ ⋯ ∧ mₙ` to
`F⁻¹ m₁ ∧ ⋯ ∧ F⁻¹ mₙ`. -/
@[simp]
theorem exteriorPower_frobeniusEquiv_symm_mk {σ : R ≃+* R}
    (M : FrobeniusModuleCat (σ : R →+* R)) (n : ℕ) (m : Fin n → M.carrier) :
    ((exteriorPower (σ : R →+* R) n).obj M).frobeniusEquiv.symm (ModuleCat.exteriorPower.mk m) =
      ModuleCat.exteriorPower.mk (fun i ↦ M.frobeniusEquiv.symm (m i)) := by
  let e := (exteriorPowerObj (σ : R →+* R) M n).frobeniusEquiv
  apply e.injective
  have he (x : ⋀[R]^n M.carrier) : e x = exteriorPowerFrob M n x :=
    frobeniusEquiv_apply (exteriorPowerObj (σ : R →+* R) M n) x
  refine (e.apply_symm_apply (ModuleCat.exteriorPower.mk m)).trans ?_
  refine Eq.trans ?_ (he (ModuleCat.exteriorPower.mk fun i ↦ M.frobeniusEquiv.symm (m i))).symm
  refine Eq.trans ?_ (exteriorPowerFrob_mk M n (fun i ↦ M.frobeniusEquiv.symm (m i))).symm
  congr 1
  ext i
  exact (M.frobeniusEquiv.apply_symm_apply (m i)).symm.trans (frobeniusEquiv_apply M _)

variable (σ) in
/-- Forgetting the linearization commutes with taking the `n`-th exterior power. -/
noncomputable def exteriorPowerForgetIso (n : ℕ) :
    exteriorPower σ n ⋙ forget σ ≅ forget σ ⋙ ModuleCat.exteriorPower.functor R n :=
  NatIso.ofComponents (fun M ↦ Iso.refl (M.carrier.exteriorPower n)) (fun f ↦
    (Category.comp_id _).trans ((exteriorPower_map_hom_f f n).trans (Category.id_comp _).symm))

@[simp] theorem exteriorPowerForgetIso_hom_app (n : ℕ) (M : FrobeniusModuleCat σ) :
    (exteriorPowerForgetIso (σ := σ) n).hom.app M = 𝟙 (M.carrier.exteriorPower n) := (rfl)

@[simp] theorem exteriorPowerForgetIso_inv_app (n : ℕ) (M : FrobeniusModuleCat σ) :
    (exteriorPowerForgetIso (σ := σ) n).inv.app M = 𝟙 (M.carrier.exteriorPower n) := (rfl)

/-- The zeroth exterior power functor is naturally isomorphic to the constant tensor unit. -/
noncomputable def exteriorPowerZeroIso (σ : R →+* R) :
    exteriorPower σ 0 ≅ (Functor.const _).obj (𝟙_ (FrobeniusModuleCat σ)) :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius (ModuleCat.exteriorPower.iso₀ M.carrier) fun x ↦
      Eq.trans
        (_root_.exteriorPower.semilinearMap_ext rfl
          ((_root_.exteriorPower.zeroEquiv R M.carrier).toLinearMap.comp (exteriorPowerFrob M 0))
          ((LinearMap.id : R →ₗ[R] R).comp
            ((RingHom.toSemilinearMap σ).comp
              (_root_.exteriorPower.zeroEquiv R M.carrier).toLinearMap))
          (fun m ↦ by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
              RingHom.toSemilinearMap_apply, exteriorPowerFrob_mk,
              _root_.exteriorPower.zeroEquiv_ιMulti]
            exact σ.map_one.symm)
          x)
        (tensorUnit_frobenius_apply (σ := σ) _).symm)
    (fun f ↦ hom_ext <| by
      -- The carrier of exteriorPowerObj reduces to the bundled exterior power only
      -- at default transparency. The constant functor acts by the identity.
      dsimp only [Functor.const_obj_map]
      erw [comp_hom_f, comp_hom_f, exteriorPower_map_hom_f,
        isoMkOfFrobenius_hom_hom_f, isoMkOfFrobenius_hom_hom_f]
      erw [id_hom_f, Category.comp_id]
      exact ModuleCat.exteriorPower.iso₀_hom_naturality f.hom.f)

@[simp]
theorem exteriorPowerZeroIso_hom_app_hom_f (M : FrobeniusModuleCat σ) :
    ((exteriorPowerZeroIso σ).hom.app M).hom.f = (ModuleCat.exteriorPower.iso₀ M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f (M := exteriorPowerObj σ M 0)
    (N := 𝟙_ (FrobeniusModuleCat σ)) (ModuleCat.exteriorPower.iso₀ M.carrier) _

@[simp]
theorem exteriorPowerZeroIso_inv_app_hom_f (M : FrobeniusModuleCat σ) :
    ((exteriorPowerZeroIso σ).inv.app M).hom.f = (ModuleCat.exteriorPower.iso₀ M.carrier).inv :=
  isoMkOfFrobenius_inv_hom_f (M := exteriorPowerObj σ M 0)
    (N := 𝟙_ (FrobeniusModuleCat σ)) (ModuleCat.exteriorPower.iso₀ M.carrier) _

/-- The first exterior power functor is naturally isomorphic to the identity functor. -/
noncomputable def exteriorPowerOneIso (σ : R →+* R) :
    exteriorPower σ 1 ≅ 𝟭 (FrobeniusModuleCat σ) :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius (ModuleCat.exteriorPower.iso₁ M.carrier) fun x ↦
      _root_.exteriorPower.semilinearMap_ext rfl
        ((_root_.exteriorPower.oneEquiv R M.carrier).toLinearMap.comp (exteriorPowerFrob M 1))
        (M.frobenius.comp (_root_.exteriorPower.oneEquiv R M.carrier).toLinearMap)
        (fun m ↦ by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, exteriorPowerFrob_mk,
            _root_.exteriorPower.oneEquiv_ιMulti])
        x)
    (fun f ↦ hom_ext <| by
      -- The carrier of exteriorPowerObj reduces to the bundled exterior power only
      -- at default transparency.
      erw [comp_hom_f, comp_hom_f, exteriorPower_map_hom_f,
        isoMkOfFrobenius_hom_hom_f, isoMkOfFrobenius_hom_hom_f]
      exact ModuleCat.exteriorPower.iso₁_hom_naturality f.hom.f)

@[simp]
theorem exteriorPowerOneIso_hom_app_hom_f (M : FrobeniusModuleCat σ) :
    ((exteriorPowerOneIso σ).hom.app M).hom.f = (ModuleCat.exteriorPower.iso₁ M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f (M := exteriorPowerObj σ M 1) (N := M)
    (ModuleCat.exteriorPower.iso₁ M.carrier) _

@[simp]
theorem exteriorPowerOneIso_inv_app_hom_f (M : FrobeniusModuleCat σ) :
    ((exteriorPowerOneIso σ).inv.app M).hom.f = (ModuleCat.exteriorPower.iso₁ M.carrier).inv :=
  isoMkOfFrobenius_inv_hom_f (M := exteriorPowerObj σ M 1) (N := M)
    (ModuleCat.exteriorPower.iso₁ M.carrier) _

end Functor

section Subcategories

variable {R : Type u} [CommRing R] {σ : R →+* R}

/-- Exterior powers of finitely generated linearized Frobenius modules are finitely generated. -/
theorem isFG_exteriorPower (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] (n : ℕ) :
    isFG σ ((exteriorPower σ n).obj M) := by
  rw [isFG_iff, exteriorPower_obj_carrier]
  exact inferInstanceAs (Module.Finite R (⋀[R]^n M.carrier))

instance instModuleFiniteExteriorPower (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier]
    (n : ℕ) : Module.Finite R ((exteriorPower σ n).obj M).carrier :=
  isFG_iff.mp (isFG_exteriorPower M n)

/-- Exterior powers of finite projective linearized Frobenius modules are finite projective. -/
theorem isFiniteProjective_exteriorPower (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] (n : ℕ) :
    isFiniteProjective σ ((exteriorPower σ n).obj M) := by
  rw [isFiniteProjective_iff, exteriorPower_obj_carrier]
  exact ⟨inferInstanceAs (Module.Finite R (⋀[R]^n M.carrier)),
    inferInstanceAs (Module.Projective R (⋀[R]^n M.carrier))⟩

instance instModuleProjectiveExteriorPower (M : FrobeniusModuleCat σ)
    [Module.Projective R M.carrier] (n : ℕ) :
    Module.Projective R ((exteriorPower σ n).obj M).carrier :=
  inferInstanceAs (Module.Projective R (⋀[R]^n M.carrier))

/-- The `n`-th exterior power functor on finite projective linearized Frobenius modules. -/
noncomputable def exteriorPowerFiniteProjective (σ : R →+* R) (n : ℕ) :
    (isFiniteProjective σ).FullSubcategory ⥤ (isFiniteProjective σ).FullSubcategory :=
  (isFiniteProjective σ).lift ((isFiniteProjective σ).ι ⋙ exteriorPower σ n)
    fun M ↦ by
      have := (isFiniteProjective_iff.mp M.property).1
      have := (isFiniteProjective_iff.mp M.property).2
      exact isFiniteProjective_exteriorPower M.obj n

@[simp]
theorem exteriorPowerFiniteProjective_obj_obj (σ : R →+* R) (n : ℕ)
    (M : (isFiniteProjective σ).FullSubcategory) :
    ((exteriorPowerFiniteProjective σ n).obj M).obj = (exteriorPower σ n).obj M.obj :=
  (rfl)

end Subcategories

section ExtendScalars

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {σ' : S →+* S}
  (f : R →+* S) (h : f.comp σ = σ'.comp f)

/-- Extension of scalars commutes with the `n`-th exterior power of a linearized Frobenius
module. -/
noncomputable def extendScalarsExteriorPowerIso (n : ℕ) (M : FrobeniusModuleCat σ) :
    (extendScalars f h).obj ((exteriorPower σ n).obj M) ≅
      (exteriorPower σ' n).obj ((extendScalars f h).obj M) :=
  isoMkOfFrobenius (TauCeti.extendScalarsExteriorPowerIso f n M.carrier)
    (map_extendScalars_frobenius f h
      (M := exteriorPowerObj σ M n)
      (N := exteriorPowerObj σ' ((extendScalars f h).obj M) n)
      (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).hom fun y ↦ by
        let g := TauCeti.exteriorPowerBaseChange f n M.carrier
        have : RingHomCompTriple σ f (f.comp σ) := ⟨rfl⟩
        have : RingHomCompTriple f σ' (σ'.comp f) := ⟨rfl⟩
        have heq := _root_.exteriorPower.semilinearMap_ext h (g.comp (exteriorPowerFrob M n))
          ((exteriorPowerFrob ((extendScalars f h).obj M) n).comp g)
          (fun m ↦ by
            refine Eq.trans (congrArg g (exteriorPowerFrob_mk M n m)) ?_
            refine Eq.trans (TauCeti.exteriorPowerBaseChange_mk f n M.carrier
              (fun i ↦ M.frobenius (m i))) ?_
            refine Eq.trans ?_ (congrArg (exteriorPowerFrob ((extendScalars f h).obj M) n)
              (TauCeti.exteriorPowerBaseChange_mk f n M.carrier m)).symm
            refine Eq.trans ?_ (exteriorPowerFrob_mk ((extendScalars f h).obj M) n _).symm
            exact congrArg (_root_.exteriorPower.ιMulti S n) (funext fun i ↦
              ((extendScalars_frobenius_tmul f h M 1 (m i)).trans
                (congrArg (· ⊗ₜ[R, f] M.frobenius (m i)) (map_one σ'))).symm))
          y
        exact (TauCeti.exteriorPowerBaseChange_apply f n M.carrier
          (exteriorPowerFrob M n y)).symm.trans <| heq.trans <|
            congrArg (exteriorPowerFrob ((extendScalars f h).obj M) n)
              (TauCeti.exteriorPowerBaseChange_apply f n M.carrier y))

@[simp]
theorem extendScalarsExteriorPowerIso_hom_hom_f (n : ℕ) (M : FrobeniusModuleCat σ) :
    (extendScalarsExteriorPowerIso f h n M).hom.hom.f =
      (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f _ _

@[simp]
theorem extendScalarsExteriorPowerIso_inv_hom_f (n : ℕ) (M : FrobeniusModuleCat σ) :
    (extendScalarsExteriorPowerIso f h n M).inv.hom.f =
      (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).inv :=
  isoMkOfFrobenius_inv_hom_f _ _

/-- Natural isomorphism comparing scalar extension and the `n`-th exterior power on linearized
Frobenius modules. -/
noncomputable def extendScalarsExteriorPowerNatIso (n : ℕ) :
    exteriorPower σ n ⋙ extendScalars f h ≅ extendScalars f h ⋙ exteriorPower σ' n :=
  NatIso.ofComponents (extendScalarsExteriorPowerIso f h n) fun g ↦ hom_ext <| by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    simp only [comp_hom_f, extendScalarsExteriorPowerIso_hom_hom_f,
      exteriorPower_map_hom_f, extendScalars_map_hom_f]
    exact TauCeti.extendScalarsExteriorPowerIso_hom_naturality f n g.hom.f

end ExtendScalars

section Dual

variable {R : Type u} [CommRing R] {σ : R →+* R}
  (M : FrobeniusModuleCat σ) [Module.Finite R M.carrier] [Module.Projective R M.carrier]

/-- For a finite projective linearized Frobenius module `M`, the `n`-th exterior power of the dual
is canonically isomorphic to the dual of the `n`-th exterior power via
`exteriorPower.pairingDualEquiv`. -/
noncomputable def exteriorPowerDualIso (n : ℕ) :
    (exteriorPower σ n).obj M.dual ≅ ((exteriorPower σ n).obj M).dual :=
  isoMkOfFrobenius (_root_.exteriorPower.pairingDualEquiv R M.carrier n).toModuleIso fun x ↦ by
    refine Eq.trans ?_
      (congrFun (congrArg DFunLike.coe ((exteriorPower σ n).obj M).frobenius_dual) _).symm
    let pE := (_root_.exteriorPower.pairingDualEquiv R M.carrier n).toLinearMap
    let fD : ⋀[R]^n (Module.Dual R M.carrier) →ₛₗ[σ] ⋀[R]^n (Module.Dual R M.carrier) :=
      exteriorPowerFrob M.dual n
    let dF : Module.Dual R (⋀[R]^n M.carrier) →ₛₗ[σ] Module.Dual R (⋀[R]^n M.carrier) :=
      ((exteriorPower σ n).obj M).dualFrobenius
    exact _root_.exteriorPower.semilinearMap_ext rfl (pE.comp fD) (dF.comp pE)
      (fun φ ↦ by
        refine ((exteriorPower σ n).obj M).eq_dualFrobenius_iff.mpr fun y ↦ ?_
        have hfD : fD (_root_.exteriorPower.ιMulti R n φ) =
            _root_.exteriorPower.ιMulti R n (fun i ↦ M.dualFrobenius (φ i)) :=
          (exteriorPowerFrob_mk M.dual n φ).trans
            (congrArg (_root_.exteriorPower.ιMulti R n)
              (funext fun i ↦ congrFun (congrArg DFunLike.coe M.frobenius_dual) (φ i)))
        dsimp only [pE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [_root_.exteriorPower.coe_pairingDualEquiv]
        refine _root_.exteriorPower.semilinearMap_ext rfl
          ((_root_.exteriorPower.pairingDual R M.carrier n
            (fD (_root_.exteriorPower.ιMulti R n φ))).comp (exteriorPowerFrob M n))
          ((RingHom.toSemilinearMap σ).comp
            (_root_.exteriorPower.pairingDual R M.carrier n
              (_root_.exteriorPower.ιMulti R n φ)))
          (fun m ↦ by
            simp only [LinearMap.comp_apply, RingHom.toSemilinearMap_apply, hfD,
              exteriorPowerFrob_mk, _root_.exteriorPower.pairingDual_ιMulti_ιMulti]
            refine Eq.trans ?_ (RingHom.map_det σ _).symm
            congr 1
            ext i j
            exact M.dualFrobenius_apply_frobenius (φ j) (m i))
          y)
      x

@[simp]
theorem exteriorPowerDualIso_hom_hom_f (n : ℕ) :
    (exteriorPowerDualIso M n).hom.hom.f =
      (_root_.exteriorPower.pairingDualEquiv R M.carrier n).toModuleIso.hom :=
  isoMkOfFrobenius_hom_hom_f _ _

@[simp]
theorem exteriorPowerDualIso_inv_hom_f (n : ℕ) :
    (exteriorPowerDualIso M n).inv.hom.f =
      (_root_.exteriorPower.pairingDualEquiv R M.carrier n).toModuleIso.inv :=
  isoMkOfFrobenius_inv_hom_f _ _

end Dual

end TauCeti.FrobeniusModuleCat
