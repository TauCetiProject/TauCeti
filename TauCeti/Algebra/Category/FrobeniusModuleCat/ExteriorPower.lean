/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Subcategory
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ExteriorPower
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual

/-!
# Exterior powers of linearized Frobenius modules

Let `R` be a commutative ring with an endomorphism `σ : R →+* R`. For every `n : ℕ`, the `n`-th
exterior power `⋀ⁿ M` of a linearized Frobenius module `M` over `(R, σ)` inherits a linearization
from `TauCeti.extendScalarsExteriorPowerIso σ n M.carrier` composed with `⋀ⁿ M.linearization`.
Its Frobenius sends `m₁ ∧ ⋯ ∧ mₙ` to `F m₁ ∧ ⋯ ∧ F mₙ`
(`TauCeti.FrobeniusModuleCat.exteriorPower_frobenius_mk`).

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

private lemma exteriorPower_induction_on {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}
    {P : ⋀[R]^n M → Prop}
    (mk : ∀ m : Fin n → M, P (_root_.exteriorPower.ιMulti R n m))
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (r : R) a, P a → P (r • a))
    (x : ⋀[R]^n M) : P x := by
  have hmem : x.val ∈ Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R n)) := by
    rw [_root_.exteriorPower.ιMulti_span_fixedDegree R n M]
    exact x.property
  refine Submodule.span_induction (p := fun y hy ↦ P ⟨y, by
      rwa [← _root_.exteriorPower.ιMulti_span_fixedDegree R n M]⟩)
    (by rintro _ ⟨m, rfl⟩; exact mk m)
    zero
    (fun a b ha hb hPa hPb ↦ add
      ⟨a, by rwa [← _root_.exteriorPower.ιMulti_span_fixedDegree R n M]⟩
      ⟨b, by rwa [← _root_.exteriorPower.ιMulti_span_fixedDegree R n M]⟩ hPa hPb)
    (fun r a ha hPa ↦ smul r
      ⟨a, by rwa [← _root_.exteriorPower.ιMulti_span_fixedDegree R n M]⟩ hPa)
    hmem

private lemma exteriorPower_semilinear_ext {S : Type u} [CommRing S]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {n : ℕ}
    {τ₁ τ₂ : R →+* S} (hτ : τ₁ = τ₂) (φ : ⋀[R]^n M →ₛₗ[τ₁] N) (ψ : ⋀[R]^n M →ₛₗ[τ₂] N)
    (hmk : ∀ m : Fin n → M,
      φ (_root_.exteriorPower.ιMulti R n m) = ψ (_root_.exteriorPower.ιMulti R n m))
    (x : ⋀[R]^n M) : φ x = ψ x := by
  subst hτ
  exact exteriorPower_induction_on (P := fun x ↦ φ x = ψ x) hmk (by simp)
    (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
    (fun r a ha ↦ by rw [map_smulₛₗ, map_smulₛₗ, ha]) x

/-- The `n`-th exterior power of a linearized Frobenius module `M`. Exposed so that its carrier
reduces to `M.carrier.exteriorPower n` in dependent morphism and basis statements. -/
@[expose] noncomputable def exteriorPowerObj (M : FrobeniusModuleCat σ) (n : ℕ) :
    FrobeniusModuleCat σ where
  carrier := M.carrier.exteriorPower n
  linearization :=
    TauCeti.extendScalarsExteriorPowerIso σ n M.carrier ≪≫
      { hom := ModuleCat.exteriorPower.map M.linearization.hom n
        inv := ModuleCat.exteriorPower.map M.linearization.inv n
        hom_inv_id := ModuleCat.exteriorPower.hom_ext <| by
          ext m
          simp [Function.comp_def]
        inv_hom_id := ModuleCat.exteriorPower.hom_ext <| by
          ext m
          simp [Function.comp_def] }

/-- The `n`-th exterior power functor on linearized Frobenius modules over `(R, σ)`. Exposed so
that `((exteriorPower σ n).obj M).carrier` reduces to `M.carrier.exteriorPower n`. -/
@[expose] noncomputable def exteriorPower (n : ℕ) :
    FrobeniusModuleCat σ ⥤ FrobeniusModuleCat σ where
  obj M := exteriorPowerObj σ M n
  map {M N} f := homMk (ModuleCat.exteriorPower.map f.hom.f n) <| by
    dsimp only [exteriorPowerObj]
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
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
    (ModuleCat.exteriorPower.hom_ext <| by
      ext m
      simp [ModuleCat.AlternatingMap.postcomp_apply, ModuleCat.exteriorPower.map_mk] :
      ModuleCat.exteriorPower.map (𝟙 M.carrier) n = 𝟙 (M.carrier.exteriorPower n)).trans
      (id_hom_f (exteriorPowerObj σ M n)).symm
  map_comp f g := hom_ext <| ((homMk_hom_f _ _).trans <|
    (ModuleCat.exteriorPower.hom_ext <| by
      ext m
      simp [ModuleCat.AlternatingMap.postcomp_apply,
        ModuleCat.exteriorPower.map_mk, Function.comp_def] :
      ModuleCat.exteriorPower.map (f.hom.f ≫ g.hom.f) n =
        ModuleCat.exteriorPower.map f.hom.f n ≫ ModuleCat.exteriorPower.map g.hom.f n)).trans <|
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

/-- The zeroth exterior power functor is naturally isomorphic to the constant tensor unit. -/
noncomputable def exteriorPowerZeroIso (σ : R →+* R) :
    exteriorPower σ 0 ≅ (Functor.const _).obj (𝟙_ (FrobeniusModuleCat σ)) :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius (ModuleCat.exteriorPower.iso₀ M.carrier) fun x ↦
      Eq.trans
        (exteriorPower_semilinear_ext rfl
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
      have h1 : ((exteriorPower σ 0).map f).hom.f = ModuleCat.exteriorPower.map f.hom.f 0 :=
        exteriorPower_map_hom_f f 0
      have h2 := fun M : FrobeniusModuleCat σ ↦
        isoMkOfFrobenius_hom_hom_f (M := exteriorPowerObj σ M 0)
          (N := 𝟙_ (FrobeniusModuleCat σ)) (ModuleCat.exteriorPower.iso₀ M.carrier)
      exact (comp_hom_f _ _).trans <|
        (congrArg₂ (· ≫ ·) h1 (h2 _ _)).trans <|
          (ModuleCat.exteriorPower.iso₀_hom_naturality f.hom.f).trans <|
            (Category.comp_id _).symm.trans <|
              (congrArg₂ (· ≫ ·) (h2 _ _).symm (id_hom_f _).symm).trans
                (comp_hom_f _ _).symm)

@[simp]
theorem exteriorPowerZeroIso_hom_app_hom_f (M : FrobeniusModuleCat σ) :
    ((exteriorPowerZeroIso σ).hom.app M).hom.f = (ModuleCat.exteriorPower.iso₀ M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f (M := exteriorPowerObj σ M 0)
    (N := 𝟙_ (FrobeniusModuleCat σ)) (ModuleCat.exteriorPower.iso₀ M.carrier) _

/-- The first exterior power functor is naturally isomorphic to the identity functor. -/
noncomputable def exteriorPowerOneIso (σ : R →+* R) :
    exteriorPower σ 1 ≅ 𝟭 (FrobeniusModuleCat σ) :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius (ModuleCat.exteriorPower.iso₁ M.carrier) fun x ↦
      exteriorPower_semilinear_ext rfl
        ((_root_.exteriorPower.oneEquiv R M.carrier).toLinearMap.comp (exteriorPowerFrob M 1))
        (M.frobenius.comp (_root_.exteriorPower.oneEquiv R M.carrier).toLinearMap)
        (fun m ↦ by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, exteriorPowerFrob_mk,
            _root_.exteriorPower.oneEquiv_ιMulti])
        x)
    (fun f ↦ hom_ext <| by
      have h1 : ((exteriorPower σ 1).map f).hom.f = ModuleCat.exteriorPower.map f.hom.f 1 :=
        exteriorPower_map_hom_f f 1
      have h2 := fun M : FrobeniusModuleCat σ ↦
        isoMkOfFrobenius_hom_hom_f (M := exteriorPowerObj σ M 1) (N := M)
          (ModuleCat.exteriorPower.iso₁ M.carrier)
      exact (comp_hom_f _ _).trans <|
        (congrArg₂ (· ≫ ·) h1 (h2 _ _)).trans <|
          (ModuleCat.exteriorPower.iso₁_hom_naturality f.hom.f).trans <|
            (congrArg (· ≫ f.hom.f) (h2 _ _).symm).trans
              (comp_hom_f _ _).symm)

@[simp]
theorem exteriorPowerOneIso_hom_app_hom_f (M : FrobeniusModuleCat σ) :
    ((exteriorPowerOneIso σ).hom.app M).hom.f = (ModuleCat.exteriorPower.iso₁ M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f (M := exteriorPowerObj σ M 1) (N := M)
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
    [Module.Finite R M.carrier] [Module.Projective R M.carrier] (n : ℕ) :
    Module.Projective R ((exteriorPower σ n).obj M).carrier :=
  (isFiniteProjective_iff.mp (isFiniteProjective_exteriorPower M n)).2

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
        let g : ⋀[R]^n M.carrier →ₛₗ[f] ⋀[S]^n ((extendScalars f h).obj M).carrier :=
          { toFun := fun z ↦
              (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).hom ((1 : S) ⊗ₜ[R, f] z)
            map_add' := fun a b ↦ by
              let := f.toAlgebra
              exact (congrArg (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).hom
                (TensorProduct.tmul_add (1 : S) a b)).trans (map_add _ _ _)
            map_smul' := fun r a ↦
              (congrArg (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).hom
                ((ModuleCat.ExtendScalars.one_tmul_smul f (M.carrier.exteriorPower n) r a).trans
                  (ModuleCat.ExtendScalars.smul_one_tmul f
                    (M := M.carrier.exteriorPower n) (f r) a).symm)).trans
                (map_smul _ (f r) _) }
        have : RingHomCompTriple σ f (f.comp σ) := ⟨rfl⟩
        have : RingHomCompTriple f σ' (σ'.comp f) := ⟨rfl⟩
        exact exteriorPower_semilinear_ext h (g.comp (exteriorPowerFrob M n))
          ((exteriorPowerFrob ((extendScalars f h).obj M) n).comp g)
          (fun m ↦ by
            have h1 (v : Fin n → M.carrier) : g (_root_.exteriorPower.ιMulti R n v) =
                ModuleCat.exteriorPower.mk (M := (ModuleCat.extendScalars f).obj M.carrier)
                  (fun i ↦ (1 : S) ⊗ₜ[R, f] v i) :=
              (TauCeti.extendScalarsExteriorPowerIso_hom_tmul_mk f n M.carrier 1 v).trans
                (one_smul S _)
            refine Eq.trans (congrArg g (exteriorPowerFrob_mk M n m)) ?_
            refine Eq.trans (h1 (fun i ↦ M.frobenius (m i))) ?_
            refine Eq.trans ?_ (congrArg (exteriorPowerFrob ((extendScalars f h).obj M) n)
              (h1 m)).symm
            refine Eq.trans ?_ (exteriorPowerFrob_mk ((extendScalars f h).obj M) n _).symm
            exact congrArg (_root_.exteriorPower.ιMulti S n) (funext fun i ↦
              ((extendScalars_frobenius_tmul f h M 1 (m i)).trans
                (congrArg (· ⊗ₜ[R, f] M.frobenius (m i)) (map_one σ'))).symm))
          y)

@[simp]
theorem extendScalarsExteriorPowerIso_hom_hom_f (n : ℕ) (M : FrobeniusModuleCat σ) :
    (extendScalarsExteriorPowerIso f h n M).hom.hom.f =
      (TauCeti.extendScalarsExteriorPowerIso f n M.carrier).hom :=
  isoMkOfFrobenius_hom_hom_f _ _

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
    exact exteriorPower_semilinear_ext rfl (pE.comp fD) (dF.comp pE)
      (fun φ ↦ by
        refine ((exteriorPower σ n).obj M).eq_dualFrobenius_iff.mpr fun y ↦ ?_
        have hfD : fD (_root_.exteriorPower.ιMulti R n φ) =
            _root_.exteriorPower.ιMulti R n (fun i ↦ M.dualFrobenius (φ i)) :=
          (exteriorPowerFrob_mk M.dual n φ).trans
            (congrArg (_root_.exteriorPower.ιMulti R n)
              (funext fun i ↦ congrFun (congrArg DFunLike.coe M.frobenius_dual) (φ i)))
        dsimp only [pE, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [_root_.exteriorPower.coe_pairingDualEquiv]
        refine exteriorPower_semilinear_ext rfl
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

end Dual

end TauCeti.FrobeniusModuleCat
