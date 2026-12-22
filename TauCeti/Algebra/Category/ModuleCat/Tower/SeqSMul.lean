/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Category.ModuleCat.Tower.Product
public import TauCeti.Algebra.Module.LocalizedModule.Sequential
public import TauCeti.LinearAlgebra.Pi.Telescope
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Germ.Basic

/-!
# Towers of scalar multiplications

Let `a₀, a₁, …` be a sequence of elements of a commutative ring `R`. This file studies the tower
`M ←a₀ M ←a₁ M ← ⋯` of an `R`-module `M`, whose transition from the `(n + 1)`-st to the `n`-th term
is multiplication by `aₙ`, as a functor `TauCeti.ModuleTower.seqSMul a` of `M`. For a constant
sequence this is the tower `TauCeti.ModuleTower.smulTower`.

The multiplications by `a₀ ⋯ aₙ₋₁` form a morphism from this tower to the constant tower on `M`
(`TauCeti.ModuleTower.seqSMulToConst`). Its levelwise cokernels are the quotients
`M / (a₀ ⋯ aₙ₋₁) M`, so its levelwise mapping cones are the derived quotients whose derived limit
computes derived completions.

If the `aₙ` lie in a multiplicative subset `S` and every element of `S` divides a product of
consecutive terms of the sequence, starting at any index, then the localization `S⁻¹R` is the
colimit of `R →a₀ R →a₁ R → ⋯`, and mapping out of this colimit identifies `Hom_R(S⁻¹R, M)` with the
limit of `M ←a₀ M ←a₁ M ← ⋯` (`TauCeti.ModuleTower.ihomLocalizationIsoLim`). When `M` is injective
the `lim¹` of this tower vanishes (`TauCeti.ModuleTower.subsingleton_limOne_seqSMul`), so that the
tower computes `RHom_R(S⁻¹R, M)`.

## Main declarations

* `TauCeti.ModuleTower.seqSMul`: the tower `M ←a₀ M ←a₁ M ← ⋯`, as an exact functor of `M`.
* `TauCeti.ModuleTower.seqSMulToConst`: the products `a₀ ⋯ aₙ₋₁`, as a map to the constant tower.
* `TauCeti.ModuleTower.constLimIso`: the limit of the constant tower on `M` is `M`.
* `TauCeti.surjective_seqTelescope_of_injective`,
  `TauCeti.ModuleTower.subsingleton_limOne_seqSMul`: `lim¹` vanishes for injective modules.
* `TauCeti.ModuleTower.ihomLocalizationIsoLim`: `Hom_R(S⁻¹R, M)` is the limit of the tower.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Opposite Finset

universe v u

namespace ModuleTower

variable {R : Type u} [CommRing R] (a : ℕ → R)

/-- Multiplication by a scalar commutes with every morphism of modules. -/
private theorem smul_id_comp {M N : ModuleCat.{v} R} (r : R) (f : M ⟶ N) :
    (r • 𝟙 M) ≫ f = f ≫ (r • 𝟙 N) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The functor sending a module `M` to the tower `M ←a₀ M ←a₁ M ← ⋯`, whose transition from the
`(n + 1)`-st to the `n`-th term is multiplication by `aₙ`. -/
@[expose]
def seqSMul : ModuleCat.{v} R ⥤ ModuleTower.{v} R where
  obj M := Functor.ofOpSequence (X := fun _ ↦ M) fun n ↦ a n • 𝟙 M
  map f := NatTrans.ofOpSequence (fun _ ↦ f) fun n ↦ by
    rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
    exact smul_id_comp (a n) f

/-- The transitions of `M ←a₀ M ←a₁ M ← ⋯` are the multiplications by the `aₙ`. -/
@[simp]
theorem seqSMul_transition (M : ModuleCat.{v} R) (n : ℕ) :
    ((seqSMul a).obj M).transition n = (a n • LinearMap.id : M →ₗ[R] M) := by
  simp only [seqSMul, transition_def, Functor.ofOpSequence_map_homOfLE_succ]
  -- `ModuleCat.hom_smul`, stated for the carrier `M` of the terms of the tower.
  rfl

/-- In each level, the map of towers induced by `f` is `f`. -/
@[simp]
theorem seqSMul_map_app {M N : ModuleCat.{v} R} (f : M ⟶ N) (n : ℕᵒᵖ) :
    ((seqSMul a).map f).app n = f :=
  (rfl)

/-- For a constant sequence, `M ←f M ←f ⋯` is the tower `TauCeti.ModuleTower.smulTower M f`. -/
theorem seqSMul_const_obj (M : Type v) [AddCommGroup M] [Module R M] (f : R) :
    (seqSMul fun _ ↦ f).obj (.of R M) = smulTower M f :=
  rfl

/-- The shift map of the tower `M ←a₀ M ←a₁ M ← ⋯` is the telescope map of `a`. -/
theorem seqSMul_shift (M : ModuleCat.{v} R) :
    ((seqSMul a).obj M).shift = seqTelescope M a := by
  refine LinearMap.ext fun x ↦ funext fun n ↦ ?_
  refine (shift_apply _ x n).trans (Eq.trans ?_ (seqTelescope_apply (M := M) a x n).symm)
  rw [seqSMul_transition]
  -- Both sides are `xₙ - aₙ • xₙ₊₁`; the terms of the tower are `M` by definition.
  rfl

instance : (seqSMul.{v} a).Additive where

instance : (Functor.const ℕᵒᵖ : ModuleCat.{v} R ⥤ ModuleTower.{v} R).Additive where

instance : Limits.PreservesFiniteLimits (seqSMul.{v} a) :=
  preservesFiniteLimits_of_evaluation _ fun _ ↦
    inferInstanceAs (Limits.PreservesFiniteLimits (𝟭 (ModuleCat.{v} R)))

instance : Limits.PreservesFiniteColimits (seqSMul.{v} a) :=
  preservesFiniteColimits_of_evaluation _ fun _ ↦
    inferInstanceAs (Limits.PreservesFiniteColimits (𝟭 (ModuleCat.{v} R)))

/-- The multiplications by `a₀ ⋯ aₙ₋₁`, from the tower `M ←a₀ M ←a₁ M ← ⋯` to the constant tower. -/
def seqSMulToConst : seqSMul.{v} a ⟶ Functor.const ℕᵒᵖ where
  app M := NatTrans.ofOpSequence (fun n ↦ (∏ k ∈ range n, a k) • 𝟙 M) fun n ↦ by
    have h : (a n • 𝟙 M) ≫ ((∏ k ∈ range n, a k) • 𝟙 M) =
        ((∏ k ∈ range (n + 1), a k) • 𝟙 M) ≫ 𝟙 M := by
      rw [Linear.smul_comp, Category.id_comp, smul_smul, prod_range_succ_comm, Category.comp_id]
    dsimp only [seqSMul]
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact h
  naturality M N f := by
    refine NatTrans.ext (funext fun n ↦ ?_)
    exact (smul_id_comp (∏ k ∈ range n.unop, a k) f).symm

/-- In level `n`, the map to the constant tower is multiplication by `a₀ ⋯ aₙ₋₁`. -/
@[simp]
theorem seqSMulToConst_app_app (M : ModuleCat.{v} R) (n : ℕ) :
    ((seqSMulToConst a).app M).app (op n) = (∏ k ∈ range n, a k) • 𝟙 M :=
  (rfl)

/-- The transitions of a constant tower are identities. -/
@[simp]
theorem const_transition (M : ModuleCat.{v} R) (n : ℕ) :
    transition ((Functor.const ℕᵒᵖ).obj M) n = (LinearMap.id : M →ₗ[R] M) :=
  (transition_def _ _).trans rfl

/-- **The telescope map is surjective on injective modules.** For an injective module `M`, every
sequence `(cₙ)` in `M` has the form `cₙ = xₙ - aₙ xₙ₊₁`. The partial sums of the formal solution
`xₙ = cₙ + aₙ cₙ₊₁ + aₙ aₙ₊₁ cₙ₊₂ + ⋯` solve these equations in the module of germs at infinity of
sequences in `M`, and `M`, embedded as the constant germs, is a retract of this module. -/
theorem _root_.TauCeti.surjective_seqTelescope_of_injective (M : Type v) [AddCommGroup M]
    [Module R M] [Module.Injective R M] : Function.Surjective (seqTelescope M a) := by
  intro c
  let j : M →ₗ[R] (Filter.atTop : Filter ℕ).Germ M :=
    { toFun x := (x : (Filter.atTop : Filter ℕ).Germ M)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨r, hr⟩ := Module.Injective.out j (fun _ _ h ↦ Filter.Germ.const_inj.1 h) LinearMap.id
  let x (n : ℕ) : (Filter.atTop : Filter ℕ).Germ M :=
    ↑(fun k ↦ ∑ i ∈ Ico n k, (∏ l ∈ Ico n i, a l) • c i)
  have hx (n : ℕ) : x n - a n • x (n + 1) = j (c n) := by
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
    have h : ∑ i ∈ Ico (n + 1) k, (∏ l ∈ Ico n i, a l) • c i =
        a n • ∑ i ∈ Ico (n + 1) k, (∏ l ∈ Ico (n + 1) i, a l) • c i := by
      rw [smul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [prod_eq_prod_Ico_succ_bot (mem_Ico.1 hi).1, mul_smul]
    simp [sum_eq_sum_Ico_succ_bot (Nat.lt_of_succ_le hk), h]
  refine ⟨fun n ↦ r (x n), funext fun n ↦ ?_⟩
  rw [seqTelescope_apply, ← map_smul, ← map_sub, hx, hr, LinearMap.id_apply]

/-- For an injective module `M`, the tower `M ←a₀ M ←a₁ M ← ⋯` has vanishing `lim¹`. -/
theorem subsingleton_limOne_seqSMul (M : ModuleCat.{v} R) [Module.Injective R M] :
    Subsingleton ((seqSMul a).obj M).limOne := by
  rw [subsingleton_limOne_iff, seqSMul_shift]
  exact surjective_seqTelescope_of_injective a M

/-- Constant towers have vanishing `lim¹`. -/
theorem subsingleton_limOne_const (M : ModuleCat.{v} R) :
    Subsingleton (limOne ((Functor.const ℕᵒᵖ).obj M)) :=
  subsingleton_limOne_of_surjective _ fun n ↦ by
    rw [const_transition]
    exact Function.surjective_id

/-- The map from `M` to the limit of the constant tower on `M` sending `x` to the constant family
with value `x`. -/
def constToLim (M : ModuleCat.{v} R) : M →ₗ[R] lim ((Functor.const ℕᵒᵖ).obj M) :=
  limLift _ (fun _ ↦ (LinearMap.id : M →ₗ[R] M)) fun _ ↦ by
    rw [const_transition]
    rfl

/-- Every coordinate of the constant family with value `x` is `x`. -/
@[simp]
theorem constToLim_apply_coe (M : ModuleCat.{v} R) (x : M) (n : ℕ) :
    (constToLim M x : Product ((Functor.const ℕᵒᵖ).obj M)) n = x :=
  coe_limLift_apply _ _ _ x n

/-- Every element of the limit of a constant tower is a constant family. -/
theorem constToLim_bijective (M : ModuleCat.{v} R) : Function.Bijective (constToLim M) :=
  limLift_bijective_of_le _ _ _ 0 fun _ _ ↦ Function.bijective_id

/-- The limit of the constant tower on `M` is `M`, naturally in `M`. -/
def constLimIso : 𝟭 (ModuleCat.{v} R) ≅ Functor.const ℕᵒᵖ ⋙ limFunctor R :=
  NatIso.ofComponents
    (fun M ↦ (LinearEquiv.ofBijective _ (constToLim_bijective M)).toModuleIso) fun f ↦ by
      ext x
      refine Subtype.ext (funext fun n ↦ ?_)
      exact (constToLim_apply_coe _ (f.hom x) n).trans
        ((congrFun (coe_limMap_apply ((Functor.const ℕᵒᵖ).map f) (constToLim _ x)) n).trans
          ((productMap_apply _ _ n).trans (congrArg f.hom (constToLim_apply_coe _ x n)))).symm

/-- The isomorphism from `M` to the limit of the constant tower sends `x` to the constant
family with value `x`. -/
theorem constLimIso_hom_app (M : ModuleCat.{v} R) :
    constLimIso.hom.app M = ModuleCat.ofHom (constToLim M) :=
  (rfl)

section Localization

variable {S : Submonoid R} (a : ℕ → S)

private theorem smul_mk_succ (n : ℕ) :
    (a n : R) • Localization.mk (1 : R) (∏ k ∈ range (n + 1), a k) =
      Localization.mk 1 (∏ k ∈ range n, a k) := by
  rw [Localization.smul_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [prod_range_succ, mul_comm]⟩

private theorem localizationSequentialCocone_ι_app_one (n : ℕ) :
    ((Algebra.linearMap R (Localization S)).localizationSequentialCocone a).ι.app n (1 : R) =
      Localization.mk 1 (∏ k ∈ range n, a k) := by
  rw [LinearMap.localizationSequentialCocone_ι_app, ← IsLocalization.mk'_eq_mk',
    Localization.mk_eq_mk']

/-- The map from `Hom_R(S⁻¹R, Y)` to the limit of `Y ←a₀ Y ←a₁ Y ← ⋯` sending `φ` to the family of
its values at the elements `1 / (a₀ ⋯ aₙ₋₁)` of `S⁻¹R`. -/
def localizationHomToLim (Y : ModuleCat.{u} R) :
    (ihom (ModuleCat.of R (Localization S))).obj Y →ₗ[R] ((seqSMul fun n ↦ (a n : R)).obj Y).lim :=
  limLift _ (fun n ↦
    ({ toFun φ := φ.hom (Localization.mk 1 (∏ k ∈ range n, a k))
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } : (ihom (ModuleCat.of R (Localization S))).obj Y →ₗ[R] Y)) fun n ↦ by
    ext φ
    rw [seqSMul_transition]
    exact (map_smul φ.hom _ _).symm.trans (congrArg φ.hom (smul_mk_succ a n))

/-- The `n`-th coordinate of the family of `φ` is `φ (1 / (a₀ ⋯ aₙ₋₁))`. -/
@[simp]
theorem localizationHomToLim_apply_coe (Y : ModuleCat.{u} R)
    (φ : (ihom (ModuleCat.of R (Localization S))).obj Y) (n : ℕ) :
    (localizationHomToLim a Y φ : Product ((seqSMul fun n ↦ (a n : R)).obj Y)) n =
      φ.hom (Localization.mk 1 (∏ k ∈ range n, a k)) :=
  coe_limLift_apply _ _ _ φ n

/-- If every element of `S` divides a product of consecutive terms of the sequence `a`, starting at
any index, then linear maps `S⁻¹R → Y` correspond to elements of the limit of
`Y ←a₀ Y ←a₁ Y ← ⋯`. -/
theorem localizationHomToLim_bijective
    (h : ∀ (i : ℕ) (s : S), ∃ j ≥ i, (s : R) ∣ ∏ k ∈ Ico i j, (a k : R)) (Y : ModuleCat.{u} R) :
    Function.Bijective (localizationHomToLim a Y) := by
  let hc := (Algebra.linearMap R (Localization S)).localizationSequentialCoconeIsColimit a h
  constructor
  · intro φ ψ hφ
    refine hc.hom_ext fun n ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have := congr_fun (congrArg Subtype.val hφ) n
    rw [localizationHomToLim_apply_coe, localizationHomToLim_apply_coe,
      ← localizationSequentialCocone_ι_app_one] at this
    exact this
  · intro y
    let s : Limits.Cocone ((ModuleCat.of R R).smulSequence fun n ↦ (a n : R)) :=
      { pt := Y
        ι := NatTrans.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R Y (y.val n)))
          fun n ↦ by
            have hy := (mem_lim _).1 y.property n
            rw [seqSMul_transition] at hy
            rw [Functor.ofSequence_map_homOfLE_succ]
            refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
            simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
              LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one, Functor.const_obj_map]
            exact ((LinearMap.toSpanSingleton_apply R Y _ _).trans hy).trans
              ((LinearMap.toSpanSingleton_apply R Y _ _).trans (one_smul R _)).symm }
    refine ⟨hc.desc s, Subtype.ext (funext fun n ↦ ?_)⟩
    refine (localizationHomToLim_apply_coe a Y _ n).trans
      ((congrArg _ (localizationSequentialCocone_ι_app_one a n).symm).trans ?_)
    refine (ConcreteCategory.congr_hom (hc.fac s n) (1 : R)).trans ?_
    simp only [s, NatTrans.ofSequence_app]
    exact (LinearMap.toSpanSingleton_apply R Y _ _).trans (one_smul R _)

/-- **`Hom_R(S⁻¹R, Y)` is the limit of the tower `Y ←a₀ Y ←a₁ Y ← ⋯`**, naturally in `Y`, if every
element of `S` divides a product of consecutive terms of the sequence `a`, starting at any index.
The isomorphism sends `φ` to the family of its values at the elements `1 / (a₀ ⋯ aₙ₋₁)`. -/
def ihomLocalizationIsoLim
    (h : ∀ (i : ℕ) (s : S), ∃ j ≥ i, (s : R) ∣ ∏ k ∈ Ico i j, (a k : R)) :
    ihom (ModuleCat.of R (Localization S)) ≅ seqSMul (fun n ↦ (a n : R)) ⋙ limFunctor R :=
  NatIso.ofComponents
    (fun Y ↦ (LinearEquiv.ofBijective _ (localizationHomToLim_bijective a h Y)).toModuleIso)
    fun f ↦ by
      ext φ
      refine Subtype.ext (funext fun n ↦ ?_)
      exact (localizationHomToLim_apply_coe a _ _ n).trans
        ((congrFun (coe_limMap_apply ((seqSMul fun n ↦ (a n : R)).map f)
          (localizationHomToLim a _ φ)) n).trans ((productMap_apply _ _ n).trans
            (congrArg f.hom (localizationHomToLim_apply_coe a _ φ n)))).symm

/-- The isomorphism of `Hom_R(S⁻¹R, Y)` with the limit of the tower is
`TauCeti.ModuleTower.localizationHomToLim`. -/
theorem ihomLocalizationIsoLim_hom_app
    (h : ∀ (i : ℕ) (s : S), ∃ j ≥ i, (s : R) ∣ ∏ k ∈ Ico i j, (a k : R)) (Y : ModuleCat.{u} R) :
    (ihomLocalizationIsoLim a h).hom.app Y = ModuleCat.ofHom (localizationHomToLim a Y) :=
  (rfl)

end Localization

end ModuleTower

end TauCeti
