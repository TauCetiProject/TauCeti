/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Monad.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The comonad of extension and restriction of scalars

For a ring map `f : A →+* B`, the adjunction `extendScalars f ⊣ restrictScalars f` gives a comonad
on `ModuleCat B` whose value at a `B`-module `N` is `B ⊗_A N`. Its counit sends `b ⊗ n` to `b • n`
(`ModuleCat.extendRestrictScalarsAdj_counit_app_apply_tmul`) and its comultiplication sends `b ⊗ n`
to `b ⊗ (1 ⊗ n)` (`ModuleCat.extendRestrictScalarsAdj_toComonad_δ_app_apply_tmul`). A coalgebra for
this comonad is therefore a `B`-linear coaction `N → B ⊗_A N` satisfying the counit and
coassociativity laws. When `f` is faithfully flat these coalgebras are equivalent to `A`-modules
(Mathlib's `ModuleCat.comonadicExtendScalars`).

For `f = algebraMap R S`, the value of the comonad at `N` is identified with `S ⊗_R N` by
`ModuleCat.extendScalarsAlgebraMapIso`, and its square with `S ⊗_R (S ⊗_R N)` by
`ModuleCat.tensorTensorEquivToComonadObjObj`. Read through these identifications, the counit is the
multiplication `s ⊗ n ↦ s • n`, the comultiplication is `s ⊗ n ↦ s ⊗ 1 ⊗ n`, and the comonad acts
on morphisms by base change.

Accordingly, a coalgebra `C` for this comonad has a coaction `C.tensorCoaction : N → S ⊗_R N`
(`CategoryTheory.Comonad.Coalgebra.tensorCoaction`). Its counit and coassociativity laws read
`Σ aᵢ nᵢ = n` and `Σ aᵢ ⊗ d nᵢ = Σ aᵢ ⊗ 1 ⊗ nᵢ` when `n ↦ Σ aᵢ ⊗ nᵢ`
(`CategoryTheory.Comonad.Coalgebra.liftBaseChange_tensorCoaction` and
`CategoryTheory.Comonad.Coalgebra.baseChange_tensorCoaction_tensorCoaction`), and coalgebra
morphisms intertwine these coactions
(`CategoryTheory.Comonad.Coalgebra.tensorCoaction_naturality`). The comparison coalgebra of an
`R`-module `M`, on `S ⊗_R M`, has coaction `s ⊗ m ↦ s ⊗ (1 ⊗ m)`
(`CategoryTheory.Comonad.Coalgebra.tensorCoaction_comparison_obj_tmul`).
-/

public section

universe v u₁ u₂

open CategoryTheory
open scoped ChangeOfRings

namespace ModuleCat

variable {A : Type u₁} {B : Type u₂} [CommRing A] [CommRing B] (f : A →+* B)
  (N : ModuleCat.{max v u₂} B)

-- The element `n` is taken in `(restrictScalars f).obj N`, whose `A`-module structure is the one
-- used by `⊗ₜ[A, f]`, and read back in `N` with `show` to apply the `B`-action. Stating the lemmas
-- with `dsimp%` as Mathlib's `extendRestrictScalarsAdj_counit_app_apply_one_tmul` does fails here:
-- the pure tensor is then elaborated in `B ⊗[A] N` without an `A`-module structure on `B` or `N`.

/-- The counit of `extendScalars f ⊣ restrictScalars f` sends `b ⊗ n` to `b • n`. Not `@[simp]`:
its left-hand side is not in simp normal form, since `simp` unfolds the composite functor in the
type of the element. -/
lemma extendRestrictScalarsAdj_counit_app_apply_tmul (b : B) (n : (restrictScalars f).obj N) :
    (extendRestrictScalarsAdj f).counit.app N (b ⊗ₜ[A, f] n) = b • (show N from n) := by
  have : (show (extendScalars f).obj ((restrictScalars f).obj N) from b ⊗ₜ[A, f] n) =
      b • (show (extendScalars f).obj ((restrictScalars f).obj N) from (1 : B) ⊗ₜ[A, f] n) := by
    -- `ExtendScalars.smul_tmul` is stated in `(extendScalars f).obj _`; `erw` and `rfl` cross the
    -- `show` wrappers around it.
    dsimp only
    erw [ExtendScalars.smul_tmul, mul_one]
    rfl
  calc (extendRestrictScalarsAdj f).counit.app N (b ⊗ₜ[A, f] n)
      = (extendRestrictScalarsAdj f).counit.app N
          (b • (show (extendScalars f).obj ((restrictScalars f).obj N) from
            (1 : B) ⊗ₜ[A, f] n)) := congrArg _ this
    _ = b • (extendRestrictScalarsAdj f).counit.app N
          (show (extendScalars f).obj ((restrictScalars f).obj N) from (1 : B) ⊗ₜ[A, f] n) :=
        map_smul _ _ _
    _ = b • (show N from n) := by
        -- `erw` crosses the definitional equality between `N` and its restriction of scalars.
        erw [extendRestrictScalarsAdj_counit_app_apply_one_tmul]

/-- The comultiplication of the comonad of `extendScalars f ⊣ restrictScalars f` sends `b ⊗ n`
to `b ⊗ (1 ⊗ n)`. Not `@[simp]`, for the same reason as
`extendRestrictScalarsAdj_counit_app_apply_tmul`. -/
lemma extendRestrictScalarsAdj_toComonad_δ_app_apply_tmul (b : B) (n : (restrictScalars f).obj N) :
    (extendRestrictScalarsAdj f).toComonad.δ.app N (b ⊗ₜ[A, f] n) =
      b ⊗ₜ[A, f] (show (restrictScalars f).obj ((extendScalars f).obj ((restrictScalars f).obj N))
        from (1 : B) ⊗ₜ[A, f] n) := by
  rw [Adjunction.toComonad_δ, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  exact ExtendScalars.map_tmul f _ b n

section AlgebraMap

open TensorProduct

variable {R S : Type u₁} [CommRing R] [CommRing S] [Algebra R S]

/-- The comonad `S ⊗_R -` on `S`-modules, of the adjunction between extension and restriction of
scalars along `algebraMap R S`. -/
local notation3 "𝒢" => (extendRestrictScalarsAdj (algebraMap R S)).toComonad

/-- The restriction of scalars of an `S`-module to `R`. -/
local notation3 "res" N:max => (restrictScalars (algebraMap R S)).obj N

/-- The identification of `S ⊗_R (S ⊗_R N)`, formed with the algebra structure of `S`, with the
value at `N` of the square of the comonad of extension and restriction of scalars along
`algebraMap R S`; it sends `s ⊗ y` to `s ⊗ y`. -/
noncomputable def tensorTensorEquivToComonadObjObj (N : ModuleCat.{u₁} S) :
    S ⊗[R] (S ⊗[R] (res N)) ≃ₗ[S]
      (𝒢 : ModuleCat S ⥤ ModuleCat S).obj ((𝒢 : ModuleCat S ⥤ ModuleCat S).obj N) :=
  -- `e` views the value of the comonad at `N`, an `S`-module, through its restriction of scalars
  -- to `R`: both have the same carrier and `S`-action by definition, and the restriction carries
  -- the `R`-action needed by `LinearEquiv.restrictScalars`.
  let e : S ⊗[R] (res N) ≃ₗ[S] res ((𝒢 : ModuleCat S ⥤ ModuleCat S).obj N) :=
    (extendScalarsAlgebraMapIso (S := S) (res N)).toLinearEquiv.symm
  (LinearEquiv.baseChange R S _ _ (e.restrictScalars R)).trans
    (extendScalarsAlgebraMapIso (S := S)
      (res ((𝒢 : ModuleCat S ⥤ ModuleCat S).obj N))).toLinearEquiv.symm

/-- `ModuleCat.tensorTensorEquivToComonadObjObj` sends `s ⊗ y` to `s ⊗ y`. -/
@[simp]
theorem tensorTensorEquivToComonadObjObj_tmul (N : ModuleCat.{u₁} S) (s : S)
    (y : S ⊗[R] (res N)) :
    tensorTensorEquivToComonadObjObj N (s ⊗ₜ y) =
      s ⊗ₜ[R, algebraMap R S] (show res ((𝒢 : ModuleCat S ⥤ ModuleCat S).obj N) from
        (extendScalarsAlgebraMapIso (S := S) (res N)).inv y) :=
  extendScalarsAlgebraMapIso_inv_tmul _ s _

/-- The counit of the comonad of extension and restriction of scalars along `algebraMap R S`,
read on `S ⊗_R N`, is the multiplication `s ⊗ n ↦ s • n`. -/
theorem extendRestrictScalarsAdj_counit_app_extendScalarsAlgebraMapIso_inv_apply
    (N : ModuleCat.{u₁} S) (x : S ⊗[R] (res N)) :
    (extendRestrictScalarsAdj (algebraMap R S)).counit.app N
        ((extendScalarsAlgebraMapIso (S := S) (res N)).inv x) =
      (LinearMap.id : (res N) →ₗ[R] (res N)).liftBaseChange S x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add (LinearMap.liftBaseChange S LinearMap.id), ← hx, ← hy]
    exact map_add _ _ _
  | tmul s n =>
    rw [extendScalarsAlgebraMapIso_inv_tmul, LinearMap.liftBaseChange_tmul, LinearMap.id_apply]
    exact extendRestrictScalarsAdj_counit_app_apply_tmul (algebraMap R S) N s n

/-- The comultiplication of the comonad of extension and restriction of scalars along
`algebraMap R S`, read on `S ⊗_R N`, is `s ⊗ n ↦ s ⊗ 1 ⊗ n`. -/
theorem extendRestrictScalarsAdj_toComonad_δ_app_extendScalarsAlgebraMapIso_inv_apply
    (N : ModuleCat.{u₁} S) (x : S ⊗[R] (res N)) :
    (𝒢 : Comonad (ModuleCat S)).δ.app N ((extendScalarsAlgebraMapIso (S := S) (res N)).inv x) =
      tensorTensorEquivToComonadObjObj N ((TensorProduct.mk R S (res N) 1).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add (LinearMap.baseChange S _), map_add (tensorTensorEquivToComonadObjObj N),
      ← hx, ← hy]
    exact map_add _ _ _
  | tmul s n =>
    rw [extendScalarsAlgebraMapIso_inv_tmul, LinearMap.baseChange_tmul,
      tensorTensorEquivToComonadObjObj_tmul, TensorProduct.mk_apply,
      extendScalarsAlgebraMapIso_inv_tmul]
    exact extendRestrictScalarsAdj_toComonad_δ_app_apply_tmul (algebraMap R S) N s n

/-- The comonad of extension and restriction of scalars along `algebraMap R S` applied to a
morphism `g`, read on `S ⊗_R N`, is the base change of `g`. -/
theorem extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply
    {N N' : ModuleCat.{u₁} S} (g : N ⟶ N') (x : S ⊗[R] (res N)) :
    (𝒢 : ModuleCat S ⥤ ModuleCat S).map g ((extendScalarsAlgebraMapIso (S := S) (res N)).inv x) =
      (extendScalarsAlgebraMapIso (S := S) (res N')).inv
        (((restrictScalars (algebraMap R S)).map g).hom.baseChange S x) :=
  congr($(extendScalarsAlgebraMapIso_inv_naturality ((restrictScalars (algebraMap R S)).map g))
    x).symm

/-- The comonad of extension and restriction of scalars along `algebraMap R S` applied to a
coaction `a : N ⟶ S ⊗_R N`, read on `S ⊗_R N`, is the base change of `a`: if `a` is read on
`S ⊗_R N` as the `S`-linear map `d`, then its image sends `x` to the base change of `d` at `x`,
read through `ModuleCat.tensorTensorEquivToComonadObjObj`. -/
theorem extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply_of_apply_eq
    {N : ModuleCat.{u₁} S} (a : N ⟶ (𝒢 : ModuleCat S ⥤ ModuleCat S).obj N)
    (d : (res N) →ₗ[S] S ⊗[R] (res N))
    (had : ∀ n, a n = (extendScalarsAlgebraMapIso (S := S) (res N)).inv (d n))
    (x : S ⊗[R] (res N)) :
    (𝒢 : ModuleCat S ⥤ ModuleCat S).map a ((extendScalarsAlgebraMapIso (S := S) (res N)).inv x) =
      tensorTensorEquivToComonadObjObj N ((d.restrictScalars R).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add (LinearMap.baseChange S _), map_add (tensorTensorEquivToComonadObjObj N),
      ← hx, ← hy]
    exact map_add _ _ _
  | tmul s n =>
    rw [extendScalarsAlgebraMapIso_inv_tmul, LinearMap.baseChange_tmul,
      tensorTensorEquivToComonadObjObj_tmul, LinearMap.restrictScalars_apply]
    exact (ExtendScalars.map_tmul (algebraMap R S) _ s n).trans
      (congrArg (s ⊗ₜ[R, algebraMap R S] ·) (had n))

end AlgebraMap

end ModuleCat

/-! ### The coaction of a coalgebra, read on `S ⊗_R N` -/

namespace CategoryTheory.Comonad.Coalgebra

open TensorProduct
open ModuleCat (extendRestrictScalarsAdj_counit_app_extendScalarsAlgebraMapIso_inv_apply
  extendRestrictScalarsAdj_toComonad_δ_app_extendScalarsAlgebraMapIso_inv_apply
  extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply
  extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply_of_apply_eq
  tensorTensorEquivToComonadObjObj)

variable {R S : Type u₁} [CommRing R] [CommRing S] [Algebra R S]

local notation3 "res" N:max => (ModuleCat.restrictScalars (algebraMap R S)).obj N

section

variable (C : (ModuleCat.extendRestrictScalarsAdj.{u₁} (algebraMap R S)).toComonad.Coalgebra)

/-- The coaction `N → S ⊗_R N` of a coalgebra for the comonad of extension and restriction of
scalars, with `S ⊗_R N` formed with the algebra structure of `S`. -/
noncomputable def tensorCoaction : (res C.A) →ₗ[S] S ⊗[R] (res C.A) :=
  -- `res C.A` has, by definition, the carrier and the `S`-action of `C.A`, so the underlying
  -- linear map of `a` is also an `S`-linear map out of `res C.A`.
  let a : C.A ⟶ ModuleCat.of S (S ⊗[R] (res C.A)) :=
    C.a ≫ (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C.A)).hom
  a.hom

/-- `C.tensorCoaction` is the coaction of `C`, read through
`ModuleCat.extendScalarsAlgebraMapIso`. -/
@[simp]
theorem extendScalarsAlgebraMapIso_inv_tensorCoaction (n : res C.A) :
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C.A)).inv (tensorCoaction C n) =
      C.a n := by
  unfold tensorCoaction
  exact congr($((ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C.A)).hom_inv_id) (C.a n))

/-- The counit law of a coalgebra: if its coaction sends `n` to `Σ aᵢ ⊗ nᵢ`, then
`Σ aᵢ nᵢ = n`. -/
theorem liftBaseChange_tensorCoaction (n : res C.A) :
    (LinearMap.id : (res C.A) →ₗ[R] (res C.A)).liftBaseChange S (tensorCoaction C n) = n := by
  rw [← extendRestrictScalarsAdj_counit_app_extendScalarsAlgebraMapIso_inv_apply,
    extendScalarsAlgebraMapIso_inv_tensorCoaction]
  exact congr($C.counit n)

/-- The coassociativity law of a coalgebra: if its coaction `d` sends `n` to `Σ aᵢ ⊗ nᵢ`, then
`Σ aᵢ ⊗ d nᵢ = Σ aᵢ ⊗ 1 ⊗ nᵢ`. -/
theorem baseChange_tensorCoaction_tensorCoaction (n : res C.A) :
    ((tensorCoaction C).restrictScalars R).baseChange S (tensorCoaction C n) =
      (TensorProduct.mk R S (res C.A) 1).baseChange S (tensorCoaction C n) := by
  apply (tensorTensorEquivToComonadObjObj (R := R) C.A).injective
  rw [← extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply_of_apply_eq
      C.a _ (fun n ↦ (extendScalarsAlgebraMapIso_inv_tensorCoaction C n).symm),
    ← extendRestrictScalarsAdj_toComonad_δ_app_extendScalarsAlgebraMapIso_inv_apply,
    extendScalarsAlgebraMapIso_inv_tensorCoaction]
  exact congr($C.coassoc n).symm

end

/-- A morphism `f` of coalgebras intertwines their coactions: `(1 ⊗ f) ∘ d = d' ∘ f`. -/
theorem tensorCoaction_naturality
    {C C' : (ModuleCat.extendRestrictScalarsAdj.{u₁} (algebraMap R S)).toComonad.Coalgebra}
    (f : C ⟶ C') (n : res C.A) :
    ((ModuleCat.restrictScalars (algebraMap R S)).map f.f).hom.baseChange S
        (tensorCoaction C n) =
      tensorCoaction C' (((ModuleCat.restrictScalars (algebraMap R S)).map f.f).hom n) := by
  apply (ConcreteCategory.bijective_of_isIso
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (res C'.A)).inv).1
  rw [← extendRestrictScalarsAdj_toComonad_map_extendScalarsAlgebraMapIso_inv_apply,
    extendScalarsAlgebraMapIso_inv_tensorCoaction,
    extendScalarsAlgebraMapIso_inv_tensorCoaction]
  exact congr($f.h n)

/-- The coaction of the comparison coalgebra of an `R`-module `M` sends `s ⊗ m` to
`s ⊗ (1 ⊗ m)`: it is the extension of scalars of the unit `m ↦ 1 ⊗ m` of the adjunction. -/
@[simp]
theorem tensorCoaction_comparison_obj_tmul (M : ModuleCat.{u₁} R) (s : S) (m : M) :
    tensorCoaction
        ((Comonad.comparison (ModuleCat.extendRestrictScalarsAdj (algebraMap R S))).obj M)
        (s ⊗ₜ[R, algebraMap R S] m) =
      s ⊗ₜ[R] ((1 : S) ⊗ₜ[R, algebraMap R S] m :
        res ((ModuleCat.extendScalars (algebraMap R S)).obj M)) := by
  apply (ConcreteCategory.bijective_of_isIso (ModuleCat.extendScalarsAlgebraMapIso (S := S)
    (res ((ModuleCat.extendScalars (algebraMap R S)).obj M))).inv).1
  -- The comparison coaction is the extension of scalars of the unit of the adjunction.
  refine (extendScalarsAlgebraMapIso_inv_tensorCoaction
    ((Comonad.comparison (ModuleCat.extendRestrictScalarsAdj (algebraMap R S))).obj M)
    (s ⊗ₜ[R, algebraMap R S] m)).trans ?_
  rw [Comonad.comparison_obj_a]
  exact ((ModuleCat.ExtendScalars.map_tmul _ _ s m).trans (congrArg (s ⊗ₜ[R, algebraMap R S] ·)
    (ModuleCat.extendRestrictScalarsAdj_unit_app_apply _ M m))).trans
      (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ s _).symm

end CategoryTheory.Comonad.Coalgebra
