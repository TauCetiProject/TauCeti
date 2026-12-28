/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import TauCeti.Algebra.Category.ModuleCat.Tower.Product
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Towers of modules of homomorphisms

Let `A` be a commutative ring and `F₀ → F₁ → F₂ → ⋯` a sequence of `A`-modules. For an `A`-module
`Y`, the modules `Hom_A(Fₙ, Y)` form a tower `Hom_A(F₀, Y) ← Hom_A(F₁, Y) ← ⋯`, functorially in `Y`
(`TauCeti.ModuleTower.ihomTower`). By the universal property of the colimit, its limit is
`Hom_A(colim Fₙ, Y)` (`TauCeti.ModuleTower.ihomIsoLim`). If `Y` is injective, then its `lim¹`
vanishes (`TauCeti.ModuleTower.subsingleton_limOne_ihomTower`): a map `⨁ₙ Fₙ → Y` extends along the
injective telescope map `⨁ₙ Fₙ → ⨁ₙ Fₙ`, whose cokernel is `colim Fₙ`. For a general `Y`, this
`lim¹` is the kernel of `Ext¹_A(colim Fₙ, Y) → lim Ext¹_A(Fₙ, Y)`.

For the sequence `A →a₀ A →a₁ A → ⋯` the tower is `Y ←a₀ Y ←a₁ Y ← ⋯`, which has its own functorial
form `TauCeti.ModuleTower.seqSMul`.

## Main declarations

* `TauCeti.ModuleTower.ihomTower F`: the tower `Hom_A(F₀, Y) ← Hom_A(F₁, Y) ← ⋯`.
* `TauCeti.ModuleTower.subsingleton_limOne_ihomTower`: its `lim¹` vanishes for `Y` injective.
* `TauCeti.ModuleTower.ihomIsoLim`: its limit is `Hom_A(colim Fₙ, Y)`, naturally in `Y`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite DirectSum

universe u

namespace TauCeti.ModuleTower

variable {A : Type u} [CommRing A] (F : ℕ ⥤ ModuleCat.{u} A)

/-- For a sequence `F₀ → F₁ → ⋯` of modules, the functor sending a module `Y` to the tower
`Hom_A(F₀, Y) ← Hom_A(F₁, Y) ← ⋯` whose transitions are the restrictions along `Fₙ → Fₙ₊₁`. -/
@[expose]
def ihomTower : ModuleCat.{u} A ⥤ ModuleTower.{u} A :=
  (F.op ⋙ MonoidalClosed.internalHom).flip

/-- The `n`-th level of the tower `Hom_A(F₀, Y) ← Hom_A(F₁, Y) ← ⋯` is `Hom_A(Fₙ, Y)`. -/
@[simp]
theorem ihomTower_obj_obj (Y : ModuleCat.{u} A) (n : ℕ) :
    ((ihomTower F).obj Y).obj (op n) = (ihom (F.obj n)).obj Y :=
  (rfl)

/-- In each level, the map of towers induced by `f` is composition with `f`. -/
@[simp]
theorem ihomTower_map_app {Y Z : ModuleCat.{u} A} (f : Y ⟶ Z) (n : ℕ) :
    ((ihomTower F).map f).app (op n) = (ihom (F.obj n)).map f :=
  (rfl)

/-- The maps of the tower are the restrictions along the maps of the sequence `F`. -/
theorem ihomTower_obj_map_apply (Y : ModuleCat.{u} A) {m n : ℕᵒᵖ} (f : m ⟶ n)
    (φ : (ihom (F.obj m.unop)).obj Y) :
    ((ihomTower F).obj Y).map f φ = F.map f.unop ≫ φ :=
  ModuleCat.monoidalClosed_pre_app_apply Y (F.map f.unop) φ

/-- The composite transitions of the tower are the restrictions along the maps `Fₙ → Fₖ`. -/
@[simp]
theorem ihomTower_transitionOfLE_apply (Y : ModuleCat.{u} A) {n k : ℕ} (h : n ≤ k)
    (φ : (ihom (F.obj k)).obj Y) :
    ((ihomTower F).obj Y).transitionOfLE h φ = F.map (homOfLE h) ≫ φ := by
  rw [transitionOfLE_def]
  exact ihomTower_obj_map_apply F Y _ φ

/-- The transitions of the tower are the restrictions along the maps `Fₙ → Fₙ₊₁`. -/
@[simp]
theorem ihomTower_transition_apply (Y : ModuleCat.{u} A) (n : ℕ)
    (φ : (ihom (F.obj (n + 1))).obj Y) :
    ((ihomTower F).obj Y).transition n φ = F.map (homOfLE n.le_succ) ≫ φ := by
  rw [transition_def]
  exact ihomTower_obj_map_apply F Y _ φ

instance : (ihomTower F).Additive where

/-- **The tower of homomorphisms into an injective module has vanishing `lim¹`.** -/
theorem subsingleton_limOne_ihomTower (Y : ModuleCat.{u} A) [Module.Injective A Y] :
    Subsingleton ((ihomTower F).obj Y).limOne := by
  rw [subsingleton_limOne_iff]
  intro φ
  let φ' (n : ℕ) : F.obj n ⟶ Y := φ n
  -- Extend the map `⨁ₙ Fₙ → Y` given by the `φₙ` along the injective telescope map of `F`.
  obtain ⟨Ψ, hΨ⟩ := Module.Injective.out (ModuleCat.telescopeDiff F)
    (ModuleCat.telescopeDiff_injective F) (toModule A ℕ Y fun n ↦ (φ' n).hom)
  let ψ (n : ℕ) : F.obj n ⟶ Y := ModuleCat.ofHom (Ψ ∘ₗ lof A ℕ (fun n ↦ F.obj n) n)
  have h (n : ℕ) : ψ n - F.map (homOfLE n.le_succ) ≫ ψ (n + 1) = φ' n := by
    ext x
    simpa [ψ] using hΨ (lof A ℕ (fun n ↦ F.obj n) n x)
  exact ⟨ψ, funext fun n ↦ (shift_apply _ _ n).trans <|
    (congrArg (ψ n - ·) (ihomTower_transition_apply F Y n (ψ (n + 1)))).trans (h n)⟩

section Colimit

variable {F}

/-- The map from `Hom_A(M, Y)` to the limit of the tower `Hom_A(F₀, Y) ← Hom_A(F₁, Y) ← ⋯`, for a
cocone over `F` with point `M`: the family of restrictions along the legs of the cocone. -/
def ihomToLim (c : Cocone F) (Y : ModuleCat.{u} A) :
    (ihom c.pt).obj Y →ₗ[A] ((ihomTower F).obj Y).lim :=
  limLift _ (fun n ↦ ((MonoidalClosed.pre (c.ι.app n)).app Y).hom) fun n ↦ by
    refine LinearMap.ext fun φ ↦ (ihomTower_transition_apply F Y n _).trans ?_
    exact (congrArg (F.map (homOfLE n.le_succ) ≫ ·)
      (ModuleCat.monoidalClosed_pre_app_apply Y (c.ι.app (n + 1)) φ)).trans <|
        (c.w_assoc (homOfLE n.le_succ) φ).trans
          (ModuleCat.monoidalClosed_pre_app_apply Y (c.ι.app n) φ).symm

/-- The `n`-th coordinate of the family of `φ` is its restriction along the `n`-th leg. -/
@[simp]
theorem ihomToLim_apply_coe (c : Cocone F) (Y : ModuleCat.{u} A) (φ : (ihom c.pt).obj Y) (n : ℕ) :
    (ihomToLim c Y φ : Product ((ihomTower F).obj Y)) n = c.ι.app n ≫ φ :=
  (coe_limLift_apply _ _ _ φ n).trans (ModuleCat.monoidalClosed_pre_app_apply Y (c.ι.app n) φ)

/-- The map from `Hom_A(M, Y)` to the limit of the tower `Hom_A(Fₙ, Y)` is natural in `Y`. -/
theorem ihomToLim_natural (c : Cocone F) {Y Z : ModuleCat.{u} A} (f : Y ⟶ Z) :
    ihomToLim c Z ∘ₗ ((ihom c.pt).map f).hom =
      limMap ((ihomTower F).map f) ∘ₗ ihomToLim c Y := by
  refine LinearMap.ext fun φ ↦ Subtype.ext (funext fun n ↦ ?_)
  simp only [LinearMap.comp_apply, coe_limMap_apply, productMap_apply, ihomToLim_apply_coe,
    ihomTower_map_app]
  exact (congrArg (c.ι.app n ≫ ·) (ModuleCat.ihom_map_apply f φ)).trans <|
    (Category.assoc _ _ _).symm.trans (ModuleCat.ihom_map_apply f (c.ι.app n ≫ φ)).symm

/-- If `c` is a colimit cocone, linear maps `c.pt → Y` correspond to elements of the limit of the
tower `Hom_A(Fₙ, Y)`. -/
theorem ihomToLim_bijective {c : Cocone F} (hc : IsColimit c) (Y : ModuleCat.{u} A) :
    Function.Bijective (ihomToLim c Y) := by
  refine ⟨fun φ ψ h ↦ hc.hom_ext fun n ↦ ?_, fun y ↦ ?_⟩
  · have hn := congr_fun (congrArg Subtype.val h) n
    rwa [ihomToLim_apply_coe, ihomToLim_apply_coe] at hn
  · let y' (n : ℕ) : F.obj n ⟶ Y := y.val n
    have hy (n : ℕ) : F.map (homOfLE n.le_succ) ≫ y' (n + 1) = y' n :=
      (ihomTower_transition_apply F Y n _).symm.trans ((mem_lim _).1 y.property n)
    -- The transitions of the constant functor on `Y` are identities, by definition.
    let s : Cocone F := ⟨Y, NatTrans.ofSequence y' fun n ↦ (hy n).trans (Category.comp_id _).symm⟩
    exact ⟨hc.desc s, Subtype.ext (funext fun n ↦
      (ihomToLim_apply_coe c Y _ n).trans (hc.fac s n))⟩

/-- **`Hom_A(colim Fₙ, Y)` is the limit of the tower `Hom_A(Fₙ, Y)`**, naturally in `Y`. -/
def ihomIsoLim {c : Cocone F} (hc : IsColimit c) : ihom c.pt ≅ ihomTower F ⋙ limFunctor A :=
  -- By `ModuleCat.hom_comp`, the linear maps underlying the naturality square are those of
  -- `ihomToLim_natural`.
  NatIso.ofComponents (fun Y ↦ (LinearEquiv.ofBijective _ (ihomToLim_bijective hc Y)).toModuleIso)
    fun f ↦ ModuleCat.hom_ext (ihomToLim_natural c f)

/-- The isomorphism `ihomIsoLim` sends a map to the family of its restrictions to the `Fₙ`. -/
@[simp]
theorem ihomIsoLim_hom_app {c : Cocone F} (hc : IsColimit c) (Y : ModuleCat.{u} A) :
    (ihomIsoLim hc).hom.app Y = ModuleCat.ofHom (ihomToLim c Y) :=
  (rfl)

end Colimit

end TauCeti.ModuleTower
