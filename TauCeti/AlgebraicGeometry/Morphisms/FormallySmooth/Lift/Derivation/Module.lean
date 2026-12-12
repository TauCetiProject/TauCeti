/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Derivation.Sheaf
import Mathlib.Algebra.Module.TransferInstance
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# The sheaf of derivations into the ideal of a thickening is a sheaf of modules

Let `f : X ⟶ S` be a morphism of schemes, `i : T ⟶ T'` a morphism and `a : T ⟶ X`. The sheaf of
local derivations `TauCeti.AlgebraicGeometry.liftDerivationSheaf i a f` on `T'`, of derivations
of `𝒪_X` over `𝒪_S` into the ideal sheaf `I` of `i` along `a`, is a sheaf of `𝒪_{T'}`-modules: a
section `t` of `𝒪_{T'}` over `U` multiplies the values of a local derivation over `U`, which stay
in `I` because `I` is an ideal. When `i` is a first-order thickening, `I` acts by zero
(`TauCeti.AlgebraicGeometry.LocalLiftDerivation.smul_eq_zero_of_app_eq_zero`), since `I² = 0`;
so the `𝒪_{T'}`-module structure is annihilated by `I` and would descend to `𝒪_T = 𝒪_{T'}/I`, as
for `Hom_{𝒪_T}(a^* Ω_{X/S}, I)` in Stacks, Lemma 37.9.5 (04FJ) and Remark 37.9.6 (04FK). Neither
that descent nor the identification with `Hom_{𝒪_T}(a^* Ω_{X/S}, I)` is formalized here.

## Main definitions

* `TauCeti.AlgebraicGeometry.LocalLiftDerivation.instModule`: the local derivations over `U` form
  a `Γ(T', U)`-module.
* `TauCeti.AlgebraicGeometry.liftDerivationModule i a f`: the sheaf of local derivations as a sheaf
  of `𝒪_{T'}`-modules, an object of `T'.Modules`.

## Main results

* `TauCeti.AlgebraicGeometry.LocalLiftDerivation.restrict_smul`: restriction is semilinear over
  the restriction of sections of `𝒪_{T'}`.
* `TauCeti.AlgebraicGeometry.LocalLiftDerivation.smul_eq_zero_of_app_eq_zero`: for a first-order
  thickening, sections of the ideal sheaf act by zero.

## References

* [Stacks Project, Lemma 37.9.5](https://stacks.math.columbia.edu/tag/04FJ) and
  [Remark 37.9.6](https://stacks.math.columbia.edu/tag/04FK).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

variable {T T' X S : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ X} {f : X ⟶ S}

namespace LocalLiftDerivation

variable {U : T'.Opens}

/-- Multiplying the values of a local derivation by the restrictions of a section of `𝒪_{T'}`
gives a local derivation. -/
theorem isLocalLiftDerivation_smul (t : Γ(T', U)) (D : LocalLiftDerivation i a f U) :
    IsLocalLiftDerivation i a f
      (fun V U' x ↦ T'.presheaf.map (homOfLE U'.property.1).op t * D.val V U' x) := by
  have hD := D.isLocalLiftDerivation
  refine ⟨fun V U' h x y ↦ ?_, fun V U' h x ↦ ?_, fun h h' hV hU x ↦ ?_,
    fun V U' h x y x' y' hx hy ↦ ?_, fun W V U' h e s ↦ ?_⟩
  · simp only [hD.map_add, mul_add]
  · simp only [map_mul, hD.app_apply_eq_zero, mul_zero]
  · simp only [hD.apply_map h h' hV hU x, map_mul]
    exact congrArg (· * _) (TopCat.Presheaf.restrict_restrict hU h.1 t).symm
  · simp only [hD.leibniz V U' h x y x' y' hx hy]
    ring
  · simp only [hD.map_appLE, mul_zero]

/-- Sections of `𝒪_{T'}` over `U` act on local derivations over `U` by multiplying their
values. -/
instance instSMul : SMul Γ(T', U) (LocalLiftDerivation i a f U) where
  smul t D := ⟨fun V U' x ↦ T'.presheaf.map (homOfLE U'.property.1).op t * D.val V U' x,
    (mem_localLiftDerivations i a f).2 (isLocalLiftDerivation_smul t D)⟩

/-- The values of `t • D` are those of `D` multiplied by the restrictions of `t`. -/
@[simp]
theorem smul_val (t : Γ(T', U)) (D : LocalLiftDerivation i a f U) (V : X.Opens) (U')
    (x : Γ(X, V)) :
    (t • D).val V U' x = T'.presheaf.map (homOfLE U'.property.1).op t * D.val V U' x :=
  (rfl)

/-- The local derivations over `U` form a `Γ(T', U)`-module. -/
instance instModule : Module Γ(T', U) (LocalLiftDerivation i a f U) where
  one_smul D := by
    ext
    simp
  mul_smul t t' D := by
    ext
    simp [mul_assoc]
  smul_zero t := by
    ext
    simp
  smul_add t D D' := by
    ext
    simp [mul_add]
  add_smul t t' D := by
    ext
    simp [add_mul]
  zero_smul D := by
    ext
    simp

/-- Restriction of local derivations is semilinear over the restriction of sections of
`𝒪_{T'}`. -/
@[simp]
theorem restrict_smul {U₁ U₂ : T'.Opens} (hU : U₂ ≤ U₁) (t : Γ(T', U₁))
    (D : LocalLiftDerivation i a f U₁) :
    restrict hU (t • D) = T'.presheaf.map (homOfLE hU).op t • restrict hU D := by
  ext V U' x
  simp only [restrict_val, smul_val]
  exact congrArg (· * _) (TopCat.Presheaf.restrict_restrict U'.property.1 hU t).symm

/-- For a first-order thickening `i`, sections of the ideal sheaf of `i` act by zero on local
derivations, whose values lie in that ideal sheaf. -/
theorem smul_eq_zero_of_app_eq_zero [IsFirstOrderThickening i] {t : Γ(T', U)}
    (ht : i.app U t = 0) (D : LocalLiftDerivation i a f U) : t • D = 0 := by
  ext V U' x
  rw [smul_val]
  refine IsFirstOrderThickening.mul_eq_zero_of_app_eq_zero i ?_
    (D.isLocalLiftDerivation.app_apply_eq_zero V U'.val U'.property x)
  rw [i.app_presheaf_map_apply, ht, map_zero]

end LocalLiftDerivation

namespace LiftDerivation

/-- A global lift derivation is a local lift derivation over the top open. -/
def equivLocalTop : LiftDerivation i a f ≃+ LocalLiftDerivation i a f ⊤ where
  toFun D := ⟨fun V U x ↦ D.val V ⟨U.val, U.property.2⟩ x,
    let hD := D.isLiftDerivation
    (mem_localLiftDerivations i a f).2
      ⟨fun V U _ x y ↦ hD.map_add V U _ x y,
        fun V U _ x ↦ hD.app_apply_eq_zero V U _ x,
        fun _ _ hV hU x ↦ hD.apply_map _ _ hV hU x,
        fun V U _ x y x' y' hx hy ↦ hD.leibniz V U _ x y x' y' hx hy,
        fun W V U _ e s ↦ hD.map_appLE W V U _ e s⟩⟩
  invFun D := ⟨fun V U x ↦ D.val V ⟨U.val, le_top, U.property⟩ x,
    let hD := D.isLocalLiftDerivation
    (mem_liftDerivations i a f).2
      ⟨fun V U _ x y ↦ hD.map_add V U _ x y,
        fun V U _ x ↦ hD.app_apply_eq_zero V U _ x,
        fun _ _ hV hU x ↦ hD.apply_map _ _ hV hU x,
        fun V U _ x y x' y' hx hy ↦ hD.leibniz V U _ x y x' y' hx hy,
        fun W V U _ e s ↦ hD.map_appLE W V U _ e s⟩⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl)
  right_inv _ := LocalLiftDerivation.ext fun _ ⟨_, _⟩ _ ↦ rfl
  map_add' _ _ := LocalLiftDerivation.ext fun _ _ _ ↦ rfl

/-- Evaluate the associated top-open derivation on a local section. -/
@[simp]
theorem equivLocalTop_apply_val (D : LiftDerivation i a f) (V : X.Opens) (U) (x : Γ(X, V)) :
    (equivLocalTop D).val V U x = D.val V ⟨U.val, U.property.2⟩ x :=
  (rfl)

/-- Evaluate the global derivation associated to one over the top open. -/
@[simp]
theorem equivLocalTop_symm_apply_val (D : LocalLiftDerivation i a f ⊤) (V : X.Opens) (U)
    (x : Γ(X, V)) :
    (equivLocalTop.symm D).val V U x = D.val V ⟨U.val, le_top, U.property⟩ x :=
  (rfl)

/-- Global derivations form a module over the global sections of the thickened scheme. -/
instance moduleGlobalSections : Module Γ(T', ⊤) (LiftDerivation i a f) :=
  equivLocalTop.module Γ(T', ⊤)

/-- Evaluate scalar multiplication by a global section on a local section. -/
@[simp]
theorem smul_val (r : Γ(T', ⊤)) (D : LiftDerivation i a f) (V : X.Opens) (U) (x : Γ(X, V)) :
    (r • D).val V U x =
      T'.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op r * D.val V U x := by
  -- Unfold the scalar action transported from the top-open derivations.
  change (equivLocalTop.symm (r • equivLocalTop D)).val V U x = _
  rw [equivLocalTop_symm_apply_val, LocalLiftDerivation.smul_val, equivLocalTop_apply_val]

end LiftDerivation

/-- The sections of `𝒪_{T'}` act on the sections of the presheaf of derivations. -/
noncomputable instance instModuleLiftDerivationPresheafObj (U : (Opens T')ᵒᵖ) :
    Module (T'.ringCatSheaf.obj.obj U) ((liftDerivationPresheaf i a f).obj U) :=
  inferInstanceAs (Module Γ(T', U.unop) (LocalLiftDerivation i a f U.unop))

variable (i a f) in
/-- **The sheaf of derivations as a sheaf of modules.** The sheaf of local derivations
`liftDerivationSheaf i a f`, with sections of `𝒪_{T'}` acting by multiplication of values, is a
sheaf of `𝒪_{T'}`-modules. -/
@[expose] noncomputable def liftDerivationModule : T'.Modules where
  val := PresheafOfModules.ofPresheaf (liftDerivationPresheaf i a f)
    fun _ _ g t D ↦ LocalLiftDerivation.restrict_smul g.unop.le t D
  isSheaf := isSheaf_liftDerivationPresheaf i a f

/-- The underlying presheaf of abelian groups of `liftDerivationModule i a f` is the presheaf of
local derivations. -/
@[simp]
theorem liftDerivationModule_presheaf :
    (liftDerivationModule i a f).val.presheaf = liftDerivationPresheaf i a f :=
  (rfl)

/-- The sections of `liftDerivationModule i a f` over `U` are the local derivations over `U`, with
`Γ(T', U)` acting by multiplication of values. -/
theorem liftDerivationModule_smul (U : T'.Opens) (t : Γ(T', U))
    (D : (liftDerivationModule i a f).val.obj (op U)) :
    t • D = (show LocalLiftDerivation i a f U from t • (show LocalLiftDerivation i a f U from D)) :=
  (rfl)

end TauCeti.AlgebraicGeometry
