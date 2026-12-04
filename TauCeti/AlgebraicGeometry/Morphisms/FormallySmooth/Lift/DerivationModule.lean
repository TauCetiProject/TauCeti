/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.DerivationSheaf
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# The sheaf of derivations into the ideal of a thickening is a sheaf of modules

Let `f : X ⟶ S` be a morphism of schemes, `i : T ⟶ T'` a morphism and `a : T ⟶ X`. The sheaf of
local derivations `TauCeti.AlgebraicGeometry.liftDerivationSheaf i a f` on `T'`, of derivations
of `𝒪_X` over `𝒪_S` into the ideal sheaf `I` of `i` along `a`, is a sheaf of `𝒪_{T'}`-modules: a
section `t` of `𝒪_{T'}` over `U` multiplies the values of a local derivation over `U`, which stay
in `I` because `I` is an ideal. When `i` is a first-order thickening, `I` acts by zero
(`TauCeti.AlgebraicGeometry.LocalLiftDerivation.smul_eq_zero_of_app_eq_zero`), since `I² = 0`;
so the module structure is one over `𝒪_T = 𝒪_{T'}/I`, as for `Hom_{𝒪_T}(a^* Ω_{X/S}, I)` in
Stacks, Lemma 37.9.5 (04FJ) and Remark 37.9.6 (04FK).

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

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

variable {T T' X S : Scheme.{u}} {i : T ⟶ T'} {a : T ⟶ X} {f : X ⟶ S}

namespace LocalLiftDerivation

variable {U : T'.Opens}

/-- Restricting a section of `T'` twice is restricting it once. -/
private theorem map_map_homOfLE {U₁ U₂ : T'.Opens} (h₁ : U₁ ≤ U) (h₂ : U₂ ≤ U₁) (t : Γ(T', U)) :
    T'.presheaf.map (homOfLE h₂).op (T'.presheaf.map (homOfLE h₁).op t) =
      T'.presheaf.map (homOfLE (h₂.trans h₁)).op t := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  -- Both sides restrict along the unique morphism `U₂ ⟶ U` of the thin category of opens.
  rfl

/-- The values of `t • D`: the values of `D` multiplied by the restrictions of `t`. -/
def smulData (t : Γ(T', U)) (D : LocalLiftDerivationData i a U) :
    LocalLiftDerivationData i a U :=
  fun V U' x ↦ T'.presheaf.map (homOfLE U'.property.1).op t * D V U' x

/-- Multiplying the values of a local derivation by the restrictions of a section of `𝒪_{T'}`
gives a local derivation. -/
theorem isLocalLiftDerivation_smulData (t : Γ(T', U)) (D : LocalLiftDerivation i a f U) :
    IsLocalLiftDerivation i a f (smulData t D.val) := by
  have hD := D.isLocalLiftDerivation
  refine ⟨fun V U' h x y ↦ ?_, fun V U' h x ↦ ?_, fun h h' hV hU x ↦ ?_,
    fun V U' h x y x' y' hx hy ↦ ?_, fun W V U' h e s ↦ ?_⟩
  · simp only [smulData, hD.map_add, mul_add]
  · simp only [smulData, map_mul, hD.app_apply_eq_zero, mul_zero]
  · simp only [smulData, hD.apply_map h h' hV hU x, map_mul, map_map_homOfLE]
  · simp only [smulData, hD.leibniz V U' h x y x' y' hx hy]
    ring
  · simp only [smulData, hD.map_appLE, mul_zero]

/-- Sections of `𝒪_{T'}` over `U` act on local derivations over `U` by multiplying their
values. -/
instance instSMul : SMul Γ(T', U) (LocalLiftDerivation i a f U) where
  smul t D :=
    ⟨smulData t D.val, (mem_localLiftDerivations i a f).2 (isLocalLiftDerivation_smulData t D)⟩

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
  simp [map_map_homOfLE]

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

/-- The sections of `𝒪_{T'}` act on the sections of the presheaf of derivations. -/
noncomputable instance instModuleLiftDerivationPresheafObj (U : (Opens T')ᵒᵖ) :
    Module (T'.ringCatSheaf.obj.obj U) ((liftDerivationPresheaf i a f).obj U) :=
  inferInstanceAs (Module Γ(T', U.unop) (LocalLiftDerivation i a f U.unop))

variable (i a f) in
/-- **The sheaf of derivations as a sheaf of modules.** The sheaf of local derivations
`liftDerivationSheaf i a f`, with sections of `𝒪_{T'}` acting by multiplication of values, is a
sheaf of `𝒪_{T'}`-modules. -/
noncomputable def liftDerivationModule : T'.Modules where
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
