/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.CharacterTwist
public import TauCeti.Geometry.Lie.Adjoint.Representation.Complexification
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.RepresentationTheory.Automorphic.Form
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Twist

/-!
# Multiplying smooth adelic functions by a character

Let `G` be the archimedean group and `D` the group of finite adelic points. A character
`χ : G × D → ℂˣ` that is smooth of finite level multiplies the smooth functions of finite level on
`G × D`. This multiplication does not commute with the actions by right translation and right
differentiation, but changes them by `χ`: with `dχ` the differential of `χ`,

`R(y) (χ f) = χ(y) χ R(y) f` and `R(X) (χ f) = χ R(X) f + dχ(X) χ f`.

So multiplication by `χ` is an isomorphism from a twist of the space of functions to that space. It
preserves each condition in the definition of an automorphic form: left invariance under a subgroup
on which `χ` is trivial, finiteness under a compact group and under the centre of the enveloping
algebra, and, when `χ` has moderate growth, moderate growth for a nonnegative height. Consequently,
if a space of functions is stable under multiplication by `χ` and `χ⁻¹`, then its irreducible
admissible subquotients are stable under twisting by `χ`. For the space of automorphic forms and a
character of the automorphic quotient, this says that the twist of an automorphic representation is
automorphic.

## Main definitions

* `TauCeti.adelicSmoothFunctions.smoothCharacters`: the group of characters of `G × D` that are
  smooth of finite level.
* `TauCeti.adelicSmoothFunctions.mulCharacter`: multiplication by such a character.
* `TauCeti.adelicSmoothFunctions.differential`: its differential, a character of the complexified
  Lie algebra.
* `TauCeti.adelicSmoothFunctions.pairCharacter`, `TauCeti.adelicSmoothFunctions.finitePart`: its
  archimedean and finite parts, as homomorphisms on the group of smooth characters.

## Main results

* `TauCeti.adelicSmoothFunctions.continuous_of_mem_smoothCharacters`,
  `TauCeti.adelicSmoothFunctions.mem_smoothCharacters_iff_continuous`: a character of `G × D` is
  smooth of finite level exactly when it is continuous.
* `TauCeti.adelicSmoothFunctions.ofReal_comp_mem_of_map_mul_eq_add`: a continuous additive character
  of `G × D`, such as the logarithm of the idele norm, is smooth of finite level.
* `TauCeti.adelicSmoothFunctions.rightTranslate_mulCharacter`,
  `TauCeti.adelicSmoothFunctions.derivedAction_mulCharacter`: the two formulas above.
* `TauCeti.adelicSmoothFunctions.representation_mulCharacter`: the action of the enveloping algebra
  on `χ f`.
* `TauCeti.adelicSmoothFunctions.hasDerivAt_apply_mulInvariantExp_smul_zero`: the differential of
  `χ` at `X` is the derivative of `s ↦ χ(exp(sX), 1)` at `0`.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_mulCharacter_iff`,
  `TauCeti.adelicSmoothFunctions.map_mulCharacter_automorphicForms`: for a nonnegative height,
  respectively one that is at least one, multiplication by a character that is trivial on `Γ` and
  has moderate growth together with its inverse preserves and reflects automorphic forms.
* `TauCeti.adelicSmoothFunctions.isAutomorphicForm_characterUnit_iff`: which characters are
  automorphic forms.
* `isIrreducibleAdmissibleSubquotientOf_twist_iff_of_mulCharacter_mem_range_iff`, in the namespace
  `TauCeti.adelicSmoothFunctions`: twisting preserves the irreducible admissible subquotients of a
  space of functions stable under `χ`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.2 and 4.6.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold LieAlgebra

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D]

/-! ### Smooth characters -/

variable (I G D) in
/-- The group of characters of `G × D` that are smooth functions of finite level. -/
def smoothCharacters : Subgroup (G × D →* ℂˣ) where
  carrier := {χ | (fun p ↦ (χ p : ℂ)) ∈ adelicSmoothFunctions I G D}
  one_mem' := by
    have h : (fun p ↦ ((1 : G × D →* ℂˣ) p : ℂ)) = 1 := funext fun p ↦ by simp
    simpa only [Set.mem_ofPred_eq, h] using one_mem (adelicSmoothFunctions I G D)
  mul_mem' {χ ψ} h h' := by
    have e : (fun p ↦ ((χ * ψ) p : ℂ)) = (fun p ↦ (χ p : ℂ)) * fun p ↦ (ψ p : ℂ) :=
      funext fun p ↦ by simp
    simpa only [Set.mem_ofPred_eq, e] using mul_mem h h'
  inv_mem' {χ} h := by
    obtain ⟨J, h⟩ := mem_iff.mp h
    have hJ := mem_level_iff.mp h
    refine mem_iff.mpr ⟨J, mem_level_iff.mpr ⟨fun t ↦ ?_, fun x ↦ (hJ.2 x).trans ?_⟩⟩
    · have h' : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ (χ (x, t) : ℂ)⁻¹ := fun x ↦
        (contDiffAt_inv ℝ (χ (x, t)).ne_zero).contMDiffAt.comp x (hJ.1 t x)
      simpa using h'
    · simpa [Function.comp_def] using
        rightTranslationStabilizer_le_comp (fun t ↦ (χ (x, t) : ℂ)) Inv.inv

theorem mem_smoothCharacters {χ : G × D →* ℂˣ} :
    χ ∈ smoothCharacters I G D ↔ (fun p ↦ (χ p : ℂ)) ∈ adelicSmoothFunctions I G D :=
  (Iff.rfl)

/-- A smooth character as an invertible smooth function of finite level. -/
def characterUnit : smoothCharacters I G D →* (adelicSmoothFunctions I G D)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun χ ↦ ⟨_, χ.property⟩
      -- The unit and the products are pointwise by definition on both sides.
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }

@[simp]
theorem characterUnit_apply (χ : smoothCharacters I G D) (p : G × D) :
    (characterUnit χ : adelicSmoothFunctions I G D).val p = χ.val p :=
  (rfl)

/-- **Multiplication by a smooth character** on the smooth functions of finite level. -/
def mulCharacter :
    smoothCharacters I G D →* adelicSmoothFunctions I G D ≃ₗ[ℂ] adelicSmoothFunctions I G D :=
  (Units.mulLeftLinearEquiv ℂ (adelicSmoothFunctions I G D)).comp characterUnit

theorem mulCharacter_eq_mul (χ : smoothCharacters I G D) (f : adelicSmoothFunctions I G D) :
    mulCharacter χ f = characterUnit χ * f :=
  (rfl)

@[simp]
theorem mulCharacter_apply (χ : smoothCharacters I G D) (f : adelicSmoothFunctions I G D)
    (p : G × D) : (mulCharacter χ f).val p = χ.val p * f.val p :=
  (rfl)

@[simp]
theorem mulCharacter_symm_apply (χ : smoothCharacters I G D) (f : adelicSmoothFunctions I G D)
    (p : G × D) : ((mulCharacter χ).symm f).val p = (χ.val p : ℂ)⁻¹ * f.val p := by
  rw [← LinearEquiv.coe_inv, ← map_inv, mulCharacter_apply]
  simp

/-- **Multiplication by `χ` twists right translation by `χ`.** -/
theorem rightTranslate_mulCharacter [ContMDiffMul I ∞ G] [ContinuousConstSMul (ConjAct D) D]
    (χ : smoothCharacters I G D) (y : G × D) (f : adelicSmoothFunctions I G D) :
    rightTranslate I G D y (mulCharacter χ f) =
      (χ.val y : ℂ) • mulCharacter χ (rightTranslate I G D y f) := by
  refine Subtype.ext (funext fun p ↦ ?_)
  have h : χ.val (p.1 * y.1, p.2 * y.2) = χ.val p * χ.val y := map_mul χ.val p y
  simp [h]
  ring

/-- The function `χ` is an eigenvector of right translation, with eigenvalue `χ`. -/
@[simp]
theorem rightTranslate_characterUnit [ContMDiffMul I ∞ G] [ContinuousConstSMul (ConjAct D) D]
    (χ : smoothCharacters I G D) (y : G × D) :
    rightTranslate I G D y (characterUnit χ : adelicSmoothFunctions I G D) =
      (χ.val y : ℂ) • (characterUnit χ : adelicSmoothFunctions I G D) := by
  simpa [mulCharacter_eq_mul] using rightTranslate_mulCharacter χ y 1

/-- The function `χ` is an eigenvector of right translation by the group `D` of finite
adelic points, with eigenvalue the finite part of `χ`. -/
@[simp]
theorem finiteRightTranslate_characterUnit [ContinuousConstSMul (ConjAct D) D]
    (χ : smoothCharacters I G D) (t : D) :
    finiteRightTranslate I G D t (characterUnit χ : adelicSmoothFunctions I G D) =
      (χ.val (1, t) : ℂ) • (characterUnit χ : adelicSmoothFunctions I G D) := by
  refine Subtype.ext (funext fun p ↦ ?_)
  have h : χ.val (p.1, p.2 * t) = χ.val p * χ.val (1, t) := by
    simp [← map_mul, Prod.mul_def]
  simp [h, mul_comm]

/-! ### The differential of a character -/

section Differential

variable [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

private theorem derivedAction_characterUnit (χ : smoothCharacters I G D)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    derivedAction I G D X (characterUnit χ : adelicSmoothFunctions I G D) =
      (derivedAction I G D X (characterUnit χ : adelicSmoothFunctions I G D)).val 1 •
        (characterUnit χ : adelicSmoothFunctions I G D) := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
    refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
    -- Along `x exp(sX)` the character is `χ(x, t)` times its values along `exp(sX)`.
    have h := hasDerivAt_apply_mul_mulInvariantExp_smul_zero X (characterUnit χ).val x t
    have h₁ := (hasDerivAt_apply_mul_mulInvariantExp_smul_zero X (characterUnit χ).val 1
      (1 : D)).const_mul (χ.val (x, t) : ℂ)
    have e := h.unique (h₁.congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp only [characterUnit_apply, one_mul, ← Units.val_mul, ← map_mul, Prod.mk_mul_mk,
        mul_one]))
    simp only [Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, characterUnit_apply, e,
      Prod.one_eq_mk]
    ring
  | add X Y hX hY =>
    rw [map_add, LinearMap.add_apply, Subalgebra.coe_add, Pi.add_apply, add_smul, ← hX, ← hY]

/-- **The differential of a smooth character**, a character of the complexified Lie algebra. -/
def differential (χ : smoothCharacters I G D) :
    LieCharacter ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) where
  toFun X := (derivedAction I G D X (characterUnit χ : adelicSmoothFunctions I G D)).val 1
  map_add' X Y := by simp
  map_smul' c X := by simp
  map_lie' {X Y} := by
    -- The operators of `X` and `Y` have the common eigenvector `χ`, so their commutator kills it.
    obtain ⟨a, ha⟩ : ∃ a : ℂ, derivedAction I G D X (characterUnit χ).val =
        a • (characterUnit χ).val := ⟨_, derivedAction_characterUnit χ X⟩
    obtain ⟨b, hb⟩ : ∃ b : ℂ, derivedAction I G D Y (characterUnit χ).val =
        b • (characterUnit χ).val := ⟨_, derivedAction_characterUnit χ Y⟩
    have h : derivedAction I G D ⁅X, Y⁆ (characterUnit χ : adelicSmoothFunctions I G D) = 0 := by
      rw [LieHom.map_lie, Module.End.commutator_apply, hb, ha, map_smul, map_smul, ha, hb,
        smul_comm, sub_self]
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    simpa using congrArg (fun f ↦ f.val 1) h

/-- The differential of `χ` at `X` is the value at `1` of the right derivative of `χ` along `X`. -/
theorem differential_apply (χ : smoothCharacters I G D) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    differential χ X =
      (derivedAction I G D X (characterUnit χ : adelicSmoothFunctions I G D)).val 1 :=
  (rfl)

/-- The function `χ` is an eigenvector of right differentiation, with eigenvalue the
differential. -/
theorem derivedAction_characterUnit_eq_smul (χ : smoothCharacters I G D)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    derivedAction I G D X (characterUnit χ : adelicSmoothFunctions I G D) =
      differential χ X • (characterUnit χ : adelicSmoothFunctions I G D) :=
  derivedAction_characterUnit χ X

/-- **Multiplication by `χ` twists right differentiation by the differential of `χ`.** -/
theorem derivedAction_mulCharacter (χ : smoothCharacters I G D)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : adelicSmoothFunctions I G D) :
    derivedAction I G D X (mulCharacter χ f) =
      mulCharacter χ (derivedAction I G D X f) + differential χ X • mulCharacter χ f := by
  rw [mulCharacter_eq_mul, derivedAction_mul, derivedAction_characterUnit_eq_smul,
    mulCharacter_eq_mul, mul_smul_comm, mul_comm f]

@[simp]
theorem differential_mul (χ ψ : smoothCharacters I G D) :
    differential (χ * ψ) = differential χ + differential ψ :=
  LieHom.ext fun X ↦ by
    rw [differential_apply, map_mul, Units.val_mul, derivedAction_mul,
      derivedAction_characterUnit_eq_smul, derivedAction_characterUnit_eq_smul]
    simp [add_comm]

@[simp]
theorem differential_one : differential (1 : smoothCharacters I G D) = 0 := by
  simpa using differential_mul (1 : smoothCharacters I G D) 1

@[simp]
theorem differential_inv (χ : smoothCharacters I G D) :
    differential χ⁻¹ = -differential χ :=
  eq_neg_of_add_eq_zero_left (by rw [← differential_mul, inv_mul_cancel, differential_one])

attribute [local instance] instLieGroupOne ContMDiffMul.boundarylessManifold

/-- **The differential of `χ` as a derivative**: on a real tangent vector `X` it is the derivative
of `s ↦ χ(exp(sX), 1)` at `0`. -/
theorem hasDerivAt_apply_mulInvariantExp_smul_zero (χ : smoothCharacters I G D)
    (X : GroupLieAlgebra I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun s : ℝ ↦ (χ.val (mulInvariantExp (I := I) (G := G) (s • X), 1) : ℂ))
      (differential χ (1 ⊗ₜ[ℝ] X)) 0 := by
  simpa only [differential_apply, characterUnit_apply, one_mul, Prod.one_eq_mk] using
    hasDerivAt_apply_mul_mulInvariantExp_smul_zero X (characterUnit χ).val 1 (1 : D)

private theorem differential_one_tmul_tangentAd (χ : smoothCharacters I G D) (g : G)
    (X : GroupLieAlgebra I G) :
    differential χ (1 ⊗ₜ[ℝ] Lie.tangentAd (I := I) g X) = differential χ (1 ⊗ₜ[ℝ] X) := by
  refine (hasDerivAt_apply_mulInvariantExp_smul_zero χ _).unique
    ((hasDerivAt_apply_mulInvariantExp_smul_zero χ X).congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
  -- `conj_mulInvariantExp` is stated for smoothness `3`. Its `T2Space` instance agrees with the one
  -- above by proof irrelevance.
  have : LieGroup I 3 G := .of_le (m := 3) (n := ∞) (by norm_cast)
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hc := Lie.conj_mulInvariantExp (I := I) g (s • X)
  dsimp only at hc
  simp only [map_smul] at hc ⊢
  rw [← hc]
  have hm : χ.val (g * mulInvariantExp (I := I) (G := G) (s • X) * g⁻¹, 1) =
      χ.val (g, 1) * χ.val (mulInvariantExp (I := I) (G := G) (s • X), 1) * χ.val (g, 1)⁻¹ := by
    simp only [← map_mul, Prod.inv_mk, Prod.mk_mul_mk, mul_one, inv_one]
  rw [hm, map_inv, mul_inv_cancel_comm]

/-- The differential is invariant under the adjoint action of the archimedean group. -/
@[simp]
theorem differential_complexAd (χ : smoothCharacters I G D) (g : G)
    (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
    differential χ (Lie.complexAd I G g X) = differential χ X := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [Lie.complexAd_tmul, TensorProduct.tmul_eq_smul_one_tmul,
      TensorProduct.tmul_eq_smul_one_tmul z X, map_smul, map_smul,
      differential_one_tmul_tangentAd]
  | add X Y hX hY => rw [map_add, map_add, map_add, hX, hY]

/-- Multiplication by `χ`, as a morphism of Lie modules from the twist by the differential. -/
def mulCharacterLieModuleHom (χ : smoothCharacters I G D) :
    LieCharacterTwist (differential χ) (adelicSmoothFunctions I G D)
      →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ adelicSmoothFunctions I G D where
  toLinearMap := (mulCharacter χ).toLinearMap ∘ₗ
    (LieCharacterTwist.linearEquiv (differential χ) _).toLinearMap
  map_lie' {X f} := by
    simp [lie_eq_derivedAction, derivedAction_mulCharacter]

@[simp]
theorem mulCharacterLieModuleHom_apply (χ : smoothCharacters I G D)
    (f : LieCharacterTwist (differential χ) (adelicSmoothFunctions I G D)) :
    mulCharacterLieModuleHom χ f = mulCharacter χ f.ofTwist := by
  simp [mulCharacterLieModuleHom, ← LieModuleHom.coe_toLinearMap]

open _root_.TauCeti.UniversalEnvelopingAlgebra

/-- The enveloping algebra acts on `χ f` through the shift `X ↦ X + dχ(X)`:
`R(u) (χ f) = χ R(u') f`, where `u'` is the image of `u` under the shift. -/
theorem representation_mulCharacter (χ : smoothCharacters I G D)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))
    (f : adelicSmoothFunctions I G D) :
    representation ℂ _ (adelicSmoothFunctions I G D) u (mulCharacter χ f) =
      mulCharacter χ (representation ℂ _ (adelicSmoothFunctions I G D)
        (LieCharacter.envelopingShift (differential χ) u) f) := by
  simpa only [mulCharacterLieModuleHom_apply, ofTwist_representation,
    LieCharacterTwist.ofTwist_toTwist] using
    (map_representation ℂ _ _ _ (mulCharacterLieModuleHom χ) u (.toTwist _ f)).symm

/-- **Multiplication by a smooth character preserves and reflects finiteness under the centre of the
enveloping algebra.** -/
@[simp]
theorem isCenterFinite_mulCharacter_iff (χ : smoothCharacters I G D)
    {f : adelicSmoothFunctions I G D} :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (mulCharacter χ f) ↔
      IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f := by
  rw [← isCenterFinite_toTwist_iff (χ := differential χ) (m := f)]
  have h : mulCharacterLieModuleHom χ (.toTwist _ f) = mulCharacter χ f :=
    mulCharacterLieModuleHom_apply _ _
  refine h ▸ ⟨fun hf ↦ hf.of_injective fun a b hab ↦ ?_, fun hf ↦ hf.map _⟩
  rw [mulCharacterLieModuleHom_apply, mulCharacterLieModuleHom_apply] at hab
  exact LieCharacterTwist.ofTwist_injective ((mulCharacter χ).injective hab)

end Differential

/-! ### The conditions on an automorphic form -/

/-- Multiplication by a smooth character `θ` multiplies the character of a left-equivariant
function by the restriction of `θ`. -/
theorem mulCharacter_mem_leftEquivariant_iff {θ : smoothCharacters I G D} {Δ : Subgroup (G × D)}
    {χ χ' : Δ →* ℂˣ} (hχ : ∀ δ : Δ, χ' δ = θ.val δ * χ δ) {f : adelicSmoothFunctions I G D} :
    mulCharacter θ f ∈ leftEquivariant I χ' ↔ f ∈ leftEquivariant I χ := by
  simp only [mem_leftEquivariant_iff, mulCharacter_apply]
  refine forall₂_congr fun δ x ↦ ?_
  rw [map_mul, hχ, Units.val_mul, Units.val_mul, mul_mul_mul_comm]
  exact mul_right_inj' (mul_ne_zero (θ.val δ).ne_zero (θ.val x).ne_zero)

/-- Multiplication by a character trivial on `Γ` preserves and reflects left invariance under
`Γ`. -/
theorem mulCharacter_mem_leftInvariant_iff {χ : smoothCharacters I G D} {Γ : Subgroup (G × D)}
    (hχ : Γ ≤ χ.val.ker) {f : adelicSmoothFunctions I G D} :
    mulCharacter χ f ∈ leftInvariant I Γ ↔ f ∈ leftInvariant I Γ := by
  rw [← leftEquivariant_one]
  exact mulCharacter_mem_leftEquivariant_iff fun γ ↦ by simp [MonoidHom.mem_ker.mp (hχ γ.property)]

/-- A smooth character is left invariant under `Γ` exactly when it is trivial on `Γ`. -/
@[simp]
theorem characterUnit_mem_leftInvariant_iff {χ : smoothCharacters I G D} {Γ : Subgroup (G × D)} :
    (characterUnit χ : adelicSmoothFunctions I G D) ∈ leftInvariant I Γ ↔ Γ ≤ χ.val.ker := by
  simp only [mem_leftInvariant_iff, characterUnit_apply, map_mul, Units.val_mul]
  exact forall₂_congr fun γ _ ↦ ⟨fun h ↦ Units.ext (by simpa using h 1), fun h x ↦ by
    rw [MonoidHom.mem_ker.mp h, Units.val_one, one_mul]⟩

/-- Multiplication by a smooth character preserves and reflects finiteness under right translation
by any monoid mapping to `G × D`, such as a maximal compact subgroup of `G`. -/
@[simp]
theorem isGFinite_mulCharacter_iff [ContMDiffMul I ∞ G] [ContinuousConstSMul (ConjAct D) D]
    {K : Type*} [Monoid K] (j : K →* G × D) (χ : smoothCharacters I G D)
    {f : adelicSmoothFunctions I G D} :
    Representation.IsGFinite ((rightTranslate I G D).comp j) (mulCharacter χ f) ↔
      Representation.IsGFinite ((rightTranslate I G D).comp j) f := by
  let ρ := (rightTranslate I G D).comp j
  let e : (Representation.charTwist (χ.val.comp j) ρ).Equiv ρ :=
    .mk (mulCharacter χ) fun a ↦ LinearMap.ext fun f ↦ by
      simp [ρ, rightTranslate_mulCharacter]
  rw [← Representation.isGFinite_charTwist_iff (χ.val.comp j) ρ f]
  exact ⟨fun h ↦ h.of_injective e.toIntertwiningMap e.injective, fun h ↦ h.map e.toIntertwiningMap⟩

/-- For a nonnegative height, multiplication by a character of moderate growth preserves moderate
growth. -/
theorem hasModerateGrowth_mulCharacter {ht : G × D → ℝ} (h₀ : ∀ x, 0 ≤ ht x)
    {χ : smoothCharacters I G D} (hχ : HasModerateGrowth ht fun p ↦ (χ.val p : ℂ))
    {f : adelicSmoothFunctions I G D} (hf : HasModerateGrowth ht f.val) :
    HasModerateGrowth ht (mulCharacter χ f).val :=
  (hχ.mul hf h₀).of_norm_le fun p ↦ by simp

/-- For a nonnegative height, multiplication by a character of moderate growth whose inverse has
moderate growth preserves and reflects moderate growth. -/
theorem hasModerateGrowth_mulCharacter_iff {ht : G × D → ℝ} (h₀ : ∀ x, 0 ≤ ht x)
    {χ : smoothCharacters I G D} (hχ : HasModerateGrowth ht fun p ↦ (χ.val p : ℂ))
    (hχ' : HasModerateGrowth ht fun p ↦ (χ.val p : ℂ)⁻¹) {f : adelicSmoothFunctions I G D} :
    HasModerateGrowth ht (mulCharacter χ f).val ↔ HasModerateGrowth ht f.val :=
  ⟨fun hf ↦ (hχ'.mul hf h₀).of_norm_le fun p ↦ by simp, hasModerateGrowth_mulCharacter h₀ hχ⟩

section AutomorphicForm

variable [LieGroup I ∞ G] [CompleteSpace E] [ContinuousConstSMul (ConjAct D) D]
  {Γ : Subgroup (G × D)} {K : Subgroup G} {height : G × D → ℝ} {f : adelicSmoothFunctions I G D}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Multiplication by a character of the automorphic quotient preserves and reflects automorphic
forms.** The height is nonnegative, the character is trivial on `Γ`, and it and its inverse have
moderate growth. -/
theorem isAutomorphicForm_mulCharacter_iff (h₀ : ∀ x, 0 ≤ height x) {χ : smoothCharacters I G D}
    (hΓ : Γ ≤ χ.val.ker) (hχ : HasModerateGrowth height fun p ↦ (χ.val p : ℂ))
    (hχ' : HasModerateGrowth height fun p ↦ (χ.val p : ℂ)⁻¹) :
    IsAutomorphicForm Γ K height (mulCharacter χ f) ↔ IsAutomorphicForm Γ K height f :=
  ⟨fun hf ↦ ⟨(mulCharacter_mem_leftInvariant_iff hΓ).1 hf.left,
      (isGFinite_mulCharacter_iff _ χ).1 hf.compactFinite,
      (isCenterFinite_mulCharacter_iff χ).1 hf.centerFinite,
      (hasModerateGrowth_mulCharacter_iff h₀ hχ hχ').1 hf.growth⟩,
    fun hf ↦ ⟨(mulCharacter_mem_leftInvariant_iff hΓ).2 hf.left,
      (isGFinite_mulCharacter_iff _ χ).2 hf.compactFinite,
      (isCenterFinite_mulCharacter_iff χ).2 hf.centerFinite,
      (hasModerateGrowth_mulCharacter_iff h₀ hχ hχ').2 hf.growth⟩⟩

/-- **Multiplication by a character of the automorphic quotient maps the space of automorphic forms
onto itself**, if the character is trivial on `Γ` and it and its inverse have moderate growth. -/
theorem map_mulCharacter_automorphicForms {h : ∀ x, 1 ≤ height x} {χ : smoothCharacters I G D}
    (hΓ : Γ ≤ χ.val.ker) (hχ : HasModerateGrowth height fun p ↦ (χ.val p : ℂ))
    (hχ' : HasModerateGrowth height fun p ↦ (χ.val p : ℂ)⁻¹) :
    (automorphicForms I Γ K h).map (mulCharacter χ).toLinearMap = automorphicForms I Γ K h := by
  ext f
  rw [Submodule.mem_map_equiv, mem_automorphicForms, mem_automorphicForms,
    ← isAutomorphicForm_mulCharacter_iff (fun x ↦ zero_le_one.trans (h x)) hΓ hχ hχ',
    LinearEquiv.apply_symm_apply]

/-- **A smooth character is an automorphic form exactly when it is trivial on `Γ` and has moderate
growth.** Finiteness under `K` and under the centre of the enveloping algebra hold for every
character. -/
theorem isAutomorphicForm_characterUnit_iff {χ : smoothCharacters I G D} :
    IsAutomorphicForm Γ K height (characterUnit χ : adelicSmoothFunctions I G D) ↔
      Γ ≤ χ.val.ker ∧ HasModerateGrowth height fun p ↦ (χ.val p : ℂ) := by
  have h1 : (characterUnit χ : adelicSmoothFunctions I G D) = mulCharacter χ 1 := by
    rw [mulCharacter_eq_mul, mul_one]
  constructor
  · refine fun hf ↦ ⟨fun γ hγ ↦ MonoidHom.mem_ker.2 (Units.ext ?_),
      hf.growth.of_norm_le fun p ↦ by simp⟩
    simpa using mem_leftInvariant_iff.1 hf.left γ hγ 1
  · rintro ⟨hΓ, hχ⟩
    have one := IsAutomorphicForm.one (I := I) (D := D) (Γ := Γ) (K := K) (height := height)
    refine ⟨h1 ▸ (mulCharacter_mem_leftInvariant_iff hΓ).2 one.left,
      h1 ▸ (isGFinite_mulCharacter_iff _ χ).2 one.compactFinite,
      h1 ▸ (isCenterFinite_mulCharacter_iff χ).2 one.centerFinite, hχ.of_norm_le fun p ↦ by simp⟩

end AutomorphicForm

/-! ### Twists of spaces of functions -/

/-- The finite part of a smooth character, as a homomorphism on the group of smooth characters. -/
def finitePart : smoothCharacters I G D →* D →* ℂˣ :=
  (MonoidHom.compHom' (MonoidHom.inr G D)).comp (smoothCharacters I G D).subtype

@[simp]
theorem finitePart_apply (χ : smoothCharacters I G D) (t : D) : finitePart χ t = χ.val (1, t) :=
  (rfl)

theorem isSmoothCharacter_finitePart [SeparatelyContinuousMul D] (χ : smoothCharacters I G D) :
    IsSmoothCharacter (finitePart χ) := by
  obtain ⟨J, h⟩ := mem_iff.mp (mem_smoothCharacters.mp χ.property)
  refine isSmoothCharacter_iff.mpr (Subgroup.isOpen_mono (H₁ := J.toSubgroup) (fun t ht ↦ ?_)
    J.isOpen)
  have h' := mem_rightTranslationStabilizer.mp ((mem_level_iff.mp h).2 1 ht) 1
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  simpa [← Prod.one_eq_mk] using h'

/-- A character of `G × D` that is smooth of finite level is continuous. -/
theorem continuous_of_mem_smoothCharacters [SeparatelyContinuousMul D] {χ : G × D →* ℂˣ}
    (h : χ ∈ smoothCharacters I G D) : Continuous χ :=
  Units.isEmbedding_val₀.continuous_iff.2
    (adelicSmoothFunctions.continuous ⟨_, mem_smoothCharacters.1 h⟩)

/-- **A character of `G × D` is smooth of finite level exactly when it is continuous**, for a
finite-dimensional real Lie group `G` and a nonarchimedean group `D`. -/
theorem mem_smoothCharacters_iff_continuous [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    [NonarchimedeanGroup D] {χ : G × D →* ℂˣ} :
    χ ∈ smoothCharacters I G D ↔ Continuous χ := by
  refine ⟨continuous_of_mem_smoothCharacters, fun h ↦ ?_⟩
  have hval (x : G) (t : D) : χ (x, t) = χ (x, 1) * χ (1, t) := by simp [← map_mul]
  -- the finite part has open kernel, and the infinite part is a smooth homomorphism of Lie groups
  let f : D →ₜ* ℂˣ := ⟨χ.comp (MonoidHom.inr G D), h.comp (.prodMk_right 1)⟩
  have hinf : ContMDiff I 𝓘(ℝ, ℂ) ∞ (χ.comp (MonoidHom.inl G D)) :=
    Lie.contMDiff_of_continuous_monoidHom _ (h.comp (.prodMk_left 1))
  refine mem_smoothCharacters.2 (mem_iff.2 ⟨⟨f.ker, isSmoothCharacter_iff.1 f.isSmoothCharacter⟩,
    mem_level_iff.2 ⟨fun t ↦ ?_, fun x u hu ↦ mem_rightTranslationStabilizer.2 fun t ↦ ?_⟩⟩)
  · refine ((Units.contMDiff_val.comp hinf).mul
      (contMDiff_const (c := (χ (1, t) : ℂ)))).congr fun x ↦ ?_
    rw [hval x t]
    simp
  · have hu : χ (1, u) = 1 := MonoidHom.mem_ker.1 hu
    rw [show (x, t * u) = (x, t) * (1, u) by simp, map_mul, hu, mul_one]

/-- **A continuous additive character of `G × D` is smooth of finite level**, for a
finite-dimensional real Lie group `G` and a nonarchimedean group `D`. An example is the logarithm of
the idele norm. -/
theorem ofReal_comp_mem_of_map_mul_eq_add [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    [NonarchimedeanGroup D] {ℓ : G × D → ℝ} (hℓ : ∀ p q, ℓ (p * q) = ℓ p + ℓ q)
    (hc : Continuous ℓ) : (fun p ↦ (ℓ p : ℂ)) ∈ adelicSmoothFunctions I G D := by
  -- `ℓ` is the logarithm of the smooth character `exp ∘ ℓ`.
  let χ : G × D →* ℂˣ := MonoidHom.toHomUnits
    { toFun := fun p ↦ Complex.exp (ℓ p)
      map_one' := by simp [show ℓ 1 = 0 by simpa using hℓ 1 1]
      map_mul' := fun p q ↦ by rw [hℓ, Complex.ofReal_add, Complex.exp_add] }
  have hχ (p) : (χ p : ℂ) = Complex.exp (ℓ p) := MonoidHom.coe_toHomUnits _ p
  have hχc : Continuous χ := Units.isEmbedding_val₀.continuous_iff.2 <|
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hc)).congr fun p ↦ (hχ p).symm
  have hlog (p) : Complex.log (χ p) = ℓ p := by
    rw [hχ, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  obtain ⟨J, hJ⟩ := mem_iff.1
    (mem_smoothCharacters.1 ((mem_smoothCharacters_iff_continuous (I := I)).2 hχc))
  obtain ⟨hJ₁, hJ₂⟩ := mem_level_iff.1 hJ
  refine mem_iff.2 ⟨J, mem_level_iff.2 ⟨fun t ↦ ?_, fun x ↦ (hJ₂ x).trans ?_⟩⟩
  · have h : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ Complex.log (χ (x, t)) := fun x ↦
      ((Complex.contDiffAt_log (by
        rw [hχ, ← Complex.ofReal_exp]
        exact Complex.ofReal_mem_slitPlane.2 (Real.exp_pos _))).restrict_scalars ℝ).contMDiffAt.comp
          x (hJ₁ t x)
    simpa only [hlog] using h
  · simpa only [Function.comp_def, hlog] using
      rightTranslationStabilizer_le_comp (fun t ↦ (χ (x, t) : ℂ)) Complex.log

section Twist

variable [LieGroup I ∞ G] [CompleteSpace E] {K : Type*} [Monoid K]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The archimedean part of a smooth character, as a character of the pair consisting of the
complexified Lie algebra and a monoid `K` mapping to `G`. It is a homomorphism on the group of
smooth characters. -/
def pairCharacter (j : K →* G) :
    smoothCharacters I G D →* GKModule.PairCharacter ((Lie.complexAd I G).comp j) where
  toFun χ :=
    { toLieCharacter := differential χ
      toMonoidHom := χ.val.comp ((MonoidHom.inl G D).comp j)
      toLieCharacter_ad := fun a X ↦ differential_complexAd χ (j a) X }
  map_one' := GKModule.PairCharacter.ext differential_one (MonoidHom.one_comp _)
  map_mul' χ ψ := GKModule.PairCharacter.ext (differential_mul χ ψ) (MonoidHom.mul_comp _ _ _)

@[simp]
theorem pairCharacter_toLieCharacter (j : K →* G) (χ : smoothCharacters I G D) :
    (pairCharacter j χ).toLieCharacter = differential χ :=
  (rfl)

@[simp]
theorem pairCharacter_toMonoidHom_apply (j : K →* G) (χ : smoothCharacters I G D) (a : K) :
    (pairCharacter j χ).toMonoidHom a = χ.val (j a, 1) :=
  (rfl)

variable [SeparatelyContinuousMul D] {j : K →* G}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) W]
  {M : GKModule ((Lie.complexAd I G).comp j) V} {N : GKModule ((Lie.complexAd I G).comp j) W}

/-- **Twisting preserves the irreducible admissible subquotients of a space of functions.** Let the
joint module `A` be realized by `r` as a space of smooth functions of finite level, on which the
three actions are right differentiation, right translation by `K` and right translation by `D`.
Suppose that this space is stable under multiplication by the smooth character `χ` and by its
inverse. Then the twist of `B` by `χ` is an irreducible admissible subquotient of `A` exactly when
`B` is one.

For the space of automorphic forms and a character of moderate growth, together with its inverse, on
the automorphic quotient, stability holds by `mulCharacter_mem_leftInvariant_iff`,
`isGFinite_mulCharacter_iff`, `isCenterFinite_mulCharacter_iff` and
`hasModerateGrowth_mulCharacter_iff`. -/
theorem isIrreducibleAdmissibleSubquotientOf_twist_iff_of_mulCharacter_mem_range_iff
    (χ : smoothCharacters I G D)
    {A : M.CommutingAction D} {B : N.CommutingAction D}
    (r : V →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ adelicSmoothFunctions I G D)
    (hr : Function.Injective r)
    (hK : ∀ a v, r (M.ρ a v) = rightTranslate I G D (j a, 1) (r v))
    (hD : ∀ t v, r (A.ρ t v) = finiteRightTranslate I G D t (r v))
    (hχ : ∀ f, mulCharacter χ f ∈ r.range ↔ f ∈ r.range) :
    (B.twist (pairCharacter j χ) (finitePart χ)).IsIrreducibleAdmissibleSubquotientOf A ↔
      B.IsIrreducibleAdmissibleSubquotientOf A := by
  -- Multiplication by `χ`, transported to a linear map `m` on `V` along `r`.
  let F₀ := (mulCharacterLieModuleHom χ).comp (LieCharacterTwist.map (differential χ) r)
  have hF₀ (v) : F₀ v = mulCharacter χ (r v.ofTwist) := by simp [F₀]
  -- The character of the Lie algebra in `pairCharacter j χ` is `differential χ` by definition.
  let F : LieCharacterTwist (pairCharacter j χ).toLieCharacter V
      →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ _ := F₀
  have hF (v) : F v = mulCharacter χ (r v.ofTwist) := hF₀ v
  have hFr (v) : F.toLinearMap v ∈ LinearMap.range r.toLinearMap := by
    rw [LieModuleHom.coe_toLinearMap, hF, ← LieModuleHom.toSubmodule_range,
      LieSubmodule.mem_toSubmodule]
    exact (hχ _).mpr ((LieModuleHom.mem_range _ _).mpr ⟨v.ofTwist, rfl⟩)
  let m := F.toLinearMap.codRestrictOfInjective r.toLinearMap hr hFr
  have hm (v) : r (m v) = F v :=
    LinearMap.codRestrictOfInjective_comp_apply F.toLinearMap r.toLinearMap hr hFr v
  let q₀ : LieCharacterTwist (pairCharacter j χ).toLieCharacter V
      →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ V :=
    { toLinearMap := m
      map_lie' := fun {X v} ↦ hr <| by simp [hm] }
  have hq₀ (v) : r (q₀ v) = mulCharacter χ (r v.ofTwist) := (hm v).trans (hF v)
  let q : (M.twist (pairCharacter j χ)).Hom M := ⟨q₀, fun a v ↦ hr <| by
    simp [hq₀, hK, rightTranslate_mulCharacter]⟩
  have hq (v) : r (q v) = mulCharacter χ (r v.ofTwist) := by
    simpa only [q, GKModule.Hom.coe_mk] using hq₀ v
  refine (GKModule.CommutingAction.isEquivalent_iff.2 ⟨q, ⟨fun t v ↦ hr ?_⟩, fun v w h ↦ ?_,
    fun w ↦ ?_⟩).isIrreducibleAdmissibleSubquotientOf_twist_iff (isSmoothCharacter_finitePart χ)
  · simp [hq, hD, ← rightTranslate_one_mk, rightTranslate_mulCharacter]
  · apply LieCharacterTwist.ofTwist_injective
    apply hr
    apply (mulCharacter χ).injective
    rw [← hq, ← hq, h]
  · obtain ⟨v, hv⟩ := (hχ ((mulCharacter χ).symm (r w))).mp (by simp)
    refine ⟨.toTwist _ v, hr ?_⟩
    rw [hq, LieCharacterTwist.ofTwist_toTwist]
    exact (congrArg (mulCharacter χ) hv).trans ((mulCharacter χ).apply_symm_apply _)

end Twist

end TauCeti.adelicSmoothFunctions
