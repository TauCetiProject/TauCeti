/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.Induction.Basic

/-!
# Coinduced and induced vector-valued forms

For an arbitrary subgroup `Γ ≤ SL₂(ℤ)` and a slash-covariant function `f : ℍ → W` with
coefficients in a representation `σ` of `Γ`, the coinduced form sends `τ` to the family of slash
translates `g ↦ (f ∣ₖ g) τ`. It is slash covariant for the whole modular group, and for a
finite-index subgroup the induced form is its image under the induction–coinduction equivalence.
Holomorphy, rational-cusp exponential growth, additivity, scalar multiplication and injectivity
all transfer coordinatewise.

Nothing here refers to a level or to a scaling matrix. `ModularForms.VectorValued.ScaledInduction`
specializes every declaration to `Γ = Γ₀(M)` and the coefficient representation conjugated by
`diag(M, 1)`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), 627–702, arXiv:2109.09040, Definition 7.3.1
  and Remark 7.3.2, pp. 688–689.
-/

public noncomputable section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.VectorValuedModularForm
open scoped Manifold MatrixGroups

namespace TauCeti.RepresentationInduction

local notation:100 f " ∣ᵥ[" k "] " γ:100 => vslash k f γ

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The coinduced form attached to a slash-covariant subgroup-valued function. -/
def coinducedForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (σ : Representation ℂ Γ W)
    (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f) : ℍ → CoinducedCarrier Γ σ :=
  fun τ ↦ ⟨fun g ↦ (f ∣ᵥ[k] g) τ, by
    rw [Representation.mem_coindV]
    intro γ g
    rw [vslash_mul]
    have hγ : f ∣ᵥ[k] Γ.subtype γ = fun z : ℍ ↦ σ γ (f z) :=
      (isSlashCovariant_iff.mp hf) γ
    rw [hγ, linearMap_vslash]⟩

/-- A coinduced form evaluates to the corresponding slash translate. -/
@[simp]
theorem coinducedForm_apply (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f)
    (τ : ℍ) (g : SL(2, ℤ)) : coinducedForm Γ k σ f hf τ g = (f ∣ᵥ[k] g) τ := by
  rfl

/-- The identity coordinate of a coinduced form is its original function. -/
theorem coinducedForm_one (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f)
    (τ : ℍ) : coinducedForm Γ k σ f hf τ 1 = f τ := by
  rw [coinducedForm_apply, vslash_one]

/-- The coinduced representation restricted to the full subgroup. -/
def coinducedTopRepresentation (Γ : Subgroup SL(2, ℤ)) (σ : Representation ℂ Γ W) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (CoinducedCarrier Γ σ) :=
  (coinducedRepresentation Γ σ).comp (⊤ : Subgroup SL(2, ℤ)).subtype

/-- Restriction to the full subgroup preserves the coinduced action. -/
@[simp]
theorem coinducedTopRepresentation_apply (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (g : (⊤ : Subgroup SL(2, ℤ))) :
    coinducedTopRepresentation Γ σ g = coinducedRepresentation Γ σ g := by
  rfl

/-- A coinduced form is slash covariant for the full modular group. -/
theorem isSlashCovariant_coinducedForm (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f) :
    IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ)) (coinducedTopRepresentation Γ σ)
      (coinducedForm Γ k σ f hf) := by
  rw [isSlashCovariant_iff]
  intro δ
  funext τ
  apply Subtype.ext
  funext g
  simp only [vslash_apply k (coinducedForm Γ k σ f hf), coinducedTopRepresentation_apply,
    coinducedRepresentation_apply, Submodule.coe_smul, Pi.smul_apply, coinducedForm_apply]
  rw [vslash_mul]
  simp only [vslash_apply]

/-- Every coordinate of a coinduced holomorphic function is holomorphic. -/
theorem mdifferentiable_coinducedForm_coordinate {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (σ : Representation ℂ Γ Z) (f : ℍ → Z) (hf : IsSlashCovariant k Γ σ f)
    (hhol : MDiff f) (g : SL(2, ℤ)) :
    MDiff (fun τ ↦ coinducedForm Γ k σ f hf τ g) := by
  simpa only [coinducedForm_apply] using mdifferentiable_vslash k f g hhol

/-- Every coinduced coordinate inherits the original rational-cusp exponential bound. -/
theorem exists_isBigO_exp_coinducedForm_coordinate {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (σ : Representation ℂ Γ Z) (f : ℍ → Z) (hf : IsSlashCovariant k Γ σ f)
    (hgrowth : HasCuspExponentialGrowth k f) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ coinducedForm Γ k σ f hf τ g) =O[atImInftyOnStrip a b]
      fun τ ↦ Real.exp (C * τ.im) := by
  simpa only [coinducedForm_apply] using
    hasStripExponentialGrowth_iff.mp (hasCuspExponentialGrowth_iff.mp hgrowth g) a b

/-- The induced form is the coinduced form transported through finite-index equivalence. -/
noncomputable def inducedForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f) :
    ℍ → InducedCarrier Γ σ :=
  fun τ ↦ (Representation.indCoindEquiv σ).symm (coinducedForm Γ k σ f hf τ)

/-- The induced form is the coinduced form read through the inverse finite-index equivalence. -/
theorem inducedForm_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f) (τ : ℍ) :
    inducedForm Γ k σ f hf τ =
      (Representation.indCoindEquiv σ).symm (coinducedForm Γ k σ f hf τ) := by
  rfl

/-- Transporting an induced form back to coinduction recovers the coinduced form. -/
theorem indCoindEquiv_inducedForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f)
    (τ : ℍ) : Representation.indCoindEquiv σ (inducedForm Γ k σ f hf τ) =
      coinducedForm Γ k σ f hf τ := by
  exact (Representation.indCoindEquiv σ).apply_symm_apply _

/-- An induced coordinate is the corresponding slash translate of the original function. -/
@[simp]
theorem inducedCoordinate_inducedForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f)
    (τ : ℍ) (g : SL(2, ℤ)) : inducedCoordinate Γ σ g (inducedForm Γ k σ f hf τ) =
      coinducedForm Γ k σ f hf τ g := by
  rw [inducedCoordinate_apply, indCoindEquiv_inducedForm]

/-- The induced representation restricted to the full subgroup. -/
noncomputable def inducedTopRepresentation (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (InducedCarrier Γ σ) :=
  (inducedRepresentation Γ σ).comp (⊤ : Subgroup SL(2, ℤ)).subtype

/-- Restriction to the full subgroup preserves the induced action. -/
@[simp]
theorem inducedTopRepresentation_apply (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (g : (⊤ : Subgroup SL(2, ℤ))) :
    inducedTopRepresentation Γ σ g = inducedRepresentation Γ σ g := by
  rfl

/-- An induced form is slash covariant for the full modular group. -/
theorem isSlashCovariant_inducedForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f) :
    IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ)) (inducedTopRepresentation Γ σ)
      (inducedForm Γ k σ f hf) := by
  rw [isSlashCovariant_iff]
  intro δ
  funext τ
  apply EquivLike.injective (Representation.indCoindEquiv σ)
  rw [vslash_apply, map_smul, indCoindEquiv_inducedForm, inducedTopRepresentation_apply,
    indCoindEquiv_inducedRepresentation, indCoindEquiv_inducedForm]
  simpa only [vslash_apply, coinducedTopRepresentation_apply] using
    congrFun (isSlashCovariant_iff.mp (isSlashCovariant_coinducedForm Γ k σ f hf) δ) τ

/-- Every induced coordinate of a holomorphic function is holomorphic. -/
theorem mdifferentiable_inducedForm_coordinate {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z) (f : ℍ → Z)
    (hf : IsSlashCovariant k Γ σ f) (hhol : MDiff f) (g : SL(2, ℤ)) :
    MDiff (fun τ ↦ inducedCoordinate Γ σ g (inducedForm Γ k σ f hf τ)) := by
  simpa only [inducedCoordinate_inducedForm] using
    mdifferentiable_coinducedForm_coordinate Γ k σ f hf hhol g

/-- Every induced coordinate inherits the original rational-cusp exponential bound. -/
theorem exists_isBigO_exp_inducedForm_coordinate {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z) (f : ℍ → Z)
    (hf : IsSlashCovariant k Γ σ f) (hgrowth : HasCuspExponentialGrowth k f)
    (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ inducedCoordinate Γ σ g (inducedForm Γ k σ f hf τ))
      =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  simpa only [inducedCoordinate_inducedForm] using
    exists_isBigO_exp_coinducedForm_coordinate Γ k σ f hf hgrowth g a b

/-- Coinduction is additive in the original function. -/
theorem coinducedForm_add (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (σ : Representation ℂ Γ W)
    (f g : ℍ → W) (hf : IsSlashCovariant k Γ σ f) (hg : IsSlashCovariant k Γ σ g) :
    coinducedForm Γ k σ (f + g) (IsSlashCovariant.add k Γ σ f g hf hg) =
      coinducedForm Γ k σ f hf + coinducedForm Γ k σ g hg := by
  funext τ
  apply Subtype.ext
  funext δ
  simp [coinducedForm_apply]

/-- Coinduction is complex-linear in the original function. -/
theorem coinducedForm_smul (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (σ : Representation ℂ Γ W)
    (c : ℂ) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f) :
    coinducedForm Γ k σ (c • f) (IsSlashCovariant.smul k Γ σ c f hf) =
      c • coinducedForm Γ k σ f hf := by
  funext τ
  apply Subtype.ext
  funext δ
  simp [coinducedForm_apply, smul_smul, mul_comm]

/-- Induction is additive in the original function. -/
theorem inducedForm_add (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ) (σ : Representation ℂ Γ W)
    (f g : ℍ → W) (hf : IsSlashCovariant k Γ σ f) (hg : IsSlashCovariant k Γ σ g) :
    inducedForm Γ k σ (f + g) (IsSlashCovariant.add k Γ σ f g hf hg) =
      inducedForm Γ k σ f hf + inducedForm Γ k σ g hg := by
  funext τ
  rw [inducedForm_apply, Pi.add_apply, inducedForm_apply, inducedForm_apply,
    congrFun (coinducedForm_add Γ k σ f g hf hg) τ, Pi.add_apply, map_add]

/-- Induction is complex-linear in the original function. -/
theorem inducedForm_smul (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ) (σ : Representation ℂ Γ W)
    (c : ℂ) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f) :
    inducedForm Γ k σ (c • f) (IsSlashCovariant.smul k Γ σ c f hf) =
      c • inducedForm Γ k σ f hf := by
  funext τ
  rw [inducedForm_apply, Pi.smul_apply, inducedForm_apply,
    congrFun (coinducedForm_smul Γ k σ c f hf) τ, Pi.smul_apply, map_smul]

/-- Equality of coinduced forms implies equality of their original functions. -/
theorem eq_of_coinducedForm_eq (Γ : Subgroup SL(2, ℤ)) (k : ℤ)
    (σ : Representation ℂ Γ W) (f g : ℍ → W)
    (hf : IsSlashCovariant k Γ σ f) (hg : IsSlashCovariant k Γ σ g)
    (h : coinducedForm Γ k σ f hf = coinducedForm Γ k σ g hg) : f = g := by
  funext τ
  have hτ := congrFun h τ
  have h₁ := congrArg (fun x : CoinducedCarrier Γ σ ↦ x 1) hτ
  simpa only [coinducedForm_one] using h₁

/-- Equality of induced forms implies equality of their original functions. -/
theorem eq_of_inducedForm_eq (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f g : ℍ → W)
    (hf : IsSlashCovariant k Γ σ f) (hg : IsSlashCovariant k Γ σ g)
    (h : inducedForm Γ k σ f hf = inducedForm Γ k σ g hg) : f = g := by
  apply eq_of_coinducedForm_eq Γ k σ f g hf hg
  funext τ
  rw [← indCoindEquiv_inducedForm Γ k σ f hf τ,
    ← indCoindEquiv_inducedForm Γ k σ g hg τ, h]

end TauCeti.RepresentationInduction
