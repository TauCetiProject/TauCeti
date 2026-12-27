/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.ScaledInduction.Basic
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.ConjGL
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import TauCeti.RepresentationTheory.Semisimple.Operators
import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Translation semisimplicity and scaled induced forms

The finite-coset model from `Basic` gives the translation blocks of the induced representation
and the covariance, holomorphy and strip growth of the induced form. See `Basic` for the
conventions from Calegari–Dimitrov–Tang, Definition 7.3.1 and Remark 7.3.2.
-/

public noncomputable section

open Asymptotics Complex Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.VectorValuedModularForm
open scoped Manifold MatrixGroups

namespace TauCeti.ScaledRepresentationInduction


variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation:100 f " ∣ᵥ[" k "] " γ:100 => vslash k f γ

/-- Conjugating the full-width translation `Tᴹ` by any integral cusp representative lands in
`Γ₀(M)`.  These are the diagonal coefficient blocks of the `M`-th power of the induced
translation operator. -/
def fullWidthCuspBlock (M : ℕ) (g : SL(2, ℤ)) :
    CongruenceSubgroup.Gamma0 M :=
  ⟨g * ModularGroup.T ^ M * g⁻¹, by
    rw [show ModularGroup.T ^ M = ModularGroup.T ^ (M : ℤ) by simp]
    rw [TauCeti.conj_T_zpow_mem_Gamma0_iff]
    exact ⟨g 1 0 ^ 2, by ring⟩⟩

/-- The full-width cusp block has underlying matrix conjugate to the M-th power of translation. -/
@[simp]
theorem fullWidthCuspBlock_coe (M : ℕ) (g : SL(2, ℤ)) :
    (fullWidthCuspBlock M g : SL(2, ℤ)) = g * ModularGroup.T ^ M * g⁻¹ := by
  rfl

/-- The scaled full-width cusp block is conjugate in `SL₂(ℤ)` to `Tᵉ²`,
where `e = gcd(g₁₀, M)`. -/
theorem exists_conjScale_fullWidthCuspBlock_eq_conj_T_pow (M : ℕ) [NeZero M]
    (g : SL(2, ℤ)) :
    ∃ δ : SL(2, ℤ),
      conjScaleGamma0 (dvd_refl M) (fullWidthCuspBlock M g) =
        δ * ModularGroup.T ^ ((Int.gcd (g 1 0) M) ^ 2) * δ⁻¹ := by
  obtain ⟨δ, hδ⟩ := g.exists_scaleGL_conj_T_pow_eq M 1
  refine ⟨δ, mapGL_injective (S := ℝ) ?_⟩
  rw [conjScaleGamma0_apply, ← mapGL_conjScale, fullWidthCuspBlock_coe]
  simpa only [mul_one, one_mul] using hδ

/-- Every diagonal block of the `M`-th power of induced translation is semisimple. -/
theorem isSemisimple_scaledRepresentation_fullWidthCuspBlock
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) (g : SL(2, ℤ)) :
    Module.End.IsSemisimple
      (scaledRepresentation M ρ (fullWidthCuspBlock M g)) := by
  rw [scaledRepresentation_apply]
  obtain ⟨δ, hδ⟩ := exists_conjScale_fullWidthCuspBlock_eq_conj_T_pow M g
  rw [hδ]
  exact ρ.isSemisimple_conj_pow hT δ ((Int.gcd (g 1 0) M) ^ 2)

/-- Right multiplication by `Tᴹ` returns every coordinate to its original right coset, with
coefficient action `ρ_M(gTᴹg⁻¹)` in that coordinate. -/
theorem inducedCoordinate_translation_pow (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g : SL(2, ℤ))
    (x : InducedCarrier M ρ) :
    inducedCoordinate M ρ g (((inducedRepresentation M ρ ModularGroup.T) ^ M) x) =
      scaledRepresentation M ρ (fullWidthCuspBlock M g)
        (inducedCoordinate M ρ g x) := by
  rw [← map_pow, inducedCoordinate_action]
  have hg : g * ModularGroup.T ^ M =
      (fullWidthCuspBlock M g : SL(2, ℤ)) * g := by
    simp [fullWidthCuspBlock, mul_assoc]
  rw [hg]
  exact inducedCoordinate_subgroup M ρ (fullWidthCuspBlock M g) g x

/-- The diagonal operator whose blocks are the scaled cusp stabilizer actions. -/
noncomputable def fullWidthCuspDiagonal (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Module.End ℂ (RightCosetIndex M → V) :=
  LinearMap.pi fun q ↦
    scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)) ∘ₗ LinearMap.proj q

/-- The diagonal cusp action applies the scaled representation in each right-coset coordinate. -/
@[simp]
theorem fullWidthCuspDiagonal_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (x : RightCosetIndex M → V)
    (q : RightCosetIndex M) :
    fullWidthCuspDiagonal M ρ x q =
      scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)) (x q) := by
  simp [fullWidthCuspDiagonal]

/-- In finite coordinates, the `M`-th power of induced translation is exactly the diagonal
operator formed from the scaled coefficient blocks. -/
theorem indVEquivPi_comp_inducedRepresentation_T_pow (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation.indVEquivPi (scaledRepresentation M ρ) ∘ₗ
      (inducedRepresentation M ρ ModularGroup.T) ^ M =
      fullWidthCuspDiagonal M ρ ∘ₗ Representation.indVEquivPi (scaledRepresentation M ρ) := by
  classical
  apply LinearMap.ext
  intro x
  funext q
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fullWidthCuspDiagonal_apply,
    Representation.indVEquivPi_apply, inducedCoordinate_apply] using
      inducedCoordinate_translation_pow M ρ q.out x

/-- The `M`-th power of native induced translation is semisimple: finite coordinates identify it
with the direct product of the semisimple full-width cusp blocks. -/
theorem isSemisimple_inducedRepresentation_T_pow
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Module.End.IsSemisimple ((inducedRepresentation M ρ ModularGroup.T) ^ M) := by
  let e := Representation.indVEquivPi (scaledRepresentation M ρ)
  let : Finite (RightCosetIndex M) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel
      (CongruenceSubgroup.Gamma0 M)).symm
  have hd : (fullWidthCuspDiagonal M ρ).IsSemisimple :=
    Module.End.IsSemisimple.pi
      (fun q ↦ scaledRepresentation M ρ (fullWidthCuspBlock M (Quotient.out q)))
      (fun q ↦ isSemisimple_scaledRepresentation_fullWidthCuspBlock M ρ hT (Quotient.out q))
  exact (LinearEquiv.isSemisimple_iff _ _ e
    (indVEquivPi_comp_inducedRepresentation_T_pow M ρ)).mpr hd

open LinearMap.GeneralLinearGroup in
/-- Semisimplicity descends from the positive `M`-th power because induced translation is
invertible.  This supplies the translation hypothesis required for the actual cusp expansion. -/
theorem isSemisimple_inducedRepresentation_T
    (M : ℕ) [NeZero M] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ SL(2, ℤ) V)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Module.End.IsSemisimple (inducedRepresentation M ρ ModularGroup.T) := by
  let g := (inducedRepresentation M ρ).asGroupHom ModularGroup.T
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hp : IsSemisimple (g ^ M) := by
    simpa only [isSemisimple_def, Units.val_pow_eq_pow_val, g,
      Representation.asGroupHom_apply] using
      isSemisimple_inducedRepresentation_T_pow M ρ hT
  have h := (isSemisimple_pow_iff hn g).mp hp
  simpa only [isSemisimple_def, g, Representation.asGroupHom_apply] using h

/-! ### Forms induced from an arbitrary finite-index subgroup -/

namespace General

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
@[simp]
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

/-- Transporting an induced form back to coinduction recovers the coinduced form. -/
@[simp]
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
noncomputable def inducedTopRepresentation (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (σ : Representation ℂ Γ W) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (InducedCarrier Γ σ) :=
  (inducedRepresentation Γ σ).comp (⊤ : Subgroup SL(2, ℤ)).subtype

/-- Restriction to the full subgroup preserves the induced action. -/
@[simp]
theorem inducedTopRepresentation_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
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
  apply (Representation.indCoindEquiv σ).toLinearEquiv.injective
  change Representation.indCoindEquiv σ ((inducedForm Γ k σ f hf ∣ᵥ[k] (δ : SL(2, ℤ))) τ) =
    Representation.indCoindEquiv σ
      (inducedRepresentation Γ σ δ (inducedForm Γ k σ f hf τ))
  rw [vslash_apply, map_smul, indCoindEquiv_inducedForm, indCoindEquiv_inducedRepresentation,
    indCoindEquiv_inducedForm]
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

end General

/-- The coinduced form.  Its `g`-coordinate is the right slash translate of the scaled
form by `g`; subgroup covariance is exactly the defining relation of `coindV`. -/
def coinducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    ℍ → CoinducedCarrier M ρ :=
  General.coinducedForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF

/-- Each group coordinate of the coinduced form is the corresponding slash translate
of the scaled form. -/
@[simp]
theorem coinducedForm_apply (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) (g : SL(2, ℤ)) :
    coinducedForm M k ρ F hF τ g = ((scale M F) ∣ᵥ[k] g) τ := by
  rfl

/-- The identity coordinate is exactly the original function evaluated at `Mτ`. -/
theorem coinducedForm_one (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    coinducedForm M k ρ F hF τ 1 = F (TauCeti.scaleGL M • τ) := by
  rw [coinducedForm_apply, vslash_one, scale_apply]

/-- The coinduced representation restricted to the top subgroup. -/
def coinducedTopRepresentation (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (CoinducedCarrier M ρ) :=
  General.coinducedTopRepresentation (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ)

/-- Restricting the coinduced representation to the top subgroup preserves its action. -/
@[simp]
theorem coinducedTopRepresentation_apply (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) (g : (⊤ : Subgroup SL(2, ℤ))) :
    coinducedTopRepresentation M ρ g = coinducedRepresentation M ρ g := by
  simpa only [coinducedTopRepresentation, coinducedRepresentation_def,
    General.coinducedRepresentation_def] using
    General.coinducedTopRepresentation_apply (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) g

/-- The coinduced form satisfies full-group slash covariance. -/
theorem isSlashCovariant_coinducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ)) (coinducedTopRepresentation M ρ)
      (coinducedForm M k ρ F hF) := by
  rw [isSlashCovariant_iff]
  intro δ
  funext τ
  apply Subtype.ext
  funext g
  simp only [vslash_apply k (coinducedForm M k ρ F hF), coinducedTopRepresentation_apply,
    coinducedRepresentation_apply,
    Submodule.coe_smul, Pi.smul_apply, coinducedForm_apply]
  rw [vslash_mul]
  simp only [vslash_apply]

/-- Every coordinate of the coinduced form is holomorphic. -/
theorem mdifferentiable_coinducedForm_coordinate {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) (g : SL(2, ℤ)) :
    MDiff (fun τ ↦ coinducedForm M k ρ F hF τ g) := by
  simpa only [coinducedForm_apply] using
    mdifferentiable_vslash k (scale M F) g (mdifferentiable_scale M F hhol)

/-- Each coinduced coordinate inherits the strip bound of the corresponding slash translate. -/
theorem exists_isBigO_exp_coinducedForm_coordinate {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hgrowth : HasCuspExponentialGrowth k (scale M F)) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ coinducedForm M k ρ F hF τ g) =O[atImInftyOnStrip a b]
      fun τ ↦ Real.exp (C * τ.im) := by
  simpa only [coinducedForm_apply] using
    hasStripExponentialGrowth_iff.mp (hasCuspExponentialGrowth_iff.mp hgrowth g) a b

/-- Every concrete coinduced coordinate has exponential growth, derived from the original
full-group rational-cusp bounds through the explicit scaled-cusp reduction. -/
theorem exists_isBigO_exp_coinducedForm_coordinate_of_hasCuspExponentialGrowth
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) W)
    (F : ℍ → W) [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ,
      (fun τ ↦ coinducedForm M k ρ F (isSlashCovariant_scale M k ρ F hF) τ g)
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) :=
  exists_isBigO_exp_coinducedForm_coordinate M k ρ F
    (isSlashCovariant_scale M k ρ F hF) (hgrowth.scale M k ρ F hF) g a b

open Classical in
/-- The level-raised form in Mathlib's native induced carrier.  Its finite-coordinate
content is the concrete `coinducedForm`, transported through the finite-index equivalence. -/
noncomputable def inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (scale M F)) : ℍ → InducedCarrier M ρ :=
  General.inducedForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF

open Classical in
/-- The induced form is transported through the inverse induction–coinduction equivalence. -/
theorem inducedForm_apply (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedForm M k ρ F hF τ =
      (Representation.indCoindEquiv (scaledRepresentation M ρ)).symm
        (coinducedForm M k ρ F hF τ) := by
  rfl

open Classical in
/-- Returning the native induced form to concrete coinduced coordinates recovers every slash
coordinate. -/
@[simp]
theorem indToCoind_inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    (_root_.Rep.of (scaledRepresentation M ρ)).indToCoind (inducedForm M k ρ F hF τ) =
      coinducedForm M k ρ F hF τ := by
  rw [← Representation.indCoindEquiv_apply]
  exact (Representation.indCoindEquiv (scaledRepresentation M ρ)).apply_symm_apply _

/-- Each native induced coordinate is the corresponding coinduced slash coordinate. -/
@[simp]
theorem inducedCoordinate_inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) (g : SL(2, ℤ)) :
    inducedCoordinate M ρ g (inducedForm M k ρ F hF τ) =
      coinducedForm M k ρ F hF τ g := by
  classical
  rw [inducedCoordinate_apply, Representation.indCoindEquiv_apply, indToCoind_inducedForm]

/-- The identity coset block of the native induced form is exactly `F(Mτ)`. -/
theorem inducedForm_one (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedCoordinate M ρ 1 (inducedForm M k ρ F hF τ) =
      F (TauCeti.scaleGL M • τ) := by
  rw [inducedCoordinate_inducedForm, coinducedForm_one]

/-- At level one every concrete coordinate is the corresponding `ρ(g)`-translate of the
original form. -/
theorem coinducedForm_level_one_apply (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F) (τ : ℍ) (g : SL(2, ℤ)) :
    coinducedForm 1 k ρ F (isSlashCovariant_scale 1 k ρ F hF) τ g = ρ g (F τ) := by
  rw [isSlashCovariant_iff] at hF
  have hg := congrFun (hF (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  simpa only [coinducedForm_apply, vslash_apply, scale_apply, TauCeti.scaleGL_one, one_smul,
    MonoidHom.comp_apply, Subgroup.subtype_apply] using hg

/-- The same level-one identification, read through Mathlib's native induced carrier. -/
theorem inducedForm_level_one_coordinate (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F) (τ : ℍ) (g : SL(2, ℤ)) :
    inducedCoordinate 1 ρ g
        (inducedForm 1 k ρ F (isSlashCovariant_scale 1 k ρ F hF) τ) = ρ g (F τ) := by
  classical
  calc
    _ = coinducedForm 1 k ρ F (isSlashCovariant_scale 1 k ρ F hF) τ g :=
      inducedCoordinate_inducedForm 1 k ρ F (isSlashCovariant_scale 1 k ρ F hF) τ g
    _ = ρ g (F τ) := coinducedForm_level_one_apply k ρ F hF τ g

/-- The induced representation restricted to the top subgroup. -/
noncomputable def inducedTopRepresentation (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Representation ℂ (⊤ : Subgroup SL(2, ℤ)) (InducedCarrier M ρ) :=
  General.inducedTopRepresentation (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ)

/-- The restriction to the top subgroup acts by the original induced action. -/
@[simp]
theorem inducedTopRepresentation_apply (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (g : (⊤ : Subgroup SL(2, ℤ))) :
    inducedTopRepresentation M ρ g = inducedRepresentation M ρ g := by
  simpa only [inducedTopRepresentation, inducedRepresentation_def,
    General.inducedRepresentation_def] using
    General.inducedTopRepresentation_apply (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) g

/-- The induced form satisfies full-group slash covariance. -/
theorem isSlashCovariant_inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ)) (inducedTopRepresentation M ρ)
      (inducedForm M k ρ F hF) := by
  classical
  rw [isSlashCovariant_iff]
  intro δ
  let e := (Representation.indCoindEquiv (scaledRepresentation M ρ)).symm
  funext τ
  have h := congrFun (isSlashCovariant_iff.mp
    (isSlashCovariant_coinducedForm M k ρ F hF) δ) τ
  rw [vslash_apply, coinducedTopRepresentation_apply] at h
  have he := congrArg e.toLinearEquiv h
  rw [map_smul] at he
  calc
    _ = e (coinducedRepresentation M ρ (δ : SL(2, ℤ)) (coinducedForm M k ρ F hF τ)) := by
      simpa only [vslash_apply, inducedForm_apply, e, Representation.Equiv.toLinearEquiv_apply,
        Representation.Equiv.coe_toIntertwiningMap] using he
    _ = _ := by
      rw [inducedForm_apply, inducedTopRepresentation_apply, inducedRepresentation_def]
      simpa only [coinducedRepresentation_def, e, Representation.Equiv.coe_toIntertwiningMap]
        using Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
          (δ : SL(2, ℤ)) (coinducedForm M k ρ F hF τ)

/-- Every native induced coordinate is holomorphic.  This is the intrinsic coordinatewise
holomorphy statement before choosing any norm or basis on the finite induced carrier. -/
theorem mdifferentiable_inducedForm_coordinate {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) (g : SL(2, ℤ)) :
    MDiff (fun τ ↦ inducedCoordinate M ρ g (inducedForm M k ρ F hF τ)) := by
  classical
  simpa only [inducedCoordinate_inducedForm] using
    mdifferentiable_coinducedForm_coordinate M k ρ F hF hhol g

/-- The same rational-cusp bound in Mathlib's native induced coordinates. -/
theorem exists_isBigO_exp_inducedForm_coordinate {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hgrowth : HasCuspExponentialGrowth k (scale M F)) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ inducedCoordinate M ρ g (inducedForm M k ρ F hF τ))
      =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  simpa only [inducedCoordinate_inducedForm] using
    exists_isBigO_exp_coinducedForm_coordinate M k ρ F hF hgrowth g a b

/-- The native induced coordinates inherit the same bounds directly from the original form. -/
theorem exists_isBigO_exp_inducedForm_coordinate_of_hasCuspExponentialGrowth
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) W)
    (F : ℍ → W) [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (g : SL(2, ℤ)) (a b : ℝ) :
    ∃ C : ℝ,
      (fun τ ↦ inducedCoordinate M ρ g
        (inducedForm M k ρ F (isSlashCovariant_scale M k ρ F hF) τ))
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) :=
  exists_isBigO_exp_inducedForm_coordinate M k ρ F
    (isSlashCovariant_scale M k ρ F hF) (hgrowth.scale M k ρ F hF) g a b

/-- Coinduction is additive in the original form. -/
theorem coinducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    coinducedForm M k ρ (F + G)
        (by simpa only [scale_add] using IsSlashCovariant.add k _ _ _ _ hF hG) =
      coinducedForm M k ρ F hF + coinducedForm M k ρ G hG := by
  funext τ
  apply Subtype.ext
  funext g
  simp [coinducedForm_apply, scale_add]

/-- Coinduction is complex-linear in the original form. -/
theorem coinducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    coinducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using IsSlashCovariant.smul k _ _ c _ hF) =
      c • coinducedForm M k ρ F hF := by
  funext τ
  apply Subtype.ext
  funext g
  simp [coinducedForm_apply, scale_smul, smul_smul, mul_comm]

/-- The level-raising and coinduction construction is injective. -/
theorem eq_of_coinducedForm_eq (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : coinducedForm M k ρ F hF = coinducedForm M k ρ G hG) : F = G := by
  apply scale_injective M
  funext τ
  have hτ := congrFun h τ
  have h₁ := congrArg (fun x : CoinducedCarrier M ρ ↦ x 1) hτ
  simpa only [coinducedForm_one, scale_apply] using h₁

/-- The native induced construction is additive. -/
theorem inducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    inducedForm M k ρ (F + G)
        (by simpa only [scale_add] using IsSlashCovariant.add k _ _ _ _ hF hG) =
      inducedForm M k ρ F hF + inducedForm M k ρ G hG := by
  classical
  funext τ
  simp only [Pi.add_apply, inducedForm_apply]
  rw [congrFun (coinducedForm_add M k ρ F G hF hG) τ, Pi.add_apply, map_add]

/-- The native induced construction is complex-linear. -/
theorem inducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    inducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using IsSlashCovariant.smul k _ _ c _ hF) =
      c • inducedForm M k ρ F hF := by
  classical
  funext τ
  simp only [Pi.smul_apply, inducedForm_apply]
  rw [congrFun (coinducedForm_smul M k ρ c F hF) τ, Pi.smul_apply, map_smul]

/-- The native induced construction is injective. -/
theorem eq_of_inducedForm_eq (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : inducedForm M k ρ F hF = inducedForm M k ρ G hG) : F = G := by
  classical
  apply eq_of_coinducedForm_eq M k ρ F G hF hG
  funext τ
  rw [← indToCoind_inducedForm M k ρ F hF τ,
    ← indToCoind_inducedForm M k ρ G hG τ, h]

end TauCeti.ScaledRepresentationInduction
