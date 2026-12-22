/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unitary data for vector-valued Petersson pairings

This module defines invariant positive-definite Hermitian data and holomorphic vector-valued
functions vanishing at every cusp. It proves covariance under intertwining maps and records the
Gram-form constructions used by the all-cusp inner product.
-/

public section

noncomputable section

open Filter MeasureTheory UpperHalfPlane Complex
open Matrix.SpecialLinearGroup

open scoped ComplexConjugate MatrixGroups ModularForm Topology Manifold

namespace TauCeti
namespace UnitaryVectorPetersson

variable {Γ : Subgroup SL(2, ℤ)}

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A representation together with the supplied invariant positive-definite Hermitian form.

The convention is conjugate-linear in the first argument and linear in the second.  Keeping the
form as explicit data, instead of choosing an orthonormal basis, lets the transport theorem use
the exact pulled-back Gram form under a nonunitary intertwiner. -/
structure InvariantHermitianData (Γ : Subgroup SL(2, ℤ)) (V : Type*)
    [AddCommGroup V] [Module ℂ V] where
  /-- The complex linear representation of the modular subgroup. -/
  representation : Γ →* LinearMap.GeneralLinearGroup ℂ V
  /-- The invariant Hermitian form, conjugate-linear in its first argument. -/
  form : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ
  isSymm : form.IsSymm
  diagonal_nonneg : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ form x x = r
  definite : ∀ x, form x x = 0 ↔ x = 0
  invariant : ∀ γ x y,
    form ((representation γ).toLinearEquiv x) ((representation γ).toLinearEquiv y) = form x y

namespace InvariantHermitianData

variable (H : InvariantHermitianData Γ V)

/-- The supplied representation as its native bundled linear equivalence. -/
@[expose]
def action (γ : Γ) : V ≃ₗ[ℂ] V := (H.representation γ).toLinearEquiv

@[simp]
theorem action_inv_action (γ : Γ) (x : V) : H.action γ (H.action γ⁻¹ x) = x := by
  unfold action
  rw [show H.representation γ⁻¹ = (H.representation γ)⁻¹ by simp,
    LinearMap.GeneralLinearGroup.toLinearEquiv_inv]
  exact (H.representation γ).toLinearEquiv.apply_symm_apply x

theorem invariant_action (γ : Γ) (x y : V) :
    H.form (H.action γ x) (H.action γ y) = H.form x y := by
  simpa [action] using H.invariant γ x y

/-- Restrict the supplied unitary representation and Hermitian data along a subgroup
inclusion. -/
@[expose]
def restrict {Γ' : Subgroup SL(2, ℤ)} (hle : Γ' ≤ Γ) : InvariantHermitianData Γ' V where
  representation := H.representation.comp (Subgroup.inclusion hle)
  form := H.form
  isSymm := H.isSymm
  diagonal_nonneg := H.diagonal_nonneg
  definite := H.definite
  invariant γ x y := H.invariant ⟨γ, hle γ.property⟩ x y

/-- The trivial one-dimensional representation with the native standard Hermitian form on
`ℂ`.  This is the comparison object for the existing scalar Petersson pairing. -/
@[expose]
def standardScalar (Γ : Subgroup SL(2, ℤ)) : InvariantHermitianData Γ ℂ where
  representation := 1
  form := innerₛₗ ℂ
  isSymm := ⟨fun x y ↦ inner_conj_symm y x⟩
  diagonal_nonneg x :=
    ⟨(inner ℂ x x).re, inner_self_nonneg (𝕜 := ℂ) (x := x),
      (inner_self_ofReal_re (𝕜 := ℂ) x).symm⟩
  definite x := by simp [innerₛₗ_apply_apply]
  invariant γ x y := by simp [innerₛₗ_apply_apply]

/-- The positive-definite Hermitian data bundled as Mathlib's native inner-product core.  This is
a named value, not an instance: in analytic sections `V` already has its original norm, so users
may install the H-induced norm only locally and compare the two finite-dimensional topologies. -/
@[instance_reducible, expose]
def innerProductCore : InnerProductSpace.Core ℂ V where
  inner := fun x y ↦ H.form x y
  conj_inner_symm := fun x y ↦ H.isSymm.eq y x
  re_inner_nonneg x := by
    obtain ⟨r, hr, hform⟩ := H.diagonal_nonneg x
    simpa [hform] using hr
  add_left := fun x y z ↦ by simp
  smul_left := fun x y c ↦ by simp
  definite x hx := (H.definite x).mp hx

/-- The real quadratic form underlying the supplied Hermitian form.  We keep this relative to
the original norm on `V`: the comparison constants below come from finite dimensionality rather
than silently replacing that norm by the one induced by `H`. -/
@[expose]
def normSq (x : V) : ℝ := (H.form x x).re

theorem normSq_nonneg (x : V) : 0 ≤ H.normSq x := by
  obtain ⟨r, hr, hform⟩ := H.diagonal_nonneg x
  simpa [normSq, hform] using hr

@[simp]
theorem normSq_eq_zero (x : V) : H.normSq x = 0 ↔ x = 0 := by
  obtain ⟨r, -, hform⟩ := H.diagonal_nonneg x
  rw [normSq, hform, Complex.ofReal_re, ← Complex.ofReal_eq_zero, ← hform, H.definite]

theorem normSq_action (γ : Γ) (x : V) : H.normSq (H.action γ x) = H.normSq x := by
  simp only [normSq, H.invariant_action]

theorem normSq_smul (c : ℂ) (x : V) : H.normSq (c • x) = ‖c‖ ^ 2 * H.normSq x := by
  unfold normSq
  rw [H.form.map_smulₛₗ]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [(H.form x).map_smul]
  simp only [smul_eq_mul, starRingEnd_apply]
  rw [Complex.star_def, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.mul_re,
    Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Stability under the actual supplied representation. -/
def IsRepresentationStable (H : InvariantHermitianData Γ V) (S : Submodule ℂ V) : Prop :=
  ∀ (γ : Γ) (x : V), x ∈ S → H.action γ x ∈ S

/-- The native `H`-orthogonal complement of a stable subspace is stable because the supplied
representation preserves `H`. -/
theorem orthogonal_stable (S : Submodule ℂ V) (hS : H.IsRepresentationStable S) :
    H.IsRepresentationStable (S.orthogonalBilin H.form) := by
  intro γ y hy
  rw [Submodule.mem_orthogonalBilin]
  intro x hx
  calc
    H.form x (H.action γ y) =
        H.form (H.action γ (H.action γ⁻¹ x)) (H.action γ y) := by
          rw [H.action_inv_action]
    _ = H.form (H.action γ⁻¹ x) y := H.invariant_action γ _ _
    _ = 0 := (Submodule.mem_orthogonalBilin.mp hy) _ (hS γ⁻¹ x hx)

/-- The representation element associated to translation by one strict-width period in the
coordinate of the cusp represented by `σ`. -/
def strictTranslation (σ : SL(2, ℤ)) : Γ :=
  ⟨σ * ModularGroup.T ^ Γ.strictLevel * σ⁻¹, Γ.conj_T_pow_strictLevel_mem σ⟩

/-- The actual strict-translation operator is unitary for the supplied form. -/
theorem strictTranslation_invariant (σ : SL(2, ℤ)) (x y : V) :
    H.form (H.action (strictTranslation (Γ := Γ) σ) x)
        (H.action (strictTranslation (Γ := Γ) σ) y) = H.form x y :=
  H.invariant (strictTranslation (Γ := Γ) σ) x y

/-- Pull back the Hermitian form along an invertible linear change of coordinates, using the
native two-variable composition operations for sesquilinear maps. -/
@[expose]
def pullbackForm (P : V ≃ₗ[ℂ] W) : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ :=
  (H.form.comp P.symm.toLinearMap).compl₂ P.symm.toLinearMap

@[simp]
theorem pullbackForm_apply (P : V ≃ₗ[ℂ] W) (x y : V) :
    H.pullbackForm P (P x) (P y) = H.form x y := by
  simp [pullbackForm]

theorem pullbackForm_conj_symm (P : V ≃ₗ[ℂ] W) (x y : W) :
    conj (H.pullbackForm P y x) = H.pullbackForm P x y := by
  exact H.isSymm.eq (P.symm y) (P.symm x)

/-- Conjugate the representation by an invertible change of coordinates. -/
def transportRepresentation (P : V ≃ₗ[ℂ] W) : Γ →* LinearMap.GeneralLinearGroup ℂ W :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv P).toMonoidHom.comp H.representation

/-- Transport both the representation and the Hermitian form along `P`.  No unitarity of `P`
is assumed: the target form is exactly `H(P⁻¹x,P⁻¹y)`. -/
@[expose]
def transport (P : V ≃ₗ[ℂ] W) : InvariantHermitianData Γ W where
  representation := H.transportRepresentation P
  form := H.pullbackForm P
  isSymm := ⟨fun x y ↦ H.pullbackForm_conj_symm P y x⟩
  diagonal_nonneg x := H.diagonal_nonneg (P.symm x)
  definite x := by
    constructor
    · intro hx
      have hzero : P.symm x = 0 := (H.definite (P.symm x)).mp hx
      simpa using congrArg P hzero
    · rintro rfl
      simp [pullbackForm]
  invariant γ x y := by
    simpa [transportRepresentation, pullbackForm,
      LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
      LinearMap.GeneralLinearGroup.ofLinearEquiv_smul] using
        H.invariant γ (P.symm x) (P.symm y)

/-- The transported representation acts by conjugating the original action through `P`. -/
@[simp]
theorem transport_action_apply (P : V ≃ₗ[ℂ] W) (γ : Γ) (x : V) :
    (H.transport P).action γ (P x) = P (H.action γ x) := by
  simp [action, transport, transportRepresentation,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply]

end InvariantHermitianData

end Algebra
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The weight-only slash of a vector-valued function at a cusp representative.

For determinant-one matrices this is `(cτ+d)⁻ᵏ F(γτ)`.  The representation is absent: the
automorphy equation below identifies this value with `ρ(γ) F(τ)` only when `γ ∈ Γ`. -/
@[expose]
def weightSlash (k : ℤ) (γ : SL(2, ℤ)) (F : ℍ → V) (τ : ℍ) : V :=
  (UpperHalfPlane.denom (mapGL ℝ γ) τ : ℂ) ^ (-k) • F (γ • τ)

/-- The vector-valued weight slash is a right action. -/
theorem weightSlash_mul (k : ℤ) (a b : SL(2, ℤ)) (F : ℍ → V) :
    weightSlash k b (weightSlash k a F) = weightSlash k (a * b) F := by
  funext τ
  unfold weightSlash
  rw [smul_smul, mul_smul a b τ]
  rw [mul_comm, ← mul_zpow, ← Matrix.SpecialLinearGroup.denom_mapGL_mul]

/-- Slashing by an integer power of `T` is translation of the argument. -/
theorem weightSlash_T_zpow_apply (k j : ℤ) (F : ℍ → V) (τ : ℍ) :
    weightSlash k (ModularGroup.T ^ j) F τ = F ((j : ℝ) +ᵥ τ) := by
  rw [weightSlash, ModularGroup.mapGL_T_zpow_eq_upperRightHom,
    UpperHalfPlane.modular_T_zpow_smul]
  simp [UpperHalfPlane.denom, Matrix.GeneralLinearGroup.upperRightHom_apply]

/-- A constant linear equivalence commutes with the vector-valued weight slash. -/
theorem weightSlash_action (H : InvariantHermitianData Γ V) (k : ℤ) (γ : Γ)
    (a : SL(2, ℤ)) (F : ℍ → V) :
    weightSlash k a (fun τ ↦ H.action γ (F τ)) =
      fun τ ↦ H.action γ (weightSlash k a F τ) := by
  funext τ
  simp [weightSlash]

@[simp]
theorem weightSlash_zero (k : ℤ) (γ : SL(2, ℤ)) :
    weightSlash (V := V) k γ 0 = 0 := by
  funext τ
  simp [weightSlash]

theorem weightSlash_add (k : ℤ) (γ : SL(2, ℤ)) (F G : ℍ → V) :
    weightSlash k γ (F + G) = weightSlash k γ F + weightSlash k γ G := by
  funext τ
  simp [weightSlash, smul_add]

theorem weightSlash_smul (k : ℤ) (γ : SL(2, ℤ)) (c : ℂ) (F : ℍ → V) :
    weightSlash k γ (c • F) = c • weightSlash k γ F := by
  funext τ
  simp [weightSlash, smul_smul, mul_comm]

/-- Negating a special-linear matrix changes the weight-only slash only by its central
weight factor.  This statement concerns the actual function values and imposes no parity
condition on the ambient representation. -/
theorem weightSlash_neg_matrix (k : ℤ) (γ : SL(2, ℤ)) (F : ℍ → V) :
    weightSlash k (-γ) F = (-1 : ℂ) ^ (-k) • weightSlash k γ F := by
  funext τ
  simp only [weightSlash, mapGL_neg, ModularGroup.SL_neg_smul, UpperHalfPlane.denom_neg,
    Pi.smul_apply]
  rw [show (-UpperHalfPlane.denom (mapGL ℝ γ) τ : ℂ) =
      (-1 : ℂ) * UpperHalfPlane.denom (mapGL ℝ γ) τ by ring, mul_zpow]
  rw [smul_smul]

/-- Weight-only slashing preserves continuity. -/
theorem weightSlash_continuous (k : ℤ) (γ : SL(2, ℤ)) {F : ℍ → V}
    (hF : Continuous F) : Continuous (weightSlash k γ F) := by
  unfold weightSlash
  apply Continuous.smul
  · apply Continuous.zpow₀
    · fun_prop
    · intro τ
      exact Or.inl (UpperHalfPlane.denom_ne_zero _ _)
  · exact hF.comp (by fun_prop)

@[simp]
theorem weightSlash_neg (k : ℤ) (γ : SL(2, ℤ)) (F : ℍ → V) :
    weightSlash k γ (-F) = -weightSlash k γ F := by
  funext τ
  simp [weightSlash]

/-- The actual vector automorphy equation
`F(γτ) = (cτ+d)ᵏ ρ(γ)F(τ)` for `γ ∈ Γ`. -/
@[expose]
def IsVectorAutomorphic (H : InvariantHermitianData Γ V) (k : ℤ) (F : ℍ → V) : Prop :=
  ∀ (γ : Γ) (τ : ℍ),
    F (γ • τ) = (UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ : ℂ) ^ k •
      H.action γ (F τ)

namespace IsVectorAutomorphic

variable {H : InvariantHermitianData Γ V} {k : ℤ} {F G : ℍ → V}

theorem zero : IsVectorAutomorphic H k (0 : ℍ → V) := by
  intro γ τ
  simp

theorem add (hF : IsVectorAutomorphic H k F) (hG : IsVectorAutomorphic H k G) :
    IsVectorAutomorphic H k (F + G) := by
  intro γ τ
  change F (γ • τ) + G (γ • τ) = _ • H.action γ (F τ + G τ)
  rw [hF γ τ, hG γ τ, map_add, smul_add]

theorem smul (hF : IsVectorAutomorphic H k F) (c : ℂ) :
    IsVectorAutomorphic H k (c • F) := by
  intro γ τ
  rw [Pi.smul_apply, hF γ τ]
  simp [smul_smul, mul_comm]

theorem neg (hF : IsVectorAutomorphic H k F) : IsVectorAutomorphic H k (-F) := by
  simpa only [neg_one_smul] using hF.smul (-1 : ℂ)

end IsVectorAutomorphic

/-- A closed-open fundamental strip for the strict translation width. -/
def strictWidthStrip (Γ : Subgroup SL(2, ℤ)) : Set ℍ :=
  {τ | 0 ≤ τ.re ∧ τ.re < Γ.strictLevel}

/-- Every point of the upper half-plane is an integral strict-width translate of a point in the
chosen half-open strip. -/
theorem exists_strictWidthStrip_vadd [Γ.FiniteIndex] (τ : ℍ) :
    ∃ (n : ℤ) (z : ℍ), z ∈ strictWidthStrip Γ ∧
      τ = ((((Γ.strictLevel : ℤ) * n : ℤ) : ℝ) +ᵥ z) := by
  let n : ℤ := ⌊τ.re / (Γ.strictLevel : ℝ)⌋
  let z : ℍ := (-((((Γ.strictLevel : ℤ) * n : ℤ) : ℝ))) +ᵥ τ
  have hw : 0 < (Γ.strictLevel : ℝ) := by exact_mod_cast Γ.strictLevel_pos
  have hlo : (n : ℝ) * (Γ.strictLevel : ℝ) ≤ τ.re :=
    (le_div_iff₀ hw).mp (Int.floor_le (τ.re / (Γ.strictLevel : ℝ)))
  have hhi : τ.re < ((n : ℝ) + 1) * (Γ.strictLevel : ℝ) :=
    (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (τ.re / (Γ.strictLevel : ℝ)))
  refine ⟨n, z, ?_, ?_⟩
  · change 0 ≤ z.re ∧ z.re < (Γ.strictLevel : ℝ)
    simp only [z, vadd_re]
    push_cast
    constructor <;> nlinarith
  · simp [z, vadd_vadd]

/-- The filter going uniformly to `i∞` inside one strict-width period. -/
@[expose]
def atStrictWidthInfty (Γ : Subgroup SL(2, ℤ)) : Filter ℍ :=
  atImInfty ⊓ Filter.principal (strictWidthStrip Γ)

/-- Vanishing uniformly on one strict-width period at every cusp.  The subsequent translation
argument for a finite-index subgroup promotes this strip limit to the unrestricted `atImInfty`
limit; it is not built into the definition. No integrability hypothesis is hidden here.
The finite-index instance deliberately restricts this predicate to subgroups of positive
strict width, excluding the vacuous zero-width limit. It need not occur in the predicate body. -/
@[expose, nolint unusedArguments]
def VanishesAtEveryCusp (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (F : ℍ → V) : Prop :=
  ∀ γ : SL(2, ℤ), Tendsto (weightSlash k γ F) (atStrictWidthInfty Γ) (𝓝 0)

namespace VanishesAtEveryCusp

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {F G : ℍ → V}

theorem zero : VanishesAtEveryCusp Γ k (0 : ℍ → V) := by
  intro γ
  rw [weightSlash_zero]
  exact tendsto_const_nhds

theorem add (hF : VanishesAtEveryCusp Γ k F) (hG : VanishesAtEveryCusp Γ k G) :
    VanishesAtEveryCusp Γ k (F + G) := by
  intro γ
  rw [weightSlash_add]
  change Tendsto (fun x ↦ weightSlash k γ F x + weightSlash k γ G x) _ _
  simpa using (hF γ).add (hG γ)

theorem smul (hF : VanishesAtEveryCusp Γ k F) (c : ℂ) :
    VanishesAtEveryCusp Γ k (c • F) := by
  intro γ
  rw [weightSlash_smul]
  change Tendsto (fun x ↦ c • weightSlash k γ F x) _ _
  simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℍ ↦ c) _ (𝓝 c)).smul (hF γ))

theorem neg (hF : VanishesAtEveryCusp Γ k F) : VanishesAtEveryCusp Γ k (-F) := by
  simpa only [neg_one_smul] using hF.smul (-1 : ℂ)

end VanishesAtEveryCusp

/-- An actual holomorphic vector-valued cusp function for a finite-index subgroup and the
supplied unitary representation. -/
structure ActualCuspFunction [Γ.FiniteIndex] (H : InvariantHermitianData Γ V) (k : ℤ) where
  /-- The underlying function on the complex upper half-plane. -/
  toFun : ℍ → V
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) toFun
  automorphic : IsVectorAutomorphic H k toFun
  vanishes : VanishesAtEveryCusp Γ k toFun

namespace ActualCuspFunction

variable [Γ.FiniteIndex]

instance (H : InvariantHermitianData Γ V) (k : ℤ) :
    FunLike (ActualCuspFunction H k) ℍ V where
  coe := ActualCuspFunction.toFun
  coe_injective F G h := by cases F; cases G; cases h; rfl

@[ext]
theorem ext (H : InvariantHermitianData Γ V) (k : ℤ)
    {F G : ActualCuspFunction H k} (h : ∀ τ, F τ = G τ) : F = G :=
  DFunLike.ext F G h

@[simp]
theorem coe_mk (H : InvariantHermitianData Γ V) (k : ℤ) (F : ℍ → V)
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F) (hauto : IsVectorAutomorphic H k F)
    (hcusp : VanishesAtEveryCusp Γ k F) :
    ⇑(⟨F, hF, hauto, hcusp⟩ : ActualCuspFunction H k) = F := rfl

/-- A native scalar cusp form, regarded as an actual cusp function for the trivial
one-dimensional representation.  This retains Mathlib's native holomorphy and all-cusp
vanishing data; it does not add a new scalar cusp-form carrier. -/
@[expose]
def ofCuspForm (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    ActualCuspFunction (InvariantHermitianData.standardScalar Γ) k where
  toFun := f
  holomorphic := CuspFormClass.holo f
  automorphic := by
    intro γ τ
    change f ((γ : SL(2, ℤ)) • τ) = _
    have hslash : ((⇑f ∣[k] (γ : SL(2, ℤ))) τ) = f τ := by
      rw [ModularForm.SL_slash]
      exact congrFun (f.slash_action_eq' (mapGL ℝ (γ : SL(2, ℤ))) ⟨γ, γ.property, rfl⟩) τ
    have hcov := (ModularForm.slash_action_eq'_iff k (⇑f) γ τ).mp hslash
    simpa [UpperHalfPlane.denom, InvariantHermitianData.standardScalar,
      InvariantHermitianData.action] using hcov
  vanishes := by
    intro σ
    have heq : weightSlash k σ (⇑f) = (⇑f ∣[k] σ) := by
      funext τ
      rw [ModularForm.SL_slash_apply]
      change UpperHalfPlane.denom (mapGL ℝ σ) τ ^ (-k) * f (σ • τ) =
        f (σ • τ) * UpperHalfPlane.denom (mapGL ℝ σ) τ ^ (-k)
      exact mul_comm _ _
    rw [heq]
    exact (CuspFormClass.zero_at_infty_slash f σ).mono_left inf_le_left

@[simp]
theorem coe_ofCuspForm (f : CuspForm (Γ.map (mapGL ℝ)) k) :
    ⇑(ofCuspForm f : ActualCuspFunction (InvariantHermitianData.standardScalar Γ) k) = f :=
  rfl

/-- The vector-valued weight slash of the scalar comparison object is Mathlib's native scalar
slash, pointwise and with the same right-action convention. -/
theorem weightSlash_ofCuspForm (f : CuspForm (Γ.map (mapGL ℝ)) k)
    (σ : SL(2, ℤ)) :
    weightSlash k σ (ofCuspForm f) = (⇑f ∣[k] σ) := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  change UpperHalfPlane.denom (mapGL ℝ σ) τ ^ (-k) * f (σ • τ) =
    f (σ • τ) * UpperHalfPlane.denom (mapGL ℝ σ) τ ^ (-k)
  exact mul_comm _ _

theorem transform (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (γ : Γ) (τ : ℍ) :
    F (γ • τ) =
      (UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ : ℂ) ^ k •
        H.action γ (F τ) :=
  F.automorphic γ τ

/-- On an element of `Γ`, the weight-only slash is exactly the supplied representation action.
This is the bridge between actual automorphy and invariance of the vector Petersson density. -/
theorem weightSlash_subgroup_eq_representation (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (γ : Γ) :
    weightSlash k γ F = fun τ ↦ H.action γ (F τ) := by
  funext τ
  rw [weightSlash, show F ((γ : SL(2, ℤ)) • τ) = _ from F.transform H k γ τ, ← mul_smul,
    ← zpow_add₀ (UpperHalfPlane.denom_ne_zero _ _), neg_add_cancel, zpow_zero, one_smul]

/-- In a cusp coordinate, translation by any integral multiple of the strict width acts by the
corresponding power of the actual cusp monodromy. -/
theorem weightSlash_strictLevel_zsmul (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (σ : SL(2, ℤ)) (n : ℤ) (τ : ℍ) :
    weightSlash k σ F ((((Γ.strictLevel : ℤ) * n : ℤ) : ℝ) +ᵥ τ) =
      H.action ((InvariantHermitianData.strictTranslation (Γ := Γ) σ) ^ n)
        (weightSlash k σ F τ) := by
  let γ : Γ := (InvariantHermitianData.strictTranslation (Γ := Γ) σ) ^ n
  have hgroup : σ * ModularGroup.T ^ ((Γ.strictLevel : ℤ) * n) = (γ : SL(2, ℤ)) * σ := by
    simp only [γ, Subgroup.coe_zpow, InvariantHermitianData.strictTranslation, zpow_mul,
      zpow_natCast]
    rw [conj_zpow]
    group
  calc
    weightSlash k σ F ((((Γ.strictLevel : ℤ) * n : ℤ) : ℝ) +ᵥ τ) =
        weightSlash k (ModularGroup.T ^ ((Γ.strictLevel : ℤ) * n))
          (weightSlash k σ F) τ :=
      (weightSlash_T_zpow_apply k ((Γ.strictLevel : ℤ) * n) (weightSlash k σ F) τ).symm
    _ = weightSlash k (σ * ModularGroup.T ^ ((Γ.strictLevel : ℤ) * n)) F τ :=
      congrFun (weightSlash_mul k σ (ModularGroup.T ^ ((Γ.strictLevel : ℤ) * n)) F) τ
    _ = weightSlash k ((γ : SL(2, ℤ)) * σ) F τ := by rw [hgroup]
    _ = weightSlash k σ (weightSlash k γ F) τ :=
      congrFun (weightSlash_mul k γ σ F).symm τ
    _ = weightSlash k σ (fun z ↦ H.action γ (F z)) τ := by
      rw [F.weightSlash_subgroup_eq_representation H k γ]
    _ = H.action γ (weightSlash k σ F τ) := congrFun (weightSlash_action H k γ σ F) τ

instance instZero (H : InvariantHermitianData Γ V) (k : ℤ) :
    Zero (ActualCuspFunction H k) where
  zero :=
    { toFun := 0
      holomorphic := mdifferentiable_const
      automorphic := IsVectorAutomorphic.zero
      vanishes := VanishesAtEveryCusp.zero }

instance (H : InvariantHermitianData Γ V) (k : ℤ) :
    IsZeroApply (ActualCuspFunction H k) where
  zero_apply _ := rfl

instance instAdd (H : InvariantHermitianData Γ V) (k : ℤ) :
    Add (ActualCuspFunction H k) where
  add F G :=
    { toFun := F + G
      holomorphic := F.holomorphic.add G.holomorphic
      automorphic := F.automorphic.add G.automorphic
      vanishes := F.vanishes.add G.vanishes }

instance (H : InvariantHermitianData Γ V) (k : ℤ) :
    IsAddApply (ActualCuspFunction H k) where
  add_apply _ _ _ := rfl

instance instNeg (H : InvariantHermitianData Γ V) (k : ℤ) :
    Neg (ActualCuspFunction H k) where
  neg F :=
    { toFun := -F
      holomorphic := F.holomorphic.neg
      automorphic := F.automorphic.neg
      vanishes := F.vanishes.neg }

instance (H : InvariantHermitianData Γ V) (k : ℤ) :
    IsNegApply (ActualCuspFunction H k) where
  neg_apply _ _ := rfl

instance instSMul (H : InvariantHermitianData Γ V) (k : ℤ) :
    SMul ℂ (ActualCuspFunction H k) where
  smul c F :=
    { toFun := c • F
      holomorphic := F.holomorphic.const_smul c
      automorphic := F.automorphic.smul c
      vanishes := F.vanishes.smul c }

instance (H : InvariantHermitianData Γ V) (k : ℤ) :
    IsSMulApply ℂ (ActualCuspFunction H k) where
  smul_apply _ _ _ := rfl

instance instSub (H : InvariantHermitianData Γ V) (k : ℤ) :
    Sub (ActualCuspFunction H k) := ⟨fun F G ↦ F + -G⟩

instance (H : InvariantHermitianData Γ V) (k : ℤ) :
    IsSubApply (ActualCuspFunction H k) where
  sub_apply F G τ := by
    change (F + -G) τ = F τ - G τ
    simp [sub_eq_add_neg]

instance instNatSMul (H : InvariantHermitianData Γ V) (k : ℤ) :
    SMul ℕ (ActualCuspFunction H k) := ⟨fun n F ↦ (n : ℂ) • F⟩

instance (H : InvariantHermitianData Γ V) (k : ℤ) :
    IsSMulApply ℕ (ActualCuspFunction H k) where
  smul_apply F n τ := by
    change (n : ℂ) • F τ = n • F τ
    rw [Nat.cast_smul_eq_nsmul]

instance instIntSMul (H : InvariantHermitianData Γ V) (k : ℤ) :
    SMul ℤ (ActualCuspFunction H k) := ⟨fun n F ↦ (n : ℂ) • F⟩

instance (H : InvariantHermitianData Γ V) (k : ℤ) :
    IsSMulApply ℤ (ActualCuspFunction H k) where
  smul_apply F n τ := by
    change (n : ℂ) • F τ = n • F τ
    rw [Int.cast_smul_eq_zsmul]

instance instAddCommGroup (H : InvariantHermitianData Γ V) (k : ℤ) :
    AddCommGroup (ActualCuspFunction H k) :=
  fast_instance% FunLike.addCommGroup

instance instModule (H : InvariantHermitianData Γ V) (k : ℤ) :
    Module ℂ (ActualCuspFunction H k) := FunLike.module

/-- The actual value span, rather than the whole ambient representation space. -/
def valueSpan (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range F)

theorem value_mem_valueSpan (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (τ : ℍ) : F τ ∈ F.valueSpan :=
  Submodule.subset_span ⟨τ, rfl⟩

/-- The span of the values of an actual automorphic function is stable under the supplied
representation.  No stability or central parity condition is imposed on an unused ambient
summand of `V`. -/
theorem valueSpan_stable (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) : H.IsRepresentationStable F.valueSpan := by
  intro γ x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨τ, rfl⟩ := hx
      rw [← congrFun (F.weightSlash_subgroup_eq_representation H k γ) τ]
      exact F.valueSpan.smul_mem _
        (value_mem_valueSpan H k F ((γ : SL(2, ℤ)) • τ))
  | zero => simp
  | add x y hx hy hx' hy' => simpa using F.valueSpan.add_mem hx' hy'
  | smul c x hx hx' =>
      rw [map_smul]
      exact F.valueSpan.smul_mem c hx'

/-- If the central element belongs to `Γ`, its parity action is forced on the actual value span.
No corresponding condition is imposed on a complementary ambient summand never reached by `F`. -/
theorem central_compatibility_on_valueSpan (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (x : F.valueSpan) :
    H.action ⟨-1, hneg⟩ (x : V) = (-1 : ℂ) ^ k • (x : V) := by
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← (Commute.refl (-1 : ℂ)).mul_zpow, neg_one_mul, neg_neg, one_zpow]
  have hvalue : ∀ τ : ℍ,
      H.action ⟨-1, hneg⟩ (F τ) = (-1 : ℂ) ^ k • F τ := by
    intro τ
    have htransform := F.transform H k ⟨-1, hneg⟩ τ
    have hf : F τ = (-1 : ℂ) ^ k • H.action ⟨-1, hneg⟩ (F τ) := by
      simpa [mapGL_neg_one, _root_.neg_smul, one_smul, UpperHalfPlane.denom_neg,
        UpperHalfPlane.denom_one] using htransform
    calc
      H.action ⟨-1, hneg⟩ (F τ) =
          1 • H.action ⟨-1, hneg⟩ (F τ) := by simp
      _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) •
          H.action ⟨-1, hneg⟩ (F τ) := by simp [hsign]
      _ = (-1 : ℂ) ^ k • ((-1 : ℂ) ^ k •
          H.action ⟨-1, hneg⟩ (F τ)) := by rw [smul_smul]
      _ = (-1 : ℂ) ^ k • F τ := by rw [← hf]
  have hall : ∀ y : V, y ∈ F.valueSpan →
      H.action ⟨-1, hneg⟩ y = (-1 : ℂ) ^ k • y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨τ, rfl⟩ := hy
        exact hvalue τ
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx =>
        rw [map_smul, hx, smul_smul, smul_smul, mul_comm]
  exact hall x x.property

theorem valueSpan_eq_bot_iff (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) : F.valueSpan = ⊥ ↔ F = 0 := by
  constructor
  · intro hspan
    ext τ
    have hmem : F τ ∈ (⊥ : Submodule ℂ V) := by
      rw [← hspan]
      exact value_mem_valueSpan H k F τ
    simpa using hmem
  · rintro rfl
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro x ⟨τ, rfl⟩
      simp
    · exact bot_le

theorem valueSpan_ne_bot_iff (H : InvariantHermitianData Γ V) (k : ℤ)
    (F : ActualCuspFunction H k) : F.valueSpan ≠ ⊥ ↔ F ≠ 0 := by
  rw [ne_eq, ne_eq, valueSpan_eq_bot_iff]

instance valueSpan_finiteDimensional [FiniteDimensional ℂ V]
    (H : InvariantHermitianData Γ V) (k : ℤ) (F : ActualCuspFunction H k) :
    FiniteDimensional ℂ F.valueSpan :=
  FiniteDimensional.finiteDimensional_submodule _

/-- Actual cusp functions whose values lie in a prescribed subspace.  This is a submodule of
the actual cusp-function space, rather than a separate function carrier. -/
def valuesIn (H : InvariantHermitianData Γ V) (k : ℤ) (S : Submodule ℂ V) :
    Submodule ℂ (ActualCuspFunction H k) where
  carrier := {F | ∀ τ : ℍ, F τ ∈ S}
  zero_mem' τ := by simp
  add_mem' {F G} hF hG τ := by simpa using S.add_mem (hF τ) (hG τ)
  smul_mem' c F hF τ := by simpa using S.smul_mem c (hF τ)

@[simp]
theorem mem_valuesIn_iff (H : InvariantHermitianData Γ V) (k : ℤ)
    (S : Submodule ℂ V) (F : ActualCuspFunction H k) :
    F ∈ valuesIn H k S ↔ ∀ τ, F τ ∈ S :=
  Iff.rfl

/-- The Hermitian numerator acquires exactly the squared automorphy factor.  This is the
algebraic half of Γ-invariance of the density; the analytic half is the native formula for
`Im(γτ)`. -/
theorem form_transform (H : InvariantHermitianData Γ V) (k : ℤ)
    (F G : ActualCuspFunction H k) (γ : Γ) (τ : ℍ) :
    H.form (F (γ • τ)) (G (γ • τ)) =
      (conj (UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ) *
        UpperHalfPlane.denom (mapGL ℝ (γ : SL(2, ℤ))) τ) ^ k * H.form (F τ) (G τ) := by
  rw [F.transform H k γ τ, G.transform H k γ τ]
  rw [H.form.map_smulₛₗ]
  simp only [LinearMap.smul_apply]
  rw [(H.form (H.action γ (F τ))).map_smul, H.invariant_action]
  simp only [starRingEnd_apply, map_zpow₀]
  rw [mul_zpow]
  ring

end ActualCuspFunction

end UnitaryVectorPetersson
end TauCeti
