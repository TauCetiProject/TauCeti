/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Finsupp.CoordinateInclusion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.NumberTheory.ModularForms.QExpansion.PrincipalPart
import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# Gauged principal parts of vector-valued weak forms on `SL₂(ℤ)`

Let `ρ : SL₂(ℤ) → GL_ι(ℂ)` be a finite-dimensional representation and `k ∈ ℤ`. A vector-valued
weak form of weight `k` for `ρ` is a function `F : ℍ → ℂ^ι` with holomorphic components, the
covariance law `F ∣[k] γ = ρ(γ) F`, and an exponential bound for every component on each vertical
half-strip above a positive height (`IsVectorWeakForm`). These functions form the complex vector
space `vectorWeakForms k ρ`.

An exponent `η : ι → ℂ` for `ρ` is a specified choice of logarithms of a diagonal translation
matrix: `ρ(T) = diag (exp (2πi η_j))` (`IsExponent`). It is not normalized, and the integral
shifts `η + m` are exponents too. Given an exponent, each gauged component
`exp (-2πi η_j τ) F_j(τ)` is `1`-periodic and meromorphic at the cusp, so it has Laurent
coefficients `a_F(n)` (`gaugeCoeff`), and
`F_j(τ) = ∑ₙ a_F(n) exp (2πi (η_j + n) τ)` sufficiently high in the upper half-plane.

The *inclusive principal part* `P_η F` records, in every component, the coefficients `a_F(-n)`
for `n ≥ 0`, constant term included. It is a complex-linear map
`gaugePrincipalMap k ρ η hη : vectorWeakForms k ρ →ₗ[ℂ] (ι → ℕ →₀ ℂ)`. Its kernel is the space
`M^(η + 1) = gaugeHolomorphicForms k ρ (η + 1) _` of weak forms with no negative coefficients in
the gauge `η + 1` (`ker_gaugePrincipalMap`). For a pole bound `N j` in each component `j`, the
principal parts of pole order at most `N j` in component `j` form a finite-dimensional space with
coordinates `∀ j, Fin (N j + 1) → ℂ` (`cutoffCoordinates`), and every principal part has some such
cutoff.

## Main declarations

* `TauCeti.PrincipalPartsOfVectorValuedModularForms.gaugeCoeff_add_intCast`: an integral shift of
  the exponent reindexes the coefficients.
* `IsVectorWeakForm.meromorphicAt_cuspFunction_gaugeComponent` (in the same namespace): the
  gauged components of a weak form are meromorphic at the cusp.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm.hasSum_gaugeCoeff`: the
  expansion of each component in the gauge `η` converges to that component.
* `IsVectorWeakForm.eq_zero_of_forall_gaugeCoeff_eq_zero` (in the same namespace): a weak form
  whose coefficients in the gauge `η` all vanish is zero.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.gaugeCoeffLinearMap`: a single coefficient as
  a linear functional on weak forms.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.gaugePrincipalMap`: the linear map `P_η`.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.ker_gaugePrincipalMap`: `ker P_η = M^(η + 1)`.
* `eq_zero_of_gaugePrincipalMap_eq_zero_of_gaugeCoeff_eq_zero` (in
  `TauCeti.PrincipalPartsOfVectorValuedModularForms`): a weak form with `P_η F = 0` whose
  coefficients at all positive indices vanish is zero.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.cutoffCoordinates`: principal parts of pole
  order at most `N j` in each component `j` as a finite coordinate space.
* `TauCeti.PrincipalPartsOfVectorValuedModularForms.boundedWeakForms`: the space `W_N` of weak
  forms whose principal part has pole order at most `N j` in each component `j`, which contains
  `ker P_η`.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*, in
  *Conformal Field Theory, Automorphic Forms and Related Topics*, Contrib. Math. Comput. Sci. 8,
  Springer, 2014, 247–286 (arXiv:1310.4458), §§2–3.
* M. Knopp and G. Mason, *On vector-valued modular forms and their Fourier coefficients*,
  Acta Arith. 110 (2003), 117–124, §2.
-/

public noncomputable section

open UpperHalfPlane TauCeti.UpperHalfPlane Function Filter Complex Matrix Module
open scoped MatrixGroups Manifold ModularForm Real

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

variable {ι : Type*}

/-! ### Gauged components and coefficients -/

/-- The gauged `j`-th component `τ ↦ exp (-2πi η_j τ) F_j(τ)` of `F`. -/
def gaugeComponent (η : ι → ℂ) (F : ℍ → ι → ℂ) (j : ι) : ℍ → ℂ :=
  exponentGauge 1 (η j) fun τ ↦ F τ j

/-- The gauged component is the exponent gauge `exponentGauge 1 (η j)` of the `j`-th
component. -/
theorem gaugeComponent_def (η : ι → ℂ) (F : ℍ → ι → ℂ) (j : ι) :
    gaugeComponent η F j = exponentGauge 1 (η j) fun τ ↦ F τ j := (rfl)

@[simp]
theorem gaugeComponent_apply (η : ι → ℂ) (F : ℍ → ι → ℂ) (j : ι) (τ : ℍ) :
    gaugeComponent η F j τ = cexp (-(2 * π * I * η j * τ)) * F τ j := by
  simp [gaugeComponent_def]

@[simp]
theorem gaugeComponent_zero (η : ι → ℂ) (j : ι) : gaugeComponent η 0 j = 0 :=
  exponentGauge_zero 1 (η j)

@[simp]
theorem gaugeComponent_add (η : ι → ℂ) (F G : ℍ → ι → ℂ) (j : ι) :
    gaugeComponent η (F + G) j = gaugeComponent η F j + gaugeComponent η G j :=
  exponentGauge_add 1 (η j) _ _

@[simp]
theorem gaugeComponent_smul (η : ι → ℂ) (c : ℂ) (F : ℍ → ι → ℂ) (j : ι) :
    gaugeComponent η (c • F) j = c • gaugeComponent η F j :=
  exponentGauge_smul 1 (η j) c _

/-- Taking the gauged `j`-th component, as a linear map. -/
def gaugeComponentLinearMap (η : ι → ℂ) (j : ι) : (ℍ → ι → ℂ) →ₗ[ℂ] (ℍ → ℂ) where
  toFun F := gaugeComponent η F j
  map_add' F G := gaugeComponent_add η F G j
  map_smul' c F := gaugeComponent_smul η c F j

@[simp]
theorem gaugeComponentLinearMap_apply (η : ι → ℂ) (j : ι) (F : ℍ → ι → ℂ) :
    gaugeComponentLinearMap η j F = gaugeComponent η F j := (rfl)

/-- Shifting the exponent of every component by an integer is a further integral gauge. -/
theorem gaugeComponent_add_intCast (η : ι → ℂ) (m : ι → ℤ) (F : ℍ → ι → ℂ) (j : ι) :
    gaugeComponent (η + fun i ↦ (m i : ℂ)) F j = exponentGauge 1 (m j) (gaugeComponent η F j) := by
  rw [gaugeComponent_def, gaugeComponent_def, exponentGauge_exponentGauge, Pi.add_apply,
    add_comm]

/-- The coefficient `a_F(n)` of `F` in the gauge `η`: the `n`-th Laurent coefficient, in
`q = exp (2πi τ)`, of the gauged `j`-th component. -/
def gaugeCoeff (η : ι → ℂ) (F : ℍ → ι → ℂ) (j : ι) (n : ℤ) : ℂ :=
  (laurentQExpansion 1 (gaugeComponent η F j)).coeff n

theorem gaugeCoeff_def (η : ι → ℂ) (F : ℍ → ι → ℂ) (j : ι) (n : ℤ) :
    gaugeCoeff η F j n = (laurentQExpansion 1 (gaugeComponent η F j)).coeff n := (rfl)

@[simp]
theorem gaugeCoeff_zero (η : ι → ℂ) (j : ι) (n : ℤ) : gaugeCoeff η 0 j n = 0 := by
  rw [gaugeCoeff_def, gaugeComponent_zero, laurentQExpansion_zero, HahnSeries.coeff_zero]

/-- **Integral gauge shifts.** Shifting the exponent by an integral vector `m` reindexes the
coefficients: the coefficient at `n` in the gauge `η + m` is the coefficient at `n + m_j` in the
gauge `η`. -/
theorem gaugeCoeff_add_intCast {η : ι → ℂ} {F : ℍ → ι → ℂ} {j : ι}
    (hF : MeromorphicAt (cuspFunction 1 (gaugeComponent η F j)) 0) (m : ι → ℤ) (n : ℤ) :
    gaugeCoeff (η + fun i ↦ (m i : ℂ)) F j n = gaugeCoeff η F j (n + m j) := by
  rw [gaugeCoeff_def, gaugeComponent_add_intCast,
    laurentQExpansion_coeff_exponentGauge_intCast one_pos hF, gaugeCoeff_def]

/-- The integral vector `e_j` read in `ℂ`. -/
private theorem intCast_single_one [DecidableEq ι] (j : ι) :
    (fun l ↦ ((Pi.single j 1 : ι → ℤ) l : ℂ)) = Pi.single j 1 := by
  funext l
  rcases eq_or_ne l j with rfl | h <;> simp [*]

/-- Raising the `j`-th entry of the exponent by one shifts the coefficients of the `j`-th
component by one and leaves the other components unchanged. -/
theorem gaugeCoeff_add_single [DecidableEq ι] {η : ι → ℂ} {F : ℍ → ι → ℂ} {i : ι}
    (hF : MeromorphicAt (cuspFunction 1 (gaugeComponent η F i)) 0) (j : ι) (n : ℤ) :
    gaugeCoeff (η + Pi.single j 1) F i n =
      gaugeCoeff η F i (n + (Pi.single j 1 : ι → ℤ) i) := by
  rw [← intCast_single_one, gaugeCoeff_add_intCast hF]

/-- The gauged Laurent coefficients are additive on functions whose gauged components are
meromorphic at the cusp. -/
theorem gaugeCoeff_add {η : ι → ℂ} {F G : ℍ → ι → ℂ} {j : ι}
    (hF : MeromorphicAt (cuspFunction 1 (gaugeComponent η F j)) 0)
    (hG : MeromorphicAt (cuspFunction 1 (gaugeComponent η G j)) 0) (n : ℤ) :
    gaugeCoeff η (F + G) j n = gaugeCoeff η F j n + gaugeCoeff η G j n := by
  rw [gaugeCoeff_def, gaugeComponent_add, laurentQExpansion_add hF hG, HahnSeries.coeff_add,
    gaugeCoeff_def, gaugeCoeff_def]

/-- The gauged Laurent coefficients are homogeneous on functions whose gauged components are
meromorphic at the cusp. -/
theorem gaugeCoeff_smul {η : ι → ℂ} {F : ℍ → ι → ℂ} {j : ι}
    (hF : MeromorphicAt (cuspFunction 1 (gaugeComponent η F j)) 0) (c : ℂ) (n : ℤ) :
    gaugeCoeff η (c • F) j n = c * gaugeCoeff η F j n := by
  rw [gaugeCoeff_def, gaugeComponent_smul, laurentQExpansion_smul hF, HahnSeries.coeff_smul,
    smul_eq_mul, gaugeCoeff_def]

/-- In the gauge `0` the coefficients of a constant function are its value in degree zero and
`0` elsewhere. -/
theorem gaugeCoeff_zero_const (v : ι → ℂ) (j : ι) (n : ℤ) :
    gaugeCoeff 0 (fun _ ↦ v) j n = if n = 0 then v j else 0 := by
  rw [gaugeCoeff_def, gaugeComponent_def, Pi.zero_apply, exponentGauge_zero_exponent,
    laurentQExpansion_const, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

/-- The inclusive principal part `P_η F`: in component `j`, the coefficient of degree `n` is
`a_F(-n)`, for every `n ≥ 0`, the constant term included. -/
def gaugePrincipalPart (η : ι → ℂ) (F : ℍ → ι → ℂ) : ι → ℕ →₀ ℂ :=
  fun j ↦ principalPart 1 (gaugeComponent η F j)

@[simp]
theorem gaugePrincipalPart_apply (η : ι → ℂ) (F : ℍ → ι → ℂ) (j : ι) (n : ℕ) :
    gaugePrincipalPart η F j n = gaugeCoeff η F j (-n) :=
  principalPart_apply 1 _ n

@[simp]
theorem gaugePrincipalPart_zero (η : ι → ℂ) : gaugePrincipalPart η 0 = 0 := by
  funext j
  ext n
  rw [gaugePrincipalPart_apply, gaugeCoeff_zero, Pi.zero_apply, FunLike.coe_zero, Pi.zero_apply]

/-- In the gauge `0` the principal part of a constant function is its value, in degree zero. -/
theorem gaugePrincipalPart_zero_const (v : ι → ℂ) :
    gaugePrincipalPart 0 (fun _ ↦ v) = fun j ↦ Finsupp.single 0 (v j) := by
  funext j
  ext n
  rw [gaugePrincipalPart_apply, gaugeCoeff_zero_const, Finsupp.single_apply]
  by_cases hn : n = 0 <;> simp [hn]

/-- In the gauge `-1` a constant function has zero principal part. -/
theorem gaugePrincipalPart_neg_one_const (v : ι → ℂ) :
    gaugePrincipalPart (-1) (fun _ ↦ v) = 0 := by
  funext j
  ext n
  have hc : MeromorphicAt (cuspFunction 1 (gaugeComponent 0 (fun _ ↦ v) j)) 0 := by
    simp [gaugeComponent_def, cuspFunction_const]
  have hη : (0 + fun _ ↦ ((-1 : ℤ) : ℂ)) = (-1 : ι → ℂ) := funext fun _ ↦ by simp
  rw [gaugePrincipalPart_apply, ← hη, gaugeCoeff_add_intCast hc, gaugeCoeff_zero_const]
  simp only [Pi.zero_apply, FunLike.coe_zero, ite_eq_right_iff]
  exact fun h ↦ absurd h (by omega)

/-! ### Finite cutoffs -/

/-- Principal parts of pole order at most `N j` in every component `j`: the coefficients of
degree greater than `N j` vanish there. A uniform bound `n` is the case `N = fun _ ↦ n`. -/
def cutoffParts (N : ι → ℕ) : Submodule ℂ (ι → ℕ →₀ ℂ) :=
  Submodule.pi Set.univ fun j ↦ Finsupp.supported ℂ ℂ (Set.Iic (N j))

@[simp]
theorem mem_cutoffParts_iff {N : ι → ℕ} {p : ι → ℕ →₀ ℂ} :
    p ∈ cutoffParts N ↔ ∀ j n, N j < n → p j n = 0 := by
  simp [cutoffParts, Submodule.mem_pi, Finsupp.mem_supported']

/-- Every principal part has pole order at most `N j` in component `j`, for some bounds `N`. -/
theorem exists_mem_cutoffParts (p : ι → ℕ →₀ ℂ) : ∃ N, p ∈ cutoffParts N := by
  refine ⟨fun j ↦ (p j).support.sup id, mem_cutoffParts_iff.mpr fun j n hn ↦ ?_⟩
  by_contra h
  exact not_le_of_gt hn (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h))

/-- The coordinates of a principal part of pole order at most `N j` in component `j`: its
coefficients of degrees `0, …, N j` there, zeros included. -/
def cutoffCoordinates (N : ι → ℕ) : cutoffParts N ≃ₗ[ℂ] (∀ j, Fin (N j + 1) → ℂ) where
  toFun p j := Finsupp.coordinateRestriction (R := ℂ) (N j + 1) ((p : ι → ℕ →₀ ℂ) j)
  invFun c := ⟨fun j ↦ Finsupp.coordinateInclusion (R := ℂ) (N j + 1) (c j),
    mem_cutoffParts_iff.mpr fun j _ hn ↦ Finsupp.coordinateInclusion_apply_of_le (c j) hn⟩
  map_add' _ _ := by
    funext j
    simp only [Submodule.coe_add, Pi.add_apply, map_add]
  map_smul' _ _ := by
    funext j
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
  left_inv p := by
    ext1
    funext j
    refine Finsupp.coordinateInclusion_coordinateRestriction
      ((Finsupp.mem_supported' _ _).mpr fun n hn ↦ mem_cutoffParts_iff.mp p.property j n ?_)
    simpa using hn
  right_inv c := by
    funext j i
    simp

@[simp]
theorem cutoffCoordinates_apply {N : ι → ℕ} (p : cutoffParts N) (j : ι) (i : Fin (N j + 1)) :
    cutoffCoordinates N p j i = (p : ι → ℕ →₀ ℂ) j i :=
  Finsupp.coordinateRestriction_apply _ _ i

/-- Componentwise restriction agrees with the canonical coordinates on supported parts. -/
@[simp]
theorem piMap_coordinateRestriction_coe_cutoffParts {N : ι → ℕ} (p : cutoffParts N) :
    LinearMap.piMap (fun j ↦ Finsupp.coordinateRestriction (R := ℂ) (N j + 1))
      (p : ι → ℕ →₀ ℂ) = cutoffCoordinates N p := by
  funext j r
  simp only [LinearMap.coe_piMap, Pi.map_apply, Finsupp.coordinateRestriction_apply,
    cutoffCoordinates_apply]

@[simp]
theorem coe_cutoffCoordinates_symm_apply {N : ι → ℕ} (c : ∀ j, Fin (N j + 1) → ℂ) (j : ι)
    (i : Fin (N j + 1)) : ((cutoffCoordinates N).symm c : ι → ℕ →₀ ℂ) j i = c j i :=
  Finsupp.coordinateInclusion_apply_val (c j) i

instance [Finite ι] (N : ι → ℕ) : FiniteDimensional ℂ (cutoffParts N) :=
  LinearEquiv.finiteDimensional (cutoffCoordinates N).symm

/-- Principal parts of pole order at most `N j` in component `j` form a space of dimension
`∑ j, (N j + 1)`. -/
theorem finrank_cutoffParts [Fintype ι] (N : ι → ℕ) :
    finrank ℂ (cutoffParts N) = ∑ j, (N j + 1) := by
  rw [(cutoffCoordinates N).finrank_eq, Module.finrank_pi_fintype]
  simp

/-! ### Exponents and vector-valued weak forms -/

variable [Fintype ι] [DecidableEq ι]

/-- `η` is an exponent for `ρ`: the translation matrix `ρ(T)` is diagonal with entries
`exp (2πi η_j)`. -/
def IsExponent (ρ : SL(2, ℤ) →* GL ι ℂ) (η : ι → ℂ) : Prop :=
  (ρ ModularGroup.T : Matrix ι ι ℂ) = diagonal fun j ↦ cexp (2 * π * I * η j)

/-- The defining equation of an exponent: `ρ(T) = diag (exp (2πi η_j))`. -/
theorem isExponent_iff {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ} :
    IsExponent ρ η ↔ (ρ ModularGroup.T : Matrix ι ι ℂ) = diagonal fun j ↦ cexp (2 * π * I * η j) :=
  Iff.rfl

/-- `0` is an exponent for the trivial representation. -/
theorem isExponent_one_zero : IsExponent (1 : SL(2, ℤ) →* GL ι ℂ) 0 := by
  simp [isExponent_iff]

/-- Integral shifts of an exponent are exponents. -/
theorem IsExponent.add_intCast {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    (hη : IsExponent ρ η) (m : ι → ℤ) : IsExponent ρ (η + fun i ↦ (m i : ℂ)) := by
  rw [isExponent_iff, isExponent_iff.mp hη]
  congr 1
  funext j
  rw [Pi.add_apply, Complex.exp_two_pi_mul_I_mul_add_intCast]

/-- Shifting an exponent by one in every component gives an exponent. -/
theorem IsExponent.add_one {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    (hη : IsExponent ρ η) : IsExponent ρ (η + 1) := by
  convert hη.add_intCast 1
  simp

/-- Shifting a single component of an exponent by one gives an exponent. -/
theorem IsExponent.add_single {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    (hη : IsExponent ρ η) (j : ι) : IsExponent ρ (η + Pi.single j 1) := by
  rw [← intCast_single_one]
  exact hη.add_intCast _

/-- If `ρ(T) ^ n = 1`, then `n` times every exponent is an integer. -/
theorem IsExponent.exists_natCast_mul_eq_intCast {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ} {n : ℕ}
    (hη : IsExponent ρ η) (hT : ρ (ModularGroup.T ^ n) = 1) (j : ι) :
    ∃ L : ℤ, (n : ℂ) * η j = L := by
  have h := congrArg (fun g : GL ι ℂ ↦ (g : Matrix ι ι ℂ) j j) hT
  simp only [map_pow, Units.val_pow_eq_pow_val, isExponent_iff.mp hη,
    diagonal_pow, diagonal_apply_eq, Pi.pow_apply, Units.val_one, one_apply_eq,
    Complex.exp_two_pi_mul_I_mul_pow, mul_assoc (2 * π * I)] at h
  exact Complex.exp_two_pi_mul_I_mul_eq_one_iff.mp h

/-- A vector-valued weak form of integral weight `k` for a representation `ρ` of `SL₂(ℤ)`:
holomorphic components, the covariance law `F ∣[k] γ = ρ(γ) F` componentwise, and on every
vertical half-strip `a ≤ Re τ ≤ b`, `Im τ ≥ C > 0` an exponential bound for every component. -/
structure IsVectorWeakForm (k : ℤ) (ρ : SL(2, ℤ) →* GL ι ℂ) (F : ℍ → ι → ℂ) : Prop where
  mdifferentiable (j : ι) : MDiff fun τ ↦ F τ j
  slash_eq (γ : SL(2, ℤ)) (j : ι) :
    (fun τ ↦ F τ j) ∣[k] γ = fun τ ↦ ((ρ γ : Matrix ι ι ℂ) *ᵥ F τ) j
  exists_bound (j : ι) (a b C : ℝ) (hC : 0 < C) : ∃ A B : ℝ, ∀ τ : ℍ,
    a ≤ τ.re → τ.re ≤ b → C ≤ τ.im → ‖F τ j‖ ≤ A * Real.exp (B * τ.im)

namespace IsVectorWeakForm

variable {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {F G : ℍ → ι → ℂ}

/-- The zero function is a weak form. -/
theorem zero : IsVectorWeakForm k ρ 0 where
  mdifferentiable _ := mdifferentiable_const
  slash_eq γ j := by
    funext τ
    simp [ModularForm.SL_slash_apply]
  exists_bound _ _ _ _ _ := ⟨0, 0, fun _ _ _ _ ↦ by simp⟩

/-- Weak forms are closed under addition. -/
theorem add (hF : IsVectorWeakForm k ρ F) (hG : IsVectorWeakForm k ρ G) :
    IsVectorWeakForm k ρ (F + G) where
  mdifferentiable j := (hF.mdifferentiable j).add (hG.mdifferentiable j)
  slash_eq γ j := by
    funext τ
    have hF' := congrFun (hF.slash_eq γ j) τ
    have hG' := congrFun (hG.slash_eq γ j) τ
    rw [ModularForm.SL_slash_apply] at hF' hG' ⊢
    simp only [Pi.add_apply, mulVec_add, add_mul, hF', hG']
  exists_bound j a b C hC := by
    obtain ⟨A₁, B₁, h₁⟩ := hF.exists_bound j a b C hC
    obtain ⟨A₂, B₂, h₂⟩ := hG.exists_bound j a b C hC
    refine ⟨|A₁| + |A₂|, max B₁ B₂, fun τ ha hb hCτ ↦ ?_⟩
    calc ‖(F + G) τ j‖ ≤ ‖F τ j‖ + ‖G τ j‖ := norm_add_le _ _
      _ ≤ A₁ * Real.exp (B₁ * τ.im) + A₂ * Real.exp (B₂ * τ.im) :=
        add_le_add (h₁ τ ha hb hCτ) (h₂ τ ha hb hCτ)
      _ ≤ |A₁| * Real.exp (max B₁ B₂ * τ.im) + |A₂| * Real.exp (max B₁ B₂ * τ.im) := by
        gcongr <;> first | exact le_abs_self _ | exact le_max_left _ _ | exact le_max_right _ _
      _ = (|A₁| + |A₂|) * Real.exp (max B₁ B₂ * τ.im) := by ring

/-- Weak forms are closed under scalar multiplication. -/
theorem smul (hF : IsVectorWeakForm k ρ F) (c : ℂ) : IsVectorWeakForm k ρ (c • F) where
  mdifferentiable j := (hF.mdifferentiable j).const_smul c
  slash_eq γ j := by
    funext τ
    have hF' := congrFun (hF.slash_eq γ j) τ
    rw [ModularForm.SL_slash_apply] at hF' ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_smul, mul_assoc, hF']
  exists_bound j a b C hC := by
    obtain ⟨A, B, h⟩ := hF.exists_bound j a b C hC
    refine ⟨‖c‖ * |A|, B, fun τ ha hb hCτ ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc]
    grw [h τ ha hb hCτ, le_abs_self A]

end IsVectorWeakForm

/-- A constant vector fixed by every `ρ(γ)` is a vector-valued weak form of weight `0`. -/
theorem isVectorWeakForm_const {ρ : SL(2, ℤ) →* GL ι ℂ} {v : ι → ℂ}
    (hv : ∀ γ, (ρ γ : Matrix ι ι ℂ) *ᵥ v = v) : IsVectorWeakForm 0 ρ fun _ ↦ v where
  mdifferentiable _ := mdifferentiable_const
  slash_eq γ j := by
    rw [Function.const_def (y := v j), ModularForm.is_invariant_const]
    funext _
    simp [hv]
  exists_bound j _ _ _ _ := ⟨‖v j‖, 0, fun _ _ _ _ ↦ by simp⟩

/-- The complex vector space `M!_k(ρ)` of vector-valued weak forms of weight `k` for `ρ`. -/
def vectorWeakForms (k : ℤ) (ρ : SL(2, ℤ) →* GL ι ℂ) : Submodule ℂ (ℍ → ι → ℂ) where
  carrier := {F | IsVectorWeakForm k ρ F}
  zero_mem' := IsVectorWeakForm.zero
  add_mem' hF hG := hF.add hG
  smul_mem' c _ hF := hF.smul c

@[simp]
theorem mem_vectorWeakForms_iff {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {F : ℍ → ι → ℂ} :
    F ∈ vectorWeakForms k ρ ↔ IsVectorWeakForm k ρ F := Iff.rfl

/-! ### Expansions in a chosen exponent -/

namespace IsVectorWeakForm

variable {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {F G : ℍ → ι → ℂ}

/-- Translation by one acts on a weak form through `ρ(T)`. -/
theorem apply_one_vadd (hF : IsVectorWeakForm k ρ F) (τ : ℍ) (j : ι) :
    F ((1 : ℝ) +ᵥ τ) j = ((ρ ModularGroup.T : Matrix ι ι ℂ) *ᵥ F τ) j := by
  have h := congrFun (hF.slash_eq (ModularGroup.T ^ (1 : ℤ)) j) τ
  rwa [ModularForm.slash_T_zpow_apply, zpow_one, Int.cast_one] at h

/-- If `ρ(T) ^ n = 1`, every component of a weak form has period `n`. -/
theorem periodic_apply {n : ℕ} (hF : IsVectorWeakForm k ρ F) (hT : ρ (ModularGroup.T ^ n) = 1)
    (j : ι) : Periodic ((fun τ ↦ F τ j) ∘ ofComplex) ((n : ℝ) : ℂ) := by
  rw [periodic_comp_ofComplex_iff]
  intro τ
  have h := congrFun (hF.slash_eq (ModularGroup.T ^ (n : ℤ)) j) τ
  rw [ModularForm.slash_T_zpow_apply, zpow_natCast, hT] at h
  simpa using h

/-- If `ρ(T) ^ n = 1` for some `n ≠ 0`, every translate `F_j ∣[k] g` of a component of a weak form
is `O(exp (C · Im τ))` at `i∞` for some real `C`. -/
theorem exists_isBigO_slash_apply {n : ℕ} [NeZero n] (hF : IsVectorWeakForm k ρ F)
    (hT : ρ (ModularGroup.T ^ n) = 1) (j : ι) (g : SL(2, ℤ)) :
    ∃ C : ℝ, ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  have hl (l : ι) : ∃ C : ℝ, (fun τ ↦ F τ l) =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
    obtain ⟨A, B, h⟩ := hF.exists_bound l 0 n 1 one_pos
    exact ⟨B, isBigO_exp_of_periodic_of_strip_bound (Nat.cast_pos.mpr (NeZero.pos n))
      (hF.periodic_apply hT l) fun τ h0 h1 hC ↦ h τ h0 h1 hC⟩
  choose C hC using hl
  obtain ⟨M, hM⟩ := Finite.exists_le C
  refine ⟨M, ?_⟩
  rw [hF.slash_eq g j]
  simp only [mulVec, dotProduct]
  exact Asymptotics.IsBigO.fun_sum fun l _ ↦
    (isBigO_exp_mul_im_of_le (hM l) (hC l)).const_mul_left _

variable {η : ι → ℂ}

/-- In the gauge of an exponent, every gauged component is `1`-periodic. -/
theorem periodic_gaugeComponent (hF : IsVectorWeakForm k ρ F) (hη : IsExponent ρ η) (j : ι) :
    Periodic (gaugeComponent η F j ∘ ofComplex) 1 := by
  have h := (periodic_exponentGauge_comp_ofComplex_iff (h := 1) (r := η j)
    (f := fun τ ↦ F τ j) one_ne_zero).mpr fun τ ↦ by
      rw [hF.apply_one_vadd, isExponent_iff.mp hη, mulVec_diagonal]
  rwa [gaugeComponent_def]

/-- In the gauge of an exponent, every gauged component is `O(exp (B · Im τ))` at `i∞` for some
real `B`. -/
theorem exists_isBigO_gaugeComponent (hF : IsVectorWeakForm k ρ F) (hη : IsExponent ρ η)
    (j : ι) : ∃ B : ℝ, gaugeComponent η F j =O[atImInfty] fun τ ↦ Real.exp (B * τ.im) := by
  obtain ⟨A, B, hAB⟩ := hF.exists_bound j 0 1 1 one_pos
  refine ⟨B + 2 * π * (η j).re, isBigO_exp_of_periodic_of_strip_bound one_pos
    (hF.periodic_gaugeComponent hη j) (A := |A| * Real.exp (2 * π * |(η j).im|)) (C := 1)
    fun τ h0 h1 hC ↦ ?_⟩
  have hexp : ‖cexp (-(2 * π * I * η j * τ))‖ ≤
      Real.exp (2 * π * |(η j).im|) * Real.exp (2 * π * (η j).re * τ.im) := by
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    have hre : (-(2 * π * I * η j * (τ : ℂ))).re =
        2 * π * ((η j).re * τ.im + (η j).im * τ.re) := by
      simp only [neg_re, mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im, coe_re,
        coe_im, re_ofNat, im_ofNat]
      ring
    rw [hre]
    have : (η j).im * τ.re ≤ |(η j).im| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    nlinarith [Real.pi_pos]
  rw [gaugeComponent_apply, norm_mul]
  calc ‖cexp (-(2 * π * I * η j * τ))‖ * ‖F τ j‖
      ≤ (Real.exp (2 * π * |(η j).im|) * Real.exp (2 * π * (η j).re * τ.im)) *
          (|A| * Real.exp (B * τ.im)) :=
        by grw [hexp, hAB τ h0 h1 hC, le_abs_self A]
    _ = |A| * Real.exp (2 * π * |(η j).im|) * Real.exp ((B + 2 * π * (η j).re) * τ.im) := by
      rw [add_mul, Real.exp_add]
      ring

/-- In the gauge of an exponent, every gauged component of a weak form is meromorphic at the
cusp. -/
theorem meromorphicAt_cuspFunction_gaugeComponent (hF : IsVectorWeakForm k ρ F)
    (hη : IsExponent ρ η) (j : ι) : MeromorphicAt (cuspFunction 1 (gaugeComponent η F j)) 0 := by
  obtain ⟨B, hB⟩ := hF.exists_isBigO_gaugeComponent hη j
  exact meromorphicAt_cuspFunction_of_isBigO_exp one_pos (hF.periodic_gaugeComponent hη j)
    (.of_forall fun τ ↦ mdifferentiable_exponentGauge (hF.mdifferentiable j) τ) hB

/-- **Expansion in a chosen exponent.** Sufficiently high in the upper half-plane,
`F_j(τ) = ∑ₙ a_F(n) exp (2πi (η_j + n) τ)`, where `a_F(n)` are the coefficients in the gauge
`η`. -/
theorem hasSum_gaugeCoeff (hF : IsVectorWeakForm k ρ F) (hη : IsExponent ρ η) (j : ι) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦ gaugeCoeff η F j n * cexp (2 * π * I * (η j + n) * (τ : ℂ))) (F τ j) := by
  filter_upwards [hasSum_laurentQExpansion one_pos (hF.periodic_gaugeComponent hη j)
    (hF.meromorphicAt_cuspFunction_gaugeComponent hη j)] with τ hτ
  have h := hτ.mul_left (cexp (2 * π * I * η j * τ))
  have hval : cexp (2 * π * I * η j * τ) * gaugeComponent η F j τ = F τ j := by
    simpa only [ofReal_one, div_one, gaugeComponent_def] using
      exp_mul_exponentGauge 1 (η j) (fun τ ↦ F τ j) τ
  rw [hval] at h
  convert h using 1
  funext n
  rw [gaugeCoeff_def, TauCeti.Periodic.qParam_zpow, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- A weak form all of whose coefficients in the gauge of an exponent vanish, at every integer
index, is zero on the whole upper half-plane. -/
theorem eq_zero_of_forall_gaugeCoeff_eq_zero (hF : IsVectorWeakForm k ρ F) (hη : IsExponent ρ η)
    (h : ∀ j (n : ℤ), gaugeCoeff η F j n = 0) : F = 0 := by
  ext τ j
  have hj : (fun τ ↦ F τ j) = fun _ ↦ 0 := by
    refine TauCeti.UpperHalfPlane.eq_of_eventuallyEq_atImInfty
      ((UpperHalfPlane.mdifferentiable_iff.mp (hF.mdifferentiable j)).analyticOnNhd
        isOpen_upperHalfPlaneSet) analyticOnNhd_const ?_
    filter_upwards [hF.hasSum_gaugeCoeff hη j] with τ hτ
    simp only [h, zero_mul] at hτ
    exact hτ.unique hasSum_zero
  exact congrFun hj τ

end IsVectorWeakForm

/-- The coefficient `a_F(n)` of the `j`-th component in the gauge of an exponent `η`, as a linear
functional on weak forms. -/
def gaugeCoeffLinearMap (k : ℤ) (ρ : SL(2, ℤ) →* GL ι ℂ) (η : ι → ℂ) (hη : IsExponent ρ η)
    (j : ι) (n : ℤ) : vectorWeakForms k ρ →ₗ[ℂ] ℂ where
  toFun F := gaugeCoeff η F j n
  map_add' F G := gaugeCoeff_add (F.property.meromorphicAt_cuspFunction_gaugeComponent hη j)
    (G.property.meromorphicAt_cuspFunction_gaugeComponent hη j) n
  map_smul' c F := gaugeCoeff_smul (F.property.meromorphicAt_cuspFunction_gaugeComponent hη j) c n

@[simp]
theorem gaugeCoeffLinearMap_apply {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    (hη : IsExponent ρ η) (j : ι) (n : ℤ) (F : vectorWeakForms k ρ) :
    gaugeCoeffLinearMap k ρ η hη j n F = gaugeCoeff η F j n := (rfl)

/-! ### The principal-part map and its kernel -/

/-- The inclusive principal-part map `P_η` on vector-valued weak forms, for an exponent `η`: in
each component, the scalar map `principalMap` on the gauged components of weak forms. -/
def gaugePrincipalMap (k : ℤ) (ρ : SL(2, ℤ) →* GL ι ℂ) (η : ι → ℂ) (hη : IsExponent ρ η) :
    vectorWeakForms k ρ →ₗ[ℂ] (ι → ℕ →₀ ℂ) :=
  LinearMap.pi fun j ↦
    principalMap 1 ((vectorWeakForms k ρ).map (gaugeComponentLinearMap η j)) (by
      rintro ⟨_, F, hF, rfl⟩
      exact hF.meromorphicAt_cuspFunction_gaugeComponent hη j) ∘ₗ
    (gaugeComponentLinearMap η j).submoduleMap (vectorWeakForms k ρ)

/-- `P_η` is the inclusive principal part `gaugePrincipalPart η` of the underlying function. -/
@[simp]
theorem coe_gaugePrincipalMap {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ} (hη : IsExponent ρ η) :
    ⇑(gaugePrincipalMap k ρ η hη) = fun F : vectorWeakForms k ρ ↦ gaugePrincipalPart η F := by
  funext F j
  ext n
  simp only [gaugePrincipalMap, LinearMap.pi_apply, LinearMap.comp_apply, principalMap_apply,
    LinearMap.submoduleMap_coe_apply, gaugeComponentLinearMap_apply, gaugePrincipalPart_apply,
    gaugeCoeff_def]

theorem gaugePrincipalMap_apply {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ} (hη : IsExponent ρ η)
    (F : vectorWeakForms k ρ) (j : ι) (n : ℕ) :
    gaugePrincipalMap k ρ η hη F j n = gaugeCoeff η F j (-n) := by
  rw [coe_gaugePrincipalMap, gaugePrincipalPart_apply]

/-- For an exponent `η` and integers `m j`, the degree-`n` part of the inclusive principal part in
the gauge `η + m` is the coefficient at the index `m j - n` in the gauge `η`. -/
theorem gaugePrincipalMap_add_intCast_apply {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    (hη : IsExponent ρ η) (m : ι → ℤ) (F : vectorWeakForms k ρ) (j : ι) (n : ℕ) :
    gaugePrincipalMap k ρ _ (hη.add_intCast m) F j n = gaugeCoeff η F j (m j - n) := by
  rw [gaugePrincipalMap_apply,
    gaugeCoeff_add_intCast (F.property.meromorphicAt_cuspFunction_gaugeComponent hη j) m,
    neg_add_eq_sub]

/-- The space `M^η_k(ρ)` of weak forms whose coefficients in the gauge `η` vanish in every
negative degree. -/
def gaugeHolomorphicForms (k : ℤ) (ρ : SL(2, ℤ) →* GL ι ℂ) (η : ι → ℂ) (hη : IsExponent ρ η) :
    Submodule ℂ (ℍ → ι → ℂ) where
  carrier := {F | IsVectorWeakForm k ρ F ∧ ∀ j, ∀ n < 0, gaugeCoeff η F j n = 0}
  zero_mem' := ⟨.zero, fun j n _ ↦ gaugeCoeff_zero η j n⟩
  add_mem' {F G} hF hG := ⟨hF.1.add hG.1, fun j n hn ↦ by
    rw [gaugeCoeff_add (hF.1.meromorphicAt_cuspFunction_gaugeComponent hη j)
      (hG.1.meromorphicAt_cuspFunction_gaugeComponent hη j), hF.2 j n hn, hG.2 j n hn, add_zero]⟩
  smul_mem' c F hF := ⟨hF.1.smul c, fun j n hn ↦ by
    rw [gaugeCoeff_smul (hF.1.meromorphicAt_cuspFunction_gaugeComponent hη j), hF.2 j n hn,
      mul_zero]⟩

@[simp]
theorem mem_gaugeHolomorphicForms_iff {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    (hη : IsExponent ρ η) {F : ℍ → ι → ℂ} :
    F ∈ gaugeHolomorphicForms k ρ η hη ↔
      IsVectorWeakForm k ρ F ∧ ∀ j, ∀ n < 0, gaugeCoeff η F j n = 0 := Iff.rfl

/-- **The kernel of `P_η` is `M^(η + 1)`**: a weak form has zero inclusive principal part in
the gauge `η` exactly when its coefficients in the gauge `η + 1` vanish in every negative
degree. -/
theorem ker_gaugePrincipalMap {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ} (hη : IsExponent ρ η) :
    LinearMap.ker (gaugePrincipalMap k ρ η hη) =
      (gaugeHolomorphicForms k ρ (η + 1) hη.add_one).comap (vectorWeakForms k ρ).subtype := by
  ext F
  have h1 : (η + fun i ↦ ((1 : ι → ℤ) i : ℂ)) = η + 1 := by
    funext
    simp
  have hshift (j : ι) (n : ℤ) : gaugeCoeff (η + 1) F j n = gaugeCoeff η F j (n + 1) := by
    rw [← h1, gaugeCoeff_add_intCast (F.property.meromorphicAt_cuspFunction_gaugeComponent hη j),
      Pi.one_apply]
  have hker : F ∈ LinearMap.ker (gaugePrincipalMap k ρ η hη) ↔
      ∀ j, ∀ n ≤ 0, gaugeCoeff η F j n = 0 := by
    simp only [gaugePrincipalMap, LinearMap.ker_pi, Submodule.mem_iInf, LinearMap.ker_comp,
      Submodule.mem_comap, mem_principalMap_ker_iff, LinearMap.submoduleMap_coe_apply,
      gaugeComponentLinearMap_apply, gaugeCoeff_def]
  rw [hker]
  simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_gaugeHolomorphicForms_iff, hshift]
  refine ⟨fun h ↦ ⟨F.property, fun j n hn ↦ h j _ (by omega)⟩, fun h j n hn ↦ ?_⟩
  simpa using h.2 j (n - 1) (by omega)

/-- **Analytic separation.** A weak form with zero inclusive principal part `P_η F` whose
coefficients in the gauge `η` vanish at every positive index is zero. -/
theorem eq_zero_of_gaugePrincipalMap_eq_zero_of_gaugeCoeff_eq_zero {k : ℤ}
    {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    (hη : IsExponent ρ η) {F : vectorWeakForms k ρ} (hP : gaugePrincipalMap k ρ η hη F = 0)
    (hpos : ∀ j (n : ℕ), 0 < n → gaugeCoeff η F j n = 0) : F = 0 := by
  have hnonpos (j : ι) (m : ℕ) : gaugeCoeff η F j (-m) = 0 := by
    rw [← gaugePrincipalMap_apply hη, hP]
    simp
  refine Subtype.ext (F.property.eq_zero_of_forall_gaugeCoeff_eq_zero hη fun j n ↦ ?_)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hnonpos j 0
    · exact hpos j m hm
  · exact hnonpos j m

/-! ### Weak forms with bounded poles -/

/-- The space `W_N` of weak forms whose principal part `P_η F` has pole order at most `N j` in
every component `j`: the preimage of `cutoffParts N` under `P_η`. -/
def boundedWeakForms (k : ℤ) (ρ : SL(2, ℤ) →* GL ι ℂ) (η : ι → ℂ) (hη : IsExponent ρ η)
    (N : ι → ℕ) : Submodule ℂ (vectorWeakForms k ρ) :=
  (cutoffParts N).comap (gaugePrincipalMap k ρ η hη)

/-- `W_N` is the preimage of `cutoffParts N` under the principal-part map `P_η`. -/
theorem boundedWeakForms_def (k : ℤ) (ρ : SL(2, ℤ) →* GL ι ℂ) (η : ι → ℂ) (hη : IsExponent ρ η)
    (N : ι → ℕ) :
    boundedWeakForms k ρ η hη N = (cutoffParts N).comap (gaugePrincipalMap k ρ η hη) :=
  (rfl)

/-- The principal part `P_η F` has pole order at most `N j` in every component `j` exactly when
`F` lies in `W_N`. -/
theorem gaugePrincipalMap_mem_cutoffParts_iff {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    {hη : IsExponent ρ η} {N : ι → ℕ} {F : vectorWeakForms k ρ} :
    gaugePrincipalMap k ρ η hη F ∈ cutoffParts N ↔ F ∈ boundedWeakForms k ρ η hη N := by
  rw [boundedWeakForms_def, Submodule.mem_comap]

/-- A weak form lies in `W_N` exactly when its coefficients in the gauge `η` vanish below `-N j`
in every component `j`. -/
@[simp]
theorem mem_boundedWeakForms_iff {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ} {η : ι → ℂ}
    {hη : IsExponent ρ η} {N : ι → ℕ} {F : vectorWeakForms k ρ} :
    F ∈ boundedWeakForms k ρ η hη N ↔ ∀ j (u : ℤ), u < -(N j : ℤ) → gaugeCoeff η F j u = 0 := by
  simp only [boundedWeakForms, Submodule.mem_comap, mem_cutoffParts_iff, gaugePrincipalMap_apply]
  refine ⟨fun h j u hu ↦ ?_, fun h j n hn ↦ h j _ (by omega)⟩
  have hu' : -((-u).toNat : ℤ) = u := by omega
  rw [← hu']
  exact h j (-u).toNat (by omega)

/-- The kernel `M^(η + 1)` of `P_η` lies in every `W_N`. -/
theorem ker_gaugePrincipalMap_le_boundedWeakForms {k : ℤ} {ρ : SL(2, ℤ) →* GL ι ℂ}
    {η : ι → ℂ} (hη : IsExponent ρ η) (N : ι → ℕ) :
    LinearMap.ker (gaugePrincipalMap k ρ η hη) ≤ boundedWeakForms k ρ η hη N :=
  LinearMap.ker_le_comap _

end TauCeti.PrincipalPartsOfVectorValuedModularForms
