/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial.Characteristic
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Whitney
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Chern, Chern character, Pontryagin and Euler forms

Let `P` be a smooth principal `G`-bundle over `B` with a connection form `A` and curvature `F`, and
let `ρ` be a representation of `G` by matrices. The curvature of the induced connection on the
associated vector bundle is `dρ(F)`. This file defines the classical characteristic forms on `B` as
Chern–Weil forms of the invariant polynomials of
`TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial.Characteristic`, normalized as follows.

* `TauCeti.PrincipalBundle.IsConnectionForm.chernForm`: for complex `ρ`, the `2k`-form
  `c_k`, the coefficient of `T ^ k` in `det (1 + T (i / 2π) dρ(F))`.
* `TauCeti.PrincipalBundle.IsConnectionForm.chernCharacterForm`: for complex `ρ`, the `2k`-form
  `ch_k = tr (((i / 2π) dρ(F)) ^ k) / k!`.
* `TauCeti.PrincipalBundle.IsConnectionForm.pontryaginForm`: for real `ρ`, the `4k`-form `p_k`, the
  coefficient of `T ^ (2 k)` in `det (1 + T dρ(F) / 2π)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.eulerForm`: for `ρ` with values in the special
  orthogonal matrices of size `2 k`, the `2k`-form `e = Pf(dρ(F) / 2π)`.

They are abbreviations of `TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm`, so its
properties apply to them directly: they are closed
(`TauCeti.PrincipalBundle.IsConnectionForm.isClosed_chernWeilForm`), natural under pullback,
invariant under gauge transformations, and their de Rham classes do not depend on the connection.
No comparison of these classes with topological characteristic classes is made here.

For unitary `ρ` the forms `c_k` and `ch_k` are real: they are the images under `ℝ → ℂ` of the forms
`TauCeti.PrincipalBundle.IsConnectionForm.realChernForm` and
`TauCeti.PrincipalBundle.IsConnectionForm.realChernCharacterForm`.

**Relations.** `p_k` is `(-1) ^ k c_{2k}` of the complexified representation
(`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_ofReal_pontryaginForm`), and `e ∧ e = p_k` for a
representation of size `2 k` (`TauCeti.PrincipalBundle.IsConnectionForm.cast_wedge_eulerForm_self`).
For the line of a character `χ : G → U(1)`, the first Chern form is `-(1 / 2π) c_χ(A)`, where
`c_χ(A)` is the central curvature form of the weight of `χ`
(`TauCeti.PrincipalBundle.IsConnectionForm.realChernForm_one_eq_smul_curvaturePairing`).

**Whitney formulas.** Let `C` be a connection form on a principal `K`-bundle which is block-diagonal
with blocks `A` and `A'`, as in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Whitney`, and let `ρ` be a representation
of `K` which on `G × H` is the direct sum of `ρ₁` and `ρ₂`. Then
`c_k(C) = ∑_{i + j = k} c_i(A) ∧ c_j(A')`, `ch_k(C) = ch_k(A) + ch_k(A')`,
`p_k(C) = ∑_{i + j = k} p_i(A) ∧ p_j(A')` if `ρ₁` is orthogonal, and `e(C) = e(A) ∧ e(A')`. These
are identities of forms, not only of classes.

## References

* Johan L. Dupont, *Curvature and Characteristic Classes*, Theorem 7.3 and Theorem 7.17 (the
  Chern–Weil Chern and Pontryagin classes and their axioms).
-/

public section

noncomputable section

open Bundle Finset Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Real
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj)

-- Use the operator-norm matrix topology for the differential of a matrix representation.
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {β : EG →L[ℝ] EG →L[ℝ] EG}

/-! ### Definitions -/

/-- The **Chern form** `c_k` of a connection form `A` and a complex representation `ρ` of the
structure group: the Chern–Weil form of the coefficient of `T ^ k` in
`det (1 + T (i / 2π) dρ(X))`. -/
abbrev chernForm (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ρ : G →* Matrix n n ℂ) (k : ℕ) : SmoothForm IB B ℂ (2 * k) :=
  hA.chernWeilForm hβ (Lie.chernInvariantPolynomial ρ k)

/-- The **Chern character form** `ch_k` of a connection form `A` and a complex representation `ρ` of
the structure group: the Chern–Weil form of `tr (((i / 2π) dρ(X)) ^ k) / k!`. -/
abbrev chernCharacterForm (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℂ) (k : ℕ) : SmoothForm IB B ℂ (2 * k) :=
  hA.chernWeilForm hβ (Lie.chernCharacterInvariantPolynomial ρ k)

/-- The real part of the Chern form `c_k`. For a representation by unitary matrices it is the Chern
form itself (`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_ofReal_realChernForm`). -/
abbrev realChernForm (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ρ : G →* Matrix n n ℂ) (k : ℕ) : SmoothForm IB B ℝ (2 * k) :=
  hA.chernWeilForm hβ (Lie.realChernInvariantPolynomial ρ k)

/-- The real part of the Chern character form `ch_k`. For a representation by unitary matrices it is
the Chern character form itself
(`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_ofReal_realChernCharacterForm`). -/
abbrev realChernCharacterForm (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℂ) (k : ℕ) : SmoothForm IB B ℝ (2 * k) :=
  hA.chernWeilForm hβ (Lie.realChernCharacterInvariantPolynomial ρ k)

/-- The **Pontryagin form** `p_k`, of degree `4 k`, of a connection form `A` and a real
representation `ρ` of the structure group: the Chern–Weil form of the coefficient of `T ^ (2 k)` in
`det (1 + T dρ(X) / 2π)`. -/
abbrev pontryaginForm (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ρ : G →* Matrix n n ℝ) (k : ℕ) : SmoothForm IB B ℝ (2 * (2 * k)) :=
  hA.chernWeilForm hβ (Lie.pontryaginInvariantPolynomial ρ k)

/-- The **Euler form**, or Pfaffian form, of degree `2 k`, of a connection form `A` and a
representation `ρ` of the structure group by special orthogonal matrices of size `2 k`: the
Chern–Weil form of the Pfaffian of `dρ(X) / 2π`. -/
abbrev eulerForm {α : Type*} [Fintype α] [LinearOrder α]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ρ : G →* Matrix α α ℝ) (hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α ℝ)
    (h : Fintype.card α = 2 * k) : SmoothForm IB B ℝ (2 * k) :=
  hA.chernWeilForm hβ (Lie.eulerInvariantPolynomial ρ hρ h)

variable {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}

/-! ### Relations between the forms -/

/-- The Chern form `c₀` is the constant function `1`. -/
theorem chernForm_zero_val (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℂ) :
    (hA.chernForm hβ ρ 0).val = RoughForm.ofFunction IB fun _ ↦ 1 := by
  rw [chernWeilForm_zero_val, Lie.chernInvariantPolynomial_zero_apply]

/-- The real Chern form `c₀` is the constant function `1`. -/
theorem realChernForm_zero_val (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℂ) :
    (hA.realChernForm hβ ρ 0).val = RoughForm.ofFunction IB fun _ ↦ 1 := by
  rw [chernWeilForm_zero_val, Lie.realChernInvariantPolynomial_apply,
    Lie.chernInvariantPolynomial_zero_apply, Complex.one_re]

/-- The Chern character form `ch₀` is the constant function with value the size of the
representation. -/
theorem chernCharacterForm_zero_val (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℂ) :
    (hA.chernCharacterForm hβ ρ 0).val =
      RoughForm.ofFunction IB fun _ ↦ (Fintype.card n : ℂ) := by
  rw [chernWeilForm_zero_val, Lie.chernCharacterInvariantPolynomial_zero_apply]

/-- The real Chern character form `ch₀` is the constant function with value the size of the
representation. -/
theorem realChernCharacterForm_zero_val (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℂ) :
    (hA.realChernCharacterForm hβ ρ 0).val =
      RoughForm.ofFunction IB fun _ ↦ (Fintype.card n : ℝ) := by
  rw [chernWeilForm_zero_val, Lie.realChernCharacterInvariantPolynomial_apply,
    Lie.chernCharacterInvariantPolynomial_zero_apply, Complex.natCast_re]

/-- The Pontryagin form `p₀` is the constant function `1`. -/
theorem pontryaginForm_zero_val (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℝ) :
    (hA.pontryaginForm hβ ρ 0).val = RoughForm.ofFunction IB fun _ ↦ 1 :=
  -- The degree `2 * 0` of the Pontryagin polynomial reduces to `0`.
  (hA.chernWeilForm_zero_val (Lie.pontryaginInvariantPolynomial ρ 0)).trans
    (congrArg (fun c : ℝ ↦ RoughForm.ofFunction IB fun _ ↦ c)
      (Lie.pontryaginInvariantPolynomial_zero_apply ρ 0))

/-- The Chern forms vanish in degrees above the size of the representation. -/
theorem chernForm_eq_zero (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℂ)
    (hk : Fintype.card n < k) : hA.chernForm hβ ρ k = 0 := by
  rw [chernForm, Lie.chernInvariantPolynomial_eq_zero ρ hk, map_zero]

/-- The real Chern forms vanish in degrees above the size of the representation. -/
theorem realChernForm_eq_zero (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℂ)
    (hk : Fintype.card n < k) : hA.realChernForm hβ ρ k = 0 := by
  rw [realChernForm, Lie.realChernInvariantPolynomial_eq_zero ρ hk, map_zero]

/-- The Pontryagin form `p_k` vanishes when `2 k` exceeds the size of the representation. -/
theorem pontryaginForm_eq_zero (hA : IsConnectionForm A) (ρ : G →* Matrix n n ℝ)
    (hk : Fintype.card n < 2 * k) : hA.pontryaginForm hβ ρ k = 0 := by
  rw [pontryaginForm, Lie.pontryaginInvariantPolynomial_eq_zero ρ hk, map_zero]

/-- **The Chern forms of a unitary representation are real**: the real form, viewed as a
complex-valued one, is `c_k`. -/
theorem mapCoeff_ofReal_realChernForm (hA : IsConnectionForm A) {ρ : G →* Matrix n n ℂ}
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n ℂ) (k : ℕ) :
    SmoothForm.mapCoeff Complex.ofRealCLM (hA.realChernForm hβ ρ k) = hA.chernForm hβ ρ k := by
  rw [← chernWeilForm_invariantPolynomialMapCoeff,
    Lie.invariantPolynomialMapCoeff_ofReal_realChernInvariantPolynomial hρ]

/-- **The Chern character forms of a unitary representation are real**: the real form, viewed as a
complex-valued one, is `ch_k`. -/
theorem mapCoeff_ofReal_realChernCharacterForm (hA : IsConnectionForm A) {ρ : G →* Matrix n n ℂ}
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup n ℂ) (k : ℕ) :
    SmoothForm.mapCoeff Complex.ofRealCLM (hA.realChernCharacterForm hβ ρ k) =
      hA.chernCharacterForm hβ ρ k := by
  rw [← chernWeilForm_invariantPolynomialMapCoeff,
    Lie.invariantPolynomialMapCoeff_ofReal_realChernCharacterInvariantPolynomial hρ]

/-- **Pontryagin and Chern forms**: for a real representation `ρ` with complexification `ρ'`, the
Pontryagin form `p_k` of `ρ`, viewed as a complex-valued form, is `(-1) ^ k c_{2k}` of `ρ'`. -/
theorem mapCoeff_ofReal_pontryaginForm (hA : IsConnectionForm A) {ρ : G →* Matrix n n ℝ}
    (hρ : MDifferentiableAt IG 𝓘(ℝ, Matrix n n ℝ) ρ 1) {ρ' : G →* Matrix n n ℂ}
    (hρ' : ∀ g, ρ' g = (ρ g).map Complex.ofReal) (k : ℕ) :
    SmoothForm.mapCoeff Complex.ofRealCLM (hA.pontryaginForm hβ ρ k) =
      (-1 : ℝ) ^ k • hA.chernForm hβ ρ' (2 * k) := by
  rw [← chernWeilForm_invariantPolynomialMapCoeff,
    Lie.invariantPolynomialMapCoeff_ofReal_pontryaginInvariantPolynomial hρ hρ', map_smul]

/-- **The square of the Euler form** of a representation of size `2 k` is the Pontryagin form `p_k`,
with the degree `2 k + 2 k` of `e ∧ e` transported to `2 * (2 * k)`. -/
theorem cast_wedge_eulerForm_self {α : Type*} [Fintype α] [LinearOrder α]
    (hA : IsConnectionForm A) {ρ : G →* Matrix α α ℝ}
    (hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α ℝ) (h : Fintype.card α = 2 * k) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm IB B ℝ q) (two_mul (2 * k)).symm
        (SmoothForm.wedge (hA.eulerForm hβ ρ hρ h) (hA.eulerForm hβ ρ hρ h)) =
      hA.pontryaginForm hβ ρ k := by
  rw [pontryaginForm, ← Lie.cast_eulerInvariantPolynomial_mul_self (hρ := hρ) h, chernWeilForm_cast,
    chernWeilForm_invariantPolynomialMul]
  exact (LinearEquiv.cast_cast _ _ _).symm

/-! ### The first Chern form of a line -/

/-- **The first Chern form of a character.** Let `χ : G → U(1)` be a character and `ρ` the
representation by `1 × 1` matrices with entry `χ`. Then the first Chern form of `A` and `ρ` is
`-(1 / 2π)` times the central curvature form of the real weight `L_χ` of `χ`. In the convention
`θ ↦ exp(iθ)` the degree-one polynomial of the standard character of `U(1)` is thus
`a ↦ -a / 2π`. -/
theorem realChernForm_one_eq_smul_curvaturePairing [Unique n] (hA : IsConnectionForm A)
    {χ : G →ₜ* Circle} {ρ : G →* Matrix n n ℂ}
    (hρ : ∀ g, ρ g = Matrix.of fun _ _ ↦ (χ g : ℂ))
    (hL : ∀ (g : G) (X : EG), χ.groupLieAlgebraWeight IG
      (Lie.adjointContinuousLinearMap (I := IG) g X) = χ.groupLieAlgebraWeight IG X) :
    hA.realChernForm hβ ρ 1 = (-(1 / (2 * π))) • hA.curvaturePairing hβ hL := by
  have hχ : MDifferentiableAt IG (𝓡 1) χ 1 :=
    (Lie.contMDiff_of_continuous_monoidHom χ (map_continuous χ)).mdifferentiableAt (by simp)
  have := finrank_real_complex_fact'
  have hι : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    contMDiff_coe_sphere.mdifferentiableAt (n := 1) one_ne_zero
  let J : ℂ →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    (Matrix.uniqueLinearEquiv (R := ℝ) (m := n) (n := n) (A := ℂ)).symm.toLinearMap
  have hJ (z : ℂ) : J z = Matrix.of fun _ _ ↦ z := Matrix.uniqueLinearEquiv_symm_apply z
  have hρJ : (ρ : G → Matrix n n ℂ) = J ∘ ((fun z : Circle ↦ (z : ℂ)) ∘ χ) :=
    funext fun g ↦ (hρ g).trans (hJ (χ g)).symm
  -- The derivative of `ρ` at `X` has the entry `L_χ(X) i`.
  have hd (X : EG) : (mvfderiv IG ρ 1 X).trace = χ.groupLieAlgebraWeight IG X * Complex.I := by
    have h₁ : mvfderiv IG ((fun z : Circle ↦ (z : ℂ)) ∘ χ) 1 X =
        χ.groupLieAlgebraWeight IG X • Complex.I :=
      (MonoidHom.mvfderiv_comp_one_apply (φ := (χ : G →* Circle)) hι hχ X).trans
        ((mvfderiv_coe_circle_eq_smul_I _).trans
          (congrArg (· • Complex.I) (χ.groupLieAlgebraWeight_apply X).symm))
    rw [hρJ]
    refine (congrArg Matrix.trace ((J.mvfderiv_comp_apply ((map_one χ ▸ hι).comp 1 hχ) X).trans
      (congrArg J h₁))).trans ?_
    rw [hJ, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Matrix.of_apply,
      Complex.real_smul]
  have hc : -(1 / (2 * π)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [hA.curvaturePairing_eq_chernWeilForm hL
    ((-(1 / (2 * π)))⁻¹ • Lie.realChernInvariantPolynomial ρ 1) fun v ↦ ?_,
    map_smul, smul_inv_smul₀ hc]
  rw [Submodule.coe_smul, smul_apply, Lie.realChernInvariantPolynomial_apply,
    Lie.chernInvariantPolynomial_one_apply, hd, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hc]
  have h : Complex.I / (2 * π) * (χ.groupLieAlgebraWeight IG (v 0) * Complex.I) =
      ((-(1 / (2 * π)) * χ.groupLieAlgebraWeight IG (v 0) : ℝ) : ℂ) := by
    push_cast
    linear_combination (χ.groupLieAlgebraWeight IG (v 0) / (2 * π) : ℂ) * Complex.I_sq
  rw [h, Complex.ofReal_re]

/-! ### Whitney formulas -/

section Whitney

variable {H : Type*} {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH] [IH.Boundaryless] [FiniteDimensional ℝ EH]
  {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {β' : EH →L[ℝ] EH →L[ℝ] EH} {hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆}
  {K : Type*} {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R] [∀ b, MulAction Kᵐᵒᵖ (R b)] [PrincipalBundle K R]
  [LieGroup IK ∞ K] [ContMDiffFiberBundle ∞ K R IB IK] [IK.Boundaryless] [FiniteDimensional ℝ EK]
  {C : SmoothForm (IB.prod IK) (ManifoldTotalSpace K R) EK 1} {βK : EK →L[ℝ] EK →L[ℝ] EK}
  {hβK : ∀ a b : GroupLieAlgebra IK K, βK a b = ⁅a, b⁆}
  {φ : ContMDiffMonoidMorphism (IG.prod IH) IK ∞ (G × H) K} {Φ : ∀ b, FiberProd P Q b → R b}
  {hΦ : ContMDiff (IB.prod (IG.prod IH)) (IB.prod IK) ∞ (fiberwiseMap (F := G × H) (F' := K) Φ)}
  {m : Type*} [Fintype m] [DecidableEq m]

section Complex

variable {ρ : K →* Matrix (n ⊕ m) (n ⊕ m) ℂ} {ρ₁ : G →* Matrix n n ℂ} {ρ₂ : H →* Matrix m m ℂ}

/-- **The Whitney formula for Chern forms.** Let the connection form `C` be block-diagonal,
`Φ^* C = dφ ∘ (A, A')`, and let the representation `ρ` restrict along `φ` to the direct sum of `ρ₁`
and `ρ₂`. Then `c_k(C) = ∑_{i + j = k} c_i(A) ∧ c_j(A')`, with the degrees `2 i + 2 j` of the wedge
products transported to `2 k`. -/
theorem chernForm_eq_sum_wedgeWith (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (φ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (hρ : MDifferentiableAt IK 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt IG 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt IH 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) :
    hC.chernForm hβK ρ k = ∑ p : antidiagonal k,
      LinearEquiv.cast (R := ℝ) (M := fun d : ℕ ↦ SmoothForm IB B ℂ d)
        ((Nat.mul_add 2 _ _).symm.trans (congrArg (2 * ·) (mem_antidiagonal.1 p.property)))
        (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (hA.chernForm hβ ρ₁ p.val.1)
          (hA'.chernForm hβ' ρ₂ p.val.2)) :=
  hA.chernWeilForm_eq_sum_wedgeWith hA' hC hΦC (ContinuousLinearMap.mul ℝ ℂ) _ univ
    (fun p : antidiagonal k ↦ mem_antidiagonal.1 p.property)
    (fun p ↦ Lie.chernInvariantPolynomial ρ₁ p.val.1)
    (fun p ↦ Lie.chernInvariantPolynomial ρ₂ p.val.2) fun X ↦
      (Lie.chernInvariantPolynomial_apply_groupLieAlgebraMap
        (φ.mdifferentiableAt (by simp) 1) hρ hρ₁ hρ₂ hφρ k X).trans
          (sum_coe_sort (antidiagonal k) fun p ↦
            (Lie.chernInvariantPolynomial (I := IG) ρ₁ p.1).val (fun _ ↦ X.1) *
              (Lie.chernInvariantPolynomial (I := IH) ρ₂ p.2).val fun _ ↦ X.2).symm

/-- **The Whitney formula for the real Chern forms** of unitary representations:
`c_k(C) = ∑_{i + j = k} c_i(A) ∧ c_j(A')`, under the hypotheses of
`TauCeti.PrincipalBundle.IsConnectionForm.chernForm_eq_sum_wedgeWith`. -/
theorem realChernForm_eq_sum_wedge (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (φ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (hρ : MDifferentiableAt IK 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt IG 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt IH 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2))
    (hρ₁U : ∀ g, ρ₁ g ∈ Matrix.unitaryGroup n ℂ) (hρ₂U : ∀ g, ρ₂ g ∈ Matrix.unitaryGroup m ℂ)
    (k : ℕ) :
    hC.realChernForm hβK ρ k = ∑ p : antidiagonal k,
      LinearEquiv.cast (R := ℝ) (M := fun d : ℕ ↦ SmoothForm IB B ℝ d)
        ((Nat.mul_add 2 _ _).symm.trans (congrArg (2 * ·) (mem_antidiagonal.1 p.property)))
        (SmoothForm.wedge (hA.realChernForm hβ ρ₁ p.val.1) (hA'.realChernForm hβ' ρ₂ p.val.2)) := by
  simp only [SmoothForm.wedge_def]
  exact hA.chernWeilForm_eq_sum_wedgeWith hA' hC hΦC (ContinuousLinearMap.mul ℝ ℝ) _ univ
    (fun p : antidiagonal k ↦ mem_antidiagonal.1 p.property)
    (fun p ↦ Lie.realChernInvariantPolynomial ρ₁ p.val.1)
    (fun p ↦ Lie.realChernInvariantPolynomial ρ₂ p.val.2) fun X ↦
      (Lie.realChernInvariantPolynomial_apply_groupLieAlgebraMap
        (φ.mdifferentiableAt (by simp) 1) hρ hρ₁ hρ₂ hφρ hρ₁U hρ₂U k X).trans
          (sum_coe_sort (antidiagonal k) fun p ↦
            (Lie.realChernInvariantPolynomial (I := IG) ρ₁ p.1).val (fun _ ↦ X.1) *
              (Lie.realChernInvariantPolynomial (I := IH) ρ₂ p.2).val fun _ ↦ X.2).symm

/-- **Additivity of the Chern character forms**: `ch_k(C) = ch_k(A) + ch_k(A')`, under the
hypotheses of `TauCeti.PrincipalBundle.IsConnectionForm.chernForm_eq_sum_wedgeWith`. -/
theorem chernCharacterForm_eq_add (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (φ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (hρ : MDifferentiableAt IK 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt IG 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt IH 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) :
    hC.chernCharacterForm hβK ρ k =
      hA.chernCharacterForm hβ ρ₁ k + hA'.chernCharacterForm hβ' ρ₂ k :=
  hA.chernWeilForm_eq_add hA' hC hΦC _ _ _
    (Lie.chernCharacterInvariantPolynomial_apply_groupLieAlgebraMap
      (φ.mdifferentiableAt (by simp) 1) hρ hρ₁ hρ₂ hφρ k)

/-- **Additivity of the real Chern character forms**, under the hypotheses of
`TauCeti.PrincipalBundle.IsConnectionForm.chernForm_eq_sum_wedgeWith`. -/
theorem realChernCharacterForm_eq_add (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (φ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (hρ : MDifferentiableAt IK 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℂ) ρ 1)
    (hρ₁ : MDifferentiableAt IG 𝓘(ℝ, Matrix n n ℂ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt IH 𝓘(ℝ, Matrix m m ℂ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (k : ℕ) :
    hC.realChernCharacterForm hβK ρ k =
      hA.realChernCharacterForm hβ ρ₁ k + hA'.realChernCharacterForm hβ' ρ₂ k :=
  hA.chernWeilForm_eq_add hA' hC hΦC _ _ _
    (Lie.realChernCharacterInvariantPolynomial_apply_groupLieAlgebraMap
      (φ.mdifferentiableAt (by simp) 1) hρ hρ₁ hρ₂ hφρ k)

end Complex

/-- **The Whitney formula for Pontryagin forms.** Let the connection form `C` be block-diagonal,
`Φ^* C = dφ ∘ (A, A')`, and let the real representation `ρ` restrict along `φ` to the direct sum of
`ρ₁` and `ρ₂`, with `ρ₁` orthogonal. Then `p_k(C) = ∑_{i + j = k} p_i(A) ∧ p_j(A')`, with the
degrees of the wedge products transported to `2 * (2 * k)`. This is an identity of forms; the
integral Pontryagin classes satisfy it only up to two-torsion. -/
theorem pontryaginForm_eq_sum_wedge {ρ : K →* Matrix (n ⊕ m) (n ⊕ m) ℝ} {ρ₁ : G →* Matrix n n ℝ}
    {ρ₂ : H →* Matrix m m ℝ} (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (φ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (hρ : MDifferentiableAt IK 𝓘(ℝ, Matrix (n ⊕ m) (n ⊕ m) ℝ) ρ 1)
    (hρ₁ : MDifferentiableAt IG 𝓘(ℝ, Matrix n n ℝ) ρ₁ 1)
    (hρ₂ : MDifferentiableAt IH 𝓘(ℝ, Matrix m m ℝ) ρ₂ 1)
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2))
    (hρ₁O : ∀ g, ρ₁ g ∈ Matrix.orthogonalGroup n ℝ) (k : ℕ) :
    hC.pontryaginForm hβK ρ k = ∑ p : antidiagonal k,
      LinearEquiv.cast (R := ℝ) (M := fun d : ℕ ↦ SmoothForm IB B ℝ d)
        ((Nat.mul_add 2 _ _).symm.trans (congrArg (2 * ·)
          ((Nat.mul_add 2 _ _).symm.trans (congrArg (2 * ·) (mem_antidiagonal.1 p.property)))))
        (SmoothForm.wedge (hA.pontryaginForm hβ ρ₁ p.val.1)
          (hA'.pontryaginForm hβ' ρ₂ p.val.2)) := by
  simp only [SmoothForm.wedge_def]
  exact hA.chernWeilForm_eq_sum_wedgeWith hA' hC hΦC (ContinuousLinearMap.mul ℝ ℝ) _ univ
    (p := fun p : antidiagonal k ↦ 2 * p.val.1) (q := fun p ↦ 2 * p.val.2)
    (fun p ↦ (Nat.mul_add 2 _ _).symm.trans (congrArg (2 * ·) (mem_antidiagonal.1 p.property)))
    (fun p ↦ Lie.pontryaginInvariantPolynomial ρ₁ p.val.1)
    (fun p ↦ Lie.pontryaginInvariantPolynomial ρ₂ p.val.2) fun X ↦
      (Lie.pontryaginInvariantPolynomial_apply_groupLieAlgebraMap
        (φ.mdifferentiableAt (by simp) 1) hρ hρ₁ hρ₂ hφρ hρ₁O k X).trans
          (sum_coe_sort (antidiagonal k) fun p ↦
            (Lie.pontryaginInvariantPolynomial (I := IG) ρ₁ p.1).val (fun _ ↦ X.1) *
              (Lie.pontryaginInvariantPolynomial (I := IH) ρ₂ p.2).val fun _ ↦ X.2).symm

/-- **Multiplicativity of the Euler form.** Let the connection form `C` be block-diagonal,
`Φ^* C = dφ ∘ (A, A')`, and let the representation `ρ` restrict along `φ` to the direct sum of `ρ₁`
and `ρ₂`, with the indices of `ρ₁` listed before those of `ρ₂`. Then `e(C) = e(A) ∧ e(A')`, with the
degree `2 k₁ + 2 k₂` of the wedge product transported to `2 k`. -/
theorem eulerForm_eq_wedge {α₁ α₂ : Type*} [Fintype α₁] [LinearOrder α₁] [Fintype α₂]
    [LinearOrder α₂] {k₁ k₂ : ℕ} {ρ : K →* Matrix (α₁ ⊕ₗ α₂) (α₁ ⊕ₗ α₂) ℝ}
    {ρ₁ : G →* Matrix α₁ α₁ ℝ} {ρ₂ : H →* Matrix α₂ α₂ ℝ}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (hC : IsConnectionForm C)
    (hΦC : SmoothForm.mpullback _ hΦ C = SmoothForm.mapCoeff (F := EG × EH) (G := EK)
      (φ.toMonoidHom.groupLieAlgebraMap (IG.prod IH) IK) (FiberProd.prodForm A A'))
    (hρ : MDifferentiableAt IK 𝓘(ℝ, Matrix (α₁ ⊕ₗ α₂) (α₁ ⊕ₗ α₂) ℝ) ρ 1)
    (hρS : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup (α₁ ⊕ₗ α₂) ℝ)
    (hρ₁ : MDifferentiableAt IG 𝓘(ℝ, Matrix α₁ α₁ ℝ) ρ₁ 1)
    (hρ₁S : ∀ g, ρ₁ g ∈ Matrix.specialOrthogonalGroup α₁ ℝ)
    (hρ₂ : MDifferentiableAt IH 𝓘(ℝ, Matrix α₂ α₂ ℝ) ρ₂ 1)
    (hρ₂S : ∀ g, ρ₂ g ∈ Matrix.specialOrthogonalGroup α₂ ℝ)
    (hφρ : ∀ g, ρ (φ g) = (Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)).submatrix ofLex ofLex)
    (h : Fintype.card (α₁ ⊕ₗ α₂) = 2 * k) (h₁ : Fintype.card α₁ = 2 * k₁)
    (h₂ : Fintype.card α₂ = 2 * k₂) :
    hC.eulerForm hβK ρ hρS h =
      LinearEquiv.cast (R := ℝ) (M := fun d : ℕ ↦ SmoothForm IB B ℝ d)
        (by rw [← h₁, ← h₂, ← h, Fintype.card_lex, Fintype.card_sum])
        (SmoothForm.wedge (hA.eulerForm hβ ρ₁ hρ₁S h₁) (hA'.eulerForm hβ' ρ₂ hρ₂S h₂)) := by
  have hk : k₁ + k₂ = k := by
    rw [Fintype.card_lex, Fintype.card_sum] at h
    omega
  rw [SmoothForm.wedge_def]
  refine (hA.chernWeilForm_eq_sum_wedgeWith hA' hC hΦC (ContinuousLinearMap.mul ℝ ℝ) _
    (univ : Finset Unit) (fun _ ↦ hk) (fun _ ↦ Lie.eulerInvariantPolynomial ρ₁ hρ₁S h₁)
    (fun _ ↦ Lie.eulerInvariantPolynomial ρ₂ hρ₂S h₂) fun X ↦ ?_).trans (Fintype.sum_unique _)
  rw [Fintype.sum_unique]
  exact Lie.eulerInvariantPolynomial_apply_groupLieAlgebraMap
    (φ.mdifferentiableAt (by simp) 1) hρ hρS hρ₁ hρ₁S hρ₂ hρ₂S hφρ h h₁ h₂ X

end Whitney

end TauCeti.PrincipalBundle.IsConnectionForm
