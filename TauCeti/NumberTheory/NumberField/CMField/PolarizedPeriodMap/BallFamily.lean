/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.BallPeriod
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.AnalyticFamily
public import TauCeti.Analysis.Matrix.Hermitian.PositiveBall
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.NegReflection
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.PosDef
import TauCeti.NumberTheory.NumberField.CMType.PolarizedLattice

/-!
# The analytic family of theta tori over the positive ball

Let `E` be a CM field with CM type `Φ`, distinguished embedding `φ₀ ∈ Φ` and PEL data `D`
(`TauCeti.PELData`), whose element `ξ = D.xi` has `φ(ξ)` purely imaginary with positive imaginary
part for every `φ ∈ Φ`. Let `β` be the matrix of a frame `g` (`TauCeti.IsFrameFor`), so Hermitian,
and let `e : ℂⁿ ≃ ℂ × ℂᵐ` be linear coordinates. Suppose that `φ(β)` is positive definite for
`φ ≠ φ₀`, and that `φ₀(β)` is negative at the conjugates of the nonzero vectors of the hyperplane
`e⁻¹ (0 × ℂᵐ)`. For `b` in the positive ball of `φ₀(β)` (`Matrix.positiveBall`), with
`x_b = e.symm (1, b)`, `u_b = star x_b` and `a_b = x_b ⬝ᵥ φ₀(β) *ᵥ u_b`, which is nonzero, this
file builds a theta torus (`TauCeti.PolarizedPeriodMap.IsThetaTorus`) on `V = (E ⊗ ℝ)ⁿ`, in the
coordinates `Φ → n → ℂ`, for the pair `(g, J_b)`, where `J_b = -R` is the reflection of `φ₀(β)`
at the line of `u_b`, for `R` the reflection in `u_b` (`Matrix.unitaryGroupOf.reflection`), and
assembles these tori into an analytic family of theta tori over the positive ball.

* The period map `Q_b` is the period map `P_b` of the ball (`Matrix.ballPeriod`) for `φ₀(β)` in
  the coordinate `φ₀`, and the identity in the other coordinates. It carries the period structure
  of `J_b` to multiplication by `i`, as `P_b (i J_b z) = i P_b z`.
* The fixed form `L (w, v) = Σ_φ κ_φ L_φ (w_φ, v_φ)`, `κ_φ = 2π Im φ(ξ)` with `ξ = D.xi`, sums the
  fixed form of the ball (`Matrix.ballForm`) in the coordinate `φ₀` and `zᴴ φ(β) z'` in the
  others; it does not depend on `b`. The form of the torus is `B_b (u, v) = L (Q_b⁻¹ u, v)`, and
  the stored matrix is `-β`.
* The Riemann form `E (Q_b y, Q_b z)` of `B_b` on `Eⁿ` is the trace form `Tr_{E/ℚ} (ξ zᴴ (-β) y)`,
  because `L (w, Q_b w') - L (w', Q_b w)` is `Σ_φ κ_φ (w_φᴴ φ(β) w'_φ - w'_φᴴ φ(β) w_φ)`.
  Positivity of `Re B_b (u, u)` holds coordinatewise: at `φ₀` by the positivity of the fixed form
  of the ball, elsewhere as `φ(β)` is positive definite; it gives positivity of `E (i u, u)`.

The family over the positive ball (`TauCeti.PolarizedPeriodMap.positiveBallFamily`) is the
analytic family of theta tori (`TauCeti.PolarizedPeriodMap.AnalyticFamily`) with domain the
positive ball, assumed nonempty, whose member at a point `b` of the ball is the torus at `b`;
outside the ball its member is the torus at a chosen point of the ball. As `φ₀(β)` is negative
at the conjugates of the nonzero vectors of the hyperplane, the ball is convex
(`Matrix.convex_positiveBall`), hence connected. The matrix `-β` and the forms
`B_b (Q_b w, ·) = L (w, ·)` do not depend on `b`. As `P_b` is affine in `b`
(`Matrix.ballPeriod_eq_add`), `b ↦ Q_b w` is analytic, with derivative `Matrix.ballPeriodDeriv`
at `w_{φ₀}` in the coordinate `φ₀` and `0` in the others. In a direction `v ≠ 0` this derivative
is not complex linear for the period structure of `J_b`: at a `w` with `w_{φ₀} = u_b`, as
`J_b u_b = u_b`, this is `Matrix.eq_zero_of_ballPeriodDeriv_smul_eq_smul` for `c = i`.

## Main definitions

* `TauCeti.PolarizedPeriodMap.ballPeriodMap`, `TauCeti.PolarizedPeriodMap.ballPeriodMapEquiv`:
  the period map `Q_b` on `Φ → n → ℂ`, and as an `ℝ`-linear automorphism when `a_b ≠ 0`.
* `TauCeti.PolarizedPeriodMap.ballFixedForm`: the fixed form `L`.
* `TauCeti.PolarizedPeriodMap.ballTorusForm`: the form `B_b (u, v) = L (Q_b⁻¹ u, v)`.
* `TauCeti.PolarizedPeriodMap.ballTorus`: the polarized period map at `b`.
* `TauCeti.PolarizedPeriodMap.positiveBallFamily`: the analytic family of theta tori over the
  positive ball.

## Main results

* `TauCeti.PolarizedPeriodMap.isPeriodMap_ballPeriodMapEquiv`: `Q_b` is a period map for `J_b`.
* `TauCeti.PolarizedPeriodMap.riemannForm_ballTorusForm_ballPeriodMap_vecEmbedding`: for Hermitian
  `β`, the Riemann form of `B_b` on `Eⁿ` is the trace form of `-β`.
* `TauCeti.PolarizedPeriodMap.re_ballTorusForm_self_pos`: `Re B_b (u, u) > 0` for `u ≠ 0`, for
  Hermitian `β` with the signature conditions above and `b` in the positive ball.
* `TauCeti.PolarizedPeriodMap.hasPositiveRiemannForm_ballTorusForm`: `E (i u, u) > 0` for
  `u ≠ 0`, for Hermitian `β` with the signature conditions above and `b` in the positive ball.
* `TauCeti.PolarizedPeriodMap.isThetaTorus_ballTorus`: the torus at `b` is a theta torus.
* `TauCeti.PolarizedPeriodMap.hasFDerivAt_ballPeriodMap`,
  `TauCeti.PolarizedPeriodMap.analyticAt_ballPeriodMap`: `b ↦ Q_b w` is affine, hence analytic,
  with derivative `Matrix.ballPeriodDeriv` in the coordinate `φ₀`.
* `TauCeti.PolarizedPeriodMap.eq_zero_of_fderiv_ballPeriodMap_I_smul`: for Hermitian `φ₀(β)` and
  `a_b ≠ 0`, the derivative of `b ↦ Q_b w` in a direction `v ≠ 0` is not complex linear for the
  period structure of `J_b`.
* `TauCeti.PolarizedPeriodMap.exists_analyticFamily_positiveBall`: for a frame `g` for `β` with
  the signature conditions above and a nonempty positive ball, some analytic family of theta tori
  has as domain the positive ball, frame `g`, and on the ball the reflections `J_b` and the period
  maps `Q_b`.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_point_eq`: for a family over the positive ball
  of `H` whose matrix at `b` is `J_b = -R_b`, `R_b` the reflection in `star (e⁻¹ (1, b))`, with `H`
  nonpositive at the conjugates of the vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, every moduli point
  with the frame of the family and `H J` positive definite is a point of the family.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_point_eq_of_ne`: for `H = φ₀(β_Y)` and a CM type
  with a second embedding, every moduli point with the frame of the family is a point of it.

## References

* Compare `New.Variety.exists_analyticFamily_positiveBall` (`Lib/Shimura/Uniformisation/BallModel`,
  in the folder `grh` of https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren der mathematischen
  Wissenschaften 302, Springer, 2004, Chapter 2 (polarizations and Riemann forms).
* G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions*,
  Ann. of Math. (2) 78 (1963), 149–192.
* `TauCeti.PolarizedPeriodMap.AnalyticFamily.exists_point_eq` is adapted from
  `New.Variety.AnalyticFamily.exists_ballPoint_eq` in the folder `grh` of
  https://github.com/lsernau/grh-lean, file
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Uniformisation/BallModel.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC). There the matrix of the moduli point is taken to be
  the `β` of the family; here `H J` positive definite is assumed, as a frame determines its matrix
  only up to sign, and `exists_point_eq_of_ne` derives it from a second embedding of the CM type.
-/

public section

noncomputable section

open Complex Matrix NumberField
open scoped NumberField.AdeleRing ComplexOrder Real

namespace TauCeti.PolarizedPeriodMap

/-! ### The period map of the ball on `Φ → n → ℂ` -/

section PeriodMap

variable {E : Type*} [CommRing E] {Φ : CMType E} {φ₀ : Φ} {n m : Type*} [Fintype n]
  (H : Matrix n n ℂ) (e : (n → ℂ) ≃ₗ[ℂ] ℂ × (m → ℂ))

variable (φ₀) in
open scoped Classical in
/-- The **period map of the ball** at `b` on `Φ → n → ℂ` (for a CM field `E`, the space `(E ⊗ ℝ)ⁿ`
in the coordinates of `TauCeti.CMType.realTensorEquiv`): the period map `P_b` of the ball
(`Matrix.ballPeriod`) in the coordinate `φ₀`, and the identity in the other coordinates. -/
def ballPeriodMap (b : m → ℂ) : (Φ → n → ℂ) →ₗ[ℝ] Φ → n → ℂ :=
  LinearMap.piMap fun φ ↦ if φ = φ₀ then H.ballPeriod e b else LinearMap.id

variable {H e}

/-- In the coordinate `φ₀`, `Q_b` is the period map `P_b` of the ball. -/
@[simp]
theorem ballPeriodMap_apply_self (b : m → ℂ) (w : Φ → n → ℂ) :
    ballPeriodMap φ₀ H e b w φ₀ = H.ballPeriod e b (w φ₀) := by
  simp [ballPeriodMap]

/-- In a coordinate `φ ≠ φ₀`, `Q_b` is the identity. -/
@[simp]
theorem ballPeriodMap_apply_of_ne (b : m → ℂ) (w : Φ → n → ℂ) {φ : Φ} (hφ : φ ≠ φ₀) :
    ballPeriodMap φ₀ H e b w φ = w φ := by
  simp [ballPeriodMap, hφ]

variable (φ₀ H e) in
open scoped Classical in
/-- For `a_b = x_b ⬝ᵥ H *ᵥ star x_b ≠ 0`, the period map `Q_b` as an `ℝ`-linear automorphism of
`Φ → n → ℂ`: the automorphism `P_b` of the ball (`Matrix.ballPeriodEquiv`) in the coordinate `φ₀`,
and the identity in the other coordinates. -/
def ballPeriodMapEquiv {b : m → ℂ} (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) :
    (Φ → n → ℂ) ≃ₗ[ℝ] Φ → n → ℂ :=
  .piCongrRight fun φ ↦ if φ = φ₀ then H.ballPeriodEquiv e hb else .refl ℝ _

/-- The automorphism `ballPeriodMapEquiv` is the period map `Q_b`. -/
@[simp]
theorem coe_ballPeriodMapEquiv {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) :
    ⇑(ballPeriodMapEquiv φ₀ H e hb) = ballPeriodMap φ₀ H e b := by
  ext w φ : 2
  by_cases hφ : φ = φ₀
  · subst hφ
    simp [ballPeriodMapEquiv]
  · simp [ballPeriodMapEquiv, hφ]

/-- In the coordinate `φ₀`, `Q_b⁻¹` is the inverse of the automorphism `P_b` of the ball. -/
@[simp]
theorem ballPeriodMapEquiv_symm_apply_self {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) (u : Φ → n → ℂ) :
    (ballPeriodMapEquiv φ₀ H e hb).symm u φ₀ = (H.ballPeriodEquiv e hb).symm (u φ₀) := by
  simp [ballPeriodMapEquiv]

/-- In a coordinate `φ ≠ φ₀`, `Q_b⁻¹` is the identity. -/
@[simp]
theorem ballPeriodMapEquiv_symm_apply_of_ne {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) (u : Φ → n → ℂ) {φ : Φ}
    (hφ : φ ≠ φ₀) : (ballPeriodMapEquiv φ₀ H e hb).symm u φ = u φ := by
  simp [ballPeriodMapEquiv, hφ]

/-- **`Q_b` is a period map** for `J_b = -R`, the negative of the reflection `R` in
`u_b = star x_b` for a Hermitian `H` (`Matrix.unitaryGroupOf.reflection`): it carries the period
structure of `J_b` (`i J_b` at `φ₀`, `i` elsewhere) to multiplication by `i`. -/
theorem isPeriodMap_ballPeriodMapEquiv [DecidableEq n] (hH : H.IsHermitian) {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) :
    Φ.IsPeriodMap φ₀ (-((unitaryGroupOf.reflection hH (star (e.symm (1, b))) : GL n ℂ) :
      Matrix n n ℂ)) (ballPeriodMapEquiv φ₀ H e hb) := by
  refine ⟨fun w ↦ funext fun φ ↦ ?_⟩
  by_cases hφ : φ = φ₀
  · subst hφ
    rw [coe_ballPeriodMapEquiv, ballPeriodMap_apply_self, CMType.periodStructure_apply_self,
      Pi.smul_apply, ballPeriodMap_apply_self]
    exact H.ballPeriod_smul_neg_reflection_mulVec e hH hb (by simp) _
  · simp [hφ]

/-- **`Q_b` is affine in `b`**: `Q_b w = Q_0 w + Pi.single φ₀ (D b)`, for the derivative
`D = Matrix.ballPeriodDeriv H e (w φ₀)` of the period map of the ball at `w_{φ₀}`
(`Matrix.ballPeriod_eq_add`). -/
theorem ballPeriodMap_eq_add [DecidableEq Φ] (b : m → ℂ) (w : Φ → n → ℂ) :
    ballPeriodMap φ₀ H e b w =
      ballPeriodMap φ₀ H e 0 w + Pi.single φ₀ (H.ballPeriodDeriv e (w φ₀) b) := by
  ext1 φ
  rcases eq_or_ne φ φ₀ with rfl | hφ
  · simp [H.ballPeriod_eq_add e b]
  · simp [hφ]

/-- **The derivative of the periods**: `b ↦ Q_b w` has at every point the derivative
`Matrix.ballPeriodDeriv H e (w φ₀)` of the period map of the ball in the coordinate `φ₀`, and `0`
in the other coordinates. -/
theorem hasFDerivAt_ballPeriodMap [DecidableEq Φ] (w : Φ → n → ℂ) (b : m → ℂ) :
    HasFDerivAt (fun b ↦ ballPeriodMap φ₀ H e b w)
      ((ContinuousLinearMap.single ℂ (fun _ : Φ ↦ n → ℂ) φ₀).comp (H.ballPeriodDeriv e (w φ₀)))
      b := by
  rw [funext (ballPeriodMap_eq_add · w)]
  simpa using ((ContinuousLinearMap.single ℂ (fun _ : Φ ↦ n → ℂ) φ₀).comp
    (H.ballPeriodDeriv e (w φ₀))).hasFDerivAt.const_add (ballPeriodMap φ₀ H e 0 w) (x := b)

/-- The periods `b ↦ Q_b w` are analytic. -/
theorem analyticAt_ballPeriodMap [Fintype Φ] [Fintype m] (w : Φ → n → ℂ) (b : m → ℂ) :
    AnalyticAt ℂ (fun b ↦ ballPeriodMap φ₀ H e b w) b := by
  classical
  rw [funext (ballPeriodMap_eq_add · w)]
  refine analyticAt_const.add ?_
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.single ℂ (fun _ : Φ ↦ n → ℂ) φ₀).analyticAt _).comp
      ((H.ballPeriodDeriv e (w φ₀)).analyticAt b)

/-- **The derivative of the periods is not complex linear in a direction `v ≠ 0`.** Let `H` be
Hermitian with `a_b ≠ 0`, and `𝒥` the period structure of `J_b = -R` (`i J_b` in the coordinate
`φ₀`, `i` in the others). If the derivative at `b` of `b' ↦ Q_{b'} w` in the direction `v` takes
at `𝒥 w` the value `i` times its value at `w`, for every `w`, then `v = 0`. -/
theorem eq_zero_of_fderiv_ballPeriodMap_I_smul [DecidableEq n] (hH : H.IsHermitian)
    {b : m → ℂ} (hb : e.symm (1, b) ⬝ᵥ H *ᵥ star (e.symm (1, b)) ≠ 0) {v : m → ℂ}
    (h : ∀ w : Φ → n → ℂ, fderiv ℂ (fun b' ↦ ballPeriodMap φ₀ H e b' (Φ.periodStructure φ₀
      (-((unitaryGroupOf.reflection hH (star (e.symm (1, b))) : GL n ℂ) : Matrix n n ℂ)) w)) b v =
        I • fderiv ℂ (fun b' ↦ ballPeriodMap φ₀ H e b' w) b v) :
    v = 0 := by
  classical
  -- At a `w` with `w_{φ₀} = u_b`, as `J_b u_b = u_b`, the coordinate `φ₀` of `h` is the
  -- hypothesis of `Matrix.eq_zero_of_ballPeriodDeriv_smul_eq_smul` for `c = i`.
  have h' := congrFun (h fun _ ↦ star (e.symm (1, b))) φ₀
  rw [(hasFDerivAt_ballPeriodMap _ b).fderiv, (hasFDerivAt_ballPeriodMap _ b).fderiv] at h'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, Pi.smul_apply,
    Pi.single_eq_same, CMType.periodStructure_apply_self, neg_mulVec,
    unitaryGroupOf.reflection_mulVec_self hH _ (by rwa [star_star]), neg_neg] at h'
  exact H.eq_zero_of_ballPeriodDeriv_smul_eq_smul e (by norm_num [Complex.ext_iff]) h'

end PeriodMap

/-! ### The fixed form -/

section FixedForm

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} [Fintype Φ] {φ₀ : Φ}
  {n m : Type*} [Fintype n] (D : PELData E Φ φ₀ n) (β : Matrix n n E)
  (e : (n → ℂ) ≃ₗ[ℂ] ℂ × (m → ℂ))

open scoped Classical in
/-- The **fixed form** `L` on `Φ → n → ℂ`, real linear in `w` and complex linear in `v`:
`L (w, v) = Σ_φ κ_φ L_φ (w_φ, v_φ)` with `κ_φ = 2π Im φ(ξ)` for the element `ξ = D.xi` of the PEL
data, where `L_{φ₀}` is the fixed form of the ball for `φ₀(β)` (`Matrix.ballForm`) and
`L_φ (z, z') = zᴴ φ(β) z'` for `φ ≠ φ₀`. -/
def ballFixedForm : (Φ → n → ℂ) →ₗ[ℝ] (Φ → n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ φ : Φ, (2 * π * ((φ : E →+* ℂ) D.xi).im) • LinearMap.compl₁₂
    (if φ = φ₀ then (β.map φ₀).ballForm e else
      ((dotProductBilin ℂ ℂ).compl₂ (β.map φ).mulVecLin).restrictScalars ℝ ∘ₗ
        (starL' ℝ : (n → ℂ) ≃L[ℝ] n → ℂ).toLinearMap)
    (LinearMap.proj φ) (LinearMap.proj φ)

open scoped Classical in
/-- The defining formula of the fixed form: `L (w, v) = Σ_φ κ_φ L_φ (w_φ, v_φ)` with
`L_{φ₀} = Matrix.ballForm` for `φ₀(β)` and `L_φ (z, z') = zᴴ φ(β) z'` for `φ ≠ φ₀`. -/
theorem ballFixedForm_apply (w v : Φ → n → ℂ) :
    ballFixedForm D β e w v =
      ∑ φ : Φ, ((2 * π * ((φ : E →+* ℂ) D.xi).im : ℝ) : ℂ) * if φ = φ₀ then
        (β.map φ₀).ballForm e (w φ₀) (v φ₀) else star (w φ) ⬝ᵥ β.map φ *ᵥ v φ := by
  simp only [ballFixedForm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    LinearMap.proj_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  split_ifs with hφ
  · subst hφ
    rfl
  · simp

open scoped Classical in
/-- The fixed form on a period: `L (w, Q_b w') = Σ_φ κ_φ G_φ` with
`G_{φ₀} = L_{φ₀} (w_{φ₀}, P_b w'_{φ₀})` and `G_φ = w_φᴴ φ(β) w'_φ` for `φ ≠ φ₀`. -/
theorem ballFixedForm_ballPeriodMap (b : m → ℂ) (w w' : Φ → n → ℂ) :
    ballFixedForm D β e w (ballPeriodMap φ₀ (β.map φ₀) e b w') =
      ∑ φ : Φ, ((2 * π * ((φ : E →+* ℂ) D.xi).im : ℝ) : ℂ) * if φ = φ₀ then
        (β.map φ₀).ballForm e (w φ₀) ((β.map φ₀).ballPeriod e b (w' φ₀))
      else star (w φ) ⬝ᵥ β.map φ *ᵥ w' φ := by
  rw [ballFixedForm_apply]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  split_ifs with hφ
  · rw [ballPeriodMap_apply_self]
  · rw [ballPeriodMap_apply_of_ne _ _ hφ]

/-- **The swap identity**:
`L (w, Q_b w') - L (w', Q_b w) = Σ_φ κ_φ (w_φᴴ φ(β) w'_φ - w'_φᴴ φ(β) w_φ)`. -/
theorem ballFixedForm_ballPeriodMap_sub_swap (b : m → ℂ) (w w' : Φ → n → ℂ) :
    ballFixedForm D β e w (ballPeriodMap φ₀ (β.map φ₀) e b w') -
        ballFixedForm D β e w' (ballPeriodMap φ₀ (β.map φ₀) e b w) =
      ∑ φ : Φ, ((2 * π * ((φ : E →+* ℂ) D.xi).im : ℝ) : ℂ) *
        (star (w φ) ⬝ᵥ β.map φ *ᵥ w' φ - star (w' φ) ⬝ᵥ β.map φ *ᵥ w φ) := by
  rw [ballFixedForm_ballPeriodMap, ballFixedForm_ballPeriodMap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  split_ifs with hφ
  · subst hφ
    rw [← mul_sub, ballForm_ballPeriod_sub_swap]
  · rw [mul_sub]

/-- **Multiplication by `c ∈ E` is adjoint to multiplication by `conj c`** for the fixed form on
periods: `L (c w, Q_b w') = L (w, Q_b (conj c w'))`, where `c` acts on `(E ⊗ ℝ)ⁿ` as the scalar
matrix `c`. -/
theorem ballFixedForm_matrixAction_scalar_ballPeriodMap [DecidableEq n] (b : m → ℂ) (c : E)
    (w w' : Φ → n → ℂ) :
    ballFixedForm D β e (Φ.matrixAction (scalar n c) w) (ballPeriodMap φ₀ (β.map φ₀) e b w') =
      ballFixedForm D β e w
        (ballPeriodMap φ₀ (β.map φ₀) e b (Φ.matrixAction (scalar n (star c)) w')) := by
  rw [ballFixedForm_ballPeriodMap, ballFixedForm_ballPeriodMap]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hc : (φ : E →+* ℂ) (star c) = star ((φ : E →+* ℂ) c) :=
    IsCMField.complexEmbedding_complexConj E φ c
  split_ifs with hφ
  · subst hφ
    simp only [CMType.matrixAction_scalar_apply, hc, ballForm_smul_ballPeriod]
  · simp only [CMType.matrixAction_scalar_apply, hc, star_smul, mulVec_smul, dotProduct_smul,
      smul_dotProduct]

variable {D β e}

variable (D) in
/-- The form `B_b (u, v) = L (Q_b⁻¹ u, v)` for `a_b ≠ 0`, real linear in `u` and complex linear in
`v`. For `b` in the positive ball, under the frame and signature hypotheses of
`TauCeti.PolarizedPeriodMap.ballTorus`, it is the form of that theta torus at `b`. -/
def ballTorusForm {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (1, b)) ≠ 0) :
    (Φ → n → ℂ) →L[ℝ] (Φ → n → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.toContinuousLinearMap.toLinearMap.restrictScalars ℝ ∘ₗ ballFixedForm D β e) ∘ₗ
      (ballPeriodMapEquiv φ₀ (β.map φ₀) e hb).symm.toLinearMap

/-- The defining formula of `B_b`: `B_b (u, v) = L (Q_b⁻¹ u, v)`. -/
theorem ballTorusForm_apply {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (1, b)) ≠ 0) (u v : Φ → n → ℂ) :
    ballTorusForm D hb u v =
      ballFixedForm D β e ((ballPeriodMapEquiv φ₀ (β.map φ₀) e hb).symm u) v := by
  simp [ballTorusForm]

/-- `B_b (Q_b w, ·) = L (w, ·)`: through the period map, the form `B_b` is the fixed form, which
does not depend on `b`. -/
@[simp]
theorem ballTorusForm_ballPeriodMap {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (1, b)) ≠ 0) (w : Φ → n → ℂ) :
    ballTorusForm D hb (ballPeriodMap φ₀ (β.map φ₀) e b w) =
      LinearMap.toContinuousLinearMap (ballFixedForm D β e w) :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [ballTorusForm_apply, ← coe_ballPeriodMapEquiv hb, LinearEquiv.symm_apply_apply,
      LinearMap.coe_toContinuousLinearMap']

/-- `B_b (Q_b w, v) = L (w, v)`: the form `B_b` through the period map, applied to a vector `v`
(`TauCeti.PolarizedPeriodMap.ballTorusForm_ballPeriodMap`). -/
theorem ballTorusForm_ballPeriodMap_apply {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (1, b)) ≠ 0) (w v : Φ → n → ℂ) :
    ballTorusForm D hb (ballPeriodMap φ₀ (β.map φ₀) e b w) v = ballFixedForm D β e w v := by
  rw [ballTorusForm_ballPeriodMap, LinearMap.coe_toContinuousLinearMap']

/-- For Hermitian `β`, the real part of `B_b` is symmetric. -/
theorem re_ballTorusForm_comm (hβ : β.IsHermitian) {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (1, b)) ≠ 0) (u v : Φ → n → ℂ) :
    (ballTorusForm D hb u v).re = (ballTorusForm D hb v u).re := by
  obtain ⟨w, rfl⟩ := (ballPeriodMapEquiv φ₀ (β.map φ₀) e hb).surjective u
  obtain ⟨w', rfl⟩ := (ballPeriodMapEquiv φ₀ (β.map φ₀) e hb).surjective v
  rw [← sub_eq_zero, ← sub_re]
  simp only [coe_ballPeriodMapEquiv, ballTorusForm_ballPeriodMap_apply]
  rw [ballFixedForm_ballPeriodMap_sub_swap, re_sum]
  refine Finset.sum_eq_zero fun φ _ ↦ ?_
  have hφ := hβ.map (φ : E →+* ℂ) (IsCMField.complexEmbedding_complexConj E φ)
  rw [← hφ.star_dotProduct_mulVec_comm (w φ) (w' φ)]
  simp

/-- **The Riemann form of `B_b` on `Eⁿ`** is the trace form of `-β`:
`E (Q_b y, Q_b z) = Tr_{E/ℚ} (ξ zᴴ (-β) y)` for Hermitian `β` and `ξ = D.xi`, where
`E (u, v) = Im (B_b (v, u) - B_b (u, v)) / 2π` (`ContinuousLinearMap.riemannForm`). -/
theorem riemannForm_ballTorusForm_ballPeriodMap_vecEmbedding (hβ : β.IsHermitian) {b : m → ℂ}
    (hb : e.symm (1, b) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (1, b)) ≠ 0) (y z : n → E) :
    (ballTorusForm D hb).riemannForm (ballPeriodMap φ₀ (β.map φ₀) e b (Φ.vecEmbedding y))
        (ballPeriodMap φ₀ (β.map φ₀) e b (Φ.vecEmbedding z)) =
      Algebra.trace ℚ E (D.xi * (star z ⬝ᵥ (-β) *ᵥ y)) := by
  -- the trace form as a sum over `Φ`
  have htr : (Algebra.trace ℚ E (D.xi * (star z ⬝ᵥ (-β) *ᵥ y)) : ℝ) =
      ∑ φ : Φ, -(2 * ((φ : E →+* ℂ) D.xi *
        (star (Φ.vecEmbedding z φ) ⬝ᵥ β.map φ *ᵥ Φ.vecEmbedding y φ)).re) := by
    rw [neg_mulVec, dotProduct_neg, mul_neg, map_neg, Rat.cast_neg, ← eq_ratCast (algebraMap ℚ ℝ),
      CMType.algebraMap_trace_mul_star_dotProduct_mulVec Φ
        (fun φ a ↦ IsCMField.complexEmbedding_complexConj E φ a), finsum_eq_sum_of_fintype,
      Finset.sum_neg_distrib]
  rw [ContinuousLinearMap.riemannForm_apply]
  simp only [ballTorusForm_ballPeriodMap_apply]
  rw [ballFixedForm_ballPeriodMap_sub_swap, im_sum, Finset.sum_div, htr]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have hξ : (φ : E →+* ℂ) D.xi = ((φ : E →+* ℂ) D.xi).im * I :=
    Complex.ext (by simp [D.re_xi φ]) (by simp)
  have hφ := hβ.map (φ : E →+* ℂ) (IsCMField.complexEmbedding_complexConj E φ)
  rw [← hφ.star_dotProduct_mulVec_comm (Φ.vecEmbedding z φ), hξ]
  simp only [sub_im, im_ofReal_mul, star_def, conj_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  field_simp
  ring

/-- **Positivity of `B_b` on the diagonal**: `0 < Re B_b (u, u)` for `u ≠ 0`, for Hermitian `β`
with `φ(β)` positive definite for `φ ≠ φ₀`, `φ₀(β)` negative at the conjugates of the nonzero
vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, and `b` in the positive ball of `φ₀(β)`. -/
theorem re_ballTorusForm_self_pos
    (hpos : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
    (hneg : ∀ d : m → ℂ, d ≠ 0 →
      RCLike.re (e.symm (0, d) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (0, d))) < 0)
    (hβ : β.IsHermitian) {b : m → ℂ} (hb : b ∈ (β.map φ₀).positiveBall e) {u : Φ → n → ℂ}
    (hu : u ≠ 0) :
    0 < (ballTorusForm D (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb) u u).re := by
  obtain ⟨w, rfl⟩ := (ballPeriodMapEquiv φ₀ (β.map φ₀) e
    (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb)).surjective u
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ, w φ ≠ 0 :=
    (Function.ne_iff (f₂ := (0 : Φ → n → ℂ))).mp fun hw ↦ hu (by simp [hw])
  have hκ (φ : Φ) : 0 < 2 * π * ((φ : E →+* ℂ) D.xi).im := by
    have := D.im_xi_pos φ
    positivity
  have hH := hβ.map (φ₀ : E →+* ℂ) (IsCMField.complexEmbedding_complexConj E φ₀)
  have h₀ {z : n → ℂ} (hz : z ≠ 0) :
      0 < ((β.map φ₀).ballForm e z ((β.map φ₀).ballPeriod e b z)).re := by
    simpa using hH.re_ballForm_ballPeriod_self_pos e hb hneg hz
  have h₁ {φ : Φ} (hφ : φ ≠ φ₀) {z : n → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ β.map φ *ᵥ z).re :=
    (Complex.pos_iff.mp ((hpos φ hφ).dotProduct_mulVec_pos hz)).1
  -- the terms of the sum over `Φ` are nonnegative, and positive at `φ₁`
  simp only [coe_ballPeriodMapEquiv, ballTorusForm_ballPeriodMap_apply,
    ballFixedForm_ballPeriodMap, re_sum]
  refine Finset.sum_pos' (fun φ _ ↦ ?_) ⟨φ₁, Finset.mem_univ _, ?_⟩
  · rw [re_ofReal_mul]
    refine mul_nonneg (hκ φ).le ?_
    split_ifs with hφ
    · rcases eq_or_ne (w φ₀) 0 with h | h
      · simp [h]
      · exact (h₀ h).le
    · rcases eq_or_ne (w φ) 0 with h | h
      · simp [h]
      · exact (h₁ hφ h).le
  · rw [re_ofReal_mul]
    refine mul_pos (hκ φ₁) ?_
    split_ifs with hφ
    · exact h₀ (hφ ▸ hφ₁)
    · exact h₁ hφ hφ₁

/-- **Positivity of the Riemann form of `B_b`**: `E (i u, u) > 0` for `u ≠ 0`, for Hermitian `β`
with `φ(β)` positive definite for `φ ≠ φ₀`, `φ₀(β)` negative at the conjugates of the nonzero
vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, and `b` in the positive ball of `φ₀(β)`. -/
theorem hasPositiveRiemannForm_ballTorusForm
    (hpos : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
    (hneg : ∀ d : m → ℂ, d ≠ 0 →
      RCLike.re (e.symm (0, d) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (0, d))) < 0)
    (hβ : β.IsHermitian) {b : m → ℂ} (hb : b ∈ (β.map φ₀).positiveBall e) :
    (ballTorusForm D
      (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb)).HasPositiveRiemannForm :=
  ContinuousLinearMap.hasPositiveRiemannForm_of_re_self_pos fun _ ↦
    re_ballTorusForm_self_pos hpos hneg hβ hb

end FixedForm

/-! ### The theta torus at a point of the positive ball -/

section Torus

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} [Fintype Φ] {φ₀ : Φ}
  {n m : Type*} [Fintype n] [DecidableEq n] (D : PELData E Φ φ₀ n) {β : Matrix n n E}
  {e : (n → ℂ) ≃ₗ[ℂ] ℂ × (m → ℂ)} {g : GL n 𝔸ᶠ[E]} (hβ : IsFrameFor E β g)
  (hpos : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
  (hneg : ∀ d : m → ℂ, d ≠ 0 →
    RCLike.re (e.symm (0, d) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (0, d))) < 0)
  {b : m → ℂ} (hb : b ∈ (β.map φ₀).positiveBall e)

/-- **The theta torus at a point `b` of the positive ball** of `φ₀(β)`, for a frame `g` for `β`:
the polarized period map for `(g, J_b)`, `J_b = -R` the negative of the reflection `R` of
`φ₀(β)` in `u_b = star x_b`, with stored matrix `-β`, period map `Q_b`
(`TauCeti.PolarizedPeriodMap.ballPeriodMapEquiv`) and form `B_b (u, v) = L (Q_b⁻¹ u, v)`
(`TauCeti.PolarizedPeriodMap.ballTorusForm`). Here `φ(β)` is positive definite for `φ ≠ φ₀` and
`φ₀(β)` is negative at the conjugates of the nonzero vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`. -/
def ballTorus : PolarizedPeriodMap D g (-((unitaryGroupOf.reflection
    (hβ.isHermitian.map (φ₀ : E →+* ℂ) (IsCMField.complexEmbedding_complexConj E φ₀))
    (star (e.symm (1, b))) : GL n ℂ) : Matrix n n ℂ)) (Φ → n → ℂ) where
  formMatrix := -β
  isFrameFor := hβ.neg
  periodMap :=
    ballPeriodMapEquiv φ₀ (β.map φ₀) e (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb)
  isPeriodMap := isPeriodMap_ballPeriodMapEquiv _ _
  form := ballTorusForm D (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb)
  re_form_comm := re_ballTorusForm_comm hβ.isHermitian _
  hasPositiveRiemannForm := hasPositiveRiemannForm_ballTorusForm hpos hneg hβ.isHermitian hb
  riemannForm_periodMap_vecEmbedding y z := by
    rw [coe_ballPeriodMapEquiv]
    exact riemannForm_ballTorusForm_ballPeriodMap_vecEmbedding hβ.isHermitian _ y z

/-- The stored matrix of the torus at `b` is `-β`. -/
@[simp]
theorem formMatrix_ballTorus : (ballTorus D hβ hpos hneg hb).formMatrix = -β :=
  (rfl)

/-- The period map of the torus at `b` is the automorphism `Q_b`
(`TauCeti.PolarizedPeriodMap.ballPeriodMapEquiv`), whose value is given by
`TauCeti.PolarizedPeriodMap.coe_ballPeriodMapEquiv`. -/
@[simp]
theorem periodMap_ballTorus : (ballTorus D hβ hpos hneg hb).periodMap =
    ballPeriodMapEquiv φ₀ (β.map φ₀) e (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb) :=
  (rfl)

/-- The form of the torus at `b` is `B_b`. -/
@[simp]
theorem form_ballTorus :
    (ballTorus D hβ hpos hneg hb).form =
      ballTorusForm D (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb) :=
  (rfl)

/-- **The torus at `b` is a theta torus**: `J_b = -R` is a negative reflection, and
multiplication by `c ∈ 𝓞_E` is adjoint to multiplication by `conj c` for `B_b`. -/
theorem isThetaTorus_ballTorus : (ballTorus D hβ hpos hneg hb).IsThetaTorus where
  isNegReflection := unitaryGroupOf.isNegReflection_neg_val_reflection _
    (by rw [star_star]; exact dotProduct_mulVec_ne_zero_of_mem_positiveBall hb)
  form_scalarAction c u z := by
    obtain ⟨w, rfl⟩ := (ballTorus D hβ hpos hneg hb).periodMap.surjective u
    obtain ⟨w', rfl⟩ := (ballTorus D hβ hpos hneg hb).periodMap.surjective z
    rw [scalarAction_periodMap, scalarAction_periodMap]
    simp only [periodMap_ballTorus, coe_ballPeriodMapEquiv, form_ballTorus,
      ballTorusForm_ballPeriodMap_apply]
    exact ballFixedForm_matrixAction_scalar_ballPeriodMap D β e b _ w w'

end Torus

/-! ### The analytic family over the positive ball -/

section Family

open Filter Topology

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} [Fintype Φ] {φ₀ : Φ}
  {n m : Type*} [Fintype n] [DecidableEq n] (D : PELData E Φ φ₀ n) {β : Matrix n n E}
  {e : (n → ℂ) ≃ₗ[ℂ] ℂ × (m → ℂ)} {g : GL n 𝔸ᶠ[E]} (hβ : IsFrameFor E β g)
  (hpos : ∀ φ : Φ, φ ≠ φ₀ → (β.map (φ : E →+* ℂ)).PosDef)
  (hneg : ∀ d : m → ℂ, d ≠ 0 →
    RCLike.re (e.symm (0, d) ⬝ᵥ β.map φ₀ *ᵥ star (e.symm (0, d))) < 0)
  (hne : ((β.map φ₀).positiveBall e).Nonempty)

/-- Near a point `b` of the positive ball, the period map of the theta torus at the point of the
ball over `b'` (`b'` itself on the ball, `Function.extend_val_apply`) is `Q_{b'}`. -/
private theorem periodMap_ballTorus_extend_eventuallyEq {b : m → ℂ}
    (hb : b ∈ (β.map φ₀).positiveBall e) (w : Φ → n → ℂ) :
    (fun b' ↦ (ballTorus D hβ hpos hneg
      (Function.extend Subtype.val id (fun _ ↦ ⟨_, hne.some_mem⟩) b').prop).periodMap w) =ᶠ[𝓝 b]
      fun b' ↦ ballPeriodMap φ₀ (β.map φ₀) e b' w := by
  filter_upwards [(isOpen_positiveBall _ e).mem_nhds hb] with b' hb'
  simp only [periodMap_ballTorus, coe_ballPeriodMapEquiv, Function.extend_val_apply hb', id_eq]

variable [Fintype m]

/-- **The analytic family over the positive ball** of `φ₀(β)`, for a frame `g` for `β` with
`φ(β)` positive definite for `φ ≠ φ₀` and `φ₀(β)` negative at the conjugates of the nonzero
vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, when the ball is nonempty; it is then convex
(`Matrix.convex_positiveBall`), hence connected. Its domain is the positive ball and its frame is
`g`. Its member at a point `b` of the ball is the theta torus
`TauCeti.PolarizedPeriodMap.ballTorus` at `b`, with reflection `J_b = -R` of `φ₀(β)` at the line
of `u_b`, period map `Q_b` and form `B_b`; its member at any other `b` is the torus at a chosen
point of the ball (`Function.extend` of the identity of the ball along its inclusion). -/
def positiveBallFamily : AnalyticFamily D (m → ℂ) (Φ → n → ℂ) where
  domain := (β.map φ₀).positiveBall e
  isOpen_domain := isOpen_positiveBall _ e
  isConnected_domain := (convex_positiveBall fun d ↦ (eq_or_ne d 0).elim
    (fun h ↦ by simp [h, Prod.mk_zero_zero]) fun h ↦ (hneg d h).le).isConnected hne
  frame := g
  reflection b := -((unitaryGroupOf.reflection
    (hβ.isHermitian.map (φ₀ : E →+* ℂ) (IsCMField.complexEmbedding_complexConj E φ₀))
    (star (e.symm (1, (Function.extend Subtype.val id (fun _ ↦ ⟨_, hne.some_mem⟩) b :
      (β.map φ₀).positiveBall e)))) : GL n ℂ) : Matrix n n ℂ)
  torus b :=
    ballTorus D hβ hpos hneg (Function.extend Subtype.val id (fun _ ↦ ⟨_, hne.some_mem⟩) b).prop
  isThetaTorus b := isThetaTorus_ballTorus D hβ hpos hneg _
  analyticAt_periodMap b hb w :=
    (analyticAt_ballPeriodMap w b).congr
      (periodMap_ballTorus_extend_eventuallyEq D hβ hpos hneg hne hb w).symm
  eq_zero_of_fderiv_I_smul b hb v h := by
    have hQ (w : Φ → n → ℂ) :=
      (periodMap_ballTorus_extend_eventuallyEq D hβ hpos hneg hne hb w).fderiv_eq (𝕜 := ℂ)
    have hP := (ballTorus D hβ hpos hneg
      (Function.extend Subtype.val id (fun _ ↦ ⟨_, hne.some_mem⟩) b).prop).isPeriodMap
    refine eq_zero_of_fderiv_ballPeriodMap_I_smul (Φ := Φ) (φ₀ := φ₀)
      (hβ.isHermitian.map (φ₀ : E →+* ℂ) (IsCMField.complexEmbedding_complexConj E φ₀))
      (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb) fun w ↦ ?_
    -- through the period map of the torus at `b`, multiplication by `i` is its period structure
    have h' := h ((ballTorus D hβ hpos hneg
      (Function.extend Subtype.val id (fun _ ↦ ⟨_, hne.some_mem⟩) b).prop).periodMap w)
    simp only [← hP.map_periodStructure, LinearEquiv.symm_apply_apply, hQ] at h'
    simpa only [Function.extend_val_apply hb, id_eq] using h'
  formMatrix_eq _ _ := by simp only [formMatrix_ballTorus]
  form_periodMap_eq b b' w := by
    simp only [form_ballTorus, periodMap_ballTorus, coe_ballPeriodMapEquiv,
      ballTorusForm_ballPeriodMap]
  re_form_self_pos b _ hu :=
    re_ballTorusForm_self_pos hpos hneg hβ.isHermitian
      (Function.extend Subtype.val id (fun _ ↦ ⟨_, hne.some_mem⟩) b).prop hu

/-- The domain of the family over the positive ball is the positive ball of `φ₀(β)`. -/
@[simp]
theorem positiveBallFamily_domain :
    (positiveBallFamily D hβ hpos hneg hne).domain = (β.map φ₀).positiveBall e :=
  (rfl)

/-- The frame of the family over the positive ball is `g`. -/
@[simp]
theorem positiveBallFamily_frame : (positiveBallFamily D hβ hpos hneg hne).frame = g :=
  (rfl)

/-- The matrix `β_Y` of the family over the positive ball is `β`. -/
@[simp]
theorem positiveBallFamily_betaY : (positiveBallFamily D hβ hpos hneg hne).betaY = β := by
  rw [AnalyticFamily.betaY_eq _ 0]
  simp only [positiveBallFamily, formMatrix_ballTorus, neg_neg]

/-- On the positive ball, the matrix of the member at `b` is the reflection `J_b = -R` of `φ₀(β)`
at the line of `u_b = star x_b`. -/
theorem positiveBallFamily_reflection_of_mem {b : m → ℂ} (hb : b ∈ (β.map φ₀).positiveBall e) :
    (positiveBallFamily D hβ hpos hneg hne).reflection b = -((unitaryGroupOf.reflection
      (hβ.isHermitian.map (φ₀ : E →+* ℂ) (IsCMField.complexEmbedding_complexConj E φ₀))
      (star (e.symm (1, b))) : GL n ℂ) : Matrix n n ℂ) := by
  simp only [positiveBallFamily, Function.extend_val_apply hb, id_eq]

/-- On the positive ball, the period map of the member at `b` is the automorphism `Q_b`
(`TauCeti.PolarizedPeriodMap.ballPeriodMapEquiv`), so its inverse is `Q_b⁻¹`. -/
@[simp]
theorem positiveBallFamily_torus_periodMap_of_mem {b : m → ℂ}
    (hb : b ∈ (β.map φ₀).positiveBall e) :
    ((positiveBallFamily D hβ hpos hneg hne).torus b).periodMap =
      ballPeriodMapEquiv φ₀ (β.map φ₀) e (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb) := by
  simp only [positiveBallFamily, periodMap_ballTorus, Function.extend_val_apply hb, id_eq]

/-- On the positive ball, the form of the member at `b` is `B_b (u, v) = L (Q_b⁻¹ u, v)`
(`TauCeti.PolarizedPeriodMap.ballTorusForm`). -/
@[simp]
theorem positiveBallFamily_torus_form_of_mem {b : m → ℂ} (hb : b ∈ (β.map φ₀).positiveBall e) :
    ((positiveBallFamily D hβ hpos hneg hne).torus b).form =
      ballTorusForm D (dotProduct_mulVec_ne_zero_of_mem_positiveBall hb) := by
  simp only [positiveBallFamily, form_ballTorus, Function.extend_val_apply hb, id_eq]

include hpos hneg hne in
/-- **An analytic family of theta tori over the positive ball.** Let `g` be a frame for `β` with
`φ(β)` positive definite for `φ ≠ φ₀`, as for a signed frame `(g, J)` for `β`
(`TauCeti.IsSignedFrame`, whose condition on `φ₀(β) J` is not needed here), let `φ₀(β)` be
negative at the conjugates of the nonzero vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, and let the
positive ball of `φ₀(β)` be nonempty; it is then convex (`Matrix.convex_positiveBall`), hence
connected. Then some analytic family of theta tori has as domain this ball, frame `g` and matrix
`β_Y = β`, and at every `b` of the ball the reflection `J_b = -R` of `φ₀(β)` at the line of `u_b`
and the period map `Q_b`. -/
theorem exists_analyticFamily_positiveBall :
    ∃ f : AnalyticFamily D (m → ℂ) (Φ → n → ℂ), f.domain = (β.map φ₀).positiveBall e ∧
      f.frame = g ∧ f.betaY = β ∧ ∀ b ∈ (β.map φ₀).positiveBall e,
        f.reflection b = -((unitaryGroupOf.reflection
          (hβ.isHermitian.map (φ₀ : E →+* ℂ) (IsCMField.complexEmbedding_complexConj E φ₀))
          (star (e.symm (1, b))) : GL n ℂ) : Matrix n n ℂ) ∧
        ⇑(f.torus b).periodMap = ballPeriodMap φ₀ (β.map φ₀) e b :=
  ⟨positiveBallFamily D hβ hpos hneg hne, rfl, rfl, positiveBallFamily_betaY D hβ hpos hneg hne,
    fun _ hb ↦ ⟨positiveBallFamily_reflection_of_mem D hβ hpos hneg hne hb,
      by rw [positiveBallFamily_torus_periodMap_of_mem D hβ hpos hneg hne hb,
        coe_ballPeriodMapEquiv]⟩⟩

end Family

/-! ### Moduli points of a ball family -/

section Points

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

namespace AnalyticFamily

variable {D : PELData E Φ φ₀ n} {m V : Type*} [Fintype m] [NormedAddCommGroup V]
  [NormedSpace ℂ V]

open Matrix

variable (f : AnalyticFamily D (m → ℂ) V) {e : (n → ℂ) ≃ₗ[ℂ] ℂ × (m → ℂ)} {ι : Type*}

open scoped ComplexOrder in
/-- **Every moduli point with the frame of a ball family and `H J` positive definite is a point of
the family.** Let `f` be an analytic family with parameters in `ℂᵐ` whose domain contains the
positive ball of a Hermitian `H` for coordinates `e`, with `H` nonpositive at the conjugates of the
vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, and whose matrix at `b` in the ball is `J_b = -R_b` for
the reflection `R_b` in `star (e⁻¹ (1, b))`. Then a moduli point `a` with the frame of `f` and
`H J_a` positive definite is the point of `f` for the marked vectors `p` at some parameter `(b, ζ)`
with `b` in the domain. For `H = φ₀(β_Y)` and a CM type with a second embedding the positivity of
`H J_a` is automatic: see `exists_point_eq_of_ne`. -/
theorem exists_point_eq {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hneg : ∀ d : m → ℂ, RCLike.re (e.symm (0, d) ⬝ᵥ H *ᵥ star (e.symm (0, d))) ≤ 0)
    (hU : H.positiveBall e ⊆ f.domain)
    (hℓ : ∀ b ∈ H.positiveBall e, f.reflection b =
      -((unitaryGroupOf.reflection hH (star (e.symm (1, b))) : GL n ℂ) : Matrix n n ℂ))
    (p : ι → Φ → n → ℂ) (a : ModuliPoint Φ φ₀ n ι) (ha : a.frame = f.frame)
    (hJ : (H * a.reflection).PosDef) :
    ∃ q ∈ f.domain ×ˢ Set.univ, f.point p q = a := by
  obtain ⟨u, hu, hJu⟩ := a.isNegReflection.exists_eq_neg_val_reflection hH hJ
  -- the line of `star u` is `e⁻¹ (1, b)` for some `b` in the ball
  obtain ⟨b, hb, c, hc, hbc⟩ := exists_mem_positiveBall_symm_eq_smul hneg (x := star u)
    (by simpa using (Complex.pos_iff.mp hu).1)
  refine ⟨(b, fun i ↦ (f.torus b).periodMap (a.markedPoint i - p i)), ⟨hU hb, trivial⟩, ?_⟩
  ext1
  · rw [point_frame, ha]
  · rw [point_reflection, hℓ b hb, hJu, hbc, star_smul, star_star,
      unitaryGroupOf.reflection_smul hH u (star_ne_zero.2 hc)]
  · funext i
    simp

/-- **Every moduli point with the frame of a ball family is a point of the family**, for a CM type
with an embedding `φ₁ ≠ φ₀`. Let the domain of `f` contain the positive ball of `H = φ₀(β_Y)`, let
`H` be nonpositive at the conjugates of the vectors of the hyperplane `e⁻¹ (0 × ℂᵐ)`, and let the
matrix at `b` in the ball be `J_b = -R_b` for the reflection `R_b` in `star (e⁻¹ (1, b))`. A frame
determines its matrix up to sign, and positivity at `φ₁` fixes the sign, so `exists_point_eq`
applies to every moduli point with the frame of `f`. -/
theorem exists_point_eq_of_ne {φ₁ : Φ} (hφ₁ : φ₁ ≠ φ₀)
    (hneg : ∀ d : m → ℂ,
      RCLike.re (e.symm (0, d) ⬝ᵥ f.betaY.map φ₀ *ᵥ star (e.symm (0, d))) ≤ 0)
    (hU : (f.betaY.map φ₀).positiveBall e ⊆ f.domain)
    (hℓ : ∀ b ∈ (f.betaY.map φ₀).positiveBall e, f.reflection b =
      -((unitaryGroupOf.reflection (f.isFrameFor_betaY.isHermitian.map (φ₀ : E →+* ℂ)
        (IsCMField.complexEmbedding_complexConj E φ₀)) (star (e.symm (1, b))) : GL n ℂ) :
          Matrix n n ℂ))
    (p : ι → Φ → n → ℂ) (a : ModuliPoint Φ φ₀ n ι) (ha : a.frame = f.frame) :
    ∃ q ∈ f.domain ×ˢ Set.univ, f.point p q = a := by
  obtain ⟨β, hβ, hβ₀, hβφ⟩ := isSignedFrame_iff.1 a.isSignedFrame
  have hY := (f.torus 0).posDef_map_neg_formMatrix hφ₁
  rw [← f.betaY_eq] at hY
  -- `β` and `β_Y` have the same frame and are both positive definite at `φ₁`
  obtain rfl : β = f.betaY := f.isFrameFor_betaY.eq_of_posDef (ha ▸ hβ) (φ := φ₁) (J := 1)
    (by rwa [Matrix.mul_one]) (by simpa using hβφ φ₁ hφ₁)
  exact f.exists_point_eq _ hneg hU hℓ p a ha hβ₀

end AnalyticFamily

end Points

end TauCeti.PolarizedPeriodMap
