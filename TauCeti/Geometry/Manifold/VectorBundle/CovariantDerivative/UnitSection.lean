/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# The connection adapted to a unit section of a Hermitian bundle

Let `V` be a real vector bundle with fibre inner products and a field `J` of skew-adjoint
complex structures, so that `V` is a Hermitian vector bundle with multiplication by `i` given by
`J`, let `∇` be a connection on `V` and let `u` be a section of unit vectors. The derivative
`∇_v u` has a component along the complex line `ℂ u = ℝ u ⊕ ℝ J u`. For a metric connection the
component along `u` vanishes, and the component along `J u` is the real one-form

`θ(v) = ⟪J u, ∇_v u⟫`

(`CovariantDerivative.phaseForm`), the phase of `∇u` along the line. When `J` is the multiplication
by `i` of complex fibres, it is the imaginary part `Im ⟪u, ∇_v u⟫` of the Hermitian pairing
(`CovariantDerivative.phaseForm_apply_eq_im_inner`). Twisting `∇` by `-θ ⊗ J` gives the
**connection adapted to `u`**

`∇'_v σ = ∇_v σ - θ(v) J σ`

(`CovariantDerivative.unitSectionConnection`), for which `∇'_v u` is orthogonal to the whole line
`ℂ u`. On a complex bundle this is `∇' = ∇ - i θ`: the connection is changed by an imaginary
scalar one-form, the only freedom among the Hermitian connections compatible with a Clifford
multiplication on an irreducible module. The construction has the following properties.

* **The phase vanishes.** The phase form of `u` for `∇'` vanishes wherever `‖J u‖ = 1`
  (`CovariantDerivative.phaseForm_unitSectionConnection`), so `∇'_v u ⊥ J u`
  (`CovariantDerivative.inner_unitSectionConnection_apply_self_apply_eq_zero`); for a metric `∇`
  and `u` of constant length `1` near `x`, also `∇'_v u ⊥ u`
  (`CovariantDerivative.inner_unitSectionConnection_apply_self_eq_zero`). On complex fibres, with
  `J` the multiplication by `i`, a metric `∇` for which the phase form of such a `u` vanishes at `x`
  has `∇_v u` Hermitian orthogonal to `u` there
  (`CovariantDerivative.IsMetricCompatible.inner_complex_apply_self_eq_zero`). Twisting by a scalar
  one-form `φ ⊗ J` adds `‖J u‖² φ` to the phase form
  (`CovariantDerivative.phaseForm_addOneForm_smulRightOneForm`), so the phase form of `u` for
  `∇' + φ ⊗ J` is `φ`
  (`CovariantDerivative.phaseForm_addOneForm_smulRightOneForm_unitSectionConnection`).
* **Rescaling.** Multiplying `u` by a function `g` multiplies its phase form by `g²`, where `J` is
  skew-adjoint (`CovariantDerivative.phaseForm_smul`), since `∇ (g u) - g ∇u` is a multiple of `u`.
  In particular the phase form of the normalization `u / |u|` is that of `u` divided by `|u|²`
  (`CovariantDerivative.phaseForm_inv_norm_smul`), so the connection adapted to `u / |u|` differs
  from `∇` by at most `|∇u| / |u|`
  (`CovariantDerivative.norm_sub_unitSectionConnection_inv_norm_smul_apply_le`).
* **Independence of `∇`.** Twisting `∇` by any scalar one-form `φ ⊗ J` before adapting it to `u`
  does not change the result
  (`CovariantDerivative.unitSectionConnection_addOneForm_smulRightOneForm`). So all connections
  differing by imaginary scalar one-forms have the same adapted connection, and a connection is
  adapted to `u` exactly when its own phase form vanishes
  (`CovariantDerivative.unitSectionConnection_eq_self_iff`). In particular `∇'` is the unique twist
  `∇ + φ ⊗ J` making `∇u` orthogonal to `J u`
  (`CovariantDerivative.addOneForm_smulRightOneForm_apply_eq_unitSectionConnection_apply`).
  Where the phase form of `∇` itself vanishes, `∇ + φ ⊗ J` is `∇' + φ ⊗ J` (`CovariantDerivative.`
  `addOneForm_smulRightOneForm_apply_eq_unitSectionConnection_add_of_phaseForm_eq_zero`).
* **Adapted metric connections.** If a metric `∇` is adapted to `u` at `x`, then `∇u = (∇P) u`
  there for the projection `P` onto `ℂ u`, so `‖∇u‖ ≤ ‖∇P‖`
  (`CovariantDerivative.IsMetricCompatible.norm_le_norm_hom_of_phaseForm_eq_zero`).
* **Structure.** `∇'` is metric when `∇` is
  (`CovariantDerivative.IsMetricCompatible.unitSectionConnection`), Clifford compatible when `∇`
  is and `J` commutes with Clifford multiplication
  (`CovariantDerivative.IsCliffordCompatibleAt.unitSectionConnection`), it commutes with `J`
  wherever `∇` does (`CovariantDerivative.unitSectionConnection_apply_comm`), and it is smooth for
  smooth data (`CovariantDerivative.contMDiffCovariantDerivative_unitSectionConnection`).
* **Dirac operator and curvature.** Its Dirac operator is `D' σ = D σ - c(θ♯) J σ`
  (`CovariantDerivative.diracOperator_unitSectionConnection`), and, when `J` is parallel for `∇`,
  its curvature is `R' = R - dθ ⊗ J`
  (`CovariantDerivative.curvatureOperator_unitSectionConnection`).

In Taubes's analysis of the Seiberg–Witten equations on a symplectic four-manifold, `u = u₀` is a
unit section spanning the trivial summand `ℂ` of `W⁺ = ℂ ⊕ K⁻¹` (the canonical spinor), the
`-2i`-eigenline of the Clifford action of the symplectic form, and `∇` is the spin connection
`∇_A` of any unitary connection `A` on the determinant line. Since `∇_{A + a} = ∇_A + a / 2`,
the adapted connection is the spin connection `∇_{A₀}` of Taubes's canonical connection
`A₀ = A - 2 i θ`, characterized by `⟪u₀, ∇_{A₀} u₀⟫ = 0`, and it does not depend on the choice of
`A`. Its Dirac operator on `u₀` is `D_{A₀} u₀ = D_A u₀ - c(θ♯) J u₀`.

## Main definitions

* `CovariantDerivative.phaseForm`: the phase form `θ(v) = ⟪J u, ∇_v u⟫`.
* `CovariantDerivative.unitSectionConnection`: the adapted connection `∇ - θ ⊗ J`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c).
-/

public section

open Bundle FiberBundle Filter TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  (cov : _root_.CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x) (u : Π x : M, V x)

/-! ### The phase form and the adapted connection -/

/-- The **phase form** `θ(v) = ⟪J u, ∇_v u⟫` of a section `u` for a connection `∇` and a field
`J` of endomorphisms: the component of `∇u` along `J u`. For a complex structure `J` and a unit
section `u` it is the phase of `∇u` along the complex line `ℂ u`. -/
def phaseForm (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (innerSL ℝ (J x (u x))).comp (cov u x)

@[simp]
theorem phaseForm_apply (x : M) (v : TangentSpace I x) :
    cov.phaseForm J u x v = inner ℝ (J x (u x)) (cov u x v) := by
  simp [phaseForm]

/-- **The phase form is the imaginary part of the Hermitian pairing.** If the fibres are also
complex inner product spaces for the same norm and `J` is the multiplication by `i`, then
`θ(v) = ⟪i u, ∇_v u⟫ = Im ⟪u, ∇_v u⟫`. -/
theorem phaseForm_apply_eq_im_inner [∀ x, InnerProductSpace ℂ (V x)]
    (hJ : ∀ x ψ, J x ψ = Complex.I • ψ) (x : M) (v : TangentSpace I x) :
    cov.phaseForm J u x v = (inner ℂ (u x) (cov u x v)).im := by
  rw [phaseForm_apply, hJ, im_inner_eq_real_inner_I_smul]

/-- **The phase form of a rescaled section.** If `J` is skew-adjoint at `x`, multiplying `u` by a
function `g` differentiable at `x` multiplies the phase form there by `g x ^ 2`. -/
theorem phaseForm_smul {g : M → ℝ} {x : M}
    (hJ : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b)) (hg : MDiffAt g x)
    (hu : MDiffAt (T% u) x) :
    cov.phaseForm J (g • u) x = g x ^ 2 • cov.phaseForm J u x := by
  -- The derivative of `g` contributes a multiple of `u`, which is orthogonal to `J u`.
  have hJu : inner ℝ (J x (u x)) (u x) = 0 := TauCeti.inner_apply_self_eq_zero_of_skew hJ (u x)
  ext v
  rw [phaseForm_apply, cov.isCovariantDerivativeOnUniv.leibniz hu hg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
    inner_smul_right]
  rw [Pi.smul_apply', map_smul, real_inner_smul_left, real_inner_smul_left, hJu, phaseForm_apply]
  ring

/-- **The phase form of a normalized section.** If `J` is skew-adjoint at `x` and `u` is
differentiable at `x` with `u x ≠ 0`, the phase form of the unit section `u / |u|` at `x` is that
of `u` divided by `|u x|²`. -/
theorem phaseForm_inv_norm_smul [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I 1 F V] {x : M}
    (hJ : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b)) (hu : MDiffAt (T% u) x)
    (hx : u x ≠ 0) :
    cov.phaseForm J (fun y ↦ ‖u y‖⁻¹ • u y) x = ‖u x‖⁻¹ ^ 2 • cov.phaseForm J u x := by
  have hsq : MDiffAt (fun y ↦ inner ℝ (u y) (u y)) x := hu.inner_bundle hu
  have hne : inner ℝ (u x) (u x) ≠ (0 : ℝ) := inner_self_ne_zero.2 hx
  have hd : DifferentiableAt ℝ (fun t : ℝ ↦ (√t)⁻¹) (inner ℝ (u x) (u x)) :=
    (Real.hasDerivAt_sqrt hne).differentiableAt.inv
      (Real.sqrt_ne_zero'.2 (real_inner_self_pos.2 hx))
  refine phaseForm_smul cov J u hJ (g := fun y ↦ ‖u y‖⁻¹) ?_ hu
  simpa only [Function.comp_def, ← norm_eq_sqrt_real_inner] using
    hd.mdifferentiableAt.comp x hsq

/-- The **connection adapted to a section** `u`: the twist `∇'_v σ = ∇_v σ - θ(v) J σ` of `∇` by
the phase form `θ` of `u` (`CovariantDerivative.phaseForm`). Wherever `‖J u‖ = 1`,
`∇'_v u` is orthogonal to `J u`
(`CovariantDerivative.inner_unitSectionConnection_apply_self_apply_eq_zero`). For a metric
connection `∇`, a skew-adjoint `J` and a section `u` of constant length `1` near `x`, it is also
orthogonal to `u`, hence to the complex line `ℂ u`
(`CovariantDerivative.inner_unitSectionConnection_apply_self_eq_zero`). -/
def unitSectionConnection : _root_.CovariantDerivative I F V :=
  cov.addOneForm fun x ↦
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (TangentSpace I x) (V x)
      (-cov.phaseForm J u x)).comp (J x)

@[simp]
theorem unitSectionConnection_apply (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    cov.unitSectionConnection J u σ x v =
      cov σ x v - inner ℝ (J x (u x)) (cov u x v) • J x (σ x) := by
  simp [unitSectionConnection, addOneForm_apply, sub_eq_add_neg]

/-- **The distance to the connection adapted to a normalized section.** Let `J` be skew-adjoint
and isometric at `x`, let `u` be differentiable at `x` with `u x ≠ 0`, and let `∇'` be the
connection adapted to `u / |u|`. Then `|∇_v σ - ∇'_v σ| ≤ (|∇_v u| / |u|) |σ|` at `x` for every
section `σ`. -/
theorem norm_sub_unitSectionConnection_inv_norm_smul_apply_le [VectorBundle ℝ F V]
    [IsContMDiffRiemannianBundle I 1 F V] {x : M}
    (hJ : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b)) (hJn : ∀ a : V x, ‖J x a‖ = ‖a‖)
    (hu : MDiffAt (T% u) x) (hx : u x ≠ 0) (σ : Π x : M, V x) (v : TangentSpace I x) :
    ‖cov σ x v - cov.unitSectionConnection J (fun y ↦ ‖u y‖⁻¹ • u y) σ x v‖ ≤
      ‖cov u x v‖ / ‖u x‖ * ‖σ x‖ := by
  have hph := DFunLike.congr_fun (cov.phaseForm_inv_norm_smul J u hJ hu hx) v
  rw [smul_apply, phaseForm_apply, phaseForm_apply] at hph
  rw [unitSectionConnection_apply, sub_sub_cancel, norm_smul, hJn, hph, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  gcongr
  calc ‖u x‖⁻¹ ^ 2 * ‖inner ℝ (J x (u x)) (cov u x v)‖
      ≤ ‖u x‖⁻¹ ^ 2 * (‖u x‖ * ‖cov u x v‖) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans_eq (by rw [hJn])
    _ = ‖cov u x v‖ / ‖u x‖ := by field_simp

/-! ### The phase form of the adapted connection -/

/-- Adapting a connection with vanishing phase form at `x` does not change it there. -/
theorem unitSectionConnection_apply_of_phaseForm_eq_zero {x : M}
    (h : cov.phaseForm J u x = 0) (σ : Π x : M, V x) :
    cov.unitSectionConnection J u σ x = cov σ x := by
  ext v
  have hv := congrArg (fun L ↦ L v) h
  simp only [phaseForm_apply, zero_apply] at hv
  simp [hv]

/-- **The phase form of a twisted connection.** Twisting `∇` by a scalar one-form `φ ⊗ J` adds
`‖J u‖² φ` to the phase form of `u`. -/
theorem phaseForm_addOneForm_smulRightOneForm [IsManifold I 1 M] (φ : SmoothForm I M ℝ 1)
    (x : M) (v : TangentSpace I x) :
    (cov.addOneForm (smulRightOneForm φ J)).phaseForm J u x v =
      cov.phaseForm J u x v + ‖J x (u x)‖ ^ 2 * φ.val x ![v] := by
  rw [phaseForm_apply, phaseForm_apply, addOneForm_smulRightOneForm_apply, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]

/-- **The adapted connection has vanishing phase form**: wherever `‖J u‖ = 1`, the phase form of
`u` for `∇'` vanishes. -/
theorem phaseForm_unitSectionConnection {x : M} (hu : ‖J x (u x)‖ = 1) :
    (cov.unitSectionConnection J u).phaseForm J u x = 0 := by
  ext v
  simp [inner_sub_right, inner_smul_right, hu]

/-- **The phase form of a twisted adapted connection.** Wherever `‖J u‖ = 1`, the phase form of
`u` for the twist `∇' + φ ⊗ J` of the adapted connection by a scalar one-form is `φ`. -/
theorem phaseForm_addOneForm_smulRightOneForm_unitSectionConnection [IsManifold I 1 M]
    (φ : SmoothForm I M ℝ 1) {x : M} (hu : ‖J x (u x)‖ = 1) (v : TangentSpace I x) :
    ((cov.unitSectionConnection J u).addOneForm (smulRightOneForm φ J)).phaseForm J u x v =
      φ.val x ![v] := by
  rw [phaseForm_addOneForm_smulRightOneForm, cov.phaseForm_unitSectionConnection J u hu, hu]
  simp

/-- **`∇'_v u` is orthogonal to `J u`** wherever `‖J u‖ = 1`. -/
theorem inner_unitSectionConnection_apply_self_apply_eq_zero {x : M} (hu : ‖J x (u x)‖ = 1)
    (v : TangentSpace I x) :
    inner ℝ (cov.unitSectionConnection J u u x v) (J x (u x)) = 0 := by
  rw [real_inner_comm, ← phaseForm_apply,
    cov.phaseForm_unitSectionConnection J u hu, zero_apply]

/-- **Adapting is independent of scalar twists.** Twisting `∇` by a scalar one-form `φ ⊗ J`
before adapting it to `u` does not change the adapted connection at the points where
`‖J u‖ = 1`. -/
theorem unitSectionConnection_addOneForm_smulRightOneForm_apply [IsManifold I 1 M]
    (φ : SmoothForm I M ℝ 1) {x : M} (hu : ‖J x (u x)‖ = 1) (σ : Π x : M, V x) :
    (cov.addOneForm (smulRightOneForm φ J)).unitSectionConnection J u σ x =
      cov.unitSectionConnection J u σ x := by
  ext v
  simp only [unitSectionConnection_apply, addOneForm_smulRightOneForm_apply, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hu]
  module

/-- **Adapting is independent of scalar twists.** If `‖J u‖ = 1` everywhere, all the twists
`∇ + φ ⊗ J` of `∇` by scalar one-forms have the same adapted connection. -/
theorem unitSectionConnection_addOneForm_smulRightOneForm [IsManifold I 1 M]
    (φ : SmoothForm I M ℝ 1) (hu : ∀ x, ‖J x (u x)‖ = 1) :
    (cov.addOneForm (smulRightOneForm φ J)).unitSectionConnection J u =
      cov.unitSectionConnection J u := by
  ext σ x : 3
  exact cov.unitSectionConnection_addOneForm_smulRightOneForm_apply J u φ (hu x) σ

/-- If `‖J u‖ = 1` everywhere, a connection is its own adapted connection exactly when its phase
form vanishes, that is when `∇u` is everywhere orthogonal to `J u`. -/
theorem unitSectionConnection_eq_self_iff (hu : ∀ x, ‖J x (u x)‖ = 1) :
    cov.unitSectionConnection J u = cov ↔ ∀ x, cov.phaseForm J u x = 0 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · rw [← cov.phaseForm_unitSectionConnection J u (hu x), h]
  · ext σ x : 3
    exact cov.unitSectionConnection_apply_of_phaseForm_eq_zero J u (h x) σ

/-- **Uniqueness of the adapted connection.** If the twist `∇ + φ ⊗ J` of `∇` by a scalar one-form
makes `∇u` orthogonal to `J u` at a point where `‖J u‖ = 1`, then it agrees there with the
connection adapted to `u`. -/
theorem addOneForm_smulRightOneForm_apply_eq_unitSectionConnection_apply [IsManifold I 1 M]
    (φ : SmoothForm I M ℝ 1) {x : M} (hu : ‖J x (u x)‖ = 1)
    (h : (cov.addOneForm (smulRightOneForm φ J)).phaseForm J u x = 0)
    (σ : Π x : M, V x) :
    cov.addOneForm (smulRightOneForm φ J) σ x = cov.unitSectionConnection J u σ x := by
  rw [← unitSectionConnection_apply_of_phaseForm_eq_zero _ J u h σ,
    cov.unitSectionConnection_addOneForm_smulRightOneForm_apply J u φ hu σ]

/-- **A twist of a connection with vanishing phase form.** If the phase form of `u` for `∇`
vanishes at `x`, then at `x` the twist `∇ + φ ⊗ J` is the same twist of the connection `∇'`
adapted to `u`: `(∇ + φ ⊗ J)_v σ = ∇'_v σ + φ(v) J σ`. -/
theorem addOneForm_smulRightOneForm_apply_eq_unitSectionConnection_add_of_phaseForm_eq_zero
    [IsManifold I 1 M] (φ : SmoothForm I M ℝ 1) {x : M} (h : cov.phaseForm J u x = 0)
    (σ : Π x : M, V x) (v : TangentSpace I x) :
    cov.addOneForm (smulRightOneForm φ J) σ x v =
      cov.unitSectionConnection J u σ x v + SmoothForm.degreeOneEquiv φ x v • J x (σ x) := by
  rw [unitSectionConnection_apply_of_phaseForm_eq_zero _ J u h,
    addOneForm_smulRightOneForm_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]

/-! ### Metric, complex and Clifford structure -/

/-- **`∇'` commutes with `J` wherever `∇` does**: if `∇_v (J σ) = J ∇_v σ` at `x`, then
`∇'_v (J σ) = J ∇'_v σ` there. -/
theorem unitSectionConnection_apply_comm {σ : Π x : M, V x} {x : M} {v : TangentSpace I x}
    (h : cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v)) :
    cov.unitSectionConnection J u (fun y ↦ J y (σ y)) x v =
      J x (cov.unitSectionConnection J u σ x v) := by
  rw [unitSectionConnection_apply, unitSectionConnection_apply, h, map_sub, map_smul]

/-- **`∇'_v u` is orthogonal to `u`**: for a metric connection `∇`, a field `J` skew-adjoint at
`x` and a differentiable section `u` of constant length `1` near `x`. -/
theorem inner_unitSectionConnection_apply_self_eq_zero [FiniteDimensional ℝ F]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
    {cov : _root_.CovariantDerivative I F V} (hcov : cov.IsMetricCompatible) {x : M}
    (hJ : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b))
    (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (v : TangentSpace I x) :
    inner ℝ (cov.unitSectionConnection J u u x v) (u x) = 0 := by
  have h₀ : inner ℝ (cov u x v) (u x) = 0 :=
    hcov.inner_apply_self_eq_zero_of_eventually_norm_eq_one hu hu₁ v
  have hJu : inner ℝ (J x (u x)) (u x) = 0 := TauCeti.inner_apply_self_eq_zero_of_skew hJ (u x)
  rw [unitSectionConnection_apply, inner_sub_left, inner_smul_left, h₀, hJu]
  simp

/-- **A unit section with vanishing phase form has covariant derivative Hermitian orthogonal to
it.** Let the fibres also be complex inner product spaces for the same norm, with `J` the
multiplication by `i`. For a metric connection `∇` and a section `u` of unit length near `x`,
differentiable at `x`, whose phase form vanishes at `x`, `⟪∇_v u, u⟫ = 0` there: the real part
vanishes because `∇` is metric, and the imaginary part is the phase form. -/
theorem IsMetricCompatible.inner_complex_apply_self_eq_zero [FiniteDimensional ℝ F]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
    [∀ x, InnerProductSpace ℂ (V x)] {cov : _root_.CovariantDerivative I F V}
    (hcov : cov.IsMetricCompatible) (hJ : ∀ x ψ, J x ψ = Complex.I • ψ) {x : M}
    (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (hθ : cov.phaseForm J u x = 0)
    (v : TangentSpace I x) :
    inner ℂ (cov u x v) (u x) = 0 := by
  have hre := hcov.inner_apply_self_eq_zero_of_eventually_norm_eq_one hu hu₁ v
  rw [inner_real_eq_re_inner ℂ] at hre
  have him := cov.phaseForm_apply_eq_im_inner J u hJ x v
  rw [hθ, zero_apply, ← inner_conj_symm, Complex.conj_im] at him
  exact Complex.ext hre (neg_eq_zero.mp him.symm)

/-- **The adapted connection of a metric connection is metric**, for a field `J` of skew-adjoint
endomorphisms. -/
theorem IsMetricCompatible.unitSectionConnection [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
    {cov : _root_.CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b)) :
    (cov.unitSectionConnection J u).IsMetricCompatible :=
  (hcov.addOneForm_iff _).2 fun x v a b ↦ by
    simp [inner_smul_left, inner_smul_right, hJ]

/-- **The derivative of a unit section is controlled by its projection.** Let `∇` be a metric
connection, `J` a field of skew-adjoint endomorphisms, `u` a section of unit length differentiable
at `x`, and `P s = ⟪u, s⟫ u + ⟪J u, s⟫ J u` the projection onto the line `ℂ u`, differentiable at
`x`. If `∇u` is orthogonal to `J u` at `x`, then `∇u = (∇P) u` there, so `‖∇u‖ ≤ ‖∇P‖` in
operator norm. -/
theorem IsMetricCompatible.norm_le_norm_hom_of_phaseForm_eq_zero [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V]
    {cov : _root_.CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b)) {x : M}
    (hu : MDiffAt (T% u) x) (hu₁ : ∀ y, ‖u y‖ = 1) {P : Π y : M, V y →L[ℝ] V y}
    (hPu : ∀ y s, P y s = inner ℝ (u y) s • u y + inner ℝ (J y (u y)) s • J y (u y))
    (hP : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) y (P y)) x)
    (hphase : cov.phaseForm J u x = 0) :
    ‖cov u x‖ ≤ ‖cov.hom cov P x‖ := by
  have hPuu (y : M) : P y (u y) = u y :=
    TauCeti.apply_eq_self_of_apply_eq_inner_smul_add (hJ y) (hPu y) (hu₁ y)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (cov.hom cov P x)) fun w ↦ ?_
  -- `P (∇_w u) = ⟪u, ∇_w u⟫ u + ⟪J u, ∇_w u⟫ J u = 0`.
  have h₀ : inner ℝ (u x) (cov u x w) = 0 := by
    rw [real_inner_comm]
    exact hcov.inner_apply_self_eq_zero_of_eventuallyEq_const hu (c := 1)
      (.of_forall fun y ↦ by simp [hu₁ y]) w
  have h₁ : inner ℝ (J x (u x)) (cov u x w) = 0 := by
    rw [← phaseForm_apply, hphase, zero_apply]
  have hPd : P x (cov u x w) = 0 := by rw [hPu, h₀, h₁, zero_smul, zero_smul, add_zero]
  have hd : cov u x w = cov.hom cov P x w (u x) := by
    have h := covariantDerivative_clm_apply cov cov hP hu w
    rw [hPd, add_zero] at h
    rw [← h]
    exact congrArg (fun s ↦ cov s x w) (funext hPuu).symm
  rw [hd]
  calc ‖cov.hom cov P x w (u x)‖ ≤ ‖cov.hom cov P x w‖ * ‖u x‖ :=
        (cov.hom cov P x w).le_opNorm _
    _ ≤ ‖cov.hom cov P x‖ * ‖w‖ * 1 := by
        rw [hu₁ x]; gcongr; exact (cov.hom cov P x).le_opNorm w
    _ = ‖cov.hom cov P x‖ * ‖w‖ := mul_one _

section Clifford

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W]
  {covW : _root_.CovariantDerivative I G W} {c : Π x : M, W x →L[ℝ] V x →L[ℝ] V x}

/-- **The adapted connection is Clifford compatible** at every point where `∇` is and `J`
commutes with Clifford multiplication. -/
theorem IsCliffordCompatibleAt.unitSectionConnection {x : M}
    (h : cov.IsCliffordCompatibleAt covW c x)
    (hJc : ∀ (w : W x) (e : V x), J x (c x w e) = c x w (J x e)) :
    (cov.unitSectionConnection J u).IsCliffordCompatibleAt covW c x :=
  (h.isCliffordCompatibleAt_addOneForm_iff _).2 fun v w e ↦ by simp [hJc]

/-- **The adapted connection is Clifford compatible** when `∇` is and `J` commutes with Clifford
multiplication. -/
theorem IsCliffordCompatible.unitSectionConnection (h : cov.IsCliffordCompatible covW c)
    (hJc : ∀ x (w : W x) (e : V x), J x (c x w e) = c x w (J x e)) :
    (cov.unitSectionConnection J u).IsCliffordCompatible covW c :=
  (isCliffordCompatible_iff _ _ _).2 fun x ↦
    (h.isCliffordCompatibleAt x).unitSectionConnection cov J u (hJc x)

end Clifford

/-! ### The Dirac operator -/

/-- **The Dirac operator of the adapted connection**: `D' σ = D σ - c(θ♯) J σ`, where `θ♯` is the
metric dual of the phase form of `u`. For `σ = u` this is Taubes's
`D_{A₀} u₀ = D_A u₀ - c(θ♯) J u₀`. -/
theorem diracOperator_unitSectionConnection [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x) (σ : Π x : M, V x) (x : M) :
    (cov.unitSectionConnection J u).diracOperator c σ x =
      cov.diracOperator c σ x -
        c x (Riemannian.Tensor.rieszDual x (cov.phaseForm J u x)) (J x (σ x)) := by
  have hneg : Riemannian.Tensor.rieszDual x (-cov.phaseForm J u x) =
      -Riemannian.Tensor.rieszDual x (cov.phaseForm J u x) :=
    (Riemannian.Tensor.rieszDual (I := I) x).toLinearEquiv.map_neg _
  rw [unitSectionConnection, cov.diracOperator_addOneForm_of_forall_apply_eq c _ σ
    (-cov.phaseForm J u x) (J x (σ x)) fun w ↦ by simp, hneg, map_neg, neg_apply,
    sub_eq_add_neg]

/-! ### Smoothness and curvature -/

/-- The adapted connection is the twist `∇ - θ ⊗ J` of `∇` by any smooth one-form `θ` with the
values of the phase form of `u`. -/
theorem unitSectionConnection_eq_addOneForm_smulRightOneForm [IsManifold I 1 M]
    (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J u x v) :
    cov.unitSectionConnection J u = cov.addOneForm (smulRightOneForm (-θ) J) := by
  ext σ x v
  simp [hθ, sub_eq_add_neg]

section Smooth

variable [IsManifold I ∞ M]

/-- **The phase form of smooth data is a smooth one-form**: for a smooth connection, a smooth
field `J` and a smooth section `u`, there is a smooth real one-form whose values are those of the
phase form of `u`. -/
theorem exists_smoothForm_eq_phaseForm [VectorBundle ℝ F V]
    [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffCovariantDerivative cov ∞]
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hu : CMDiff ∞ (T% u)) :
    ∃ θ : SmoothForm I M ℝ 1, ∀ x (v : TangentSpace I x),
      θ.val x ![v] = cov.phaseForm J u x v := by
  -- The section `J u` and its metric dual `⟪J u, ·⟫` are smooth.
  have hJu : CMDiff ∞ (T% (fun x ↦ J x (u x))) := hJ.clm_bundle_apply hu
  have hdual : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] ℝ) x
        (innerSL ℝ (J x (u x)))) :=
    fun x ↦ ((hJu x).contMDiffWithinAt (s := Set.univ)).innerSL_bundle.contMDiffAt
      Filter.univ_mem
  -- The covariant derivative `∇u` is a smooth section of `Hom(TM, V)`.
  have hcov := cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hu)
  have hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (cov.phaseForm J u x)) :=
    hdual.clm_bundle_comp (V₃ := Bundle.Trivial M ℝ) hcov
  refine ⟨SmoothForm.degreeOneEquiv.symm ⟨fun x ↦ cov.phaseForm J u x, hθ⟩,
    fun x v ↦ ?_⟩
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, LinearEquiv.apply_symm_apply,
    ContMDiffSection.coeFn_mk]

/-- **The adapted connection of smooth data is smooth**: for a smooth connection, a smooth field
`J` and a smooth section `u`. -/
theorem contMDiffCovariantDerivative_unitSectionConnection [VectorBundle ℝ F V]
    [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffCovariantDerivative cov ∞]
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hu : CMDiff ∞ (T% u)) :
    ContMDiffCovariantDerivative (cov.unitSectionConnection J u) ∞ := by
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J u hJ hu
  rw [cov.unitSectionConnection_eq_addOneForm_smulRightOneForm J u θ hθ]
  exact contMDiffCovariantDerivative_addOneForm_smulRightOneForm ‹_› (-θ) hJ

end Smooth

/-- **The curvature of the adapted connection**: if `J` is parallel for `∇` along `σ` at `x` and
`θ` is a smooth one-form with the values of the phase form of `u`, then

`R'(X, Y) σ = R(X, Y) σ - dθ(X, Y) J σ`

at `x`. On the spinors of a `Spinᶜ` structure this is the comparison of the curvature of the spin
connections of `A₀ = A - 2 i θ` and `A`. The other hypotheses are the differentiability at `x` of
the vector fields and of the sections `∇_X σ`, `∇_Y σ` and `J σ`. -/
theorem curvatureOperator_unitSectionConnection [IsManifold I 1 M] [VectorBundle ℝ F V]
    (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J u x v)
    {X Y : Π x : M, TangentSpace I x} {σ : Π x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hXσ : MDiffAt (T% (fun y ↦ cov σ y (X y))) x)
    (hYσ : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x)
    (hJσ : MDiffAt (T% (fun y ↦ J y (σ y))) x)
    (hJ : ∀ v, cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v)) :
    curvatureOperator (cov.unitSectionConnection J u) X Y σ x =
      curvatureOperator cov X Y σ x - mextDeriv θ.val x ![X x, Y x] • J x (σ x) := by
  rw [cov.unitSectionConnection_eq_addOneForm_smulRightOneForm J u θ hθ,
    curvatureOperator_addOneForm_smulRightOneForm cov (-θ) J hX hY hXσ hYσ hJσ hJ]
  simp [mextDeriv_neg, sub_eq_add_neg]

end CovariantDerivative
