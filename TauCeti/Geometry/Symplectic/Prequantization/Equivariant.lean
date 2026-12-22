/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Prequantization.CircleBundle

/-!
# Sections of the exact prequantum line as equivariant functions

The exact prequantum line `M × ℂ`, with the connection `∇ = d + iθ/ℏ`
(`TauCeti.exactPrequantumConnection`), is the line associated with the trivial principal circle
bundle `M × U(1)` and the dual of the standard character of the circle. This file makes the
dictionary between its sections and equivariant functions on the circle bundle explicit, and
compares the two connections.

* **The dictionary.** A section `s : M → ℂ` defines the function
  `s♯ (x, z) = z s(x)` on `M × U(1)` (`TauCeti.circleEquivariantFunction`). It satisfies
  `s♯ (p exp (i t)) = exp (i t) s♯ (p)` (`TauCeti.circleEquivariantFunction_op_smul`), and `s` is
  recovered along the unit section `x ↦ (x, 1)`. Every function with this equivariance arises in
  this way from exactly one section, which gives a complex linear equivalence between sections
  and equivariant functions (`TauCeti.circleEquivariantFunctionEquiv`). It preserves smoothness
  in both directions, at every order (`TauCeti.contMDiff_circleEquivariantFunction_iff`).
* **Parallel transport.** Along the horizontal lift of a `C²` path `γ` through `(γ t₀, z)`, the
  equivariant function of `s` is `z τ⁻¹ s(γ t)`, where `τ` is the transport phase of the line
  along `γ` (`TauCeti.circleEquivariantFunction_horizontalLift`). So `s♯` takes the same value at
  the two ends of the lift exactly when `s(γ t)` is the transport of `s(γ t₀)`
  (`TauCeti.circleEquivariantFunction_horizontalLift_eq_iff`).
* **Derivatives.** If `s` is differentiable at `x`, the derivative of `s♯` at `p = (x, z)` on a
  tangent vector `w` is
  `ds♯ (w) = z (∇_{dπ (w)} s + i a(w) s(x))`
  (`TauCeti.mvfderiv_circleEquivariantFunction`), where `a = dt - π^* θ / ℏ` is the exact
  prequantum connection on the circle bundle (`TauCeti.exactPrequantumConnectionForm`), read as a
  real form through the generator of `t ↦ exp (i t)`. The two terms involving `θ` cancel: the
  right-hand side is `z (ds (dπ w) + i dt(w) s(x))`.
* **Vertical and horizontal derivatives.** On the fundamental vector field `V_ξ` of an element `ξ`
  of the Lie algebra of the circle, where `dπ (V_ξ) = 0` and `a(V_ξ) = ξ`, this is
  `V_ξ s♯ = c i s♯`, where `c` is the coordinate of `ξ` that sends the generator of
  `t ↦ exp (i t)` to `1` (`TauCeti.mvfderiv_circleEquivariantFunction_rightFundamentalVectorField`).
  For the generator itself it is `V s♯ = i s♯`
  (`TauCeti.mvfderiv_circleEquivariantFunction_rightFundamentalVectorField_mfderiv_circleExp`).
  On a horizontal vector, where `a(w) = 0`, it is `ds♯ (w) = z ∇_{dπ (w)} s`
  (`TauCeti.mvfderiv_circleEquivariantFunction_of_mem_horizontalDistribution`): covariant
  differentiation on the line is horizontal differentiation of equivariant functions.

In the conventions of the associated-bundle dictionary `TauCeti.AssociatedBundle.sectionFunction`,
where a section corresponds to `u (p g) = g⁻¹ • u (p)`, the circle acts here on `ℂ` by the dual
character `g • v = g⁻¹ v`. The present file works directly with the trivial line `M × ℂ` on which
`TauCeti.exactPrequantumConnection` is defined, and with the explicit formula for `s♯`.

## Main definitions

* `TauCeti.circleEquivariantFunction s`: the equivariant function `(x, z) ↦ z s(x)` of a section.
* `TauCeti.circleEquivariantFunctions M`: the complex subspace of functions `u` on `M × U(1)` with
  `u (p g) = g u (p)`.
* `TauCeti.circleEquivariantFunctionEquiv`: the linear equivalence between sections of the trivial
  line and equivariant functions.

## Main results

* `TauCeti.contMDiff_circleEquivariantFunction_iff`: `s♯` is `C^n` exactly when `s` is.
* `TauCeti.circleEquivariantFunction_horizontalLift_eq_iff`: `s♯` takes equal values at the ends
  of a horizontal lift exactly when `s` is transported along the path.
* `TauCeti.mvfderiv_circleEquivariantFunction`: `ds♯ = z (∇ s + i a s)`.
* `TauCeti.mvfderiv_circleEquivariantFunction_rightFundamentalVectorField`: `V_ξ s♯ = c i s♯`,
  and `V s♯ = i s♯` for the generator of `t ↦ exp (i t)`.
* `TauCeti.mvfderiv_circleEquivariantFunction_of_mem_horizontalDistribution`: on horizontal
  vectors, `ds♯ = z ∇ s`.

## References

* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Example 7.3 and
  Remark 7.4, pp. 96–97 (the exact prequantum line).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial zero-forms as sections of associated bundles, and their covariant
  derivatives) and Chapter III, §1 (covariant differentiation on associated vector bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold

attribute [local instance] finrank_real_complex_fact'

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The total space of the trivial circle bundle over `M`. -/
local notation "P" => ManifoldTotalSpace Circle (Bundle.Trivial M Circle)

/-- The base projection of the trivial circle bundle over `M`. -/
local notation "πP" => ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle)

/-- The fibre coordinate `(x, z) ↦ z` of the trivial circle bundle over `M`. -/
local notation "zP" => ManifoldTotalSpace.trivialFiberCoord M Circle

/-! ### The dictionary -/

/-- The **equivariant function of a section** `s` of the trivial complex line over `M`: the
function `s♯ (x, z) = z s(x)` on the trivial circle bundle `M × U(1)`. It satisfies
`s♯ (p g) = g s♯ (p)` (`TauCeti.circleEquivariantFunction_op_smul`), and every function with this
equivariance is of this form (`TauCeti.circleEquivariantFunctionEquiv`). -/
def circleEquivariantFunction (s : M → ℂ) (p : P) : ℂ :=
  (zP p : ℂ) * s (πP p)

/-- The equivariant function of `s` at `p` is the fibre coordinate of `p` times the value of `s`
at the base point. -/
theorem circleEquivariantFunction_apply (s : M → ℂ) (p : P) :
    circleEquivariantFunction s p = (zP p : ℂ) * s (πP p) :=
  (rfl)

/-- The equivariant function of `s` is the fibre coordinate acting on `s ∘ π` through the action
of the circle on `ℂ` by multiplication. -/
theorem circleEquivariantFunction_eq_smul (s : M → ℂ) :
    circleEquivariantFunction s = fun p ↦ zP p • s (πP p) := by
  funext p
  rw [circleEquivariantFunction_apply, Circle.smul_def, smul_eq_mul]

/-- The equivariant function of `s` at `(x, z)` is `z s(x)`. -/
@[simp]
theorem circleEquivariantFunction_homeomorph (s : M → ℂ) (x : M) (z : Circle) :
    circleEquivariantFunction s
        (ManifoldTotalSpace.homeomorph Circle (Bundle.Trivial M Circle) ⟨x, z⟩) =
      (z : ℂ) * s x := by
  rw [circleEquivariantFunction_apply, ManifoldTotalSpace.trivialFiberCoord_homeomorph,
    ManifoldTotalSpace.proj_homeomorph]

/-- Along the unit section `x ↦ (x, 1)`, the equivariant function of `s` is `s`. -/
@[simp]
theorem circleEquivariantFunction_unitSection (s : M → ℂ) (x : M) :
    circleEquivariantFunction s (ManifoldTotalSpace.unitSection M Circle x) = s x := by
  rw [ManifoldTotalSpace.unitSection_def, circleEquivariantFunction_homeomorph, Circle.coe_one,
    one_mul]

/-- **Equivariance.** The equivariant function of a section satisfies `s♯ (p g) = g s♯ (p)`; for
`g = exp (i t)` this is `s♯ (p exp (i t)) = exp (i t) s♯ (p)`. -/
@[simp]
theorem circleEquivariantFunction_op_smul (s : M → ℂ) (p : P) (g : Circle) :
    circleEquivariantFunction s (op g • p) = (g : ℂ) * circleEquivariantFunction s p := by
  rw [circleEquivariantFunction_apply, circleEquivariantFunction_apply,
    PrincipalBundle.trivialFiberCoord_op_smul, ManifoldTotalSpace.proj_smul, Circle.coe_mul]
  ring

/-- The equivariant function of the zero section is zero. -/
@[simp]
theorem circleEquivariantFunction_zero : circleEquivariantFunction (0 : M → ℂ) = 0 := by
  funext p
  rw [circleEquivariantFunction_apply, Pi.zero_apply, Pi.zero_apply, mul_zero]

/-- The equivariant function of a sum of sections is the sum of their equivariant functions. -/
@[simp]
theorem circleEquivariantFunction_add (s t : M → ℂ) :
    circleEquivariantFunction (s + t) =
      circleEquivariantFunction s + circleEquivariantFunction t := by
  funext p
  simp only [circleEquivariantFunction_apply, Pi.add_apply, mul_add]

/-- The equivariant function of a scalar multiple of a section is the scalar multiple of its
equivariant function. -/
@[simp]
theorem circleEquivariantFunction_smul {R : Type*} [SMul R ℂ] [SMulCommClass R ℂ ℂ] (c : R)
    (s : M → ℂ) : circleEquivariantFunction (c • s) = c • circleEquivariantFunction s := by
  funext p
  simp only [circleEquivariantFunction_apply, Pi.smul_apply, mul_smul_comm]

/-- Multiplying a section by a function `f` on the base multiplies its equivariant function by the
pullback `f ∘ π` of `f` to the circle bundle: `(f s)♯ = (f ∘ π) s♯`. -/
@[simp]
theorem circleEquivariantFunction_mul (f s : M → ℂ) :
    circleEquivariantFunction (f * s) = (f ∘ πP) * circleEquivariantFunction s := by
  funext p
  simp only [circleEquivariantFunction_apply, Pi.mul_apply, Function.comp_apply]
  ring

/-- A section is determined by its equivariant function. -/
theorem circleEquivariantFunction_injective :
    Function.Injective (circleEquivariantFunction : (M → ℂ) → P → ℂ) := fun s t h ↦
  funext fun x ↦ by
    rw [← circleEquivariantFunction_unitSection s, ← circleEquivariantFunction_unitSection t, h]

variable (M) in
/-- The complex subspace of **equivariant functions** on the trivial circle bundle `M × U(1)`: the
functions `u : M × U(1) → ℂ` with `u (p g) = g u (p)` for every `g` in the circle. They are the
equivariant functions of the sections of the trivial line over `M`
(`TauCeti.circleEquivariantFunctionEquiv`). -/
def circleEquivariantFunctions : Submodule ℂ (P → ℂ) where
  carrier := {u | ∀ (p : P) (g : Circle), u (op g • p) = (g : ℂ) * u p}
  add_mem' hu hv p g := by
    simp only [Pi.add_apply, hu p g, hv p g, mul_add]
  zero_mem' p g := by simp
  smul_mem' c u hu p g := by
    simp only [Pi.smul_apply, smul_eq_mul, hu p g]
    ring

/-- A function on `M × U(1)` is equivariant when `u (p g) = g u (p)` for all `p` and `g`. -/
theorem mem_circleEquivariantFunctions_iff {u : P → ℂ} :
    u ∈ circleEquivariantFunctions M ↔ ∀ (p : P) (g : Circle), u (op g • p) = (g : ℂ) * u p :=
  Iff.rfl

/-- The equivariant function of a section is equivariant. -/
@[simp]
theorem circleEquivariantFunction_mem_circleEquivariantFunctions (s : M → ℂ) :
    circleEquivariantFunction s ∈ circleEquivariantFunctions M :=
  circleEquivariantFunction_op_smul s

/-- An equivariant function is the equivariant function of its restriction to the unit section
`x ↦ (x, 1)`. -/
theorem eq_circleEquivariantFunction_of_mem {u : P → ℂ} (hu : u ∈ circleEquivariantFunctions M) :
    u = circleEquivariantFunction (u ∘ ManifoldTotalSpace.unitSection M Circle) := by
  funext p
  -- The point `p` is the unit-section point over its base, translated by its fibre coordinate.
  rw [circleEquivariantFunction_apply, Function.comp_apply, ← hu,
    PrincipalBundle.op_trivialFiberCoord_smul_unitSection]

/-- **The section/equivariant-function dictionary.** The map `s ↦ s♯`, `s♯ (x, z) = z s(x)`, is a
complex linear equivalence between sections of the trivial complex line over `M` and equivariant
functions on the trivial circle bundle, functions with `u (p g) = g u (p)`. Its inverse restricts
an equivariant function to the unit section `x ↦ (x, 1)`. -/
def circleEquivariantFunctionEquiv : (M → ℂ) ≃ₗ[ℂ] circleEquivariantFunctions M where
  toFun s :=
    ⟨circleEquivariantFunction s, circleEquivariantFunction_mem_circleEquivariantFunctions s⟩
  invFun u := (u : P → ℂ) ∘ ManifoldTotalSpace.unitSection M Circle
  map_add' s t := Subtype.ext (circleEquivariantFunction_add s t)
  map_smul' c s := Subtype.ext (circleEquivariantFunction_smul c s)
  left_inv s := funext (circleEquivariantFunction_unitSection s)
  right_inv u := Subtype.ext (eq_circleEquivariantFunction_of_mem u.property).symm

/-- The dictionary sends a section to its equivariant function. -/
@[simp]
theorem coe_circleEquivariantFunctionEquiv_apply (s : M → ℂ) :
    (circleEquivariantFunctionEquiv s : P → ℂ) = circleEquivariantFunction s :=
  (rfl)

/-- The inverse of the dictionary restricts an equivariant function to the unit section. -/
@[simp]
theorem circleEquivariantFunctionEquiv_symm_apply (u : circleEquivariantFunctions M) (x : M) :
    circleEquivariantFunctionEquiv.symm u x =
      (u : P → ℂ) (ManifoldTotalSpace.unitSection M Circle x) :=
  (rfl)

/-! ### Smoothness -/

/-- **Smoothness under the dictionary.** The equivariant function of a section `s` is `C^n` exactly
when `s` is, at every order `n`. -/
theorem contMDiff_circleEquivariantFunction_iff {n : ℕ∞ω} {s : M → ℂ} :
    ContMDiff (I.prod (𝓡 1)) 𝓘(ℝ, ℂ) n (circleEquivariantFunction s) ↔
      ContMDiff I 𝓘(ℝ, ℂ) n s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- `s` is the composition of `s♯` with the unit section.
    exact (h.comp ManifoldTotalSpace.contMDiff_unitSection).congr fun x ↦
      (circleEquivariantFunction_unitSection s x).symm
  · -- `s♯` is the fibre coordinate acting on `s` composed with the projection.
    rw [circleEquivariantFunction_eq_smul]
    exact (ContMDiffSMul.contMDiff_smul (I := 𝓡 1) (I' := 𝓘(ℝ, ℂ))).comp
      (ManifoldTotalSpace.contMDiff_trivialFiberCoord.prodMk
        (h.comp (ManifoldTotalSpace.contMDiff_proj n Circle (Bundle.Trivial M Circle) I
          (𝓡 1))))

variable [IsManifold I ∞ M]

/-! ### Parallel transport -/

/-- The identification of the trivial circle bundle with the product `M × U(1)`. -/
local notation "D" => ManifoldTotalSpace.diffeomorphProd ∞ M Circle I (𝓡 1)

/-- **Equivariant functions along horizontal lifts.** Along the horizontal lift of a `C²` path `γ`
through `(γ t₀, z)` for the exact prequantum connection `a = dt - π^* θ / ℏ`, the equivariant
function of a section `s` is `z τ⁻¹ s(γ t)`, where `τ = exp (-i ∫_{t₀}^t θ / ℏ)` is the transport
phase of the exact prequantum line along `γ` (`TauCeti.exactPrequantumTransport`). -/
theorem circleEquivariantFunction_horizontalLift (θ : SmoothForm I M ℝ 1) (ℏ : ℝ) (s : M → ℂ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) (t₀ : ℝ) (z : Circle) (t : ℝ) :
    circleEquivariantFunction s
        (PrincipalBundle.horizontalLift (exactPrequantumConnectionForm θ ℏ) γ t₀
          ((D).symm (γ t₀, z)) t) =
      (z : ℂ) * ((exactPrequantumTransport θ ℏ γ t₀ t)⁻¹ : Circle) * s (γ t) := by
  rw [horizontalLift_exactPrequantumConnectionForm hγ,
    ManifoldTotalSpace.diffeomorphProd_symm_apply, circleEquivariantFunction_homeomorph,
    Circle.coe_mul]

/-- **Parallel transport as constancy along horizontal lifts.** The equivariant function of a
section `s` takes the same value at the two ends of the horizontal lift of a `C²` path `γ`, from
`t₀` to `t`, exactly when `s(γ t)` is the transport `τ s(γ t₀)` of `s(γ t₀)` along `γ` in the exact
prequantum line. -/
theorem circleEquivariantFunction_horizontalLift_eq_iff (θ : SmoothForm I M ℝ 1) (ℏ : ℝ)
    (s : M → ℂ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) (t₀ : ℝ) (z : Circle) (t : ℝ) :
    circleEquivariantFunction s
        (PrincipalBundle.horizontalLift (exactPrequantumConnectionForm θ ℏ) γ t₀
          ((D).symm (γ t₀, z)) t) = circleEquivariantFunction s ((D).symm (γ t₀, z)) ↔
      s (γ t) = (exactPrequantumTransport θ ℏ γ t₀ t : ℂ) * s (γ t₀) := by
  rw [circleEquivariantFunction_horizontalLift θ ℏ s hγ,
    ManifoldTotalSpace.diffeomorphProd_symm_apply, circleEquivariantFunction_homeomorph,
    mul_assoc, mul_right_inj' (Circle.coe_ne_zero z), Circle.coe_inv,
    inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _)]

/-! ### Derivatives -/

omit [IsManifold I ∞ M] in
/-- The circle acts on `ℂ` infinitesimally by `ξ ↦ i ξ`, in the coordinate of its Lie algebra that
sends the generator of `t ↦ exp (i t)` to `1`. -/
private theorem fundamentalLinearMap_circle_apply_eq_mul (ξ : GroupLieAlgebra (𝓡 1) Circle)
    (v : ℂ) :
    fundamentalLinearMap (𝓡 1) Circle ℂ ξ v =
      (circleGroupLieAlgebraEquiv ξ : ℂ) * (Complex.I * v) := by
  rw [fundamentalLinearMap_circle_apply, mvfderiv_coe_circle_eq_smul_I,
    imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv, Complex.real_smul, smul_eq_mul,
    mul_assoc]

omit [IsManifold I ∞ M] in
/-- The Leibniz rule for `s♯`, the fibre coordinate `z` acting on `s ∘ π`: on a tangent vector `w`
at `p = (x, z)`, `ds♯ (w) = z (ds (dπ w) + c i s(x))`, where `c` is the coordinate of the left
logarithmic derivative `z⁻¹ dz (w)` of the fibre coordinate. -/
private theorem mvfderiv_circleEquivariantFunction_eq {s : M → ℂ} {p : P}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s (πP p)) (w : TangentSpace (I.prod (𝓡 1)) p) :
    mvfderiv (I.prod (𝓡 1)) (circleEquivariantFunction s) p w =
      (zP p : ℂ) * (mvfderiv I s (πP p) (mfderiv (I.prod (𝓡 1)) I πP p w) +
        (circleGroupLieAlgebraEquiv (mfderiv (𝓡 1) (𝓡 1) ((zP p)⁻¹ * ·) (zP p)
          (mfderiv (I.prod (𝓡 1)) (𝓡 1) zP p w) : GroupLieAlgebra (𝓡 1) Circle) : ℂ) *
          (Complex.I * s (πP p))) := by
  have hz : MDifferentiableAt (I.prod (𝓡 1)) (𝓡 1) zP p :=
    (ManifoldTotalSpace.contMDiff_trivialFiberCoord (n := 1) p).mdifferentiableAt one_ne_zero
  have hπ : MDifferentiableAt (I.prod (𝓡 1)) I πP p :=
    ManifoldTotalSpace.mdifferentiableAt_proj _
  rw [circleEquivariantFunction_eq_smul]
  refine (mvfderiv_smul_apply_eq_smul_add_fundamentalLinearMap hz (hs.comp p hπ) w).trans ?_
  rw [mvfderiv_comp_apply p hs hπ, Function.comp_apply, Circle.smul_def, smul_eq_mul]
  -- The Lie-algebra element is passed by congruence, because it is typed as a tangent vector at
  -- `z⁻¹ z` rather than at `1`.
  exact congrArg (fun v ↦ (zP p : ℂ) * (_ + v)) (fundamentalLinearMap_circle_apply_eq_mul _ _)

/-- **Derivatives of equivariant functions.** If the section `s` of the trivial line is
differentiable at the base point `x` of `p = (x, z)`, then on a tangent vector `w` at `p` the
derivative of its equivariant function is

`ds♯ (w) = z (∇_{dπ (w)} s + i a(w) s(x))`,

where `∇ = d + iθ/ℏ` is the exact prequantum connection on the line and `a = dt - π^* θ / ℏ` is the
exact prequantum connection on the circle bundle, read as a real form through the coordinate of
the Lie algebra of the circle that sends the generator of `t ↦ exp (i t)` to `1`. -/
theorem mvfderiv_circleEquivariantFunction (θ : SmoothForm I M ℝ 1) (ℏ : ℝ) {s : M → ℂ} {p : P}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s (πP p)) (w : TangentSpace (I.prod (𝓡 1)) p) :
    mvfderiv (I.prod (𝓡 1)) (circleEquivariantFunction s) p w =
      (zP p : ℂ) * (exactPrequantumConnection θ ℏ s (πP p) (mfderiv (I.prod (𝓡 1)) I πP p w) +
        (circleGroupLieAlgebraEquiv ((exactPrequantumConnectionForm θ ℏ).val p ![w]) : ℂ) *
          (Complex.I * s (πP p))) := by
  -- The left logarithmic derivative of the fibre coordinate is the trivial connection `dt`.
  have hξ : (mfderiv (𝓡 1) (𝓡 1) ((zP p)⁻¹ * ·) (zP p) (mfderiv (I.prod (𝓡 1)) (𝓡 1) zP p w) :
      GroupLieAlgebra (𝓡 1) Circle) =
      (PrincipalBundle.trivialConnectionForm M Circle I (𝓡 1)).val p ![w] := by
    rw [PrincipalBundle.trivialConnectionForm_def, SmoothForm.mpullback_apply_one,
      leftMaurerCartanForm_apply]
  -- So `ds♯ (w) = z (ds (dπ w) + i dt(w) s(x))`; it remains to expand `∇ = d + iθ/ℏ` and
  -- `a = dt - θ/ℏ`, whose `θ` terms cancel.
  rw [mvfderiv_circleEquivariantFunction_eq hs, hξ, exactPrequantumConnection_apply,
    exactPrequantumConnectionForm_def]
  simp only [Submodule.coe_sub, Pi.sub_apply, SmoothForm.mpullback_apply_one,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, map_sub, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, sub_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

omit [IsManifold I ∞ M] in
/-- **The vertical derivative of an equivariant function.** On the fundamental vector field `V_ξ`
of an element `ξ` of the Lie algebra of the circle, the equivariant function of a section `s`
differentiable at the base point satisfies `V_ξ s♯ = c i s♯`, where `c` is the coordinate of `ξ`
that sends the generator of `t ↦ exp (i t)` to `1`. -/
theorem mvfderiv_circleEquivariantFunction_rightFundamentalVectorField {s : M → ℂ} {p : P}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s (πP p)) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mvfderiv (I.prod (𝓡 1)) (circleEquivariantFunction s) p
        (rightFundamentalVectorField (I.prod (𝓡 1)) ξ p) =
      (circleGroupLieAlgebraEquiv ξ : ℂ) * (Complex.I * circleEquivariantFunction s p) := by
  have hz : MDifferentiableAt (I.prod (𝓡 1)) (𝓡 1) zP p :=
    (ManifoldTotalSpace.contMDiff_trivialFiberCoord (n := 1) p).mdifferentiableAt one_ne_zero
  -- `V` is vertical, and the fibre coordinate carries it to the left-invariant field of `ξ`.
  rw [mvfderiv_circleEquivariantFunction_eq hs,
    PrincipalBundle.mfderiv_proj_rightFundamentalVectorField p _, map_zero, zero_add,
    PrincipalBundle.mfderiv_rightFundamentalVectorField_of_apply_op_smul hz
      (PrincipalBundle.trivialFiberCoord_op_smul p) ξ,
    mfderiv_inv_mul_mulInvariantVectorField, circleEquivariantFunction_apply]
  ring

omit [IsManifold I ∞ M] in
/-- **The vertical derivative of an equivariant function, for the generator.** On the fundamental
vector field `V` of the generator of `t ↦ exp (i t)`, the equivariant function of a section `s`
differentiable at the base point satisfies `V s♯ = i s♯`. -/
theorem mvfderiv_circleEquivariantFunction_rightFundamentalVectorField_mfderiv_circleExp
    {s : M → ℂ} {p : P} (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s (πP p)) :
    mvfderiv (I.prod (𝓡 1)) (circleEquivariantFunction s) p
        (rightFundamentalVectorField (I := 𝓡 1) (G := Circle) (I.prod (𝓡 1))
          (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) p) =
      Complex.I * circleEquivariantFunction s p := by
  have hξ : circleGroupLieAlgebraEquiv (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = 1 := by
    rw [← circleGroupLieAlgebraEquiv_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  refine (mvfderiv_circleEquivariantFunction_rightFundamentalVectorField hs _).trans ?_
  rw [hξ, Complex.ofReal_one, one_mul]

/-- **Covariant derivatives are horizontal derivatives.** On a vector `w` at `p = (x, z)` that is
horizontal for the exact prequantum connection `a = dt - π^* θ / ℏ`, the derivative of the
equivariant function of a section `s` differentiable at `x` is `ds♯ (w) = z ∇_{dπ (w)} s`, for the
exact prequantum connection `∇ = d + iθ/ℏ` on the line. -/
theorem mvfderiv_circleEquivariantFunction_of_mem_horizontalDistribution
    (θ : SmoothForm I M ℝ 1) (ℏ : ℝ) {s : M → ℂ} {p : P}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s (πP p)) {w : TangentSpace (I.prod (𝓡 1)) p}
    (hw : w ∈ PrincipalBundle.horizontalDistribution (exactPrequantumConnectionForm θ ℏ) p) :
    mvfderiv (I.prod (𝓡 1)) (circleEquivariantFunction s) p w =
      (zP p : ℂ) * exactPrequantumConnection θ ℏ s (πP p) (mfderiv (I.prod (𝓡 1)) I πP p w) := by
  rw [mvfderiv_circleEquivariantFunction θ ℏ hs,
    PrincipalBundle.mem_horizontalDistribution.1 hw, map_zero, Complex.ofReal_zero, zero_mul,
    add_zero]

end TauCeti
