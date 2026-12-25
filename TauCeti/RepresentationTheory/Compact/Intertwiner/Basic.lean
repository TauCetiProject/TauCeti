/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Trace
public import TauCeti.RepresentationTheory.Compact.Averaging
public import TauCeti.RepresentationTheory.Compact.MatrixCoefficient
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Averaging an operator into an intertwiner

Given strongly continuous representations `π` on `V` and `ρ` on a Banach space `W` of a compact
group `G`, any continuous linear map `T : V →L[𝕜] W` can be averaged against normalized Haar
measure into

`averageOperator π hπ ρ hρ T v = ∫ g, ρ g⁻¹ (T (π g v)) ∂(haarProb G)`,

which *is* an intertwiner: `averageOperator … ∘ π g = ρ g ∘ averageOperator …`. This is the tool the
Schur orthogonality relations run on, and it is the exact analogue for compact groups of the finite
average `|G|⁻¹ ∑ g, ρ g⁻¹ ∘ T ∘ π g` behind Mathlib's Maschke theorem
(`LinearMap.sumOfConjugates`), with the Haar integral in place of the finite sum.

Only strong continuity is assumed: each orbit `g ↦ π g v` is continuous, as for the translation
actions on `L²` and Sobolev spaces of sections, which are not continuous in the operator norm. The
average is therefore taken vector by vector, as the Haar integral of the continuous orbit
`g ↦ ρ g⁻¹ (T (π g v))` in `W`. Its continuity in `v` comes from the uniform boundedness of the
action operators over the compact group
(`ContRepresentation.exists_norm_apply_le_of_isCompact_of_baire`), which also bounds the average
in operator norm (`ContRepresentation.norm_averageOperator_le`). For unitary representations
averaging does not increase the operator norm, and so it moves an operator no further from an
intertwiner than it already was (`ContRepresentation.norm_averageOperator_sub_le_of_isUnitary`).

The construction is a projection onto the intertwiners: it is linear in `T`, it fixes every
intertwiner, and — when `V = W` and `π = ρ` and `V` is finite-dimensional — it preserves the trace.
That last fact is what pins the constant `d⁻¹` in the first Schur orthogonality relation.

## Main definitions

* `ContRepresentation.averageOperator`: the Haar average `v ↦ ∫ g, ρ g⁻¹ (T (π g v))`.
* `ContRepresentation.averageOperatorₗ`: the same, bundled as a linear map in `T`.
* `ContRepresentation.averageIntertwiner`: the average packaged as a term of Mathlib's
  `ContIntertwiningMap π ρ`.

## Main statements

* `ContRepresentation.apply_averageOperator_apply`: applying a continuous linear map `φ` to
  `averageOperator π hπ ρ hρ T v` is the Haar integral of `φ (ρ g⁻¹ (T (π g v)))`; that is, `φ`
  passes through the integral defining the average.
* `ContRepresentation.averageOperator_comp`: the average intertwines `π` with `ρ`.
* `ContRepresentation.averageOperator_eq_self`: the average fixes an operator that already
  intertwines, so `averageOperator` is idempotent
  (`ContRepresentation.averageOperator_averageOperator`).
* `ContRepresentation.norm_averageOperator_le`: the operator norm of the average is at most
  `‖T‖` times the bounds of the two actions; for unitary representations it is at most `‖T‖`
  (`ContRepresentation.norm_averageOperator_le_of_isUnitary`).
* `ContRepresentation.exists_norm_averageOperator_le` and
  `ContRepresentation.exists_norm_averageOperator_sub_le`: for strongly continuous representations
  averaging is bounded in operator norm, and increases the distance of an operator to an
  intertwiner at most by a constant factor. In particular it is continuous in operator norm
  (`ContRepresentation.continuous_averageOperator`).
* `ContRepresentation.trace_averageOperator`: averaging a self-map of a finite-dimensional
  representation preserves the trace.
* `ContRepresentation.inner_matrixCoeffLp_eq_inner_averageOperator`: the `L²` inner product
  of two matrix coefficients is a matrix entry of the average of a **rank-one** operator. This is
  the identity that turns Schur orthogonality into a statement about intertwiners.
* `ContRepresentation.schur_orthogonality_distinct`: **the second Schur orthogonality
  relation.** If there is no nonzero continuous intertwiner `π → ρ`, every matrix coefficient of `π`
  is `L²`-orthogonal to every matrix coefficient of `ρ`.
* `ContRepresentation.integral_mul_eq_zero_of_forall_intertwiner_eq_zero`: the dual form of the
  second Schur orthogonality relation for arbitrary continuous linear forms, with no inner product,
  unitarity, or finite-dimensionality assumption.

Schur's lemma itself is not used here: `schur_orthogonality_distinct` takes the vanishing of the
intertwiner space as a hypothesis, which is precisely what Schur's lemma supplies for inequivalent
irreducibles.

The mathematical development follows Daniel Bump, *Lie Groups*, second edition, Chapter 2. The
averaging of operators between strongly continuous representations, with its operator-norm bound,
is the averaging step of M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*,
Ann. of Math. 87 (1968), §5.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

open TauCeti

namespace ContRepresentation

section CompactGroup

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The pointwise bound `‖ρ g⁻¹ (T (π g v))‖ ≤ Cρ * ‖T‖ * Cπ * ‖v‖` on the integrand of the
averaging construction, from bounds `Cπ` and `Cρ` on the two actions. -/
private theorem norm_apply_le (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W)
    {Cπ Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hCπ : ∀ g v, ‖π g v‖ ≤ Cπ * ‖v‖) (hCρ : ∀ g w, ‖ρ g w‖ ≤ Cρ * ‖w‖)
    (T : V →L[𝕜] W) (v : V) (g : G) :
    ‖ρ g⁻¹ (T (π g v))‖ ≤ Cρ * ‖T‖ * Cπ * ‖v‖ :=
  calc ‖ρ g⁻¹ (T (π g v))‖ ≤ Cρ * ‖T (π g v)‖ := hCρ g⁻¹ _
    _ ≤ Cρ * (‖T‖ * ‖π g v‖) := by gcongr; exact T.le_opNorm _
    _ ≤ Cρ * (‖T‖ * (Cπ * ‖v‖)) := by gcongr; exact hCπ g v
    _ = Cρ * ‖T‖ * Cπ * ‖v‖ := by ring

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedSpace ℝ W] [CompleteSpace W]

variable (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (ρ : ContRepresentation 𝕜 G W) (hρ : ∀ w, Continuous fun g ↦ ρ g w)

/-- The orbit `g ↦ ρ g⁻¹ (T (π g v))` that the averaging construction integrates, as a continuous
map on the group. Its continuity uses the joint continuity of the strongly continuous action `ρ` on
the Banach space `W` (`ContRepresentation.continuous_apply_prod`). -/
private noncomputable def conjOrbit (T : V →L[𝕜] W) (v : V) : C(G, W) where
  toFun g := ρ g⁻¹ (T (π g v))
  continuous_toFun :=
    (continuous_apply_prod hρ).comp (continuous_inv.prodMk (T.continuous.comp (hπ v)))

/-- The orbit integrated by the averaging construction, evaluated at a group element. This is the
unfolding lemma that keeps the proofs below from reaching through `conjOrbit`'s definition. -/
@[simp]
private theorem conjOrbit_apply (T : V →L[𝕜] W) (v : V) (g : G) :
    conjOrbit π hπ ρ hρ T v g = ρ g⁻¹ (T (π g v)) :=
  rfl

include hπ hρ in
/-- The integrand is bounded by a constant times `‖T‖ * ‖v‖`: the action operators of a strongly
continuous representation of a compact group are uniformly bounded. -/
private theorem exists_norm_conjOrbit_le :
    ∃ C, 0 ≤ C ∧ ∀ (T : V →L[𝕜] W) (v : V), ‖conjOrbit π hπ ρ hρ T v‖ ≤ C * ‖T‖ * ‖v‖ := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  obtain ⟨Cπ, hCπ0, hCπ⟩ := exists_norm_apply_le_of_isCompact_of_baire hπ isCompact_univ
  obtain ⟨Cρ, hCρ0, hCρ⟩ := exists_norm_apply_le_of_isCompact_of_baire hρ isCompact_univ
  refine ⟨Cρ * Cπ, by positivity, fun T v ↦ ?_⟩
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun g ↦ ?_
  calc ‖ρ g⁻¹ (T (π g v))‖ ≤ Cρ * ‖T‖ * Cπ * ‖v‖ :=
        norm_apply_le π ρ hCρ0 (fun g v ↦ hCπ g (Set.mem_univ g) v)
          (fun g w ↦ hCρ g (Set.mem_univ g) w) T v g
    _ = Cρ * Cπ * ‖T‖ * ‖v‖ := by ring

variable [MeasurableSpace G] [BorelSpace G] [SMulCommClass ℝ 𝕜 W]

/-- The **Haar average of an operator over a pair of representations**, the operator
`v ↦ ∫ g, ρ g⁻¹ (T (π g v)) ∂(haarProb G)`. It always intertwines `π` with `ρ`
(`ContRepresentation.averageOperator_comp`).

The representations need only be strongly continuous. The integral is taken in the Banach space
`W` one vector at a time, and the average is continuous by the uniform boundedness of the action
operators over the compact group. -/
noncomputable def averageOperator (T : V →L[𝕜] W) : V →L[𝕜] W :=
  LinearMap.mkContinuousOfExistsBound
    { toFun v := haarAverage G (𝕜 := 𝕜) (conjOrbit π hπ ρ hρ T v)
      map_add' v w := by
        rw [← map_add]
        congr 1
        ext g
        simp
      map_smul' c v := by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext g
        simp }
    (by
      obtain ⟨C, -, hC⟩ := exists_norm_conjOrbit_le π hπ ρ hρ
      exact ⟨C * ‖T‖, fun v ↦ (norm_haarAverage_apply_le G _).trans (hC T v)⟩)

/-- The average as the Haar average of the orbit `conjOrbit`. -/
private theorem averageOperator_apply_eq_haarAverage (T : V →L[𝕜] W) (v : V) :
    averageOperator π hπ ρ hρ T v = haarAverage G (𝕜 := 𝕜) (conjOrbit π hπ ρ hρ T v) :=
  rfl

/-- The average of an operator, evaluated at a vector. -/
theorem averageOperator_apply (T : V →L[𝕜] W) (v : V) :
    averageOperator π hπ ρ hρ T v = ∫ g, ρ g⁻¹ (T (π g v)) ∂haarProb G := by
  rw [averageOperator_apply_eq_haarAverage, haarAverage_apply]
  simp only [conjOrbit_apply]

/-- Applying a continuous linear map `φ` to `averageOperator π hπ ρ hρ T v` is the Haar integral
of `φ (ρ g⁻¹ (T (π g v)))`; that is, `φ` passes through the integral defining the average. -/
theorem apply_averageOperator_apply {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedSpace ℝ U] [SMulCommClass ℝ 𝕜 U] [CompleteSpace U] (φ : W →L[𝕜] U)
    (T : V →L[𝕜] W) (v : V) :
    φ (averageOperator π hπ ρ hρ T v) = ∫ g, φ (ρ g⁻¹ (T (π g v))) ∂haarProb G := by
  rw [averageOperator_apply_eq_haarAverage, ← φ.haarAverage_comp_comm (G := G), haarAverage_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, conjOrbit_apply]

variable {π hπ ρ hρ} in
/-- Post-composition by a continuous intertwiner commutes with Haar averaging. -/
theorem _root_.ContIntertwiningMap.comp_averageOperator {U : Type*} [NormedAddCommGroup U]
    [NormedSpace 𝕜 U] [NormedSpace ℝ U] [SMulCommClass ℝ 𝕜 U] [CompleteSpace U]
    {σ : ContRepresentation 𝕜 G U} (D : ContIntertwiningMap ρ σ)
    (hσ : ∀ u, Continuous fun g ↦ σ g u) (T : V →L[𝕜] W) :
    D.toContinuousLinearMap.comp (averageOperator π hπ ρ hρ T) =
      averageOperator π hπ σ hσ (D.toContinuousLinearMap.comp T) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, apply_averageOperator_apply]
  rw [averageOperator_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ D.isIntertwining g⁻¹ (T (π g v)))

/-! ### Linearity in the averaged operator -/

@[simp]
theorem averageOperator_zero : averageOperator π hπ ρ hρ 0 = 0 := by
  ext v
  simp [averageOperator_apply]

@[simp]
theorem averageOperator_add (T₁ T₂ : V →L[𝕜] W) :
    averageOperator π hπ ρ hρ (T₁ + T₂)
      = averageOperator π hπ ρ hρ T₁ + averageOperator π hπ ρ hρ T₂ := by
  ext v
  simp only [averageOperator_apply_eq_haarAverage, add_apply, ← map_add]
  congr 1
  ext g
  simp

@[simp]
theorem averageOperator_smul (c : 𝕜) (T : V →L[𝕜] W) :
    averageOperator π hπ ρ hρ (c • T) = c • averageOperator π hπ ρ hρ T := by
  ext v
  simp only [averageOperator_apply_eq_haarAverage, smul_apply, ← map_smul]
  congr 1
  ext g
  simp

/-- Haar averaging over a pair of representations, bundled as a linear map in the averaged
operator. Bundling supplies the remaining additive identities (`map_neg`,
`map_sum`) through the `LinearMap` API. -/
noncomputable def averageOperatorₗ : (V →L[𝕜] W) →ₗ[𝕜] V →L[𝕜] W where
  toFun := averageOperator π hπ ρ hρ
  map_add' := averageOperator_add π hπ ρ hρ
  map_smul' := averageOperator_smul π hπ ρ hρ

@[simp]
theorem averageOperatorₗ_apply (T : V →L[𝕜] W) :
    averageOperatorₗ π hπ ρ hρ T = averageOperator π hπ ρ hρ T :=
  (rfl)

@[simp]
theorem averageOperator_sub (T₁ T₂ : V →L[𝕜] W) :
    averageOperator π hπ ρ hρ (T₁ - T₂)
      = averageOperator π hπ ρ hρ T₁ - averageOperator π hπ ρ hρ T₂ :=
  map_sub (averageOperatorₗ π hπ ρ hρ) T₁ T₂

/-! ### The average is an intertwiner

The proof is the same shape as the invariance half of Weyl's unitarian trick: the orbit of `π h v`
is the orbit of `v` translated on the right by `h` and then moved by `ρ h`, and the Haar average
commutes with `ρ h` and does not see the translation. -/

omit [MeasurableSpace G] [BorelSpace G] [SMulCommClass ℝ 𝕜 W] in
/-- The orbit of `π h v` is the orbit of `v`, translated on the right by `h` and moved by `ρ h`:
`ρ g⁻¹ (T (π g (π h v))) = ρ h (ρ (g * h)⁻¹ (T (π (g * h) v)))`. -/
private theorem conjOrbit_apply_apply (T : V →L[𝕜] W) (h : G) (v : V) :
    conjOrbit π hπ ρ hρ T (π h v)
      = (ContinuousMap.ofClass (ρ h)).comp
          ((conjOrbit π hπ ρ hρ T v).comp (ContinuousMap.mulRight h)) := by
  ext g
  simp only [conjOrbit_apply, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
    ContinuousMap.coe_mulRight, mul_inv_rev, map_mul ρ, map_mul π, mul_apply_eq_comp]
  rw [← ContinuousLinearMap.comp_apply (ρ h) (ρ h⁻¹), comp_inv_self, ContinuousLinearMap.id_apply]

/-- The intertwining identity, applied to a vector, in the shape of Mathlib's
`ContIntertwiningMap.isIntertwining`. -/
theorem averageOperator_isIntertwining (T : V →L[𝕜] W) (g : G) (v : V) :
    averageOperator π hπ ρ hρ T (π g v) = ρ g (averageOperator π hπ ρ hρ T v) := by
  rw [averageOperator_apply_eq_haarAverage, averageOperator_apply_eq_haarAverage,
    conjOrbit_apply_apply, ContinuousLinearMap.haarAverage_comp_comm, haarAverage_comp_mulRight]

/-- **The Haar average of an operator intertwines the two representations.** -/
theorem averageOperator_comp (T : V →L[𝕜] W) (g : G) : (averageOperator π hπ ρ hρ T).comp (π g)
      = (ρ g).comp (averageOperator π hπ ρ hρ T) :=
  ContinuousLinearMap.ext (averageOperator_isIntertwining π hπ ρ hρ T g)

/-- The Haar average of an operator, packaged as a term of Mathlib's `ContIntertwiningMap`. -/
noncomputable def averageIntertwiner (T : V →L[𝕜] W) : ContIntertwiningMap π ρ where
  __ := averageOperator π hπ ρ hρ T
  isIntertwining' g := averageOperator_comp π hπ ρ hρ T g

@[simp]
theorem toContinuousLinearMap_averageIntertwiner (T : V →L[𝕜] W) :
    (averageIntertwiner π hπ ρ hρ T).toContinuousLinearMap = averageOperator π hπ ρ hρ T :=
  (rfl)

/-- The bundled average, evaluated at a vector. -/
@[simp]
theorem averageIntertwiner_apply (T : V →L[𝕜] W) (v : V) :
    averageIntertwiner π hπ ρ hρ T v = averageOperator π hπ ρ hρ T v :=
  (rfl)

/-! ### Averaging is a projection onto the intertwiners -/

/-- **Averaging fixes an operator that already intertwines.** Each orbit is then constant, and
normalized Haar measure has total mass one. -/
theorem averageOperator_eq_self (T : V →L[𝕜] W) (hT : ∀ g : G, T.comp (π g) = (ρ g).comp T) :
    averageOperator π hπ ρ hρ T = T := by
  ext v
  have hconst : conjOrbit π hπ ρ hρ T v = ContinuousMap.const G (T v) := by
    ext g
    rw [conjOrbit_apply, ← ContinuousLinearMap.comp_apply T (π g), hT g,
      ContinuousLinearMap.comp_apply, ContinuousMap.const_apply]
    exact Representation.inv_self_apply ρ.toRepresentation g (T v)
  rw [averageOperator_apply_eq_haarAverage, hconst, haarAverage_const]

/-- Averaging fixes every continuous intertwiner. -/
@[simp]
theorem averageOperator_toContinuousLinearMap (f : ContIntertwiningMap π ρ) :
    averageOperator π hπ ρ hρ f.toContinuousLinearMap = f.toContinuousLinearMap :=
  averageOperator_eq_self π hπ ρ hρ _ f.isIntertwining'

/-- Averaging is idempotent: it is a projection of the operators onto the intertwiners. -/
@[simp]
theorem averageOperator_averageOperator (T : V →L[𝕜] W) :
    averageOperator π hπ ρ hρ (averageOperator π hπ ρ hρ T) = averageOperator π hπ ρ hρ T :=
  averageOperator_eq_self π hπ ρ hρ _ (averageOperator_comp π hπ ρ hρ T)

/-! ### The operator norm of the average -/

/-- **The operator norm of the average.** If the action operators are bounded in norm by `Cπ`
and `Cρ`, then averaging multiplies the operator norm by at most `Cρ * Cπ`. -/
theorem norm_averageOperator_le {Cπ Cρ : ℝ} (hCπ : ∀ g, ‖(π g : V →L[𝕜] V)‖ ≤ Cπ)
    (hCρ : ∀ g, ‖(ρ g : W →L[𝕜] W)‖ ≤ Cρ) (T : V →L[𝕜] W) :
    ‖averageOperator π hπ ρ hρ T‖ ≤ Cρ * ‖T‖ * Cπ := by
  have hCπ0 : 0 ≤ Cπ := (norm_nonneg _).trans (hCπ 1)
  have hCρ0 : 0 ≤ Cρ := (norm_nonneg _).trans (hCρ 1)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [averageOperator_apply_eq_haarAverage]
  refine (norm_haarAverage_apply_le G _).trans ((ContinuousMap.norm_le _ (by positivity)).2 ?_)
  exact norm_apply_le π ρ hCρ0 (fun g v ↦ (π g).le_of_opNorm_le (hCπ g) v)
    (fun g w ↦ (ρ g).le_of_opNorm_le (hCρ g) w) T v

/-- **Averaging is bounded in operator norm.** For strongly continuous representations `π` and `ρ`
there is a constant `C`, independent of the operator, with `‖∫ ρ g⁻¹ T π g‖ ≤ C ‖T‖`. -/
theorem exists_norm_averageOperator_le :
    ∃ C, 0 ≤ C ∧ ∀ T : V →L[𝕜] W, ‖averageOperator π hπ ρ hρ T‖ ≤ C * ‖T‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_conjOrbit_le π hπ ρ hρ
  refine ⟨C, hC0, fun T ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  rw [averageOperator_apply_eq_haarAverage]
  exact (norm_haarAverage_apply_le G _).trans (hC T v)

/-- **Averaging is continuous in operator norm.** For strongly continuous representations, the Haar
average of `T` depends continuously on `T` in the operator norm. In particular operators tending to
an intertwiner have averages tending to it. -/
theorem continuous_averageOperator : Continuous (averageOperator π hπ ρ hρ) := by
  obtain ⟨C, -, hC⟩ := exists_norm_averageOperator_le π hπ ρ hρ
  exact AddMonoidHomClass.continuous_of_bound (averageOperatorₗ π hπ ρ hρ) C hC

/-- **Averaging and the distance to the intertwiners.** For strongly continuous representations
there is a constant `C` such that the average of every operator `T` is at distance at most
`C ‖T - S‖` from every continuous intertwiner `S`. For unitary representations one can take `C = 1`
(`ContRepresentation.norm_averageOperator_sub_le_of_isUnitary`). -/
theorem exists_norm_averageOperator_sub_le :
    ∃ C, 0 ≤ C ∧ ∀ (T : V →L[𝕜] W) (S : ContIntertwiningMap π ρ),
      ‖averageOperator π hπ ρ hρ T - S.toContinuousLinearMap‖ ≤
        C * ‖T - S.toContinuousLinearMap‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_averageOperator_le π hπ ρ hρ
  refine ⟨C, hC0, fun T S ↦ ?_⟩
  simpa only [averageOperator_sub, averageOperator_toContinuousLinearMap] using
    hC (T - S.toContinuousLinearMap)

end CompactGroup

section Unitary

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]
  [CompleteSpace W]

variable (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (ρ : ContRepresentation 𝕜 G W) (hρ : ∀ w, Continuous fun g ↦ ρ g w)

/-- **Averaging over unitary representations does not increase the operator norm.** -/
theorem norm_averageOperator_le_of_isUnitary (hπu : IsUnitary π) (hρu : IsUnitary ρ)
    (T : V →L[𝕜] W) : ‖averageOperator π hπ ρ hρ T‖ ≤ ‖T‖ := by
  simpa using norm_averageOperator_le π hπ ρ hρ hπu.norm_le_one hρu.norm_le_one T

/-- **Averaging moves an operator no further from an intertwiner.** For unitary representations,
the average of `T` is at least as close to every intertwiner `S` as `T` is, since the average of
`T - S` is the average of `T` minus `S`. -/
theorem norm_averageOperator_sub_le_of_isUnitary (hπu : IsUnitary π) (hρu : IsUnitary ρ)
    (T : V →L[𝕜] W) (S : ContIntertwiningMap π ρ) :
    ‖averageOperator π hπ ρ hρ T - S.toContinuousLinearMap‖ ≤ ‖T - S.toContinuousLinearMap‖ := by
  calc ‖averageOperator π hπ ρ hρ T - S.toContinuousLinearMap‖
      = ‖averageOperator π hπ ρ hρ (T - S.toContinuousLinearMap)‖ := by
        rw [averageOperator_sub, averageOperator_toContinuousLinearMap]
    _ ≤ ‖T - S.toContinuousLinearMap‖ := norm_averageOperator_le_of_isUnitary π hπ ρ hρ hπu hρu _

end Unitary

section SelfAverage

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [CompleteSpace V]

variable (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)

/-- Averaging the identity over a single representation returns the identity. -/
@[simp]
theorem averageOperator_id :
    averageOperator π hπ π hπ (ContinuousLinearMap.id 𝕜 V) = ContinuousLinearMap.id 𝕜 V :=
  averageOperator_eq_self π hπ π hπ _ fun g ↦ by
    rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

end SelfAverage

section Trace

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

variable (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)

/-- Completeness of `V` is not an extra hypothesis on the trace results below: a finite-dimensional
normed space over an `RCLike` field is already complete. Mathlib keeps
`FiniteDimensional.completeSpace`
out of the global instance set, so it is installed here as a local instance instead. -/
local instance completeSpace_of_finiteDimensional : CompleteSpace V :=
  FiniteDimensional.completeSpace 𝕜 V

/-- In finite dimensions the conjugates `π g⁻¹ ∘ T ∘ π g` form a family continuous in the operator
norm, since strong and operator-norm continuity agree there (`continuous_clm_apply`). -/
private noncomputable def conjFamily (T : V →L[𝕜] V) : C(G, V →L[𝕜] V) where
  toFun g := (π g⁻¹).comp (T.comp (π g))
  continuous_toFun := continuous_clm_apply.2 fun v ↦ (conjOrbit π hπ π hπ T v).continuous

/-- In finite dimensions the average is the Haar average of the operator-valued family of
conjugates. -/
private theorem averageOperator_eq_haarAverage_conjFamily (T : V →L[𝕜] V) :
    averageOperator π hπ π hπ T = haarAverage G (𝕜 := 𝕜) (conjFamily π hπ T) := by
  ext v
  rw [averageOperator_apply_eq_haarAverage, ← ContinuousLinearMap.apply_apply (𝕜 := 𝕜) v,
    ← ContinuousLinearMap.haarAverage_comp_comm]
  refine congrArg _ (ContinuousMap.ext fun g ↦ ?_)
  simp [conjFamily]

omit [MeasurableSpace G] [BorelSpace G] [SMulCommClass ℝ 𝕜 V] in
/-- Conjugation does not change the trace, so each value of the family has the trace of `T`.
The conjugating unit is the action of `g⁻¹`, viewed through `Representation.asGroupHom`. -/
private theorem trace_conjFamily (T : V →L[𝕜] V) (g : G) :
    LinearMap.trace 𝕜 V (conjFamily π hπ T g : V →ₗ[𝕜] V)
      = LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V) := by
  have hconj : ((conjFamily π hπ T g : V →L[𝕜] V) : V →ₗ[𝕜] V)
      = ↑(π.toRepresentation.asGroupHom g⁻¹) * (T : V →ₗ[𝕜] V)
        * ↑(π.toRepresentation.asGroupHom g⁻¹)⁻¹ := by
    ext v
    simp [conjFamily, ← map_inv, Representation.asGroupHom_apply,
      ContRepresentation.toMonoidHom_apply]
  rw [hconj, LinearMap.trace_conj]

/-- **Averaging preserves the trace.** In finite dimensions each conjugate `π g⁻¹ ∘ T ∘ π g` has the
trace of `T`, and averaging a constant returns that constant. This is what fixes the normalizing
factor `(dim V)⁻¹` in the first Schur orthogonality relation. -/
theorem trace_averageOperator (T : V →L[𝕜] V) :
    LinearMap.trace 𝕜 V (averageOperator π hπ π hπ T : V →ₗ[𝕜] V)
      = LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V) := by
  have hconst : (ContinuousMap.ofClass (traceCLM 𝕜 V)).comp (conjFamily π hπ T)
      = ContinuousMap.const G (LinearMap.trace 𝕜 V (T : V →ₗ[𝕜] V)) :=
    ContinuousMap.ext fun g ↦ by
      rw [ContinuousMap.comp_apply]
      exact (traceCLM_apply _).trans (trace_conjFamily π hπ T g)
  have h := (traceCLM 𝕜 V).haarAverage_comp_comm (G := G) (conjFamily π hπ T)
  rw [hconst, haarAverage_const] at h
  rw [← traceCLM_apply, averageOperator_eq_haarAverage_conjFamily, ← h]

end Trace


section InnerAverage

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]
  [CompleteSpace W]

variable (π : ContRepresentation 𝕜 G V) (hπ : ∀ v, Continuous fun g ↦ π g v)
  (ρ : ContRepresentation 𝕜 G W) (hρ : ∀ w, Continuous fun g ↦ ρ g w)

/-- A matrix entry of the averaged operator is the Haar integral of the matrix entries of the
integrand. -/
theorem inner_averageOperator (T : V →L[𝕜] W) (v : V) (w : W) :
    ⟪w, averageOperator π hπ ρ hρ T v⟫_𝕜 = ∫ g, ⟪w, ρ g⁻¹ (T (π g v))⟫_𝕜 ∂haarProb G := by
  simpa only [innerSL_apply_apply] using
    apply_averageOperator_apply π hπ ρ hρ (innerSL 𝕜 w) T v

/-- For a **unitary** `ρ` the inverse action can be moved to the other side of the inner product,
which is the form the matrix-coefficient computation needs. -/
theorem inner_averageOperator_of_isUnitary (hunitary : IsUnitary ρ) (T : V →L[𝕜] W)
    (v : V) (w : W) :
    ⟪w, averageOperator π hπ ρ hρ T v⟫_𝕜 = ∫ g, ⟪ρ g w, T (π g v)⟫_𝕜 ∂haarProb G := by
  rw [inner_averageOperator π hπ ρ hρ T v w]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  -- `integral_congr_ae` leaves the two integrands applied but unreduced.
  beta_reduce
  rw [hunitary.inner_map_right g⁻¹ w (T (π g v)), inv_inv]

end InnerAverage

section Orthogonality

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedSpace ℝ W] [SMulCommClass ℝ 𝕜 W]
  [CompleteSpace W]

variable (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
  (ρ : ContRepresentation 𝕜 G W) (hρ : Continuous ρ)

include hπ hρ

/-- **The `L²` inner product of two matrix coefficients is a matrix entry of an averaged rank-one
operator.** For the rank-one operator `InnerProductSpace.rankOne 𝕜 w' w = ⟪w, ·⟫ • w'` the
integrand `⟪ρ g v', T (π g v)⟫` is exactly the pointwise product
`⟪ρ g v', w'⟫ · conj ⟪π g v, w⟫` computed by
`ContRepresentation.inner_matrixCoeffLp`.

This is the identity that reduces Schur orthogonality to a statement about the intertwiner space:
the operator on the right is an intertwiner `π → ρ` by
`ContRepresentation.averageOperator_comp`. -/
theorem inner_matrixCoeffLp_eq_inner_averageOperator (hunitary : IsUnitary ρ)
    (v w : V) (v' w' : W) :
    ⟪matrixCoeffLp π hπ v w, matrixCoeffLp ρ hρ v' w'⟫_𝕜
      = ⟪v', averageOperator π (fun _ ↦ hπ.clm_apply continuous_const) ρ
      (fun _ ↦ hρ.clm_apply continuous_const) (InnerProductSpace.rankOne 𝕜 w' w) v⟫_𝕜 := by
  rw [inner_matrixCoeffLp π hπ ρ hρ v w v' w',
    inner_averageOperator_of_isUnitary π (fun _ ↦ hπ.clm_apply continuous_const) ρ
      (fun _ ↦ hρ.clm_apply continuous_const) hunitary _ v v']
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  -- `integral_congr_ae` leaves the two integrands applied but unreduced.
  beta_reduce
  rw [InnerProductSpace.inner_right_rankOne_apply, inner_conj_symm w (π g v)]

/-- **Schur orthogonality for inequivalent representations.** If the only continuous intertwiner
`π → ρ` is zero, then every matrix coefficient of `π` is `L²`-orthogonal to every matrix
coefficient of `ρ`.

Schur's lemma is not invoked here; it is what supplies the hypothesis for a pair of inequivalent
irreducibles. Only `ρ` is required to be unitary: unitarity of `ρ` is what lets the inverse action
be moved across the inner product, and nothing in the argument constrains `π`. -/
theorem schur_orthogonality_distinct (hunitary : IsUnitary ρ)
    (hdistinct : ∀ f : ContIntertwiningMap π ρ, f.toContinuousLinearMap = 0) (v w : V) (v' w' : W) :
    ⟪matrixCoeffLp π hπ v w, matrixCoeffLp ρ hρ v' w'⟫_𝕜 = 0 := by
  have hzero : averageOperator π (fun _ ↦ hπ.clm_apply continuous_const) ρ
      (fun _ ↦ hρ.clm_apply continuous_const) (InnerProductSpace.rankOne 𝕜 w' w) = 0 := by
    simpa using hdistinct (averageIntertwiner π (fun _ ↦ hπ.clm_apply continuous_const) ρ
      (fun _ ↦ hρ.clm_apply continuous_const) (InnerProductSpace.rankOne 𝕜 w' w))
  rw [inner_matrixCoeffLp_eq_inner_averageOperator π hπ ρ hρ hunitary v w v' w', hzero]
  simp

end Orthogonality

section DualOrthogonality

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]

/-- **Dual Schur orthogonality for representations with no nonzero intertwiners.** If every
continuous intertwiner `π → ρ` is zero, then for any continuous linear forms `ℓ : V →L[𝕜] 𝕜`
and `φ : W →L[𝕜] 𝕜` and any `b : W`, `c : V`,
`∫ g, ℓ (π g c) * φ (ρ g⁻¹ b) ∂haarProb G = 0`.

Neither inner products, unitarity, irreducibility, nor finite-dimensionality is assumed; Schur's
lemma discharges `hdistinct` for inequivalent irreducibles in
`ContRepresentation.integral_mul_eq_zero`. -/
theorem integral_mul_eq_zero_of_forall_intertwiner_eq_zero (π : ContRepresentation 𝕜 G V)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (ρ : ContRepresentation 𝕜 G W)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w)
    (hdistinct : ∀ f : ContIntertwiningMap π ρ, f.toContinuousLinearMap = 0)
    (ℓ : V →L[𝕜] 𝕜) (φ : W →L[𝕜] 𝕜) (b : W) (c : V) :
    ∫ g, ℓ (π g c) * φ (ρ g⁻¹ b) ∂haarProb G = 0 := by
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  have hzero : averageOperator π hπ ρ hρ (ℓ.smulRight b) = 0 := by
    simpa [toContinuousLinearMap_averageIntertwiner] using
      hdistinct (averageIntertwiner π hπ ρ hρ (ℓ.smulRight b))
  have h := congrArg (fun T : V →L[𝕜] W ↦ φ (T c)) hzero
  rw [apply_averageOperator_apply] at h
  simpa only [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul,
    zero_apply, map_zero] using h

end DualOrthogonality

end ContRepresentation
