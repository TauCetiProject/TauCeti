/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Analysis.InnerProductSpace.Positive.MetricChange.Smooth
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import TauCeti.Geometry.Symplectic.Transport
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Analysis.InnerProductSpace.Polar.Unitary
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Commute
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.PolarCompatible
import TauCeti.Geometry.Symplectic.WittExtension

/-!
# The canonical unitary frame of a compatible complex structure

Let `(V, ω)` be a finite-dimensional symplectic vector space whose inner product is the metric
`⟪v, w⟫ = ω(v, J₀ w)` of an `ω`-compatible complex structure `J₀`. Every other `ω`-compatible
complex structure `J` has its own metric `g_J(v, w) = ω(v, J w)`. Its Riesz operator for the inner
product of `V` is `P = -J₀ J`
(`TauCeti.SymplecticForm.continuousLinearMapOfBilin_associatedBilinForm`), and the inverse square
root

`Ψ_J = P ^ (-1/2)`

(`TauCeti.SymplecticForm.unitaryFrame`, the metric change transport
`ContinuousLinearMap.metricChangeTransport` of `g_J`) is the **unitary frame** of `J`:

* it is an isometry from `⟪·, ·⟫` to `g_J`
  (`TauCeti.SymplecticForm.Compatible.apply_unitaryFrame_apply_unitaryFrame`);
* it intertwines the two complex structures, `J Ψ_J = Ψ_J J₀`
  (`TauCeti.SymplecticForm.Compatible.apply_unitaryFrame`);
* it is a linear symplectomorphism of `(V, ω)`
  (`TauCeti.SymplecticForm.Compatible.apply_unitaryFrame_unitaryFrame`);
* it commutes with every operator that commutes with `J₀` and `J`
  (`TauCeti.SymplecticForm.Invariant.unitaryFrame_apply_of_commute`);
* it is the identity for `J = J₀` (`TauCeti.SymplecticForm.unitaryFrame_self`).

So `Ψ_J` is a symplectic isomorphism carrying `J₀` to `J`
(`TauCeti.SymplecticForm.Compatible.transport_unitaryFrameEquiv`,
`TauCeti.SymplecticForm.Compatible.isSymplectomorphism_unitaryFrameEquiv`). The intertwining
comes from the identity `J₀ P J₀⁻¹ = P⁻¹`: it shows that `J₀⁻¹ P^(1/2) J₀` is a positive operator
`S` with `S P S = 1`, and the transport is the unique such operator
(`ContinuousLinearMap.metricChangeTransport_eq_iff`).

Unlike a frame built from a choice of basis, `Ψ_J` involves no choices, and it depends smoothly
on `J` (`ContDiffOn.unitaryFrame`). Hence a `C^n` family `J_t` of compatible structures has the
`C^n` family of frames `Ψ_{J_t}`, and when `J_t` is periodic in `t` so are its frames. Along a
Hamiltonian orbit this is a unitary trivialization: it reads the loop of structures `J_t(x(t))`
in the fixed structure `J₀`, as the analysis of the asymptotic operator requires.

The inverse `Ψ_J⁻¹ = P ^ (1/2)` carries `J` to `J₀`, and it is as close to the identity as `J` is to
`J₀`: `‖Ψ_J⁻¹ - 1‖ ≤ ‖J - J₀‖`
(`TauCeti.SymplecticForm.Compatible.norm_unitaryFrameEquiv_symm_sub_one_le`). Reading a second
compatible structure `K` in the coordinates `Ψ_J⁻¹`, its inverse frame differs from the identity by
at most a multiple of `‖K - J‖`
(`TauCeti.SymplecticForm.Compatible.norm_unitaryFrameEquiv_symm_transport_sub_one_le`). These
bounds control unitary coframes near the centre of a Darboux chart.

Composed with a linear symplectomorphism (`TauCeti.SymplecticForm.exists_isSymplectomorphism`),
the unitary frame identifies any complex structure `K₀` on a real vector space, preserving and
tamed by an antisymmetric form `σ`, with an orthogonal complex structure `J₀` of the same
dimension: some isomorphism `Φ₀` has `K₀ Φ₀ = Φ₀ J₀` and pulls `σ` back to `⟪J₀ ·, ·⟫`
(`TauCeti.exists_frame_of_tame`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Section 2.5
  (compatible complex structures and the polar decomposition of symplectic matrices).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  Section 3.1 (unitary trivializations).
-/

public section

noncomputable section

open InnerProductSpace Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J J₀ : AlmostComplexStructure V}

local postfix:1024 "♯" => continuousLinearMapOfBilin (𝕜 := ℝ)

variable (ω J) in
/-- The **unitary frame** of a complex structure `J`: the inverse square root of the Riesz
operator, for the inner product of `V`, of the metric `ω(·, J ·)`. For an `ω`-compatible `J` it is
an isometry from the inner product of `V` to `ω(·, J ·)`; when the inner product is the metric of
a compatible `J₀`, it is a symplectomorphism carrying `J₀` to `J`. -/
def unitaryFrame : V →L[ℝ] V :=
  (ω.associatedBilinForm J).toContinuousBilinearMap.metricChangeTransport

/-- Unfolding `TauCeti.SymplecticForm.unitaryFrame`. -/
theorem unitaryFrame_def :
    ω.unitaryFrame J = (ω.associatedBilinForm J).toContinuousBilinearMap.metricChangeTransport :=
  (rfl)

/-- The metric `ω(·, J ·)` of a compatible structure has a strictly positive Riesz operator. -/
theorem Compatible.isStrictlyPositive_continuousLinearMapOfBilin (hJ : ω.Compatible J) :
    IsStrictlyPositive (ω.associatedBilinForm J).toContinuousBilinearMap♯ :=
  isStrictlyPositive_continuousLinearMapOfBilin_iff.2
    ⟨fun u v ↦ hJ.associatedBilinForm_apply_swap u v, fun _ hv ↦ hJ.associated_pos hv⟩

/-- The unitary frame of a compatible structure is an isometry from the inner product of `V` to
the metric `ω(·, J ·)`. -/
@[simp]
theorem Compatible.apply_unitaryFrame_apply_unitaryFrame (hJ : ω.Compatible J) (u v : V) :
    ω (ω.unitaryFrame J u) (J (ω.unitaryFrame J v)) = ⟪u, v⟫ :=
  ContinuousLinearMap.apply_metricChangeTransport_metricChangeTransport
    hJ.isStrictlyPositive_continuousLinearMapOfBilin u v

/-- If the inner product of `V` is the metric `ω(·, J₀ ·)`, the Riesz operator of the metric
`ω(·, J ·)` of a `J`-invariant `ω` is `-J₀ J`. -/
theorem continuousLinearMapOfBilin_associatedBilinForm (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    (hJ : ω.Invariant J) :
    (ω.associatedBilinForm J).toContinuousBilinearMap♯ =
      -(LinearMap.toContinuousLinearMap J₀.toLinearMap *
        LinearMap.toContinuousLinearMap J.toLinearMap) := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [continuousLinearMapOfBilin_apply, LinearMap.toContinuousBilinearMap_apply,
    associatedBilinForm_apply, real_inner_comm, ← hg, hJ.associatedBilinForm_apply_swap]
  simp

/-- If the inner product of `V` is the metric `ω(·, J₀ ·)`, a `J`-invariant `ω` has `J = J₀ P` for
the Riesz operator `P` of the metric `ω(·, J ·)`. -/
private theorem toContinuousLinearMap_eq_mul_continuousLinearMapOfBilin
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hJ : ω.Invariant J) :
    LinearMap.toContinuousLinearMap J.toLinearMap =
      LinearMap.toContinuousLinearMap J₀.toLinearMap *
        (ω.associatedBilinForm J).toContinuousBilinearMap♯ := by
  simp [continuousLinearMapOfBilin_associatedBilinForm hg hJ, ← mul_assoc,
    AlmostComplexStructure.toContinuousLinearMap_mul_self]

/-- The unitary frame of the structure `J₀` whose metric is the inner product of `V` is the
identity. -/
@[simp]
theorem unitaryFrame_self (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) : ω.unitaryFrame J₀ = 1 := by
  have hJ₀ : ω.Compatible J₀ := .of_tames (invariant_of_apply_apply_eq_inner hg) fun v hv ↦
    (real_inner_self_pos.2 hv).trans_eq (hg v v).symm
  rw [unitaryFrame_def, ContinuousLinearMap.metricChangeTransport_eq_iff
    hJ₀.isStrictlyPositive_continuousLinearMapOfBilin,
    continuousLinearMapOfBilin_associatedBilinForm hg hJ₀.invariant,
    AlmostComplexStructure.toContinuousLinearMap_mul_self, neg_neg, mul_one, mul_one]
  exact ⟨zero_le_one, rfl⟩

/-- The unitary frame is `-J₀ P^(1/2) J₀` for the Riesz operator `P = -J₀ J`: conjugating by `J₀`
inverts `P`. -/
private theorem unitaryFrame_eq_neg_mul_sqrt_mul (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    (hJ : ω.Compatible J) :
    ω.unitaryFrame J =
      -(LinearMap.toContinuousLinearMap J₀.toLinearMap) *
        CFC.sqrt (ω.associatedBilinForm J).toContinuousBilinearMap♯ *
          LinearMap.toContinuousLinearMap J₀.toLinearMap := by
  set A := LinearMap.toContinuousLinearMap J₀.toLinearMap
  set B := LinearMap.toContinuousLinearMap J.toLinearMap
  set h := (ω.associatedBilinForm J).toContinuousBilinearMap
  have hH := hJ.isStrictlyPositive_continuousLinearMapOfBilin
  have hP : h♯ = -(A * B) := continuousLinearMapOfBilin_associatedBilinForm hg hJ.invariant
  have hAA : A * A = -1 := AlmostComplexStructure.toContinuousLinearMap_mul_self J₀
  have hBB : B * B = -1 := AlmostComplexStructure.toContinuousLinearMap_mul_self J
  set T := h.metricChangeTransport
  set R := CFC.sqrt h♯
  have hRT : R * T = 1 := ContinuousLinearMap.sqrt_mul_metricChangeTransport hH
  have hTR : T * R = 1 := ContinuousLinearMap.metricChangeTransport_mul_sqrt hH
  -- `T * T` is the inverse `-(B * A)` of `h♯ = -(A * B)`.
  have hTT : T * T = -(B * A) := by
    have h2 : h♯ * -(B * A) = 1 := by
      rw [hP, show -(A * B) * -(B * A) = A * (B * B) * A by noncomm_ring, hBB]
      simp [hAA]
    rw [← mul_one (T * T), ← h2, ← mul_assoc,
      ContinuousLinearMap.metricChangeTransport_mul_self_mul hH, one_mul]
  have hstar : star A = -A := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ω.adjoint_eq_neg_of_forall_inner_apply_eq (inner_apply_left_eq_of_apply_apply_eq_inner hg)
  have hpos := star_left_conjugate_nonneg (CFC.sqrt_nonneg h♯) A
  rw [hstar] at hpos
  rw [unitaryFrame_def, ContinuousLinearMap.metricChangeTransport_eq_iff hH]
  refine ⟨hpos, ?_⟩
  -- `A h♯ A = B A = T⁻²`, and `R T T R = 1`.
  have hJP : B = A * h♯ := toContinuousLinearMap_eq_mul_continuousLinearMapOfBilin hg hJ.invariant
  have hAPA : A * h♯ * A = B * A := by rw [hJP]
  calc -A * R * A * h♯ * (-A * R * A)
      = A * R * (A * h♯ * A) * R * A := by noncomm_ring
    _ = -(A * (R * T) * (T * R) * A) := by
        rw [hAPA, ← neg_neg (B * A), ← hTT]
        noncomm_ring
    _ = 1 := by simp [hRT, hTR, hAA]

/-- **The unitary frame intertwines the complex structures**: `J Ψ_J = Ψ_J J₀`, when the inner
product of `V` is the metric `ω(·, J₀ ·)`. -/
theorem Compatible.apply_unitaryFrame (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hJ : ω.Compatible J)
    (v : V) : J (ω.unitaryFrame J v) = ω.unitaryFrame J (J₀ v) := by
  have hH := hJ.isStrictlyPositive_continuousLinearMapOfBilin
  have hAA := AlmostComplexStructure.toContinuousLinearMap_mul_self J₀
  have hRT := ContinuousLinearMap.sqrt_mul_metricChangeTransport hH
  have hΨ := unitaryFrame_eq_neg_mul_sqrt_mul hg hJ
  rw [← unitaryFrame_def] at hRT
  -- Both sides are `J₀ R` for `R = P^(1/2)`: `J = J₀ P = J₀ R R` and `R Ψ = 1`, while
  -- `Ψ J₀ = J₀ R` by the formula `Ψ = -J₀ R J₀`.
  have hL : LinearMap.toContinuousLinearMap J.toLinearMap * ω.unitaryFrame J =
      LinearMap.toContinuousLinearMap J₀.toLinearMap *
        CFC.sqrt (ω.associatedBilinForm J).toContinuousBilinearMap♯ := by
    rw [toContinuousLinearMap_eq_mul_continuousLinearMapOfBilin hg hJ.invariant]
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self _ hH.nonneg]
    rw [mul_assoc, mul_assoc, hRT, mul_one]
  have hR : ω.unitaryFrame J * LinearMap.toContinuousLinearMap J₀.toLinearMap =
      LinearMap.toContinuousLinearMap J₀.toLinearMap *
        CFC.sqrt (ω.associatedBilinForm J).toContinuousBilinearMap♯ := by
    simp [hΨ, mul_assoc, hAA]
  exact congr($(hL.trans hR.symm) v)

/-- If the inner product of `V` is the metric `ω(·, J₀ ·)` and `ω` is `J`-invariant, the unitary
frame of `J` commutes with every operator that commutes with `J₀` and `J`. -/
theorem Invariant.unitaryFrame_apply_of_commute (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    (hJ : ω.Invariant J) {A : V →L[ℝ] V} (h₀ : ∀ x, A (J₀ x) = J₀ (A x))
    (h : ∀ x, A (J x) = J (A x)) (v : V) :
    ω.unitaryFrame J (A v) = A (ω.unitaryFrame J v) := by
  have hP : Commute (ω.associatedBilinForm J).toContinuousBilinearMap♯ A := by
    rw [continuousLinearMapOfBilin_associatedBilinForm hg hJ]
    refine (Commute.mul_left ?_ ?_).neg_left <;>
      exact ContinuousLinearMap.ext fun x ↦ by simp [h₀, h]
  rw [unitaryFrame_def, ContinuousLinearMap.metricChangeTransport_def]
  exact (hP.rpow_left _).apply_apply v

/-- **The unitary frame is symplectic**: `ω(Ψ_J u, Ψ_J v) = ω(u, v)`, when the inner product of `V`
is the metric `ω(·, J₀ ·)`. -/
@[simp]
theorem Compatible.apply_unitaryFrame_unitaryFrame (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    (hJ : ω.Compatible J) (u v : V) :
    ω (ω.unitaryFrame J u) (ω.unitaryFrame J v) = ω u v := by
  -- `ω(a, b) = g_J(a, -J b)` and `-J Ψ v = Ψ (-J₀ v)`.
  have h := hJ.apply_unitaryFrame_apply_unitaryFrame u (-J₀ v)
  rw [map_neg, ← hJ.apply_unitaryFrame hg, map_neg, AlmostComplexStructure.apply_apply,
    neg_neg] at h
  rw [h, inner_neg_right, ← hg, AlmostComplexStructure.apply_apply]
  simp

/-- The unitary frame of a compatible structure as a continuous linear equivalence. Its inverse is
the square root of the Riesz operator of `ω(·, J ·)`. -/
def Compatible.unitaryFrameEquiv (hJ : ω.Compatible J) : V ≃L[ℝ] V :=
  (ω.associatedBilinForm J).toContinuousBilinearMap.metricChangeEquiv
    hJ.isStrictlyPositive_continuousLinearMapOfBilin

/-- The underlying map of `TauCeti.SymplecticForm.Compatible.unitaryFrameEquiv` is the unitary
frame. -/
@[simp]
theorem Compatible.coe_unitaryFrameEquiv (hJ : ω.Compatible J) :
    (hJ.unitaryFrameEquiv : V →L[ℝ] V) = ω.unitaryFrame J :=
  ContinuousLinearMap.coe_metricChangeEquiv _

@[simp]
theorem Compatible.unitaryFrameEquiv_apply (hJ : ω.Compatible J) (v : V) :
    hJ.unitaryFrameEquiv v = ω.unitaryFrame J v :=
  ContinuousLinearMap.metricChangeEquiv_apply _ v

/-- The unitary frame undoes the inverse of
`TauCeti.SymplecticForm.Compatible.unitaryFrameEquiv`. -/
@[simp]
theorem Compatible.unitaryFrame_unitaryFrameEquiv_symm_apply (hJ : ω.Compatible J) (w : V) :
    ω.unitaryFrame J (hJ.unitaryFrameEquiv.symm w) = w := by
  rw [← hJ.unitaryFrameEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse of `TauCeti.SymplecticForm.Compatible.unitaryFrameEquiv` undoes the unitary
frame. -/
@[simp]
theorem Compatible.unitaryFrameEquiv_symm_apply_unitaryFrame (hJ : ω.Compatible J) (v : V) :
    hJ.unitaryFrameEquiv.symm (ω.unitaryFrame J v) = v := by
  rw [← hJ.unitaryFrameEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The inverse of the unitary frame is the square root of the Riesz operator of
`ω(·, J ·)`. -/
theorem Compatible.coe_unitaryFrameEquiv_symm (hJ : ω.Compatible J) :
    (hJ.unitaryFrameEquiv.symm : V →L[ℝ] V) =
      CFC.sqrt (ω.associatedBilinForm J).toContinuousBilinearMap♯ :=
  ContinuousLinearMap.coe_metricChangeEquiv_symm _

/-- The unitary frame of a compatible structure is invertible. -/
theorem Compatible.isInvertible_unitaryFrame (hJ : ω.Compatible J) :
    (ω.unitaryFrame J).IsInvertible :=
  ⟨hJ.unitaryFrameEquiv, hJ.coe_unitaryFrameEquiv⟩

/-- The unitary frame is a linear symplectomorphism of `(V, ω)`. -/
theorem Compatible.isSymplectomorphism_unitaryFrameEquiv (hJ : ω.Compatible J)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) :
    IsSymplectomorphism ω ω hJ.unitaryFrameEquiv.toLinearEquiv :=
  isSymplectomorphism_iff.2 fun u v ↦ by simpa using hJ.apply_unitaryFrame_unitaryFrame hg u v

/-- The unitary frame carries `J₀` to `J`. -/
theorem Compatible.transport_unitaryFrameEquiv (hJ : ω.Compatible J)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) :
    J₀.transport hJ.unitaryFrameEquiv.toLinearEquiv = J := by
  refine AlmostComplexStructure.toLinearMap_injective (LinearMap.ext fun w ↦ ?_)
  -- This is `J Ψ = Ψ J₀` at `Ψ⁻¹ w`.
  simpa using (hJ.apply_unitaryFrame hg (hJ.unitaryFrameEquiv.symm w)).symm

/-- **The unitary frames of a smooth family of compatible structures are smooth.** If the
endomorphisms of a family `J x` of `ω`-compatible structures depend `C^n` on `x ∈ s` in the
operator norm, so do their unitary frames. -/
theorem _root_.ContDiffOn.unitaryFrame {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {s : Set P} {n : WithTop ℕ∞} {J : P → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ n (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) s)
    (hc : ∀ x ∈ s, ω.Compatible (J x)) :
    ContDiffOn ℝ n (fun x ↦ ω.unitaryFrame (J x)) s :=
  (hJ.associatedBilinForm ω).metricChangeTransport fun x hx ↦
    (hc x hx).isStrictlyPositive_continuousLinearMapOfBilin

/-- The unitary frames of a family of compatible structures are differentiable at every point
where the endomorphisms of the family are. -/
theorem _root_.DifferentiableAt.unitaryFrame {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {x : P} {J : P → AlmostComplexStructure V}
    (hJ : DifferentiableAt ℝ (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) x)
    (hc : ∀ᶠ y in 𝓝 x, ω.Compatible (J y)) :
    DifferentiableAt ℝ (fun x ↦ ω.unitaryFrame (J x)) x := by
  have hh := hJ.associatedBilinForm ω
  -- The transport is differentiable within the positive metrics, where the family lies near `x`.
  have hT := ContinuousLinearMap.contDiffOn_metricChangeTransport (E := V) (n := 1)
  have hT' := hT.differentiableOn one_ne_zero _
    hc.self_of_nhds.isStrictlyPositive_continuousLinearMapOfBilin
  exact (hT'.comp x (hh.differentiableWithinAt (s := {y | ω.Compatible (J y)})) fun y hy ↦
    Compatible.isStrictlyPositive_continuousLinearMapOfBilin hy).differentiableAt hc

/-- The unitary frames of a `C^n` family of compatible structures form a `C^n` family. -/
theorem _root_.ContDiff.unitaryFrame {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} {J : P → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap)
    (hc : ∀ x, ω.Compatible (J x)) : ContDiff ℝ n fun x ↦ ω.unitaryFrame (J x) :=
  contDiffOn_univ.1 (hJ.contDiffOn.unitaryFrame fun x _ ↦ hc x)

/-! ### The inverse of the unitary frame -/

/-- The inverse of the unitary frame intertwines the complex structures in the opposite direction:
`J₀ Ψ_J⁻¹ = Ψ_J⁻¹ J`, when the inner product of `V` is the metric `ω(·, J₀ ·)`. -/
theorem Compatible.apply_unitaryFrameEquiv_symm (hJ : ω.Compatible J)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (v : V) :
    J₀ (hJ.unitaryFrameEquiv.symm v) = hJ.unitaryFrameEquiv.symm (J v) := by
  rw [ContinuousLinearEquiv.eq_symm_apply, hJ.unitaryFrameEquiv_apply, ← hJ.apply_unitaryFrame hg,
    hJ.unitaryFrame_unitaryFrameEquiv_symm_apply]

/-- `ContinuousLinearMap.inverse` of the unitary frame of a compatible structure. This expresses
the inverse frame of a family without reference to the proofs of compatibility. -/
theorem Compatible.inverse_unitaryFrame (hJ : ω.Compatible J) :
    (ω.unitaryFrame J).inverse = hJ.unitaryFrameEquiv.symm := by
  rw [← hJ.coe_unitaryFrameEquiv, ContinuousLinearMap.inverse_equiv]

/-- The inverse unitary frame is as close to the identity as `J` is to the structure `J₀` whose
metric is the inner product. -/
theorem Compatible.norm_unitaryFrameEquiv_symm_sub_one_le (hJ : ω.Compatible J)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) :
    ‖(hJ.unitaryFrameEquiv.symm : V →L[ℝ] V) - 1‖ ≤
      ‖LinearMap.toContinuousLinearMap J.toLinearMap -
        LinearMap.toContinuousLinearMap J₀.toLinearMap‖ := by
  have hH := hJ.isStrictlyPositive_continuousLinearMapOfBilin
  have hS : (hJ.unitaryFrameEquiv.symm : V →L[ℝ] V).IsPositive := by
    rw [hJ.coe_unitaryFrameEquiv_symm]
    exact ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg _)
  have hSS (v : V) : hJ.unitaryFrameEquiv.symm (hJ.unitaryFrameEquiv.symm v) = -J₀ (J v) := by
    have h := congr($(CFC.sqrt_mul_sqrt_self _ hH.nonneg) v)
    rw [← hJ.coe_unitaryFrameEquiv_symm,
      continuousLinearMapOfBilin_associatedBilinForm hg hJ.invariant] at h
    simpa using h
  set S := hJ.unitaryFrameEquiv.symm
  set D := LinearMap.toContinuousLinearMap J.toLinearMap -
    LinearMap.toContinuousLinearMap J₀.toLinearMap
  -- `S` is a near-isometry with defect `‖D‖`: `‖S x‖² - ‖x‖² = ⟪S² x - x, x⟫ = ⟪-J₀ (D x), x⟫`.
  have hM (x : V) : |‖(S : V →L[ℝ] V).toLinearMap x‖ ^ 2 - ‖x‖ ^ 2| ≤ ‖D‖ * ‖x‖ ^ 2 := by
    have h : ‖S x‖ ^ 2 - ‖x‖ ^ 2 = ⟪-J₀ (D x), x⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearEquiv.coe_coe, ← hS.isSymmetric.apply_clm, ContinuousLinearEquiv.coe_coe,
        hSS, ← inner_sub_left]
      congr 1
      simp only [D, sub_apply, LinearMap.coe_toContinuousLinearMap', map_sub,
        AlmostComplexStructure.apply_apply]
      abel
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe, h]
    calc |⟪-J₀ (D x), x⟫| ≤ ‖-J₀ (D x)‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖D x‖ * ‖x‖ := by
        rw [norm_neg, norm_apply_eq_norm_of_apply_apply_self_eq_inner fun v ↦ hg v v]
      _ ≤ ‖D‖ * ‖x‖ * ‖x‖ := by gcongr; exact D.le_opNorm x
      _ = ‖D‖ * ‖x‖ ^ 2 := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h := (S : V →L[ℝ] V).toLinearMap.norm_operatorAbs_apply_sub_le hM v
  rwa [hS.toLinearMap.operatorAbs_eq] at h

/-- The norm of the inverse unitary frame is at most `‖J - J₀‖ + 1`. -/
theorem Compatible.norm_unitaryFrameEquiv_symm_le (hJ : ω.Compatible J)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) :
    ‖(hJ.unitaryFrameEquiv.symm : V →L[ℝ] V)‖ ≤
      ‖LinearMap.toContinuousLinearMap J.toLinearMap -
        LinearMap.toContinuousLinearMap J₀.toLinearMap‖ + 1 := by
  rw [← sub_add_cancel (hJ.unitaryFrameEquiv.symm : V →L[ℝ] V) 1]
  exact (norm_add_le _ _).trans
    (add_le_add (hJ.norm_unitaryFrameEquiv_symm_sub_one_le hg) ContinuousLinearMap.norm_id_le)

/-- The unitary frame `Ψ` is bounded by its inverse, since `Ψ = -J₀ Ψ⁻¹ J₀` and `J₀` is an
isometry. -/
theorem Compatible.norm_unitaryFrame_le (hJ : ω.Compatible J)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) :
    ‖ω.unitaryFrame J‖ ≤ ‖(hJ.unitaryFrameEquiv.symm : V →L[ℝ] V)‖ := by
  have hn := norm_apply_eq_norm_of_apply_apply_self_eq_inner (ω := ω) (J := J₀) fun v ↦ hg v v
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h : ω.unitaryFrame J v = -J₀ ((hJ.unitaryFrameEquiv.symm : V →L[ℝ] V) (J₀ v)) := by
    rw [unitaryFrame_eq_neg_mul_sqrt_mul hg hJ, hJ.coe_unitaryFrameEquiv_symm]
    simp
  rw [h, norm_neg, hn, ← hn v]
  exact ContinuousLinearMap.le_opNorm _ _

/-- The inverse of the unitary frame of `J` transports every compatible structure `K` to a
compatible structure, since it is symplectic. -/
theorem Compatible.compatible_transport_unitaryFrameEquiv_symm (hJ : ω.Compatible J)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) {K : AlmostComplexStructure V} (hK : ω.Compatible K) :
    ω.Compatible (K.transport hJ.unitaryFrameEquiv.symm.toLinearEquiv) := by
  have h := hK.transport hJ.unitaryFrameEquiv.symm.toLinearEquiv
  rwa [ContinuousLinearEquiv.toLinearEquiv_symm,
    isSymplectomorphism_iff_transport_eq.1 (hJ.isSymplectomorphism_unitaryFrameEquiv hg).symm] at h

/-- In the linear coordinates given by the unitary frame of `J`, in which `J` becomes `J₀`, the
inverse unitary frame of a second compatible structure `K` differs from the identity by at most a
multiple of `‖K - J‖`. -/
theorem Compatible.norm_unitaryFrameEquiv_symm_transport_sub_one_le (hJ : ω.Compatible J)
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) {K : AlmostComplexStructure V} (hK : ω.Compatible K) :
    ‖((hJ.compatible_transport_unitaryFrameEquiv_symm hg hK).unitaryFrameEquiv.symm : V →L[ℝ] V) -
        1‖ ≤
      ‖(hJ.unitaryFrameEquiv.symm : V →L[ℝ] V)‖ ^ 2 *
        ‖LinearMap.toContinuousLinearMap K.toLinearMap -
          LinearMap.toContinuousLinearMap J.toLinearMap‖ := by
  refine (Compatible.norm_unitaryFrameEquiv_symm_sub_one_le _ hg).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set T := hJ.unitaryFrameEquiv.symm
  set D := LinearMap.toContinuousLinearMap K.toLinearMap -
    LinearMap.toContinuousLinearMap J.toLinearMap
  have hv : J₀ v = T (J (ω.unitaryFrame J v)) := by
    rw [← hJ.apply_unitaryFrameEquiv_symm hg, hJ.unitaryFrameEquiv_symm_apply_unitaryFrame]
  have hv' : K.transport T.toLinearEquiv v = T (K (ω.unitaryFrame J v)) := by
    rw [AlmostComplexStructure.transport_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.coe_symm_toLinearEquiv, ContinuousLinearEquiv.symm_symm,
      hJ.unitaryFrameEquiv_apply]
  calc ‖(LinearMap.toContinuousLinearMap (K.transport T.toLinearEquiv).toLinearMap -
        LinearMap.toContinuousLinearMap J₀.toLinearMap) v‖
      = ‖(T : V →L[ℝ] V) (D (ω.unitaryFrame J v))‖ := by
        simp only [D, sub_apply, map_sub, LinearMap.coe_toContinuousLinearMap', hv, hv',
          ContinuousLinearEquiv.coe_coe]
    _ ≤ ‖(T : V →L[ℝ] V)‖ * (‖D‖ * (‖(T : V →L[ℝ] V)‖ * ‖v‖)) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        exact ContinuousLinearMap.le_of_opNorm_le _ (hJ.norm_unitaryFrame_le hg) v
    _ = ‖(T : V →L[ℝ] V)‖ ^ 2 * ‖D‖ * ‖v‖ := by ring

/-- The inverse unitary frames of a `C^n` family of compatible structures form a `C^n` family. -/
theorem _root_.ContDiffOn.inverse_unitaryFrame {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {s : Set P} {n : WithTop ℕ∞} {J : P → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ n (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) s)
    (hc : ∀ x ∈ s, ω.Compatible (J x)) :
    ContDiffOn ℝ n (fun x ↦ (ω.unitaryFrame (J x)).inverse) s := fun x hx ↦ by
  have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := n) (hc x hx).unitaryFrameEquiv
  rw [(hc x hx).coe_unitaryFrameEquiv] at h
  exact h.comp_contDiffWithinAt x (hJ.unitaryFrame hc x hx)

end TauCeti.SymplecticForm

namespace TauCeti

open ContinuousLinearMap

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Complex symplectic frames of a tame form.** Let `J₀` be an orthogonal complex structure on
a real inner product space `W`, and let `K₀` be a complex structure on a real vector space `V` of
the same finite dimension, preserving an antisymmetric bilinear form `σ` which tames it. Then
there is an isomorphism `Φ₀ : W → V` with `K₀ Φ₀ = Φ₀ J₀` pulling `σ` back to `⟪J₀ ·, ·⟫`. -/
theorem exists_frame_of_tame (hW : Module.finrank ℝ W = Module.finrank ℝ V) {J₀ : W →L[ℝ] W}
    (hJ₀ : ∀ x y, ⟪J₀ x, y⟫ = -⟪x, J₀ y⟫) (hJ₀sq : ∀ x, J₀ (J₀ x) = -x)
    {σ : V →L[ℝ] V →L[ℝ] ℝ} {K₀ : V →L[ℝ] V} (hK₀sq : ∀ x, K₀ (K₀ x) = -x)
    (hσ : ∀ x y, σ x y = -σ y x) (hσK : ∀ x y, σ (K₀ x) (K₀ y) = σ x y)
    (htame : ∀ x, x ≠ 0 → 0 < σ x (K₀ x)) :
    ∃ Φ₀ : W →L[ℝ] V, Φ₀.IsInvertible ∧ K₀ ∘L Φ₀ = Φ₀ ∘L J₀ ∧
      ∀ x y, σ (Φ₀ x) (Φ₀ y) = ⟪J₀ x, y⟫ := by
  -- `Φ₀` is a linear symplectomorphism to `(W, ⟪J₀ ·, ·⟫)` followed by the unitary frame of the
  -- transported structure.
  let J := AlmostComplexStructure.ofContinuousLinearMap J₀ hJ₀sq
  have hJ : ∀ x y, ⟪J x, J y⟫ = ⟪x, y⟫ := by
    simpa [J] using inner_apply_apply_of_skew_of_sq_neg_id hJ₀ hJ₀sq
  let K := AlmostComplexStructure.ofContinuousLinearMap K₀ hK₀sq
  let ω : SymplecticForm V := .ofTames σ.toLinearMap₁₂ (J := K)
    (fun x => by simpa using (CharZero.eq_neg_self_iff.1 (hσ x x))) (by simpa [K] using htame)
  have hωσ (x y : V) : ω x y = σ x y :=
    (SymplecticForm.ofTames_apply _ _ x y).trans (by simp)
  have hω : ω.Compatible K :=
    .of_tames ((SymplecticForm.invariant_iff _ _).2 fun x y => by simpa [hωσ, K] using hσK x y)
      (SymplecticForm.tames_ofTames _ _)
  let ω₀ := J.symplecticForm hJ
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism ω ω₀ hW.symm
  have hc : ω₀.Compatible (K.transport e) := by
    rw [← SymplecticForm.isSymplectomorphism_iff_transport_eq.1 he]
    exact hω.transport e
  have hg (v w : W) : ω₀ v (J w) = ⟪v, w⟫ := by
    rw [AlmostComplexStructure.symplecticForm_apply, hJ]
  let E : V ≃L[ℝ] W := e.toContinuousLinearEquiv
  set Ψ := ω₀.unitaryFrame (K.transport e)
  refine ⟨(E.symm : W →L[ℝ] V) ∘L Ψ, IsInvertible.comp ⟨E.symm, rfl⟩
    hc.isInvertible_unitaryFrame, ?_, fun x y => ?_⟩
  · ext x
    have h := hc.apply_unitaryFrame hg x
    rw [AlmostComplexStructure.transport_apply] at h
    simpa [E, J, K] using congrArg e.symm h
  · calc σ (E.symm (Ψ x)) (E.symm (Ψ y)) = ω (e.symm (Ψ x)) (e.symm (Ψ y)) := (hωσ _ _).symm
      _ = ω₀ (Ψ x) (Ψ y) := by rw [← he.apply, e.apply_symm_apply, e.apply_symm_apply]
      _ = ω₀ x y := hc.apply_unitaryFrame_unitaryFrame hg x y
      _ = ⟪J₀ x, y⟫ := (AlmostComplexStructure.symplecticForm_apply hJ x y).trans (by simp [J])

end TauCeti
