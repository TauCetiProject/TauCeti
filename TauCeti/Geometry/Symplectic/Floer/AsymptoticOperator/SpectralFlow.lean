/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.DeterminantLine
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ConleyZehnder
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Perturbation
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# The spectral flow of the weighted asymptotic operators is a Conley–Zehnder difference

Let `F` be a finite-dimensional complex inner product space, such as `ℂⁿ`, with its symplectic
form `ω₀ = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and its complex structure `J₀ = i`
(`TauCeti.AlmostComplexStructure.ofComplexModule`), and let `S` be a loop of period one of
infinitesimally symplectic real-linear maps of `F`. The asymptotic operator of `S` is

`A = J₀ (d/dt - S_t) : H¹(S¹, F) → H⁰(S¹, F)`,

the operator `I • CircleSobolev.loopOperator 1 S`, symmetric through the inclusion
`ι : H¹ → H⁰` (`TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm`), which is compact by
Rellich's theorem. Giving an end of a Floer cylinder the exponential weight `e^(δ s)` replaces `A`
by the shift `A - δ ι`, the asymptotic operator of the field `S_t - δ J₀`
(`TauCeti.CircleSobolev.I_smul_loopOperator_sub_smul_const_I`). Let
`Ψ_δ = TauCeti.dysonSeriesLeft (S - δ J₀)` be its propagator, a path of linear symplectic maps on
`[0, 1]`.

Two invariants are attached to the weights. On the operator side, the eigenvalues of the pencil
`A x = δ ι x` with their multiplicities count the spectral flow of the path of shifts
`δ ↦ A - δ ι` (`TauCeti.domainSpectralFlow_sub_smul_eq_neg_finsum`) and the index of the
trajectory operator of a path of shifts
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`). On
the symplectic side, the dimensions of the fixed spaces of the return maps `Ψ_δ(1)` count the
change of the Conley–Zehnder index of `Ψ_δ` with `δ`
(`TauCeti.Floer.conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank`). This file identifies
the two counts and so expresses both operator invariants as Conley–Zehnder differences.

* **Multiplicities are fixed-space dimensions.** The multiplicity of `δ` as an eigenvalue of the
  pencil, the dimension of the kernel of `A - δ ι`, is the dimension of the space of fixed vectors
  of `Ψ_δ(1)`
  (`TauCeti.Floer.finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace`): a kernel
  element is a periodic solution of `ζ' = (S_t - δ J₀) ζ`, determined by its fixed initial value
  (`TauCeti.CircleSobolev.kerLoopOperatorEquiv`). In particular `A - δ ι` is invertible exactly
  when `Ψ_δ(1)` has no nonzero fixed vector
  (`TauCeti.Floer.isInvertible_I_smul_loopOperator_sub_smul_iff`). These two statements hold for
  a loop of any period `T` in any finite-dimensional complex normed space, with return map
  `Ψ_δ(T)`; only the Conley–Zehnder statements below use period one and the inner product.
* **Spectral flow.** For weights `δ₀ ≤ δ₁` at which `A - δᵢ ι` is invertible, the spectral flow of
  `δ ↦ A - δ ι` from `δ₀` to `δ₁` is `CZ(Ψ_δ₁) - CZ(Ψ_δ₀)`
  (`TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`).
  Both sides are minus the number of eigenvalues in `(δ₀, δ₁)`, counted with multiplicity.
* **The weighted trivial cylinder.** Let `λ` be a continuous slope with limits `c₋` at `-∞` and
  `c₊` at `∞`, at which the shifts are invertible. The trajectory operator
  `u ↦ (ι ∘ u)' + (A - λ(s) ι) u` from `L²(ℝ, H¹) ∩ W^{1,2}(ℝ, H⁰)` to `L²(ℝ, H⁰)`, which in a
  unitary trivialization is the linearized Floer operator along the stationary cylinder over an
  orbit after conjugation by a weight of slope `λ`, has index `CZ(Ψ_c₊) - CZ(Ψ_c₋)`
  (`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub`), in
  either order of `c₋` and `c₊`. Raising the weight at `∞` through an eigenvalue lowers the index
  by its multiplicity, and the index is the difference of the Conley–Zehnder indices of the two
  shifted asymptotic operators at the ends.

## Weights near an eigenvalue

At a degenerate orbit the asymptotic operator `A` has a kernel, so `0` is an eigenvalue: the
unweighted trivial cylinder is not Fredholm, and the statements above, which need invertible
shifts at the weights they compare, do not apply at the weight `0`. The pencil `A x = c ι x` is
symmetric through the compact injective inclusion `ι`, so it has only countably many eigenvalues
and some shift is invertible (`TauCeti.Floer.exists_isInvertible_I_smul_loopOperator_sub_smul`).
Hence its eigenvalues are isolated: around every weight `c` there is a spectral gap `δ₀ > 0` such
that `A - c' ι` is invertible for `0 < |c' - c| < δ₀`
(`TauCeti.Floer.exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul`). Inside a gap the
index read at a weight does not depend on the weight
(`TauCeti.Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`), and across the
single eigenvalue `c` it jumps by its multiplicity:

`CZ(Ψ_δ₁) - CZ(Ψ_δ₀) = -dim Fix Ψ_c(1)` for `δ₀ < c < δ₁` in the gap

(`TauCeti.Floer.conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace`). For `c = 0`
and `δ₁ = -δ₀ = ε`, writing `CZ(A - δ)` for `CZ(Ψ_δ)`, this is the scalar crossing
`CZ(A - ε) - CZ(A + ε) = -dim ker A` between the indices read just above and just below the
degenerate weight `0`. Correspondingly the weighted trivial cylinder whose slope has limits in the
gap on either side of `c` has index `-dim Fix Ψ_c(1)`
(`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank_eigenspace`); for
`c = 0` these are the decay weights `e^(δ |s|)` with `δ` inside the gap.

## Main results

* `TauCeti.Floer.finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace`: the
  multiplicity of an eigenvalue of the asymptotic operator is the dimension of the fixed space of
  the weighted return map.
* `TauCeti.Floer.isInvertible_I_smul_loopOperator_sub_smul_iff`: a shift of the asymptotic
  operator is invertible exactly when the weighted return map has no nonzero fixed vector.
* `TauCeti.Floer.domainSpectralFlow_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`: the
  spectral flow of the weighted asymptotic operators is the Conley–Zehnder difference.
* `TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub`: the
  index of the weighted trivial cylinder is the Conley–Zehnder difference of its ends.
* `TauCeti.Floer.exists_isInvertible_I_smul_loopOperator_sub_smul`: some shift of the asymptotic
  operator is invertible.
* `TauCeti.Floer.exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul`: the spectral gap
  around a weight.
* `TauCeti.Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`: the index is
  constant on an interval of weights free of eigenvalues.
* `TauCeti.Floer.conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace`: the scalar
  crossing, the jump of the index across a single eigenvalue.
* `TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank_eigenspace`: the
  index of the weighted trivial cylinder whose slope encloses a single eigenvalue.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, §4 (spectral flow and the Maslov index of the return maps).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143–229, Lecture 2 (the index of the linearized operator as a
  Conley–Zehnder difference, and exponential weights at the ends).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti.Floer

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

private local instance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

section Period

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {T : ℝ} [Fact (0 < T)] {S : C(AddCircle T, F →L[ℝ] F)}

omit [Fact (0 < T)] in
/-- The loop `S - δ J₀` read on the real line is the field `S_t - δ J₀` of the propagators. -/
private theorem coe_sub_smul_const_I (δ : ℝ) :
    (fun t : ℝ ↦ (S - δ • ContinuousMap.const (AddCircle T) (I • ContinuousLinearMap.id ℝ F) :
        C(AddCircle T, F →L[ℝ] F)) t) =
      fun r : ℝ ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap := by
  funext r
  ext v
  simp [AlmostComplexStructure.ofComplexModule_apply]

/-- **Eigenvalue multiplicities of the asymptotic operator are fixed-space dimensions.** Let
`A = J₀ (d/dt - S_t)` be the asymptotic operator of a loop `S` of period `T` and `ι : H¹ → H⁰` the
inclusion. For every weight `δ`, the multiplicity of `δ` as an eigenvalue of the pencil
`A x = δ ι x`, the dimension of the kernel of `A - δ ι`, is the dimension of the space of fixed
vectors of the return map `Ψ_δ(T)` of the propagator of `ζ' = (S_t - δ J₀) ζ`. -/
theorem finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace (δ : ℝ) :
    finrank ℝ (I • CircleSobolev.loopOperator T S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).ker =
      finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          T : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) := by
  rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I, ContinuousLinearMap.ker_I_smul,
    ← coe_sub_smul_const_I, ← End.ker_one_sub_eq_eigenspace_one]
  exact (CircleSobolev.kerLoopOperatorEquiv T _).finrank_eq

/-- **A weight is an eigenvalue exactly when the weighted return map has fixed vectors.** The shift
`A - δ ι` of the asymptotic operator `A = J₀ (d/dt - S_t)` of a loop `S` of period `T` is
invertible from `H¹` onto `H⁰` exactly when the return map `Ψ_δ(T)` of the propagator of
`ζ' = (S_t - δ J₀) ζ` has no nonzero fixed vector. -/
theorem isInvertible_I_smul_loopOperator_sub_smul_iff (δ : ℝ) :
    (I • CircleSobolev.loopOperator T S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible ↔
      End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          T : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 = ⊥ := by
  rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I,
    ContinuousLinearMap.isInvertible_I_smul_iff,
    CircleSobolev.isInvertible_loopOperator_iff_det_ne_zero, ← coe_sub_smul_const_I, Ne,
    LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, End.ker_one_sub_eq_eigenspace_one]

end Period

section Gap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {T : ℝ} [Fact (0 < T)] {S : C(AddCircle T, F →L[ℝ] F)}

/-- **The asymptotic operator of a loop has an invertible shift.** Let `S` be a loop of period `T`
of infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`. Then some real shift `A - c ι` of the
asymptotic operator `A = J₀ (d/dt - S_t)` is invertible: the pencil `A x = c ι x` is symmetric
through the compact injective inclusion `ι : H¹ → H⁰`, so it has only countably many eigenvalues. -/
theorem exists_isInvertible_I_smul_loopOperator_sub_smul
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) :
    ∃ c : ℝ, (I • CircleSobolev.loopOperator T S -
      c • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible := by
  set ι := (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ
  set B := I • CircleSobolev.loopOperator T S
  have hcount := ContinuousLinearMap.countable_setOf_exists_ne_zero_apply_eq_ofReal_smul
    (𝕜 := ℝ) (ι := ι) (B := B) (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
    (CircleSobolev.real_inner_I_smul_loopOperator_comm T S hS)
    ((CircleSobolev.inclusion_injective zero_le_one).comp Subtype.val_injective)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ∉ {c : ℝ | ∃ x, x ≠ 0 ∧ B x = ((c : ℝ) : ℝ) • ι x} := by
    by_contra! h
    exact Set.not_countable_univ (hcount.mono fun c _ ↦ h c)
  -- `c` is not an eigenvalue, so the return map `Ψ_c(T)` has no nonzero fixed vector.
  have hker : (B - c • ι).ker = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦ by
    by_contra hx₀
    exact hc ⟨x, hx₀, by simpa [sub_eq_zero] using hx⟩
  refine ⟨c, (isInvertible_I_smul_loopOperator_sub_smul_iff c).2 ?_⟩
  rw [← Submodule.finrank_eq_zero, ← finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace,
    hker, finrank_bot]

/-- **The spectral gap at a weight.** Let `S` be a loop of period `T` of infinitesimally
symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with asymptotic operator `A = J₀ (d/dt - S_t)`. Around
every weight `c` there is a gap `δ₀ > 0` free of other eigenvalues of the pencil `A x = c' ι x`:
the shift `A - c' ι` is invertible whenever `c' ≠ c` and `|c' - c| < δ₀`. When `A` itself is not
invertible, as at a degenerate orbit, the weights `c' = ±δ` with `0 < δ < δ₀` are those inside
the gap on either side of `0`. -/
theorem exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (c : ℝ) :
    ∃ δ₀ > 0, ∀ c', c' ≠ c → |c' - c| < δ₀ → (I • CircleSobolev.loopOperator T S -
      c' • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible := by
  obtain ⟨c₀, hc₀⟩ := exists_isInvertible_I_smul_loopOperator_sub_smul hS
  obtain ⟨δ₀, hδ₀, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (ContinuousLinearMap.eventually_isInvertible_smul_sub (𝕜 := ℝ)
      (ι := (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
      (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one)
      (ContinuousLinearMap.isInvertible_sub_comm.1 hc₀) c))
  refine ⟨δ₀, hδ₀, fun c' hne hlt ↦ ContinuousLinearMap.isInvertible_sub_comm.1 ?_⟩
  exact h (show dist c' c < δ₀ by rwa [Real.dist_eq]) (mem_compl_singleton_iff.2 hne)

end Gap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- The multiplicity of an eigenvalue of the asymptotic operator at a weight where its shift is
invertible is zero, so the return map there has no nonzero fixed vector. -/
private theorem finrank_eigenspace_eq_zero_of_isInvertible {δ : ℝ}
    (h : (I • CircleSobolev.loopOperator 1 S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible) :
    finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) = 0 := by
  rw [(isInvertible_I_smul_loopOperator_sub_smul_iff δ).1 h, finrank_bot]

/-- **The Conley–Zehnder difference counts the eigenvalues crossed.** For weights `δ₀ ≤ δ₁` at
which the shifts of the asymptotic operator are invertible, `CZ(Ψ_δ₁) - CZ(Ψ_δ₀)` is minus the
number of eigenvalues of the pencil `A x = δ ι x` in `(δ₀, δ₁)`, counted with multiplicity. -/
private theorem conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (h₀ : (I • CircleSobolev.loopOperator 1 S -
        δ₀ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (h₁ : (I • CircleSobolev.loopOperator 1 S -
        δ₁ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r ↦ S r - δ₀ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨ₁f : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r ↦ S r - δ₁ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ =
      -(((∑ᶠ c ∈ Ioo δ₀ δ₁, (finrank ℝ (I • CircleSobolev.loopOperator 1 S -
        c • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ :
          CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F).ker : ℤ)) : ℤ) : ℝ) := by
  rcases hδ.lt_or_eq with hlt | rfl
  · rw [conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank
      (J := fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (AddCircle.continuous_comp_coe S) continuous_const
      (fun _ ↦ imInnerSymplecticForm_compatible) (fun r u w ↦ by simpa using hS r u w) hlt
      Ψ₀ Ψ₁ hΨ₀ hΨ₁ hΨ₀f hΨ₁f,
      finrank_eigenspace_eq_zero_of_isInvertible h₀, finrank_eigenspace_eq_zero_of_isInvertible h₁,
      finsum_mem_congr rfl fun c _ ↦ by
        rw [← finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace c]]
    simp
  · -- At equal weights the two paths agree, and no eigenvalue lies in the empty interval.
    rw [(imInnerSymplecticForm F).conleyZehnderIndex_congr Ψ₀ Ψ₁ hΨ₀ fun t ↦ by
      rw [hΨ₀f, hΨ₁f]]
    simp

/-- **The spectral flow of the weighted asymptotic operators is the Conley–Zehnder difference.**
Let `S` be a loop of period one of infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with
asymptotic operator `A = J₀ (d/dt - S_t)`, and let `δ₀ ≤ δ₁` be weights at which the shifts
`A - δᵢ ι` are invertible. Then the spectral flow of `δ ↦ A - δ ι` from `δ₀` to `δ₁` is
`CZ(Ψ_δ₁) - CZ(Ψ_δ₀)`, where `Ψ_δ` is the propagator of `ζ' = (S_t - δ J₀) ζ` on `[0, 1]`. -/
theorem domainSpectralFlow_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (h₀ : (I • CircleSobolev.loopOperator 1 S -
        δ₀ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (h₁ : (I • CircleSobolev.loopOperator 1 S -
        δ₁ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r ↦ S r - δ₀ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨ₁f : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r ↦ S r - δ₁ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (domainSpectralFlow ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
        (fun δ ↦ I • CircleSobolev.loopOperator 1 S -
          δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) δ₀ δ₁ : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  rw [conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS hδ h₀ h₁ Ψ₀ Ψ₁ hΨ₀ hΨ₁ hΨ₀f hΨ₁f,
    domainSpectralFlow_sub_smul_eq_neg_finsum
      (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hδ h₀ h₁, Int.cast_neg]

/-- **The index of the weighted trivial cylinder is the Conley–Zehnder difference of its ends.**
Let `S` be a loop of period one of infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with
asymptotic operator `A = J₀ (d/dt - S_t)`, and let `λ` be a continuous slope with limits `c₋` at
`-∞` and `c₊` at `∞`, at which the shifts `A - c₋ ι` and `A - c₊ ι` are invertible. Then the
trajectory operator `u ↦ (ι ∘ u)' + (A - λ(s) ι) u` from `L²(ℝ, H¹) ∩ W^{1,2}(ℝ, H⁰)` to
`L²(ℝ, H⁰)` has index `CZ(Ψ_c₊) - CZ(Ψ_c₋)`, where `Ψ_δ` is the propagator of
`ζ' = (S_t - δ J₀) ζ` on `[0, 1]`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : (I • CircleSobolev.loopOperator 1 S -
        cbot • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (htop' : (I • CircleSobolev.loopOperator 1 S -
        ctop • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ)
    {Bbot Btop : F →L[ℝ] F} (Ψbot : Path 1 Bbot) (Ψtop : Path 1 Btop)
    (hΨbot : ∀ t u v, imInnerSymplecticForm F (Ψbot t u) (Ψbot t v) = imInnerSymplecticForm F u v)
    (hΨtop : ∀ t u v, imInnerSymplecticForm F (Ψtop t u) (Ψtop t v) = imInnerSymplecticForm F u v)
    (hΨbotf : ∀ t : unitInterval, Ψbot t = dysonSeriesLeft (fun r ↦ S r - cbot •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨtopf : ∀ t : unitInterval, Ψtop t = dysonSeriesLeft (fun r ↦ S r - ctop •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψtop hΨtop -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψbot hΨbot := by
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum
    (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one)
    (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hlam hbot htop hbot' htop' AL hAL]
  -- Only the interval between the two limits, in their order, carries eigenvalues.
  rcases le_total cbot ctop with h | h
  · have key := conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS h hbot' htop' Ψbot
      Ψtop hΨbot hΨtop hΨbotf hΨtopf
    rw [Ioo_eq_empty_of_le h, finsum_mem_empty, Int.cast_sub, Int.cast_zero]
    linarith
  · have key := conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS h htop' hbot' Ψtop
      Ψbot hΨtop hΨbot hΨtopf hΨbotf
    rw [Ioo_eq_empty_of_le h, finsum_mem_empty, Int.cast_sub, Int.cast_zero]
    linarith

/-! ### Weights near an eigenvalue -/

/-- **The index is constant between eigenvalues.** Let `S` be a loop of period one of
infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with asymptotic operator
`A = J₀ (d/dt - S_t)`. If every shift `A - c ι` with `c ∈ [δ₀, δ₁]` is invertible, then
`CZ(Ψ_δ₁) = CZ(Ψ_δ₀)`, where `Ψ_δ` is the propagator of `ζ' = (S_t - δ J₀) ζ` on `[0, 1]`. So the
index read at a weight inside a spectral gap on one side of an eigenvalue does not depend on the
weight. -/
theorem conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {δ₀ δ₁ : ℝ} (hδ : δ₀ ≤ δ₁)
    (h : ∀ c ∈ Icc δ₀ δ₁, (I • CircleSobolev.loopOperator 1 S -
      c • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r ↦ S r - δ₀ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨ₁f : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r ↦ S r - δ₁ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  have key := conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS hδ
    (h δ₀ (left_mem_Icc.2 hδ)) (h δ₁ (right_mem_Icc.2 hδ)) Ψ₀ Ψ₁ hΨ₀ hΨ₁ hΨ₀f hΨ₁f
  rw [ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
    LinearMap.ker_eq_bot.2 (h c (Ioo_subset_Icc_self hc)).injective] at key
  simpa [sub_eq_zero] using key

/-- **The scalar crossing.** Let `S` be a loop of period one of infinitesimally symplectic maps for
`ω₀ = Im ⟪·, ·⟫`, with asymptotic operator `A = J₀ (d/dt - S_t)`, and let `δ₀ < c < δ₁` be weights
such that every shift `A - c' ι` with `c' ∈ [δ₀, δ₁]` other than `c` is invertible. Then
`CZ(Ψ_δ₁) - CZ(Ψ_δ₀)` is minus the dimension of the space of fixed vectors of the return map
`Ψ_c(1)`, where `Ψ_δ` is the propagator of `ζ' = (S_t - δ J₀) ζ` on `[0, 1]`. At a degenerate
orbit, with `c = 0` and `δ₁ = -δ₀ = ε` inside the spectral gap, and writing `CZ(A - δ)` for the
index `CZ(Ψ_δ)` of the shifted asymptotic operator, this reads
`CZ(A - ε) - CZ(A + ε) = -dim ker A`. -/
theorem conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {δ₀ c δ₁ : ℝ}
    (hc : c ∈ Ioo δ₀ δ₁)
    (hgap : ∀ c' ∈ Icc δ₀ δ₁, c' ≠ c → (I • CircleSobolev.loopOperator 1 S -
      c' • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (hΨ₀f : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r ↦ S r - δ₀ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨ₁f : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r ↦ S r - δ₁ •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ =
      -(finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - c •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) : ℝ) := by
  have hle : δ₀ ≤ δ₁ := (hc.1.trans hc.2).le
  rw [conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finsum hS hle
      (hgap δ₀ (left_mem_Icc.2 hle) hc.1.ne) (hgap δ₁ (right_mem_Icc.2 hle) hc.2.ne') Ψ₀ Ψ₁ hΨ₀
      hΨ₁ hΨ₀f hΨ₁f,
    ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank hc fun c' hc' hne ↦
      LinearMap.ker_eq_bot.2 (hgap c' (Ioo_subset_Icc_self hc') hne).injective,
    finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace, Int.cast_natCast]

/-- **The weighted trivial cylinder at an eigenvalue.** Let `S` be a loop of period one of
infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with asymptotic operator
`A = J₀ (d/dt - S_t)`, and let `λ` be a continuous slope with limits `c₋` at `-∞` and `c₊` at `∞`
enclosing a weight `c`, such that every shift `A - c' ι` with `c' ∈ [c₋, c₊]` other than `c` is
invertible. Then the trajectory operator `u ↦ (ι ∘ u)' + (A - λ(s) ι) u` has index minus the
dimension of the space of fixed vectors of the return map `Ψ_c(1)` of `ζ' = (S_t - c J₀) ζ`. At a
degenerate orbit, with `c = 0`, these are the decay weights `e^(δ |s|)` with `δ` inside the
spectral gap, and the index is `-dim ker A`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank_eigenspace
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {cbot c ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop)) (hc : c ∈ Ioo cbot ctop)
    (hgap : ∀ c' ∈ Icc cbot ctop, c' ≠ c → (I • CircleSobolev.loopOperator 1 S -
      c' • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index =
      -(finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - c •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) : ℤ) := by
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank
      (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hlam hbot htop hc hgap AL hAL,
    finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace]

end TauCeti.Floer
