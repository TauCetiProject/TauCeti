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
  (`TauCeti.Floer.isInvertible_I_smul_loopOperator_sub_smul_iff`).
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

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

omit [FiniteDimensional ℂ F] in
/-- The kernel of `1 - f` is the space of fixed vectors of `f`. -/
private theorem ker_one_sub_eq_eigenspace (f : F →ₗ[ℝ] F) :
    LinearMap.ker (1 - f) = End.eigenspace f 1 := by
  ext x
  rw [LinearMap.mem_ker, End.mem_eigenspace_iff, one_smul, LinearMap.sub_apply, sub_eq_zero,
    eq_comm]
  rfl

/-- The loop `S - δ J₀` read on the real line is the field `S_t - δ J₀` of the propagators. -/
private theorem coe_sub_smul_const_I (δ : ℝ) :
    (fun t : ℝ ↦ (S - δ • ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F) :
        C(AddCircle (1 : ℝ), F →L[ℝ] F)) t) =
      fun r : ℝ ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap := by
  funext r
  ext v
  simp [AlmostComplexStructure.ofComplexModule_apply]

omit [FiniteDimensional ℂ F] in
/-- Multiplying by `I` does not change the kernel. -/
private theorem ker_I_smul (L : CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) :
    (I • L).ker = L.ker := by
  ext x
  simp [I_ne_zero]

/-- **Eigenvalue multiplicities of the asymptotic operator are fixed-space dimensions.** Let
`A = J₀ (d/dt - S_t)` be the asymptotic operator of a loop `S` of period one and `ι : H¹ → H⁰` the
inclusion. For every weight `δ`, the multiplicity of `δ` as an eigenvalue of the pencil
`A x = δ ι x`, the dimension of the kernel of `A - δ ι`, is the dimension of the space of fixed
vectors of the return map `Ψ_δ(1)` of the propagator of `ζ' = (S_t - δ J₀) ζ`. -/
theorem finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace (δ : ℝ) :
    finrank ℝ (I • CircleSobolev.loopOperator 1 S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).ker =
      finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) := by
  rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I, ker_I_smul, ← coe_sub_smul_const_I,
    ← ker_one_sub_eq_eigenspace]
  exact (CircleSobolev.kerLoopOperatorEquiv 1 _).finrank_eq

/-- **A weight is an eigenvalue exactly when the weighted return map has fixed vectors.** The shift
`A - δ ι` of the asymptotic operator `A = J₀ (d/dt - S_t)` of a loop `S` of period one is
invertible from `H¹` onto `H⁰` exactly when the return map `Ψ_δ(1)` of the propagator of
`ζ' = (S_t - δ J₀) ζ` has no nonzero fixed vector. -/
theorem isInvertible_I_smul_loopOperator_sub_smul_iff (δ : ℝ) :
    (I • CircleSobolev.loopOperator 1 S -
        δ • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible ↔
      End.eigenspace ((dysonSeriesLeft (fun r ↦ S r - δ •
        LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap)
          1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 = ⊥ := by
  set S' : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    S - δ • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F)
  rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I,
    ContinuousLinearMap.isInvertible_I_smul_iff, ← coe_sub_smul_const_I,
    ← ker_one_sub_eq_eigenspace, LinearMap.ker_eq_bot, ← CircleSobolev.injective_loopOperator_iff]
  -- A Fredholm operator of index zero is invertible exactly when it is injective.
  exact ⟨fun h ↦ h.injective, fun h ↦
    (CircleSobolev.isFredholm_loopOperator 1 S').isInvertible_of_injective_of_index_eq_zero h
      (CircleSobolev.index_loopOperator 1 S')⟩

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

/-- The inclusion `H¹ → H⁰`, read as a real operator, is compact (Rellich's theorem). -/
private theorem isCompactOperator_inclusion_restrictScalars :
    IsCompactOperator ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) :=
  CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one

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
    domainSpectralFlow_sub_smul_eq_neg_finsum isCompactOperator_inclusion_restrictScalars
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
    isCompactOperator_inclusion_restrictScalars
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

end TauCeti.Floer
