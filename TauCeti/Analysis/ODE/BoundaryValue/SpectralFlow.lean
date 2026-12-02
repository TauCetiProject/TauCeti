/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.RegularCrossings
public import TauCeti.Analysis.ODE.BoundaryValue.Rellich
public import TauCeti.Analysis.ODE.BoundaryValue.Symmetric
public import TauCeti.Analysis.ODE.DysonSeries.Parameter
public import TauCeti.Geometry.Symplectic.Lagrangian.Crossing
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Perturbation
import TauCeti.Analysis.ODE.BoundaryValue.Strip
import TauCeti.Analysis.ODE.Gronwall.Uniqueness
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.MeasureTheory.Function.Lp.ContinuousLinearEquiv
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The spectral flow of the asymptotic operators of a family of chords

Let `X` be a finite-dimensional real inner product space with an invertible skew-adjoint operator
`J`, such as `ℂⁿ` with multiplication by `i`, and let `F₀` and `F₁` be subspaces of `X` isotropic
for `ω(u, v) = ⟪J u, v⟫`, with `dim F₀ + dim F₁ = dim X`, such as two Lagrangian subspaces. For a
`J`-symmetric coefficient `A` represented by a continuous path `S`, the operator

`B = J (d/dt - A) : (w, w') ↦ J (w' - A w)`

from the Sobolev space `TauCeti.PathSobolev.H1 F₀ F₁` of paths with `w 0 ∈ F₀` and `w 1 ∈ F₁` to
`L²((0, 1], X)` is the asymptotic operator of the stationary Floer strip over a chord from `F₀` to
`F₁`. It is symmetric through the compact value map `ι : H1 F₀ F₁ → L²`
(`TauCeti.PathSobolev.inner_compLpL_comp_boundaryValueOperator_valueL` and
`TauCeti.PathSobolev.isCompactOperator_valueL`), so paths `μ ↦ B_μ` of such operators have a
spectral flow `TauCeti.domainSpectralFlow ι B a b`. This file computes it from the propagators
`Ψ_μ = dysonSeriesLeft (S μ)` of the equations `w' = S μ w`.

* **Invertible shifts.** Some real shift `c ι - B` is invertible
  (`TauCeti.PathSobolev.exists_isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator`),
  as the common-domain spectral flow requires. If `J K = 1`, the shift
  `c ι - B = -J (d/dt - (A + c K))` is again the operator of a chord
  (`TauCeti.PathSobolev.smul_valueL_sub_compLpL_comp_boundaryValueOperator`), and the operator of a
  chord is invertible as soon as it is injective
  (`TauCeti.PathSobolev.isInvertible_boundaryValueOperator_iff_injective`). It is injective for all
  `c` outside the countable set of real eigenvalues of the symmetric pencil `B x = c ι x`
  (`ContinuousLinearMap.countable_setOf_exists_ne_zero_apply_eq_ofReal_smul`).
* **The kernel.** The kernel of `B` consists of the classical solutions `t ↦ Ψ(t) v` of `w' = S w`
  with `v ∈ F₀` and `Ψ(1) v ∈ F₁` (`TauCeti.PathSobolev.kerCompLpLCompBoundaryValueOperatorEquiv`).
  An element `x` of the kernel solves `w' - (A + c K) w = -c K w` for an invertible shift, and the
  classical solution of this boundary value problem has `x` as its jet.
* **The crossing form.** For a family `S μ r` with jointly continuous parameter derivative
  `S' μ r`, the classes `A μ` in `L∞` have the derivative `A' μ`, the class of `S' μ`, since the
  difference quotients converge uniformly on `[0, 1]`. The operators `B_μ` depend
  affinely on `A μ` and have the derivative `-J A' μ ι`. Through the kernel equivalence, the
  crossing form `x ↦ ⟪-J (A' μ x), ι x⟫` of the path at `μ` becomes
  `v ↦ ω(Ψ_μ(1) v, ∂_μ Ψ_μ(1) v)` for a symplectic form with `ω(u, v) = ⟪J u, v⟫`
  (`TauCeti.PathSobolev.equivalent_lagrangianCrossingForm_domainCrossingForm`): along
  `ζ = Ψ_μ(·) v` the `L²` pairing is `∫₀¹ ω(ζ, ∂_μ S ζ)`, which is `ω(Ψ_μ(1) v, ∂_μ Ψ_μ(1) v)`
  since the propagators preserve `ω`
  (`TauCeti.apply_dysonSeriesLeft_apply_deriv_dysonSeriesLeft_apply_eq_integral`). This is the
  crossing form `TauCeti.SymplecticForm.lagrangianCrossingForm` of the path of subspaces
  `μ ↦ Ψ_μ(1) F₀`, framed by `Ψ_μ(1)` on `F₀`, relative to `F₁`.
* **The regular-crossing formula.** Hence the spectral flow of `μ ↦ B_μ` over `[a, b]`, between
  nondegenerate chords and with regular crossings, is the sum over the crossings of the signatures
  of these finite-dimensional forms
  (`TauCeti.PathSobolev.domainSpectralFlow_compLpL_comp_boundaryValueOperator_eq_finsum`), an
  instance of `TauCeti.domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm` whose
  hypotheses on the operators are all discharged here.

## Main definitions

* `TauCeti.PathSobolev.kerCompLpLCompBoundaryValueOperatorEquiv`: the kernel of `J (d/dt - A)` is
  isomorphic to `{v ∈ F₀ | Ψ(1) v ∈ F₁}`.

## Main results

* `TauCeti.PathSobolev.exists_isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator`:
  the asymptotic operator of a chord has an invertible real shift.
* `TauCeti.PathSobolev.equivalent_lagrangianCrossingForm_domainCrossingForm`: the crossing form of
  a path of asymptotic operators of chords is equivalent to the crossing form of the path of
  Lagrangian subspaces `μ ↦ Ψ_μ(1) F₀` relative to `F₁`.
* `TauCeti.PathSobolev.domainSpectralFlow_compLpL_comp_boundaryValueOperator_eq_finsum`: the
  regular-crossing formula for the spectral flow of a path of asymptotic operators of chords.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33, Theorem 4.21 (the regular-crossing formula) and Section 5 (the operators
  `J (d/dt) + S(t)` with Lagrangian boundary conditions and the crossing forms of their
  fundamental solutions).
* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the operator `J d/dt` with Lagrangian boundary conditions).
-/

public section

noncomputable section

open Asymptotics Function MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

namespace PathSobolev

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {J : X →L[ℝ] X}
  {F₀ F₁ : Submodule ℝ X}

/-! ### Invertible shifts -/

/-- **A shift of the operator of a chord is the operator of a chord.** If `J K = 1`, then
`c ι - J (d/dt - A) = -J (d/dt - (A + c K))` on `H1 F₀ F₁`, where `ι` is the value map. -/
theorem smul_valueL_sub_compLpL_comp_boundaryValueOperator {K : X →L[ℝ] X}
    (hJK : ∀ v, J (K v) = v) (A : Lp (X →L[ℝ] X) ∞ μ₁) (c : ℝ) :
    c • valueL F₀ F₁ - (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A) =
      -(J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ (A + c • Lp.const ∞ μ₁ K)) := by
  ext1 x
  have hJK' : J.compLpL 2 μ₁ (K.compLpL 2 μ₁ (valueL F₀ F₁ x)) = valueL F₀ F₁ x := by
    refine Lp.ext ?_
    filter_upwards [J.coeFn_compLpL (p := 2) (μ := μ₁) (K.compLpL 2 μ₁ (valueL F₀ F₁ x)),
      K.coeFn_compLpL (p := 2) (μ := μ₁) (valueL F₀ F₁ x)] with t h₁ h₂
    rw [h₁, h₂, hJK]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    boundaryValueOperator_apply, map_add, map_smul, Lp.operatorMultiplication_const, add_apply,
    map_sub, hJK']
  abel

/-- The class `A + c K` in `L∞` of a coefficient `A` represented by `S` is represented by
`S + c K`. -/
private theorem add_smul_const_ae_eq {A : Lp (X →L[ℝ] X) ∞ μ₁} {S : ℝ → X →L[ℝ] X}
    (hA : A =ᵐ[μ₁] S) (K : X →L[ℝ] X) (c : ℝ) :
    A + c • Lp.const ∞ μ₁ K =ᵐ[μ₁] fun t ↦ S t + c • K := by
  filter_upwards [Lp.coeFn_add A (c • Lp.const ∞ μ₁ K), Lp.coeFn_smul c (Lp.const ∞ μ₁ K),
    Lp.coeFn_const (p := ∞) (μ := μ₁) (c := K), hA] with t h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, Function.const_apply]

/-- If `J K = 1` and `J` is invertible, the shift `c ι - J (d/dt - A)` is invertible exactly when
the operator `d/dt - (A + c K)` of the shifted chord is. -/
private theorem isInvertible_smul_valueL_sub_iff {K : X →L[ℝ] X} (hJinv : J.IsInvertible)
    (hJK : ∀ v, J (K v) = v) (A : Lp (X →L[ℝ] X) ∞ μ₁) (c : ℝ) :
    (c • valueL F₀ F₁ - (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).IsInvertible ↔
      (boundaryValueOperator F₀ F₁ (A + c • Lp.const ∞ μ₁ K)).IsInvertible := by
  obtain ⟨E, hE⟩ := hJinv.compLpL 2 μ₁
  rw [smul_valueL_sub_compLpL_comp_boundaryValueOperator hJK,
    ContinuousLinearMap.isInvertible_neg_iff, ← hE, ContinuousLinearMap.isInvertible_equiv_comp]

variable [FiniteDimensional ℝ X]

/-- **The asymptotic operator of a chord has an invertible shift.** Let `J` be skew-adjoint and
invertible, let `F₀` and `F₁` be isotropic for `⟪J ·, ·⟫` with `dim F₀ + dim F₁ = dim X`, and let
the coefficient `A` be `J`-symmetric and represented by a continuous path. Then some real shift
`c ι - J (d/dt - A)` of `J (d/dt - A)` is invertible, where `ι` is the value map. -/
theorem exists_isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator
    (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
    (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X)
    {A : Lp (X →L[ℝ] X) ∞ μ₁} {S : ℝ → X →L[ℝ] X} (hA : A =ᵐ[μ₁] S) (hS : Continuous S)
    (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫) :
    ∃ c : ℝ,
      (c • valueL F₀ F₁ - (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).IsInvertible := by
  set B := (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)
  -- The pencil `B x = c ι x` has countably many real eigenvalues.
  have hcount := (valueL F₀ F₁).countable_setOf_exists_ne_zero_apply_eq_ofReal_smul (𝕜 := ℝ)
    (B := B) isCompactOperator_valueL (inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁
      hSymm) (valueL_injective.comp Subtype.val_injective)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ∉ {c : ℝ | ∃ x, x ≠ 0 ∧ B x = ((c : ℝ) : ℝ) • valueL F₀ F₁ x} := by
    by_contra! h
    exact Set.not_countable_univ (hcount.mono fun c _ ↦ h c)
  -- At any other `c` the shift is injective, hence invertible.
  refine ⟨c, (isInvertible_smul_valueL_sub_iff hJinv hJinv.self_apply_inverse A c).2 <|
    (isInvertible_boundaryValueOperator_iff_injective (add_smul_const_ae_eq hA _ c)
      (hS.add continuous_const) hdim).2 fun x y hxy ↦ ?_⟩
  have hinj : Injective (c • valueL F₀ F₁ - B) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    by_contra hz₀
    rw [sub_apply, sub_eq_zero] at hz
    exact hc ⟨z, hz₀, by simpa using hz.symm⟩
  refine hinj ?_
  rw [smul_valueL_sub_compLpL_comp_boundaryValueOperator hJinv.self_apply_inverse, neg_apply,
    neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hxy]

/-- At a nondegenerate chord, `Ψ(1) F₀ ∩ F₁ = 0`, the operator `J (d/dt - A)` of an injective `J`
is injective. -/
theorem ker_compLpL_comp_boundaryValueOperator_eq_bot (hJ : Injective J)
    {A : Lp (X →L[ℝ] X) ∞ μ₁} {S : ℝ → X →L[ℝ] X} (hA : A =ᵐ[μ₁] S) (hS : Continuous S)
    (hP : Disjoint (F₀.map (↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X)) F₁) :
    ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker = ⊥ := by
  have := FiniteDimensional.completeSpace ℝ X
  obtain ⟨C, -, hle⟩ := exists_forall_norm_le_mul_norm_boundaryValueOperator hA hS hP
  refine LinearMap.ker_eq_bot'.2 fun x hx ↦ norm_le_zero_iff.1 ?_
  -- Multiplication by an injective `J` is injective on `L²`.
  have hy : boundaryValueOperator F₀ F₁ A x = 0 := by
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [J.coeFn_compLpL (p := 2) (μ := μ₁) (boundaryValueOperator F₀ F₁ A x),
      Lp.eq_zero_iff_ae_eq_zero.1 hx] with t h₁ h₂
    exact hJ (by rw [Pi.zero_apply, map_zero, ← h₁]; exact h₂)
  simpa [hy] using hle x

/-! ### The kernel -/

variable {S : ℝ → X →L[ℝ] X}

variable (F₀ F₁) in
/-- The classical solutions `t ↦ Ψ(t) v` of `w' = S w` with `v ∈ F₀` and `Ψ(1) v ∈ F₁`, for the
propagator `Ψ = dysonSeriesLeft S`, as paths with boundary values in `F₀` and `F₁`. -/
private def solutionPath (hS : Continuous S) :
    ↥(F₁.comap ((↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)) →ₗ[ℝ] boundaryPath F₀ F₁ where
  toFun v := ⟨fun t ↦ dysonSeriesLeft S t (v : F₀), mem_boundaryPath_of_hasDerivAt hS
    continuous_zero (fun t ↦ by simpa using hasDerivAt_dysonSeriesLeft_apply hS ((v : F₀) : X) t)
    (by simp [dysonSeriesLeft_zero]) (Submodule.mem_comap.1 v.property)⟩
  map_add' u v := Subtype.ext (funext fun t ↦ map_add _ _ _)
  map_smul' c v := Subtype.ext (funext fun t ↦ map_smul _ _ _)

/-- The classical solution of an initial value `v` is the path `t ↦ Ψ(t) v`. -/
@[simp]
private theorem coe_solutionPath (hS : Continuous S)
    (v : ↥(F₁.comap ((↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype))) :
    (solutionPath F₀ F₁ hS v : ℝ → X) = fun t ↦ dysonSeriesLeft S t (v : F₀) :=
  rfl

/-- The jets of the classical solutions lie in the kernel of `J (d/dt - A)`. -/
private theorem jetH1_solutionPath_mem_ker {A : Lp (X →L[ℝ] X) ∞ μ₁} (hA : A =ᵐ[μ₁] S)
    (hS : Continuous S) (v : ↥(F₁.comap ((↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype))) :
    jetH1 F₀ F₁ (solutionPath F₀ F₁ hS v) ∈
      ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker := by
  have hw (t : ℝ) : HasDerivAt (fun t ↦ dysonSeriesLeft S t (v : F₀))
      (S t (dysonSeriesLeft S t (v : F₀)) + (0 : ℝ → X) t) t := by
    simpa using hasDerivAt_dysonSeriesLeft_apply hS ((v : F₀) : X) t
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    boundaryValueOperator_jetH1_of_hasDerivAt (w := solutionPath F₀ F₁ hS v) hA hS
      continuous_zero hw, MemLp.toLp_zero, map_zero]

/-- The classical solution with initial value `v` vanishes in `L²` only for `v = 0`. -/
private theorem injective_jetH1_comp_solutionPath (hS : Continuous S) :
    Injective ((jetH1 F₀ F₁).comp (solutionPath F₀ F₁ hS)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hval := valueL_jetH1 (F₀ := F₀) (F₁ := F₁) (solutionPath F₀ F₁ hS v)
  rw [← LinearMap.comp_apply, hv, map_zero] at hval
  have hae : (solutionPath F₀ F₁ hS v : ℝ → X) =ᵐ[μ₁] 0 :=
    (MemLp.coeFn_toLp _).symm.trans (by rw [← hval]; exact Lp.coeFn_zero ..)
  have := ae_neBot.2 (by simp [Measure.restrict_eq_zero] : (μ₁ : Measure ℝ) ≠ 0)
  obtain ⟨t, ht⟩ := hae.exists
  simp only [coe_solutionPath, Pi.zero_apply] at ht
  -- The propagator is invertible, so it does not send `v ≠ 0` to `0`.
  refine Subtype.ext (Subtype.ext ?_)
  rw [Submodule.coe_zero, Submodule.coe_zero, ← one_apply_eq_self (F := X →L[ℝ] X) ((v : F₀) : X),
    ← dysonSeries_neg_mul_dysonSeriesLeft hS t, mul_apply_eq_comp]
  rw [ht, map_zero]

/-- **Elements of the kernel are classical.** Every element `x` of the kernel of `J (d/dt - A)` is
the jet of a classical path `w` with boundary values in `F₀` and `F₁` which solves `w' = S w` on
`[0, 1]`. Its continuous value `v` solves the shifted problem `w' - (A + c K) w = -c K v` for an
invertible shift, whose classical solution has `x` as its jet. -/
private theorem exists_eq_jetH1_of_mem_ker (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJinv : J.IsInvertible) (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0)
    (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X)
    {A : Lp (X →L[ℝ] X) ∞ μ₁} (hA : A =ᵐ[μ₁] S) (hS : Continuous S)
    (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫) {x : H1 F₀ F₁}
    (hx : x ∈ ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker) :
    ∃ (w : ℝ → X) (hwB : w ∈ boundaryPath F₀ F₁), x = jetH1 F₀ F₁ ⟨w, hwB⟩ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (S t (w t)) (Icc 0 1) t := by
  have := FiniteDimensional.completeSpace ℝ X
  -- An invertible shift `d/dt - (A + c K)`.
  set K : X →L[ℝ] X := J.inverse
  have hJK : ∀ v, J (K v) = v := hJinv.self_apply_inverse
  obtain ⟨c, hc⟩ := exists_isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator hJ
    hJinv hF₀ hF₁ hdim hA hS hSymm
  rw [isInvertible_smul_valueL_sub_iff hJinv hJK] at hc
  have hA' := add_smul_const_ae_eq hA K c
  have hSc : Continuous fun t ↦ S t + c • K := hS.add continuous_const
  have hP := (isInvertible_boundaryValueOperator_iff hA' hSc hdim).1 hc
  -- `d/dt - A` kills `x`, so `d/dt - (A + c K)` sends it to `-c K v` for its continuous value `v`.
  have hx₀ : boundaryValueOperator F₀ F₁ A x = 0 :=
    (hJinv.compLpL 2 μ₁).injective (by rw [map_zero]; simpa using hx)
  obtain ⟨v, hvc, hxv⟩ := exists_continuous_and_valueL_ae_eq x
  set f : ℝ → X := fun t ↦ -(c • K (v t))
  have hf : Continuous f := ((K.continuous.comp hvc).const_smul c).neg
  obtain ⟨w, hw, hw₀, hw₁⟩ := exists_hasDerivAt_and_mem_of_disjoint hSc hP hdim hf
  have hwB := mem_boundaryPath_of_hasDerivAt hSc hf hw hw₀ hw₁
  have hxw : x = jetH1 F₀ F₁ ⟨w, hwB⟩ := by
    refine hc.injective ?_
    rw [boundaryValueOperator_jetH1_of_hasDerivAt (w := ⟨w, hwB⟩) hA' hSc hf hw]
    refine Lp.ext ?_
    have hshift : boundaryValueOperator F₀ F₁ (A + c • Lp.const ∞ μ₁ K) x =
        -(c • K.compLpL 2 μ₁ (valueL F₀ F₁ x)) := by
      rw [boundaryValueOperator_apply, map_add, map_smul, Lp.operatorMultiplication_const,
        add_apply, smul_apply, sub_add_eq_sub_sub, ← boundaryValueOperator_apply, hx₀, zero_sub]
    rw [hshift]
    filter_upwards [Lp.coeFn_neg (c • K.compLpL 2 μ₁ (valueL F₀ F₁ x)),
      Lp.coeFn_smul c (K.compLpL 2 μ₁ (valueL F₀ F₁ x)),
      K.coeFn_compLpL (p := 2) (μ := μ₁) (valueL F₀ F₁ x), hxv, MemLp.coeFn_toLp
        (hf.memLp_restrict_Ioc 2)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.neg_apply, h₂, Pi.smul_apply, h₃, h₄, h₅]
  -- So `w = v` on `[0, 1]`, where therefore `w' = S w`.
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t ↦ (hw t).continuousAt
  have hwv : EqOn w v (Icc 0 1) := by
    have hae : w =ᵐ[volume.restrict (Ioo 0 1)] v := by
      refine (ae_restrict_congr_set Ioo_ae_eq_Ioc).2 (hxv.symm.trans ?_).symm
      rw [hxw, valueL_jetH1]
      exact MemLp.coeFn_toLp _
    have h := (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hwc.continuousOn
      hvc.continuousOn).closure hwc hvc
    rwa [closure_Ioo zero_ne_one] at h
  refine ⟨w, hwB, hxw, fun t ht ↦ ((hw t).hasDerivWithinAt (s := Icc 0 1)).congr_deriv ?_⟩
  simp [f, hwv ht]

/-- **Elements of the kernel are classical solutions.** Every element of the kernel of
`J (d/dt - A)` is the jet of a classical solution `t ↦ Ψ(t) v` of `w' = S w` with `v ∈ F₀` and
`Ψ(1) v ∈ F₁`. -/
private theorem exists_jetH1_solutionPath_eq (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJinv : J.IsInvertible) (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0)
    (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X)
    {A : Lp (X →L[ℝ] X) ∞ μ₁} (hA : A =ᵐ[μ₁] S) (hS : Continuous S)
    (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫) {x : H1 F₀ F₁}
    (hx : x ∈ ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker) :
    ∃ v, jetH1 F₀ F₁ (solutionPath F₀ F₁ hS v) = x := by
  obtain ⟨w, hwB, hxw, hwS⟩ := exists_eq_jetH1_of_mem_ker hJ hJinv hF₀ hF₁ hdim hA hS hSymm hx
  have hw₀ : w 0 ∈ F₀ := coe_zero_mem ⟨w, hwB⟩
  have hw₁ : w 1 ∈ F₁ := coe_one_mem ⟨w, hwB⟩
  -- On `[0, 1]`, `w` is the classical solution through `w 0`.
  have hew : EqOn (fun t ↦ dysonSeriesLeft S t (w 0)) w (Icc 0 1) :=
    (convex_Icc (0 : ℝ) 1).eqOn_of_hasDerivWithinAt_clm_apply hS.continuousOn
      (fun t _ ↦ (hasDerivAt_dysonSeriesLeft_apply hS (w 0) t).hasDerivWithinAt) hwS
      (left_mem_Icc.2 zero_le_one) (by simp [dysonSeriesLeft_zero])
  have hmem : (⟨w 0, hw₀⟩ : F₀) ∈ F₁.comap ((↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype) :=
    Submodule.mem_comap.2 (by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
        show dysonSeriesLeft S 1 (w 0) = w 1 from hew (right_mem_Icc.2 zero_le_one)]
      exact hw₁)
  refine ⟨⟨⟨w 0, hw₀⟩, hmem⟩, valueL_injective ?_⟩
  rw [hxw, valueL_jetH1, valueL_jetH1]
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_coe (solutionPath F₀ F₁ hS ⟨⟨w 0, hw₀⟩, hmem⟩)),
    MemLp.coeFn_toLp (memLp_coe ⟨w, hwB⟩), ae_restrict_mem measurableSet_Ioc] with t h₁ h₂ ht
  rw [h₁, h₂]
  exact hew (Ioc_subset_Icc_self ht)

section Kernel

variable (hJ : ∀ u v : X, ⟪J u, v⟫ = -⟪u, J v⟫) (hJinv : J.IsInvertible)
  (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0) (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
  (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X)
  {A : Lp (X →L[ℝ] X) ∞ μ₁} (hA : A =ᵐ[μ₁] S) (hS : Continuous S)
  (hSymm : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫)

/-- **The kernel of the asymptotic operator of a chord.** Let `J` be skew-adjoint and invertible,
let `F₀` and `F₁` be isotropic for `⟪J ·, ·⟫` with `dim F₀ + dim F₁ = dim X`, and let the
coefficient `A` be `J`-symmetric and represented by a continuous path `S`, with propagator
`Ψ = dysonSeriesLeft S`. Then the kernel of `J (d/dt - A)` on `H1 F₀ F₁` is isomorphic to the space
of initial values `v ∈ F₀` with `Ψ(1) v ∈ F₁`, by sending `v` to the jet of `t ↦ Ψ(t) v`
(`TauCeti.PathSobolev.valueL_kerCompLpLCompBoundaryValueOperatorEquiv`). -/
def kerCompLpLCompBoundaryValueOperatorEquiv :
    ↥(F₁.comap ((↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)) ≃ₗ[ℝ]
      ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A)).ker :=
  LinearEquiv.ofBijective (((jetH1 F₀ F₁).comp (solutionPath F₀ F₁ hS)).codRestrict _
      (jetH1_solutionPath_mem_ker hA hS))
    ⟨fun _ _ h ↦ injective_jetH1_comp_solutionPath hS (congrArg Subtype.val h), fun x ↦
      (exists_jetH1_solutionPath_eq hJ hJinv hF₀ hF₁ hdim hA hS hSymm x.property).imp fun _ h ↦
        Subtype.ext h⟩

/-- The kernel element of an initial value `v` is the jet of the classical solution
`t ↦ Ψ(t) v`: its value is `t ↦ Ψ(t) v` almost everywhere on `(0, 1]`. -/
theorem valueL_kerCompLpLCompBoundaryValueOperatorEquiv
    (v : ↥(F₁.comap ((↑(dysonSeriesLeft S 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype))) :
    (valueL F₀ F₁ (kerCompLpLCompBoundaryValueOperatorEquiv hJ hJinv hF₀ hF₁ hdim hA hS hSymm v)
      : ℝ → X) =ᵐ[μ₁] fun t ↦ dysonSeriesLeft S t (v : F₀) := by
  have hv : (kerCompLpLCompBoundaryValueOperatorEquiv hJ hJinv hF₀ hF₁ hdim hA hS hSymm v :
      H1 F₀ F₁) = jetH1 F₀ F₁ (solutionPath F₀ F₁ hS v) := by
    unfold kerCompLpLCompBoundaryValueOperatorEquiv
    exact congrArg Subtype.val (LinearEquiv.ofBijective_apply _ _)
  rw [hv, valueL_jetH1]
  exact MemLp.coeFn_toLp _

end Kernel

/-! ### The crossing form of a family of chords -/

omit [FiniteDimensional ℝ X] in
/-- **The `L∞` derivative of a family of coefficients.** If `S μ r` has a jointly continuous
parameter derivative `S' μ r`, then the classes `A ν` in `L∞` of the paths `S ν` have the class
`A'` of `S' μ` as their derivative at `μ`: the difference quotients of `ν ↦ S ν r` converge to
`S' μ r` uniformly in `r ∈ [0, 1]`. -/
private theorem hasDerivAt_of_forall_ae_eq {S S' : ℝ → ℝ → X →L[ℝ] X}
    (hS' : Continuous (uncurry S')) (hd : ∀ μ r, HasDerivAt (fun μ ↦ S μ r) (S' μ r) μ)
    {A : ℝ → Lp (X →L[ℝ] X) ∞ μ₁} {A' : Lp (X →L[ℝ] X) ∞ μ₁} {μ : ℝ}
    (hA : ∀ ν, A ν =ᵐ[μ₁] S ν) (hA' : A' =ᵐ[μ₁] S' μ) : HasDerivAt A A' μ := by
  -- `S' σ` tends to `S' μ` uniformly on `[0, 1]`, so the difference quotients do as well.
  have hu : TendstoUniformlyOn S' (S' μ) (𝓝 μ) (Icc 0 1) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
      obtain ⟨v, hv, hvε⟩ := isCompact_Icc.mem_uniformity_of_prod hS'.continuousOn
        (mem_univ μ) (Metric.dist_mem_uniformity hε)
      rw [nhdsWithin_univ] at hv
      filter_upwards [hv] with σ hσ r hr
      rw [dist_comm]
      exact hvε σ hσ r hr
  have hslope := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_slope_of_tendstoUniformlyOn one_pos (fun r _ σ _ ↦ hd σ r) hu)
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hslope (ε / 2) (half_pos hε)] with ν hν
  rw [dist_eq_norm, slope_def_module]
  refine (Lp.norm_le_of_ae_bound_top (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  filter_upwards [hA ν, hA μ, hA', Lp.coeFn_sub ((ν - μ)⁻¹ • (A ν - A μ)) A',
    Lp.coeFn_smul (ν - μ)⁻¹ (A ν - A μ), Lp.coeFn_sub (A ν) (A μ),
    ae_restrict_mem measurableSet_Ioc] with r h₁ h₂ h₃ h₄ h₅ h₆ hr
  rw [h₄, Pi.sub_apply, h₅, Pi.smul_apply, h₆, Pi.sub_apply, h₁, h₂, h₃, ← dist_eq_norm,
    dist_comm]
  have h := hν r (Ioc_subset_Icc_self hr)
  simp only [slope_def_module] at h
  exact h.le

/-- **The crossing form of a path of asymptotic operators of chords.** Let `ω` be a symplectic
form on `X` with `ω(u, v) = ⟪J u, v⟫`, let `F₀` and `F₁` be isotropic for it with
`dim F₀ + dim F₁ = dim X`, and let `S μ r` be a jointly continuous family of coefficients with a
jointly continuous parameter derivative `S' μ r`, which are `J`-symmetric at `μ`. If `A` and `A'`
are classes in `L∞` represented by `S μ` and `S' μ`, then the crossing form
`x ↦ ⟪-J (A' x), ι x⟫` of `J (d/dt - A)` and `-J A' ι` on the kernel of `J (d/dt - A)` is
equivalent to the crossing form `v ↦ ω(Ψ_μ(1) v, ∂_μ Ψ_μ(1) v)` of the path of subspaces
`ν ↦ Ψ_ν(1) F₀`, framed by the propagators `Ψ_ν = dysonSeriesLeft (S ν)` on `F₀`, relative to
`F₁`. -/
theorem equivalent_lagrangianCrossingForm_domainCrossingForm {ω : SymplecticForm X}
    (hω : ∀ u v, ω u v = ⟪J u, v⟫) (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0)
    (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X)
    {S S' : ℝ → ℝ → X →L[ℝ] X} (hS : Continuous (uncurry S)) (hS' : Continuous (uncurry S'))
    (hd : ∀ μ r, HasDerivAt (fun μ ↦ S μ r) (S' μ r) μ) {μ : ℝ}
    (hSymm : ∀ r u v, ⟪S μ r u, J v⟫ = ⟪J u, S μ r v⟫) {A A' : Lp (X →L[ℝ] X) ∞ μ₁}
    (hA : A =ᵐ[μ₁] S μ) (hA' : A' =ᵐ[μ₁] S' μ) :
    (ω.lagrangianCrossingForm F₁ ((↑(dysonSeriesLeft (S μ) 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)
      ((↑(deriv (fun ν ↦ dysonSeriesLeft (S ν) 1) μ) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)).Equivalent
      ((valueL F₀ F₁).domainCrossingForm ((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ A))
        (-(J.compLpL 2 μ₁).comp ((Lp.operatorMultiplication 2 A').comp (valueL F₀ F₁)))) := by
  have := FiniteDimensional.completeSpace ℝ X
  have hJ := SymplecticForm.inner_apply_left_eq_neg_of_apply_eq_inner hω
  have hJinv := SymplecticForm.isInvertible_of_apply_eq_inner hω
  have hSμ : Continuous (S μ) := hS.comp (Continuous.prodMk_right μ)
  have hSymmA : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A t u, J v⟫ = ⟪J u, A t v⟫ :=
    hA.mono fun t ht u v ↦ by rw [ht]; exact hSymm t u v
  set e := kerCompLpLCompBoundaryValueOperatorEquiv hJ hJinv hF₀ hF₁ hdim hA hSμ hSymmA
  refine ⟨{ e with map_app' := fun v ↦ ?_ }⟩
  -- The structure update states the field through `e.toFun`, which is `e`.
  change (valueL F₀ F₁).domainCrossingForm _ _ (e v) = _
  -- Along `ζ = Ψ_μ(·) v` the crossing form is `∫₀¹ ⟪J ζ, S' ζ⟫`.
  set ζ : ℝ → X := fun t ↦ dysonSeriesLeft (S μ) t (v : F₀)
  have hζ := valueL_kerCompLpLCompBoundaryValueOperatorEquiv hJ hJinv hF₀ hF₁ hdim hA hSμ hSymmA v
  have hint : ⟪(-(J.compLpL 2 μ₁).comp ((Lp.operatorMultiplication 2 A').comp (valueL F₀ F₁)))
      (e v), valueL F₀ F₁ (e v)⟫ = ∫ t in (0 : ℝ)..1, ⟪J (ζ t), S' μ t (ζ t)⟫ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [hζ, hA', Lp.coeFn_neg ((J.compLpL 2 μ₁) (Lp.operatorMultiplication 2 A'
        (valueL F₀ F₁ (e v)))), J.coeFn_compLpL (p := 2) (μ := μ₁)
        (Lp.operatorMultiplication 2 A' (valueL F₀ F₁ (e v))),
      Lp.operatorMultiplication_ae A' (valueL F₀ F₁ (e v))] with t h₁ h₂ h₃ h₄ h₅
    rw [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h₃,
      Pi.neg_apply, h₄, h₅, h₂, h₁, inner_neg_left, hJ, neg_neg, real_inner_comm]
  -- The propagators preserve `⟪J ·, ·⟫`, so this integral is `⟪J (Ψ_μ(1) v), ∂_μ Ψ_μ(1) v⟫`.
  have hskew (r : ℝ) (u w : X) :
      ((innerSL ℝ).comp J) (S μ r u) w + ((innerSL ℝ).comp J) u (S μ r w) = 0 := by
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hJ (S μ r u), hSymm,
      neg_add_cancel]
  have hprop := apply_dysonSeriesLeft_apply_deriv_dysonSeriesLeft_apply_eq_integral hS hS' hd
    ((innerSL ℝ).comp J) (t := 1) hskew ((v : F₀) : X) ((v : F₀) : X)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hprop
  rw [ContinuousLinearMap.domainCrossingForm_apply, hint,
    SymplecticForm.lagrangianCrossingForm_apply, hω]
  exact hprop.symm

/-- **The regular-crossing formula for chords.** Let `ω` be a symplectic form on `X` with
`ω(u, v) = ⟪J u, v⟫`, let `F₀` and `F₁` be isotropic for it with `dim F₀ + dim F₁ = dim X`, such
as two Lagrangian subspaces, and let `S μ r` be a jointly continuous family of coefficients, which
are `J`-symmetric for `μ ∈ [a, b]`, with a jointly continuous parameter derivative `S' μ r`. Let
`A μ` and `A' μ` be classes in `L∞` represented by `S μ` and `S' μ`. Suppose that the chords at
`a ≤ b` are nondegenerate, `Ψ_a(1) F₀ ∩ F₁ = 0 = Ψ_b(1) F₀ ∩ F₁` for the propagators
`Ψ_μ = dysonSeriesLeft (S μ)`, and that every crossing is regular: the crossing form
`v ↦ ω(Ψ_μ(1) v, ∂_μ Ψ_μ(1) v)` of the path `μ ↦ Ψ_μ(1) F₀` relative to `F₁` is nondegenerate.
Then the spectral flow of the asymptotic operators `J (d/dt - A μ)` on `H1 F₀ F₁` over `[a, b]` is
the sum over the crossings of the signatures of these crossing forms. -/
theorem domainSpectralFlow_compLpL_comp_boundaryValueOperator_eq_finsum {ω : SymplecticForm X}
    (hω : ∀ u v, ω u v = ⟪J u, v⟫) (hF₀ : ∀ u ∈ F₀, ∀ v ∈ F₀, ⟪J u, v⟫ = 0)
    (hF₁ : ∀ u ∈ F₁, ∀ v ∈ F₁, ⟪J u, v⟫ = 0)
    (hdim : Module.finrank ℝ F₀ + Module.finrank ℝ F₁ = Module.finrank ℝ X)
    {S S' : ℝ → ℝ → X →L[ℝ] X} (hS : Continuous (uncurry S)) (hS' : Continuous (uncurry S'))
    (hd : ∀ μ r, HasDerivAt (fun μ ↦ S μ r) (S' μ r) μ)
    {a b : ℝ} (hSymm : ∀ μ ∈ Icc a b, ∀ r u v, ⟪S μ r u, J v⟫ = ⟪J u, S μ r v⟫)
    {A A' : ℝ → Lp (X →L[ℝ] X) ∞ μ₁} (hA : ∀ μ, A μ =ᵐ[μ₁] S μ) (hA' : ∀ μ, A' μ =ᵐ[μ₁] S' μ)
    (hab : a ≤ b)
    (ha : Disjoint (F₀.map (↑(dysonSeriesLeft (S a) 1) : X →ₗ[ℝ] X)) F₁)
    (hb : Disjoint (F₀.map (↑(dysonSeriesLeft (S b) 1) : X →ₗ[ℝ] X)) F₁)
    (hreg : ∀ μ ∈ Ioo a b, (ω.lagrangianCrossingForm F₁
      ((↑(dysonSeriesLeft (S μ) 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)
      ((↑(deriv (fun ν ↦ dysonSeriesLeft (S ν) 1) μ) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)).Nondegenerate) :
    domainSpectralFlow (valueL F₀ F₁)
        (fun μ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ (A μ))) a b =
      ∑ᶠ μ ∈ Ioo a b, ((sigPos (ω.lagrangianCrossingForm F₁
          ((↑(dysonSeriesLeft (S μ) 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)
          ((↑(deriv (fun ν ↦ dysonSeriesLeft (S ν) 1) μ) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)) : ℤ) -
        sigNeg (ω.lagrangianCrossingForm F₁
          ((↑(dysonSeriesLeft (S μ) 1) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype)
          ((↑(deriv (fun ν ↦ dysonSeriesLeft (S ν) 1) μ) : X →ₗ[ℝ] X) ∘ₗ F₀.subtype))) := by
  have hJ := SymplecticForm.inner_apply_left_eq_neg_of_apply_eq_inner hω
  have hJinv := SymplecticForm.isInvertible_of_apply_eq_inner hω
  have hSμ (μ : ℝ) : Continuous (S μ) := hS.comp (Continuous.prodMk_right μ)
  have hSymmA (μ : ℝ) (hμ : μ ∈ Icc a b) : ∀ᵐ t ∂μ₁, ∀ u v : X, ⟪A μ t u, J v⟫ = ⟪J u, A μ t v⟫ :=
    (hA μ).mono fun t ht u v ↦ by rw [ht]; exact hSymm μ hμ t u v
  have heqv (μ : ℝ) (hμ : μ ∈ Icc a b) := equivalent_lagrangianCrossingForm_domainCrossingForm hω
    hF₀ hF₁ hdim hS hS' hd (hSymm μ hμ) (hA μ) (hA' μ)
  have hAd (μ : ℝ) : HasDerivAt A (A' μ) μ := hasDerivAt_of_forall_ae_eq hS' hd hA (hA' μ)
  have hcont : ContinuousOn A (Icc a b) := fun μ _ ↦ (hAd μ).continuousAt.continuousWithinAt
  have key := domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm
    (ι := valueL F₀ F₁) (A := fun μ ↦ (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ (A μ)))
    (A' := fun μ ↦ -(J.compLpL 2 μ₁).comp ((Lp.operatorMultiplication 2 (A' μ)).comp
      (valueL F₀ F₁))) isCompactOperator_valueL hab
    ((lipschitzWith_compLpL_comp_boundaryValueOperator J).continuous.comp_continuousOn hcont)
    (fun μ hμ ↦ inner_compLpL_comp_boundaryValueOperator_valueL hJ hF₀ hF₁ (hSymmA μ hμ))
    (fun μ hμ ↦ exists_isInvertible_smul_valueL_sub_compLpL_comp_boundaryValueOperator hJ hJinv
      hF₀ hF₁ hdim (hA μ) (hSμ μ) (hSymmA μ hμ))
    (ker_compLpL_comp_boundaryValueOperator_eq_bot hJinv.injective (hA a) (hSμ a) ha)
    (ker_compLpL_comp_boundaryValueOperator_eq_bot hJinv.injective (hA b) (hSμ b) hb)
    (fun μ _ _ ↦ by
      -- The operators depend affinely on `A`, so their difference quotients are controlled by
      -- those of `A`: `‖B ν - B μ - (ν - μ) B'‖ ≤ ‖J‖ ‖ι‖ ‖A ν - A μ - (ν - μ) A'‖`.
      refine hasDerivAt_iff_isLittleO.2 <| IsBigO.trans_isLittleO (IsBigO.of_bound
        (g := fun ν ↦ A ν - A μ - (ν - μ) • A' μ) (‖J‖ * ‖valueL F₀ F₁‖)
        (Eventually.of_forall fun ν ↦ ?_))
        (hasDerivAt_iff_isLittleO.1 (hAd μ))
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      calc _ = ‖((J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ (A ν)) -
            (J.compLpL 2 μ₁).comp (boundaryValueOperator F₀ F₁ (A μ + (ν - μ) • A' μ))) x‖ := by
            congr 1
            simp only [sub_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
              boundaryValueOperator_apply, map_add, map_sub, map_smul, add_apply, smul_apply]
            module
        _ ≤ ‖J‖ * ‖A ν - A μ - (ν - μ) • A' μ‖ * (‖valueL F₀ F₁‖ * ‖x‖) := by
            rw [sub_sub]
            exact (norm_compLpL_comp_boundaryValueOperator_sub_apply_le J _ _ x).trans
              (by gcongr; exact (valueL F₀ F₁).le_opNorm x)
        _ = _ := by ring)
    fun μ hμ _ ↦ by
      -- Regularity passes along the equivalence of the crossing forms.
      obtain ⟨i⟩ := heqv μ (Ioo_subset_Icc_self hμ)
      rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, ← i.map_radical,
        QuadraticMap.nondegenerate_iff_radical_eq_bot.1 (hreg μ hμ), Submodule.map_bot]
  rw [key]
  exact finsum_mem_congr rfl fun μ hμ ↦ by
    have h := heqv μ (Ioo_subset_Icc_self hμ)
    rw [← h.sigPos_eq, ← h.sigNeg_eq]

end PathSobolev

end TauCeti
