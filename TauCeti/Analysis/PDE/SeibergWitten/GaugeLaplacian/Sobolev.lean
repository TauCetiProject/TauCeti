/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
import TauCeti.Topology.Algebra.Module.Complement
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Linear gauge slices of the Seiberg–Witten equations on Sobolev spaces

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, without boundary, and `W → M` a complex
vector bundle with a smooth fibre metric, for instance the half-spinor bundle `W⁺` of a `Spinᶜ`
structure on a four-manifold with the real part of its Hermitian metric. Let `n < 2 s`. At a
configuration whose spinor `ψ` is only of class `H^s`, the infinitesimal gauge action of the
imaginary function `i f` and its formal `L²` adjoint are the bounded operators

* `d₀ f = (-2 df, f · i ψ)`, from `H^(s + 1)` to `H^s(T*M) × H^s(W)`
  (`TauCeti.SeibergWitten.sobolevGaugeDirection`);
* `d₀*(a, φ) = -2 d*a + ⟪i ψ, φ⟫`, from `H^s(T*M) × H^s(W)` to `H^(s - 1)`
  (`TauCeti.SeibergWitten.sobolevGaugeAdjoint`).

Pairing one-forms by the metric of `T*M` induced by that of `M`, `d₀*` is the `L²` adjoint of `d₀`:
`∫ ⟪d₀ f, (a, φ)⟫ dV = ∫ f d₀*(a, φ) dV` when `a` is of class `H^(s + 1)`, so that `d₀*(a, φ)` is
an `H^s` function and the products are defined. This follows by density from integration by parts
for smooth sections. Neither operator involves the connection of the configuration. As in
`TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian`, which treats them on smooth functions, an
imaginary form `i a` is indexed by the real form `a`; there one-forms are written as vector fields,
so `-2 d*a` becomes `2 div X`. The composite is the gauge-fixing Laplacian

`d₀* d₀ f = 4 Δ⁺f + ⟪i ψ, i ψ⟫ f = 4 (Δ⁺ + ⟪i ψ, i ψ⟫ / 4) f`

(`TauCeti.SeibergWitten.sobolevGaugeAdjoint_sobolevGaugeDirection`), four times a Schrödinger
operator whose potential is only `H^s`, and `⟪i ψ, i ψ⟫ = ⟪ψ, ψ⟫` if the metric is invariant under
multiplication by `i`
(`TauCeti.SquareChartPartition.sobolevInnerL_sobolevComplexStructureL_sobolevComplexStructureL`).

If `M` is connected and `ψ ≠ 0`, this operator is an isomorphism `H^(s + 1) → H^(s - 1)`. At
`ψ = 0` it is `4 Δ⁺`, which is not invertible: the infinitesimal stabilizer `ker d₀` of a reducible
configuration is the line of constant functions
(`TauCeti.SeibergWitten.ker_sobolevGaugeDirection_zero`), and the functions of mean value zero are a
complement
(`TauCeti.SeibergWitten.isTopCompl_ker_sobolevIntegralL_ker_sobolevGaugeDirection_zero`). In both
cases the gauge directions and the **linear slice** `ker d₀*` are complementary closed subspaces,

`H^s(T*M) × H^s(W) = d₀ H^(s + 1) ⊕ ker d₀*`,

the splitting that the inverse function theorem needs to construct local slices for the gauge
action at `ψ` (`TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian.NonlinearSlice`).

## Main definitions

* `TauCeti.SeibergWitten.sobolevGaugeDirection`: the infinitesimal gauge action `d₀`.
* `TauCeti.SeibergWitten.sobolevGaugeAdjoint`: its formal adjoint `d₀*`.

## Main results

* `sobolevIntegralL_sobolevGaugeDirection_eq_sobolevIntegralL_sobolevGaugeAdjoint`, in the
  namespace `TauCeti.SeibergWitten`, with `TauCeti.SeibergWitten.sobolevGaugeAdjoint_inclusion`:
  `d₀*` is the `L²` adjoint of `d₀`.
* `TauCeti.SeibergWitten.sobolevGaugeAdjoint_sobolevGaugeDirection`: the formula for `d₀* d₀`.
* `TauCeti.SeibergWitten.isInvertible_sobolevGaugeAdjoint_comp_sobolevGaugeDirection`: for `ψ ≠ 0`
  on a connected manifold, `d₀* d₀ : H^(s + 1) → H^(s - 1)` is an isomorphism.
* `TauCeti.SeibergWitten.isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint`: the
  splitting into the gauge directions and the linear slice, for every `ψ`.
* `TauCeti.SeibergWitten.ker_sobolevGaugeDirection_zero`: for `ψ = 0`, the infinitesimal stabilizer
  `ker d₀` is the line of constant functions.
* `TauCeti.SeibergWitten.isTopCompl_ker_sobolevIntegralL_ker_sobolevGaugeDirection_zero`: for
  `ψ = 0`, the functions of mean value zero are a complement of the infinitesimal stabilizer.
* `TauCeti.SeibergWitten.existsUnique_sobolevGaugeAdjoint_sub_sobolevGaugeDirection_eq_zero`:
  for `ψ ≠ 0`, every variation of the configuration is moved into the slice by exactly one
  gauge direction.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4 (the
  gauge action on Sobolev completions and its local slices).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (slices for the action of the gauge group on Sobolev spaces of connections).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten

open BundleDistribution SquareChartPartition TauCeti.Manifold CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### The infinitesimal gauge action and its adjoint -/

/-- **The infinitesimal gauge action on Sobolev spaces** at a configuration with spinor
`ψ ∈ H^s(W)`, for `n < 2 s`: the bounded operator `d₀ f = (-2 df, f · i ψ)` from `H^(s + 1)` to
`H^s(T*M) × H^s(W)`. -/
def sobolevGaugeDirection (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ψ : C.sobolevSpace s) :
    A.sobolevSpace (s + 1) →L[ℝ] B.sobolevSpace s × C.sobolevSpace s :=
  ((-2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).sobolevCovariantDerivativeCLM A B le_rfl).prod
      ((A.sobolevSMulL C hs).flip (C.sobolevComplexStructureL s ψ) ∘L A.inclusion (lt_add_one s).le)

/-- The defining formula `d₀ f = (-2 df, f · i ψ)`. -/
theorem sobolevGaugeDirection_apply (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ψ : C.sobolevSpace s) (f : A.sobolevSpace (s + 1)) :
    sobolevGaugeDirection A B C hs ψ f =
      ((-2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M)
        ℝ).sobolevCovariantDerivativeCLM A B le_rfl f,
        A.sobolevSMulL C hs (A.inclusion (lt_add_one s).le f) (C.sobolevComplexStructureL s ψ)) :=
  (rfl)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F W]

local instance instIsContMDiffRiemannianBundleOneTangentSpaceSobolevGauge :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- **The formal adjoint of the infinitesimal gauge action on Sobolev spaces** at a configuration
with spinor `ψ ∈ H^s(W)`, for `n < 2 s`: the bounded operator `d₀*(a, φ) = -2 d*a + ⟪i ψ, φ⟫` from
`H^s(T*M) × H^s(W)` to `H^(s - 1)`. Here `d*` is the formal adjoint of `d` for the Levi-Civita
connection. On one-forms of class `H^(s + 1)` it is the `L²` adjoint of
`TauCeti.SeibergWitten.sobolevGaugeDirection`. -/
def sobolevGaugeAdjoint (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ψ : C.sobolevSpace s) :
    B.sobolevSpace s × C.sobolevSpace s →L[ℝ] A.sobolevSpace (s - 1) :=
  ((-2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M) ℝ).sobolevFormalAdjointCLM A B
      (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le) ∘L ContinuousLinearMap.fst ℝ _ _ +
    (A.inclusion (sub_one_lt s).le ∘L A.sobolevInnerL C hs (C.sobolevComplexStructureL s ψ)) ∘L
      ContinuousLinearMap.snd ℝ _ _

/-- The defining formula `d₀*(a, φ) = -2 d*a + ⟪i ψ, φ⟫`. -/
theorem sobolevGaugeAdjoint_apply (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ψ : C.sobolevSpace s) (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevGaugeAdjoint A B C hs ψ p =
      (-2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M) ℝ).sobolevFormalAdjointCLM A B
        (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le p.1 +
      A.inclusion (sub_one_lt s).le (A.sobolevInnerL C hs (C.sobolevComplexStructureL s ψ) p.2) :=
  (rfl)

variable {A B C}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F W] in
/-- At the zero spinor, `d₀ f = (-2 df, 0)`. -/
@[simp]
theorem sobolevGaugeDirection_zero_apply (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (f : A.sobolevSpace (s + 1)) :
    sobolevGaugeDirection A B C hs 0 f = ((-2 : ℝ) • (CovariantDerivative.trivial (I := I₀)
      (M := M) ℝ).sobolevCovariantDerivativeCLM A B le_rfl f, 0) := by
  rw [sobolevGaugeDirection_apply, map_zero, map_zero]

/-- At the zero spinor, `d₀*(a, φ) = -2 d*a`. -/
@[simp]
theorem sobolevGaugeAdjoint_zero_apply (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (p : B.sobolevSpace s × C.sobolevSpace s) :
    sobolevGaugeAdjoint A B C hs 0 p = (-2 : ℝ) • (CovariantDerivative.trivial (I := I₀)
      (M := M) ℝ).sobolevFormalAdjointCLM A B (leviCivitaConnection I₀ M)
        (sub_add_cancel s 1).le p.1 := by
  rw [sobolevGaugeAdjoint_apply, map_zero, ContinuousLinearMap.map_zero₂, map_zero, add_zero]

/-- On a one-form `a ∈ H^(s + 1)(T*M)`, the value `d₀*(a, φ) = -2 d*a + ⟪i ψ, φ⟫ ∈ H^(s - 1)` is
the function computed in `H^s`. -/
theorem sobolevGaugeAdjoint_inclusion (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ψ : C.sobolevSpace s) (a : B.sobolevSpace (s + 1)) (φ : C.sobolevSpace s) :
    sobolevGaugeAdjoint A B C hs ψ (B.inclusion (lt_add_one s).le a, φ) =
      A.inclusion (sub_one_lt s).le ((-2 : ℝ) • (CovariantDerivative.trivial (I := I₀) (M := M)
        ℝ).sobolevFormalAdjointCLM A B (leviCivitaConnection I₀ M) le_rfl a +
          A.sobolevInnerL C hs (C.sobolevComplexStructureL s ψ) φ) := by
  rw [sobolevGaugeAdjoint_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
    inclusion_sobolevFormalAdjointCLM, sobolevFormalAdjointCLM_inclusion]

/-- **`d₀*` is the `L²` adjoint of `d₀`.** Let `f ∈ H^(s + 1)`, let `a ∈ H^(s + 1)(T*M)` and
`φ ∈ H^s(W)`, and let `g ∈ H^s` be the function `d₀*(a, φ) = -2 d*a + ⟪i ψ, φ⟫`. Then
`∫ ⟪-2 df, a⟫ dV + ∫ ⟪f · i ψ, φ⟫ dV = ∫ f g dV`, where one-forms are paired by the
Hilbert–Schmidt metric, the metric of `T*M` induced by that of `M`. -/
theorem sobolevIntegralL_sobolevGaugeDirection_eq_sobolevIntegralL_sobolevGaugeAdjoint
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ψ : C.sobolevSpace s) (f : A.sobolevSpace (s + 1))
    (a : B.sobolevSpace (s + 1)) (φ : C.sobolevSpace s) {g : A.sobolevSpace s}
    (hg : A.inclusion (sub_one_lt s).le g =
      sobolevGaugeAdjoint A B C hs ψ (B.inclusion (lt_add_one s).le a, φ)) :
    A.sobolevIntegralL s (B.sobolevBilinOfFinrankLtTwoMulL B A
        (hilbertSchmidtRiemannianMetric I₀ M ∞ ℝ (Trivial M ℝ)).toBilinearSection hs
        (sobolevGaugeDirection A B C hs ψ f).1 (B.inclusion (lt_add_one s).le a)) +
      A.sobolevIntegralL s (A.sobolevInnerL C hs (sobolevGaugeDirection A B C hs ψ f).2 φ) =
    A.sobolevIntegralL s (A.sobolevSMulL A hs (A.inclusion (lt_add_one s).le f) g) := by
  rw [sobolevGaugeAdjoint_inclusion] at hg
  -- The `d` part is integration by parts, the spinor part is linearity over functions.
  rw [A.inclusion_injective _ hg, sobolevGaugeDirection_apply, ContinuousLinearMap.map_smul₂,
    ContinuousLinearMap.map_smul,
    sobolevIntegralL_sobolevCovariantDerivativeCLM_eq_sobolevIntegralL_sobolevSMulL,
    sobolevInnerL_sobolevSMulL_left]
  simp only [map_add, map_smul]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F W] in
/-- `d* d f = Δ⁺f` for `f ∈ H^(s + 1)`, where `d*` acts from `H^s` to `H^(s - 1)`. -/
private theorem sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM_trivial
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
      fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (f : A.sobolevSpace (s + 1)) :
    (CovariantDerivative.trivial (I := I₀) (M := M) ℝ).sobolevFormalAdjointCLM A B
      (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le
        ((CovariantDerivative.trivial (I := I₀) (M := M) ℝ).sobolevCovariantDerivativeCLM A B
          le_rfl f) = sobolevLaplacian A (by linarith) f := by
  rw [sobolevLaplacian_def]
  exact DFunLike.congr_fun ((CovariantDerivative.trivial (I := I₀) (M := M)
    ℝ).sobolevFormalAdjointCLM_comp_sobolevCovariantDerivativeCLM A B
      (leviCivitaConnection I₀ M) (sub_add_cancel s 1).le le_rfl) f

/-- **The gauge-fixing Laplacian on Sobolev spaces**: `d₀* d₀ = 4 (Δ⁺ + ⟪i ψ, i ψ⟫ / 4)`, four times
the Schrödinger operator with the `H^s` potential `⟪i ψ, i ψ⟫ / 4`. -/
theorem sobolevGaugeAdjoint_sobolevGaugeDirection (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ψ : C.sobolevSpace s) (f : A.sobolevSpace (s + 1)) :
    sobolevGaugeAdjoint A B C hs ψ (sobolevGaugeDirection A B C hs ψ f) =
      (4 : ℝ) • sobolevSchrodinger A hs
        ((4⁻¹ : ℝ) • A.sobolevInnerL C hs (C.sobolevComplexStructureL s ψ)
          (C.sobolevComplexStructureL s ψ)) f := by
  rw [sobolevGaugeDirection_apply, sobolevGaugeAdjoint_apply, sobolevSchrodinger_apply]
  simp only [map_smul, smul_apply, smul_add,
    sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM_trivial]
  rw [sobolevInnerL_sobolevSMulL_right, sobolevSMulL_comm, smul_smul, smul_smul]
  norm_num

/-- **The gauge-fixing Laplacian is an isomorphism** `d₀* d₀ : H^(s + 1) → H^(s - 1)` at a spinor
`ψ ≠ 0` of class `H^s` on a connected manifold. -/
theorem isInvertible_sobolevGaugeAdjoint_comp_sobolevGaugeDirection [PreconnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {ψ : C.sobolevSpace s} (hψ : ψ ≠ 0) :
    (sobolevGaugeAdjoint A B C hs ψ ∘L sobolevGaugeDirection A B C hs ψ).IsInvertible := by
  obtain ⟨u, hu, hu'⟩ := C.exists_ofSection_eq_toDistribution (nonneg_of_finrank_lt_two_mul hs)
    (C.sobolevComplexStructureL s ψ)
  have hP : A.toDistribution s
      ((4⁻¹ : ℝ) • A.sobolevInnerL C hs (C.sobolevComplexStructureL s ψ)
        (C.sobolevComplexStructureL s ψ)) =
        ofSection I₀ ℝ (W := Trivial M ℝ) ((4⁻¹ : ℝ) • fun x ↦ inner ℝ (u x) (u x)) := by
    rw [map_smul, toDistribution_sobolevInnerL hs hu hu hu'.symm hu'.symm]
    exact (ofSection_smul _ _).symm
  obtain ⟨e, he⟩ := isInvertible_sobolevSchrodinger hs
    (fun x ↦ mul_nonneg (by norm_num) real_inner_self_nonneg) hP (by simpa using hψ)
  refine ⟨e.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (4 : ℝ) four_ne_zero)), ?_⟩
  ext1 f
  refine Eq.trans ?_ (sobolevGaugeAdjoint_sobolevGaugeDirection hs ψ f).symm
  rw [← he]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0]

/-- The infinitesimal gauge action at a spinor `ψ ≠ 0` on a connected manifold is injective. -/
theorem sobolevGaugeDirection_injective [PreconnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {ψ : C.sobolevSpace s} (hψ : ψ ≠ 0) :
    Function.Injective (sobolevGaugeDirection A B C hs ψ) :=
  .of_comp (f := sobolevGaugeAdjoint A B C hs ψ)
    (isInvertible_sobolevGaugeAdjoint_comp_sobolevGaugeDirection hs hψ).injective

/-- If `Y = D X ⊕ ker S`, then `Y × Z` is the direct sum of the range of `f ↦ (-2 D f, 0)` and the
kernel of `(a, φ) ↦ -2 S a`. -/
private theorem isTopCompl_range_ker_of_eq_neg_two_smul {X Y Z R : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {D : X →L[ℝ] Y} {S : Y →L[ℝ] R} (h : D.range.IsTopCompl S.ker) {T : X →L[ℝ] Y × Z}
    {P : Y × Z →L[ℝ] R} (hT : ∀ f, T f = ((-2 : ℝ) • D f, 0))
    (hP : ∀ p, P p = (-2 : ℝ) • S p.1) : T.range.IsTopCompl P.ker := by
  have hr : T.range = D.range.prod ⊥ := by
    ext ⟨a, φ⟩
    simp only [LinearMap.mem_range, Submodule.mem_prod, Submodule.mem_bot,
      ContinuousLinearMap.coe_coe, hT, Prod.mk.injEq]
    refine ⟨fun ⟨f, hf, hφ⟩ ↦ ⟨⟨(-2 : ℝ) • f, by rw [map_smul, hf]⟩, hφ.symm⟩,
      fun ⟨⟨f, hf⟩, hφ⟩ ↦ ⟨(-2 : ℝ)⁻¹ • f, ?_, hφ.symm⟩⟩
    rw [map_smul, smul_smul, hf]
    norm_num
  have hk : P.ker = S.ker.prod ⊤ := by
    ext p
    simp [hP]
  rw [hr, hk]
  exact h.prod Submodule.isTopCompl_bot_top

/-- **The linear gauge slice on Sobolev spaces.** At every spinor `ψ` of class `H^s` on a connected
manifold, `H^s(T*M) × H^s(W)` is the topological direct sum of the gauge directions
`d₀ H^(s + 1)` and the slice `ker d₀*`. -/
theorem isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint [PreconnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ψ : C.sobolevSpace s) :
    (sobolevGaugeDirection A B C hs ψ).range.IsTopCompl (sobolevGaugeAdjoint A B C hs ψ).ker := by
  obtain rfl | hψ := eq_or_ne ψ 0
  · -- The splitting of one-forms into exact and coclosed ones, and all spinors.
    exact isTopCompl_range_ker_of_eq_neg_two_smul
      ((isMetricCompatible_trivial (I := I₀) (M := M)
        (F := ℝ)).isTopCompl_range_ker_sobolevCovariantDerivativeCLM A B s)
      (sobolevGaugeDirection_zero_apply hs) (sobolevGaugeAdjoint_zero_apply hs)
  · exact ContinuousLinearMap.isTopCompl_range_ker_of_isInvertible_comp
      (isInvertible_sobolevGaugeAdjoint_comp_sobolevGaugeDirection hs hψ)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F W] in
/-- **The infinitesimal stabilizer of a reducible configuration.** At the spinor `ψ = 0` on a
connected manifold, the kernel of the infinitesimal gauge action `d₀ f = (-2 df, 0)` is the line of
constant functions. -/
theorem ker_sobolevGaugeDirection_zero [PreconnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    (sobolevGaugeDirection A B C hs 0).ker =
      ℝ ∙ A.ofContMDiffSection (s + 1) ⟨fun _ ↦ (1 : ℝ), Trivial.contMDiff_mk_const 1⟩ := by
  set e : Cₛ^∞⟮I₀; ℝ, Trivial M ℝ⟯ := ⟨fun _ ↦ (1 : ℝ), Trivial.contMDiff_mk_const 1⟩ with he
  refine le_antisymm (fun f hf ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · -- A function with `d₀ f = 0` is harmonic, and harmonic functions are constant.
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sobolevGaugeDirection_zero_apply,
      Prod.mk_eq_zero] at hf
    have hΔ : sobolevLaplacian A (t := s - 1) (by linarith) f = 0 := by
      rw [← sobolevFormalAdjointCLM_sobolevCovariantDerivativeCLM_trivial B f,
        (smul_eq_zero.1 hf.1).resolve_left (by norm_num), map_zero]
    obtain ⟨v, rfl, hv⟩ :=
      exists_ofContMDiffSection_eq_and_forall_eq_of_sobolevLaplacian_eq_zero _ hΔ
    rw [Submodule.mem_span_singleton]
    obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty M
    · exact ⟨0, by rw [← map_smul]; exact congrArg _ (ContMDiffSection.ext isEmptyElim)⟩
    · refine ⟨v x₀, ?_⟩
      rw [← map_smul]
      exact congrArg _ (ContMDiffSection.ext fun x ↦ by simp [he, hv x x₀])
  · have hd : (CovariantDerivative.trivial (I := I₀) (M := M) ℝ).smoothCovariantDerivative e =
        0 := ContMDiffSection.ext fun x ↦ by simp [he, trivial_apply, mvfderiv_const]
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sobolevGaugeDirection_zero_apply,
      sobolevCovariantDerivativeCLM_ofContMDiffSection, hd, map_zero, smul_zero, Prod.mk_zero_zero]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F W] in
/-- **A complement of the infinitesimal stabilizer of a reducible configuration.** At the spinor
`ψ = 0` on a connected manifold, the functions of mean value zero are a closed complement of the
kernel of the infinitesimal gauge action, which is the line of constant functions by
`TauCeti.SeibergWitten.ker_sobolevGaugeDirection_zero`. -/
theorem isTopCompl_ker_sobolevIntegralL_ker_sobolevGaugeDirection_zero [ConnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    (A.sobolevIntegralL (s + 1)).ker.IsTopCompl (sobolevGaugeDirection A B C hs 0).ker := by
  rw [ker_sobolevGaugeDirection_zero]
  refine ContinuousLinearMap.isTopCompl_ker_span_singleton ?_
  -- The integral of the constant function `1` is the volume of `M`, which is not zero.
  borelize M
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
  rw [sobolevIntegralL_ofContMDiffSection]
  simp [MeasureTheory.measureReal_eq_zero_iff, NeZero.ne (riemannianVolume I₀ M)]

/-- **Moving a variation into the slice.** At a spinor `ψ ≠ 0` of class `H^s` on a connected
manifold, for every variation `p = (a, φ)` of class `H^s` there is exactly one `f ∈ H^(s + 1)` such
that `p - d₀ f` lies in the slice `ker d₀*`. -/
theorem existsUnique_sobolevGaugeAdjoint_sub_sobolevGaugeDirection_eq_zero [PreconnectedSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {ψ : C.sobolevSpace s} (hψ : ψ ≠ 0)
    (p : B.sobolevSpace s × C.sobolevSpace s) :
    ∃! f, sobolevGaugeAdjoint A B C hs ψ (p - sobolevGaugeDirection A B C hs ψ f) = 0 := by
  -- The solution is `f = (d₀* d₀)⁻¹ d₀* p`: the left inverse of `d₀` along the slice, at `p`.
  have h := isInvertible_sobolevGaugeAdjoint_comp_sobolevGaugeDirection (A := A) (B := B) hs hψ
  refine ⟨_, ContinuousLinearMap.sub_apply_leftInverseAlong_mem_ker h p, fun g hg ↦ ?_⟩
  have hg' : sobolevGaugeDirection A B C hs ψ g + -p ∈ (sobolevGaugeAdjoint A B C hs ψ).ker := by
    rw [← sub_eq_add_neg, ← neg_sub p, neg_mem_iff]
    exact hg
  rw [(ContinuousLinearMap.apply_add_mem_ker_iff h).1 hg', map_neg, neg_neg]

end TauCeti.SeibergWitten
