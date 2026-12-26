/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.MeasureTheory.Group.Convolution.RightRegularIntegral
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Bessel functions of a type on the split unitary group

Let `G = G_N` be the unitary group of the split form of `diag(1_κ, -N)` over `ℂ`
(`TauCeti.splitGram ϱ (TauCeti.middleGram N)`, on the basis `e_a`, `x_i`, `z`, `e*_a`), with its
unipotent Bessel group `U = TauCeti.besselU`, the embedding `ι = TauCeti.splitInclusion ϱ N` of
the unitary group `U(κ)` of `X₀ = ℂ^κ`, and the Bessel subgroup `S = TauCeti.besselS`. For `N = 1`
this is the real group `G₁`, of signature `(ϱ + #κ, ϱ + 1)`.

Let `ψ(c) = exp(c - star c)` (`TauCeti.besselAddChar`), an additive character of `ℂ` with values
of norm one, and let `σ(n)` be the sum of the entries of `n` just above the diagonal of its block on
the frame `(e₀, …, e_{ϱ-1}, z)` (`TauCeti.besselSimpleRootSum`). For a unitary representation
`π : U(κ) →* (E ≃ₗᵢ[ℂ] E)` on a complex normed space `E` (for instance `E = ℂ^I` with the
standard hermitian norm), a **Bessel function of type `π`** (`TauCeti.IsBesselFunction`) is a
bounded strongly measurable `W : G → E` with

* `W(n y) = ψ(σ(n)) • W(y)` for `n ∈ U`;
* `W(ι(h) y) = π(h) (W(y))` for `h ∈ U(κ)`.

The phase `ψ(σ(n))` has norm one; as a point of the unit circle it is `TauCeti.besselPhase n`,
and the first condition reads `W(n • y) = besselPhase n • W(y)` for the action of `U` on `G` by
left multiplication (`TauCeti.IsBesselFunction.apply_smul`).

No representation of `G` enters the definition. A Bessel functional `ℓ` of a unitary
representation of `G` gives the Bessel functions `y ↦ ℓ(π(y) x)` when these are bounded, but
a Bessel function in the sense here need not arise in this way.

When `N` is a nonzero real number, `S = U ι(U(κ))`, so an element `s ∈ S` acts on a Bessel
function by a scalar of norm one and a linear isometry that do not depend on the point
(`TauCeti.IsBesselFunction.exists_apply_mul_eq`). Hence norms of Bessel functions and of their
weighted integrals are invariant under `S`: `‖W(s y)‖ = ‖W(y)‖`
(`TauCeti.IsBesselFunction.norm_apply_mul`) and
`‖∫ β(y) W(s g y) dμ(y)‖ = ‖∫ β(y) W(g y) dμ(y)‖`
(`TauCeti.IsBesselFunction.norm_integral_mul`). These invariances are what Schur's bound for
Bessel functions needs to pass from `G` to `S\G`.

## Main definitions

* `TauCeti.besselAddChar`: the additive character `c ↦ exp(c - star c)` of `ℂ`.
* `TauCeti.besselPhase n`: the phase `ψ(σ(n))` of `n ∈ U`, as a point of the unit circle.
* `TauCeti.IsBesselFunction π W`: `W` is a Bessel function of type `π`.

## Main results

* `TauCeti.norm_besselAddChar`: `‖ψ(c)‖ = 1`.
* `TauCeti.besselAddChar_besselSimpleRootSum`: `ψ(σ(s)) = exp(tr(C s))` on `S`, for the fixed
  matrix `C = TauCeti.besselTraceMatrix ϱ T` with `tr(C u) = σ(u) + star σ(u⁻¹)`.
* `TauCeti.IsBesselFunction.smul_of_apply_mul_left`, `TauCeti.IsBesselFunction.const_smul`: products
  with bounded real functions invariant under `S`, and complex multiples, are again Bessel
  functions of type `π`.
* `TauCeti.IsBesselFunction.exists_apply_mul_eq`: `W(s y) = c • A(W(y))` for `s ∈ S`, with
  `‖c‖ = 1` and `A` a linear isometry, independent of `y`.
* `TauCeti.IsBesselFunction.norm_apply_mul`, `TauCeti.IsBesselFunction.norm_integral_mul`: the
  invariance of norms under `S`.
* `TauCeti.IsBesselFunction.memLp_top_comp_mul`,
  `TauCeti.IsBesselFunction.integrable_smul_comp_mul`: translates `y ↦ W(b y)` are essentially
  bounded, and integrable against an integrable weight.
* `TauCeti.IsBesselFunction.integral_smul_apply_mul`: right convolution with an integrable kernel
  preserves Bessel functions of type `π`.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), §12, for Bessel subgroups, their characters and Bessel models.
* The definition and the invariance under `S` follow the Lean project grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/DiscreteSeries/Bessel/Basic.lean` (declaration `New.IsBesselFunction`) and
  `src/Lib/DiscreteSeries/Bessel/SchurBound.lean` (declarations
  `New.IsBesselFunction.enorm_integral_besselS_mul` and `New.IsBesselFunction.enorm_besselS_mul`),
  `src/New/Spanning/Bessel/SchurBound.lean` (declaration
  `New.IsBesselFunction.convolve_of_integrable`, revision `72fead1`) and
  `src/New/Spanning/Bessel/CutTailBound.lean` (declaration
  `New.IsBesselFunction.smul_of_invariant`, revision `72fead1`).
  There `N = 1`, the values lie in `ℂ^I` and `π` is a homomorphism to unitary matrices; here `N`
  is any nonzero real number and `π` takes values in the linear isometries of any complex normed
  space.
-/

public section

open Matrix MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

/-! ### The character `ψ` -/

/-- The additive character `ψ(c) = exp(c - star c)` of `ℂ`, by which Bessel functions transform
under the unipotent Bessel group. -/
noncomputable def besselAddChar : AddChar ℂ ℂ where
  toFun c := Complex.exp (c - conj c)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [map_add, ← Complex.exp_add, add_sub_add_comm]

@[simp] theorem besselAddChar_apply (c : ℂ) : besselAddChar c = Complex.exp (c - conj c) :=
  (rfl)

/-- The character `ψ` takes values of norm one, since `c - star c` is purely imaginary. -/
theorem norm_besselAddChar (c : ℂ) : ‖besselAddChar c‖ = 1 := by
  rw [besselAddChar_apply, Complex.norm_exp, Complex.sub_re, Complex.conj_re, sub_self,
    Real.exp_zero]

/-- The character `ψ` is continuous. -/
@[fun_prop]
theorem continuous_besselAddChar : Continuous besselAddChar := by
  simp_rw [funext besselAddChar_apply]
  fun_prop

/-- On the Bessel subgroup the character `ψ ∘ σ` is `s ↦ exp(tr(C s))`, for the fixed matrix
`C = TauCeti.besselTraceMatrix ϱ T`: it is the restriction to `S` of a function given by a formula
on the whole unitary group of the split form. -/
theorem besselAddChar_besselSimpleRootSum {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ} {s : unitaryGroupOf (splitGram ϱ T)}
    (hs : s ∈ besselS ϱ T) :
    besselAddChar (besselSimpleRootSum s) = Complex.exp (trace (besselTraceMatrix ϱ T *
      ((s : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ))) := by
  rw [besselAddChar_apply, trace_besselTraceMatrix_mul_of_mem_besselS hs, Complex.star_def]

/-! ### Bessel functions -/

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℂ}

/-- The phase `ψ(σ(n))` of an element `n` of the unipotent Bessel group, as a point of the unit
circle. A Bessel function transforms by it under `n`. -/
noncomputable def besselPhase (n : besselU ϱ (middleGram (κ := κ) N)) : Circle :=
  ⟨besselAddChar (besselSimpleRootSum n.val), mem_sphere_zero_iff_norm.2 (norm_besselAddChar _)⟩

@[simp]
theorem coe_besselPhase (n : besselU ϱ (middleGram (κ := κ) N)) :
    (besselPhase n : ℂ) = besselAddChar (besselSimpleRootSum n.val) :=
  (rfl)

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (ϱ N) in
/-- A **Bessel function of type `π`** on the unitary group `G` of the split form of
`diag(1_κ, -N)`, for a unitary representation `π` of `U(κ)` on `E`: a bounded strongly measurable
`W : G → E` with `W(n y) = ψ(σ(n)) • W(y)` for `n` in the unipotent Bessel group `U` and
`W(ι(h) y) = π(h) (W(y))` for `h ∈ U(κ)`. -/
structure IsBesselFunction (π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E))
    (W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E) : Prop where
  /-- A Bessel function is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable W
  /-- A Bessel function is bounded. -/
  exists_norm_le : ∃ C, ∀ y, ‖W y‖ ≤ C
  /-- A Bessel function transforms by the character `ψ ∘ σ` under `U`. -/
  apply_mul_of_mem_besselU : ∀ n ∈ besselU ϱ (middleGram N), ∀ y,
    W (n * y) = besselAddChar (besselSimpleRootSum n) • W y
  /-- A Bessel function of type `π` transforms by `π` under `ι(U(κ))`. -/
  apply_splitInclusion_mul : ∀ h y, W (splitInclusion ϱ N h * y) = π h (W y)

namespace IsBesselFunction

variable {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
  {W : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E}

/-- The zero function is a Bessel function of every type. -/
@[simp]
theorem zero : IsBesselFunction ϱ N π (0 : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → E)
    where
  stronglyMeasurable := stronglyMeasurable_zero
  exists_norm_le := ⟨0, fun _ ↦ by simp⟩
  apply_mul_of_mem_besselU _ _ _ := by simp
  apply_splitInclusion_mul _ _ := by simp

/-- A Bessel function multiplied by a bounded measurable real function that is invariant under left
translation by the Bessel subgroup is a Bessel function of the same type. -/
theorem smul_of_apply_mul_left (hW : IsBesselFunction ϱ N π W)
    {a : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℝ}
    (ha : StronglyMeasurable a) {K : ℝ} (haK : ∀ y, ‖a y‖ ≤ K)
    (haS : ∀ (s : besselS ϱ (middleGram (κ := κ) N)) y, a (s.val * y) = a y) :
    IsBesselFunction ϱ N π fun y ↦ a y • W y := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  refine ⟨ha.smul hW.stronglyMeasurable, ⟨K * C, fun y ↦ ?_⟩, fun u hu y ↦ ?_, fun h y ↦ ?_⟩
  · rw [norm_smul]
    exact mul_le_mul (haK y) (hC y) (norm_nonneg _) ((norm_nonneg _).trans (haK y))
  · rw [haS ⟨u, besselU_le_partialUnitriangularSubgroup _ hu⟩, hW.apply_mul_of_mem_besselU u hu,
      smul_comm]
  · rw [haS ⟨_, besselH_le_besselS (splitInclusion_mem_floorFixingSubgroup N h)⟩,
      hW.apply_splitInclusion_mul, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

/-- A complex multiple of a Bessel function is a Bessel function of the same type. -/
theorem const_smul (hW : IsBesselFunction ϱ N π W) (c : ℂ) : IsBesselFunction ϱ N π (c • W) := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  refine ⟨hW.stronglyMeasurable.const_smul c, ⟨‖c‖ * C, fun y ↦ ?_⟩, fun u hu y ↦ ?_,
    fun h y ↦ ?_⟩
  · rw [Pi.smul_apply, norm_smul]
    gcongr
    exact hC y
  · rw [Pi.smul_apply, Pi.smul_apply, hW.apply_mul_of_mem_besselU u hu, smul_comm]
  · rw [Pi.smul_apply, Pi.smul_apply, hW.apply_splitInclusion_mul, map_smul]

/-- A Bessel function transforms by the phase `TauCeti.besselPhase n` under left multiplication by
an element `n` of the unipotent Bessel group. -/
theorem apply_smul (hW : IsBesselFunction ϱ N π W) (n : besselU ϱ (middleGram (κ := κ) N))
    (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    W (n • y) = (besselPhase n : ℂ) • W y := by
  rw [Subgroup.smul_def, coe_besselPhase]
  exact hW.apply_mul_of_mem_besselU n n.property y

/-- **The Bessel subgroup acts on a Bessel function through unitary factors.** When `N` is a nonzero
real number, every `s ∈ S` has a scalar `c` of norm one and a linear isometry `A` with
`W(s y) = c • A(W(y))` for every `y`: writing `s = n ι(h)` with `n ∈ U`, they are `c = ψ(σ(n))`
and `A = π(h)`. -/
theorem exists_apply_mul_eq (hW : IsBesselFunction ϱ N π W) (hN : N ≠ 0) (hNs : star N = N)
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ A : E ≃ₗᵢ[ℂ] E, ∀ y, W (s * y) = c • A (W y) := by
  obtain ⟨n, hn, _, hh, rfl⟩ := (mem_besselS_iff_exists_mul (isHermitian_middleGram hNs)).1 hs
  obtain ⟨h, rfl⟩ := (range_splitInclusion (mul_right_injective₀ hN)).ge hh
  refine ⟨_, norm_besselAddChar (besselSimpleRootSum n), π h, fun y ↦ ?_⟩
  rw [mul_assoc, hW.apply_mul_of_mem_besselU n hn, hW.apply_splitInclusion_mul]

/-- **Norms of Bessel functions are invariant under the Bessel subgroup**: `‖W(s y)‖ = ‖W(y)‖` for
`s ∈ S`, when `N` is a nonzero real number. -/
theorem norm_apply_mul (hW : IsBesselFunction ϱ N π W) (hN : N ≠ 0) (hNs : star N = N)
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N)) (y : unitaryGroupOf (splitGram ϱ (middleGram N))) :
    ‖W (s * y)‖ = ‖W y‖ := by
  obtain ⟨c, hc, A, hA⟩ := hW.exists_apply_mul_eq hN hNs hs
  rw [hA, norm_smul, hc, one_mul, A.norm_map]

/-- **Weighted integrals of Bessel functions have norms invariant under the Bessel subgroup**: for
`s ∈ S`, a measure `μ` and a weight `β` on `G`, and `g ∈ G`,
`‖∫ β(y) W(s g y) dμ(y)‖ = ‖∫ β(y) W(g y) dμ(y)‖`, when `N` is a nonzero real number. -/
theorem norm_integral_mul (hW : IsBesselFunction ϱ N π W) (hN : N ≠ 0) (hNs : star N = N)
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ besselS ϱ (middleGram N))
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (β : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ)
    (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    ‖∫ y, β y • W (s * g * y) ∂μ‖ = ‖∫ y, β y • W (g * y) ∂μ‖ := by
  obtain ⟨c, hc, A, hA⟩ := hW.exists_apply_mul_eq hN hNs hs
  -- The scalar `c` and the isometry `A` come out of the integral.
  have h_int : ∫ y, β y • W (s * g * y) ∂μ = c • A (∫ y, β y • W (g * y) ∂μ) := by
    calc ∫ y, β y • W (s * g * y) ∂μ = ∫ y, c • A (β y • W (g * y)) ∂μ := by
          simp_rw [mul_assoc s, hA, map_smul, smul_comm (β _) c]
      _ = c • A (∫ y, β y • W (g * y) ∂μ) := by
          rw [integral_smul, ← A.coe_toContinuousLinearEquiv,
            A.toContinuousLinearEquiv.integral_comp_comm]
  rw [h_int, norm_smul, hc, one_mul, A.norm_map]

section Translate

variable [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]

/-- A translate of a Bessel function is essentially bounded. -/
theorem memLp_top_comp_mul (hW : IsBesselFunction ϱ N π W)
    (μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))))
    (b : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    MemLp (fun y ↦ W (b * y)) ⊤ μ := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  exact memLp_top_of_bound
    (hW.stronglyMeasurable.comp_measurable (measurable_const_mul b)).aestronglyMeasurable C
    (.of_forall fun y ↦ hC _)

/-- An integrable weight times a translate of a Bessel function is integrable. -/
theorem integrable_smul_comp_mul (hW : IsBesselFunction ϱ N π W)
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
    {β : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ} (hβ : Integrable β μ)
    (b : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    Integrable (fun y ↦ β y • W (b * y)) μ :=
  hβ.smul_of_top_left (hW.memLp_top_comp_mul μ b)

end Translate

/-- **Right convolution with an integrable kernel preserves Bessel functions.** For a Bessel
function `W` of type `π` into a complex normed space `E`, a measure `μ` on
`G = U(splitGram ϱ (middleGram N))`, and a `μ`-integrable kernel `k : G → ℂ`, the function
`y ↦ ∫ a, k a • W (y * a) ∂μ` is again a Bessel function of type `π`. -/
theorem integral_smul_apply_mul
    [MeasurableMul₂ (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    {μ : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))}
    (hW : IsBesselFunction ϱ N π W)
    {k : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) → ℂ} (hk : Integrable k μ) :
    IsBesselFunction ϱ N π (fun y ↦ ∫ a, k a • W (y * a) ∂μ) := by
  obtain ⟨C, hC⟩ := hW.exists_norm_le
  refine ⟨stronglyMeasurable_integral_smul_apply_mul hk hW.stronglyMeasurable,
    ⟨(∫ a, ‖k a‖ ∂μ) * C, fun y ↦ norm_integral_smul_le hk (.of_forall fun a ↦ hC (y * a))⟩,
    fun n hn y ↦ ?_, fun h y ↦ ?_⟩
  · simp only [mul_assoc, hW.apply_mul_of_mem_besselU n hn, smul_comm (k _), integral_smul]
  · simp only [mul_assoc, hW.apply_splitInclusion_mul]
    rw [← (π h).coe_toContinuousLinearEquiv, ← (π h).toContinuousLinearEquiv.integral_comp_comm]
    simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul]

end IsBesselFunction

end TauCeti
