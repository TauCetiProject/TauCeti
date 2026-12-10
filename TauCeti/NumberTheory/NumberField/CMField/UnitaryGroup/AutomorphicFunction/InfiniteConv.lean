/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Right convolution over the real points of bounded automorphic functions

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`, and let `k` be integrable on `G_∞(s)` for a measure `μ`. For
a bounded continuous function `F` on `G(s)`, right convolution over the real points
`R(k)F(g) = ∫ k(z) F(g (z, 1)) dμ(z)` (`TauCeti.adelicUnitaryGroup.infiniteConv`) is again
bounded and continuous, with `‖R(k)F‖ ≤ ‖k‖₁ ‖F‖`. Since `R(k)` commutes with left translations
and with right translation by `G_f`, it maps bounded automorphic functions to bounded automorphic
functions, preserves the level, and commutes with the action of `G_f`.

## Main definitions

* `TauCeti.FramedHermitianSpace.boundedAutomorphicConv V hk`: the linear operator `R(k)` on
  bounded automorphic functions, for integrable `k`.

## Main results

* `TauCeti.adelicUnitaryGroup.continuous_infiniteConv`,
  `TauCeti.adelicUnitaryGroup.norm_infiniteConv_le`: `R(k)F` is continuous and bounded by
  `‖k‖₁ ‖F‖`.
* `TauCeti.FramedHermitianSpace.boundedAutomorphicConv_mem_boundedAutomorphicFunctionsOfLevel`:
  `R(k)` preserves the level.
* `TauCeti.FramedHermitianSpace.boundedAutomorphicConv_boundedAutomorphicRepresentation`: `R(k)`
  commutes with right translation by `G_f`.
* `TauCeti.FramedHermitianSpace.norm_boundedAutomorphicConv_le`: `‖R(k)F‖ ≤ ‖k‖₁ ‖F‖`.

## Provenance

Ports TauCetiProject/TauCeti#48700 by sqrt-of-2, rebuilt on main's
`TauCeti.adelicUnitaryGroup.infiniteConv`. The results are the case of bounded continuous `F` of
`New.continuous_realConv` and `New.Space.isAutomorphic_realConv` in
`src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory Filter NumberField
open scoped BoundedContinuousFunction

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  {μ : Measure (infiniteAdelicUnitaryGroup E s)} {k : infiniteAdelicUnitaryGroup E s → ℂ}

namespace adelicUnitaryGroup

omit [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] in
/-- The integrand of `R(k)F(g)` is bounded by `|k(z)| ‖F‖`. -/
private theorem norm_mul_apply_le (F : adelicUnitaryGroup E s →ᵇ ℂ) (g : adelicUnitaryGroup E s)
    (z : infiniteAdelicUnitaryGroup E s) :
    ‖k z * F (g * ofInfinite E s z)‖ ≤ ‖k z‖ * ‖F‖ := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (norm_nonneg _)

omit [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)] in
/-- **Right convolution over the real points is bounded**: `|R(k)F(g)| ≤ ‖k‖₁ ‖F‖`. -/
theorem norm_infiniteConv_le (hk : Integrable k μ) (F : adelicUnitaryGroup E s →ᵇ ℂ)
    (g : adelicUnitaryGroup E s) :
    ‖infiniteConv μ k F g‖ ≤ (∫ z, ‖k z‖ ∂μ) * ‖F‖ := by
  rw [infiniteConv_apply, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hk.norm.mul_const _)
    (Eventually.of_forall (norm_mul_apply_le F g))

/-- **Right convolution over the real points is continuous** on bounded continuous functions,
by dominated convergence. -/
theorem continuous_infiniteConv (hk : Integrable k μ) (F : adelicUnitaryGroup E s →ᵇ ℂ) :
    Continuous (infiniteConv μ k F) :=
  (continuous_of_dominated (bound := fun z ↦ ‖k z‖ * ‖F‖)
    (fun g ↦ (integrable_mul_comp_mul_ofInfinite hk F g).aestronglyMeasurable)
    (fun g ↦ Eventually.of_forall (norm_mul_apply_le F g)) (hk.norm.mul_const _)
    (Eventually.of_forall fun z ↦ continuous_const.mul
      (F.continuous.comp (continuous_mul_const (ofInfinite E s z))))).congr
    fun g ↦ (infiniteConv_apply F g).symm

end adelicUnitaryGroup

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable (V : FramedHermitianSpace E s)

/-- The bounded automorphic function `R(k)F`, for integrable `k`. -/
private def boundedAutomorphicConvAux (hk : Integrable k μ) (F : V.BoundedAutomorphicFunction) :
    V.BoundedAutomorphicFunction :=
  ⟨ofNormedAddCommGroup _ (continuous_infiniteConv hk F.val) _ (norm_infiniteConv_le hk F.val),
    (V.mem_boundedAutomorphicFunctions_iff _).2
      ⟨fun γ hγ g ↦ by
        simp only [coe_ofNormedAddCommGroup, ← infiniteConv_comp_mul_left]
        exact congrArg (infiniteConv μ k · g) (funext fun x ↦ F.rationalPoint_mul hγ x),
      by
        obtain ⟨K, hK⟩ := F.exists_openSubgroup
        refine ⟨K, fun a ha g ↦ ?_⟩
        simp only [coe_ofNormedAddCommGroup, ← infiniteConv_comp_mul_ofFinite]
        exact congrArg (infiniteConv μ k · g) (funext fun x ↦ hK a ha x)⟩⟩

/-- **Right convolution over the real points** `R(k)F(g) = ∫ k(z) F(g (z, 1)) dμ(z)` as a linear
operator on bounded automorphic functions, for integrable `k`. -/
def boundedAutomorphicConv (hk : Integrable k μ) :
    V.BoundedAutomorphicFunction →ₗ[ℂ] V.BoundedAutomorphicFunction where
  toFun := V.boundedAutomorphicConvAux hk
  map_add' F F' := BoundedAutomorphicFunction.ext fun g ↦
    congrFun (infiniteConv_add hk F.val F'.val) g
  map_smul' c F := BoundedAutomorphicFunction.ext fun g ↦
    congrFun (infiniteConv_smul c F.val) g

variable {V}

/-- `R(k)F` is the integral `∫ k(z) F(g (z, 1)) dμ(z)`. -/
@[simp]
theorem boundedAutomorphicConv_apply (hk : Integrable k μ) (F : V.BoundedAutomorphicFunction)
    (g : adelicUnitaryGroup E s) :
    V.boundedAutomorphicConv hk F g = infiniteConv μ k F g :=
  (rfl)

/-- `‖R(k)F‖ ≤ ‖k‖₁ ‖F‖`. -/
theorem norm_boundedAutomorphicConv_le (hk : Integrable k μ) (F : V.BoundedAutomorphicFunction) :
    ‖V.boundedAutomorphicConv hk F‖ ≤ (∫ z, ‖k z‖ ∂μ) * ‖F‖ :=
  norm_ofNormedAddCommGroup_le _
    (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _))
    (norm_infiniteConv_le hk F.val)

/-- **`R(k)` commutes with right translation by `G_f`.** -/
theorem boundedAutomorphicConv_boundedAutomorphicRepresentation (hk : Integrable k μ)
    (a : finiteAdelicUnitaryGroup E ι) (F : V.BoundedAutomorphicFunction) :
    V.boundedAutomorphicConv hk (V.boundedAutomorphicRepresentation a F) =
      V.boundedAutomorphicRepresentation a (V.boundedAutomorphicConv hk F) :=
  BoundedAutomorphicFunction.ext fun g ↦ by
    -- Right translation by `a` is `G ↦ G (· (1, a))` pointwise.
    have hR (G : V.BoundedAutomorphicFunction) (x : adelicUnitaryGroup E s) :
        V.boundedAutomorphicRepresentation a G x = G (x * ofFinite E s a) := by
      simp
    rw [hR, boundedAutomorphicConv_apply, boundedAutomorphicConv_apply,
      ← infiniteConv_comp_mul_ofFinite]
    exact congrArg (infiniteConv μ k · g) (funext fun x ↦ hR F x)

/-- **`R(k)` preserves the level**: if `F` has level `K`, so does `R(k)F`. -/
theorem boundedAutomorphicConv_mem_boundedAutomorphicFunctionsOfLevel (hk : Integrable k μ)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel K) :
    V.boundedAutomorphicConv hk F ∈ V.boundedAutomorphicFunctionsOfLevel K := by
  rw [mem_boundedAutomorphicFunctionsOfLevel_iff] at hF ⊢
  intro a ha g
  simp only [boundedAutomorphicConv_apply, ← infiniteConv_comp_mul_ofFinite]
  exact congrArg (infiniteConv μ k · g) (funext fun x ↦ hF a ha x)

end FramedHermitianSpace

end TauCeti
