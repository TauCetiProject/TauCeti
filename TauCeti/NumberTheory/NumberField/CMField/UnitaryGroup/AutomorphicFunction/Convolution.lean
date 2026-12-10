/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType

/-!
# Right convolution over the real points of bounded automorphic functions

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`, and let `k` be integrable on `G_∞(s)` for a measure `μ`.
Right convolution over the real points `R(k)F(g) = ∫ k(z) F(g (z, 1)) dμ(z)`
(`TauCeti.adelicUnitaryGroup.infiniteConv`) maps bounded automorphic functions to bounded
automorphic functions, with `‖R(k)F‖ ≤ ‖k‖₁ ‖F‖`. Since `R(k)` commutes with left translations
and with right translation by `G_f`, it is equivariant for the action of `G_f` and preserves the
level. The forms of type `k` are its fixed points.

## Main definitions

* `TauCeti.FramedHermitianSpace.boundedAutomorphicInfiniteConv V hk`: the bounded operator `R(k)`
  on bounded automorphic functions, for integrable `k`.

## Main results

* `TauCeti.FramedHermitianSpace.norm_boundedAutomorphicInfiniteConv_le`: `‖R(k)‖ ≤ ‖k‖₁`.
* `TauCeti.FramedHermitianSpace.boundedAutomorphicInfiniteConv_boundedAutomorphicRepresentation`:
  `R(k)` commutes with right translation by `G_f`, and so preserves the level
  (`boundedAutomorphicInfiniteConv_mem_boundedAutomorphicFunctionsOfLevel`).
* `TauCeti.FramedHermitianSpace.mem_formsOfType_iff_boundedAutomorphicInfiniteConv_eq`: the forms
  of type `k` are the fixed points of `R(k)`.

## Provenance

Adapted from TauCetiProject/TauCeti#48700 (sqrt-of-2); built on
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

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable (V : FramedHermitianSpace E s)

/-- The bounded automorphic function `R(k)F`, for integrable `k`. -/
private def boundedAutomorphicInfiniteConvAux (hk : Integrable k μ)
    (F : V.BoundedAutomorphicFunction) : V.BoundedAutomorphicFunction :=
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

/-- `R(k)` as a linear map on bounded automorphic functions. -/
private def boundedAutomorphicInfiniteConvₗ (hk : Integrable k μ) :
    V.BoundedAutomorphicFunction →ₗ[ℂ] V.BoundedAutomorphicFunction where
  toFun := V.boundedAutomorphicInfiniteConvAux hk
  map_add' F F' := BoundedAutomorphicFunction.ext fun g ↦
    congrFun (infiniteConv_add hk F.val F'.val) g
  map_smul' c F := BoundedAutomorphicFunction.ext fun g ↦
    congrFun (infiniteConv_smul c F.val) g

/-- **Right convolution over the real points** `R(k)F(g) = ∫ k(z) F(g (z, 1)) dμ(z)` as a bounded
operator on bounded automorphic functions, for integrable `k`, of norm at most `‖k‖₁`. -/
def boundedAutomorphicInfiniteConv (hk : Integrable k μ) :
    V.BoundedAutomorphicFunction →L[ℂ] V.BoundedAutomorphicFunction :=
  (V.boundedAutomorphicInfiniteConvₗ hk).mkContinuous (∫ z, ‖k z‖ ∂μ) fun F ↦
    norm_ofNormedAddCommGroup_le _
      (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _))
      (norm_infiniteConv_le hk F.val)

variable {V}

/-- `R(k)F` is the integral `∫ k(z) F(g (z, 1)) dμ(z)`. -/
@[simp]
theorem boundedAutomorphicInfiniteConv_apply (hk : Integrable k μ)
    (F : V.BoundedAutomorphicFunction) (g : adelicUnitaryGroup E s) :
    V.boundedAutomorphicInfiniteConv hk F g = infiniteConv μ k F g :=
  (rfl)

/-- `‖R(k)‖ ≤ ‖k‖₁`. -/
theorem norm_boundedAutomorphicInfiniteConv_le (hk : Integrable k μ) :
    ‖V.boundedAutomorphicInfiniteConv hk‖ ≤ ∫ z, ‖k z‖ ∂μ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- **`R(k)` commutes with right translation by `G_f`.** -/
theorem boundedAutomorphicInfiniteConv_boundedAutomorphicRepresentation (hk : Integrable k μ)
    (a : finiteAdelicUnitaryGroup E ι) (F : V.BoundedAutomorphicFunction) :
    V.boundedAutomorphicInfiniteConv hk (V.boundedAutomorphicRepresentation a F) =
      V.boundedAutomorphicRepresentation a (V.boundedAutomorphicInfiniteConv hk F) :=
  BoundedAutomorphicFunction.ext fun g ↦ by
    -- Right translation by `a` is `G ↦ G (· (1, a))` pointwise.
    have hR (G : V.BoundedAutomorphicFunction) (x : adelicUnitaryGroup E s) :
        V.boundedAutomorphicRepresentation a G x = G (x * ofFinite E s a) := by
      simp
    rw [hR, boundedAutomorphicInfiniteConv_apply, boundedAutomorphicInfiniteConv_apply,
      ← infiniteConv_comp_mul_ofFinite]
    exact congrArg (infiniteConv μ k · g) (funext fun x ↦ hR F x)

/-- **`R(k)` preserves the level**: if `F` has level `K`, so does `R(k)F`. -/
theorem boundedAutomorphicInfiniteConv_mem_boundedAutomorphicFunctionsOfLevel
    (hk : Integrable k μ) {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel K) :
    V.boundedAutomorphicInfiniteConv hk F ∈ V.boundedAutomorphicFunctionsOfLevel K := by
  rw [mem_boundedAutomorphicFunctionsOfLevel_iff] at hF ⊢
  intro a ha g
  -- `F` is fixed by `a`, and `R(k)` commutes with the action of `a`.
  have hFa : V.boundedAutomorphicRepresentation a F = F :=
    BoundedAutomorphicFunction.ext fun x ↦ by simpa using hF a ha x
  have h := congrArg (· g) (boundedAutomorphicInfiniteConv_boundedAutomorphicRepresentation hk a F)
  rw [hFa] at h
  simpa using h.symm

/-- **The forms of type `k` are the fixed points of `R(k)`.** -/
theorem mem_formsOfType_iff_boundedAutomorphicInfiniteConv_eq (hk : Integrable k μ)
    (F : V.BoundedAutomorphicFunction) :
    F ∈ V.formsOfType μ k ↔ V.boundedAutomorphicInfiniteConv hk F = F := by
  simp only [mem_formsOfType_iff, BoundedAutomorphicFunction.ext_iff,
    boundedAutomorphicInfiniteConv_apply, forall_const, hk]

end FramedHermitianSpace

end TauCeti
