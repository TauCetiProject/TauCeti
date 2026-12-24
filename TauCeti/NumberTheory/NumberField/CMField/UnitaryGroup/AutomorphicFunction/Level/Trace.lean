/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson

/-!
# The level trace of a bounded automorphic function

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, with adelic unitary group
`G(s) = G_∞(s) × G_f`, and let `J` and `K` be subgroups of the finite adelic group `G_f` with
`K / (J ∩ K)` finite. The **level trace** `V.levelTrace J K F` of a bounded automorphic function
`F` is the sum of its right translates under chosen representatives of the cosets
`K / (J ∩ K) = K ⧸ J.subgroupOf K`. No normality or inclusion assumption is made on `J` and `K`.

If `F` is right invariant under `J`, then its level trace is right invariant under `K`, and if `F`
is a form of archimedean type `e`, then so is its level trace. Integrating the level trace against
a form `y` of level `K` through the Petersson product gives `[K : J ∩ K] = J.relIndex K` times the
product of `F` with `y`: tracing to level `K` is adjoint to the inclusion of level-`K` forms, up to
the index. This is the bridge that pairs a form built at one level — the image of the Poincaré map
— against a test form at another level.

## Main definitions

* `TauCeti.FramedHermitianSpace.levelTrace`: the sum of the right translates of `F` over
  representatives of `K ⧸ J.subgroupOf K`.

## Main results

* `TauCeti.FramedHermitianSpace.levelTrace_apply`: the values of the level trace.
* `TauCeti.FramedHermitianSpace.levelTrace_mem_boundedAutomorphicFunctionsOfLevel`: the level trace
  of a form of level `J` has level `K`.
* `TauCeti.FramedHermitianSpace.levelTrace_mem_formsOfType` and
  `TauCeti.FramedHermitianSpace.levelTrace_mem_formsOfTypeOfLevel`: the level trace keeps the
  archimedean type of `F`, so the trace of a form of type `e` and level `J` is a form of type `e`
  and level `K`.
* `TauCeti.FramedHermitianSpace.peterssonForm_levelTrace`: integrating the level trace against a
  form `y` of level `K` is `J.relIndex K` times the product with `F`.

## Attribution

Adapted from the Generalized Riemann Hypothesis project (grh-lean,
https://github.com/lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/UpperBound/Objects/PoincareMap.lean`, declarations `New.Space.Form.levelTrace`,
`New.Space.Form.levelTrace_apply`, `New.Space.Form.hasLevel_levelTrace` and
`New.Space.Form.integral_levelTrace_mul`. There forms are functions on `G(s)` with a bespoke
quotient measure; here they are `TauCeti.FramedHermitianSpace.BoundedAutomorphicFunction`s, the
level is membership in `TauCeti.FramedHermitianSpace.boundedAutomorphicFunctionsOfLevel`, and the
pairing is the Petersson product `TauCeti.FramedHermitianSpace.peterssonForm` over `Γ_V \ G(s)`, so
`peterssonForm_levelTrace` restates `integral_levelTrace_mul` with the level-`K` form in the
conjugated argument.
-/

public section

noncomputable section

open MeasureTheory NumberField ComplexConjugate

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The **level trace** of a bounded automorphic function `F` from level `J` to level `K`: the sum
of the right translates of `F` under chosen representatives of the cosets `K ⧸ J.subgroupOf K`.
No normality or inclusion assumption is made on `J` and `K`. -/
def levelTrace (J K : Subgroup (finiteAdelicUnitaryGroup E ι)) [Fintype (K ⧸ J.subgroupOf K)]
    (F : V.BoundedAutomorphicFunction) : V.BoundedAutomorphicFunction :=
  ∑ q : K ⧸ J.subgroupOf K,
    V.boundedAutomorphicRepresentation (q.out : finiteAdelicUnitaryGroup E ι) F

variable {V}

/-- The value of `V.levelTrace J K F` at `g` is the sum, over the cosets `q` in
`K ⧸ J.subgroupOf K`, of the value of `F` at `g` translated on the right by the chosen
representative of `q`. -/
theorem levelTrace_apply (J K : Subgroup (finiteAdelicUnitaryGroup E ι))
    [Fintype (K ⧸ J.subgroupOf K)] (F : V.BoundedAutomorphicFunction)
    (g : adelicUnitaryGroup E s) :
    V.levelTrace J K F g =
      ∑ q : K ⧸ J.subgroupOf K, F (g * adelicUnitaryGroup.ofFinite E s q.out) := by
  let ev : V.BoundedAutomorphicFunction →+ ℂ :=
    { toFun := fun f ↦ f g, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev (V.levelTrace J K F) = _
  rw [levelTrace, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ boundedAutomorphicRepresentation_apply _ _ _

/-- The level trace of a form of level `J` has level `K`: summing the right translates over
`K ⧸ J.subgroupOf K` makes the result invariant under `K`. -/
theorem levelTrace_mem_boundedAutomorphicFunctionsOfLevel
    (J K : Subgroup (finiteAdelicUnitaryGroup E ι)) [Fintype (K ⧸ J.subgroupOf K)]
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel J) :
    V.levelTrace J K F ∈ V.boundedAutomorphicFunctionsOfLevel K := by
  rw [mem_boundedAutomorphicFunctionsOfLevel_iff]
  intro k hk g
  rw [levelTrace_apply, levelTrace_apply]
  -- Left multiplication by `k` permutes the cosets `K ⧸ J.subgroupOf K`; reindex by it.
  have hbij : Function.Bijective
      (fun q : K ⧸ J.subgroupOf K ↦
        (QuotientGroup.mk ((⟨k, hk⟩ : K) * q.out) : K ⧸ J.subgroupOf K)) := by
    refine Function.Injective.bijective_of_finite fun q q' hqq' ↦ ?_
    have hmem := QuotientGroup.eq.1 hqq'
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hmem
    have heq : (QuotientGroup.mk q.out : K ⧸ J.subgroupOf K) = QuotientGroup.mk q'.out :=
      QuotientGroup.eq.2 hmem
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at heq
  refine Fintype.sum_bijective _ hbij _ _ fun q ↦ ?_
  -- A representative of `k • q` differs from `k * q.out` by an element of `J ∩ K`, which fixes `F`.
  obtain ⟨⟨j, hj_mem⟩, hj⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf K) ((⟨k, hk⟩ : K) * q.out)
  have hinv := (V.mem_boundedAutomorphicFunctionsOfLevel_iff J F).1 hF _
    (Subgroup.mem_subgroupOf.1 hj_mem)
    (g * adelicUnitaryGroup.ofFinite E s k * adelicUnitaryGroup.ofFinite E s q.out)
  rw [hj, Subgroup.coe_mul, Subgroup.coe_mul, map_mul (adelicUnitaryGroup.ofFinite E s),
    map_mul (adelicUnitaryGroup.ofFinite E s), ← mul_assoc, ← mul_assoc]
  exact hinv.symm

variable (V)

/-- The level trace keeps the archimedean type: the trace of a form of type `e` is a form of type
`e`, because the forms of type `e` are a subrepresentation of the right translation action. -/
theorem levelTrace_mem_formsOfType [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (J K : Subgroup (finiteAdelicUnitaryGroup E ι)) [Fintype (K ⧸ J.subgroupOf K)]
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ e) :
    V.levelTrace J K F ∈ V.formsOfType μ e := by
  rw [← Subrepresentation.mem_toSubmodule] at hF ⊢
  exact Submodule.sum_mem _ fun _ _ ↦ (V.formsOfType μ e).apply_mem_toSubmodule _ hF

/-- The level trace of a form of type `e` and level `J` is a form of type `e` and level `K`: it
keeps the archimedean type and acquires the level `K`. -/
theorem levelTrace_mem_formsOfTypeOfLevel [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)
    (J K : Subgroup (finiteAdelicUnitaryGroup E ι)) [Fintype (K ⧸ J.subgroupOf K)]
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfTypeOfLevel μ e J) :
    V.levelTrace J K F ∈ V.formsOfTypeOfLevel μ e K := by
  rw [mem_formsOfTypeOfLevel_iff] at hF ⊢
  obtain ⟨hFtype, hFlevel⟩ := hF
  refine ⟨V.levelTrace_mem_formsOfType μ e J K hFtype, ?_⟩
  have hmem := levelTrace_mem_boundedAutomorphicFunctionsOfLevel J K
    ((V.mem_boundedAutomorphicFunctionsOfLevel_iff J F).2 hFlevel)
  exact (V.mem_boundedAutomorphicFunctionsOfLevel_iff K _).1 hmem

/-- **The level trace is adjoint to the inclusion of level-`K` forms, up to the index.** For a
right invariant measure `μ` on `G(s)` whose cutoff over `Γ_V` is finite, and a form `y` of level
`K`, the Petersson product over `Γ_V \ G(s)` of `y` against the level trace of `F` is `J.relIndex K`
— the index `[K : J ∩ K]` — times the product of `y` against `F`. -/
theorem peterssonForm_levelTrace [MeasurableSpace (adelicUnitaryGroup E s)]
    [OpensMeasurableSpace (adelicUnitaryGroup E s)] [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
    [μ.IsMulRightInvariant] [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
    (J K : Subgroup (finiteAdelicUnitaryGroup E ι)) [Fintype (K ⧸ J.subgroupOf K)]
    {y : V.BoundedAutomorphicFunction} (hy : y ∈ V.boundedAutomorphicFunctionsOfLevel K)
    (F : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) y (V.levelTrace J K F) =
      (J.relIndex K : ℂ) * V.peterssonForm (V.rationalPoints.cutoffMeasure μ) y F := by
  set ν := V.rationalPoints.cutoffMeasure μ
  -- Right translation by a representative of `K` fixes `y` and preserves the Petersson product.
  have hterm : ∀ q : K ⧸ J.subgroupOf K,
      V.peterssonForm ν y
          (V.boundedAutomorphicRepresentation (q.out : finiteAdelicUnitaryGroup E ι) F) =
        V.peterssonForm ν y F := by
    intro q
    have hya :
        V.boundedAutomorphicRepresentation (q.out : finiteAdelicUnitaryGroup E ι) y = y := by
      ext g
      rw [boundedAutomorphicRepresentation_apply]
      exact (V.mem_boundedAutomorphicFunctionsOfLevel_iff K y).1 hy _ q.out.property g
    calc
      V.peterssonForm ν y
            (V.boundedAutomorphicRepresentation (q.out : finiteAdelicUnitaryGroup E ι) F)
          = V.peterssonForm ν
              (V.boundedAutomorphicRepresentation (q.out : finiteAdelicUnitaryGroup E ι) y)
              (V.boundedAutomorphicRepresentation (q.out : finiteAdelicUnitaryGroup E ι) F) := by
            rw [hya]
      _ = V.peterssonForm ν y F :=
            peterssonForm_boundedAutomorphicRepresentation (μ := μ) _ y F
  rw [levelTrace, map_sum, Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]

end TauCeti.FramedHermitianSpace
