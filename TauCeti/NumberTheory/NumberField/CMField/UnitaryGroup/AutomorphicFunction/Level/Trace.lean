/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.RepresentationTheory.RelativeNorm

/-!
# The level trace of a bounded automorphic function

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, with adelic unitary group
`G(s) = G_∞(s) × G_f`, and let `J` and `K` be subgroups of the finite adelic group `G_f` with
`K / (J ∩ K)` finite. The **level trace** `V.levelTrace J K F` of a bounded automorphic function
`F` is the sum of its right translates under chosen representatives of the cosets
`K / (J ∩ K) = K ⧸ J.subgroupOf K`. It is linear in `F`: it is the relative norm
(`Representation.relNorm`) from `J ∩ K` to `K` for the action by right translation.
No normality or inclusion assumption is made on `J` and `K`.

If `F` is right invariant under `J`, then its level trace is right invariant under `K`, and if `F`
is a form of archimedean type `e`, then so is its level trace. Integrating the level trace against
a form `y` of level `K` through the Petersson product gives `[K : J ∩ K] = J.relIndex K` times the
product of `F` with `y`: tracing to level `K` is adjoint to the inclusion of level-`K` forms, up to
the index. This is the bridge that pairs a form built at one level — the image of the Poincaré map
— against a test form at another level.

## Main definitions

* `TauCeti.FramedHermitianSpace.levelTrace`: the linear operator sending `F` to the sum of its
  right translates over representatives of `K ⧸ J.subgroupOf K`.

## Main results

* `TauCeti.FramedHermitianSpace.levelTrace_apply`: the values of the level trace.
* `TauCeti.FramedHermitianSpace.levelTrace_apply_eq_sum_of_bijective`: on forms of level `J` the
  level trace is computed by any coset representatives.
* `TauCeti.FramedHermitianSpace.levelTrace_mem_boundedAutomorphicFunctionsOfLevel`: the level trace
  of a form of level `J` has level `K`.
* `TauCeti.FramedHermitianSpace.levelTrace_of_mem`: on forms of level `K` the level trace is
  multiplication by `J.relIndex K`.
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

open MeasureTheory NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The **level trace** from level `J` to level `K`, as a linear operator on bounded automorphic
functions: `V.levelTrace J K F` is the sum of the right translates of `F` under chosen
representatives of the cosets `K ⧸ J.subgroupOf K`. It is the relative norm
(`Representation.relNorm`) from `J ∩ K` to `K` for the action by right translation.
No normality or inclusion assumption is made on `J` and `K`. -/
def levelTrace (J K : Subgroup (finiteAdelicUnitaryGroup E ι)) [Fintype (K ⧸ J.subgroupOf K)] :
    Module.End ℂ V.BoundedAutomorphicFunction :=
  relNorm (V.boundedAutomorphicRepresentation.comp K.subtype) (J.subgroupOf K)

/-- The level trace is the relative norm from `J ∩ K` to `K` for the action of `K` on bounded
automorphic functions by right translation. -/
theorem levelTrace_def (J K : Subgroup (finiteAdelicUnitaryGroup E ι))
    [Fintype (K ⧸ J.subgroupOf K)] :
    V.levelTrace J K =
      relNorm (V.boundedAutomorphicRepresentation.comp K.subtype) (J.subgroupOf K) :=
  (rfl)

variable {V}

/-- The value of `V.levelTrace J K F` at `g` is the sum, over the cosets `q` in
`K ⧸ J.subgroupOf K`, of the value of `F` at `g` translated on the right by the chosen
representative of `q`. -/
@[simp]
theorem levelTrace_apply (J K : Subgroup (finiteAdelicUnitaryGroup E ι))
    [Fintype (K ⧸ J.subgroupOf K)] (F : V.BoundedAutomorphicFunction)
    (g : adelicUnitaryGroup E s) :
    V.levelTrace J K F g =
      ∑ q : K ⧸ J.subgroupOf K, F (g * adelicUnitaryGroup.ofFinite E s q.out) := by
  rw [levelTrace_def, relNorm_apply, Submodule.coe_sum, sum_apply]
  exact Finset.sum_congr rfl fun q _ ↦ boundedAutomorphicRepresentation_apply _ _ _

/-- A form of level `J` is fixed by the elements of `K` that lie in `J`. -/
private theorem comp_subtype_apply_eq_self {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (K : Subgroup (finiteAdelicUnitaryGroup E ι)) {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel J) (k : J.subgroupOf K) :
    V.boundedAutomorphicRepresentation.comp K.subtype k F = F := by
  rw [boundedAutomorphicFunctionsOfLevel_eq_invariants, mem_invariants] at hF
  exact hF ⟨k, Subgroup.mem_subgroupOf.1 k.property⟩

/-- **The level trace of a form of level `J` is computed by any representatives.** For a family `r`
in `K` whose classes exhaust `K ⧸ J.subgroupOf K` bijectively, the value at `g` of the level trace
of a form `F` of level `J` is `∑ i, F (g * r i)`. -/
theorem levelTrace_apply_eq_sum_of_bijective {J K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    [Fintype (K ⧸ J.subgroupOf K)] {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel J) {α : Type*} [Fintype α] (r : α → K)
    (hr : Function.Bijective fun i ↦ (r i : K ⧸ J.subgroupOf K)) (g : adelicUnitaryGroup E s) :
    V.levelTrace J K F g = ∑ i, F (g * adelicUnitaryGroup.ofFinite E s (r i)) := by
  rw [levelTrace_def, relNorm_apply_eq_sum_of_bijective _ r hr (comp_subtype_apply_eq_self K hF),
    Submodule.coe_sum, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ boundedAutomorphicRepresentation_apply _ _ _

/-- The level trace of a form of level `J` has level `K`: summing the right translates over
`K ⧸ J.subgroupOf K` makes the result invariant under `K`. -/
theorem levelTrace_mem_boundedAutomorphicFunctionsOfLevel
    (J K : Subgroup (finiteAdelicUnitaryGroup E ι)) [Fintype (K ⧸ J.subgroupOf K)]
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel J) :
    V.levelTrace J K F ∈ V.boundedAutomorphicFunctionsOfLevel K := by
  rw [boundedAutomorphicFunctionsOfLevel_eq_invariants, mem_invariants, levelTrace_def]
  exact relNorm_apply_eq_self _ (comp_subtype_apply_eq_self K hF)

/-- The level trace to level `K` multiplies a form that already has level `K` by the index
`[K : J ∩ K] = J.relIndex K`. -/
theorem levelTrace_of_mem (J : Subgroup (finiteAdelicUnitaryGroup E ι))
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} [Fintype (K ⧸ J.subgroupOf K)]
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel K) :
    V.levelTrace J K F = J.relIndex K • F := by
  rw [boundedAutomorphicFunctionsOfLevel_eq_invariants, mem_invariants] at hF
  rw [levelTrace_def, relNorm_apply_of_forall_apply_eq _ hF, Subgroup.relIndex]

/-- The level trace from level `K` to itself fixes the forms of level `K`. -/
theorem levelTrace_self_of_mem {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    [Fintype (K ⧸ K.subgroupOf K)] {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel K) : V.levelTrace K K F = F := by
  rw [levelTrace_of_mem K hF, Subgroup.relIndex_self, one_smul]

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
  rw [levelTrace_def, relNorm_apply]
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
right invariant measure `μ` on `G(s)`, left invariant under `Γ_V`, whose cutoff over `Γ_V` is
finite, and a form `y` of level `K`, the Petersson product over `Γ_V \ G(s)` of `y` against the
level trace of `F` is `J.relIndex K` — the index `[K : J ∩ K]` — times the product of `y` against
`F`. -/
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
  rw [levelTrace_def, map_relNorm_of_forall_apply_eq _ (V.peterssonForm _ y) fun k : K ↦
    peterssonForm_boundedAutomorphicRepresentation_right_of_mem (μ := μ) hy k.property F,
    nsmul_eq_mul, Subgroup.relIndex]

end TauCeti.FramedHermitianSpace
