/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Operators on the forms of a type and a level

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, `e` a function on `G_∞(s)` and
`K` a compact open subgroup of `G_f`. Write `π` for the action of `G_f` on bounded automorphic
functions by right translation, and `e_K` for the average over `K`. The average maps forms of type
`e` to forms of type `e` and level `K`, and fixes the latter. So an element `a` of the group algebra
`ℂ[G_f]` acts on the space `𝒜(V, e, K)` of forms of type `e` and level `K` by `e_K ∘ π(a)`. This is
the action of `a` where `π(a)` preserves the level.

## Main definitions

* `TauCeti.FramedHermitianSpace.levelAverage`: the average `e_K`.
* `TauCeti.FramedHermitianSpace.levelOperator`: the operator `e_K ∘ π(a)` on `𝒜(V, e, K)`.

## Main results

* `TauCeti.FramedHermitianSpace.levelAverage_apply_mem` and
  `TauCeti.FramedHermitianSpace.levelAverage_apply_of_mem`: `e_K` is a projection of the forms of
  type `e` onto those of level `K`.
* `TauCeti.FramedHermitianSpace.coe_levelOperator_apply_of_mem`: `levelOperator` is the action of
  `a` where this has level `K`.

## Attribution

The average over a level in the trace formula is as in `New.Space.volume_mul_trace_eq` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean), where `π(a)` is assumed to preserve
`𝒜(V, e, K)` and no average is needed.
-/

public section

noncomputable section

open MeasureTheory NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)}
  (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))

/-- The average `e_K` over a compact open subgroup `K` of `G_f`, on bounded automorphic functions,
for the action of `G_f` by right translation. -/
def levelAverage : V.BoundedAutomorphicFunction →ₗ[ℂ] V.BoundedAutomorphicFunction :=
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  smoothAverage (V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype)
    (hasUnitProOrder_of_algebra ℚ)

/-- `levelAverage` is the smooth average of the action of `K` by right translation. -/
theorem levelAverage_def [CompactSpace K.toSubgroup] :
    V.levelAverage hK = smoothAverage (V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype)
      (hasUnitProOrder_of_algebra ℚ) :=
  (rfl)

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)

variable {μ e} in
/-- The average over `K` maps forms of type `e` to forms of type `e` and level `K`. -/
theorem levelAverage_apply_mem {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ e) :
    V.levelAverage hK F ∈ V.formsOfTypeOfLevel μ e K := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  let σ : Representation ℂ K.toSubgroup V.BoundedAutomorphicFunction :=
    V.boundedAutomorphicRepresentation.comp K.toSubgroup.subtype
  refine (mem_formsOfTypeOfLevel_iff _ _).2
    ⟨smoothAverage_apply_mem σ (hasUnitProOrder_of_algebra ℚ)
      ((V.formsOfType μ e).res K.toSubgroup.subtype) hF, fun k hk g ↦ ?_⟩
  have h := smoothAverage_apply_mem_invariants σ (hasUnitProOrder_of_algebra ℚ) F ⟨k, hk⟩
  rw [← V.boundedAutomorphicRepresentation_apply k]
  exact congrArg (fun F' : V.BoundedAutomorphicFunction ↦ F' g) h

variable {μ e} in
/-- The average over `K` fixes the forms of type `e` and level `K`. -/
theorem levelAverage_apply_of_mem {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfTypeOfLevel μ e K) : V.levelAverage hK F = F := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hK
  refine smoothAverage_apply_of_mem_invariants _ (hasUnitProOrder_of_algebra ℚ) fun k ↦ ?_
  ext g
  exact (V.boundedAutomorphicRepresentation_apply k.val F g).trans
    (((mem_formsOfTypeOfLevel_iff _ _).1 hF).2 k.val k.property g)

/-- The operator `e_K ∘ π(a)` on the forms of type `e` and level `K`, for a compact open subgroup
`K` of `G_f` and an element `a` of the group algebra of `G_f`: act by `a` through right translation,
then average over `K`. -/
def levelOperator (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) :
    Module.End ℂ (V.formsOfTypeOfLevel μ e K) :=
  (V.levelAverage hK ∘ₗ V.boundedAutomorphicRepresentation.asAlgebraHom a).restrict fun F hF ↦ by
    -- `π(a)` preserves the subrepresentation of forms of type `e`
    have h := (V.formsOfType μ e).coe_toRepresentation_asAlgebraHom_apply a
      ⟨F, ((mem_formsOfTypeOfLevel_iff _ _).1 hF).1⟩
    exact V.levelAverage_apply_mem hK (h ▸ Subtype.property _)

/-- `levelOperator` averages the action of `a` over `K`. -/
@[simp]
theorem coe_levelOperator_apply (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι))
    (F : V.formsOfTypeOfLevel μ e K) :
    (V.levelOperator hK μ e a F : V.BoundedAutomorphicFunction) =
      V.levelAverage hK (V.boundedAutomorphicRepresentation.asAlgebraHom a F) :=
  (rfl)

/-- Where the action of `a` on a form of type `e` and level `K` has level `K` again, `levelOperator`
is the action of `a`. -/
theorem coe_levelOperator_apply_of_mem {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    {F : V.formsOfTypeOfLevel μ e K}
    (h : V.boundedAutomorphicRepresentation.asAlgebraHom a F ∈ V.formsOfTypeOfLevel μ e K) :
    (V.levelOperator hK μ e a F : V.BoundedAutomorphicFunction) =
      V.boundedAutomorphicRepresentation.asAlgebraHom a F :=
  V.levelAverage_apply_of_mem hK h

end TauCeti.FramedHermitianSpace
