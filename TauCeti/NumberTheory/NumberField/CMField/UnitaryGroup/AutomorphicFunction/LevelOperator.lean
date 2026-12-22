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
`K` a compact subgroup of `G_f`. Write `π` for the action of `G_f` on bounded automorphic
functions by right translation, and `e_K` for the average over `K`
(`Representation.smoothAverage`). An element `a` of the group algebra `ℂ[G_f]` acts on the space
`𝒜(V, e, K)` of forms of type `e` and level `K` by `e_K ∘ π(a)`. This is the action of `a` where
`π(a)` preserves the level.

## Main definitions

* `TauCeti.FramedHermitianSpace.levelOperator`: the operator `e_K ∘ π(a)` on `𝒜(V, e, K)`, as a
  linear map in `a`.

## Main results

* `TauCeti.FramedHermitianSpace.coe_levelOperator_apply`: the values of `levelOperator`.
* `TauCeti.FramedHermitianSpace.coe_levelOperator_apply_of_mem`: `levelOperator` is the action of
  `a` where this has level `K`.

## Attribution

`levelOperator` is added here to remove an assumption of `New.Space.volume_mul_trace_eq` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean), namely that `π(a)` preserves `𝒜(V, e, K)`.
-/

public section

noncomputable section

open MeasureTheory NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {K : Subgroup (finiteAdelicUnitaryGroup E ι)}

/-- The bounded automorphic functions of level `K` are the invariants of `K` under right
translation. -/
private theorem mem_invariants_comp_subtype_iff {F : V.BoundedAutomorphicFunction} :
    F ∈ invariants (V.boundedAutomorphicRepresentation.comp K.subtype) ↔
      F ∈ V.boundedAutomorphicFunctionsOfLevel K := by
  simp [mem_invariants, BoundedAutomorphicFunction.ext_iff]

variable (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)

/-- The operator `e_K ∘ π(a)` on the forms of type `e` and level `K`, for a compact subgroup
`K` of `G_f` and an element `a` of the group algebra of `G_f`: act by `a` through right translation,
then average over `K`. It is linear in `a`. -/
def levelOperator :
    MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι) →ₗ[ℂ]
      Module.End ℂ (V.formsOfTypeOfLevel μ e K) :=
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  { toFun a :=
      (smoothAverage (V.boundedAutomorphicRepresentation.comp K.subtype)
        (hasUnitProOrder_of_algebra ℚ) ∘ₗ
          V.boundedAutomorphicRepresentation.asAlgebraHom a).restrict fun F hF ↦ by
        -- `π(a)` preserves the subrepresentation of forms of type `e`, and so does the average
        have h := (V.formsOfType μ e).coe_toRepresentation_asAlgebraHom_apply a
          ⟨F, ((mem_formsOfTypeOfLevel_iff _ _).1 hF).1⟩
        exact (mem_formsOfTypeOfLevel_iff _ _).2
          ⟨smoothAverage_apply_mem _ _ ((V.formsOfType μ e).res K.subtype)
            (h ▸ Subtype.property _),
          (V.mem_boundedAutomorphicFunctionsOfLevel_iff _ _).1
            (V.mem_invariants_comp_subtype_iff.1 (smoothAverage_apply_mem_invariants _ _ _))⟩
    map_add' a a' := by ext F : 2; simp
    map_smul' c a := by ext F : 2; simp }

/-- `levelOperator` averages the action of `a` over `K`. -/
@[simp]
theorem coe_levelOperator_apply [CompactSpace K]
    (a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)) (F : V.formsOfTypeOfLevel μ e K) :
    (V.levelOperator hK μ e a F : V.BoundedAutomorphicFunction) =
      smoothAverage (V.boundedAutomorphicRepresentation.comp K.subtype)
        (hasUnitProOrder_of_algebra ℚ) (V.boundedAutomorphicRepresentation.asAlgebraHom a F) :=
  (rfl)

/-- Where the action of `a` on a form of type `e` and level `K` has level `K` again, `levelOperator`
is the action of `a`. -/
theorem coe_levelOperator_apply_of_mem {a : MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι)}
    {F : V.formsOfTypeOfLevel μ e K}
    (h : V.boundedAutomorphicRepresentation.asAlgebraHom a F ∈
      V.boundedAutomorphicFunctionsOfLevel K) :
    (V.levelOperator hK μ e a F : V.BoundedAutomorphicFunction) =
      V.boundedAutomorphicRepresentation.asAlgebraHom a F := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [coe_levelOperator_apply,
    smoothAverage_apply_of_mem_invariants _ _ (V.mem_invariants_comp_subtype_iff.2 h)]

end TauCeti.FramedHermitianSpace
