/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
public import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Averages over a level, and operators on the forms of a type and a level

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, `e` a function on `G_∞(s)` and
`K` a compact subgroup of `G_f`. Write `π` for the action of `G_f` on bounded automorphic
functions by right translation, and `e_K` for the average over `K`. The average is the projection
onto the bounded automorphic functions of level `K`, and it preserves the forms of type `e`. So an
element `a` of the group algebra `ℂ[G_f]` acts on the space `𝒜(V, e, K)` of forms of type `e` and
level `K` by `e_K ∘ π(a)`. This is the action of `a` where `π(a)` preserves the level.

## Main definitions

* `TauCeti.FramedHermitianSpace.levelAverage`: the average `e_K`.
* `TauCeti.FramedHermitianSpace.levelOperator`: the operator `e_K ∘ π(a)` on `𝒜(V, e, K)`, as a
  linear map in `a`.

## Main results

* `TauCeti.FramedHermitianSpace.isProj_levelAverage` and
  `TauCeti.FramedHermitianSpace.range_levelAverage`: `e_K` is a projection onto the bounded
  automorphic functions of level `K`.
* `TauCeti.FramedHermitianSpace.levelAverage_boundedAutomorphicRepresentation_apply` and
  `TauCeti.FramedHermitianSpace.boundedAutomorphicRepresentation_levelAverage_apply`: `e_K` absorbs
  right translation by `K` on both sides.
* `TauCeti.FramedHermitianSpace.ker_levelAverage`: the kernel of `e_K` is the span of the
  differences `π(k) F - F` for `k ∈ K`.
* `TauCeti.FramedHermitianSpace.levelAverage_apply_mem_formsOfTypeOfLevel`: `e_K` maps forms of type
  `e` to forms of type `e` and level `K`.
* `TauCeti.FramedHermitianSpace.coe_levelOperator_apply_of_mem`: `levelOperator` is the action of
  `a` where this has level `K`.
* `TauCeti.FramedHermitianSpace.peterssonForm_levelAverage_comm`: `e_K` is self-adjoint for the
  Petersson product.
* `TauCeti.FramedHermitianSpace.peterssonForm_levelAverage`: the Petersson product of a function of
  level `K` with `e_K F` is its product with `F`.

## Attribution

The average and `levelOperator` are added here to remove an assumption of
`New.Space.volume_mul_trace_eq` in `src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean), namely that `π(a)` preserves `𝒜(V, e, K)`.
-/

public section

noncomputable section

open MeasureTheory NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {K : Subgroup (finiteAdelicUnitaryGroup E ι)}

section Average

variable (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))

/-- The average `e_K` over a compact subgroup `K` of `G_f`, on bounded automorphic functions,
for the action of `G_f` by right translation. -/
def levelAverage : V.BoundedAutomorphicFunction →ₗ[ℂ] V.BoundedAutomorphicFunction :=
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  smoothAverage (V.boundedAutomorphicRepresentation.comp K.subtype)
    (hasUnitProOrder_of_algebra ℚ)

/-- `levelAverage` is the smooth average of the action of `K` by right translation. -/
theorem levelAverage_def [CompactSpace K] :
    V.levelAverage hK = smoothAverage (V.boundedAutomorphicRepresentation.comp K.subtype)
      (hasUnitProOrder_of_algebra ℚ) :=
  (rfl)

/-- The average over `K` is a projection onto the bounded automorphic functions of level `K`. -/
theorem isProj_levelAverage :
    LinearMap.IsProj (V.boundedAutomorphicFunctionsOfLevel K) (V.levelAverage hK) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h_level : V.boundedAutomorphicFunctionsOfLevel K =
      invariants (V.boundedAutomorphicRepresentation.comp K.subtype) := by
    ext F
    simp [mem_invariants, BoundedAutomorphicFunction.ext_iff]
  rw [h_level, V.levelAverage_def hK]
  exact isProj_smoothAverage _ (hasUnitProOrder_of_algebra ℚ)

/-- The average over `K` of a bounded automorphic function has level `K`. -/
theorem levelAverage_apply_mem_boundedAutomorphicFunctionsOfLevel
    (F : V.BoundedAutomorphicFunction) :
    V.levelAverage hK F ∈ V.boundedAutomorphicFunctionsOfLevel K :=
  (V.isProj_levelAverage hK).map_mem F

/-- The average over `K` fixes the bounded automorphic functions of level `K`. -/
theorem levelAverage_apply_of_mem {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.boundedAutomorphicFunctionsOfLevel K) : V.levelAverage hK F = F :=
  (V.isProj_levelAverage hK).map_id F hF

/-- The range of the average over `K` is the space of bounded automorphic functions of level
`K`. -/
@[simp]
theorem range_levelAverage :
    LinearMap.range (V.levelAverage hK) = V.boundedAutomorphicFunctionsOfLevel K :=
  (V.isProj_levelAverage hK).range

/-- Averaging twice over `K` is averaging once. -/
@[simp]
theorem levelAverage_levelAverage (F : V.BoundedAutomorphicFunction) :
    V.levelAverage hK (V.levelAverage hK F) = V.levelAverage hK F :=
  V.levelAverage_apply_of_mem hK
    (V.levelAverage_apply_mem_boundedAutomorphicFunctionsOfLevel hK F)

/-- Averaging twice over `K` is averaging once, as an identity of linear maps. -/
@[simp]
theorem levelAverage_comp_levelAverage :
    V.levelAverage hK ∘ₗ V.levelAverage hK = V.levelAverage hK :=
  LinearMap.ext (V.levelAverage_levelAverage hK)

/-- A bounded automorphic function and its right translate by `k ∈ K` have the same average over
`K`. -/
@[simp]
theorem levelAverage_boundedAutomorphicRepresentation_apply {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ K) (F : V.BoundedAutomorphicFunction) :
    V.levelAverage hK (V.boundedAutomorphicRepresentation k F) = V.levelAverage hK F := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [V.levelAverage_def hK]
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using smoothAverage_apply_apply
    (V.boundedAutomorphicRepresentation.comp K.subtype) (hasUnitProOrder_of_algebra ℚ) ⟨k, hk⟩ F

/-- The average over `K` absorbs right translation by `k ∈ K` on the right: `e_K ∘ π(k) = e_K`. -/
@[simp]
theorem levelAverage_comp_boundedAutomorphicRepresentation {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ K) :
    V.levelAverage hK ∘ₗ V.boundedAutomorphicRepresentation k = V.levelAverage hK :=
  LinearMap.ext (V.levelAverage_boundedAutomorphicRepresentation_apply hK hk)

/-- The average over `K` of a bounded automorphic function is fixed by right translation by
`k ∈ K`. -/
@[simp]
theorem boundedAutomorphicRepresentation_levelAverage_apply {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ K) (F : V.BoundedAutomorphicFunction) :
    V.boundedAutomorphicRepresentation k (V.levelAverage hK F) = V.levelAverage hK F := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [V.levelAverage_def hK]
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using apply_smoothAverage_apply
    (V.boundedAutomorphicRepresentation.comp K.subtype) (hasUnitProOrder_of_algebra ℚ) ⟨k, hk⟩ F

/-- The average over `K` absorbs right translation by `k ∈ K` on the left: `π(k) ∘ e_K = e_K`. -/
@[simp]
theorem boundedAutomorphicRepresentation_comp_levelAverage {k : finiteAdelicUnitaryGroup E ι}
    (hk : k ∈ K) :
    V.boundedAutomorphicRepresentation k ∘ₗ V.levelAverage hK = V.levelAverage hK :=
  LinearMap.ext (V.boundedAutomorphicRepresentation_levelAverage_apply hK hk)

/-- The kernel of the average over `K` is the span of the differences `π(k) F - F` for `k ∈ K`. -/
@[simp]
theorem ker_levelAverage :
    LinearMap.ker (V.levelAverage hK) =
      Coinvariants.ker (V.boundedAutomorphicRepresentation.comp K.subtype) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [V.levelAverage_def hK, ker_smoothAverage]

/-- A linear map that takes the same value at all right translates of `F` by `K` takes this value at
the average of `F` over `K`. -/
theorem map_levelAverage_of_forall_apply_eq {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (φ : V.BoundedAutomorphicFunction →ₗ[ℂ] W) {F : V.BoundedAutomorphicFunction}
    (hφ : ∀ k ∈ K, φ (V.boundedAutomorphicRepresentation k F) = φ F) :
    φ (V.levelAverage hK F) = φ F := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [V.levelAverage_def hK]
  refine map_smoothAverage_of_forall_apply_eq _ _ φ fun k ↦ ?_
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using hφ k k.property

/-- An endomorphism that commutes with right translation by `K` commutes with the average over
`K`. -/
theorem commute_levelAverage {f : Module.End ℂ V.BoundedAutomorphicFunction}
    (hf : ∀ k ∈ K, Commute f (V.boundedAutomorphicRepresentation k)) :
    Commute f (V.levelAverage hK) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [V.levelAverage_def hK]
  refine commute_smoothAverage _ _ fun k ↦ ?_
  simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using hf k k.property

/-- Right translation by an element of the normaliser of `K` commutes with the average over `K`. -/
theorem levelAverage_apply_comm_of_mem_normalizer {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ Subgroup.normalizer (K : Set (finiteAdelicUnitaryGroup E ι)))
    (F : V.BoundedAutomorphicFunction) :
    V.levelAverage hK (V.boundedAutomorphicRepresentation g F) =
      V.boundedAutomorphicRepresentation g (V.levelAverage hK F) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [V.levelAverage_def hK]
  exact smoothAverage_apply_comm_of_mem_normalizer _ K _ hg F

/-- **Nested averages.** For compact subgroups `H ≤ K`, averaging over `H` and then over `K` is
averaging over `K`. -/
theorem levelAverage_levelAverage_subgroup {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsCompact (H : Set (finiteAdelicUnitaryGroup E ι))) (hHK : H ≤ K)
    (F : V.BoundedAutomorphicFunction) :
    V.levelAverage hK (V.levelAverage hH F) = V.levelAverage hK F :=
  V.map_levelAverage_of_forall_apply_eq hH (V.levelAverage hK) fun _ hk ↦
    V.levelAverage_boundedAutomorphicRepresentation_apply hK (hHK hk) F

/-- **Nested averages.** For compact subgroups `H ≤ K`, averaging over `K` and then over `H` is
averaging over `K`. -/
theorem levelAverage_subgroup_levelAverage {H : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hH : IsCompact (H : Set (finiteAdelicUnitaryGroup E ι))) (hHK : H ≤ K)
    (F : V.BoundedAutomorphicFunction) :
    V.levelAverage hH (V.levelAverage hK F) = V.levelAverage hK F :=
  V.map_levelAverage_of_forall_apply_eq hH LinearMap.id fun _ hk ↦
    V.boundedAutomorphicRepresentation_levelAverage_apply hK (hHK hk) F

/-- The average over `K` preserves every subspace stable under right translation by `G_f`. -/
theorem levelAverage_apply_mem (W : Subrepresentation V.boundedAutomorphicRepresentation)
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ W) : V.levelAverage hK F ∈ W := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [V.levelAverage_def hK]
  exact smoothAverage_apply_mem _ _ (W.res K.subtype) hF

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  (μ : Measure (infiniteAdelicUnitaryGroup E s)) (e : infiniteAdelicUnitaryGroup E s → ℂ)

variable {μ e} in
/-- The average over `K` maps forms of type `e` to forms of type `e` and level `K`. -/
theorem levelAverage_apply_mem_formsOfTypeOfLevel {F : V.BoundedAutomorphicFunction}
    (hF : F ∈ V.formsOfType μ e) : V.levelAverage hK F ∈ V.formsOfTypeOfLevel μ e K :=
  (mem_formsOfTypeOfLevel_iff _ _).2 ⟨V.levelAverage_apply_mem hK _ hF,
    (V.mem_boundedAutomorphicFunctionsOfLevel_iff _ _).1
      (V.levelAverage_apply_mem_boundedAutomorphicFunctionsOfLevel hK F)⟩

/-- The operator `e_K ∘ π(a)` on the forms of type `e` and level `K`, for a compact subgroup
`K` of `G_f` and an element `a` of the group algebra of `G_f`: act by `a` through right translation,
then average over `K`. It is linear in `a`. -/
def levelOperator :
    MonoidAlgebra ℂ (finiteAdelicUnitaryGroup E ι) →ₗ[ℂ]
      Module.End ℂ (V.formsOfTypeOfLevel μ e K) where
  toFun a :=
    (V.levelAverage hK ∘ₗ V.boundedAutomorphicRepresentation.asAlgebraHom a).restrict fun F hF ↦ by
      -- `π(a)` preserves the subrepresentation of forms of type `e`
      have h := (V.formsOfType μ e).coe_toRepresentation_asAlgebraHom_apply a
        ⟨F, ((mem_formsOfTypeOfLevel_iff _ _).1 hF).1⟩
      exact V.levelAverage_apply_mem_formsOfTypeOfLevel hK (h ▸ Subtype.property _)
  map_add' a a' := by ext F : 2; simp
  map_smul' c a := by ext F : 2; simp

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
    (h : V.boundedAutomorphicRepresentation.asAlgebraHom a F ∈
      V.boundedAutomorphicFunctionsOfLevel K) :
    (V.levelOperator hK μ e a F : V.BoundedAutomorphicFunction) =
      V.boundedAutomorphicRepresentation.asAlgebraHom a F :=
  V.levelAverage_apply_of_mem hK h

/-- The unit of the group algebra acts as the identity. -/
@[simp]
theorem levelOperator_one : V.levelOperator hK μ e 1 = 1 := by
  ext F : 2
  have h := V.coe_levelOperator_apply_of_mem hK μ e (a := 1) (F := F)
    (by simpa only [map_one, one_apply_eq_self] using
      formsOfTypeOfLevel_le_boundedAutomorphicFunctionsOfLevel _ F.property)
  simpa using h

end Average

/-! ### The average and the Petersson product -/

section Petersson

variable [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
  [MeasurableMul₂ (adelicUnitaryGroup E s)] [Countable V.rationalPoints]
  {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ] [μ.IsMulRightInvariant]
  [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]
  [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
  (hK : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι)))

variable {V}

/-- **The average over `K` is self-adjoint** for the Petersson product over `Γ_V \ G(s)`, taken
against the finite measure `Γ_V.cutoffMeasure μ` for a right invariant `μ` that is left invariant
under `Γ_V`. -/
theorem peterssonForm_levelAverage_comm (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) (V.levelAverage hK F) F' =
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F (V.levelAverage hK F') := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [V.levelAverage_def hK]
  have h := isSelfAdjoint_smoothAverage (V.boundedAutomorphicRepresentation.comp K.subtype)
    (hasUnitProOrder_of_algebra ℚ) (V.peterssonForm (V.rationalPoints.cutoffMeasure μ))
    (fun k F F' ↦ by
      -- right translation preserves the Petersson product
      simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype] using
        peterssonForm_boundedAutomorphicRepresentation k.val F F') F' F
  simpa only [LinearMap.flip_apply] using h.symm

/-- The Petersson product over `Γ_V \ G(s)`, taken against the finite measure `Γ_V.cutoffMeasure μ`
for a right invariant `μ` that is left invariant under `Γ_V`, of a bounded automorphic function `v`
of level `K` with the average over `K` of a bounded automorphic function `F` is its product with
`F`. -/
theorem peterssonForm_levelAverage {v : V.BoundedAutomorphicFunction}
    (hv : v ∈ V.boundedAutomorphicFunctionsOfLevel K) (F : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) v (V.levelAverage hK F) =
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ) v F := by
  rw [← peterssonForm_levelAverage_comm hK v F, V.levelAverage_apply_of_mem hK hv]

end Petersson

end TauCeti.FramedHermitianSpace
