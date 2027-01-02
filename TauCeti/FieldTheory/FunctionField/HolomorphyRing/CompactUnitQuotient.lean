/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Extension
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Extension
import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Unit
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
import TauCeti.NumberTheory.LocalField.Units.Shell
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Compactness of the unit quotient of a holomorphy ring

Let `F / k` be an algebraic function field over a finite field `k`, let `S` be a set of places
and `𝒪_S` its holomorphy ring, and let `T` be a finite set of places disjoint from `S`. The units
of `𝒪_S` map diagonally to the product `∏_{P ∈ T} F_Pˣ` of the unit groups of the completions.
This file proves that, as soon as some place lies neither in `S` nor in `T`, the quotient

`(∏_{P ∈ T} F_Pˣ) / 𝒪_Sˣ`

is compact (`TauCeti.compactSpace_quotient_range_holomorphyRingUnitsToPiCompletion`). For the
coordinate ring `R = 𝒪_S` of a smooth affine curve, whose places at infinity form the finite
complement `Sᶜ`, this is the compactness of `(∏_{P ∈ T} F_Pˣ) / Rˣ` for every proper subset `T` of
the places at infinity, an input to the approximation argument behind Moret-Bailly's
integral-point theorem over global function fields.

Some place must be missed. For `F = 𝔽_q(t)`, `S` the places other than `0` and `∞` and
`T = {0, ∞}`, the units of `𝒪_S = 𝔽_q[t, t⁻¹]` are the `c · t ^ n`, whose orders at `0` and `∞`
are `n` and `-n`. The sum of the two orders is then a continuous homomorphism onto `ℤ` that
vanishes on the units, so the quotient is not compact. For `T = {0}` alone the units already
realize every order at `0`.

The proof goes through the orders. The divisor of a unit of `𝒪_S` is supported off `S`, and the
finiteness of the degree-zero divisor class group (`TauCeti.Divisor.finite_ker_degreeClass`)
gives the converse up to the class number: `h_F · D` is the divisor of a unit of `𝒪_S` for every
degree-zero divisor `D` supported off `S`
(`TauCeti.exists_units_holomorphyRing_principal_eq_classNumber_smul`). Correcting the orders at
`T` by a multiple of a place `P₀` outside `S ∪ T` makes them degree zero, so the orders of the
units of `𝒪_S` at `T` contain every vector divisible by `h_F · deg P₀`
(`TauCeti.exists_units_holomorphyRing_forall_ord_eq`, in
`TauCeti.FieldTheory.FunctionField.HolomorphyRing.Unit`). Multiplying by such a unit moves every
point of the product into the compact set of points whose orders lie in `[0, h_F · deg P₀)`, a
finite union of products of translates of the compact groups `𝒪_Pˣ`.

The same compactness holds over a finite extension `F' / F`, for the places of `F'` lying over
`S` and over `T`, whose holomorphy ring is the integral closure of `𝒪_S` in `F'`. Taking a family
`(F'ᵢ)` of finite extensions, the quotient of `∏ᵢ ∏_{P' ∣ T} F'_{i, P'}ˣ` by the product of the
units of these holomorphy rings, together with the diagonal image of `∏_{P ∈ T} F_Pˣ`, is again
compact. This is the unit quotient of a boundary algebra: for the coordinate ring `R` of an
affine curve and `R_Z = ∏ᵢ R'ᵢ` a product of integral closures of `R` in finite extensions of
`F`, the product of completions is `(R_Z ⊗_R ∏_{P ∈ T} F_P)ˣ`
(`TauCeti.piCompletionTensorPiEquivOfIsFunctionField`, in
`TauCeti.FieldTheory.FunctionField.Place.Completion.Semilocal.Tensor`), the subgroups match
(`TauCeti.map_piCompletionTensorPiUnitsEquivOfIsFunctionField_range_sup_range`), and
`(R_Z ⊗_R ∏_{P ∈ T} F_P)ˣ / (R_Zˣ · ∏_{P ∈ T} F_Pˣ)` is compact for the module topology of the
boundary algebra (`TauCeti.compactSpace_quotient_range_includeRight_sup_range_includeLeft`, both
in `TauCeti.FieldTheory.FunctionField.HolomorphyRing.CompletionTensor`).

## Main definitions

* `TauCeti.holomorphyRingUnitsToPiCompletion S T`: the diagonal homomorphism
  `𝒪_Sˣ → ∏_{P ∈ T} F_Pˣ`.
* `TauCeti.piCompletionUnitsExtension T`: the diagonal homomorphism
  `∏_{P ∈ T} F_Pˣ → ∏_{P' ∣ T} F'_{P'}ˣ` along an extension `F' / F`.

## Main results

* `TauCeti.compactSpace_quotient_range_holomorphyRingUnitsToPiCompletion`: **the quotient of
  `∏_{P ∈ T} F_Pˣ` by the units of `𝒪_S` is compact.**
* `TauCeti.compactSpace_quotient_range_holomorphyRingUnitsToPiCompletion_setOf_restrict_mem`: the
  same over a finite extension `F' / F`, for the places lying over `S` and `T`.
* `TauCeti.compactSpace_quotient_pi_range_sup_range_piCompletionUnitsExtension`: **the quotient
  of `∏ᵢ ∏_{P' ∣ T} F'_{i, P'}ˣ` by the units of the holomorphy rings over `S` and the diagonal
  image of `∏_{P ∈ T} F_Pˣ` is compact**, the product-of-completions form of the boundary-algebra
  unit quotient.

## References

* L. Moret-Bailly, *Groupes de Picard et problèmes de Skolem II*, Ann. Sci. ÉNS 22 (1989),
  Lemmes 3.10.3 and 3.10.4 and their proofs.
* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Chapter 14.
-/

public section

namespace TauCeti

open Divisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The diagonal homomorphism `𝒪_Sˣ → ∏_{P ∈ T} F_Pˣ` from the units of the holomorphy ring `𝒪_S`
to the unit groups of the completions of `F` at the places of `T`. -/
noncomputable def holomorphyRingUnitsToPiCompletion (S T : Set (Place k F)) :
    (holomorphyRing S)ˣ →* ∀ P : T, P.val.Completionˣ :=
  MonoidHom.pi fun P ↦ Units.map ((P.val.completionEmbedding : F →* P.val.Completion).comp
    ((holomorphyRing S).val : holomorphyRing S →* F))

@[simp]
theorem holomorphyRingUnitsToPiCompletion_apply (S T : Set (Place k F))
    (u : (holomorphyRing S)ˣ) (P : T) :
    holomorphyRingUnitsToPiCompletion S T u P =
      Units.map (P.val.completionEmbedding : F →* P.val.Completion)
        (Units.map ((holomorphyRing S).val : holomorphyRing S →* F) u) := by
  rw [holomorphyRingUnitsToPiCompletion, MonoidHom.pi_apply, Units.map_comp,
    MonoidHom.comp_apply]

/-- The component at `P ∈ T` of the image of a unit of `𝒪_S` is its image in the completion. -/
theorem coe_holomorphyRingUnitsToPiCompletion_apply (S T : Set (Place k F))
    (u : (holomorphyRing S)ˣ) (P : T) :
    (holomorphyRingUnitsToPiCompletion S T u P : P.val.Completion) =
      P.val.completionEmbedding ((u : holomorphyRing S) : F) := by
  simp

/-- **The unit quotient of a holomorphy ring is compact.** Let `F / k` be an algebraic function
field over a finite field, `S` a set of places and `T` a finite set of places disjoint from `S`,
such that some place lies in neither. Then the quotient of the product `∏_{P ∈ T} F_Pˣ` of the
unit groups of the completions by the diagonal image of the units of the holomorphy ring `𝒪_S` is
compact.

Some place must be missed: for `𝒪_S = 𝔽_q[t, t⁻¹]` and `T = {0, ∞}` the sum of the orders at `0`
and `∞` maps the quotient onto `ℤ`. -/
theorem compactSpace_quotient_range_holomorphyRingUnitsToPiCompletion
    (hF : IsFunctionField k F) [Finite k] {S T : Set (Place k F)} (hT : T.Finite)
    (hST : Disjoint S T) (hSTu : S ∪ T ≠ Set.univ) :
    CompactSpace ((∀ P : T, P.val.Completionˣ) ⧸
      (holomorphyRingUnitsToPiCompletion S T).range) := by
  obtain ⟨P₀, hP₀⟩ := (Set.ne_univ_iff_exists_notMem _).mp hSTu
  have (P : T) : Finite P.val.ResidueField :=
    have := P.val.finiteDimensional_residueField hF
    Module.finite_of_finite k
  set M : ℤ := classNumber hF * P₀.degree
  have hM : 0 < M := mul_pos (mod_cast classNumber_pos hF)
    (mod_cast P₀.one_le_degree_of_isFunctionField hF)
  -- The compact set of points whose orders at `T` all lie in `[0, M)` maps onto the quotient.
  set C : Set (∀ P : T, P.val.Completionˣ) :=
    Set.univ.pi fun P ↦ ⋃ n ∈ Finset.Ico 0 M, valuationShell P.val.Completion n
  have hC : IsCompact C := isCompact_univ_pi fun P ↦
    (Finset.Ico 0 M).isCompact_biUnion fun n _ ↦ isCompact_valuationShell n
  refine ⟨?_⟩
  convert hC.image QuotientGroup.continuous_mk
  refine (Set.eq_univ_of_forall fun q ↦ ?_).symm
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  -- The order of `x` at `P ∈ T`, and the unit of `𝒪_S` moving it into `[0, M)`.
  let n (P : T) : ℤ := Multiplicative.toAdd (normalizedValuation P.val.Completion (x P))
  obtain ⟨u, hu⟩ := exists_units_holomorphyRing_forall_ord_eq hF hT hST
    (fun h ↦ hP₀ (Or.inl h)) (fun h ↦ hP₀ (Or.inr h)) fun P ↦ -(n P / M)
  refine ⟨x * holomorphyRingUnitsToPiCompletion S T u, fun P _ ↦ ?_,
    QuotientGroup.mk_mul_of_mem _ ⟨u, rfl⟩⟩
  have hu' : normalizedValuation P.val.Completion (holomorphyRingUnitsToPiCompletion S T u P) =
      Multiplicative.ofAdd (M * -(n P / M)) := by
    rw [holomorphyRingUnitsToPiCompletion_apply,
      Place.normalizedValuation_unitsMap_completionEmbedding, Units.coe_map,
      MonoidHom.coe_ofClass, Subalgebra.coe_val, hu P]
  simp only [Set.mem_iUnion, Finset.mem_Ico, mem_valuationShell]
  refine ⟨n P % M, ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩, ?_⟩
  rw [Pi.mul_apply, map_mul, toAdd_mul, hu', toAdd_ofAdd, Int.emod_def]
  ring

/-! ### Finite extensions and the boundary algebra -/

section Extension

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k' F'] [Algebra k F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

section Map

variable [Algebra.IsIntegral F F']

/-- The diagonal homomorphism `∏_{P ∈ T} F_Pˣ → ∏_{P' ∣ T} F'_{P'}ˣ` along an integral extension
`F' / F`: the component at a place `P'` of `F'` lying over `P ∈ T` is the image of the component
at `P` under the completed extension `F_P → F'_{P'}` (`TauCeti.Place.completionExtension`). -/
noncomputable def piCompletionUnitsExtension (T : Set (Place k F)) :
    (∀ P : T, P.val.Completionˣ) →*
      ∀ P' : {P' : Place k' F' | P'.restrict k F ∈ T}, P'.val.Completionˣ :=
  MonoidHom.pi fun P' ↦
    (Units.map ((P'.val.restrict k F).completionExtension P'.val rfl : _ →* _)).comp
      (Pi.evalMonoidHom (fun P : T ↦ P.val.Completionˣ) ⟨_, P'.prop⟩)

@[simp]
theorem piCompletionUnitsExtension_apply (T : Set (Place k F)) (x : ∀ P : T, P.val.Completionˣ)
    (P' : {P' : Place k' F' | P'.restrict k F ∈ T}) :
    piCompletionUnitsExtension T x P' =
      Units.map ((P'.val.restrict k F).completionExtension P'.val rfl : _ →* _)
        (x ⟨_, P'.prop⟩) :=
  (rfl)

/-- The component at `P' ∣ P` of the image of a family of local units is the image of its
component at `P` under the completed extension. -/
theorem coe_piCompletionUnitsExtension_apply (T : Set (Place k F))
    (x : ∀ P : T, P.val.Completionˣ) (P' : {P' : Place k' F' | P'.restrict k F ∈ T}) :
    (piCompletionUnitsExtension T x P' : P'.val.Completion) =
      (P'.val.restrict k F).completionExtension P'.val rfl (x ⟨_, P'.prop⟩) := by
  simp

/-- The diagonal homomorphism `∏_{P ∈ T} F_Pˣ → ∏_{P' ∣ T} F'_{P'}ˣ` is continuous. -/
theorem continuous_piCompletionUnitsExtension (T : Set (Place k F)) :
    Continuous (piCompletionUnitsExtension (k' := k') (F' := F') T) :=
  continuous_pi fun P' ↦ (Continuous.units_map _
    ((P'.val.restrict k F).continuous_completionExtension P'.val rfl)).comp (continuous_apply _)

/-- The diagonal map of local unit groups is compatible with the diagonal embeddings of global
units: a unit of `𝒪_S` lands, in the completions above `T`, where its image in the holomorphy
ring of the places above `S` does. -/
theorem piCompletionUnitsExtension_holomorphyRingUnitsToPiCompletion (S T : Set (Place k F))
    (u : (holomorphyRing S)ˣ) :
    piCompletionUnitsExtension T (holomorphyRingUnitsToPiCompletion S T u) =
      holomorphyRingUnitsToPiCompletion {P' : Place k' F' | P'.restrict k F ∈ S}
        {P' : Place k' F' | P'.restrict k F ∈ T}
        (Units.map (holomorphyRingMap (S' := {P' : Place k' F' | P'.restrict k F ∈ S})
          fun _ h ↦ h : holomorphyRing S →* _) u) := by
  ext P'
  simp

end Map

/-- **The unit quotient over a finite extension is compact.** Let `F' / F` be a finite extension
of algebraic function fields over a finite field, `S` a set of places of `F` and `T` a finite set
of places of `F` disjoint from `S`, such that some place of `F` lies in neither. Then the
quotient of `∏_{P' ∣ T} F'_{P'}ˣ` by the units of the holomorphy ring of the places of `F'` lying
over `S` is compact. That holomorphy ring is the integral closure of `𝒪_S` in `F'`
(`TauCeti.coe_holomorphyRing_setOf_restrict_mem`). -/
theorem compactSpace_quotient_range_holomorphyRingUnitsToPiCompletion_setOf_restrict_mem
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') [Finite k] [FiniteDimensional F F']
    {S T : Set (Place k F)} (hT : T.Finite) (hST : Disjoint S T) (hSTu : S ∪ T ≠ Set.univ) :
    CompactSpace ((∀ P' : {P' : Place k' F' | P'.restrict k F ∈ T}, P'.val.Completionˣ) ⧸
      (holomorphyRingUnitsToPiCompletion {P' : Place k' F' | P'.restrict k F ∈ S}
        {P' : Place k' F' | P'.restrict k F ∈ T}).range) := by
  have := hF.finiteDimensional_baseExtension hF'
  have : Finite k' := Module.finite_of_finite k
  obtain ⟨P₀, hP₀⟩ := (Set.ne_univ_iff_exists_notMem _).mp hSTu
  obtain ⟨P₀', rfl⟩ := Place.restrict_surjective_of_finiteDimensional hF hF' P₀
  refine compactSpace_quotient_range_holomorphyRingUnitsToPiCompletion hF'
    ((hT.biUnion fun P _ ↦ Place.finite_setOf_restrict_eq k F P).subset
      fun P' hP' ↦ Set.mem_biUnion hP' rfl)
    (Set.disjoint_left.mpr fun _ hS hT ↦ Set.disjoint_left.mp hST hS hT)
    ((Set.ne_univ_iff_exists_notMem _).mpr ⟨P₀', hP₀⟩)

end Extension

/-- **The unit quotient over a family of extensions is compact.** Let `F / k` be an algebraic
function field over a finite field, `S` a set of places and `T` a finite set of places disjoint
from `S`, such that some place lies in neither, and let `(F'ᵢ)` be a family of finite extensions
of `F`. Then the quotient of

`∏ᵢ ∏_{P' ∣ T} F'_{i, P'}ˣ`

by the product of the units of the holomorphy rings of the places of `F'ᵢ` over `S`, together with
the diagonal image of `∏_{P ∈ T} F_Pˣ`, is compact.

Mathematically, for a finite family, with `𝒪_S` the coordinate ring `R` of an affine curve and
`R_Z = ∏ᵢ R'ᵢ` the product of the integral closures `R'ᵢ` of `R` in the `F'ᵢ`
(`TauCeti.coe_holomorphyRing_setOf_restrict_mem`), this corresponds to the compactness of
`(R_Z ⊗_R ∏_{P ∈ T} F_P)ˣ / (R_Zˣ · ∏_{P ∈ T} F_Pˣ)`, through the identification of
`R_Z ⊗_R ∏_{P ∈ T} F_P` with `∏ᵢ ∏_{P' ∣ T} F'_{i, P'}`
(`TauCeti.piCompletionTensorPiEquivOfIsFunctionField`), under which the subgroup above is the one
generated by `R_Zˣ` and `(∏_{P ∈ T} F_P)ˣ`
(`TauCeti.map_piCompletionTensorPiUnitsEquivOfIsFunctionField_range_sup_range`). This compactness
is transferred to the boundary algebra under its module topology over `∏_{P ∈ T} F_P` by
`TauCeti.compactSpace_quotient_range_includeRight_sup_range_includeLeft`. The per-place
ingredient is `F_P ⊗_F F' ≃ ∏_{P' ∣ P} F'_{P'}` (`TauCeti.Place.completionSemilocalEquiv`). -/
theorem compactSpace_quotient_pi_range_sup_range_piCompletionUnitsExtension {ι : Type*}
    {k' F' : ι → Type*} [∀ i, Field (k' i)] [∀ i, Field (F' i)] [∀ i, Algebra k (k' i)]
    [∀ i, Algebra (k' i) (F' i)] [∀ i, Algebra k (F' i)] [∀ i, Algebra F (F' i)]
    [∀ i, IsScalarTower k (k' i) (F' i)] [∀ i, IsScalarTower k F (F' i)]
    [∀ i, FiniteDimensional F (F' i)] (hF : IsFunctionField k F)
    (hF' : ∀ i, IsFunctionField (k' i) (F' i)) [Finite k] {S T : Set (Place k F)} (hT : T.Finite)
    (hST : Disjoint S T) (hSTu : S ∪ T ≠ Set.univ) :
    CompactSpace ((∀ i, ∀ P' : {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T},
        P'.val.Completionˣ) ⧸
      (Subgroup.pi Set.univ (fun i ↦ (holomorphyRingUnitsToPiCompletion
          {P' : Place (k' i) (F' i) | P'.restrict k F ∈ S}
          {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}).range) ⊔
        (MonoidHom.pi fun i ↦ piCompletionUnitsExtension (k' := k' i) (F' := F' i) T).range)) :=
  have (i : ι) := compactSpace_quotient_range_holomorphyRingUnitsToPiCompletion_setOf_restrict_mem
    hF (hF' i) hT hST hSTu
  have := Subgroup.compactSpace_quotient_pi fun i ↦ (holomorphyRingUnitsToPiCompletion
    {P' : Place (k' i) (F' i) | P'.restrict k F ∈ S}
    {P' : Place (k' i) (F' i) | P'.restrict k F ∈ T}).range
  Subgroup.compactSpace_quotient_of_le le_sup_left

end TauCeti
