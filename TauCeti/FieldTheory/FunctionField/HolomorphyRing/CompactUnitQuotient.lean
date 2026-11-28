/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Unit
import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
import TauCeti.NumberTheory.LocalField.Units.Shell

/-!
# Compactness of the unit quotient of a holomorphy ring

Let `F / k` be an algebraic function field over a finite field `k`, let `S` be a set of places
and `𝒪_S` its holomorphy ring, and let `T` be a finite set of places disjoint from `S`. The units
of `𝒪_S` embed diagonally in the product `∏_{P ∈ T} F_Pˣ` of the unit groups of the completions.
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
(`TauCeti.exists_units_holomorphyRing_forall_ord_eq`). Multiplying by such a unit moves every
point of the product into the compact set of points whose orders lie in `[0, h_F · deg P₀)`, a
finite union of products of translates of the compact groups `𝒪_Pˣ`.

## Main definitions

* `TauCeti.holomorphyRingUnitsToPiCompletion S T`: the diagonal embedding
  `𝒪_Sˣ → ∏_{P ∈ T} F_Pˣ`.

## Main results

* `TauCeti.exists_units_holomorphyRing_principal_eq_classNumber_smul`: `h_F · D` is the divisor
  of a unit of `𝒪_S` for every degree-zero divisor `D` with no coefficient on `S`.
* `TauCeti.exists_units_holomorphyRing_forall_ord_eq`: the units of `𝒪_S` realize every vector
  of orders at `T` divisible by `h_F · deg P₀`, for a place `P₀` outside `S ∪ T`.
* `TauCeti.compactSpace_quotient_range_holomorphyRingUnitsToPiCompletion`: **the quotient of
  `∏_{P ∈ T} F_Pˣ` by the units of `𝒪_S` is compact.**

## References

* L. Moret-Bailly, *Groupes de Picard et problèmes de Skolem II*, Ann. Sci. ÉNS 22 (1989),
  proof of Lemme 3.10.4.
* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Chapter 14.
-/

public section

namespace TauCeti

open AlgebraicGeometry Divisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The class number kills the obstruction to being the divisor of a unit.** For a degree-zero
divisor `D` with no coefficient on a set `S` of places, `h_F · D` is the divisor of a unit of the
holomorphy ring `𝒪_S`, where `h_F` is the class number of `F / k`.

The statement carries content when `Cl⁰(F)` is finite, for instance over a finite constant field
(`TauCeti.Divisor.finite_ker_degreeClass`); otherwise `classNumber hF` is the junk value `0`. -/
theorem exists_units_holomorphyRing_principal_eq_classNumber_smul (hF : IsFunctionField k F)
    {S : Set (Place k F)} {D : Divisor k F} (hD : degree D = 0)
    (hDS : ∀ P ∈ S, D.coeff P = 0) :
    ∃ u : (holomorphyRing S)ˣ,
      principal hF (Units.map ((holomorphyRing S).val : holomorphyRing S →* F) u) =
        classNumber hF • D := by
  -- The class of `D` lies in the finite group `Cl⁰(F)`, of order `h_F`.
  let c : (degreeClass hF).ker := ⟨(Place.orderSystem hF).divisorClass D, by
    rw [AddMonoidHom.mem_ker, degreeClass_divisorClass, hD]⟩
  have hc := congrArg Subtype.val (card_nsmul_eq_zero' (x := c))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero, ← classNumber_def, ← map_nsmul] at hc
  obtain ⟨z, hz⟩ := (divisorClass_eq_zero_iff hF).mp hc
  obtain ⟨u, hu⟩ := mem_range_unitsMap_holomorphyRing_iff.mpr fun P hP ↦ by
    rw [← coeff_principal hF, hz, WeilDivisor.coeff_nsmul, hDS P hP, mul_zero]
  exact ⟨u, by rw [hu, hz]⟩

/-- **The units of a holomorphy ring realize every order vector divisible by `h_F · deg P₀`.**
Let `T` be a finite set of places disjoint from a set `S` of places and `P₀` a place in neither.
For every family of integers `m P` indexed by `T`, some unit of `𝒪_S` has order
`h_F · deg P₀ · m P` at every `P ∈ T`, where `h_F` is the class number of `F / k`.

The statement carries content when `Cl⁰(F)` is finite, for instance over a finite constant field
(`TauCeti.Divisor.finite_ker_degreeClass`); otherwise `classNumber hF` is the junk value `0`. -/
theorem exists_units_holomorphyRing_forall_ord_eq (hF : IsFunctionField k F)
    {S T : Set (Place k F)} (hT : T.Finite) (hST : Disjoint S T) {P₀ : Place k F}
    (hP₀S : P₀ ∉ S) (hP₀T : P₀ ∉ T) (m : T → ℤ) :
    ∃ u : (holomorphyRing S)ˣ, ∀ P : T,
      P.val.ord ((u : holomorphyRing S) : F) = classNumber hF * P₀.degree * m P := by
  classical
  -- The divisor `∑_{P ∈ T} m P · P`, corrected at `P₀` to degree zero.
  set E : Divisor k F := Finsupp.indicator hT.toFinset fun P hP ↦ m ⟨P, hT.mem_toFinset.mp hP⟩
  set D : Divisor k F := (P₀.degree : ℤ) • E - degree E • WeilDivisor.ofPoint P₀
  have hD : degree D = 0 := by
    rw [degree_sub, degree_zsmul, degree_zsmul, degree_ofPoint, mul_comm, sub_self]
  have hE (P : T) : E.coeff P = m P := by
    simp [E, WeilDivisor.coeff, Finsupp.indicator_of_mem (hT.mem_toFinset.mpr P.property)]
  have hE₀ (P : Place k F) (hP : P ∉ T) : E.coeff P = 0 := by
    simp [E, WeilDivisor.coeff, Finsupp.indicator_of_notMem (hT.mem_toFinset.not.mpr hP)]
  have hDcoeff (P : Place k F) (hP : P ≠ P₀) : D.coeff P = P₀.degree * E.coeff P := by
    simp [D, WeilDivisor.coeff_ofPoint_of_ne hP]
  obtain ⟨u, hu⟩ := exists_units_holomorphyRing_principal_eq_classNumber_smul hF hD
    fun P hP ↦ by
      rw [hDcoeff P (ne_of_mem_of_not_mem hP hP₀S), hE₀ P (hST.notMem_of_mem_left hP), mul_zero]
  refine ⟨u, fun P ↦ ?_⟩
  have := congrArg (WeilDivisor.coeff · P.val) hu
  simp only [coeff_principal, Units.coe_map, MonoidHom.coe_ofClass, Subalgebra.coe_val,
    WeilDivisor.coeff_nsmul] at this
  rw [this, hDcoeff P (ne_of_mem_of_not_mem P.property hP₀T), hE, mul_assoc]

/-- The diagonal embedding `𝒪_Sˣ → ∏_{P ∈ T} F_Pˣ` of the units of the holomorphy ring `𝒪_S` in
the unit groups of the completions of `F` at the places of `T`. -/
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

end TauCeti
