/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Invariant
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction.Lattice
import Mathlib.Algebra.BigOperators.Field
import TauCeti.LinearAlgebra.RootSystem.Weyl.Hom
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Inversions

/-!
# The dot alternatization and the Weyl denominator identity for a root datum

Let `P` be a root datum, a root pairing over `ℤ`, with a base and weight lattice `M`, and let
`ℤ[M]` be its integral group algebra, with `e^x` the basis element at `x`. In a root datum the Weyl
vector `ρ` need not be a weight (for `PGL₂` it is half a root), but for every Weyl-group element
`w` the difference `ρ - w ρ = ∑_{β > 0, w⁻¹ β < 0} β` is a sum of roots. This file defines the
**dot alternatization**

`J(f) = ∑_{w ∈ W} sgn(w) e^{-(ρ - w ρ)} w(f)`,

a `ℤ`-linear endomorphism of `ℤ[M]` (`RootPairing.dotAlternatization`). On a basis element it is
the alternating sum `J(e^x) = ∑_w sgn(w) e^{w ⬝ x}` over the dot orbit `w ⬝ x = w(x + ρ) - ρ`,
the Weyl numerator of `x` (compare `TauCeti.weylNumerator`, which needs `ρ` to be a weight). Its
basic properties are that it is linear over the Weyl-invariant elements, and that it is
antisymmetric for the twisted simple reflections, `J(e^{-αᵢ} sᵢ(f)) = -J(f)`.

The main result is the **Weyl denominator identity** for a root datum:

`J(1) = ∑_{w ∈ W} sgn(w) e^{-(ρ - w ρ)} = ∏_{α > 0} (1 - e^{-α}) = Δ`.

The version `TauCeti.weylDenominator_eq_weylNumerator_zero` is stated for a root system over an
ordered ring in which `2` is invertible, so that `ρ` is a weight and the roots span. Neither holds
for a general root datum such as that of `GLₙ` (roots do not span) or `PGL₂` (`ρ` is not a weight).
The identity here is the form needed for the integral Demazure operators of
`TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic`, which live on such root data.

## The argument

Write `T_w(f) = e^{-(ρ - w ρ)} w(f)`, the twisted reindexing `TauCeti.twistedWeylReindex`. Since
`ρ - v w ρ = (ρ - v ρ) + v(ρ - w ρ)`, the `T_w` compose like the group, `T_v T_w = T_{v w}`, and so
`T_v J = sgn(v) J`; also `T_w Δ = sgn(w) Δ`. In terms of coefficients, `J(f)` and `Δ` are
alternating for the dot action: `[e^{w ⬝ x}] f = sgn(w) [e^x] f`. Such an element is determined by
its coefficients on the dominant chamber (`RootPairing.eq_zero_of_forall_coeff_latticeDotAction`):
every weight `x` has a Weyl translate `w ⬝ x` with `2(w ⬝ x) + 2ρ = w(2x + 2ρ)` dominant, and if
`w ⬝ x` is not itself dominant it pairs to `-1` with some simple coroot, so the twisted simple
reflection fixes it and changes the sign of its coefficient. Only `2ρ`, which is always a weight,
enters. For dominant `λ`, the only dominant weight of `J(e^λ)` is `λ`, with coefficient `1`, since a
dot translate `w ⬝ λ` is dominant only for `w = 1`
(`RootPairing.eq_one_of_latticeDotAction_mem_dominantChamber`). So an alternating element `f` is
the sum of the `[e^ν] f · J(e^ν)` over the dominant weights `ν`
(`RootPairing.eq_sum_of_forall_coeff_latticeDotAction`). The only dominant weight of `Δ` is `0`,
with coefficient `1` (`TauCeti.coeff_weylDenominator_of_mem_dominantChamber`), and this gives
`Δ = J(1)`.

## Main definitions

* `RootPairing.dotAlternatization`: the dot alternatization `J` of `ℤ[M]`.

## Main results

* `RootPairing.dotAlternatization_apply` and `RootPairing.dotAlternatization_single`: the defining
  formula, and its value on a basis element.
* `RootPairing.dotAlternatization_mul_of_isWeylInvariant`: `J(g f) = g J(f)` for Weyl-invariant
  `g`.
* `RootPairing.dotAlternatization_single_neg_root_mul`: `J(e^{-αᵢ} sᵢ(f)) = -J(f)` for a simple
  root `αᵢ`.
* `RootPairing.dotAlternatization_single_reflection_sub_root`: `J(e^{sᵢ x - αᵢ}) = -J(e^x)` for a
  simple root `αᵢ`.
* `RootPairing.coeff_dotAlternatization`: the coefficient of `J(f)` at `ν` is
  `∑_w sgn(w) [e^{w ⬝ ν}] f`, for the dot action `RootPairing.latticeDotAction` on `M`.
* `RootPairing.coeff_dotAlternatization_latticeDotAction` and
  `RootPairing.dotAlternatization_single_latticeDotAction`: the coefficients of `J(f)`, and the
  values `J(e^x)`, change by the sign `sgn(w)` under the dot action of `w`.
* `RootPairing.coeff_dotAlternatization_single_of_mem_dominantChamber`: for dominant `λ` and `ν` the
  coefficient of `J(e^λ)` at `ν` is `1` if `λ = ν` and `0` otherwise.
* `RootPairing.exists_sub_mem_rootSpan_of_coeff_dotAlternatization_ne_zero`: every weight of `J(f)`
  is congruent to a weight of `f` modulo the root lattice.
* `RootPairing.eq_sum_of_forall_coeff_latticeDotAction`: an element `f` alternating for the dot
  action is `∑_ν [e^ν] f · J(e^ν)`, the sum over the dominant weights `ν`. The statement and its
  proof follow `TauCeti.IsDotAlternating.eq_sum_weylNumerator` in
  `TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating`, which is for a root system over a ring in
  which `2` is invertible. `RootPairing.dotAlternatization_eq_sum` is the case of `J(f)`.
* `RootPairing.dotAlternatization_one`: **the Weyl denominator identity** `J(1) = Δ`.
* `TauCeti.IsWeylInvariant.dotAlternatization_eq_weylDenominator_mul`: `J(f) = Δ f` for
  Weyl-invariant `f`.
* `RootPairing.single_mul_mapDomainRingHom_weylDenominator`,
  `RootPairing.single_mul_mapDomainRingHom_dotAlternatization_single` and
  `RootPairing.sum_weylSign_smul_single_eq_prod`: the Weyl denominator, the dot alternatization of
  a basis element and the Weyl denominator identity specialized along `e^μ ↦ v^{g(μ)}` for an
  additive map `g : M →+ ℚ`, in the group algebra `ℤ[ℚ]` of Laurent polynomials with rational
  exponents.
* `RootPairing.Hom.mapDomain_dotAlternatization`: the weight map of a morphism of root data sending
  simple roots to simple roots carries `J` to `J`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Ch. VI, §3, no. 3.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Ch. VI, §24.3.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part II, §5.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base)

/-! ### The shift `ρ - w ρ` and the twisted reindexing `T_w` -/

/-- The shift `ρ - w ρ = ∑_{β > 0, w⁻¹ β < 0} β`, which is a weight even when `ρ` is not. -/
private abbrev rhoShift (w : P.weylGroup) : M := ∑ i ∈ inversionsFinset P b w⁻¹, P.root i

/-- The twisted reindexing `T_w(f) = e^{-(ρ - w ρ)} w(f)`, under which `e^x ↦ e^{w ⬝ x}`. -/
private abbrev dotReindex (w : P.weylGroup) : AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ M :=
  twistedWeylReindex P (-rhoShift P b w) w

private lemma dotReindex_dotReindex (v w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    dotReindex P b v (dotReindex P b w f) = dotReindex P b (v * w) f := by
  simp only [twistedWeylReindex_apply, smul_mul', mul_smul, ← mul_assoc,
    sum_root_inversionsFinset_mul, comapSMul_single, single_mul_single, mul_one, smul_neg, neg_add]

/-- The coefficient of `T_w(f)` at `w ⬝ x` is the coefficient of `f` at `x`. -/
private lemma coeff_dotReindex (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) (x : M) :
    (dotReindex P b w f).coeff (latticeDotAction P b w x) = f.coeff x := by
  rw [latticeDotAction_def, coeff_twistedWeylReindex, sub_neg_eq_add, sub_add_cancel, inv_smul_smul]

variable [P.IsReduced]

private lemma rhoShift_ofIdx {i : ι} (hi : i ∈ b.support) :
    rhoShift P b (weylGroup.ofIdx P i) = P.root i := by
  simp [rhoShift, inversionsFinset_ofIdx P b hi]

private lemma dotReindex_ofIdx {i : ι} (hi : i ∈ b.support) (f : AddMonoidAlgebra ℤ M) :
    dotReindex P b (weylGroup.ofIdx P i) f =
      single (-P.root i) 1 * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f := by
  rw [twistedWeylReindex_apply, rhoShift_ofIdx P b hi,
    weylGroup_ofIdx_smul_eq_mapDomainRingEquiv]

/-- The Weyl denominator is alternating for the twisted action: `T_w Δ = sgn(w) Δ`. -/
private lemma dotReindex_weylDenominator (w : P.weylGroup) :
    dotReindex P b w (weylDenominator P b) = (weylSign P b w : ℤ) • weylDenominator P b := by
  have hcancel : single (-rhoShift P b w) (1 : ℤ) * single (rhoShift P b w) 1 = 1 := by
    rw [single_mul_single, neg_add_cancel, mul_one, one_def]
  have hsign : single (rhoShift P b w) ((-1 : ℤ) ^ (inversionsFinset P b w⁻¹).card) =
      (weylSign P b w : ℤ) • single (rhoShift P b w) 1 := by
    rw [smul_single', mul_one, card_inversionsFinset, ncard_inversions_inv, weylSign_apply]
    simp
  rw [twistedWeylReindex_apply, comapSMul_eq_mapDomain, mapDomain_smul_weylDenominator, hsign,
    smul_mul_assoc, mul_smul_comm, ← mul_assoc, hcancel, one_mul]

/-- The coefficient form of alternation for the twisted action. -/
private lemma coeff_latticeDotAction_of_dotReindex_eq {f : AddMonoidAlgebra ℤ M}
    (hf : ∀ w, dotReindex P b w f = (weylSign P b w : ℤ) • f) (w : P.weylGroup) (x : M) :
    f.coeff (latticeDotAction P b w x) = (weylSign P b w : ℤ) * f.coeff x := by
  have h := coeff_dotReindex P b w f x
  rw [hf w, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
  rw [← h, ← mul_assoc, Int.units_coe_mul_self, one_mul]

/-! ### The dot alternatization -/

variable [Fintype P.weylGroup]

/-- **The dot alternatization** `J(f) = ∑_{w ∈ W} sgn(w) e^{-(ρ - w ρ)} w(f)` of the integral group
algebra of a root datum, where `ρ - w ρ = ∑_{β > 0, w⁻¹ β < 0} β`. On a basis element it is the
alternating sum `J(e^x) = ∑_w sgn(w) e^{w ⬝ x}` over the dot orbit `w ⬝ x = w(x + ρ) - ρ`
(`RootPairing.dotAlternatization_single`). -/
def dotAlternatization : AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ M :=
  ∑ w : P.weylGroup, (weylSign P b w : ℤ) • dotReindex P b w

private lemma dotAlternatization_eq_sum_reindex (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b f = ∑ w : P.weylGroup, (weylSign P b w : ℤ) • dotReindex P b w f := by
  simp [dotAlternatization]

/-- The defining formula of `RootPairing.dotAlternatization`. -/
theorem dotAlternatization_apply (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b f = ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
      (single (-∑ i ∈ inversionsFinset P b w⁻¹, P.root i) 1 * mapDomain (w • ·) f) := by
  simp only [dotAlternatization_eq_sum_reindex, twistedWeylReindex_apply, comapSMul_eq_mapDomain]

/-- The dot alternatization of a basis element `e^x` is `∑_w sgn(w) e^{w x - (ρ - w ρ)}`, the
alternating sum over the dot orbit of `x`. -/
theorem dotAlternatization_single (x : M) :
    dotAlternatization P b (single x 1) = ∑ w : P.weylGroup, (weylSign P b w : ℤ) •
      single (w • x - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i) 1 := by
  rw [dotAlternatization_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mapDomain_single, single_mul_single, mul_one, neg_add_eq_sub]

private lemma dotAlternatization_dotReindex (v : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b (dotReindex P b v f) =
      (weylSign P b v : ℤ) • dotAlternatization P b f := by
  simp only [dotAlternatization_eq_sum_reindex, dotReindex_dotReindex, Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun w ↦ ?_
  rw [Equiv.coe_mulRight, map_mul, Units.val_mul, mul_left_comm, Int.units_coe_mul_self, mul_one]

private lemma dotReindex_dotAlternatization (v : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    dotReindex P b v (dotAlternatization P b f) =
      (weylSign P b v : ℤ) • dotAlternatization P b f := by
  simp only [dotAlternatization_eq_sum_reindex, map_sum, map_zsmul, dotReindex_dotReindex,
    Finset.smul_sum, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun w ↦ ?_
  rw [Equiv.coe_mulLeft, map_mul, Units.val_mul, ← mul_assoc, Int.units_coe_mul_self, one_mul]

/-- **The dot alternatization is linear over the Weyl-invariant elements**: `J(g f) = g J(f)`. -/
theorem dotAlternatization_mul_of_isWeylInvariant {g : AddMonoidAlgebra ℤ M}
    (hg : IsWeylInvariant P g) (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b (g * f) = g * dotAlternatization P b f := by
  simp only [dotAlternatization_eq_sum_reindex, Finset.mul_sum, mul_smul_comm,
    twistedWeylReindex_mul_of_smul_eq (FixedPoints.mem_subring.mp hg _)]

/-- **The dot alternatization is antisymmetric for a twisted simple reflection**:
`J(e^{-αᵢ} sᵢ(f)) = -J(f)`. -/
theorem dotAlternatization_single_neg_root_mul {i : ι} (hi : i ∈ b.support)
    (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b
        (single (-P.root i) 1 * mapDomainRingEquiv ℤ (P.reflection i).toAddEquiv f) =
      -dotAlternatization P b f := by
  rw [← dotReindex_ofIdx P b hi, dotAlternatization_dotReindex, weylSign_ofIdx]
  simp

/-- **The dot alternatization changes sign under the dot action of a simple reflection**:
`J(e^{sᵢ ⬝ x}) = -J(e^x)` for the dot action `sᵢ ⬝ x = sᵢ x - αᵢ`. -/
theorem dotAlternatization_single_reflection_sub_root {i : ι} (hi : i ∈ b.support) (x : M) :
    dotAlternatization P b (single (P.reflection i x - P.root i) 1) =
      -dotAlternatization P b (single x 1) := by
  rw [← dotAlternatization_single_neg_root_mul P b hi (single x 1), mapDomainRingEquiv_single,
    single_mul_single, mul_one, neg_add_eq_sub]
  simp

/-! ### Coefficients of the dot alternatization -/

/-- **The coefficients of the dot alternatization**: `[e^ν] J(f) = ∑_w sgn(w) [e^{w ⬝ ν}] f`. -/
theorem coeff_dotAlternatization (f : AddMonoidAlgebra ℤ M) (ν : M) :
    (dotAlternatization P b f).coeff ν =
      ∑ w : P.weylGroup, (weylSign P b w : ℤ) * f.coeff (latticeDotAction P b w ν) := by
  rw [dotAlternatization_eq_sum_reindex, coeff_sum, sum_apply]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun w ↦ ?_
  have h := coeff_dotReindex P b w f (latticeDotAction P b w⁻¹ ν)
  rw [latticeDotAction_latticeDotAction_inv] at h
  rw [coeff_smul_apply, h, smul_eq_mul, Equiv.inv_apply, map_inv, Int.units_inv_eq_self]

/-- **Every weight of `J(f)` is congruent to a weight of `f` modulo the root lattice `ℤΦ`**: if
`[e^ν] J(f) ≠ 0`, then `[e^x] f ≠ 0` for some `x ∈ ν + ℤΦ`. -/
theorem exists_sub_mem_rootSpan_of_coeff_dotAlternatization_ne_zero {f : AddMonoidAlgebra ℤ M}
    {ν : M} (h : (dotAlternatization P b f).coeff ν ≠ 0) :
    ∃ x, f.coeff x ≠ 0 ∧ x - ν ∈ P.rootSpan ℤ := by
  rw [coeff_dotAlternatization] at h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨latticeDotAction P b w ν, right_ne_zero_of_mul hw, ?_⟩
  rw [latticeDotAction_def, sub_right_comm]
  exact sub_mem (weylGroup.smul_sub_mem_rootSpan w ν)
    (sum_mem fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)

/-- The coefficients of the dot alternatization transform by the sign under the dot action. -/
@[simp]
theorem coeff_dotAlternatization_latticeDotAction (f : AddMonoidAlgebra ℤ M) (w : P.weylGroup)
    (ν : M) : (dotAlternatization P b f).coeff (latticeDotAction P b w ν) =
      (weylSign P b w : ℤ) * (dotAlternatization P b f).coeff ν :=
  coeff_latticeDotAction_of_dotReindex_eq P b (fun v ↦ dotReindex_dotAlternatization P b v f) w ν

/-- `J(e^{w ⬝ x}) = sgn(w) J(e^x)`. -/
@[simp]
theorem dotAlternatization_single_latticeDotAction (w : P.weylGroup) (x : M) :
    dotAlternatization P b (single (latticeDotAction P b w x) 1) =
      (weylSign P b w : ℤ) • dotAlternatization P b (single x 1) := by
  rw [← dotAlternatization_dotReindex, twistedWeylReindex_apply, comapSMul_single,
    single_mul_single, mul_one, neg_add_eq_sub, latticeDotAction_def]

/-- **For dominant `λ` and `ν`, the coefficient of `J(e^λ)` at `ν` is `1` if `λ = ν` and `0`
otherwise.** -/
theorem coeff_dotAlternatization_single_of_mem_dominantChamber {lam ν : M}
    (hlam : lam ∈ dominantChamber P b) (hν : ν ∈ dominantChamber P b) :
    (dotAlternatization P b (single lam 1)).coeff ν = (single lam (1 : ℤ)).coeff ν := by
  rw [coeff_dotAlternatization, Fintype.sum_eq_single 1 fun w hw ↦ ?_]
  · simp
  · rw [coeff_single, Finsupp.single_eq_of_ne, mul_zero]
    rintro rfl
    exact hw (P.eq_one_of_latticeDotAction_mem_dominantChamber b hν hlam)

/-! ### The expansion over the dominant weights and the Weyl denominator identity -/

open scoped Classical in
/-- **An element alternating for the dot action is a combination of dot alternatizations of dominant
weights**: if `[e^{w ⬝ x}] f = sgn(w) [e^x] f` for all `w` and `x`, then `f = ∑_ν [e^ν] f · J(e^ν)`,
the sum over the dominant weights `ν` in the support of `f`. The version for a root system over a
ring in which `2` is invertible is `TauCeti.IsDotAlternating.eq_sum_weylNumerator`. -/
theorem eq_sum_of_forall_coeff_latticeDotAction {f : AddMonoidAlgebra ℤ M}
    (hf : ∀ (w : P.weylGroup) (x : M),
      f.coeff (latticeDotAction P b w x) = (weylSign P b w : ℤ) * f.coeff x) :
    f = ∑ ν ∈ f.coeff.support with ν ∈ dominantChamber P b,
      f.coeff ν • dotAlternatization P b (single ν 1) := by
  rw [← sub_eq_zero]
  refine P.eq_zero_of_forall_coeff_latticeDotAction b (fun w x ↦ ?_) fun ν hν ↦ ?_
  · simp only [coeff_sub, sub_apply, coeff_sum, sum_apply, coeff_smul_apply, hf,
      coeff_dotAlternatization_latticeDotAction, smul_eq_mul, mul_sub, Finset.mul_sum,
      mul_left_comm]
  · rw [coeff_sub, sub_apply, coeff_sum, sum_apply, sub_eq_zero]
    symm
    calc _ = ∑ κ ∈ f.coeff.support with κ ∈ dominantChamber P b,
          if κ = ν then f.coeff ν else 0 := by
          refine Finset.sum_congr rfl fun κ hκ ↦ ?_
          rw [coeff_smul_apply, coeff_dotAlternatization_single_of_mem_dominantChamber P b
            (Finset.mem_filter.mp hκ).2 hν, coeff_single]
          obtain rfl | h := eq_or_ne κ ν
          · simp
          · simp [h, h.symm]
      _ = _ := by
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_filter, hν, and_true, Finsupp.if_mem_support]

open scoped Classical in
/-- **The dot alternatization is a combination of those of dominant weights**:
`J(f) = ∑_ν [e^ν] J(f) · J(e^ν)`, the sum over the dominant weights `ν` in the support of
`J(f)`. -/
theorem dotAlternatization_eq_sum (f : AddMonoidAlgebra ℤ M) :
    dotAlternatization P b f =
      ∑ ν ∈ (dotAlternatization P b f).coeff.support with ν ∈ dominantChamber P b,
        (dotAlternatization P b f).coeff ν • dotAlternatization P b (single ν 1) :=
  eq_sum_of_forall_coeff_latticeDotAction P b (coeff_dotAlternatization_latticeDotAction P b f)

/-- **The Weyl denominator identity for a root datum**:

`∑_{w ∈ W} sgn(w) e^{-(ρ - w ρ)} = ∏_{α > 0} (1 - e^{-α})`,

where `ρ - w ρ = ∑_{β > 0, w⁻¹ β < 0} β`. Unlike `TauCeti.weylDenominator_eq_weylNumerator_zero`,
this needs neither `ρ` to be a weight nor the roots to span. -/
@[simp]
theorem dotAlternatization_one : dotAlternatization P b 1 = weylDenominator P b := by
  classical
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have h0 := zero_mem_dominantChamber P b
  have hcoeff {ν : M} (hν : ν ∈ dominantChamber P b) :
      (weylDenominator P b).coeff ν = Finsupp.single 0 1 ν := by
    rw [coeff_weylDenominator_of_mem_dominantChamber P b hν, one_def, coeff_single]
  rw [eq_sum_of_forall_coeff_latticeDotAction P b
      (coeff_latticeDotAction_of_dotReindex_eq P b (dotReindex_weylDenominator P b)),
    Finset.sum_eq_single_of_mem 0]
  · rw [hcoeff h0, Finsupp.single_eq_same, one_smul, one_def]
  · rw [Finset.mem_filter, Finsupp.mem_support_iff, hcoeff h0, Finsupp.single_eq_same]
    exact ⟨one_ne_zero, h0⟩
  · intro ν hν hne
    rw [hcoeff (Finset.mem_filter.mp hν).2, Finsupp.single_eq_of_ne hne, zero_smul]

variable {P b} in
/-- For Weyl-invariant `f`, `J(f) = Δ f`. -/
theorem _root_.TauCeti.IsWeylInvariant.dotAlternatization_eq_weylDenominator_mul
    {f : AddMonoidAlgebra ℤ M} (hf : IsWeylInvariant P f) :
    dotAlternatization P b f = weylDenominator P b * f := by
  rw [← dotAlternatization_one, mul_comm, ← dotAlternatization_mul_of_isWeylInvariant P b hf,
    mul_one]

/-! ### Specializations along a rational functional -/

omit [P.IsReduced] [Fintype P.weylGroup] in
/-- **The specialized Weyl denominator**: for the specialization `θ_g : e^μ ↦ v^{g(μ)}` along an
additive map `g : M →+ ℚ`, `v^{g(2ρ)/2} θ_g(Δ) = ∏_{β>0} (v^{g(β)/2} - v^{-g(β)/2})` in `ℤ[ℚ]`. -/
theorem single_mul_mapDomainRingHom_weylDenominator (g : M →+ ℚ) :
    single (g (twoWeylVector P b) / 2) 1 * mapDomainRingHom ℤ g (weylDenominator P b) =
      ∏ i ∈ posRootsFinset P b,
        (single (g (P.root i) / 2) (1 : ℤ) - single (-(g (P.root i) / 2)) 1) := by
  have hsingle : single (g (twoWeylVector P b) / 2) (1 : ℤ) =
      ∏ i ∈ posRootsFinset P b, single (g (P.root i) / 2) (1 : ℤ) := by
    rw [prod_single, Finset.prod_const_one, twoWeylVector_def, map_sum, Finset.sum_div]
  rw [hsingle, weylDenominator_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, mul_sub, mul_one,
    single_mul_single, mul_one, map_neg]
  congr 2
  ring

/-- **The specialized dot alternatization**: for the specialization `θ_g : e^μ ↦ v^{g(μ)}` along an
additive map `g : M →+ ℚ`, `v^{g(2ρ)/2} θ_g(J(e^λ)) = ∑_w sgn(w) v^{g(w(2λ + 2ρ))/2}` in `ℤ[ℚ]`. -/
theorem single_mul_mapDomainRingHom_dotAlternatization_single (g : M →+ ℚ) (lam : M) :
    single (g (twoWeylVector P b) / 2) 1 *
        mapDomainRingHom ℤ g (dotAlternatization P b (single lam 1)) =
      ∑ w : P.weylGroup, ((weylSign P b w : ℤ) •
        single (g (w • ((2 : ℤ) • lam + twoWeylVector P b)) / 2) (1 : ℤ)) := by
  rw [dotAlternatization_single, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw := congrArg g (smul_twoWeylVector_sub_twoWeylVector P b w)
  rw [map_zsmul, mapDomainRingHom_apply, mapDomain_single, mul_smul_comm, single_mul_single,
    mul_one]
  congr 2
  rw [smul_add, smul_comm w (2 : ℤ) lam]
  simp only [map_add, map_sub, map_zsmul, zsmul_eq_mul] at hw ⊢
  push_cast at hw ⊢
  linarith

/-- **The specialized Weyl denominator identity**: for every additive map `g : M →+ ℚ`, the
alternating sum `∑_w sgn(w) v^{g(w(2ρ))/2}` is `∏_{β>0} (v^{g(β)/2} - v^{-g(β)/2})` in `ℤ[ℚ]`. It
is the image of `RootPairing.dotAlternatization_one` under `e^μ ↦ v^{g(μ)}`. -/
theorem sum_weylSign_smul_single_eq_prod (g : M →+ ℚ) :
    ∑ w : P.weylGroup, ((weylSign P b w : ℤ) • single (g (w • twoWeylVector P b) / 2) (1 : ℤ)) =
      ∏ i ∈ posRootsFinset P b,
        (single (g (P.root i) / 2) (1 : ℤ) - single (-(g (P.root i) / 2)) 1) := by
  rw [← single_mul_mapDomainRingHom_weylDenominator, ← dotAlternatization_one, one_def,
    single_mul_mapDomainRingHom_dotAlternatization_single]
  simp only [smul_zero, zero_add]

end RootPairing

/-! ### Morphisms of root data -/

namespace RootPairing.Hom

open AddMonoidAlgebra TauCeti

variable {ι ι₂ M N M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂} [Finite ι] [Finite ι₂]
  {b : P.Base} {b' : Q.Base}

/-- **A morphism of root data carries the dot alternatization to the dot alternatization**, if it
sends simple roots to simple roots. -/
theorem mapDomain_dotAlternatization [P.IsReduced] [Q.IsReduced] [Fintype P.weylGroup]
    [Fintype Q.weylGroup] (f : P.Hom Q) (hb : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support)
    (g : AddMonoidAlgebra ℤ M) :
    mapDomain f.weightMap (dotAlternatization P b g) =
      dotAlternatization Q b' (mapDomain f.weightMap g) := by
  let _ := Fintype.ofFinite ι
  have hshift (w : P.weylGroup) : f.weightMap (∑ i ∈ inversionsFinset P b w⁻¹, P.root i) =
      ∑ i ∈ inversionsFinset Q b' (f.weylGroupEquiv w)⁻¹, Q.root i := by
    rw [map_sum, ← map_inv]
    refine Finset.sum_equiv f.indexEquiv (fun i ↦ ?_) fun i _ ↦ f.root_weightMap_apply P Q i
    rw [mem_inversionsFinset, mem_inversionsFinset, f.mem_inversions_weylGroupEquiv_iff hb]
  have hcomp (w : P.weylGroup) : mapDomain f.weightMap (mapDomain (w • ·) g) =
      mapDomain (f.weylGroupEquiv w • ·) (mapDomain f.weightMap g) := by
    simp only [AddMonoidAlgebra.mapDomain_mapDomain, Function.comp_def,
      f.weylGroupEquiv_smul_weightMap]
  rw [← LinearMap.toAddMonoidHom_coe, ← mapDomainRingHom_apply ℤ f.weightMap.toAddMonoidHom,
    dotAlternatization_apply, dotAlternatization_apply, map_sum,
    ← f.weylGroupEquiv.bijective.sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_zsmul, map_mul, mapDomainRingHom_apply, mapDomainRingHom_apply,
    LinearMap.toAddMonoidHom_coe, mapDomain_single, map_neg, hshift, hcomp,
    f.weylSign_weylGroupEquiv b b']

end RootPairing.Hom
