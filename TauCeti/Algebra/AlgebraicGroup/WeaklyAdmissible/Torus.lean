/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Pairing
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.NewtonSlopes
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.Coalgebra.Comodule.Weight.PointsAction
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.LinearAlgebra.Basis.LinearMap
import TauCeti.LinearAlgebra.Contraction.FractionRing
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.WeightBasis

/-!
# Weakly admissible pairs for tori

Let `T = Spec H` be an affine group over a field `E` which splits over an extension `L / E`, and let
`X` be its group of characters over `L`. Let `σ` be an automorphism of `L` over `E` which preserves
a valuation `v` of `L` with values in `ℤᵐ⁰`, such that some power `σⁿ` with `n ≠ 0` fixes `X`. This
is the case if `X` is finitely generated
(`TauCeti.MultiplicativeType.exists_isPeriodicPt_groupLike`), so for all tori. In the motivating
case `E` is a nonarchimedean local field, `L` is the completion of its maximal unramified extension
and `σ` is the Frobenius.

A point `b ∈ T(L)` has the cocharacter `χ ↦ v(χ(b))`, with `v` written additively, and a cocharacter
`l` of `T` over an extension `K / L` has the pairings `χ ↦ ⟨χ, l⟩`. Both are elements of
`Hom(X, ℤ)`. This file proves that the pair `(b, l)` is weakly admissible if and only if they have
the same average over the powers of `σ`
(`TauCeti.MultiplicativeType.isWeaklyAdmissiblePair_iff_cocharacterAverage_eq`). As `T` is
commutative, the flag variety of `l` is a point. So this decides whether its weakly admissible locus
is empty.

For the necessity of the condition, let `χ` be a character over `L`. It is the weight of a vector
`y` of `L ⊗[E] V` for some `V`, and `y` can be chosen fixed by the powers of `σ` that fix `χ`. Let
`Φ` be the semilinear map attached to `b`. The iterates of `y` under `Φ` have the weights `σⁱ χ`,
and they span a `Φ`-stable subspace. The inequality of Hodge and Newton numbers for this subspace
compares the sums of the two cocharacters over the orbit of `χ`. The inequality for `χ⁻¹` is the
opposite one, so the sums are equal. The fixed field of `σ` need not be `E`, so characters over `E`
do not suffice here.

For the sufficiency, note that `L ⊗[E] V` has a basis of weight vectors on which the iterate `Φⁿ` is
diagonal. The average of the cocharacter of `b` gives the valuations of its eigenvalues, divided by
`n`. As `Φ` maps the weight space of `χ` to that of `σ χ`, the condition says that the average over
`m < n` of the weights of `Φᵐ e` for `l` is the slope of `e`, for every member `e` of the basis. So
`LinearMap.isWeaklyAdmissible_of_forall_eq_span` applies.

## Main results

* `TauCeti.MultiplicativeType.isWeaklyAdmissible_of_cocharacterAverage_eq`: sufficiency, for a
  single representation.
* `TauCeti.MultiplicativeType.isWeaklyAdmissiblePair_iff_cocharacterAverage_eq`: the criterion.
* `TauCeti.MultiplicativeType.isWeaklyAdmissiblePair_of_smul_eq_inv`: if `σ` acts on the characters
  by inversion, every pair is weakly admissible.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 2.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open Function Module WithConv
open scoped TensorProduct WithZero

attribute [local instance] TauCeti.Comodule.baseChange

namespace TauCeti.MultiplicativeType

variable {E L K H : Type*} [Field E] [Field L] [Algebra E L] [Field K]
  [Algebra E K] [Algebra L K] [IsScalarTower E L K] [CommRing H] [HopfAlgebra E H]
  {v : Valuation L ℤᵐ⁰} {σ : L ≃ₐ[E] L} {b : WithConv (H →ₐ[E] L)}
  {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}

variable (hsplit : SplitsOver E L H) {n : ℕ} (hn : n ≠ 0)
  (hσ : ∀ χ : CharacterGroup E L H,
    IsPeriodicPt (MulDistribMulAction.toMulEquiv (CharacterGroup E L H) σ) n χ)
  (hv : ∀ x, v (σ x) = v x) {o : Lˣ →* Multiplicative ℤ} (ho : ∀ u : Lˣ, (o u).toAdd = v.ord u)

include hn hσ hv ho in
/-- **Sufficiency, for one representation.** Let `σ` preserve the valuation `v`, let `σⁿ` with
`n ≠ 0` fix the characters over `L`, and let `o` be `v` written additively on `Lˣ`. Let `V` be a
finite-dimensional representation of `T`. If the cocharacters of `b` and of `l` have the same
average over the powers of `σ`, the filtration of `K ⊗[L] (L ⊗[E] V)` by the weights of `l` is
weakly admissible for `b ∘ (σ ⊗ id)`. -/
theorem isWeaklyAdmissible_of_cocharacterAverage_eq
    (h : cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd =
      cocharacterAverage σ (cocharacterOfBialgHom L l))
    (V : Type*) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V] :
    (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).IsWeaklyAdmissible v
      (l.towerWeightFiltration L V) := by
  -- On a basis of weight vectors fixed by `σ ^ n`, the iterate `Φ ^ n` is diagonal.
  obtain ⟨s, e, χ, N, hN⟩ := exists_basis_iterate_endOfPoint_semilinearMap_eq_smul
    (V := V) hsplit hσ (Valuation.comp_unitsMap_eq_self ho hv) b
  have hΦ (j : s) : (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ)^[n] (e j) =
      (N j : L) • e j := by rw [(hN j).2.2 _ (hN j).1.1, (hN j).1.2]
  have hfun := Comodule.coe_semilinearEndOfPoint V σ b
  refine LinearMap.isWeaklyAdmissible_of_forall_eq_span (σ := ((σ : L →ₐ[E] L) : L →+* L)) hv
    (Nat.pos_of_ne_zero hn) (e := e) (d := fun j ↦ N j) (fun j ↦ (N j).ne_zero)
    (fun j ↦ by rw [hfun, hΦ]) (Nat.pos_of_ne_zero hn)
    (w := fun m j ↦ cocharacterOfBialgHom L l (.ofMul (σ ^ m • χ j))) (fun j ↦ ?_)
    fun m _ i ↦ ?_
  · rw [← Valuation.ord_def, ← ho, (hN j).2.1, h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn),
      dualTensorHom_cocharacterAverage_apply hn (isPeriodicPt_cocharacterAut hσ _), Int.cast_sum]
  · obtain ⟨e', he'⟩ := LinearMap.exists_basis_iterate_apply_eq_of_iterate_eq_smul e hn
      (fun j ↦ (N j).ne_zero) hΦ m
    rw [l.towerWeightFiltration_eq_span e' fun j ↦ rTensor_mem_cocharacterWeightSpace <|
      (he' j).symm ▸
        Comodule.iterate_endOfPoint_semilinearMap_mem_groupLikeWeightSpace σ b.ofConv (hN j).1.1 m]
    simp only [hfun, Basis.baseChange_apply, he']

include hv ho in
/-- **Necessity, along the orbit of a character.** Let `σ` preserve the valuation `v`, let `(b, l)`
be weakly admissible, and let `p` be the minimal period of `χ` under `σ`. Then the sum of the
cocharacter of `l` over the `σⁱ χ` with `i < p` is at most that of the cocharacter of `b`. -/
private theorem sum_cocharacterOfBialgHom_le (h : IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b l)
    (χ : CharacterGroup E L H) :
    letI p := minimalPeriod (MulDistribMulAction.toMulEquiv (CharacterGroup E L H) σ) χ
    ∑ i ∈ Finset.range p, cocharacterOfBialgHom L l (.ofMul (σ ^ i • χ)) ≤
      ∑ i ∈ Finset.range p, (cocharacterOfPoint hsplit o b).toAdd (.ofMul (σ ^ i • χ)) := by
  have hχ := MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.1
    (isPeriodicPt_minimalPeriod (MulDistribMulAction.toMulEquiv (CharacterGroup E L H) σ) χ)
  have hinj := iterate_injOn_Iio_minimalPeriod
    (f := MulDistribMulAction.toMulEquiv (CharacterGroup E L H) σ) (x := χ)
  simp only [MulDistribMulAction.iterate_toMulEquiv_apply] at hinj
  generalize minimalPeriod (MulDistribMulAction.toMulEquiv (CharacterGroup E L H) σ) χ = p
    at hχ hinj ⊢
  obtain rfl | hp := eq_or_ne p 0
  · simp
  obtain ⟨N, hN, y, hy, hy0, hσy⟩ :=
    Comodule.exists_finite_subcomodule_mem_groupLikeWeightSpace_smul_eq hχ
  obtain ⟨D, hD, hΦ⟩ := exists_iterate_endOfPoint_semilinearMap_eq_smul (V := N) hsplit
    (Valuation.comp_unitsMap_eq_self ho hv) b χ p
  replace hΦ := hΦ y hy
  rw [hσy, ← Comodule.coe_semilinearEndOfPoint] at hΦ
  have hmem (i : ℕ) :=
    Comodule.iterate_endOfPoint_semilinearMap_mem_groupLikeWeightSpace σ b.ofConv hy i
  simp only [← Comodule.coe_semilinearEndOfPoint] at hmem
  have hli : LinearIndependent L fun i : Fin p ↦
      (Comodule.semilinearEndOfPoint N (σ : L →ₐ[E] L) b)^[i] y :=
    (Comodule.iSupIndep_groupLikeWeightSpace.comp (f := fun i : Fin p ↦ σ ^ (i : ℕ) • χ)
      fun i j hij ↦ Fin.ext (hinj i.isLt j.isLt hij)).linearIndependent _ (fun i ↦ hmem i)
      fun i hi ↦ hy0 <| (Comodule.semilinearEndOfPoint_injective (σ := (σ : L →ₐ[E] L))
        σ.injective b).iterate i (hi.trans (iterate_map_zero _ _).symm)
  refine ((h.isWeaklyAdmissible hv N).sum_range_le_of_iterate_eq_smul
    (σ := ((σ : L →ₐ[E] L) : L →+* L)) hv
    (l.towerWeightFiltration_antitone L N)
    (l.eventually_towerWeightFiltration_eq_bot L N).exists hp hli hΦ
    (w := fun i ↦ cocharacterOfBialgHom L l (.ofMul (σ ^ i • χ))) fun i _ ↦ ?_).trans_eq ?_
  · rw [BialgHom.one_tmul_mem_towerWeightFiltration]
    exact l.cocharacterWeightSpace_le_weightFiltration _ le_rfl
      (rTensor_mem_cocharacterWeightSpace (hmem i))
  · have h₁ := Finset.sum_range_succ
      (fun i ↦ (cocharacterOfPoint hsplit o b).toAdd (.ofMul (σ ^ i • χ))) p
    rw [Finset.sum_range_succ', hχ, pow_zero, one_smul] at h₁
    rw [← Valuation.ord_def, ← ho, hD, add_right_cancel h₁]

include hn hσ hv ho in
/-- **Weak admissibility for tori.** Let `T = Spec H` be an affine group over `E` which splits over
`L`. Let `σ` be an automorphism of `L` over `E` which preserves the valuation `v`, let `σⁿ` with
`n ≠ 0` fix the characters over `L`, and let `o` be `v` written additively on `Lˣ`. Then `(b, l)` is
weakly admissible if and only if the cocharacters of `b` and of `l` have the same average over the
powers of `σ`. If the group of characters is finitely generated, there is such an `n` by
`exists_isPeriodicPt_groupLike`. -/
theorem isWeaklyAdmissiblePair_iff_cocharacterAverage_eq :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b l ↔
      cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd =
        cocharacterAverage σ (cocharacterOfBialgHom L l) := by
  refine ⟨fun h ↦ ?_, fun h ↦ TauCeti.isWeaklyAdmissiblePair_iff.2 fun _ _ ↦
    isWeaklyAdmissible_of_cocharacterAverage_eq hsplit hn hσ hv ho h _⟩
  -- A sum over a period is a multiple of the sum over the orbit.
  have hle (χ : CharacterGroup E L H) :
      ∑ i ∈ Finset.range n, cocharacterOfBialgHom L l (.ofMul (σ ^ i • χ)) ≤
        ∑ i ∈ Finset.range n, (cocharacterOfPoint hsplit o b).toAdd (.ofMul (σ ^ i • χ)) := by
    obtain ⟨k, hk⟩ := (hσ χ).minimalPeriod_dvd
    set p := minimalPeriod (MulDistribMulAction.toMulEquiv (CharacterGroup E L H) σ) χ
    have hpχ : σ ^ p • χ = χ :=
      MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.1 (isPeriodicPt_minimalPeriod _ _)
    have hsum (c : CocharacterGroup E L H) :
        ∑ i ∈ Finset.range (p * k), c (.ofMul (σ ^ i • χ)) =
          k • ∑ i ∈ Finset.range p, c (.ofMul (σ ^ i • χ)) := by
      simpa only [zero_add] using Finset.sum_range_mul_eq_nsmul_of_periodic
        (f := fun i ↦ c (.ofMul (σ ^ i • χ))) (fun i ↦ by simp only [pow_add, mul_smul, hpχ]) 0 k
    rw [hk, hsum, hsum]
    exact nsmul_le_nsmul_right (sum_cocharacterOfBialgHom_le hsplit hv ho h χ) k
  refine dualTensorHom_injective_of_isFractionRing _ _ _ (LinearMap.ext fun x ↦ ?_)
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  rw [dualTensorHom_cocharacterAverage_apply hn (isPeriodicPt_cocharacterAut hσ _),
    dualTensorHom_cocharacterAverage_apply hn (isPeriodicPt_cocharacterAut hσ _)]
  -- The inequality for `χ⁻¹` is the reverse of that for `χ`.
  have hinv := hle χ⁻¹
  simp only [smul_inv', ofMul_inv, map_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hinv
  rw [hinv.antisymm (hle χ)]

include hsplit hv in
/-- **Tori on which `σ` acts by inversion.** If `σ` preserves the valuation `v` and acts on the
characters by inversion, every pair `(b, l)` is weakly admissible, since all averages are `0`. -/
theorem isWeaklyAdmissiblePair_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup E L H, σ • χ = χ⁻¹) :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b l := by
  rw [isWeaklyAdmissiblePair_iff_cocharacterAverage_eq hsplit two_ne_zero
      (fun χ ↦ MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.2 <| by
        rw [pow_two, mul_smul, hinv, hinv, inv_inv]) hv
      (o := v.powChar (.ofAdd (-1))) fun u ↦ by simp [Valuation.ord_def],
    cocharacterAverage_eq_zero_of_smul_eq_inv hinv, cocharacterAverage_eq_zero_of_smul_eq_inv hinv]

end TauCeti.MultiplicativeType
