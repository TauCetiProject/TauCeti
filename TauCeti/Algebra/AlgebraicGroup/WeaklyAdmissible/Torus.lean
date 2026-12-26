/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Pairing
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.NewtonSlopes
import TauCeti.Algebra.Coalgebra.Comodule.Weight.PointsAction
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.LinearAlgebra.Basis.LinearMap
import TauCeti.LinearAlgebra.Contraction.FractionRing
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.WeightBasis

/-!
# Weakly admissible pairs for tori

Let `T = Spec H` be an affine group over a field `E` which splits over an extension `L / E`, with
finitely generated group `X` of characters over `L`. Let `σ` be an automorphism of `L` over `E`
which preserves a valuation `v` of `L` with values in `ℤᵐ⁰`. In the motivating case `E` is a
nonarchimedean local field, `L` is the completion of its maximal unramified extension and `σ` is the
Frobenius.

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

For the sufficiency, let `σⁿ` fix `X`. Then `L ⊗[E] V` has a basis of weight vectors on which the
iterate `Φⁿ` is diagonal. The average of the cocharacter of `b` gives the valuations of its
eigenvalues, divided by `n`. As `Φ` maps the weight space of `χ` to that of `σ χ`, the condition
says that the average over `m < n` of the weights of `Φᵐ e` for `l` is the slope of `e`, for every
member `e` of the basis. So `LinearMap.isWeaklyAdmissible_of_forall_eq_span` applies.

## Main results

* `TauCeti.MultiplicativeType.rTensor_mem_cocharacterWeightSpace`: the weights of a cocharacter over
  `K` on the weight spaces over `L`.
* `TauCeti.MultiplicativeType.isWeaklyAdmissible_of_cocharacterAverage_eq`: sufficiency, for a
  single representation.
* `TauCeti.MultiplicativeType.isWeaklyAdmissiblePair_iff_cocharacterAverage_eq`: the criterion.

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
  [Group.FG (CharacterGroup E L H)]
  {v : Valuation L ℤᵐ⁰} {σ : L ≃ₐ[E] L} {b : WithConv (H →ₐ[E] L)}
  {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}

omit [Group.FG (CharacterGroup E L H)] in
/-- The image in `K ⊗[E] V` of a vector of `L ⊗[E] V` of weight `χ`, for a character `χ` over `L`,
is a weight vector for each cocharacter `l` over `K`. Its weight is the pairing of `l` with `χ`. -/
theorem rTensor_mem_cocharacterWeightSpace {V : Type*} [AddCommGroup V] [Module E V]
    [Comodule E H V] {χ : CharacterGroup E L H} {x : L ⊗[E] V}
    (hx : x ∈ GroupLike.weightSpace (M := L ⊗[E] V) χ) :
    (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V x ∈
      l.cocharacterWeightSpace (K ⊗[E] V) (cocharacterOfBialgHom L l (.ofMul χ)) := by
  have hx' := Comodule.rTensor_mem_groupLikeWeightSpace (K := K)
    (ψ := groupLikeScalarTowerHom χ)
    (by rw [val_groupLikeScalarTowerHom, AlgHom.rTensor_toLinearMap_apply]) hx
  rw [GroupLike.mem_weightSpace] at hx'
  rw [l.mem_cocharacterWeightSpace, hx', TensorProduct.map_tmul, ← apply_groupLikeScalarTowerHom,
    LinearMap.id_apply, CoalgHom.coe_toLinearMap, BialgHom.coe_toCoalgHom]

omit [Group.FG (CharacterGroup E L H)] in
/-- The semilinear map of a point, composed from the action of the point and that of `σ`. -/
private theorem coe_semilinearEndOfPoint (V : Type*) [AddCommGroup V] [Module E V]
    [Comodule E H V] : ⇑(Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b) =
      Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ := funext fun x ↦ by
  rw [Comodule.semilinearEndOfPoint_apply, LinearMap.comp_apply, ScalarAut.semilinearMap_apply,
    ← ScalarAut.tensorProductMap_eq_smul, LinearMap.rTensor_def, AlgEquiv.toAlgHom_toLinearMap]

omit [Group.FG (CharacterGroup E L H)] in
/-- Let `τ` fix the character `χ` over `L`. Then there is a finite-dimensional representation `N` of
`T` over `E` such that `L ⊗[E] N` contains a nonzero vector of weight `χ` which is fixed by `τ`. -/
private theorem exists_mem_weightSpace_smul_eq {τ : L ≃ₐ[E] L} {χ : CharacterGroup E L H}
    (hχ : τ • χ = χ) : ∃ N : Subcomodule E H H, Module.Finite E N ∧
      ∃ y ∈ GroupLike.weightSpace (M := L ⊗[E] N) χ, y ≠ 0 ∧ τ • y = y := by
  obtain ⟨N, hN, y, hy, hyχ⟩ := Comodule.exists_finite_subcomodule_mem_groupLikeWeightSpace χ
  refine ⟨N, hN, y, hy, ?_, ?_⟩
  · rintro rfl
    exact χ.isGroupLikeElem_val.ne_zero (by rw [← hyχ, map_zero])
  · have hι : Injective N.subtype.toLinearMap := by
      rw [Subcomodule.subtype_toLinearMap]
      exact Subtype.val_injective
    refine (LinearMap.baseChange_injective_iff E N).2 hι ?_
    rw [ScalarAut.map_smul_eq_of_forall_one_tmul τ _ (ScalarAut.semilinearMap τ) (fun _ ↦ by
        rw [LinearMap.baseChange_tmul, ScalarAut.semilinearMap_apply, ScalarAut.smul_tmul,
          map_one]),
      hyχ, ScalarAut.semilinearMap_apply, ← ScalarAut.val_smul, hχ]

variable (hsplit : SplitsOver E L H) (hv : ∀ x, v (σ x) = v x) {o : Lˣ →* Multiplicative ℤ}
  (ho : ∀ u : Lˣ, (o u).toAdd = -WithZero.log (v u))
include hv ho

/-- **Sufficiency, for one representation.** Let `V` be a finite-dimensional representation of `T`.
If the cocharacters of `b` and of `l` have the same average over the powers of `σ`, the filtration
of `K ⊗[L] (L ⊗[E] V)` by the weights of `l` is weakly admissible for `b ∘ (σ ⊗ id)`. -/
theorem isWeaklyAdmissible_of_cocharacterAverage_eq
    (h : cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd =
      cocharacterAverage σ (cocharacterOfBialgHom L l))
    (V : Type*) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V] :
    (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).IsWeaklyAdmissible v
      (l.towerWeightFiltration L V) := by
  have hoσ : o.comp (Units.map (σ : L →* L)) = o := MonoidHom.ext fun u ↦
    Multiplicative.toAdd.injective <| by
      rw [MonoidHom.comp_apply, ho, ho, Units.coe_map, MonoidHom.coe_ofClass, hv]
  obtain ⟨n, hn, hσ⟩ := exists_isPeriodicPt_groupLike H σ
  -- On a basis of weight vectors fixed by `σ ^ n`, the iterate `Φ ^ n` is diagonal.
  obtain ⟨s, e, χ, he⟩ := Comodule.exists_basis_mem_groupLikeWeightSpace_smul_eq (M := V)
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr hsplit) (σ := σ ^ n)
    fun χ ↦ MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.mp (hσ χ)
  choose N hN hΦ using fun i ↦
    exists_iterate_endOfPoint_semilinearMap_eq_smul (V := V) hsplit hoσ b (χ i) n
  have hΦ' (j : s) : (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ)^[n] (e j) =
      (N j : L) • e j := by rw [hΦ j _ (he j).1, (he j).2]
  have hfun := coe_semilinearEndOfPoint (σ := σ) (b := b) V
  refine LinearMap.isWeaklyAdmissible_of_forall_eq_span (σ := ((σ : L →ₐ[E] L) : L →+* L)) hv
    (Nat.pos_of_ne_zero hn) (e := e) (d := fun j ↦ N j) (fun j ↦ (N j).ne_zero)
    (fun j ↦ by rw [hfun, hΦ']) (Nat.pos_of_ne_zero hn)
    (w := fun m j ↦ cocharacterOfBialgHom L l (.ofMul (σ ^ m • χ j))) (fun j ↦ ?_)
    fun m _ i ↦ ?_
  · -- The average is invariant, so `χ j` can be replaced by `σ χ j`.
    have hinv := dualTensorHom_rationalCocharacterRepresentation_apply σ
      (cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd) (σ • χ j)
    rw [rationalCocharacterRepresentation_cocharacterAverage, inv_smul_smul,
      dualTensorHom_cocharacterAverage_apply hn (isPeriodicPt_cocharacterAut hσ _), h,
      dualTensorHom_cocharacterAverage_apply hn (isPeriodicPt_cocharacterAut hσ _)] at hinv
    rw [← ho, hN, ← Int.cast_sum, ← hinv]
    simp only [smul_smul, ← pow_succ]
  · obtain ⟨e', he'⟩ := LinearMap.exists_basis_iterate_apply_eq_of_iterate_eq_smul e hn
      (fun j ↦ (N j).ne_zero) hΦ' m
    rw [l.towerWeightFiltration_eq_span e' fun j ↦ rTensor_mem_cocharacterWeightSpace <|
      (he' j).symm ▸ iterate_endOfPoint_semilinearMap_mem_groupLikeWeightSpace σ b (he j).1 m]
    simp only [hfun, Basis.baseChange_apply, he']

omit [Group.FG (CharacterGroup E L H)] in
/-- **Necessity, along the orbit of a character.** Let `(b, l)` be weakly admissible. Then the sum
of the cocharacter of `l` over the orbit of `χ` under `σ` is at most that of the cocharacter of
`b`. -/
private theorem sum_cocharacterOfBialgHom_le (h : IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b l)
    {p : ℕ} (hp : p ≠ 0) {χ : CharacterGroup E L H} (hχ : σ ^ p • χ = χ)
    (hinj : Set.InjOn (fun i : ℕ ↦ σ ^ i • χ) (Set.Iio p)) :
    ∑ i ∈ Finset.range p, cocharacterOfBialgHom L l (.ofMul (σ ^ i • χ)) ≤
      ∑ i ∈ Finset.range p, (cocharacterOfPoint hsplit o b).toAdd (.ofMul (σ ^ i • χ)) := by
  obtain ⟨N, hN, y, hy, hy0, hσy⟩ := exists_mem_weightSpace_smul_eq hχ
  obtain ⟨D, hD, hΦ⟩ := exists_iterate_endOfPoint_semilinearMap_eq_smul (V := N) hsplit
    (MonoidHom.ext fun u ↦ Multiplicative.toAdd.injective <| by
      rw [MonoidHom.comp_apply, ho, ho, Units.coe_map, MonoidHom.coe_ofClass, hv]) b χ p
  replace hΦ := hΦ y hy
  rw [hσy, ← coe_semilinearEndOfPoint] at hΦ
  have hmem (i : ℕ) := iterate_endOfPoint_semilinearMap_mem_groupLikeWeightSpace σ b hy i
  simp only [← coe_semilinearEndOfPoint] at hmem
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
  · rw [BialgHom.mem_towerWeightFiltration,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul]
    exact l.cocharacterWeightSpace_le_weightFiltration _ le_rfl
      (rTensor_mem_cocharacterWeightSpace (hmem i))
  · have h₁ := Finset.sum_range_succ
      (fun i ↦ (cocharacterOfPoint hsplit o b).toAdd (.ofMul (σ ^ i • χ))) p
    rw [Finset.sum_range_succ', hχ, pow_zero, one_smul] at h₁
    rw [← ho, hD, add_right_cancel h₁]

/-- **Weak admissibility for tori.** Let `T = Spec H` be an affine group over `E` which splits over
`L`, with finitely generated group of characters over `L`. Let `σ` be an automorphism of `L` over
`E` which preserves the valuation `v`, and let `o` be `v` written additively on `Lˣ`. Then `(b, l)`
is weakly admissible if and only if the cocharacters of `b` and of `l` have the same average over
the powers of `σ`. -/
theorem isWeaklyAdmissiblePair_iff_cocharacterAverage_eq :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b l ↔
      cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd =
        cocharacterAverage σ (cocharacterOfBialgHom L l) := by
  refine ⟨fun h ↦ ?_, fun h ↦ TauCeti.isWeaklyAdmissiblePair_iff.2 fun n _ ↦
    isWeaklyAdmissible_of_cocharacterAverage_eq hsplit hv ho h _⟩
  obtain ⟨n, hn, hσ⟩ := exists_isPeriodicPt_groupLike H σ
  -- A sum over a period is a multiple of the sum over the orbit.
  have hle (χ : CharacterGroup E L H) :
      ∑ i ∈ Finset.range n, cocharacterOfBialgHom L l (.ofMul (σ ^ i • χ)) ≤
        ∑ i ∈ Finset.range n, (cocharacterOfPoint hsplit o b).toAdd (.ofMul (σ ^ i • χ)) := by
    obtain ⟨k, hk⟩ := (hσ χ).minimalPeriod_dvd
    set p := minimalPeriod (MulDistribMulAction.toMulEquiv (CharacterGroup E L H) σ) χ
    have hpχ : σ ^ p • χ = χ :=
      MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.1 (isPeriodicPt_minimalPeriod _ _)
    have hsum (c : CocharacterGroup E L H) (k : ℕ) :
        ∑ i ∈ Finset.range (p * k), c (.ofMul (σ ^ i • χ)) =
          k * ∑ i ∈ Finset.range p, c (.ofMul (σ ^ i • χ)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [mul_add_one, add_comm, Finset.sum_range_add]
        simp only [add_comm p, pow_add, mul_smul, hpχ, ih]
        push_cast
        ring
    rw [hk, hsum, hsum]
    refine mul_le_mul_of_nonneg_left (sum_cocharacterOfBialgHom_le hsplit hv ho h
      (fun h0 ↦ hn (by rw [hk, h0, zero_mul])) hpχ fun i hi j hj hij ↦ ?_) (Int.natCast_nonneg k)
    refine iterate_injOn_Iio_minimalPeriod hi hj ?_
    simpa only [MulDistribMulAction.iterate_toMulEquiv_apply] using hij
  refine dualTensorHom_injective_of_isFractionRing _ _ _ (LinearMap.ext fun x ↦ ?_)
  obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective x
  rw [dualTensorHom_cocharacterAverage_apply hn (isPeriodicPt_cocharacterAut hσ _),
    dualTensorHom_cocharacterAverage_apply hn (isPeriodicPt_cocharacterAut hσ _)]
  -- The inequality for `χ⁻¹` is the reverse of that for `χ`.
  have hinv := hle χ⁻¹
  simp only [smul_inv', ofMul_inv, map_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hinv
  rw [hinv.antisymm (hle χ)]

end TauCeti.MultiplicativeType
