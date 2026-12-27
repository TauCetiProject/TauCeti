/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.ScalarAut
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.Coalgebra.Comodule.Weight.PointsAction
import TauCeti.GroupTheory.GroupAction.Period

/-!
# Slopes of representations and Newton cocharacters

Let `L` be a field over a commutative ring `k`, with an automorphism `σ`, and let `T = Spec H` be an
affine group over `k` which splits over `L`, with finitely generated group `X` of characters over
`L`. For a representation `V` of `T`, a point `b` of `T` with values in `L` makes `L ⊗[k] V` into an
isocrystal, with the `σ`-semilinear endomorphism `Φ_b = b ∘ (σ ⊗ id)`.

Let `o : Lˣ → ℤ` be a `σ`-invariant homomorphism such that, for every `n ≠ 0`, each element of its
kernel has the form `z / σⁿ z`, and let `π` in `Lˣ` satisfy `o π = 1`. Let `ν` be the Newton
cocharacter of the class of `b`, the average of the cocharacter of `b` over the powers of `σ`. This
file shows that `ν` induces the slope decomposition of `L ⊗[k] V`: there is a basis of weight
vectors `eᵢ`, of weights `χᵢ`, on which some iterate `Φ_b ^ r` with `r > 0` acts by
`eᵢ ↦ π ^ (r * ⟨ν, χᵢ⟩) • eᵢ`. So the weight space of `χ` has the slope `⟨ν, χ⟩`.

For the proof, let `w` be a weight vector of weight `χ`. Then `σʲ w` has weight `σʲ χ`, and
`Φ_b ^ i w = N • σⁱ w` for a scalar `N` such that `o N` is the sum of the `o ((σʲ χ)(b))` for
`1 ≤ j ≤ i`. If `σⁿ` fixes `X`, then `L ⊗[k] V` has a basis of weight vectors which are fixed by
`σⁿ`, so that `Φ_b ^ n` is diagonal in it. With the hypothesis on `o`, the basis can be rescaled so
that the diagonal entries are powers of `π`.

## Main definitions

* `TauCeti.MultiplicativeType.IsSlopeCocharacter V σ π b ν`: on a basis of weight vectors, the
  slopes of `Φ_b` are the pairings of the rational cocharacter `ν` with the weights.

## Main results

* `TauCeti.MultiplicativeType.IsSlopeCocharacter.of_basis`: slope cocharacters from an indexed
  basis of weight vectors.
* `TauCeti.MultiplicativeType.IsSlopeCocharacter.exists_hasNewtonSlopes`: the pairings of a slope
  cocharacter with the weights of `V` are the Newton slopes of `Φ_b`.
* `TauCeti.MultiplicativeType.exists_iterate_endOfPoint_semilinearMap_eq_smul`: the iterates of
  `Φ_b` on weight vectors.
* `TauCeti.MultiplicativeType.exists_basis_iterate_endOfPoint_semilinearMap_eq_smul`: a basis of
  weight vectors on which an iterate of `Φ_b` is diagonal, with the values of `o` on its entries.
* `TauCeti.MultiplicativeType.isSlopeCocharacter_newtonCocharacter`: the Newton cocharacter of the
  class of `b` gives the slopes of `Φ_b` on every representation.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Sections 2 and 4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, Section 4.
-/

public section

open Function WithConv
open MonoidHom (commutatorMap)
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

section Iterate

variable {k L H V : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)] [AddCommGroup V] [Module k V]
  [Comodule k H V] (hsplit : SplitsOver k L H) {σ : L ≃ₐ[k] L} {o : Lˣ →* Multiplicative ℤ}

/-- Let `o : Lˣ → ℤ` be a `σ`-invariant homomorphism. On the weight space of `χ`, the `i`-th iterate
of `b ∘ (σ ⊗ id)` is `w ↦ N • σⁱ w` for a scalar `N` such that `o N` is the sum of the values of the
cocharacter of `b` at the `σʲ χ` for `1 ≤ j ≤ i`. -/
theorem exists_iterate_endOfPoint_semilinearMap_eq_smul
    (ho : o.comp (Units.map (σ : L →* L)) = o) (b : WithConv (H →ₐ[k] L))
    (χ : CharacterGroup k L H) (i : ℕ) :
    ∃ N : Lˣ, (o N).toAdd = ∑ j ∈ Finset.range i,
        (cocharacterOfPoint hsplit o b).toAdd (.ofMul (σ ^ (j + 1) • χ)) ∧
      ∀ w : L ⊗[k] V, (letI := Comodule.baseChange (R := k) (H := H) (M := V) L
          w ∈ GroupLike.weightSpace (M := L ⊗[k] V) χ) →
        (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ)^[i] w =
          (N : L) • σ ^ i • w := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := V) L
  induction i with
  | zero =>
    refine ⟨1, by simp, fun w _ ↦ ?_⟩
    rw [iterate_zero_apply, Units.val_one, one_smul, pow_zero]
    -- `rw [one_smul]` fails here: the action on `L ⊗[k] V` is `TensorProduct.leftHasSMul`, which
    -- has to be unfolded to agree with the scalar multiplication of its `MulAction`
    exact (one_smul (L ≃ₐ[k] L) w).symm
  | succ i ih =>
    obtain ⟨N, hN, h⟩ := ih
    refine ⟨Units.map (σ : L →* L) N * splitPointsMulEquiv L hsplit b (σ ^ (i + 1) • χ), ?_,
      fun w hw ↦ ?_⟩
    · rw [map_mul, ← MonoidHom.comp_apply, ho, toAdd_mul, hN, Finset.sum_range_succ,
        toAdd_cocharacterOfPoint_apply_ofMul]
    · have hsucc : σ • σ ^ i • w = σ ^ (i + 1) • w := by
        rw [pow_succ']
        -- `exact` instead of `rw [mul_smul]` for the same reason as `one_smul` above
        exact (mul_smul σ (σ ^ i) w).symm
      have hΦ : (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ)
          ((N : L) • σ ^ i • w) = σ N • Comodule.endOfPoint V b.ofConv (σ ^ (i + 1) • w) := by
        rw [LinearMap.comp_apply, ScalarAut.semilinearMap_apply, ScalarAut.smul_smulₛₗ, map_smul,
          hsucc]
      rw [iterate_succ_apply', h w hw, hΦ, Comodule.endOfPoint_eq_smul_of_mem_weightSpace _
        (Comodule.smul_mem_groupLikeWeightSpace (σ ^ (i + 1)) hw)]
      simp only [smul_smul, Units.val_mul, val_splitPointsMulEquiv_apply, Units.coe_map,
        MonoidHom.coe_ofClass]

end Iterate

variable {k L H : Type*} [CommRing k] [Field L] [Algebra k L] [CommRing H] [HopfAlgebra k H]
  (V : Type*) [AddCommGroup V] [Module k V] [Comodule k H V]

/-- The rational cocharacter `ν` over `L` is a **slope cocharacter** of the point `b` on the
representation `V`, with respect to `π`: the scalar extension `L ⊗[k] V` has a basis of weight
vectors `eᵢ`, of weights `χᵢ`, on which some iterate `Φ ^ r`, with `r > 0`, of the `σ`-semilinear
map `Φ = b ∘ (σ ⊗ id)` acts by `Φ ^ r eᵢ = π ^ aᵢ • eᵢ` with `aᵢ = r * ⟨ν, χᵢ⟩`. So the weight
vector `eᵢ` has the slope `⟨ν, χᵢ⟩`. -/
def IsSlopeCocharacter (σ : L ≃ₐ[k] L) (π : L) (b : WithConv (H →ₐ[k] L))
    (ν : RationalCocharacterGroup k L H) : Prop :=
  letI := Comodule.baseChange (R := k) (H := H) (M := V) L
  ∃ (s : Set (L ⊗[k] V)) (e : Module.Basis s L (L ⊗[k] V)) (χ : s → CharacterGroup k L H)
    (r : ℕ) (a : s → ℤ), 0 < r ∧ (∀ i, e i ∈ GroupLike.weightSpace (M := L ⊗[k] V) (χ i)) ∧
    (∀ i, (a i : ℚ) = r * dualTensorHom ℤ _ ℚ ν (.ofMul (χ i))) ∧
    ∀ i, (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ)^[r] (e i) = π ^ a i • e i

/-- The defining property of a slope cocharacter. -/
theorem isSlopeCocharacter_iff {σ : L ≃ₐ[k] L} {π : L} {b : WithConv (H →ₐ[k] L)}
    {ν : RationalCocharacterGroup k L H} :
    IsSlopeCocharacter V σ π b ν ↔
      letI := Comodule.baseChange (R := k) (H := H) (M := V) L
      ∃ (s : Set (L ⊗[k] V)) (e : Module.Basis s L (L ⊗[k] V)) (χ : s → CharacterGroup k L H)
        (r : ℕ) (a : s → ℤ), 0 < r ∧ (∀ i, e i ∈ GroupLike.weightSpace (M := L ⊗[k] V) (χ i)) ∧
        (∀ i, (a i : ℚ) = r * dualTensorHom ℤ _ ℚ ν (.ofMul (χ i))) ∧
        ∀ i, (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ)^[r] (e i) =
          π ^ a i • e i :=
  Iff.rfl

variable {V} in
/-- **Slope cocharacters from an indexed basis.** To show that `ν` is a slope cocharacter, one can
use a basis of weight vectors indexed by any type. -/
theorem IsSlopeCocharacter.of_basis {σ : L ≃ₐ[k] L} {π : L} {b : WithConv (H →ₐ[k] L)}
    {ν : RationalCocharacterGroup k L H} {ι : Type*} (e : Module.Basis ι L (L ⊗[k] V))
    (χ : ι → CharacterGroup k L H) {r : ℕ} (hr : 0 < r) (a : ι → ℤ)
    (he : letI := Comodule.baseChange (R := k) (H := H) (M := V) L
      ∀ i, e i ∈ GroupLike.weightSpace (M := L ⊗[k] V) (χ i))
    (ha : ∀ i, (a i : ℚ) = r * dualTensorHom ℤ _ ℚ ν (.ofMul (χ i)))
    (hΦ : ∀ i, (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ)^[r] (e i) =
      π ^ a i • e i) :
    IsSlopeCocharacter V σ π b ν := by
  let j (x : Set.range e) : ι := x.property.choose
  have hj (x : Set.range e) : e.reindexRange x = e (j x) := by
    rw [e.reindexRange_apply, x.property.choose_spec]
  refine (isSlopeCocharacter_iff V).mpr ⟨_, e.reindexRange, χ ∘ j, r, a ∘ j, hr, fun x ↦ ?_,
    fun x ↦ ha (j x), fun x ↦ ?_⟩
  · rw [hj]
    exact he (j x)
  · rw [hj]
    exact hΦ (j x)

variable {V} in
/-- The pairings of a slope cocharacter with the weights of a representation are the Newton slopes
of `b ∘ (σ ⊗ id)`. -/
theorem IsSlopeCocharacter.exists_hasNewtonSlopes {σ : L ≃ₐ[k] L} {π : L}
    {b : WithConv (H →ₐ[k] L)} {ν : RationalCocharacterGroup k L H}
    (h : IsSlopeCocharacter V σ π b ν) :
    letI := Comodule.baseChange (R := k) (H := H) (M := V) L
  ∃ (s : Set (L ⊗[k] V)) (e : Module.Basis s L (L ⊗[k] V)) (χ : s → CharacterGroup k L H),
    (∀ i, e i ∈ GroupLike.weightSpace (M := L ⊗[k] V) (χ i)) ∧
    (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ).HasNewtonSlopes π
      fun i ↦ dualTensorHom ℤ _ ℚ ν (.ofMul (χ i)) := by
  obtain ⟨s, e, χ, r, a, hr, he, ha, hΦ⟩ := (isSlopeCocharacter_iff V).mp h
  exact ⟨s, e, χ, he, LinearMap.hasNewtonSlopes_iff.mpr ⟨e, r, a, hr, ha, hΦ⟩⟩

variable {V} (hsplit : SplitsOver k L H) {σ : L ≃ₐ[k] L} {o : Lˣ →* Multiplicative ℤ}

/-- Let `Spec H` split over `L`, let `σⁿ` fix all characters over `L`, and let `o : Lˣ → ℤ` be a
`σ`-invariant homomorphism. Then `L ⊗[k] V` has a basis of weight vectors `eᵢ` which are fixed by
`σⁿ`. On the weight space of the weight `χᵢ` of `eᵢ`, the `n`-th iterate of `b ∘ (σ ⊗ id)` is
`w ↦ Nᵢ • σⁿ w` for a scalar `Nᵢ`, and `o Nᵢ` is `n` times the pairing of the average of the
cocharacter of `b` with `χᵢ`. If the group of characters is finitely generated, there is such an
`n ≠ 0` by `exists_isPeriodicPt_groupLike`. -/
theorem exists_basis_iterate_endOfPoint_semilinearMap_eq_smul {n : ℕ}
    (hσ : ∀ χ : CharacterGroup k L H,
      IsPeriodicPt (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ) n χ)
    (ho : o.comp (Units.map (σ : L →* L)) = o) (b : WithConv (H →ₐ[k] L)) :
    letI := Comodule.baseChange (R := k) (H := H) (M := V) L
    ∃ (s : Set (L ⊗[k] V)) (e : Module.Basis s L (L ⊗[k] V)) (χ : s → CharacterGroup k L H)
      (N : s → Lˣ), ∀ i,
        (e i ∈ GroupLike.weightSpace (M := L ⊗[k] V) (χ i) ∧ σ ^ n • e i = e i) ∧
        ((o (N i)).toAdd : ℚ) = n * dualTensorHom ℤ _ ℚ
          (cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd) (.ofMul (χ i)) ∧
        ∀ w ∈ GroupLike.weightSpace (M := L ⊗[k] V) (χ i),
          (Comodule.endOfPoint V b.ofConv ∘ₛₗ ScalarAut.semilinearMap σ)^[n] w =
            (N i : L) • σ ^ n • w := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := V) L
  obtain ⟨s, e, χ, he⟩ := Comodule.exists_basis_mem_groupLikeWeightSpace_smul_eq (M := V)
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mpr hsplit) (σ := σ ^ n)
    fun χ ↦ MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.mp (hσ χ)
  choose N hN h using fun i ↦
    exists_iterate_endOfPoint_semilinearMap_eq_smul (V := V) hsplit ho b (χ i) n
  refine ⟨s, e, χ, N, fun i ↦ ⟨he i, ?_, h i⟩⟩
  obtain rfl | hn := eq_or_ne n 0
  · simp [hN]
  rw [← dualTensorHom_cocharacterAverage_smul, dualTensorHom_cocharacterAverage_apply hn
    (isPeriodicPt_cocharacterAut hσ _), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn), hN]
  simp only [pow_succ, mul_smul]

/-- **The Newton cocharacter gives the slopes of all representations.** Let `T = Spec H` be an
affine group over `k` which splits over `L`, with finitely generated group of characters over `L`.
Let `o : Lˣ → ℤ` be a `σ`-invariant homomorphism such that, for every `n ≠ 0`, each element of its
kernel has the form `z / σⁿ z`, and let `o π = 1`. Then the Newton cocharacter of the class of a
point `b` of `T` with values in `L` is a slope cocharacter of `b` on every representation of `T`. -/
theorem isSlopeCocharacter_newtonCocharacter [Group.FG (CharacterGroup k L H)]
    (ho : o.comp (Units.map (σ : L →* L)) = o)
    (hlang : ∀ n ≠ 0, (o.ker : Set Lˣ) ⊆ Set.range (commutatorMap (Units.map (σ : L →* L))^[n]))
    {π : Lˣ} (hπ : o π = .ofAdd 1) (b : WithConv (H →ₐ[k] L)) :
    IsSlopeCocharacter V σ (π : L) b (newtonCocharacter hsplit ho (.mk _ b)) := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := V) L
  obtain ⟨n, hn, hσ⟩ := exists_isPeriodicPt_groupLike H σ
  obtain ⟨s, e, χ, N, hN⟩ :=
    exists_basis_iterate_endOfPoint_semilinearMap_eq_smul (V := V) hsplit hσ ho b
  let a (i : s) : ℤ := (o (N i)).toAdd
  -- rescale `e i` by `z i`, where `N i / π ^ a i = z i / σⁿ (z i)`
  have hker (i : s) : N i / π ^ a i ∈ o.ker := by
    rw [MonoidHom.mem_ker, map_div, map_zpow, hπ, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd,
      div_self']
  choose z hz using fun i ↦ hlang n hn (hker i)
  have hw (i : s) : e.unitsSMul z i ∈ GroupLike.weightSpace (M := L ⊗[k] V) (χ i) := by
    rw [Module.Basis.unitsSMul_apply]
    exact Submodule.smul_mem _ _ (hN i).1.1
  refine .of_basis (e.unitsSMul z) χ (Nat.pos_of_ne_zero hn) a hw (fun i ↦ ?_) fun i ↦ ?_
  · rw [newtonCocharacter_mk]
    exact (hN i).2.1
  · rw [(hN i).2.2 _ (hw i), Module.Basis.unitsSMul_apply, Units.smul_def, ScalarAut.smul_smulₛₗ,
      (hN i).1.2, smul_smul, smul_smul]
    have hzi : N i * (Units.map (σ : L →* L))^[n] (z i) = π ^ a i * z i := by
      have := hz i
      rw [MonoidHom.commutatorMap_apply, div_eq_div_iff_mul_eq_mul] at this
      rw [← this, mul_comm]
    have hval : (((Units.map (σ : L →* L))^[n] (z i) : Lˣ) : L) = (σ ^ n) (z i) := by
      rw [(Semiconj.iterate_right (Units.coe_map (σ : L →* L)) n).eq, MonoidHom.coe_ofClass,
        AlgEquiv.coe_pow]
    rw [← hval, ← Units.val_mul, hzi, Units.val_mul, Units.val_zpow_eq_zpow_val]

end TauCeti.MultiplicativeType
