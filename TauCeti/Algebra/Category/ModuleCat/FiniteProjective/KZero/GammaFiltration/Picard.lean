/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Determinant
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.GammaFiltration.Basic
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.RingTheory.LambdaRing.Binomial
import TauCeti.RingTheory.LambdaRing.Gamma.FirstQuotient

/-!
# The first graded quotient of the γ-filtration of projective `K₀`

Let `R` be a commutative ring and `Fⁿ` the γ-filtration of `K₀(R)` for the exterior pre-λ structure
and the rank augmentation. Its first step `F¹` is reduced `K₀`, the kernel of the rank. This file
computes the second step and the first graded quotient: a class lies in `F²` if and only if its rank
and its determinant are both trivial, and the determinant induces an isomorphism

```text
gr¹ = F¹ / F² ≃ Pic R,      with inverse  L ↦ [L] - 1.
```

This holds for every commutative ring; `Spec R` need not be connected, nor `R` Noetherian.

* The determinant vanishes on `F²`. For `x` of rank zero, `det (λᵏ x) = (-1)ᵏ⁺¹ det x` for `k ≥ 1`.
  Since `γᵏ x` is a combination of the `λʲ x`, `1 ≤ j ≤ k`, with binomial coefficients, its
  determinant is an alternating sum that vanishes for `k ≥ 2`. The determinant also vanishes on
  products of two classes of rank zero (`TauCeti.FiniteProjectiveModules.det_mul`).
* Conversely, every class `x` of rank zero is congruent to `[det x] - 1` modulo `F²`. It suffices
  to take `x = [P] - p` with `P` of constant rank `p ≥ 1`. Then `det P = ⋀ᵖ P` has class
  `λᵖ (x + p)`, which is congruent to `1 + x`.

## Main definitions

* `TauCeti.FiniteProjectiveModules.quotientGammaFiltrationTwoEquivPic`: the isomorphism
  `F¹ / F² ≃+ Pic R` induced by the determinant.

## Main results

* `TauCeti.FiniteProjectiveModules.det_lambda_of_mem_reducedK0`: `det (λᵏ x) = (-1)ᵏ⁺¹ det x` for
  `x` of rank zero and `k ≥ 1`.
* `TauCeti.FiniteProjectiveModules.sub_of_det_sub_one_mem_gammaFiltration_two`:
  `x ≡ [det x] - 1` modulo `F²` for `x` of rank zero.
* `TauCeti.FiniteProjectiveModules.mem_gammaFiltration_two_iff`: `F²` is the simultaneous kernel of
  the rank and the determinant.
* `TauCeti.FiniteProjectiveModules.quotientGammaFiltrationTwoEquivPic_extend`: naturality of
  `gr¹ ≃ Pic R` under extension of scalars.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Proposition 2.6
  (the determinant) and §4 (the γ-filtration).
-/

public section

open CategoryTheory MonoidalCategory Module CommRing

universe u

namespace TauCeti.FiniteProjectiveModules

variable {R : Type u} [CommRing R]

/-! ### The λ-operations -/

/-- On reduced `K₀`, the map `x ↦ det (λᵏ x)` is additive for `k ≥ 1`. -/
private theorem det_lambda_add {k : ℕ} (hk : k ≠ 0)
    {x y : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory} (hx : x ∈ reducedK0 R)
    (hy : y ∈ reducedK0 R) : det R ((exteriorLambda R).lambda k (x + y)) =
      det R ((exteriorLambda R).lambda k x) + det R ((exteriorLambda R).lambda k y) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  have hI := isLambdaIdeal_reducedK0 R
  rw [PreLambdaStructure.lambda_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ', map_add, map_add, map_sum,
    Finset.sum_eq_zero fun i hi ↦ ?_]
  · simp [add_comm]
  · rw [Finset.mem_range] at hi
    exact det_mul_of_mem_reducedK0 (hI.lambda_mem i.succ_ne_zero hx)
      (hI.lambda_mem (by omega) hy)

/-- The determinant of `λᵏ ([P] - p)` for `P` of constant rank `p ≥ 1`. It is found by recursion on
`k`, comparing the determinant of `⋀ᵏ P` with the expansion of `λᵏ (([P] - p) + p)`. -/
private theorem det_lambda_sub_natCast {P : (finiteProjectiveModules R).FullSubcategory} {p : ℕ}
    (hp : p ≠ 0) (hP : rank R (SplitK0.of.{u} P) = p) {k : ℕ} (hk : k ≠ 0) :
    det R ((exteriorLambda R).lambda k (SplitK0.of.{u} P - p)) =
      (-1 : ℤ) ^ (k + 1) • det R (SplitK0.of.{u} P - p) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  set y := SplitK0.of.{u} P - (p : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)
  have hdet : det R (SplitK0.of.{u} P) = det R y := by simp [y, -det_of]
  -- the determinant of `λⁿ⁺¹ (y + p)`, computed from `⋀ⁿ⁺¹ P` and from the operations on `y`
  have h : ((p - 1).choose n : ℤ) • det R y = ∑ i ∈ Finset.range (n + 1),
      (p.choose (n + 1 - (i + 1)) : ℤ) • det R ((exteriorLambda R).lambda (i + 1) y) := by
    have h1 : det R ((exteriorLambda R).lambda (n + 1) (SplitK0.of.{u} P)) =
        (p - 1).choose n • det R (SplitK0.of.{u} P) := by
      rw [exteriorLambda_lambda_of, det_of, det_of]
      exact congrArg Additive.ofMul (mk_projectiveDeterminant_exteriorPower
        ((rank_of_eq_natCast_iff P p).1 hP) n.succ_pos)
    rw [natCast_zsmul, ← hdet, ← h1, ← sub_add_cancel (SplitK0.of.{u} P) (p : SplitK0 _),
      PreLambdaStructure.lambda_add_natCast_of_isLine_one (isLine_exteriorLambda_one R),
      map_add, det_natCast, zero_add, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ← nsmul_eq_mul, map_nsmul, natCast_zsmul]
  have hZ := Int.sum_range_neg_one_pow_mul_choose_sub hp hk
  rw [Nat.add_sub_cancel] at hZ
  rw [← hZ, Finset.sum_smul, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_congr rfl fun i hi ↦ ?_] at h
  · simpa [pow_add] using (add_left_cancel h).symm
  · rw [ih (i + 1) (by simpa using hi) i.succ_ne_zero, smul_smul]
    congr 1; ring

/-- **The determinant of the λ-operations on reduced `K₀`**: `det (λᵏ x) = (-1)ᵏ⁺¹ det x` for `x`
of rank zero and `k ≥ 1`. -/
theorem det_lambda_of_mem_reducedK0 {x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory}
    (hx : x ∈ reducedK0 R) {k : ℕ} (hk : k ≠ 0) :
    det R ((exteriorLambda R).lambda k x) = (-1 : ℤ) ^ (k + 1) • det R x := by
  have hcl := fun y ↦ (SetLike.ext_iff.1 (reducedK0_toAddSubgroup_eq_closure R) y).symm
  rw [← Submodule.mem_toAddSubgroup, ← hcl] at hx
  induction hx using AddSubgroup.closure_induction with
  | zero => simp [(exteriorLambda R).lambda_apply_zero_of_ne_zero hk]
  | add x y hx hy ihx ihy =>
    rw [det_lambda_add hk ((hcl _).1 hx) ((hcl _).1 hy), ihx, ihy, map_add, smul_add]
  | neg x hx ih =>
    have h := det_lambda_add hk ((hcl _).1 hx) (neg_mem ((hcl _).1 hx))
    rw [add_neg_cancel, (exteriorLambda R).lambda_apply_zero_of_ne_zero hk, map_zero, ih] at h
    rw [map_neg, smul_neg, eq_neg_iff_add_eq_zero, add_comm, ← h]
  | mem x hx =>
    obtain ⟨p, P, hp, hP, rfl⟩ := hx
    exact det_lambda_sub_natCast hp hP hk

/-- The determinant of the γ-operations on reduced `K₀` vanishes in degrees `k ≥ 2`. -/
private theorem det_gamma_lambda_of_mem_reducedK0
    {x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory} (hx : x ∈ reducedK0 R) {k : ℕ}
    (hk : 2 ≤ k) : det R ((exteriorLambda R).gamma.lambda k x) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have halt := Int.alternating_sum_range_choose_of_ne (n := n + 1) n.succ_ne_zero
  rw [show 2 + n = n + 1 + 1 by ring, PreLambdaStructure.gamma_lambda_succ, map_sum,
    ← zero_smul ℤ (det R x), ← halt, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← nsmul_eq_mul, map_nsmul, det_lambda_of_mem_reducedK0 hx j.succ_ne_zero, ← natCast_zsmul,
    smul_smul, Nat.succ_eq_add_one]
  congr 1
  ring

variable (R) in
/-- The ideal of classes of rank zero and trivial determinant. -/
private noncomputable def kerRankDet :
    Ideal (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) where
  carrier := {x | x ∈ reducedK0 R ∧ det R x = 0}
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  add_mem' := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨add_mem h₁ h₃, by rw [map_add, h₂, h₄, add_zero]⟩
  smul_mem' a x := fun ⟨h₁, h₂⟩ ↦ ⟨Ideal.mul_mem_left _ a h₁, by
    rw [smul_eq_mul, det_mul, h₂, mem_reducedK0_iff.1 h₁, smul_zero, zero_smul, add_zero]⟩

variable (R) in
/-- `F²` consists of classes of rank zero and trivial determinant. -/
private theorem gammaFiltration_two_le :
    (exteriorLambda R).gammaFiltration (reducedK0 R) 2 ≤ kerRankDet R := by
  have hI := isLambdaIdeal_reducedK0 R
  have hmem {p : ℕ × SplitK0.{u} (finiteProjectiveModules R).FullSubcategory}
      (hp : 1 ≤ p.1 ∧ p.2 ∈ reducedK0 R) :
      (exteriorLambda R).gamma.lambda p.1 p.2 ∈ reducedK0 R :=
    hI.gamma_lambda_mem (Nat.one_le_iff_ne_zero.1 hp.1) hp.2
  refine PreLambdaStructure.gammaFiltration_le_iff.2 fun l hl hn ↦ ?_
  match l with
  | [] => simp at hn
  | [p] =>
    have hp := hl p (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ⟨hmem hp, det_gamma_lambda_of_mem_reducedK0 hp.2 (by simpa using hn)⟩
  | p :: q :: l =>
    have hp := hmem (hl p (by simp))
    have hq := hmem (hl q (by simp))
    simp only [List.map_cons, List.prod_cons]
    exact ⟨Ideal.mul_mem_right _ _ hp, det_mul_of_mem_reducedK0 hp (Ideal.mul_mem_right _ _ hq)⟩

/-- The class `[L] - 1` of a Picard class `L` has rank zero. -/
theorem of_pic_sub_one_mem_reducedK0 (L : Pic R) :
    SplitK0.of.{u} (of R L) - 1 ∈ reducedK0 R := by
  rw [mem_reducedK0_iff, map_sub, map_one, sub_eq_zero]
  ext p
  rw [rank_of]
  simpa using Module.Invertible.rankAtStalk_eq_one (R := R) (M := L) p

/-- The class `[L] - 1` of a Picard class `L` lies in `F¹`. -/
theorem of_pic_sub_one_mem_gammaFiltration_one (L : Pic R) :
    SplitK0.of.{u} (of R L) - 1 ∈ (exteriorLambda R).gammaFiltration (reducedK0 R) 1 :=
  PreLambdaStructure.le_gammaFiltration_one (of_pic_sub_one_mem_reducedK0 L)

/-- `L ↦ [L] - 1` is additive modulo `F²`, because
`[LM] - 1 = ([L] - 1) + ([M] - 1) + ([L] - 1) ([M] - 1)`. -/
private theorem of_pic_mul_sub_one_sub_mem (L M : Pic R) :
    SplitK0.of.{u} (of R (L * M : Pic R)) - 1 -
        ((SplitK0.of.{u} (of R L) - 1) + (SplitK0.of.{u} (of R M) - 1)) ∈
      (exteriorLambda R).gammaFiltration (reducedK0 R) 2 := by
  rw [splitK0_of_pic_mul]
  convert PreLambdaStructure.pow_le_gammaFiltration (Λ := exteriorLambda R) 2
    (pow_two (reducedK0 R) ▸ Ideal.mul_mem_mul (of_pic_sub_one_mem_reducedK0 L)
      (of_pic_sub_one_mem_reducedK0 M)) using 1
  ring

variable (R) in
/-- `L ↦ [L] - 1` as a homomorphism from the Picard group to `K₀(R)` modulo `F²`. -/
private noncomputable def picToQuotient :
    Additive (Pic R) →+ SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ⧸
      (exteriorLambda R).gammaFiltration (reducedK0 R) 2 where
  toFun L := Ideal.Quotient.mk _ (SplitK0.of.{u} (of R L.toMul) - 1)
  map_zero' := by rw [toMul_zero, splitK0_of_pic_one, sub_self, map_zero]
  map_add' L M := by
    rw [← map_add, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact of_pic_mul_sub_one_sub_mem L.toMul M.toMul

/-- **Reduced classes modulo `F²` are line bundles**: a class `x` of rank zero is congruent to
`[det x] - 1` modulo `F²`. -/
theorem sub_of_det_sub_one_mem_gammaFiltration_two
    {x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory} (hx : x ∈ reducedK0 R) :
    x - (SplitK0.of.{u} (of R (det R x).toMul) - 1) ∈
      (exteriorLambda R).gammaFiltration (reducedK0 R) 2 := by
  suffices h : (reducedK0 R).toAddSubgroup ≤ AddMonoidHom.eqLocus
      (Ideal.Quotient.mk ((exteriorLambda R).gammaFiltration (reducedK0 R) 2)).toAddMonoidHom
      ((picToQuotient R).comp (det R)) from
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 (h hx)
  rw [reducedK0_toAddSubgroup_eq_closure, AddSubgroup.closure_le]
  rintro _ ⟨p, P, hp, hP, rfl⟩
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 ?_
  have hy : SplitK0.of.{u} P - p ∈ reducedK0 R := by simp [hP, -rank_of]
  -- the determinant line of `P` is `⋀ᵖ P`, of class `λᵖ [P]`, and `λᵖ (y + p) ≡ 1 + y`
  have hdet : SplitK0.of.{u} (of R (det R (SplitK0.of.{u} P - p)).toMul) =
      (exteriorLambda R).lambda p (SplitK0.of.{u} P) := by
    rw [exteriorLambda_lambda_of, map_sub, det_natCast, sub_zero, det_of, toMul_ofMul]
    refine SplitK0.of_congr (ObjectProperty.isoMk _ (LinearEquiv.toModuleIso ?_))
    exact (Pic.mk.linearEquiv R _).trans
      (LinearEquiv.ofEq _ _ (projectiveDeterminant_constantRank
        ((rank_of_eq_natCast_iff P p).1 hP)))
  have h := (exteriorLambda R).lambda_add_natCast_sub_mem_gammaFiltration_two
    (isLine_exteriorLambda_one R) hy hp hp
  rw [sub_add_cancel, ← hdet, Nat.choose_self, Nat.choose_self, Nat.cast_one, one_mul] at h
  convert neg_mem h using 1
  ring

/-- **The second step of the γ-filtration of projective `K₀`** consists of the classes of rank zero
and trivial determinant. -/
theorem mem_gammaFiltration_two_iff
    {x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory} :
    x ∈ (exteriorLambda R).gammaFiltration (reducedK0 R) 2 ↔ rank R x = 0 ∧ det R x = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := gammaFiltration_two_le R h
    exact ⟨mem_reducedK0_iff.1 h₁, h₂⟩
  · have h := sub_of_det_sub_one_mem_gammaFiltration_two (mem_reducedK0_iff.2 h₁)
    rwa [h₂, toMul_zero, splitK0_of_pic_one, sub_self, sub_zero] at h

/-- The class `[L] - 1` lies in `F²` only for the trivial Picard class. -/
theorem of_pic_sub_one_mem_gammaFiltration_two_iff {L : Pic R} :
    SplitK0.of.{u} (of R L) - 1 ∈ (exteriorLambda R).gammaFiltration (reducedK0 R) 2 ↔ L = 1 := by
  rw [mem_gammaFiltration_two_iff, ← mem_reducedK0_iff,
    and_iff_right (of_pic_sub_one_mem_reducedK0 L), map_sub, det_of_pic, det_one, sub_zero,
    ofMul_eq_zero]

/-- Two elements of `F¹` have the same class in `F¹ / F²` when their difference lies in `F²`. -/
private theorem mk_eq_mk_iff_sub_mem {x y : (exteriorLambda R).gammaFiltration (reducedK0 R) 1} :
    (Submodule.Quotient.mk x : ↥((exteriorLambda R).gammaFiltration (reducedK0 R) 1) ⧸
      ((exteriorLambda R).gammaFiltration (reducedK0 R) 2).submoduleOf
        ((exteriorLambda R).gammaFiltration (reducedK0 R) 1)) = Submodule.Quotient.mk y ↔
      (x - y : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) ∈
        (exteriorLambda R).gammaFiltration (reducedK0 R) 2 := by
  rw [Submodule.Quotient.eq, Submodule.mem_submoduleOf, Submodule.coe_sub]

variable (R) in
/-- `L ↦ [L] - 1` as a homomorphism from the Picard group to the first γ-graded quotient. -/
private noncomputable def picToGammaQuotient :
    Additive (Pic R) →+ ↥((exteriorLambda R).gammaFiltration (reducedK0 R) 1) ⧸
      ((exteriorLambda R).gammaFiltration (reducedK0 R) 2).submoduleOf
        ((exteriorLambda R).gammaFiltration (reducedK0 R) 1) :=
  .mk' (fun L ↦ Submodule.Quotient.mk
    ⟨SplitK0.of.{u} (of R L.toMul) - 1, of_pic_sub_one_mem_gammaFiltration_one L.toMul⟩)
    fun L M ↦ by
      rw [← Submodule.Quotient.mk_add, mk_eq_mk_iff_sub_mem]
      exact of_pic_mul_sub_one_sub_mem L.toMul M.toMul

private theorem picToGammaQuotient_apply (L : Additive (Pic R)) :
    picToGammaQuotient R L = Submodule.Quotient.mk
      ⟨SplitK0.of.{u} (of R L.toMul) - 1, of_pic_sub_one_mem_gammaFiltration_one L.toMul⟩ :=
  rfl

private theorem picToGammaQuotient_det (x : (exteriorLambda R).gammaFiltration (reducedK0 R) 1) :
    picToGammaQuotient R (det R x) = Submodule.Quotient.mk x := by
  rw [picToGammaQuotient_apply, eq_comm, mk_eq_mk_iff_sub_mem]
  exact sub_of_det_sub_one_mem_gammaFiltration_two ((gammaFiltration_reducedK0_one R).le x.property)

private theorem bijective_picToGammaQuotient : Function.Bijective (picToGammaQuotient R) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun L hL ↦ ?_, fun x ↦ ?_⟩
  · rw [picToGammaQuotient_apply, ← Submodule.Quotient.mk_zero, mk_eq_mk_iff_sub_mem,
      Submodule.coe_zero, sub_zero, of_pic_sub_one_mem_gammaFiltration_two_iff] at hL
    exact Additive.toMul.injective hL
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨det R x, picToGammaQuotient_det x⟩

variable (R) in
/-- **`gr¹ = Pic R`.** The determinant induces an isomorphism from the first γ-graded quotient
`F¹ / F²` of projective `K₀` to the Picard group. Its inverse sends `L` to the class of
`[L] - 1`. -/
noncomputable def quotientGammaFiltrationTwoEquivPic :
    (↥((exteriorLambda R).gammaFiltration (reducedK0 R) 1) ⧸
      ((exteriorLambda R).gammaFiltration (reducedK0 R) 2).submoduleOf
        ((exteriorLambda R).gammaFiltration (reducedK0 R) 1)) ≃+ Additive (Pic R) :=
  (AddEquiv.ofBijective (picToGammaQuotient R) bijective_picToGammaQuotient).symm

/-- The inverse of `gr¹ ≃ Pic R` sends a Picard class `L` to the class of `[L] - 1`. -/
@[simp]
theorem quotientGammaFiltrationTwoEquivPic_symm_apply (L : Additive (Pic R)) :
    (quotientGammaFiltrationTwoEquivPic R).symm L = Submodule.Quotient.mk
      ⟨SplitK0.of.{u} (of R L.toMul) - 1, of_pic_sub_one_mem_gammaFiltration_one L.toMul⟩ :=
  (rfl)

@[simp]
theorem quotientGammaFiltrationTwoEquivPic_mk
    (x : (exteriorLambda R).gammaFiltration (reducedK0 R) 1) :
    quotientGammaFiltrationTwoEquivPic R (Submodule.Quotient.mk x) = det R x := by
  rw [← AddEquiv.eq_symm_apply, quotientGammaFiltrationTwoEquivPic_symm_apply]
  exact (picToGammaQuotient_det x).symm

/-- The isomorphism `gr¹ ≃ Pic R` is natural for extension of scalars. -/
theorem quotientGammaFiltrationTwoEquivPic_extend {S : Type u} [CommRing S] (f : R →+* S)
    (x : (exteriorLambda R).gammaFiltration (reducedK0 R) 1) :
    quotientGammaFiltrationTwoEquivPic S (Submodule.Quotient.mk
        ⟨f.finiteProjectiveModulesSplitK0Extend x,
          extend_mem_gammaFiltration_reducedK0 f x.property⟩) =
      (Pic.mapRingHom f).toAdditive
        (quotientGammaFiltrationTwoEquivPic R (Submodule.Quotient.mk x)) := by
  simp [det_extend]

end TauCeti.FiniteProjectiveModules
