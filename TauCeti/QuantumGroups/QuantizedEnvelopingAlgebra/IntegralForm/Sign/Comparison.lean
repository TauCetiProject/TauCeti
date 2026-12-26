/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Rescale
public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.FieldExtension
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Sign.Action
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.SignComparison

import Mathlib.Algebra.Field.NegOnePow

/-!
# The sign comparison of Lusztig's integral form

Let `C` be a colouring of the Dynkin diagram of a Cartan datum by two colours. The group `Y / 2Y`
acts on the quantized enveloping algebra by signs, and the skew group algebra `U_q ⋊ Y / 2Y`
contains `U_q` together with elements `s_y`, the classes of the `y ∈ Y`. These are sign operators
for the inclusion of `U_q` (`isSignAction_singleOneAlgHom`), so that `signComparison` maps the
algebra at `-q` to `U_q ⋊ Y / 2Y`.

Let `K` and `L` be fields over `A = ℤ[v, v⁻¹]`, with `A → L` injective, and let `σ : K → L` be a
homomorphism with `σ(v) = -v`. This file shows that the comparison along `σ` restricts to a ring
homomorphism `U_A → U_A ⋊ Y / 2Y` from the integral form in `K` to the one in `L`. It is semilinear
along `v ↦ -v` and sends
* `K_y` to `K_y s_y`;
* `Eᵢ^(n)` to `± Eᵢ^(n) s_(n dᵢ hᵢ)` and `Fᵢ^(n)` to `± Fᵢ^(n)` if `C i` is `true`;
* `Eᵢ^(n)` to `± Eᵢ^(n)` and `Fᵢ^(n)` to `± Fᵢ^(n) s_(n dᵢ hᵢ)` if `C i` is `false`;
* a toral binomial of order `m` in `K_y` to `±` itself times `s_(my)`.
The signs are explicit. For `K = L` the field of fractions of `A`, the homomorphism `σ` is
`laurentFractionRescale K (-1)`, and this is a comparison of `U_A` with itself.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignComparison`: the comparison map.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isSignAction_singleOneAlgHom`: the elements of `Y / 2Y` are
  sign operators in the skew group algebra.
* `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom_integralFormSignComparison`: the comparison of the
  integral forms is a restriction of `signComparison`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignComparison_quantumDividedPower_e`,
  `integralFormSignComparison_quantumDividedPower_f`, `integralFormSignComparison_k`,
  `integralFormSignComparison_toralBinomial`, `integralFormSignComparison_simpleToralBinomial`: the
  values on the generators.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignComparison_algebraMap`: semilinearity.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §33.2.
-/

public section

noncomputable section

open LaurentPolynomial SkewMonoidAlgebra

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

/-! ### Sign operators in the skew group algebra -/

section Skew

variable {K : Type*} [Field K] {q : K}

variable (D q) in
/-- The elements `s_y` of the skew group algebra `U_q ⋊ Y / 2Y`. -/
def skewSign :
    Multiplicative Y →* SkewMonoidAlgebra (QuantizedEnvelopingAlgebra D q) (SignGroup Y) :=
  (SkewMonoidAlgebra.of _ _).comp (QuotientGroup.mk' _)

theorem skewSign_apply (y : Multiplicative Y) :
    skewSign D q y = single (y : SignGroup Y) 1 := by
  rw [skewSign, MonoidHom.comp_apply, QuotientGroup.mk'_apply, of_apply]

private theorem skewSign_mul_single (y : Multiplicative Y) (x : QuantizedEnvelopingAlgebra D q) :
    skewSign D q y * single 1 x = single 1 (signAut D q y x) * skewSign D q y := by
  simp only [skewSign_apply, single_mul_single, signGroup_smul_def, one_mul, mul_one, map_one]

/-- The elements of `Y / 2Y` in the skew group algebra `U_q ⋊ Y / 2Y` are sign operators for the
inclusion of `U_q`. -/
theorem isSignAction_singleOneAlgHom :
    IsSignAction (singleOneAlgHom : QuantizedEnvelopingAlgebra D q →ₐ[K]
      SkewMonoidAlgebra (QuantizedEnvelopingAlgebra D q) (SignGroup Y)) (skewSign D q) where
  mul_self y := by
    rw [skewSign_apply, single_mul_single, signGroup_mul_self, smul_one, mul_one, one_def]
  signCommutes_e := signCommutes_iff.2 fun i y => by
    rw [singleOneAlgHom_apply, skewSign_mul_single, signAut_mk_e, toAdd_ofAdd, ← smul_single,
      smul_mul_assoc]
  signCommutes_f := signCommutes_iff.2 fun i y => by
    rw [singleOneAlgHom_apply, skewSign_mul_single, signAut_mk_f, toAdd_ofAdd, ← smul_single,
      smul_mul_assoc]
  commute_k y z := by
    rw [Commute, SemiconjBy, singleOneAlgHom_apply, skewSign_mul_single, signAut_k]

end Skew

/-! ### The comparison of the integral forms -/

variable {K L : Type*} [Field K] [Field L] [Algebra ℤ[T;T⁻¹] K] [Algebra ℤ[T;T⁻¹] L]

variable (D L) in
/-- The inclusion of the integral form, as a ring homomorphism equivariant for the sign actions. -/
def integralFormInclusion :
    integralForm D L →+*[SignGroup Y] QuantizedEnvelopingAlgebra D (laurentParameter L) where
  __ := (integralForm D L).subtype
  map_smul' := coe_signGroup_smul

@[simp]
theorem integralFormInclusion_apply (x : integralForm D L) : integralFormInclusion D L x = x :=
  (rfl)

private theorem mapRingHom_inclusion_injective :
    Function.Injective (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)) :=
  mapRingHom_injective Subtype.val_injective

variable (D L) in
/-- The skew group algebra over the integral form is its image in the one over `L`. -/
private def skewRangeEquiv : SkewMonoidAlgebra (integralForm D L) (SignGroup Y) ≃+*
    (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)).rangeS :=
  RingEquiv.ofBijective (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)).rangeSRestrict
    ⟨fun _ _ h => mapRingHom_inclusion_injective (congrArg Subtype.val h),
      RingHom.rangeSRestrict_surjective _⟩

private theorem coe_skewRangeEquiv (x : SkewMonoidAlgebra (integralForm D L) (SignGroup Y)) :
    (skewRangeEquiv D L x : SkewMonoidAlgebra (QuantizedEnvelopingAlgebra D _) (SignGroup Y)) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L) x :=
  -- `RingEquiv.ofBijective f _` has the values of `f`
  RingHom.coe_rangeSRestrict _ x

private theorem coe_intCast_smul (c : ℤ) (x : integralForm D L) :
    ((c • x : integralForm D L) : QuantizedEnvelopingAlgebra D (laurentParameter L)) =
      (c : L) • (x : QuantizedEnvelopingAlgebra D (laurentParameter L)) := by
  rw [Int.cast_smul_eq_zsmul, AddSubgroupClass.coe_zsmul]

/-- An integral multiple of `x s_y`, for `x` in the integral form. -/
private theorem intCast_smul_mul_skewSign (c : ℤ) (x : integralForm D L) (y : Y) :
    (c : L) • (singleOneAlgHom (k := L) (x : QuantizedEnvelopingAlgebra D (laurentParameter L)) *
        skewSign D (laurentParameter L) (.ofAdd y)) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single ((.ofAdd y : Multiplicative Y) : SignGroup Y) (c • x)) := by
  rw [singleOneAlgHom_apply, skewSign_apply, single_mul_single, one_mul, smul_one, mul_one,
    smul_single, mapRingHom_single, integralFormInclusion_apply, coe_intCast_smul]

/-- An integral multiple of an element of the integral form. -/
private theorem intCast_smul_singleOne (c : ℤ) (x : integralForm D L) :
    (c : L) • (singleOneAlgHom (k := L) (x : QuantizedEnvelopingAlgebra D (laurentParameter L)) :
        SkewMonoidAlgebra _ (SignGroup Y)) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L) (single 1 (c • x)) := by
  rw [singleOneAlgHom_apply, smul_single, mapRingHom_single, integralFormInclusion_apply,
    coe_intCast_smul]

variable [FaithfulSMul ℤ[T;T⁻¹] L] (σ : K →+* L)
  (hσ : σ (laurentParameter K) = -laurentParameter L) (C : (diagramGraph D.cartan).Coloring Bool)

/-- The sign comparison along `σ`, with values in the skew group algebra over `L`. -/
private def skewComparison : QuantizedEnvelopingAlgebra D (laurentParameter K) →+*
    SkewMonoidAlgebra (QuantizedEnvelopingAlgebra D (laurentParameter L)) (SignGroup Y) :=
  (signComparison isSignAction_singleOneAlgHom C fun i =>
    (isGenericQuantumParameter_laurentParameter L).pow (D.symmetrizer_pos i)).toRingHom.comp
    (mapRingHom σ hσ)

private theorem skewComparison_apply (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    skewComparison σ hσ C x = signComparison isSignAction_singleOneAlgHom C (fun i =>
      (isGenericQuantumParameter_laurentParameter L).pow (D.symmetrizer_pos i))
        (mapRingHom σ hσ x) := (rfl)

private theorem skewComparison_e (i : ι) (n : ℕ) :
    skewComparison σ hσ C (quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
      (e D (laurentParameter K) i) n) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (if C i then single ((.ofAdd (n • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
          ((-1 : ℤ) ^ (D.symmetrizer i * n.choose 2) •
            ⟨_, quantumDividedPower_e_mem_integralForm i n⟩)
        else single 1 ((-1 : ℤ) ^ (D.symmetrizer i * (n.choose 2 + n)) •
            ⟨_, quantumDividedPower_e_mem_integralForm i n⟩)) := by
  rw [skewComparison_apply, mapRingHom_quantumDividedPower, map_pow, hσ, mapRingHom_e,
    signComparison_quantumDividedPower_e]
  split_ifs
  · rw [← intCast_smul_mul_skewSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · rw [← intCast_smul_singleOne, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem skewComparison_f (i : ι) (n : ℕ) :
    skewComparison σ hσ C (quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
      (f D (laurentParameter K) i) n) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (if C i then single 1 ((-1 : ℤ) ^ (D.symmetrizer i * (n.choose 2 + n)) •
            ⟨_, quantumDividedPower_f_mem_integralForm i n⟩)
        else single ((.ofAdd (n • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
          ((-1 : ℤ) ^ (D.symmetrizer i * n.choose 2) •
            ⟨_, quantumDividedPower_f_mem_integralForm i n⟩)) := by
  rw [skewComparison_apply, mapRingHom_quantumDividedPower, map_pow, hσ, mapRingHom_f,
    signComparison_quantumDividedPower_f]
  split_ifs
  · rw [← intCast_smul_singleOne, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · rw [← intCast_smul_mul_skewSign, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem skewComparison_k (y : Y) :
    skewComparison σ hσ C (k D (laurentParameter K) y) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single ((.ofAdd y : Multiplicative Y) : SignGroup Y) ⟨_, k_mem_integralForm y⟩) := by
  rw [skewComparison_apply, mapRingHom_k, signComparison_k]
  simpa only [Int.cast_one, one_smul] using
    intCast_smul_mul_skewSign 1 (⟨_, k_mem_integralForm y⟩ : integralForm D L) y

private theorem skewComparison_toralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    skewComparison σ hσ C (toralBinomial D (laurentParameter K) (laurentParameter K) y c m) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single ((.ofAdd (m • y) : Multiplicative Y) : SignGroup Y)
          (((m * (c + 1) : ℤ).negOnePow : ℤ) • ⟨_, toralBinomial_mem_integralForm y c m⟩)) := by
  have h := signComparison_toralBinomial isSignAction_singleOneAlgHom C (fun i =>
    (isGenericQuantumParameter_laurentParameter L).pow (D.symmetrizer_pos i))
      (laurentParameter L) 1 y c m
  simp only [pow_one, Nat.cast_one, one_mul] at h
  rw [skewComparison_apply, mapRingHom_toralBinomial, hσ, h, ← intCast_smul_mul_skewSign,
    Int.cast_negOnePow]

private theorem skewComparison_simpleToralBinomial (i : ι) (m : ℕ) :
    skewComparison σ hσ C (simpleToralBinomial D (laurentParameter K) i m) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single ((.ofAdd (m • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
          ((-1 : ℤ) ^ (D.symmetrizer i * m) • ⟨_, simpleToralBinomial_mem_integralForm i m⟩)) := by
  rw [skewComparison_apply, mapRingHom_simpleToralBinomial, signComparison_simpleToralBinomial,
    ← intCast_smul_mul_skewSign, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem skewComparison_algebraMap (a : ℤ[T;T⁻¹]) :
    skewComparison σ hσ C (algebraMap ℤ[T;T⁻¹] _ a) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single 1 (algebraMap ℤ[T;T⁻¹] _ (LaurentPolynomial.rescale ℤ (-1) a))) := by
  have h : σ (algebraMap ℤ[T;T⁻¹] K a) =
      algebraMap ℤ[T;T⁻¹] L (LaurentPolynomial.rescale ℤ (-1) a) :=
    apply_eq_apply_rescale_neg_one_of_map_T_eq_neg (φ := σ.comp (algebraMap ℤ[T;T⁻¹] K))
      (by rwa [RingHom.comp_apply, ← laurentParameter_def, ← laurentParameter_def]) a
  rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K, skewComparison_apply, mapRingHom_algebraMap, h,
    AlgHom.commutes, mapRingHom_single, integralFormInclusion_apply, Subalgebra.coe_algebraMap,
    IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] L (QuantizedEnvelopingAlgebra D _), coe_algebraMap,
    Function.comp_apply]

private theorem skewComparison_mem_range
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    skewComparison σ hσ C x ∈
      (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)).rangeS :=
  integralForm_induction (P := fun x => skewComparison σ hσ C x ∈
      (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)).rangeS)
    (fun i m => ⟨_, (skewComparison_e σ hσ C i m).symm⟩)
    (fun i m => ⟨_, (skewComparison_f σ hσ C i m).symm⟩)
    (fun y => ⟨_, (skewComparison_k σ hσ C y).symm⟩)
    (fun i m => ⟨_, (skewComparison_simpleToralBinomial σ hσ C i m).symm⟩)
    (fun y c m => ⟨_, (skewComparison_toralBinomial σ hσ C y c m).symm⟩)
    (fun a => ⟨_, (skewComparison_algebraMap σ hσ C a).symm⟩)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun x y hx hy => by rw [map_mul]; exact mul_mem hx hy) hx

/-- **The sign comparison of the integral forms**, for a homomorphism `σ : K →+* L` with
`σ v = -v` and a colouring `C` of the Dynkin diagram by two colours. Its values are in the skew
group algebra of the sign action of `Y / 2Y` on the integral form. -/
def integralFormSignComparison :
    integralForm D K →+* SkewMonoidAlgebra (integralForm D L) (SignGroup Y) :=
  (skewRangeEquiv D L).symm.toRingHom.comp
    (((skewComparison σ hσ C).comp (integralForm D K).subtype).codRestrict _
      fun x => skewComparison_mem_range σ hσ C x.property)

/-- The comparison of the integral forms is the restriction of the comparison `signComparison` over
the field `L`, along `σ`. -/
theorem mapRingHom_integralFormSignComparison (x : integralForm D K) :
    SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L) (integralFormSignComparison σ hσ C x) =
      signComparison isSignAction_singleOneAlgHom C (fun i =>
        (isGenericQuantumParameter_laurentParameter L).pow (D.symmetrizer_pos i))
          (mapRingHom σ hσ (x : QuantizedEnvelopingAlgebra D (laurentParameter K))) := by
  rw [← coe_skewRangeEquiv, integralFormSignComparison, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply,
    RingHom.codRestrict_apply, RingHom.comp_apply, Subsemiring.subtype_apply, skewComparison_apply]

private theorem integralFormSignComparison_eq {x : integralForm D K}
    {y : SkewMonoidAlgebra (integralForm D L) (SignGroup Y)}
    (h : skewComparison σ hσ C (x : QuantizedEnvelopingAlgebra D _) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L) y) :
    integralFormSignComparison σ hσ C x = y :=
  mapRingHom_inclusion_injective <| by
    rw [mapRingHom_integralFormSignComparison, ← skewComparison_apply, h]

/-- The image of `Eᵢ^(n)` under the comparison of the integral forms. -/
theorem integralFormSignComparison_quantumDividedPower_e (i : ι) (n : ℕ) :
    integralFormSignComparison σ hσ C ⟨_, quantumDividedPower_e_mem_integralForm i n⟩ =
      if C i then single ((.ofAdd (n • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
          ((-1 : ℤ) ^ (D.symmetrizer i * n.choose 2) •
            ⟨_, quantumDividedPower_e_mem_integralForm i n⟩)
        else single 1 ((-1 : ℤ) ^ (D.symmetrizer i * (n.choose 2 + n)) •
            ⟨_, quantumDividedPower_e_mem_integralForm i n⟩) :=
  integralFormSignComparison_eq σ hσ C (skewComparison_e σ hσ C i n)

/-- The image of `Fᵢ^(n)` under the comparison of the integral forms. -/
theorem integralFormSignComparison_quantumDividedPower_f (i : ι) (n : ℕ) :
    integralFormSignComparison σ hσ C ⟨_, quantumDividedPower_f_mem_integralForm i n⟩ =
      if C i then single 1 ((-1 : ℤ) ^ (D.symmetrizer i * (n.choose 2 + n)) •
            ⟨_, quantumDividedPower_f_mem_integralForm i n⟩)
        else single ((.ofAdd (n • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
          ((-1 : ℤ) ^ (D.symmetrizer i * n.choose 2) •
            ⟨_, quantumDividedPower_f_mem_integralForm i n⟩) :=
  integralFormSignComparison_eq σ hσ C (skewComparison_f σ hσ C i n)

/-- The image of `K_y` under the comparison of the integral forms is `K_y s_y`. -/
@[simp]
theorem integralFormSignComparison_k (y : Y) :
    integralFormSignComparison σ hσ C ⟨_, k_mem_integralForm y⟩ =
      single ((.ofAdd y : Multiplicative Y) : SignGroup Y) ⟨_, k_mem_integralForm y⟩ :=
  integralFormSignComparison_eq σ hσ C (skewComparison_k σ hσ C y)

/-- The image of `[K_y; c choose m]` under the comparison of the integral forms. -/
theorem integralFormSignComparison_toralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    integralFormSignComparison σ hσ C ⟨_, toralBinomial_mem_integralForm y c m⟩ =
      single ((.ofAdd (m • y) : Multiplicative Y) : SignGroup Y)
        (((m * (c + 1) : ℤ).negOnePow : ℤ) • ⟨_, toralBinomial_mem_integralForm y c m⟩) :=
  integralFormSignComparison_eq σ hσ C (skewComparison_toralBinomial σ hσ C y c m)

/-- The image of `[Kᵢ; 0 choose m]` under the comparison of the integral forms. -/
theorem integralFormSignComparison_simpleToralBinomial (i : ι) (m : ℕ) :
    integralFormSignComparison σ hσ C ⟨_, simpleToralBinomial_mem_integralForm i m⟩ =
      single ((.ofAdd (m • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
        ((-1 : ℤ) ^ (D.symmetrizer i * m) • ⟨_, simpleToralBinomial_mem_integralForm i m⟩) :=
  integralFormSignComparison_eq σ hσ C (skewComparison_simpleToralBinomial σ hσ C i m)

/-- The comparison of the integral forms is semilinear along `v ↦ -v`. -/
@[simp]
theorem integralFormSignComparison_algebraMap (a : ℤ[T;T⁻¹]) :
    integralFormSignComparison σ hσ C (algebraMap ℤ[T;T⁻¹] _ a) =
      single 1 (algebraMap ℤ[T;T⁻¹] _ (LaurentPolynomial.rescale ℤ (-1) a)) :=
  integralFormSignComparison_eq σ hσ C (skewComparison_algebraMap σ hσ C a)

/-- The hypothesis on `σ` holds for `T ↦ -T` on a field of fractions of `ℤ[T;T⁻¹]`. -/
theorem laurentFractionRescale_neg_one_laurentParameter (K : Type*) [Field K]
    [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K] :
    (laurentFractionRescale K (-1 : ℤˣ) : K →+* K) (laurentParameter K) = -laurentParameter K := by
  rw [laurentParameter_def, RingHom.coe_coe, laurentFractionRescale_algebraMap,
    rescale_neg_one_T, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul, map_neg]

end TauCeti.QuantizedEnvelopingAlgebra
