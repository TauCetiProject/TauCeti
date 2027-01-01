/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Rescale
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.FieldExtension
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Sign.Action
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Sign.SkewAlgebra

import Mathlib.Algebra.Field.NegOnePow
import TauCeti.Algebra.Ring.Hom

/-!
# The sign comparison of Lusztig's integral form

Let `C` be a colouring of the Dynkin diagram of a Cartan datum by two colours. The group `Y / 2Y`
acts on the quantized enveloping algebra `U_q` by signs. When `q` is nonzero and no `q^(dᵢ)` is a
root of unity, `signComparison` maps the algebra at `-q` to the skew group algebra `U_q ⋊ Y / 2Y`,
which contains `U_q` and sign operators `s_y` for `y ∈ Y` (`isSignAction_singleOneAlgHom`).

Let `K` and `L` be fields over `A = ℤ[v, v⁻¹]`, and let `σ : K → L` be a homomorphism with
`σ(v) = -v`. Suppose that no `v^(dᵢ)` is a root of unity in `L`; this holds when `A → L` is
injective. This file shows that the comparison along `σ` restricts to a ring homomorphism
`U_A → U_A ⋊ Y / 2Y` from the integral form in `K` to the one in `L`. It is semilinear along
`v ↦ -v` and sends
* `K_y` to `K_y s_y`;
* `Eᵢ^(n)` to `± Eᵢ^(n) s_(n dᵢ hᵢ)` and `Fᵢ^(n)` to `± Fᵢ^(n)` if `C i` is `true`;
* `Eᵢ^(n)` to `± Eᵢ^(n)` and `Fᵢ^(n)` to `± Fᵢ^(n) s_(n dᵢ hᵢ)` if `C i` is `false`;
* a toral binomial of order `m` in `K_y` to `±` itself times `s_(my)`.
The signs are explicit. For `K = L` the field of fractions of `A`, the automorphism
`laurentFractionRescale ℤ K (-1)` is such a `σ` (`laurentFractionRescale_neg_one_laurentParameter`),
and this is a comparison of `U_A` with itself.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignComparison`: the comparison map.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.mapRingHom_integralFormSignComparison`: the comparison of the
  integral forms is a restriction of `signComparison`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignComparison_quantumDividedPower_e`,
  `integralFormSignComparison_quantumDividedPower_f`, `integralFormSignComparison_k`,
  `integralFormSignComparison_toralBinomial`, `integralFormSignComparison_simpleToralBinomial`: the
  values on the generators.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormSignComparison_smul`: the comparison is semilinear
  along `v ↦ -v`; `integralFormSignComparison_algebraMap` is its value on scalars.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §33.2.
-/

public section

noncomputable section

open LaurentPolynomial SkewMonoidAlgebra

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K L : Type*} [Field K] [Field L] [Algebra ℤ[T;T⁻¹] K] [Algebra ℤ[T;T⁻¹] L]

private theorem mapRingHom_inclusion_injective :
    Function.Injective (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)) :=
  mapRingHom_injective integralFormInclusion_injective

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
  rw [mapRingHom_single, integralFormInclusion_apply, coe_intCast_smul]
  simp [smul_single]

/-- An integral multiple of an element of the integral form. -/
private theorem intCast_smul_singleOne (c : ℤ) (x : integralForm D L) :
    (c : L) • (singleOneAlgHom (k := L) (x : QuantizedEnvelopingAlgebra D (laurentParameter L)) :
        SkewMonoidAlgebra _ (SignGroup Y)) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L) (single 1 (c • x)) := by
  rw [singleOneAlgHom_apply, smul_single, mapRingHom_single, integralFormInclusion_apply,
    coe_intCast_smul]

variable (σ : K →+* L) (hσ : σ (laurentParameter K) = -laurentParameter L)
  (C : (diagramGraph D.cartan).Coloring Bool)
  (hgen : ∀ i, IsGenericQuantumParameter (laurentParameter L ^ D.symmetrizer i))

/-- The sign comparison along `σ`, with values in the skew group algebra over `L`. -/
private def skewComparison : QuantizedEnvelopingAlgebra D (laurentParameter K) →+*
    SkewMonoidAlgebra (QuantizedEnvelopingAlgebra D (laurentParameter L)) (SignGroup Y) :=
  (signComparison isSignAction_singleOneAlgHom C hgen).toRingHom.comp (mapRingHom σ hσ)

private theorem skewComparison_apply (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    skewComparison σ hσ C hgen x =
      signComparison isSignAction_singleOneAlgHom C hgen (mapRingHom σ hσ x) := (rfl)

private theorem skewComparison_e (i : ι) (n : ℕ) :
    skewComparison σ hσ C hgen (quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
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
    skewComparison σ hσ C hgen (quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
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
    skewComparison σ hσ C hgen (k D (laurentParameter K) y) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single ((.ofAdd y : Multiplicative Y) : SignGroup Y) ⟨_, k_mem_integralForm y⟩) := by
  rw [skewComparison_apply, mapRingHom_k, signComparison_k]
  simpa only [Int.cast_one, one_smul] using
    intCast_smul_mul_skewSign 1 (⟨_, k_mem_integralForm y⟩ : integralForm D L) y

private theorem skewComparison_toralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    skewComparison σ hσ C hgen (toralBinomial D (laurentParameter K) (laurentParameter K) y c m) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single ((.ofAdd (m • y) : Multiplicative Y) : SignGroup Y)
          (((m * (c + 1) : ℤ).negOnePow : ℤ) • ⟨_, toralBinomial_mem_integralForm y c m⟩)) := by
  have h := signComparison_toralBinomial isSignAction_singleOneAlgHom C hgen
    (laurentParameter L) 1 y c m
  simp only [pow_one, Nat.cast_one, one_mul] at h
  rw [skewComparison_apply, mapRingHom_toralBinomial, hσ, h, ← intCast_smul_mul_skewSign,
    Int.cast_negOnePow]

private theorem skewComparison_simpleToralBinomial (i : ι) (m : ℕ) :
    skewComparison σ hσ C hgen (simpleToralBinomial D (laurentParameter K) i m) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single ((.ofAdd (m • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
          ((-1 : ℤ) ^ (D.symmetrizer i * m) • ⟨_, simpleToralBinomial_mem_integralForm i m⟩)) := by
  rw [skewComparison_apply, mapRingHom_simpleToralBinomial, signComparison_simpleToralBinomial,
    ← intCast_smul_mul_skewSign, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem skewComparison_algebraMap (a : ℤ[T;T⁻¹]) :
    skewComparison σ hσ C hgen (algebraMap ℤ[T;T⁻¹] _ a) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (single 1 (algebraMap ℤ[T;T⁻¹] _ (LaurentPolynomial.rescale ℤ (-1) a))) := by
  have h : σ (algebraMap ℤ[T;T⁻¹] K a) =
      algebraMap ℤ[T;T⁻¹] L (LaurentPolynomial.rescale ℤ (-1) a) :=
    apply_eq_apply_rescale_neg_one_of_map_T_eq_neg (φ := σ.comp (algebraMap ℤ[T;T⁻¹] K))
      (by rwa [RingHom.comp_apply, ← laurentParameter_def, ← laurentParameter_def]) a
  rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K, skewComparison_apply, mapRingHom_algebraMap, h]
  simp [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] L (QuantizedEnvelopingAlgebra D _)]

private theorem skewComparison_mem_range
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralForm D K) :
    skewComparison σ hσ C hgen x ∈
      (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)).rangeS :=
  integralForm_induction (P := fun x => skewComparison σ hσ C hgen x ∈
      (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)).rangeS)
    (fun i m => ⟨_, (skewComparison_e σ hσ C hgen i m).symm⟩)
    (fun i m => ⟨_, (skewComparison_f σ hσ C hgen i m).symm⟩)
    (fun y => ⟨_, (skewComparison_k σ hσ C hgen y).symm⟩)
    (fun i m => ⟨_, (skewComparison_simpleToralBinomial σ hσ C hgen i m).symm⟩)
    (fun y c m => ⟨_, (skewComparison_toralBinomial σ hσ C hgen y c m).symm⟩)
    (fun a => ⟨_, (skewComparison_algebraMap σ hσ C hgen a).symm⟩)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun x y hx hy => by rw [map_mul]; exact mul_mem hx hy) hx

/-- **The sign comparison of the integral forms**, for a homomorphism `σ : K →+* L` with
`σ v = -v` and a colouring `C` of the Dynkin diagram by two colours, when no `v^(dᵢ)` is a root of
unity in `L`. Its values are in the skew group algebra of the sign action of `Y / 2Y` on the
integral form. -/
def integralFormSignComparison :
    integralForm D K →+* SkewMonoidAlgebra (integralForm D L) (SignGroup Y) :=
  ((skewComparison σ hσ C hgen).comp (integralForm D K).subtype).codRestrictOfInjective
    (SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)) mapRingHom_inclusion_injective
    fun x => by
      rw [RingHom.comp_apply, Subsemiring.subtype_apply]
      exact RingHom.mem_rangeS.1 (skewComparison_mem_range σ hσ C hgen x.property)

/-- The comparison of the integral forms is the restriction of the comparison `signComparison` over
the field `L`, along `σ`. -/
@[simp]
theorem mapRingHom_integralFormSignComparison (x : integralForm D K) :
    SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L)
        (integralFormSignComparison σ hσ C hgen x) =
      signComparison isSignAction_singleOneAlgHom C hgen
        (mapRingHom σ hσ (x : QuantizedEnvelopingAlgebra D (laurentParameter K))) := by
  rw [integralFormSignComparison, RingHom.codRestrictOfInjective_comp_apply]
  simp [skewComparison_apply]

private theorem integralFormSignComparison_eq {x : integralForm D K}
    {y : SkewMonoidAlgebra (integralForm D L) (SignGroup Y)}
    (h : skewComparison σ hσ C hgen (x : QuantizedEnvelopingAlgebra D _) =
      SkewMonoidAlgebra.mapRingHom (integralFormInclusion D L) y) :
    integralFormSignComparison σ hσ C hgen x = y :=
  mapRingHom_inclusion_injective <| by
    rw [mapRingHom_integralFormSignComparison, ← skewComparison_apply, h]

/-- The image of `Eᵢ^(n)` under the comparison of the integral forms. -/
@[simp]
theorem integralFormSignComparison_quantumDividedPower_e (i : ι) (n : ℕ) :
    integralFormSignComparison σ hσ C hgen ⟨_, quantumDividedPower_e_mem_integralForm i n⟩ =
      if C i then single ((.ofAdd (n • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
          ((-1 : ℤ) ^ (D.symmetrizer i * n.choose 2) •
            ⟨_, quantumDividedPower_e_mem_integralForm i n⟩)
        else single 1 ((-1 : ℤ) ^ (D.symmetrizer i * (n.choose 2 + n)) •
            ⟨_, quantumDividedPower_e_mem_integralForm i n⟩) :=
  integralFormSignComparison_eq σ hσ C hgen (skewComparison_e σ hσ C hgen i n)

/-- The image of `Fᵢ^(n)` under the comparison of the integral forms. -/
@[simp]
theorem integralFormSignComparison_quantumDividedPower_f (i : ι) (n : ℕ) :
    integralFormSignComparison σ hσ C hgen ⟨_, quantumDividedPower_f_mem_integralForm i n⟩ =
      if C i then single 1 ((-1 : ℤ) ^ (D.symmetrizer i * (n.choose 2 + n)) •
            ⟨_, quantumDividedPower_f_mem_integralForm i n⟩)
        else single ((.ofAdd (n • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
          ((-1 : ℤ) ^ (D.symmetrizer i * n.choose 2) •
            ⟨_, quantumDividedPower_f_mem_integralForm i n⟩) :=
  integralFormSignComparison_eq σ hσ C hgen (skewComparison_f σ hσ C hgen i n)

/-- The image of `K_y` under the comparison of the integral forms is `K_y s_y`. -/
@[simp]
theorem integralFormSignComparison_k (y : Y) :
    integralFormSignComparison σ hσ C hgen ⟨_, k_mem_integralForm y⟩ =
      single ((.ofAdd y : Multiplicative Y) : SignGroup Y) ⟨_, k_mem_integralForm y⟩ :=
  integralFormSignComparison_eq σ hσ C hgen (skewComparison_k σ hσ C hgen y)

/-- The image of `[K_y; c choose m]` under the comparison of the integral forms. -/
@[simp]
theorem integralFormSignComparison_toralBinomial (y : Y) (c : ℤ) (m : ℕ) :
    integralFormSignComparison σ hσ C hgen ⟨_, toralBinomial_mem_integralForm y c m⟩ =
      single ((.ofAdd (m • y) : Multiplicative Y) : SignGroup Y)
        (((m * (c + 1) : ℤ).negOnePow : ℤ) • ⟨_, toralBinomial_mem_integralForm y c m⟩) :=
  integralFormSignComparison_eq σ hσ C hgen (skewComparison_toralBinomial σ hσ C hgen y c m)

/-- The image of `[Kᵢ; 0 choose m]` under the comparison of the integral forms. -/
@[simp]
theorem integralFormSignComparison_simpleToralBinomial (i : ι) (m : ℕ) :
    integralFormSignComparison σ hσ C hgen ⟨_, simpleToralBinomial_mem_integralForm i m⟩ =
      single ((.ofAdd (m • D.simpleTorus i) : Multiplicative Y) : SignGroup Y)
        ((-1 : ℤ) ^ (D.symmetrizer i * m) • ⟨_, simpleToralBinomial_mem_integralForm i m⟩) :=
  integralFormSignComparison_eq σ hσ C hgen (skewComparison_simpleToralBinomial σ hσ C hgen i m)

/-- On scalars, the comparison of the integral forms is the substitution `v ↦ -v`. -/
@[simp]
theorem integralFormSignComparison_algebraMap (a : ℤ[T;T⁻¹]) :
    integralFormSignComparison σ hσ C hgen (algebraMap ℤ[T;T⁻¹] _ a) =
      single 1 (algebraMap ℤ[T;T⁻¹] _ (LaurentPolynomial.rescale ℤ (-1) a)) :=
  integralFormSignComparison_eq σ hσ C hgen (skewComparison_algebraMap σ hσ C hgen a)

/-- The comparison of the integral forms is semilinear along `v ↦ -v`. -/
@[simp high] -- Before `map_smul`, whose instance search does not terminate in time here.
theorem integralFormSignComparison_smul (a : ℤ[T;T⁻¹]) (x : integralForm D K) :
    integralFormSignComparison σ hσ C hgen (a • x) =
      LaurentPolynomial.rescale ℤ (-1) a • integralFormSignComparison σ hσ C hgen x := by
  rw [Algebra.smul_def, map_mul, integralFormSignComparison_algebraMap,
    ← singleOneAlgHom_apply (k := ℤ[T;T⁻¹]), AlgHom.commutes, ← Algebra.smul_def]

end TauCeti.QuantizedEnvelopingAlgebra
