/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.LeviDecomposition
import TauCeti.MeasureTheory.Measure.Haar.Complement
import TauCeti.MeasureTheory.Measure.Haar.Prod.Iwasawa
import TauCeti.MeasureTheory.Measure.Haar.Prod.Subgroup
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# The Iwasawa integration formula over the adeles

Let `G` be an affine group of finite type over a number field `K`, for instance a connected
reductive group, let `P = N ⋊ M` be a closed subgroup with a Levi decomposition, for instance a
parabolic subgroup, and let `C` be a compact subgroup of `G(𝔸_K)` such that `G(𝔸_K) = P(𝔸_K) C`.
Let `δ_P` be the modular character of `P(𝔸_K)`. It is the modulus
`‖det(Ad(p) | Lie P)‖ = ‖det(Ad(p) | Lie N)‖`, by
`TauCeti.AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_adjointModulus` and
`TauCeti.HopfIdeal.IsLeviDecomposition.adjointModulus_map_mkQuotient_eq_modularCharacter`.
For Haar measures `dn`, `dm` and `dk` of `N(𝔸_K)`, `M(𝔸_K)` and `C`, the measure
`δ_P(m)⁻¹ dn dm dk` is a left Haar measure of `G(𝔸_K)` in the coordinates `(n, m, k) ↦ n m k`. In
other words

`∫_{G(𝔸_K)} f(x) dx = c ∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k) dn dm dk`

for a constant `c > 0`. If `G` is connected reductive, then `G(𝔸_K)` is unimodular, so the right
hand side is invariant under right translation of `f` by `G(𝔸_K)`.

The space `P(𝔸_K) \ G(𝔸_K) = (P(𝔸_K) ∩ C) \ C` has no invariant measure in general. Let `G` be
connected reductive. For `g ∈ G(𝔸_K)` write `k g = p(k) κ(k)` with `p(k) ∈ P(𝔸_K)` and `κ(k) ∈ C`.
Then the image of the measure of `C` on this space is quasi-invariant under `g` with cocycle
`δ_P(p(k))`. Equivalently, `φ ↦ ∫_C φ(k) dk` is right invariant on the continuous functions on
`G(𝔸_K)` with `φ(p x) = δ_P(p) φ(x)`. This is
`Subgroup.integral_mul_right_eq_of_modularCharacter_smul`, since `G(𝔸_K)` is unimodular by
`TauCeti.AdelicPoints.modularCharacter_adelicPoints_eq_one`.

The existence of a maximal compact subgroup `C` with `G(𝔸_K) = P(𝔸_K) C`, the Iwasawa decomposition,
is a hypothesis here. No property of `C` other than compactness is used.

## Main results

* `TauCeti.HopfIdeal.IsLeviDecomposition.isHaarMeasure_map_mul_mul`: `δ_P(m)⁻¹ dn dm dk` is a left
  Haar measure of `G(𝔸_K)`.
* `TauCeti.HopfIdeal.IsLeviDecomposition.exists_lintegral_eq_mul_lintegral_mul_mul`,
  `TauCeti.HopfIdeal.IsLeviDecomposition.exists_integral_eq_smul_integral_mul_mul`: the integration
  formula for nonnegative measurable functions and for integrable functions.
* `TauCeti.HopfIdeal.IsLeviDecomposition.lintegral_mul_mul_mul_right_eq`,
  `TauCeti.HopfIdeal.IsLeviDecomposition.integral_mul_mul_mul_right_eq`: for `G` connected reductive
  the iterated integral is invariant under right translation by `G(𝔸_K)`.
* `TauCeti.HopfIdeal.integral_modularCharacter_smul_eq`: for `G` connected reductive, the
  quasi-invariance of the measure on `(P(𝔸_K) ∩ C) \ C`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, pp. 21–23, and
  §7, p. 32.
-/

public section

open MeasureTheory NumberField TauCeti.CommHopfAlgCat TauCeti.GlobalNumberFields
open MeasureTheory.Measure (modularCharacter)
open scoped ENNReal NNReal Pointwise TauCeti.PointTopology

universe u

namespace TauCeti.HopfIdeal

variable {K : Type u} [Field K] [NumberField K]

local notation "𝔸" => CommAlgCat.of K (AdeleRing (𝓞 K) K)

variable {G : FiniteTypeCommHopfAlgCat.{u, u} K} {P N M : HopfIdeal K G}

variable {C : Subgroup (AdelicPoints (𝓞 K) K G)} [CompactSpace C]
  [MeasurableSpace (AdelicPoints (𝓞 K) K G)] [BorelSpace (AdelicPoints (𝓞 K) K G)]

namespace IsLeviDecomposition

variable (h : P.IsLeviDecomposition N M)
  (hPC : (quotientPointsSubgroup G.obj P (CommAlgCat.of K (AdeleRing (𝓞 K) K)) :
    Set (AdelicPoints (𝓞 K) K G)) * (C : Set (AdelicPoints (𝓞 K) K G)) = Set.univ)
  (ν : Measure (quotientPointsSubgroup G.obj N (CommAlgCat.of K (AdeleRing (𝓞 K) K))))
  (μ : Measure (quotientPointsSubgroup G.obj M (CommAlgCat.of K (AdeleRing (𝓞 K) K))))
  (κ : Measure C) [ν.IsHaarMeasure] [μ.IsHaarMeasure] [κ.IsHaarMeasure]
include hPC

/-- **The Haar measure of an adelic group in Iwasawa coordinates.** Let `P = N ⋊ M` be a Levi
decomposition and `C` a compact subgroup with `G(𝔸_K) = P(𝔸_K) C`. For Haar measures `dn`, `dm` and
`dk` of `N(𝔸_K)`, `M(𝔸_K)` and `C`, the measure `δ_P(m)⁻¹ dn dm dk` in the coordinates
`(n, m, k) ↦ n m k` is a left Haar measure of `G(𝔸_K)`. -/
theorem isHaarMeasure_map_mul_mul :
    (((ν.prod (μ.withDensity fun m ↦ (modularCharacter (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0∞)⁻¹)).prod κ).map
      fun x ↦ (x.1.1 * x.1.2 * x.2 : AdelicPoints (𝓞 K) K G)).IsHaarMeasure := by
  have hc := h.isLocalComplement_quotientPointsSubgroup 𝔸
  have hMN := hc.right_le.trans (h.quotientPointsSubgroup_le_normalizer 𝔸)
  simpa only [hc.conjHaarChar_inclusion_eq_div (G := AdelicPoints (𝓞 K) K G) hMN,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive h.reductive, one_apply,
    div_one] using
      hc.isHaarMeasure_map_mul_mul (G := AdelicPoints (𝓞 K) K G) hMN hPC ν μ κ

/-- **The adelic Iwasawa integration formula** for nonnegative measurable functions: if
`G(𝔸_K) = P(𝔸_K) C` with `C` compact and `P = N ⋊ M`, then
`∫_{G(𝔸_K)} f(x) dx = c ∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k) dn dm dk` for a constant
`c > 0`. -/
theorem exists_lintegral_eq_mul_lintegral_mul_mul (μG : Measure (AdelicPoints (𝓞 K) K G))
    [μG.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : AdelicPoints (𝓞 K) K G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = c * ∫⁻ k, ∫⁻ m, (modularCharacter (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0∞)⁻¹ *
          ∫⁻ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  have hc := h.isLocalComplement_quotientPointsSubgroup 𝔸
  have hMN := hc.right_le.trans (h.quotientPointsSubgroup_le_normalizer 𝔸)
  simpa only [hc.conjHaarChar_inclusion_eq_div (G := AdelicPoints (𝓞 K) K G) hMN,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive h.reductive, one_apply,
    div_one] using
      hc.exists_lintegral_eq_mul_lintegral_mul_mul (G := AdelicPoints (𝓞 K) K G) hMN hPC μG ν μ κ

/-- **The adelic Iwasawa integration formula** for integrable functions: if `G(𝔸_K) = P(𝔸_K) C` with
`C` compact and `P = N ⋊ M`, then
`∫_{G(𝔸_K)} f(x) dx = c ∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k) dn dm dk` for a constant
`c > 0`. -/
theorem exists_integral_eq_smul_integral_mul_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μG : Measure (AdelicPoints (𝓞 K) K G)) [μG.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : AdelicPoints (𝓞 K) K G → E, Integrable f μG →
      ∫ x, f x ∂μG = c • ∫ k, ∫ m, (modularCharacter (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ)⁻¹ •
          ∫ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  have hc := h.isLocalComplement_quotientPointsSubgroup 𝔸
  have hMN := hc.right_le.trans (h.quotientPointsSubgroup_le_normalizer 𝔸)
  simpa only [hc.conjHaarChar_inclusion_eq_div (G := AdelicPoints (𝓞 K) K G) hMN,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive h.reductive, one_apply,
    div_one] using
      hc.exists_integral_eq_smul_integral_mul_mul (G := AdelicPoints (𝓞 K) K G) (E := E) hMN hPC
        μG ν μ κ

/-- **Right invariance of the Iwasawa integral** of nonnegative measurable functions: for `G`
connected reductive, `∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k g) dn dm dk` does not depend on
`g ∈ G(𝔸_K)`. -/
theorem lintegral_mul_mul_mul_right_eq (hG : reductiveCommHopfAlgProperty K G)
    {f : AdelicPoints (𝓞 K) K G → ℝ≥0∞} (hf : Measurable f) (g : AdelicPoints (𝓞 K) K G) :
    ∫⁻ k, ∫⁻ m, (modularCharacter (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0∞)⁻¹ *
          ∫⁻ n, f (n * m * k * g) ∂ν ∂μ ∂κ =
      ∫⁻ k, ∫⁻ m, (modularCharacter (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0∞)⁻¹ *
          ∫⁻ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  have hc := h.isLocalComplement_quotientPointsSubgroup 𝔸
  have hMN := hc.right_le.trans (h.quotientPointsSubgroup_le_normalizer 𝔸)
  simpa only [hc.conjHaarChar_inclusion_eq_div (G := AdelicPoints (𝓞 K) K G) hMN,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive h.reductive, one_apply,
    div_one, AdelicPoints.modularCharacter_adelicPoints_eq_one hG, ENNReal.coe_one, one_mul] using
      hc.lintegral_mul_mul_mul_right_eq_modularCharacter_mul
        (G := AdelicPoints (𝓞 K) K G) hMN hPC ν μ κ hf g

/-- **Right invariance of the Iwasawa integral** of integrable functions, for instance of continuous
functions with compact support: for `G` connected reductive,
`∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k g) dn dm dk` does not depend on `g ∈ G(𝔸_K)`. -/
theorem integral_mul_mul_mul_right_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hG : reductiveCommHopfAlgProperty K G) {μG : Measure (AdelicPoints (𝓞 K) K G)}
    [μG.IsHaarMeasure] {f : AdelicPoints (𝓞 K) K G → E} (hf : Integrable f μG)
    (g : AdelicPoints (𝓞 K) K G) :
    ∫ k, ∫ m, (modularCharacter (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ)⁻¹ •
          ∫ n, f (n * m * k * g) ∂ν ∂μ ∂κ =
      ∫ k, ∫ m, (modularCharacter (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ)⁻¹ •
          ∫ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  have hc := h.isLocalComplement_quotientPointsSubgroup 𝔸
  have hMN := hc.right_le.trans (h.quotientPointsSubgroup_le_normalizer 𝔸)
  simpa only [hc.conjHaarChar_inclusion_eq_div (G := AdelicPoints (𝓞 K) K G) hMN,
    AdelicPoints.modularCharacter_quotientPointsSubgroup_eq_one_of_reductive h.reductive, one_apply,
    div_one, AdelicPoints.modularCharacter_adelicPoints_eq_one hG, NNReal.coe_one, one_smul] using
      hc.integral_mul_mul_mul_right_eq_modularCharacter_smul
        (G := AdelicPoints (𝓞 K) K G) hMN hPC ν μ κ hf g

end IsLeviDecomposition

/-! ### Integration over the compact factor -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hG : reductiveCommHopfAlgProperty K G)
  (hPC : (quotientPointsSubgroup G.obj P (CommAlgCat.of K (AdeleRing (𝓞 K) K)) :
    Set (AdelicPoints (𝓞 K) K G)) * (C : Set (AdelicPoints (𝓞 K) K G)) = Set.univ)
  (κ : Measure C) [κ.IsHaarMeasure]
include hG hPC

/-- **The quasi-invariant measure on `(P(𝔸_K) ∩ C) \ C`.** Let `G` be connected reductive, `P` a
closed subgroup and `C` a compact subgroup with `G(𝔸_K) = P(𝔸_K) C`. For `g ∈ G(𝔸_K)` write
`k g = p(k) κ(k)` with `p(k) ∈ P(𝔸_K)` and `κ(k) ∈ C`. Then
`∫_C δ_P(p(k)) F(κ(k)) dk = ∫_C F(k) dk` for every continuous function `F` on `C` which is invariant
under left translation by `P(𝔸_K) ∩ C`. -/
theorem integral_modularCharacter_smul_eq {F : C → E} (hF : Continuous F)
    (hFP : ∀ q : C, (q : AdelicPoints (𝓞 K) K G) ∈ quotientPointsSubgroup G.obj P 𝔸 →
      ∀ k, F (q * k) = F k)
    {g : AdelicPoints (𝓞 K) K G} {p : C → quotientPointsSubgroup G.obj P 𝔸} {c : C → C}
    (hg : ∀ k : C, (k : AdelicPoints (𝓞 K) K G) * g = p k * c k) :
    ∫ k, (modularCharacter (p k) : ℝ) • F (c k) ∂κ = ∫ k, F k ∂κ := by
  have h := Subgroup.integral_modularCharacter_smul_eq_modularCharacter_smul
    (G := AdelicPoints (𝓞 K) K G) (quotientPointsSubgroup G.obj P 𝔸) C hPC κ hF hFP hg
  rwa [AdelicPoints.modularCharacter_adelicPoints_eq_one hG, one_apply, NNReal.coe_one,
    one_smul] at h

end TauCeti.HopfIdeal
