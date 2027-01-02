/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ClosedSubgroup
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.Prod.Iwasawa
import TauCeti.MeasureTheory.Measure.Haar.Prod.Subgroup
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Modulus.ModularCharacter

/-!
# The Iwasawa integration formula over the adeles

Let `G` be an affine group of finite type over a number field `K`, for instance a connected
reductive group, let `P = N ⋊ M` be a closed subgroup with a Levi decomposition, for instance a
parabolic subgroup, and let `C` be a compact subgroup of `G(𝔸_K)` such that `G(𝔸_K) = P(𝔸_K) C`.
Let `δ_P(p) = ‖det(Ad(p) | Lie P)‖` be the modulus of `P`, which is also `‖det(Ad(p) | Lie N)‖`. For
Haar measures `dn`, `dm` and `dk` of `N(𝔸_K)`, `M(𝔸_K)` and `C`, the measure `δ_P(m)⁻¹ dn dm dk` is
a left Haar measure of `G(𝔸_K)` in the coordinates `(n, m, k) ↦ n m k`. In other words

`∫_{G(𝔸_K)} f(x) dx = c ∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k) dn dm dk`

for a constant `c > 0`. If `G` is connected reductive, then `G(𝔸_K)` is unimodular, so the right
hand side is invariant under right translation of `f` by `G(𝔸_K)`.

The space `P(𝔸_K) \ G(𝔸_K) = (P(𝔸_K) ∩ C) \ C` has no invariant measure in general. Let `G` be
connected reductive. For `g ∈ G(𝔸_K)` write `k g = p(k) κ(k)` with `p(k) ∈ P(𝔸_K)` and `κ(k) ∈ C`.
Then the image of the measure of `C` on this space is quasi-invariant under `g` with cocycle
`δ_P(p(k))`. Equivalently, `φ ↦ ∫_C φ(k) dk` is right invariant on the functions on `G(𝔸_K)` with
`φ(p x) = δ_P(p) φ(x)`.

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
* `TauCeti.HopfIdeal.integral_mul_right_eq_of_adjointModulus_smul`,
  `TauCeti.HopfIdeal.integral_adjointModulus_smul_eq`: for `G` connected reductive, the invariance
  of the integral over `C` on `δ_P`-equivariant functions, and the quasi-invariance of the measure
  on `(P(𝔸_K) ∩ C) \ C`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, pp. 21–23, and
  §7, p. 32.
-/

public section

open MeasureTheory NumberField TauCeti.CommHopfAlgCat TauCeti.GlobalNumberFields
open scoped ENNReal NNReal Pointwise TauCeti.PointTopology

universe u

namespace TauCeti.HopfIdeal

variable {K : Type u} [Field K] [NumberField K]

local notation "𝔸" => CommAlgCat.of K (AdeleRing (𝓞 K) K)

variable {G : FiniteTypeCommHopfAlgCat.{u, u} K} {P N M : HopfIdeal K G}

namespace IsLeviDecomposition

/-- The factor by which conjugation by `m ∈ M(𝔸_K)` scales the Haar measures of `N(𝔸_K)`, in the
form in which it occurs in `Subgroup.IsLocalComplement.isHaarMeasure_map_mul_mul`. -/
private theorem conjHaarChar_inclusion_eq (h : P.IsLeviDecomposition N M)
    (m : quotientPointsSubgroup G.obj M 𝔸) :
    Subgroup.conjHaarChar (G := AdelicPoints (𝓞 K) K G) (quotientPointsSubgroup G.obj N 𝔸)
        (Subgroup.inclusion ((quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸).trans
          (h.quotientPointsSubgroup_le_normalizer 𝔸)) m) =
      (P.adjointModulus
        (Subgroup.inclusion (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0) :=
  h.conjHaarChar_eq_adjointModulus
    (Subgroup.inclusion (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m)

end IsLeviDecomposition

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
    (((ν.prod (μ.withDensity fun m ↦ ((P.adjointModulus (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0) : ℝ≥0∞)⁻¹)).prod κ).map
      fun x ↦ (x.1.1 * x.1.2 * x.2 : AdelicPoints (𝓞 K) K G)).IsHaarMeasure := by
  simp_rw [← h.conjHaarChar_inclusion_eq]
  exact (h.isLocalComplement_quotientPointsSubgroup 𝔸).isHaarMeasure_map_mul_mul
    (G := AdelicPoints (𝓞 K) K G) _ hPC ν μ κ

/-- **The adelic Iwasawa integration formula** for nonnegative measurable functions: if
`G(𝔸_K) = P(𝔸_K) C` with `C` compact and `P = N ⋊ M`, then
`∫_{G(𝔸_K)} f(x) dx = c ∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k) dn dm dk` for a constant
`c > 0`. -/
theorem exists_lintegral_eq_mul_lintegral_mul_mul (μG : Measure (AdelicPoints (𝓞 K) K G))
    [μG.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ f : AdelicPoints (𝓞 K) K G → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μG = c * ∫⁻ k, ∫⁻ m, ((P.adjointModulus (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0) : ℝ≥0∞)⁻¹ *
          ∫⁻ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  simp_rw [← h.conjHaarChar_inclusion_eq]
  exact (h.isLocalComplement_quotientPointsSubgroup 𝔸).exists_lintegral_eq_mul_lintegral_mul_mul
    (G := AdelicPoints (𝓞 K) K G) _ hPC μG ν μ κ

/-- **The adelic Iwasawa integration formula** for integrable functions: if `G(𝔸_K) = P(𝔸_K) C` with
`C` compact and `P = N ⋊ M`, then
`∫_{G(𝔸_K)} f(x) dx = c ∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k) dn dm dk` for a constant
`c > 0`. -/
theorem exists_integral_eq_smul_integral_mul_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μG : Measure (AdelicPoints (𝓞 K) K G)) [μG.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : AdelicPoints (𝓞 K) K G → E, Integrable f μG →
      ∫ x, f x ∂μG = c • ∫ k, ∫ m, ((P.adjointModulus (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0) : ℝ)⁻¹ •
          ∫ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  simp_rw [← h.conjHaarChar_inclusion_eq]
  exact (h.isLocalComplement_quotientPointsSubgroup 𝔸).exists_integral_eq_smul_integral_mul_mul
    (G := AdelicPoints (𝓞 K) K G) _ hPC μG ν μ κ

/-- **Right invariance of the Iwasawa integral** of nonnegative measurable functions: for `G`
connected reductive, `∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k g) dn dm dk` does not depend on
`g ∈ G(𝔸_K)`. -/
theorem lintegral_mul_mul_mul_right_eq (hG : reductiveCommHopfAlgProperty K G)
    {f : AdelicPoints (𝓞 K) K G → ℝ≥0∞} (hf : Measurable f) (g : AdelicPoints (𝓞 K) K G) :
    ∫⁻ k, ∫⁻ m, ((P.adjointModulus (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0) : ℝ≥0∞)⁻¹ *
          ∫⁻ n, f (n * m * k * g) ∂ν ∂μ ∂κ =
      ∫⁻ k, ∫⁻ m, ((P.adjointModulus (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0) : ℝ≥0∞)⁻¹ *
          ∫⁻ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  let μG : Measure (AdelicPoints (𝓞 K) K G) := Measure.haar
  have := Measure.isMulRightInvariant_of_modularCharacter_eq_one μG
    (DFunLike.congr_fun (AdelicPoints.modularCharacter_adelicPoints_eq_one hG))
  obtain ⟨c, hc, hμ⟩ := h.exists_lintegral_eq_mul_lintegral_mul_mul hPC ν μ κ μG
  rw [← ENNReal.mul_right_inj (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top, ← hμ f hf,
    ← hμ (fun x ↦ f (x * g)) (by fun_prop), lintegral_mul_right_eq_self]

/-- **Right invariance of the Iwasawa integral** of integrable functions, for instance of continuous
functions with compact support: for `G` connected reductive,
`∫_C ∫_{M(𝔸_K)} δ_P(m)⁻¹ ∫_{N(𝔸_K)} f(n m k g) dn dm dk` does not depend on `g ∈ G(𝔸_K)`. -/
theorem integral_mul_mul_mul_right_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hG : reductiveCommHopfAlgProperty K G) {μG : Measure (AdelicPoints (𝓞 K) K G)}
    [μG.IsHaarMeasure] {f : AdelicPoints (𝓞 K) K G → E} (hf : Integrable f μG)
    (g : AdelicPoints (𝓞 K) K G) :
    ∫ k, ∫ m, ((P.adjointModulus (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0) : ℝ)⁻¹ •
          ∫ n, f (n * m * k * g) ∂ν ∂μ ∂κ =
      ∫ k, ∫ m, ((P.adjointModulus (Subgroup.inclusion
        (quotientPointsSubgroup_le_of_le G.obj h.le_right 𝔸) m) : ℝ≥0) : ℝ)⁻¹ •
          ∫ n, f (n * m * k) ∂ν ∂μ ∂κ := by
  have := Measure.isMulRightInvariant_of_modularCharacter_eq_one μG
    (DFunLike.congr_fun (AdelicPoints.modularCharacter_adelicPoints_eq_one hG))
  obtain ⟨c, hc, hμ⟩ := h.exists_integral_eq_smul_integral_mul_mul (E := E) hPC ν μ κ μG
  refine smul_right_injective E hc.ne' ?_
  dsimp only
  rw [← hμ f hf, ← hμ (fun x ↦ f (x * g)) (hf.comp_mul_right g), integral_mul_right_eq_self]

end IsLeviDecomposition

/-! ### Integration over the compact factor -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hG : reductiveCommHopfAlgProperty K G)
  (hPC : (quotientPointsSubgroup G.obj P (CommAlgCat.of K (AdeleRing (𝓞 K) K)) :
    Set (AdelicPoints (𝓞 K) K G)) * (C : Set (AdelicPoints (𝓞 K) K G)) = Set.univ)
  (κ : Measure C) [κ.IsHaarMeasure]
include hG hPC

/-- **The invariant integral of `δ_P`-equivariant functions.** Let `G` be connected reductive, `P` a
closed subgroup and `C` a compact subgroup with `G(𝔸_K) = P(𝔸_K) C`. If `φ` is continuous and
`φ(p x) = δ_P(p) φ(x)` for `p ∈ P(𝔸_K)`, then `∫_C φ(k g) dk = ∫_C φ(k) dk` for every
`g ∈ G(𝔸_K)`. -/
theorem integral_mul_right_eq_of_adjointModulus_smul {φ : AdelicPoints (𝓞 K) K G → E}
    (hφ : Continuous φ) (hφP : ∀ (p : quotientPointsSubgroup G.obj P 𝔸)
      (x : AdelicPoints (𝓞 K) K G), φ (p * x) = ((P.adjointModulus p : ℝ≥0) : ℝ) • φ x)
    (g : AdelicPoints (𝓞 K) K G) : ∫ k : C, φ (k * g) ∂κ = ∫ k : C, φ k ∂κ :=
  Subgroup.integral_mul_right_eq_of_modularCharacter_smul (G := AdelicPoints (𝓞 K) K G)
    (quotientPointsSubgroup G.obj P 𝔸) C (AdelicPoints.modularCharacter_adelicPoints_eq_one hG) hPC
    κ hφ (fun p x ↦ by rw [hφP, coe_adjointModulus]) g

/-- **The quasi-invariant measure on `(P(𝔸_K) ∩ C) \ C`.** Let `G` be connected reductive, `P` a
closed subgroup and `C` a compact subgroup with `G(𝔸_K) = P(𝔸_K) C`. For `g ∈ G(𝔸_K)` write
`k g = p(k) κ(k)` with `p(k) ∈ P(𝔸_K)` and `κ(k) ∈ C`. Then
`∫_C δ_P(p(k)) F(κ(k)) dk = ∫_C F(k) dk` for every continuous function `F` on `C` which is invariant
under left translation by `P(𝔸_K) ∩ C`. -/
theorem integral_adjointModulus_smul_eq {F : C → E} (hF : Continuous F)
    (hFP : ∀ q : C, (q : AdelicPoints (𝓞 K) K G) ∈ quotientPointsSubgroup G.obj P 𝔸 →
      ∀ k, F (q * k) = F k)
    {g : AdelicPoints (𝓞 K) K G} {p : C → quotientPointsSubgroup G.obj P 𝔸} {c : C → C}
    (hg : ∀ k : C, (k : AdelicPoints (𝓞 K) K G) * g = p k * c k) :
    ∫ k, ((P.adjointModulus (p k) : ℝ≥0) : ℝ) • F (c k) ∂κ = ∫ k, F k ∂κ := by
  simp_rw [fun k ↦ P.coe_adjointModulus (p k)]
  have h := Subgroup.integral_modularCharacter_smul_eq_modularCharacter_smul
    (G := AdelicPoints (𝓞 K) K G) (quotientPointsSubgroup G.obj P 𝔸) C hPC κ hF hFP hg
  rwa [AdelicPoints.modularCharacter_adelicPoints_eq_one hG, one_apply, NNReal.coe_one,
    one_smul] at h

end TauCeti.HopfIdeal
