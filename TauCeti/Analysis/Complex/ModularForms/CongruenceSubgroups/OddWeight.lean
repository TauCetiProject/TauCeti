/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.OddWeight
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Existence
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.DegreeBound
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Dimension formulas for modular forms of odd weight

Let `H ≤ SL(2, ℤ)` have finite index with `-1 ∉ H`, and let `X(H)` be its modular curve, of genus
`g`, with `ε₂` and `ε₃` elliptic points of orders `2` and `3` and `ε∞ = c_reg + c_irr` cusps, of
which `c_reg` are regular and `c_irr` irregular (`Subgroup.CuspOrbit.IsRegular`). A meromorphic
reference section of odd weight `k` identifies the modular forms of weight `k` on `H` with the
global sections of `𝒪(D_k)`, and the cusp forms with the global sections of `𝒪(D_k - C_reg)`
(`Subgroup.CompactifiedQuotient.IsMeromorphicReference.cuspFormEquivDivisorSections`). Since
`-1 ∉ H`, every stabilizer has odd order, so `ε₂ = 0`, and
`2 deg D_k = 2 k (g - 1) + (k - 1) ε∞ + c_reg + 2 ⌊k / 3⌋ ε₃`. For `k ≥ 3` the genus formula
`12 g + 4 ε₃ + 6 ε∞ = 12 + d` shows that Riemann–Roch computes both dimensions, with halves read in
`ℚ` (Diamond–Shurman, Theorem 3.6.1, with the author errata for pp. 74–75 and 90):

* `dim M_k = (k - 1) (g - 1) + ⌊k / 3⌋ ε₃ + (k / 2) c_reg + ((k - 1) / 2) c_irr`
  (`Subgroup.finrank_modularForm_map_mapGL_of_odd`);
* `dim S_k = (k - 1) (g - 1) + ⌊k / 3⌋ ε₃ + ((k - 2) / 2) c_reg + ((k - 1) / 2) c_irr`
  (`Subgroup.finrank_cuspForm_map_mapGL_of_odd`).

Both right sides are dimensions, so nonnegative integers; termwise, `c_reg` is even
(`Subgroup.even_card_isRegular`). In weight one `2 D_1 - C_reg` is a canonical divisor, and
Riemann–Roch with Serre duality gives only the exact relation `dim M_1 - dim S_1 = c_reg / 2`
(`Subgroup.finrank_modularForm_map_mapGL_one_sub_finrank_cuspForm`). If `c_reg > 2 g - 2`, then
`D_1 - C_reg` has negative degree, so `dim S_1 = 0` and `dim M_1 = c_reg / 2`; in general this file
proves only `dim S_1 ≤ g` and `dim M_1 ≤ g + c_reg / 2`, and no formula for these dimensions in
the invariants of `X(H)`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 3.6.1, with the author errata for pp. 74–75 and 90.
-/

public noncomputable section

open MulAction Opposite Set UpperHalfPlane TauCeti TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- If `-1 ∉ H`, then `-1` is not in the image of `H` in `SL(2, ℝ)`. -/
theorem neg_one_notMem_map_specialLinearGroupMap (hH : -1 ∉ H) :
    -1 ∉ H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) := by
  rintro ⟨γ, hγ, h⟩
  rw [← Matrix.SpecialLinearGroup.map_neg_one (Int.castRingHom ℝ)] at h
  exact hH (Matrix.SpecialLinearGroup.map_injective (Int.castRingHom ℝ).injective_int h ▸ hγ)

/-! ### Cusp forms of odd weight as sections of `𝒪(D_k - C_reg)` -/

namespace CompactifiedQuotient.IsMeromorphicReference

variable {H} {k : ℕ} {V : TopologicalSpace.Opens (H.map sl2zToPSL2R).CompactifiedQuotient}
  {r : ℍ → ℂ}
  (hr : IsMeromorphicReference (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) k V r)
  {ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient} (hω : ∀ x, ω.MeromorphicAt x)
  (hω₀ : ∀ x, ω.order x ≠ ⊤)

/-- A cusp form `F` of weight `k` on `H` as the meromorphic function `F / r` on `X(H)`. -/
private def cuspFormToMeromorphic :
    CuspForm H k →ₗ[ℂ] MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  hr.automorphySectionsToMeromorphic ω H.map_mk'_map_specialLinearGroupMap hω hω₀ ∘ₗ
    (modularFormEquivAutomorphySections H _).toLinearMap ∘ₗ CuspForm.toModularFormₗ

private theorem cuspFormToMeromorphic_injective :
    Function.Injective (cuspFormToMeromorphic hr hω hω₀) := by
  rw [cuspFormToMeromorphic, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (hr.automorphySectionsToMeromorphic_injective ω _ hω hω₀).comp
    ((LinearEquiv.injective _).comp CuspForm.toModularFormₗ_injective)

variable [H.FiniteIndex]

private theorem range_cuspFormToMeromorphic (hk : Odd k) :
    LinearMap.range (cuspFormToMeromorphic hr hω hω₀) =
      LinearMap.range (divisorSections.toMeromorphic
        (hr.referenceDivisor ω H.map_mk'_map_specialLinearGroupMap hω hω₀ -
          regularCuspDivisor (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))))) := by
  have hΓ := H.map_mk'_map_specialLinearGroupMap
  ext φ
  constructor
  · rintro ⟨f, rfl⟩
    refine (hr.forall_isZeroAt_iff ω hΓ hω hω₀ hk _).mp fun D ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_modularFormEquivAutomorphySections]
    exact f.zero_at_cusps' ((isCusp_map_mapGL_iff H).mpr D.isCuspPoint)
  · intro hφ
    obtain ⟨F, rfl⟩ : φ ∈ LinearMap.range (hr.automorphySectionsToMeromorphic ω hΓ hω hω₀) := by
      rw [hr.range_automorphySectionsToMeromorphic]
      exact divisorSections.range_toMeromorphic_mono (sub_le_self _ regularCuspDivisor_nonneg) hφ
    have hF := (hr.forall_isZeroAt_iff ω hΓ hω hω₀ hk F).mpr hφ
    refine ⟨⟨((modularFormEquivAutomorphySections H _).symm F).toSlashInvariantForm,
      ((modularFormEquivAutomorphySections H _).symm F).holo', fun hc ↦ ?_⟩, ?_⟩
    · obtain ⟨D, rfl⟩ := ((isCusp_map_mapGL_iff H).mp hc).exists_cuspDatum_cusp_eq
      rw [SlashInvariantForm.toFun_eq_coe, ModularForm.toSlashInvariantForm_coe,
        coe_modularFormEquivAutomorphySections_symm]
      exact hF D
    · rw [cuspFormToMeromorphic, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
      exact congrArg _ ((modularFormEquivAutomorphySections H _).apply_symm_apply F)

/-- **Cusp forms of odd weight are the global sections of `𝒪(D_k - C_reg)`.** For odd `k`, a
meromorphic reference section `r` of weight `k` and a `1`-form `ω` on `X(H)`, meromorphic and of
finite order everywhere, dividing by `r` identifies the cusp forms of weight `k` on `H` with the
global sections of `𝒪(D_k - C_reg)`, for the divisor `C_reg` of the regular cusps. -/
def cuspFormEquivDivisorSections (hk : Odd k) :
    CuspForm H k ≃ₗ[ℂ]
      divisorSections (hr.referenceDivisor ω H.map_mk'_map_specialLinearGroupMap hω hω₀ -
        regularCuspDivisor (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))) ⊤ :=
  (LinearEquiv.ofInjective _ (cuspFormToMeromorphic_injective hr hω hω₀)).trans
    ((LinearEquiv.ofEq _ _ (range_cuspFormToMeromorphic hr hω hω₀ hk)).trans
      (LinearEquiv.ofInjective _ (divisorSections.toMeromorphic_injective _)).symm)

end CompactifiedQuotient.IsMeromorphicReference

/-! ### The invariants of `X(H)` without `-1` -/

/-- **No elliptic points of order `2` without `-1`**: if `-1 ∉ H`, then `ε₂ = 0`, since a lift of
an element of order `2` of a stabilizer would square to `-1`. -/
theorem card_cardStabilizerOnOrbit_eq_two_eq_zero (hH : -1 ∉ H) :
    Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} = 0 := by
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩)
  obtain ⟨τ, rfl⟩ := Quotient.mk''_surjective q
  have : Finite (stabilizer (H.map sl2zToPSL2R) τ) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer τ).to_subtype
  have h := odd_card_stabilizer_of_le_map_of_neg_one_notMem (z := τ)
    H.map_mk'_map_specialLinearGroupMap.ge (H.neg_one_notMem_map_specialLinearGroupMap hH)
  rw [← cardStabilizerOnOrbit_mk, hq] at h
  exact Nat.not_odd_iff_even.mpr even_two h

variable [H.FiniteIndex]

/-- The divisor of odd weight `n` on `X(H)`, for `-1 ∉ H`: a divisor `D` with
`2 deg D = 2 n (g - 1) + (n - 1) ε∞ + c_reg + 2 ⌊n / 3⌋ ε₃`, whose global sections are the modular
forms of weight `n`, such that the global sections of `𝒪(D - C_reg)` are the cusp forms, and with
`2 D - C_reg` canonical in weight one. -/
private theorem exists_referenceDivisor (hH : -1 ∉ H) {n : ℕ} (hn : Odd n) :
    ∃ D : WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient,
      2 * WeilDivisor.degree D =
          2 * n * ((genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 1) +
            (n - 1) * Nat.card (H.map sl2zToPSL2R).CuspOrbit +
            Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
              C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} +
            2 * (n / 3 : ℕ) *
              Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
                cardStabilizerOnOrbit q = 3} ∧
        Module.finrank ℂ (ModularForm H n) =
          Module.finrank ℂ ((divisorSheaf D).obj.obj (op ⊤)) ∧
        Module.finrank ℂ (CuspForm H n) = Module.finrank ℂ
          ((divisorSheaf (D - regularCuspDivisor
            (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))))).obj.obj (op ⊤)) ∧
        (n = 1 → IsCanonicalDivisor (2 • D - regularCuspDivisor
          (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))))) := by
  have hΓ := H.map_mk'_map_specialLinearGroupMap
  have hΓ' := H.neg_one_notMem_map_specialLinearGroupMap hH
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (X := (H.map sl2zToPSL2R).CompactifiedQuotient)
  obtain ⟨ω, hω, hω₀, -⟩ := hK.exists_divisor_eq
  obtain ⟨V, r, hr⟩ := exists_isMeromorphicReference (k := n) hΓ fun h ↦ (hΓ' h).elim
  refine ⟨hr.referenceDivisor ω hΓ hω hω₀, ?_, ?_, ?_, ?_⟩
  · rw [hr.two_mul_degree_referenceDivisor ω hΓ hω hω₀ hn, analyticGenus_eq_genus,
      H.finsum_mem_ellipticOrbits_map_sl2zToPSL2R_comp (fun e ↦ ((n * (e - 1) : ℕ) : ℤ) / e / 2),
      H.card_cardStabilizerOnOrbit_eq_two_eq_zero hH]
    have h3 : ((n * (3 - 1) : ℕ) : ℤ) / ((3 : ℕ) : ℤ) / 2 = ((n / 3 : ℕ) : ℤ) := by omega
    rw [h3, zero_nsmul, zero_add, nsmul_eq_mul]
    ring
  · rw [(modularFormEquivAutomorphySections H _).finrank_eq,
      (hr.automorphySectionsEquivDivisorSections ω hΓ hω hω₀).finrank_eq,
      ← (divisorSheafSectionsEquiv _ ⊤).finrank_eq]
  · rw [(hr.cuspFormEquivDivisorSections hω hω₀ hn).finrank_eq,
      ← (divisorSheafSectionsEquiv _ ⊤).finrank_eq]
  · rintro rfl
    exact hr.isCanonicalDivisor_two_nsmul_sub ω hΓ hω hω₀

/-- The genus formula for `-1 ∉ H`, where `ε₂ = 0`: `12 g + 4 ε₃ + 6 ε∞ = 12 + d` for the degree
`d` of `X(H) → X(1)`, and `d ≥ 1`. -/
private theorem twelve_mul_genus_add_of_neg_one_notMem (hH : -1 ∉ H) :
    12 * (genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) +
        4 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3} +
        6 * Nat.card (H.map sl2zToPSL2R).CuspOrbit = 12 + H.withCenter.index ∧
      1 ≤ H.withCenter.index := by
  have h := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [H.card_cardStabilizerOnOrbit_eq_two_eq_zero hH, mul_zero, add_zero] at h
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [Nat.one_le_iff_ne_zero, ← H.relIndex_map_sl2zToPSL2R]
  exact relIndex_ne_zero

/-- **The regular cusps come in pairs**: if `-1 ∉ H`, then `c_reg` is even, since `2 D_1 - C_reg`
is a canonical divisor, of degree `2 g - 2`. -/
theorem even_card_isRegular (hH : -1 ∉ H) :
    Even (Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
      C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))}) := by
  obtain ⟨D, hD, -⟩ := H.exists_referenceDivisor hH odd_one
  refine (Int.even_natCast _).mp ⟨WeilDivisor.degree D -
    genus (H.map sl2zToPSL2R).CompactifiedQuotient + 1, ?_⟩
  simp only [Nat.cast_one, sub_self, zero_mul, Nat.reduceDiv, Nat.cast_zero, mul_zero,
    add_zero] at hD
  linarith

/-! ### The dimension formulas for odd `k ≥ 3` -/

/-- **The dimension of the modular forms of odd weight** (Diamond–Shurman, Theorem 3.6.1). For
`-1 ∉ H` and odd `k ≥ 3`,
`dim M_k(H) = (k - 1) (g - 1) + ⌊k / 3⌋ ε₃ + (k / 2) c_reg + ((k - 1) / 2) c_irr` in `ℚ`, where `g`
is the genus of `X(H)`, `ε₃` counts its elliptic points of order `3`, and `c_reg` and `c_irr`
count its regular and irregular cusps. The right side is a dimension, so a nonnegative integer;
termwise, `c_reg` is even. -/
theorem finrank_modularForm_map_mapGL_of_odd (hH : -1 ∉ H) {k : ℤ} (hk : Odd k) (hk₃ : 3 ≤ k) :
    (Module.finrank ℂ (ModularForm H k) : ℚ) =
      (k - 1) * ((genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℚ) - 1) +
        ((k / 3 : ℤ) : ℚ) * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3} +
        k / 2 * Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
          C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} +
        (k - 1) / 2 * Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
          ¬C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  obtain ⟨D, hD, hM, -⟩ := H.exists_referenceDivisor hH ((Int.odd_natCast n).mp hk)
  obtain ⟨hg, hd⟩ := H.twelve_mul_genus_add_of_neg_one_notMem hH
  have hc := CuspOrbit.card_isRegular_add_card_not_isRegular (Γ := H.map sl2zToPSL2R)
    (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))
  -- `deg D > 2 g - 2`: twelve times the difference is `(n - 2) d + 4 ε₃ (3 ⌊n / 3⌋ - n + 2) +
  -- 6 ε∞ + 6 c_reg`
  have h3 : (0 : ℤ) ≤ Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} * (3 * (n / 3 : ℕ) - n + 2) :=
    mul_nonneg (by positivity) (by omega)
  have hnd : (1 : ℤ) ≤ (n - 2) * H.withCenter.index :=
    one_le_mul_of_one_le_of_one_le (by omega) (by exact_mod_cast hd)
  have hng := congrArg ((n - 2 : ℤ) * ·) hg
  have hRR := finrank_divisorSheaf_of_degree_gt (D := D) <| by
    rw [analyticGenus_eq_genus]
    nlinarith
  rw [analyticGenus_eq_genus] at hRR
  rw [hM, show (n : ℤ) / 3 = ((n / 3 : ℕ) : ℤ) by omega]
  have hR := congrArg (Int.cast : ℤ → ℚ) hRR
  have hD' := congrArg (Int.cast : ℤ → ℚ) hD
  have hc' := congrArg (Nat.cast : ℕ → ℚ) hc
  push_cast at hR hD' hc' ⊢
  linear_combination hR + (1 / 2 : ℚ) * hD' - ((n : ℚ) - 1) / 2 * hc'

/-- **The dimension of the cusp forms of odd weight** (Diamond–Shurman, Theorem 3.6.1). For
`-1 ∉ H` and odd `k ≥ 3`,
`dim S_k(H) = (k - 1) (g - 1) + ⌊k / 3⌋ ε₃ + ((k - 2) / 2) c_reg + ((k - 1) / 2) c_irr` in `ℚ`,
where `g` is the genus of `X(H)`, `ε₃` counts its elliptic points of order `3`, and `c_reg` and
`c_irr` count its regular and irregular cusps. The right side is a dimension, so a nonnegative
integer; termwise, `c_reg` is even. -/
theorem finrank_cuspForm_map_mapGL_of_odd (hH : -1 ∉ H) {k : ℤ} (hk : Odd k) (hk₃ : 3 ≤ k) :
    (Module.finrank ℂ (CuspForm H k) : ℚ) =
      (k - 1) * ((genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℚ) - 1) +
        ((k / 3 : ℤ) : ℚ) * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3} +
        (k - 2) / 2 * Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
          C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} +
        (k - 1) / 2 * Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
          ¬C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  obtain ⟨D, hD, -, hS, -⟩ := H.exists_referenceDivisor hH ((Int.odd_natCast n).mp hk)
  obtain ⟨hg, hd⟩ := H.twelve_mul_genus_add_of_neg_one_notMem hH
  have hc := CuspOrbit.card_isRegular_add_card_not_isRegular (Γ := H.map sl2zToPSL2R)
    (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))
  have hsub : WeilDivisor.degree
      (D - regularCuspDivisor (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))) =
      WeilDivisor.degree D - Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
        C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} := by
    rw [map_sub, degree_regularCuspDivisor]
  -- `deg (D - C_reg) > 2 g - 2`: twelve times the difference is
  -- `(n - 2) d + 4 ε₃ (3 ⌊n / 3⌋ - n + 2) + 6 c_irr`
  have h3 : (0 : ℤ) ≤ Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} * (3 * (n / 3 : ℕ) - n + 2) :=
    mul_nonneg (by positivity) (by omega)
  have hnd : (1 : ℤ) ≤ (n - 2) * H.withCenter.index :=
    one_le_mul_of_one_le_of_one_le (by omega) (by exact_mod_cast hd)
  have hng := congrArg ((n - 2 : ℤ) * ·) hg
  have hc₀ := congrArg (Nat.cast : ℕ → ℤ) hc
  push_cast at hc₀
  have hRR := finrank_divisorSheaf_of_degree_gt
    (D := D - regularCuspDivisor (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))) <| by
    rw [analyticGenus_eq_genus, hsub]
    nlinarith
  rw [analyticGenus_eq_genus, hsub] at hRR
  rw [hS, show (n : ℤ) / 3 = ((n / 3 : ℕ) : ℤ) by omega]
  have hR := congrArg (Int.cast : ℤ → ℚ) hRR
  have hD' := congrArg (Int.cast : ℤ → ℚ) hD
  have hc' := congrArg (Int.cast : ℤ → ℚ) hc₀
  push_cast at hR hD' hc' ⊢
  linear_combination hR + (1 / 2 : ℚ) * hD' - ((n : ℚ) - 1) / 2 * hc'

/-! ### Weight one -/

/-- The weight-one divisor, for `-1 ∉ H`: there is an integer `d = deg D_1` with
`2 d - c_reg = 2 g - 2`, `dim S_1 - dim M_1 = d - c_reg + 1 - g` and `dim S_1 ≤ d - c_reg + 1`. -/
private theorem exists_degree_weight_one (hH : -1 ∉ H) :
    ∃ d : ℤ, 2 * d - Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
          C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} =
        2 * (genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 2 ∧
      (Module.finrank ℂ (CuspForm H 1) : ℤ) - Module.finrank ℂ (ModularForm H 1) =
        d - Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
          C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} + 1 -
            genus (H.map sl2zToPSL2R).CompactifiedQuotient ∧
      Module.finrank ℂ (CuspForm H 1) ≤ (d - Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
          C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} + 1).toNat := by
  obtain ⟨D, -, hM, hS, hK⟩ := H.exists_referenceDivisor hH odd_one
  have hK := hK rfl
  rw [Nat.cast_one] at hM hS
  have hdeg := hK.degree_eq_two_mul_analyticGenus_sub_two
  rw [map_sub, map_nsmul, degree_regularCuspDivisor, nsmul_eq_mul, Nat.cast_ofNat,
    analyticGenus_eq_genus] at hdeg
  -- Riemann–Roch with Serre duality: `K - (D - C_reg) = D`
  have hRR := hK.finrank_divisorSheaf_sub_finrank_divisorSheaf
    (D := D - regularCuspDivisor (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))))
  rw [show 2 • D - regularCuspDivisor (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) -
      (D - regularCuspDivisor (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))) = D by
      abel, map_sub, degree_regularCuspDivisor, analyticGenus_eq_genus] at hRR
  have hle := finrank_divisorSheaf_le_toNat_degree_add_one
    (D - regularCuspDivisor (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))))
  rw [map_sub, degree_regularCuspDivisor] at hle
  exact ⟨WeilDivisor.degree D, hdeg, by rw [hS, hM]; exact hRR, by rw [hS]; exact hle⟩

omit [H.FiniteIndex] in
/-- For `-1 ∈ H` the modular forms of weight one on `H` vanish
(`ModularForm.eq_zero_of_neg_one_mem`), and so do the cusp forms. -/
private theorem finrank_weight_one_eq_zero_of_neg_one_mem (hH : -1 ∈ H) :
    Module.finrank ℂ (ModularForm H 1) = 0 ∧ Module.finrank ℂ (CuspForm H 1) = 0 := by
  have h : (-1 : GL (Fin 2) ℝ) ∈ H.map (Matrix.SpecialLinearGroup.mapGL ℝ) :=
    Subgroup.mem_map.mpr ⟨-1, hH, Matrix.SpecialLinearGroup.mapGL_neg_one⟩
  have : Subsingleton (ModularForm H 1) := ⟨fun f g ↦ by
    rw [ModularForm.eq_zero_of_neg_one_mem h odd_one f,
      ModularForm.eq_zero_of_neg_one_mem h odd_one g]⟩
  have : Subsingleton (CuspForm H 1) := CuspForm.toModularFormₗ_injective.subsingleton
  exact ⟨Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton⟩

/-- **The exceptional relation in weight one** (Diamond–Shurman, Theorem 3.6.1): for `-1 ∉ H`,
`dim M_1(H) - dim S_1(H) = c_reg / 2`, for the number `c_reg` of regular cusps of `X(H)`. -/
theorem finrank_modularForm_map_mapGL_one_sub_finrank_cuspForm (hH : -1 ∉ H) :
    (Module.finrank ℂ (ModularForm H 1) : ℚ) - Module.finrank ℂ (CuspForm H 1) =
      Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
        C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} / 2 := by
  obtain ⟨d, hd, hMS, -⟩ := H.exists_degree_weight_one hH
  have h := congrArg (Int.cast : ℤ → ℚ) hMS
  have hd' := congrArg (Int.cast : ℤ → ℚ) hd
  push_cast at h hd'
  linear_combination -h - hd' / 2

/-- **No cusp forms of weight one with many regular cusps**: if `c_reg > 2 g - 2`, then
`dim S_1(H) = 0`. For `-1 ∉ H`, `D_1 - C_reg` has negative degree; for `-1 ∈ H` every form of
odd weight vanishes. -/
theorem finrank_cuspForm_map_mapGL_one_eq_zero
    (h : 2 * (genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 2 <
      Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
        C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))}) :
    Module.finrank ℂ (CuspForm H 1) = 0 := by
  by_cases hH : -1 ∈ H
  · exact (H.finrank_weight_one_eq_zero_of_neg_one_mem hH).2
  obtain ⟨d, hd, -, hle⟩ := H.exists_degree_weight_one hH
  omega

/-- **The dimension of the modular forms of weight one with many regular cusps**: for `-1 ∉ H`,
if `c_reg > 2 g - 2`, then `dim M_1(H) = c_reg / 2`. -/
theorem finrank_modularForm_map_mapGL_one (hH : -1 ∉ H)
    (h : 2 * (genus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 2 <
      Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
        C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))}) :
    (Module.finrank ℂ (ModularForm H 1) : ℚ) =
      Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
        C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} / 2 := by
  have h' := H.finrank_modularForm_map_mapGL_one_sub_finrank_cuspForm hH
  rwa [H.finrank_cuspForm_map_mapGL_one_eq_zero h, Nat.cast_zero, sub_zero] at h'

/-- **The cusp forms of weight one have dimension at most the genus**: `dim S_1(H) ≤ g`. For
`-1 ∉ H`, `D_1 - C_reg` has degree `g - 1 - c_reg / 2`; for `-1 ∈ H` every form of odd weight
vanishes. -/
theorem finrank_cuspForm_map_mapGL_one_le :
    Module.finrank ℂ (CuspForm H 1) ≤ genus (H.map sl2zToPSL2R).CompactifiedQuotient := by
  by_cases hH : -1 ∈ H
  · rw [(H.finrank_weight_one_eq_zero_of_neg_one_mem hH).2]
    exact Nat.zero_le _
  obtain ⟨d, hd, -, hle⟩ := H.exists_degree_weight_one hH
  omega

/-- **A bound for the modular forms of weight one**: `dim M_1(H) ≤ g + c_reg / 2`, which for
`-1 ∈ H` holds as every form of odd weight vanishes. -/
theorem finrank_modularForm_map_mapGL_one_le :
    (Module.finrank ℂ (ModularForm H 1) : ℚ) ≤
      genus (H.map sl2zToPSL2R).CompactifiedQuotient +
        Nat.card {C : (H.map sl2zToPSL2R).CuspOrbit //
          C.IsRegular (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))} / 2 := by
  by_cases hH : -1 ∈ H
  · rw [(H.finrank_weight_one_eq_zero_of_neg_one_mem hH).1, Nat.cast_zero]
    positivity
  have h := H.finrank_modularForm_map_mapGL_one_sub_finrank_cuspForm hH
  have hle : (Module.finrank ℂ (CuspForm H 1) : ℚ) ≤
      genus (H.map sl2zToPSL2R).CompactifiedQuotient := by
    exact_mod_cast H.finrank_cuspForm_map_mapGL_one_le
  linarith

end Subgroup
