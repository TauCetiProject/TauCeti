/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.CuspDivisor
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.AutomorphyDivisor
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Existence
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Dimension formulas for modular forms of even weight

Let `H ≤ SL(2, ℤ)` have finite index and let `X(H)` be its modular curve, of genus `g`, with `ε₂`
and `ε₃` elliptic points of orders `2` and `3` and `ε∞` cusps. The modular forms of weight `k` on
`H` are the global sections of weight `k` of the automorphy sheaf on `X(H)`
(`Subgroup.modularFormEquivAutomorphySections`). For even `k = 2 n` these are the global sections
of `𝒪(D_k)`, of degree `k (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2) ε∞`, and the cusp forms are
the global sections of `𝒪(D_k - C)` for the sum `C` of the cusps
(`Subgroup.cuspFormEquivDivisorSections`). The genus formula
`12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + d` shows `deg D_k > 2 g - 2` for `k ≥ 2`, and
`deg (D_k - C) > 2 g - 2` for `k ≥ 4`, so that Riemann–Roch computes both dimensions:

* `dim M_k = (k - 1) (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2) ε∞` for even `k ≥ 2`
  (`Subgroup.finrank_modularForm_map_mapGL`);
* `dim S_k = (k - 1) (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞` for even `k ≥ 4`
  (`Subgroup.finrank_cuspForm_map_mapGL`);
* `dim S_2 = g`, since `D_2 - C` is a canonical divisor
  (`Subgroup.finrank_cuspForm_map_mapGL_two`).

In weight `0` the modular forms are the constants and there are no cusp forms, and there are no
modular forms of negative weight (`ModularForm.finrank_weight_zero`,
`CuspForm.finrank_eq_zero_of_weight_nonpos` and `ModularForm.finrank_eq_zero_of_neg_weight`).

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Theorem 3.5.1.
-/

public noncomputable section

open MulAction Set UpperHalfPlane TauCeti TauCeti.RiemannSurface Subgroup.CompactifiedQuotient
open TauCeti.AlgebraicGeometry (WeilDivisor)
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- **The cusps of `H` in the sense of Mathlib are the cusp points of `X(H)`.** The cusps of the
image of `H` in `GL(2, ℝ)` are the cusp points of its image in `PSL(2, ℝ)`: both are the fixed
points of the parabolic elements of `H`. -/
theorem isCusp_map_mapGL_iff {c : OnePoint ℝ} :
    IsCusp c H ↔ (H.map sl2zToPSL2R).IsCuspPoint c := by
  have hpar (a : SL(2, ℤ)) :
      Matrix.ProjectiveSpecialLinearGroup.IsParabolic (sl2zToPSL2R a) ↔
        (Matrix.SpecialLinearGroup.mapGL ℝ a).IsParabolic := by
    rw [sl2zToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff]
    -- both sides are the matrix of `a`, read in `GL(2, ℝ)`
    rfl
  rw [isCuspPoint_iff_exists_mem_stabilizer_isParabolic]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hp, hc⟩
    refine ⟨⟨sl2zToPSL2R a, mem_map_of_mem _ ha⟩, mem_stabilizer_iff.mpr ?_, (hpar a).mpr hp⟩
    simpa only [MulAction.subgroup_smul_def, sl2zToPSL2R_smul_eq_mapGL_smul] using hc
  · rintro ⟨⟨_, a, ha, rfl⟩, hc, hp⟩
    refine ⟨_, mem_map_of_mem _ ha, (hpar a).mp hp, ?_⟩
    simpa only [MulAction.subgroup_smul_def, sl2zToPSL2R_smul_eq_mapGL_smul] using
      mem_stabilizer_iff.mp hc

/-! ### Modular forms as automorphy sections -/

/-- The lift of `γ ∈ SL(2, ℤ)` to `SL(2, ℝ)` has the image of `γ` in `GL(2, ℝ)`. -/
private theorem mapGL_map_intCastRingHom (γ : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) =
      Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  ext i j
  simp

variable {H} in
/-- **A modular form is a global automorphy section**: a modular form of weight `k` on `H` is a
global section of weight `k` of the automorphy sheaf of the lift of `H` to `SL(2, ℝ)` on
`X(H)`. -/
theorem isAutomorphySection_modularForm {k : ℤ}
    (f : ModularForm H k) :
    IsAutomorphySection (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) k
      (univ : Set (H.map sl2zToPSL2R).CompactifiedQuotient) f := by
  refine isAutomorphySection_univ_iff.mpr ⟨?_, f.holo', fun D ↦
    f.bdd_at_cusps' ((isCusp_map_mapGL_iff H).mpr D.isCuspPoint)⟩
  rintro _ ⟨γ, hγ, rfl⟩ τ
  rw [Matrix.SpecialLinearGroup.map_intCastRingHom_smul, mapGL_map_intCastRingHom]
  exact SlashInvariantForm.slash_action_eqn'' f (mem_map_of_mem _ hγ) τ

/-- **Modular forms are the global automorphy sections.** The modular forms of weight `k` on `H`
are the global sections of weight `k` of the automorphy sheaf of the lift of `H` to `SL(2, ℝ)` on
the modular curve `X(H)`: the conditions agree, the cusps of `H` in the sense of Mathlib being
the cusp points of `X(H)` (`Subgroup.isCusp_map_mapGL_iff`). -/
def modularFormEquivAutomorphySections (k : ℤ) :
    ModularForm H k ≃ₗ[ℂ]
      automorphySections (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) k
        (univ : Set (H.map sl2zToPSL2R).CompactifiedQuotient) where
  toFun f := ⟨f, mem_automorphySections_iff.mpr (isAutomorphySection_modularForm f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun F :=
    { toFun := F
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        rw [← mapGL_map_intCastRingHom, Matrix.SpecialLinearGroup.slash_mapGL_eq_self_iff]
        exact (isAutomorphySection_coe F).apply_smul _ (mem_map_of_mem _ hγ)
      holo' := fun τ ↦ (isAutomorphySection_coe F).mdifferentiableAt τ trivial
      bdd_at_cusps' := fun hc ↦ by
        obtain ⟨D, rfl⟩ := ((isCusp_map_mapGL_iff H).mp hc).exists_cuspDatum_cusp_eq
        exact (isAutomorphySection_coe F).isBoundedAt D trivial }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_modularFormEquivAutomorphySections {k : ℤ}
    (f : ModularForm H k) :
    (modularFormEquivAutomorphySections H k f : ℍ → ℂ) = f :=
  (rfl)

@[simp]
theorem coe_modularFormEquivAutomorphySections_symm {k : ℤ}
    (F : automorphySections (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) k
      (univ : Set (H.map sl2zToPSL2R).CompactifiedQuotient)) :
    ((modularFormEquivAutomorphySections H k).symm F : ℍ → ℂ) = F :=
  (rfl)

/-! ### Cusp forms as sections of `𝒪(D_k - C)` -/

section CuspForm

variable {H} {ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient}
  (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤) (n : ℕ)

/-- A cusp form of weight `2 n` on `H` as the meromorphic function `F / f ^ n` on `X(H)`, where
`π^* ω = f(τ) dτ`. -/
private def cuspFormToMeromorphic :
    CuspForm H (2 * n) →ₗ[ℂ]
      MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  automorphySectionsToMeromorphic ω H.map_mk'_map_specialLinearGroupMap hω hω₀ ∘ₗ
    (modularFormEquivAutomorphySections H _).toLinearMap ∘ₗ CuspForm.toModularFormₗ

private theorem cuspFormToMeromorphic_injective :
    Function.Injective (cuspFormToMeromorphic hω hω₀ n) := by
  rw [cuspFormToMeromorphic, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (automorphySectionsToMeromorphic_injective ω _ hω hω₀).comp
    ((LinearEquiv.injective _).comp CuspForm.toModularFormₗ_injective)

variable [H.FiniteIndex]

private theorem range_cuspFormToMeromorphic :
    LinearMap.range (cuspFormToMeromorphic hω hω₀ n) =
      LinearMap.range (divisorSections.toMeromorphic
        (automorphyDivisor ω n - cuspDivisor (H.map sl2zToPSL2R))) := by
  have hΓ := H.map_mk'_map_specialLinearGroupMap
  ext φ
  constructor
  · rintro ⟨f, rfl⟩
    refine (forall_isZeroAt_iff ω hΓ hω hω₀ _).mp fun D ↦ ?_
    exact f.zero_at_cusps' ((isCusp_map_mapGL_iff H).mpr D.isCuspPoint)
  · intro hφ
    have hle : automorphyDivisor ω n - cuspDivisor (H.map sl2zToPSL2R) ≤ automorphyDivisor ω n :=
      sub_le_self _ cuspDivisor_nonneg
    obtain ⟨F, rfl⟩ : φ ∈ LinearMap.range (automorphySectionsToMeromorphic ω hΓ hω hω₀) := by
      rw [range_automorphySectionsToMeromorphic]
      exact divisorSections.range_toMeromorphic_mono hle hφ
    have hF := (forall_isZeroAt_iff ω hΓ hω hω₀ F).mpr hφ
    refine ⟨⟨((modularFormEquivAutomorphySections H _).symm F).toSlashInvariantForm,
      ((modularFormEquivAutomorphySections H _).symm F).holo', fun hc ↦ ?_⟩, rfl⟩
    obtain ⟨D, rfl⟩ := ((isCusp_map_mapGL_iff H).mp hc).exists_cuspDatum_cusp_eq
    exact hF D

/-- **Cusp forms are the global sections of `𝒪(D_k - C)`.** For a `1`-form `ω` on `X(H)`,
meromorphic and of finite order everywhere, with `π^* ω = f(τ) dτ`, dividing by `f ^ n`
identifies the cusp forms of weight `2 n` on `H` with the global sections of
`𝒪(D_{2 n} - C)`, for the cusp divisor `C`. -/
def cuspFormEquivDivisorSections :
    CuspForm H (2 * n) ≃ₗ[ℂ]
      divisorSections (automorphyDivisor ω n - cuspDivisor (H.map sl2zToPSL2R)) ⊤ :=
  (LinearEquiv.ofInjective _ (cuspFormToMeromorphic_injective hω hω₀ n)).trans
    ((LinearEquiv.ofEq _ _ (range_cuspFormToMeromorphic hω hω₀ n)).trans
      (LinearEquiv.ofInjective _ (divisorSections.toMeromorphic_injective _)).symm)

/-- The global section of `𝒪(D_{2 n} - C)` attached to a cusp form `F` is, as a meromorphic
function on `X(H)`, the descent of `F / f ^ n`. -/
@[simp]
theorem toMeromorphic_cuspFormEquivDivisorSections (f : CuspForm H (2 * n)) :
    divisorSections.toMeromorphic _ (cuspFormEquivDivisorSections hω hω₀ n f) =
      automorphySectionsToMeromorphic ω H.map_mk'_map_specialLinearGroupMap hω hω₀
        (modularFormEquivAutomorphySections H _ (f : ModularForm H (2 * n))) := by
  simp only [cuspFormEquivDivisorSections, LinearEquiv.trans_apply,
    LinearEquiv.ofInjective_symm_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  rfl

end CuspForm

/-! ### The dimension formulas -/

section Dimension

variable [H.FiniteIndex]

/-- On the modular curve of `H`, `12 (deg D_{2 n} - (2 g - 2))` is
`(2 n - 2) d + 6 ε₂ (2 ⌊n / 2⌋ - n + 1) + 4 ε₃ (3 ⌊2 n / 3⌋ - 2 n + 2) + 12 ε∞` for the
degree `d` of `X(H) → X(1)`, by the genus formula. -/
private theorem twelve_mul_degree_automorphyDivisor_sub
    {ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient} (hω : ∀ x, ω.MeromorphicAt x)
    (hω₀ : ∀ x, ω.order x ≠ ⊤) (n : ℕ) :
    12 * (WeilDivisor.degree (automorphyDivisor ω n) -
        (2 * (analyticGenus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 2)) =
      (2 * n - 2) * (H.withCenter.index : ℤ) +
        6 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} *
          (2 * (2 * n / 4 : ℕ) - n + 1) +
        4 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} *
          (3 * (2 * n / 3 : ℕ) - 2 * n + 2) +
        12 * Nat.card (H.map sl2zToPSL2R).CuspOrbit := by
  have h : ((12 * genus (H.map sl2zToPSL2R).CompactifiedQuotient +
      3 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} +
      4 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} +
      6 * Nat.card (H.map sl2zToPSL2R).CuspOrbit : ℕ) : ℤ) = ((12 + H.withCenter.index : ℕ) : ℤ) :=
    congrArg _ H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  push_cast at h
  rw [H.degree_automorphyDivisor_map_sl2zToPSL2R hω hω₀, analyticGenus_eq_genus]
  linear_combination (2 * (n : ℤ) - 2) * h

/-- **The degree bound for Riemann–Roch.** `12 (deg D_{2 n} - (2 g - 2))` is at least
`(2 n - 2) d + 12 ε∞`, since `2 ⌊n / 2⌋ ≥ n - 1` and `3 ⌊2 n / 3⌋ ≥ 2 n - 2`. -/
private theorem le_twelve_mul_degree_automorphyDivisor_sub
    {ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient} (hω : ∀ x, ω.MeromorphicAt x)
    (hω₀ : ∀ x, ω.order x ≠ ⊤) (n : ℕ) :
    (2 * n - 2) * (H.withCenter.index : ℤ) + 12 * Nat.card (H.map sl2zToPSL2R).CuspOrbit ≤
      12 * (WeilDivisor.degree (automorphyDivisor ω n) -
        (2 * (analyticGenus (H.map sl2zToPSL2R).CompactifiedQuotient : ℤ) - 2)) := by
  have h2 : (0 : ℤ) ≤
      6 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} *
        (2 * (2 * n / 4 : ℕ) - n + 1) :=
    mul_nonneg (by positivity) (by omega)
  have h3 : (0 : ℤ) ≤
      4 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} *
        (3 * (2 * n / 3 : ℕ) - 2 * n + 2) :=
    mul_nonneg (by positivity) (by omega)
  rw [H.twelve_mul_degree_automorphyDivisor_sub hω hω₀ n]
  linarith

/-- **The dimension of the modular forms of even weight** (Diamond–Shurman, Theorem 3.5.1). For
even `k ≥ 2`, `dim M_k(H) = (k - 1) (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2) ε∞`, where `g` is
the genus of `X(H)`, `ε₂` and `ε₃` count its elliptic points of orders `2` and `3`, and `ε∞`
counts its cusps. -/
theorem finrank_modularForm_map_mapGL {k : ℤ} (hk : Even k) (hk₂ : 2 ≤ k) :
    (Module.finrank ℂ (ModularForm H k) : ℤ) =
      (k - 1) * (genus (H.map sl2zToPSL2R).CompactifiedQuotient - 1) +
        k / 4 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 2} +
        k / 3 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3} +
        k / 2 * Nat.card (H.map sl2zToPSL2R).CuspOrbit := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = 2 * n := ⟨(k / 2).toNat, by rw [Int.even_iff] at hk; omega⟩
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (X := (H.map sl2zToPSL2R).CompactifiedQuotient)
  obtain ⟨ω, hω, hω₀, -⟩ := hK.exists_divisor_eq
  -- the modular curve has a cusp, the orbit of `∞`
  have hc : 1 ≤ Nat.card (H.map sl2zToPSL2R).CuspOrbit :=
    have : Nonempty (H.map sl2zToPSL2R).CuspOrbit := ⟨H.cuspOrbitOfSL2Z 1⟩
    Nat.card_pos
  have hdeg := H.le_twelve_mul_degree_automorphyDivisor_sub hω hω₀ n
  have hRR := finrank_divisorSheaf_of_degree_gt (D := automorphyDivisor ω n) <| by
    nlinarith
  -- the floors of the weight `2 n`, as in the degree of `D_{2 n}`
  have h4 : 2 * (n : ℤ) / 4 = (2 * n / 4 : ℕ) := by omega
  have h3 : 2 * (n : ℤ) / 3 = (2 * n / 3 : ℕ) := by omega
  have h2 : 2 * (n : ℤ) / 2 = n := by omega
  rw [(modularFormEquivAutomorphySections H _).finrank_eq,
    (automorphySectionsEquivDivisorSections ω H.map_mk'_map_specialLinearGroupMap hω
      hω₀).finrank_eq,
    ← (divisorSheafSectionsEquiv _ ⊤).finrank_eq, hRR,
    H.degree_automorphyDivisor_map_sl2zToPSL2R hω hω₀, analyticGenus_eq_genus, h4, h3, h2]
  ring

/-- **The dimension of the cusp forms of even weight `k ≥ 4`** (Diamond–Shurman, Theorem 3.5.1):
`dim S_k(H) = (k - 1) (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2 - 1) ε∞`, where `g` is the genus
of `X(H)`, `ε₂` and `ε₃` count its elliptic points of orders `2` and `3`, and `ε∞` counts its
cusps. -/
theorem finrank_cuspForm_map_mapGL {k : ℤ} (hk : Even k) (hk₄ : 4 ≤ k) :
    (Module.finrank ℂ (CuspForm H k) : ℤ) =
      (k - 1) * (genus (H.map sl2zToPSL2R).CompactifiedQuotient - 1) +
        k / 4 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 2} +
        k / 3 * Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3} +
        (k / 2 - 1) * Nat.card (H.map sl2zToPSL2R).CuspOrbit := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = 2 * n := ⟨(k / 2).toNat, by rw [Int.even_iff] at hk; omega⟩
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (X := (H.map sl2zToPSL2R).CompactifiedQuotient)
  obtain ⟨ω, hω, hω₀, -⟩ := hK.exists_divisor_eq
  -- `X(H) → X(1)` has positive degree
  have hd : 1 ≤ H.withCenter.index := by
    rw [Nat.one_le_iff_ne_zero, ← H.relIndex_map_sl2zToPSL2R]
    exact relIndex_ne_zero
  have hdeg := H.le_twelve_mul_degree_automorphyDivisor_sub hω hω₀ n
  have hsub : WeilDivisor.degree (automorphyDivisor ω n - cuspDivisor (H.map sl2zToPSL2R)) =
      WeilDivisor.degree (automorphyDivisor ω n) - Nat.card (H.map sl2zToPSL2R).CuspOrbit := by
    rw [map_sub, degree_cuspDivisor]
  have hRR := finrank_divisorSheaf_of_degree_gt
    (D := automorphyDivisor ω n - cuspDivisor (H.map sl2zToPSL2R)) <| by
    rw [hsub]
    nlinarith
  -- the floors of the weight `2 n`, as in the degree of `D_{2 n}`
  have h4 : 2 * (n : ℤ) / 4 = (2 * n / 4 : ℕ) := by omega
  have h3 : 2 * (n : ℤ) / 3 = (2 * n / 3 : ℕ) := by omega
  have h2 : 2 * (n : ℤ) / 2 = n := by omega
  rw [(cuspFormEquivDivisorSections hω hω₀ n).finrank_eq,
    ← (divisorSheafSectionsEquiv _ ⊤).finrank_eq, hRR, hsub,
    H.degree_automorphyDivisor_map_sl2zToPSL2R hω hω₀, analyticGenus_eq_genus, h4, h3, h2]
  ring

/-- **The cusp forms of weight `2` are the holomorphic differentials**: `dim S_2(H) = g`, the
genus of `X(H)`, since `D_2 - C` is a canonical divisor. -/
theorem finrank_cuspForm_map_mapGL_two :
    Module.finrank ℂ (CuspForm H 2) =
      genus (H.map sl2zToPSL2R).CompactifiedQuotient := by
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor (X := (H.map sl2zToPSL2R).CompactifiedQuotient)
  obtain ⟨ω, hω, hω₀, -⟩ := hK.exists_divisor_eq
  have hK' := isCanonicalDivisor_divisor hω hω₀
  -- Riemann–Roch for `K`: `ℓ(K) - ℓ(0) = deg K + 1 - g`
  have h := hK'.finrank_divisorSheaf_sub_finrank_divisorSheaf (D := ω.divisor)
  rw [sub_self, finrank_divisorSheaf_zero, hK'.degree_eq_two_mul_analyticGenus_sub_two,
    analyticGenus_eq_genus] at h
  -- at `n = 1` the weight `2 * 1` of the equivalence is `2` by computation
  refine LinearEquiv.finrank_eq (cuspFormEquivDivisorSections hω hω₀ 1) |>.trans ?_
  rw [automorphyDivisor_one_sub_cuspDivisor, ← (divisorSheafSectionsEquiv _ ⊤).finrank_eq]
  omega

end Dimension

end Subgroup
