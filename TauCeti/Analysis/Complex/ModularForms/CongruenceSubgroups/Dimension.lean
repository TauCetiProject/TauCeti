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
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL
import TauCeti.NumberTheory.ModularForms.Basic

/-!
# Dimension formulas for modular forms of even weight

Let `H ≤ SL(2, ℤ)` have finite index and let `X(H)` be its modular curve, of genus `g`, with `ε₂`
and `ε₃` elliptic points of orders `2` and `3` and `ε∞` cusps. The modular forms of weight `k` on
`H` are the global sections of weight `k` of the automorphy sheaf on `X(H)`
(`Subgroup.modularFormEquivAutomorphySections`). For even `k = 2 n` these are the global sections
of `𝒪(D_k)`, of degree `k (g - 1) + ⌊k / 4⌋ ε₂ + ⌊k / 3⌋ ε₃ + (k / 2) ε∞`, and the cusp forms are
the global sections of `𝒪(D_k - C)` for the sum `C` of the cusps
(`Subgroup.cuspFormEquivDivisorSections`), a cusp form being the lift of the meromorphic function
of its section (`Subgroup.coe_cuspFormEquivDivisorSections_symm_apply`). In any
weight, an injective map from the global sections to the meromorphic functions on `X(H)`, with a
criterion for vanishing at the cusps, identifies the cusp forms with the global sections of a
divisor (`CuspForm.equivDivisorSections`); the odd weights use it too. The genus formula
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

/-! ### Modular forms as automorphy sections -/

variable {H} in
/-- **A modular form is a global automorphy section**: a modular form of weight `k` on `H` is a
global section of weight `k` of the automorphy sheaf of the lift of `H` to `SL(2, ℝ)` on
`X(H)`. -/
theorem _root_.ModularForm.isAutomorphySection {k : ℤ} (f : ModularForm H k) :
    IsAutomorphySection (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) k
      (univ : Set (H.map sl2zToPSL2R).CompactifiedQuotient) f := by
  refine isAutomorphySection_univ_iff.mpr ⟨?_, f.holo', fun D ↦
    f.bdd_at_cusps' ((isCusp_map_mapGL_iff H).mpr D.isCuspPoint)⟩
  rintro _ ⟨γ, hγ, rfl⟩ τ
  rw [Matrix.SpecialLinearGroup.map_intCastRingHom_smul, ← algebraMap_int_eq,
    Matrix.SpecialLinearGroup.mapGL_map_algebraMap]
  exact SlashInvariantForm.slash_action_eqn'' f (mem_map_of_mem _ hγ) τ

/-- **Modular forms are the global automorphy sections.** The modular forms of weight `k` on `H`
are the global sections of weight `k` of the automorphy sheaf of the lift of `H` to `SL(2, ℝ)` on
the modular curve `X(H)`: the conditions agree, the cusps of `H` in the sense of Mathlib being
the cusp points of `X(H)` (`Subgroup.isCusp_map_mapGL_iff`). -/
def modularFormEquivAutomorphySections (k : ℤ) :
    ModularForm H k ≃ₗ[ℂ]
      automorphySections (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) k
        (univ : Set (H.map sl2zToPSL2R).CompactifiedQuotient) where
  toFun f := ⟨f, mem_automorphySections_iff.mpr f.isAutomorphySection⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun F :=
    { toFun := F
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        rw [← Matrix.SpecialLinearGroup.mapGL_map_algebraMap, algebraMap_int_eq,
          Matrix.SpecialLinearGroup.slash_mapGL_eq_self_iff]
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

/-! ### Cusp forms as divisor sections -/

section CuspForm

variable {H} {k : ℤ}
  {Φ : automorphySections (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) k
      (univ : Set (H.map sl2zToPSL2R).CompactifiedQuotient) →ₗ[ℂ]
    MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient}
  {D : WeilDivisor (H.map sl2zToPSL2R).CompactifiedQuotient}
  (hΦ : Function.Injective Φ)
  (hD : LinearMap.range (divisorSections.toMeromorphic D) ≤ LinearMap.range Φ)
  (hcusp : ∀ F : automorphySections (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)))
      k (univ : Set (H.map sl2zToPSL2R).CompactifiedQuotient),
    (∀ C : (H.map sl2zToPSL2R).CuspDatum, OnePoint.IsZeroAt C.cusp F k) ↔
      Φ F ∈ LinearMap.range (divisorSections.toMeromorphic D))

variable (Φ) in
/-- A cusp form of weight `k` on `H` as the meromorphic function on `X(H)` that `Φ` attaches to
it as a global automorphy section. -/
private def cuspFormToMeromorphic :
    CuspForm H k →ₗ[ℂ] MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient :=
  Φ ∘ₗ (modularFormEquivAutomorphySections H k).toLinearMap ∘ₗ CuspForm.toModularFormₗ

variable (Φ) in
@[simp]
private theorem cuspFormToMeromorphic_apply (f : CuspForm H k) :
    cuspFormToMeromorphic Φ f =
      Φ (modularFormEquivAutomorphySections H k (f : ModularForm H k)) :=
  rfl

include hΦ in
private theorem cuspFormToMeromorphic_injective :
    Function.Injective (cuspFormToMeromorphic Φ) := by
  rw [cuspFormToMeromorphic, LinearMap.coe_comp, LinearMap.coe_comp]
  exact hΦ.comp ((LinearEquiv.injective _).comp CuspForm.toModularFormₗ_injective)

include hD hcusp in
private theorem range_cuspFormToMeromorphic :
    LinearMap.range (cuspFormToMeromorphic Φ) =
      LinearMap.range (divisorSections.toMeromorphic D) := by
  ext φ
  constructor
  · rintro ⟨f, rfl⟩
    rw [cuspFormToMeromorphic_apply]
    exact (hcusp _).mp fun C ↦ f.zero_at_cusps' ((isCusp_map_mapGL_iff H).mpr C.isCuspPoint)
  · intro hφ
    obtain ⟨F, rfl⟩ := hD hφ
    -- the modular form attached to `F` vanishes at every cusp, so it comes from a cusp form
    obtain ⟨f, hf⟩ := (ModularForm.isCuspForm_iff
      ((modularFormEquivAutomorphySections H k).symm F)).mpr fun hc ↦ by
        obtain ⟨C, rfl⟩ := ((isCusp_map_mapGL_iff H).mp hc).exists_cuspDatum_cusp_eq
        rw [coe_modularFormEquivAutomorphySections_symm]
        exact (hcusp F).mpr hφ C
    refine ⟨f, ?_⟩
    rw [cuspFormToMeromorphic_apply, ← CuspForm.toModularFormₗ_eq_coe, hf,
      LinearEquiv.apply_symm_apply]

/-- **Cusp forms as divisor sections.** Let `Φ` be an injective linear map from the global
sections of weight `k` of the automorphy sheaf on `X(H)` to the meromorphic functions on `X(H)`,
whose range contains the global sections of `𝒪(D)`, such that a section vanishes at every cusp
exactly when its image is a global section of `𝒪(D)`. Then `Φ` identifies the cusp forms of
weight `k` on `H` with the global sections of `𝒪(D)`. -/
def _root_.CuspForm.equivDivisorSections : CuspForm H k ≃ₗ[ℂ] divisorSections D ⊤ :=
  (LinearEquiv.ofInjective _ (cuspFormToMeromorphic_injective hΦ)).trans
    ((LinearEquiv.ofEq _ _ (range_cuspFormToMeromorphic hD hcusp)).trans
      (LinearEquiv.ofInjective _ (divisorSections.toMeromorphic_injective _)).symm)

/-- The global section of `𝒪(D)` attached to a cusp form `f` is, as a meromorphic function on
`X(H)`, the image under `Φ` of `f` as a global automorphy section. -/
@[simp]
theorem _root_.CuspForm.toMeromorphic_equivDivisorSections (f : CuspForm H k) :
    divisorSections.toMeromorphic D (CuspForm.equivDivisorSections hΦ hD hcusp f) =
      Φ (modularFormEquivAutomorphySections H k (f : ModularForm H k)) := by
  simp only [CuspForm.equivDivisorSections, LinearEquiv.trans_apply,
    LinearEquiv.ofInjective_symm_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply,
    cuspFormToMeromorphic_apply]

end CuspForm

/-! ### Cusp forms as sections of `𝒪(D_k - C)` -/

section CuspDivisor

variable {H} {ω : OneForm (H.map sl2zToPSL2R).CompactifiedQuotient}
  (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤) (n : ℕ) [H.FiniteIndex]

/-- **Cusp forms are the global sections of `𝒪(D_k - C)`.** For a `1`-form `ω` on `X(H)`,
meromorphic and of finite order everywhere, with `π^* ω = f(τ) dτ`, dividing by `f ^ n`
identifies the cusp forms of weight `2 n` on `H` with the global sections of
`𝒪(D_{2 n} - C)`, for the cusp divisor `C`. -/
def cuspFormEquivDivisorSections :
    CuspForm H (2 * n) ≃ₗ[ℂ]
      divisorSections (automorphyDivisor ω n - cuspDivisor (H.map sl2zToPSL2R)) ⊤ :=
  CuspForm.equivDivisorSections
    (automorphySectionsToMeromorphic_injective ω H.map_mk'_map_specialLinearGroupMap hω hω₀)
    (by
      rw [range_automorphySectionsToMeromorphic]
      exact divisorSections.range_toMeromorphic_mono (sub_le_self _ cuspDivisor_nonneg))
    (forall_isZeroAt_iff ω H.map_mk'_map_specialLinearGroupMap hω hω₀)

/-- The global section of `𝒪(D_{2 n} - C)` attached to a cusp form `F` is, as a meromorphic
function on `X(H)`, the descent of `F / f ^ n`. -/
@[simp]
theorem toMeromorphic_cuspFormEquivDivisorSections (f : CuspForm H (2 * n)) :
    divisorSections.toMeromorphic _ (cuspFormEquivDivisorSections hω hω₀ n f) =
      automorphySectionsToMeromorphic ω H.map_mk'_map_specialLinearGroupMap hω hω₀
        (modularFormEquivAutomorphySections H _ (f : ModularForm H (2 * n))) :=
  CuspForm.toMeromorphic_equivDivisorSections _ _ _ f

/-- The cusp form attached to a global section `s` of `𝒪(D_{2 n} - C)` is the lift
`(φ ∘ π) f_ω ^ n` of the meromorphic function `φ` of `s`, where `π^* ω = f_ω(τ) dτ`. -/
@[simp]
theorem coe_cuspFormEquivDivisorSections_symm_apply
    (s : divisorSections (automorphyDivisor ω n - cuspDivisor (H.map sl2zToPSL2R)) ⊤) :
    ⇑((cuspFormEquivDivisorSections hω hω₀ n).symm s) =
      meromorphicLift ω hω n (divisorSections.toMeromorphic _ s) := by
  obtain ⟨f, rfl⟩ := (cuspFormEquivDivisorSections hω hω₀ n).surjective s
  funext τ
  rw [LinearEquiv.symm_apply_apply, toMeromorphic_cuspFormEquivDivisorSections,
    meromorphicLift_def, comap_automorphySectionsToMeromorphic_mul]
  exact (MeromorphicFunction.finitePart_of_eq_coe
    (MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
      (CuspFormClass.holo f τ).continuousAt)).symm

end CuspDivisor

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
  obtain ⟨ω, hω, hω₀⟩ :=
    exists_oneForm_meromorphicAt_order_ne_top (X := (H.map sl2zToPSL2R).CompactifiedQuotient)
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
  obtain ⟨ω, hω, hω₀⟩ :=
    exists_oneForm_meromorphicAt_order_ne_top (X := (H.map sl2zToPSL2R).CompactifiedQuotient)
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
  obtain ⟨ω, hω, hω₀⟩ :=
    exists_oneForm_meromorphicAt_order_ne_top (X := (H.map sl2zToPSL2R).CompactifiedQuotient)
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
