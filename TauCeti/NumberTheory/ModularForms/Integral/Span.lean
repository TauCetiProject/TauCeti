/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.Integral.Cusps
public import TauCeti.NumberTheory.ModularForms.Integral.Trace
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.RingTheory.LaurentSeries.CoeffSubfield
import Mathlib.FieldTheory.PrimeField
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.RepresentationTheory.GaloisDescent.Coordinatewise

/-!
# Forms integral at every cusp span the modular and cusp forms

Let `K ⊆ ℂ` be a subfield containing the standard primitive `N`-th root of unity `ζ_N`, and let
`𝓞` be the ring of algebraic integers of `K`, the subring
`(integralClosure ℤ ℂ).toSubring ⊓ K.toSubring` of `ℂ`. For every group `Γ` with
`Γ(N) ≤ Γ ≤ SL₂(ℤ)` and in every weight `k`, including weight one, the modular forms on `Γ`
whose `q`-expansions at every cusp have coefficients in `𝓞`
(`TauCeti.ModularForm.integralAtCusps`) span `M_k(Γ)` over `ℂ`, and those of them that are cusp
forms span `S_k(Γ)`.

On `Γ(N)` the proof has three steps. Every automorphism of `ℂ`, continuous or not, applied to the
coefficients at `∞` of a form on `Γ(N)` gives those of another form
(`ModularForm.exists_qExpansion_eq_map`, `CuspForm.exists_qExpansion_eq_map`), so the forms with
rational coefficients at `∞` span (`LinearMap.span_setOf_apply_mem_range_algebraMap_eq_top`). A
form with rational coefficients at `∞` has all its cusp expansions in `K`
(`TauCeti.ModularForm.mem_integralAtCusps_subfield_iff`), and one nonzero integer multiple of it
has all of them integral (`ModularForm.exists_nsmul_mem_integralAtCusps`). Then the trace from
`Γ(N)` to `Γ` carries forms integral at every cusp to such forms and cusp forms to cusp forms,
while the trace of a restriction is the form times the index.

When `K` is finite over `ℚ`, for instance `K = ℚ(ζ_N)`, the ring `𝓞` is a finitely generated
`ℤ`-module (`IntermediateField.instModuleFiniteIntIntegralClosureInfToSubfield`, stated for `K`
given as an intermediate field of `ℂ / ℚ`), so the forms integral at every cusp make up a finite
free `ℤ`-module (`TauCeti.ModularForm.instFreeIntegralAtCusps`). On `Γ₁(N)` it is stable under
the diamond operators (`TauCeti.ModularForm.diamondOp_mem_integralAtCusps`) and under `Tₚ` for
primes `p ∤ N` in weight `k ≥ 1` (`TauCeti.ModularForm.heckeTNat_mem_integralAtCusps`), and by
this file its cusp forms span `S_k(Γ₁(N))`: in weight one this is the Hecke-stable lattice of
forms integral at every cusp from Deligne–Serre's Proposition 2.7.

## Main results

* `TauCeti.ModularForm.span_setOf_forall_exists_ratCast_eq_eq_top_Gamma`,
  `TauCeti.CuspForm.span_setOf_forall_exists_ratCast_eq_eq_top_Gamma`: the modular forms,
  respectively cusp forms, on `Γ(N)` with rational coefficients at `∞` span `M_k(Γ(N))`,
  respectively `S_k(Γ(N))`.
* `TauCeti.IsWeakForm.mem_span_setOf_laurentQExpansion_mem_coeffSubfield_bot`: every weak form on
  `Γ(N)` is a `ℂ`-linear combination of weak forms with rational expansions at `∞`.
* `TauCeti.ModularForm.span_integralAtCusps_Gamma_eq_top`,
  `TauCeti.ModularForm.span_integralAtCusps_eq_top`: the forms on `Γ(N)`, and on any
  `Γ ⊇ Γ(N)`, integral at every cusp over `𝓞` span `M_k(Γ)`.
* `TauCeti.ModularForm.span_integralAtCusps_inter_cuspFormSubmodule_Gamma`,
  `TauCeti.ModularForm.span_integralAtCusps_inter_cuspFormSubmodule`: the cusp forms among them
  span `S_k(Γ)`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Proposition 2.7 and Remarque 2.8.
* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Theorem 3.52 and §6.2, for the rationality of the expansions of forms on
  `Γ(N)` and the action of `Aut(ℂ)` on them.
-/

public section

open Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.ModularForm

variable {N : ℕ} [NeZero N] {K : Subfield ℂ} {k : ℤ}

variable (N k) in
/-- **Rational spanning on `Γ(N)`.** The modular forms on `Γ(N)` whose `q`-expansion
coefficients at `∞`, read at the period `N`, are rational span `M_k(Γ(N))` over `ℂ`. -/
theorem span_setOf_forall_exists_ratCast_eq_eq_top_Gamma :
    Submodule.span ℂ {f : _root_.ModularForm Γ(N) k |
      ∀ n : ℕ, ∃ r : ℚ, (r : ℂ) = (qExpansion N f).coeff n} = ⊤ := by
  let φ : _root_.ModularForm Γ(N) k →ₗ[ℂ] ℕ → ℂ :=
    LinearMap.pi fun n ↦ (PowerSeries.coeff n).comp
      (TauCeti.ModularForm.qExpansionLinearMap (Nat.cast_pos.mpr (NeZero.pos N))
        (by simp [AddSubgroup.mem_zmultiples]) k)
  have hφ (f : _root_.ModularForm Γ(N) k) (n : ℕ) : φ f n = (qExpansion N f).coeff n := by
    simp [φ]
  have h := φ.span_setOf_apply_mem_range_algebraMap_eq_top (K := ℚ) fun τ f ↦ by
    obtain ⟨g, hg⟩ := f.exists_qExpansion_eq_map τ.toRingEquiv
    exact ⟨g, funext fun n ↦ by
      rw [hφ, hφ, hg, PowerSeries.coeff_map, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]⟩
  simpa only [hφ, Set.mem_range, eq_ratCast] using h

omit [NeZero N] in
/-- **Rational spanning of weak forms on `Γ(N)`.** Every weak form of weight `k` on `Γ(N)` is a
`ℂ`-linear combination of weak forms of weight `k` on `Γ(N)` whose Laurent expansions at `∞`, read
at the period `N`, have rational coefficients. -/
theorem _root_.TauCeti.IsWeakForm.mem_span_setOf_laurentQExpansion_mem_coeffSubfield_bot
    {f : ℍ → ℂ} (hf : IsWeakForm (Gamma N) k f) :
    f ∈ Submodule.span ℂ {g : ℍ → ℂ | IsWeakForm (Gamma N) k g ∧
      UpperHalfPlane.laurentQExpansion N g ∈ LaurentSeries.coeffSubfield ⊥} := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- at the period `0` the expansion is a constant `f τ₀`, which is `0` or can be scaled to `1`
    simp only [Nat.cast_zero, UpperHalfPlane.laurentQExpansion_of_nonpos le_rfl,
      LaurentSeries.C_mem_coeffSubfield]
    by_cases hc : f (Classical.choice inferInstance) = 0
    · exact Submodule.subset_span ⟨hf, hc ▸ zero_mem _⟩
    · rw [← smul_inv_smul₀ hc f]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hf.smul _, by simp [hc]⟩)
  have : NeZero N := ⟨hN⟩
  obtain ⟨m, F, hF⟩ := isWeakForm_iff_exists_modularForm_coe_eq_mul_discriminant_pow.mp hf
  have hΔ : IsWeakForm (Gamma N) (12 * (-m : ℤ)) fun τ ↦ discriminant τ ^ (-m : ℤ) :=
    (isWeakForm_discriminant_zpow _).mono le_top
  -- multiplication by `Δ⁻ᵐ` maps the modular forms of weight `k + 12 m` to weak forms of weight `k`
  let φ : _root_.ModularForm Γ(N) (k + 12 * m) →ₗ[ℂ] ℍ → ℂ :=
    { toFun := fun G ↦ ⇑G * fun τ ↦ discriminant τ ^ (-m : ℤ)
      map_add' := fun G G' ↦ by rw [FunLike.coe_add, add_mul]
      map_smul' := fun c G ↦ by simp }
  have hφF : φ F = f := funext fun τ ↦ by simp [φ, hF, discriminant_ne_zero τ]
  have hle : (⊤ : Submodule ℂ (_root_.ModularForm Γ(N) (k + 12 * m))).map φ ≤
      Submodule.span ℂ {g : ℍ → ℂ | IsWeakForm (Gamma N) k g ∧
        UpperHalfPlane.laurentQExpansion N g ∈ LaurentSeries.coeffSubfield ⊥} := by
    rw [← span_setOf_forall_exists_ratCast_eq_eq_top_Gamma, Submodule.map_span_le]
    refine fun G hG ↦ Submodule.subset_span ⟨?_, ?_⟩
    · simpa [φ] using (ModularFormClass.isWeakForm (Γ := Gamma N) G).mul hΔ
    · have hGan : AnalyticAt ℂ (cuspFunction N G) 0 := by
        simpa using ModularFormClass.analyticAt_cuspFunction_slash (Γ := Gamma N) G 1
      rw [LinearMap.coe_mk, AddHom.coe_mk, UpperHalfPlane.laurentQExpansion_mul hGan.meromorphicAt
        hΔ.meromorphicAt_cuspFunction_level, UpperHalfPlane.laurentQExpansion_of_analyticAt hGan]
      refine mul_mem (LaurentSeries.coe_mem_coeffSubfield.mpr fun n ↦ ?_)
        (LaurentSeries.mem_coeffSubfield_iff_mem_coeffSubring.mpr
          (laurentQExpansion_discriminant_zpow_mem_coeffSubring _ _))
      simpa [Subfield.bot_eq_of_charZero] using hG n
  exact hφF ▸ hle (Submodule.mem_map_of_mem Submodule.mem_top)

end TauCeti.ModularForm

namespace TauCeti.CuspForm

variable (N : ℕ) [NeZero N] (k : ℤ)

/-- **Rational spanning of cusp forms on `Γ(N)`.** The cusp forms on `Γ(N)` whose `q`-expansion
coefficients at `∞`, read at the period `N`, are rational span `S_k(Γ(N))` over `ℂ`. -/
theorem span_setOf_forall_exists_ratCast_eq_eq_top_Gamma :
    Submodule.span ℂ {f : CuspForm Γ(N) k |
      ∀ n : ℕ, ∃ r : ℚ, (r : ℂ) = (qExpansion N f).coeff n} = ⊤ := by
  let φ : CuspForm Γ(N) k →ₗ[ℂ] ℕ → ℂ := LinearMap.pi fun n ↦
    CuspForm.qExpansionCoeffₗ (Nat.cast_pos.mpr (NeZero.pos N))
      (by simp [AddSubgroup.mem_zmultiples]) k n
  have hφ (f : CuspForm Γ(N) k) (n : ℕ) : φ f n = (qExpansion N f).coeff n := by
    simp [φ]
  have h := φ.span_setOf_apply_mem_range_algebraMap_eq_top (K := ℚ) fun τ f ↦ by
    obtain ⟨g, hg⟩ := f.exists_qExpansion_eq_map τ.toRingEquiv
    exact ⟨g, funext fun n ↦ by
      rw [hφ, hφ, hg, PowerSeries.coeff_map, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]⟩
  simpa only [hφ, Set.mem_range, eq_ratCast] using h

end TauCeti.CuspForm

namespace TauCeti.ModularForm

variable {N : ℕ} [NeZero N] {K : Subfield ℂ} {k : ℤ}

/-- **Integral spanning on `Γ(N)`.** For a subfield `K ⊆ ℂ` containing the standard primitive
`N`-th root of unity, the modular forms on `Γ(N)` whose expansions at every cusp have coefficients
algebraic integers in `K` span `M_k(Γ(N))` over `ℂ`, in every weight `k`. -/
theorem span_integralAtCusps_Gamma_eq_top (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K) :
    Submodule.span ℂ (integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ(N) k :
      Set (_root_.ModularForm Γ(N) k)) = ⊤ := by
  rw [eq_top_iff, ← span_setOf_forall_exists_ratCast_eq_eq_top_Gamma N k, Submodule.span_le]
  intro f hf
  obtain ⟨D, hD, hDf⟩ := exists_nsmul_mem_integralAtCusps_inf_of_ratCast le_rfl hζ hf
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  rw [SetLike.mem_coe, ← inv_smul_smul₀ hD' f, Nat.cast_smul_eq_nsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hDf)

/-- **Integral spanning of cusp forms on `Γ(N)`.** For a subfield `K ⊆ ℂ` containing the standard
primitive `N`-th root of unity, the cusp forms on `Γ(N)` whose expansions at every cusp have
coefficients algebraic integers in `K` span `S_k(Γ(N))` over `ℂ`, in every weight `k`. -/
theorem span_integralAtCusps_inter_cuspFormSubmodule_Gamma
    (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K) :
    Submodule.span ℂ ((integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ(N) k :
      Set (_root_.ModularForm Γ(N) k)) ∩ cuspFormSubmodule Γ(N) k) = cuspFormSubmodule Γ(N) k := by
  refine le_antisymm (Submodule.span_le.mpr fun f hf ↦ hf.2) ?_
  rintro _ ⟨g, rfl⟩
  have hle : (Submodule.span ℂ {f : CuspForm Γ(N) k |
      ∀ n : ℕ, ∃ r : ℚ, (r : ℂ) = (qExpansion N f).coeff n}).map CuspForm.toModularFormₗ ≤
      Submodule.span ℂ ((integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ(N) k :
        Set (_root_.ModularForm Γ(N) k)) ∩ cuspFormSubmodule Γ(N) k) := by
    rw [Submodule.map_span_le]
    intro f hf
    -- `f` and its image in `M_k(Γ(N))` have the same underlying function
    have hcoe : ⇑(CuspForm.toModularFormₗ f) = ⇑f := funext (CuspForm.toModularFormₗ_apply f)
    obtain ⟨D, hD, hDf⟩ := exists_nsmul_mem_integralAtCusps_inf_of_ratCast le_rfl hζ
      (f := CuspForm.toModularFormₗ f) (by simpa only [hcoe, Set.mem_ofPred_eq] using hf)
    have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD
    rw [← inv_smul_smul₀ hD' (CuspForm.toModularFormₗ f), Nat.cast_smul_eq_nsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨hDf, nsmul_mem (LinearMap.mem_range_self _ f) D⟩)
  refine hle (Submodule.mem_map_of_mem ?_)
  rw [TauCeti.CuspForm.span_setOf_forall_exists_ratCast_eq_eq_top_Gamma N k]
  exact Submodule.mem_top

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

/-- **Forms integral at every cusp span `M_k(Γ)`.** For `Γ(N) ≤ Γ ≤ SL₂(ℤ)` and a subfield
`K ⊆ ℂ` containing the standard primitive `N`-th root of unity, the modular forms on `Γ` whose
expansions at every cusp have coefficients algebraic integers in `K` span `M_k(Γ)` over `ℂ`, in
every weight `k`, including weight one. -/
theorem span_integralAtCusps_eq_top (hΓ : Gamma N ≤ Γ) (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K) :
    Submodule.span ℂ (integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ k :
      Set (_root_.ModularForm Γ k)) = ⊤ :=
  span_integralAtCusps_eq_top_of_Gamma hΓ (span_integralAtCusps_Gamma_eq_top hζ)

/-- **Cusp forms integral at every cusp span `S_k(Γ)`.** For `Γ(N) ≤ Γ ≤ SL₂(ℤ)` and a subfield
`K ⊆ ℂ` containing the standard primitive `N`-th root of unity, the cusp forms on `Γ` whose
expansions at every cusp have coefficients algebraic integers in `K` span `S_k(Γ)` over `ℂ`, in
every weight `k`, including weight one. -/
theorem span_integralAtCusps_inter_cuspFormSubmodule (hΓ : Gamma N ≤ Γ)
    (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K) :
    Submodule.span ℂ ((integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ k :
      Set (_root_.ModularForm Γ k)) ∩ cuspFormSubmodule Γ k) = cuspFormSubmodule Γ k := by
  refine le_antisymm (Submodule.span_le.mpr fun f hf ↦ hf.2) fun f hf ↦ ?_
  have hres := restrict_mem_cuspFormSubmodule (Subgroup.map_mono hΓ) hf
  rw [← span_integralAtCusps_inter_cuspFormSubmodule_Gamma hζ] at hres
  have hle : (Submodule.span ℂ
      ((integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ(N) k :
        Set (_root_.ModularForm Γ(N) k)) ∩ cuspFormSubmodule Γ(N) k)).map
        (traceₗ (Γ : Subgroup (GL (Fin 2) ℝ))) ≤
      Submodule.span ℂ ((integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ k :
        Set (_root_.ModularForm Γ k)) ∩ cuspFormSubmodule Γ k) := by
    rw [Submodule.map_span_le]
    exact fun g hg ↦ Submodule.subset_span
      ⟨traceₗ_mem_integralAtCusps hΓ hg.1, traceₗ_mem_cuspFormSubmodule hg.2⟩
  have htr := hle (Submodule.mem_map_of_mem hres)
  rw [traceₗ_restrict] at htr
  have hidx : (((Gamma N : Subgroup (GL (Fin 2) ℝ))).relIndex Γ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero
  rw [← inv_smul_smul₀ hidx f]
  exact Submodule.smul_mem _ _ htr

end TauCeti.ModularForm
