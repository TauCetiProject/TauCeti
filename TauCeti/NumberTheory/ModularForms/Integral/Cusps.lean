/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Integral.Basic
public import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.CuspComplementDescent
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Coefficient fields and denominators at every cusp

For a modular form on a group containing `Γ(N)`, a subfield `K` of `ℂ` containing the standard
primitive `N`-th root of unity contains every cusp expansion as soon as it contains the
expansion at `∞` (`ModularForm.qExpansion_slash_coeff_mem`, proved from the translate law for
Galois conjugates). Here this is restated with the native strict-width cusp expansions of
`TauCeti.ModularForm.integralAtCusps`.

In particular, algebraicity at `∞` implies algebraicity at every cusp. Bounded denominators
for each of the finitely many distinct translates then give one nonzero integer multiple
integral at every cusp. This works in every integer weight and clears denominators above
primes dividing the level as well.

## Main results

* `TauCeti.ModularForm.mem_integralAtCusps_subfield_iff`: membership in the forms with all cusp
  expansions in a subfield containing `ζ_N` is detected at `∞`.
* `ModularForm.exists_nsmul_mem_integralAtCusps`: one integer clears the denominators at
  every cusp of a form with algebraic expansion at `∞`.
* `TauCeti.ModularForm.exists_nsmul_mem_integralAtCusps_inf`: one integer clears denominators
  inside a coefficient field containing `ζ_N`.
* `TauCeti.ModularForm.exists_nsmul_mem_integralAtCusps_inf_of_ratCast`: the specialization to
  forms with rational coefficients at `∞`.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*,
  §§6.1–6.2, for the Galois action on Fourier expansions and its translate law.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Proposition 2.7 and
  Remarque 2.8, for the use of cusp expansions in integral lattices.
-/

public section

open CongruenceSubgroup UpperHalfPlane TauCeti.ModularForm
open scoped MatrixGroups ModularForm

namespace ModularForm

variable {N : ℕ} [NeZero N] {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic] {k : ℤ}

/-- A form on a group containing `Γ(N)` with algebraic coefficients at `∞` has one nonzero
integer multiple whose coefficients are algebraic integers at every cusp, including above primes
dividing `N`. The integer clears denominators simultaneously, at all indices and all cusps. -/
theorem exists_nsmul_mem_integralAtCusps (f : ModularForm Γ k)
    (hΓ : (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hf : ∀ n, IsAlgebraic ℚ ((qExpansion N f).coeff n)) :
    ∃ D : ℕ, D ≠ 0 ∧ D • f ∈
      TauCeti.ModularForm.integralAtCusps (integralClosure ℤ ℂ).toSubring Γ k := by
  classical
  -- Work on `Γ(N)` with the restriction of `f`, which has the same underlying function.
  let f' := restrict hΓ f
  have hS := f'.finite_range_gammaSlashₗ
  -- The coefficientwise algebraic integers, as a submodule of coefficient sequences.
  let P : Submodule ℕ (ℕ → ℂ) :=
    Submodule.pi Set.univ fun _ ↦ (integralClosure ℤ ℂ).toSubmodule.restrictScalars ℕ
  obtain ⟨E, hE0, hE⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem P hS.toFinset
    (v := fun g n ↦ (qExpansion N (g : ModularForm (Gamma N) k)).coeff n) fun g hg ↦ by
      obtain ⟨γ, rfl⟩ := hS.mem_toFinset.mp hg
      obtain ⟨D, hD, hint⟩ :=
        (gammaSlashₗ γ f').exists_integral_multiple_qExpansion_coeff_of_Gamma_le le_rfl
          fun n ↦ by
            -- `SL_slash`: slashing by `γ` is slashing by its real image `mapGL ℝ γ`.
            rw [coe_gammaSlashₗ, coe_restrict, show ⇑f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ =
              ⇑f ∣[k] γ from (SL_slash _ γ).symm]
            exact f.isAlgebraic_qExpansion_slash_coeff hΓ hf γ n
      exact ⟨D, hD, Submodule.mem_pi.mpr fun n _ ↦ hint n⟩
  refine ⟨E, hE0, (TauCeti.ModularForm.restrict_mem_integralAtCusps_iff hΓ).mp ?_⟩
  rw [TauCeti.ModularForm.mem_integralAtCusps_iff_qExpansion_coeff_mem le_rfl]
  intro γ n
  have hE := Submodule.mem_pi.mp (hE _ (hS.mem_toFinset.mpr (Set.mem_range_self γ))) n
    (Set.mem_univ n)
  -- Restriction keeps the underlying function, so it commutes with integer multiples.
  have hres : restrict hΓ (E • f) = E • f' := ModularForm.ext fun _ ↦ by simp [f']
  rw [ModularForm.coe_translate, hres, ← coe_gammaSlashₗ, map_nsmul]
  have hq := congrArg (fun F : PowerSeries ℂ ↦ F.coeff n)
    ((qExpansionAddHom (Nat.cast_pos.mpr (NeZero.pos N))
      (by rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _) k).map_nsmul
      E (gammaSlashₗ γ f'))
  simp only [Pi.smul_apply, Submodule.restrictScalars_mem, Subalgebra.mem_toSubmodule] at hE
  simpa only [qExpansionAddHom_apply, map_nsmul, Subalgebra.mem_toSubring] using hq ▸ hE

end ModularForm

namespace TauCeti.ModularForm

variable {N : ℕ} [NeZero N] {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic] {k : ℤ}

/-- For a group containing `Γ(N)`, over a subfield containing the standard primitive `N`-th root
of unity, membership in the forms whose expansions at every cusp lie in that field is detected
at `∞`. -/
theorem mem_integralAtCusps_subfield_iff (hΓ : (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    {K : Subfield ℂ} (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K) {f : ModularForm Γ k} :
    f ∈ integralAtCusps K.toSubring Γ k ↔
      ∀ n, (qExpansion N f).coeff n ∈ K := by
  rw [mem_integralAtCusps_iff_qExpansion_coeff_mem hΓ]
  constructor
  · intro hf n
    simpa only [ModularForm.coe_translate, map_one, SlashAction.slash_one,
      Subfield.mem_toSubring] using hf 1 n
  · intro hf γ n
    -- `SL_slash`: slashing by `γ` is slashing by its real image `mapGL ℝ γ`.
    rw [ModularForm.coe_translate, show ⇑f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      ⇑f ∣[k] γ from (ModularForm.SL_slash _ γ).symm]
    simpa only [Subfield.mem_toSubring] using f.qExpansion_slash_coeff_mem hΓ K hζ hf γ n

variable {K : Subfield ℂ}

/-- **Clearing denominators inside a coefficient field.** Let `K ⊆ ℂ` be a subfield containing the
standard primitive `N`-th root of unity. A form on a group containing `Γ(N)` whose coefficients at
`∞`, read at the period `N`, are algebraic and lie in `K` has a nonzero integer multiple whose
expansions at every cusp have coefficients algebraic integers in `K`. -/
theorem exists_nsmul_mem_integralAtCusps_inf {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    [Γ.IsArithmetic] (hΓ : (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K) {f : _root_.ModularForm Γ k}
    (hfK : ∀ n, (qExpansion N f).coeff n ∈ K)
    (hfa : ∀ n, IsAlgebraic ℚ ((qExpansion N f).coeff n)) :
    ∃ D : ℕ, D ≠ 0 ∧
      D • f ∈ integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ k := by
  obtain ⟨D, hD, hDf⟩ := _root_.ModularForm.exists_nsmul_mem_integralAtCusps f hΓ hfa
  refine ⟨D, hD, ?_⟩
  rw [integralAtCusps_inf]
  exact ⟨hDf, nsmul_mem ((mem_integralAtCusps_subfield_iff hΓ hζ).mpr hfK) D⟩

/-- A form on `Γ ⊇ Γ(N)` whose coefficients at `∞`, read at the period `N`, are rational has a
nonzero integer multiple with all its cusp expansions in the algebraic integers of `K`. -/
theorem exists_nsmul_mem_integralAtCusps_inf_of_ratCast {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetOne] [Γ.IsArithmetic] (hΓ : (Gamma N : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K) {f : _root_.ModularForm Γ k}
    (hf : ∀ n : ℕ, ∃ r : ℚ, (r : ℂ) = (qExpansion N f).coeff n) :
    ∃ D : ℕ, D ≠ 0 ∧
      D • f ∈ integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓ K.toSubring) Γ k := by
  refine exists_nsmul_mem_integralAtCusps_inf hΓ hζ (fun n ↦ ?_) fun n ↦ ?_
  · obtain ⟨r, hr⟩ := hf n
    exact hr ▸ SubfieldClass.ratCast_mem K r
  · obtain ⟨r, hr⟩ := hf n
    rw [← hr, ← eq_ratCast (algebraMap ℚ ℂ)]
    exact isAlgebraic_algebraMap r

end TauCeti.ModularForm
