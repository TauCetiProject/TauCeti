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
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Coefficient fields at every cusp

For a modular form on `Γ(N)`, a subfield `K` of `ℂ` containing the standard primitive
`N`-th root of unity contains every cusp expansion as soon as it contains the expansion at
`∞`. Expansions here use the common period `N`; the corresponding assertion for the strict
cusp widths follows by changing the variable by a positive integral power.

The translate law for Galois conjugates proves this without applying a discontinuous
automorphism to values of a holomorphic function. An automorphism fixing `K` fixes both the
expansion at `∞` and the root of unity. Thus it fixes the form, and the translate law shows
that it fixes every cusp coefficient. The fixed field of these automorphisms is `K`.

In particular, algebraicity at `∞` implies algebraicity at every cusp. Bounded denominators
for each of the finitely many distinct translates then give one nonzero integer multiple
integral at every cusp. This works in every integer weight and clears denominators above
primes dividing the level as well.

## Main results

* `ModularForm.qExpansion_slash_coeff_mem`: preservation of the coefficient field at all cusps.
* `TauCeti.ModularForm.mem_integralAtCusps_subfield_iff`: the corresponding characterization
  using strict cusp widths.
* `ModularForm.exists_nsmul_mem_integralAtCusps`: one integer clears the denominators at
  every cusp of a form with algebraic expansion at `∞`.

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

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- If the coefficients at `∞` of a form on `Γ(N)` lie in a subfield containing the
standard primitive `N`-th root of unity, then so do all the coefficients of its slashes
by `SL₂(ℤ)`, read at the common period `N`. -/
theorem qExpansion_slash_coeff_mem (f : ModularForm (Gamma N) k) (K : Subfield ℂ)
    (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K)
    (hf : ∀ n, (qExpansion N f).coeff n ∈ K) (γ : SL(2, ℤ)) (n : ℕ) :
    (qExpansion N (⇑f ∣[k] γ)).coeff n ∈ K := by
  suffices h : (qExpansion N (⇑f ∣[k] γ)).coeff n ∈ Set.range (algebraMap K ℂ) by
    obtain ⟨x, hx⟩ := h
    exact hx ▸ x.property
  refine (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ ?_
  have hfix {x : ℂ} (hx : x ∈ K) : σ x = x := σ.commutes ⟨x, hx⟩
  obtain ⟨g, hg⟩ := f.exists_qExpansion_slash_eq_map (σ := σ.toRingEquiv) (d := 1)
    (by simpa using hfix hζ)
  have hgf : g = f := by
    refine (qExpansion_inj (Nat.cast_pos.mpr (NeZero.pos N))
      (by rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _)).mp ?_
    have h := hg 1 1 (by simp)
    simp only [SlashAction.slash_one] at h
    rw [h]
    ext i
    simpa only [PowerSeries.coeff_map, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
      using hfix (hf i)
  have h := congrArg (fun F : PowerSeries ℂ ↦ F.coeff n)
    (hg γ γ (by simp only [Units.val_one, Matrix.diagonal_vec2, ← Matrix.one_fin_two,
      mul_one, one_mul]))
  simpa only [hgf, PowerSeries.coeff_map, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
    using h.symm

/-- Algebraicity of the expansion at `∞` implies algebraicity at every cusp, using the
common period `N`. The field of algebraic numbers contains the needed roots of unity. -/
theorem isAlgebraic_qExpansion_slash_coeff (f : ModularForm (Gamma N) k)
    (hf : ∀ n, IsAlgebraic ℚ ((qExpansion N f).coeff n)) (γ : SL(2, ℤ)) (n : ℕ) :
    IsAlgebraic ℚ ((qExpansion N (⇑f ∣[k] γ)).coeff n) := by
  exact mem_algebraicClosure_iff.mp (f.qExpansion_slash_coeff_mem
    (algebraicClosure ℚ ℂ).toSubfield
    (mem_algebraicClosure_iff.mpr
      (((ZMod.isPrimitiveRoot_stdAddChar_one N).isIntegral (NeZero.pos N)).tower_top
        (A := ℚ)).isAlgebraic)
    (fun n ↦ mem_algebraicClosure_iff.mpr (hf n)) γ n)

/-- A form on `Γ(N)` with algebraic coefficients at `∞` has one nonzero integer multiple
whose coefficients are algebraic integers at every cusp, including above primes dividing
`N`. The integer clears denominators simultaneously, at all indices and all cusps. -/
theorem exists_nsmul_mem_integralAtCusps (f : ModularForm (Gamma N) k)
    (hf : ∀ n, IsAlgebraic ℚ ((qExpansion N f).coeff n)) :
    ∃ D : ℕ, D ≠ 0 ∧ D • f ∈
      TauCeti.ModularForm.integralAtCusps (integralClosure ℤ ℂ).toSubring (Gamma N) k := by
  classical
  let S := Set.range fun γ : SL(2, ℤ) ↦ gammaSlashₗ γ f
  let : Fintype S := f.finite_range_gammaSlashₗ.fintype
  have hS (g : S) : ∀ n, IsAlgebraic ℚ ((qExpansion N (g : ModularForm (Gamma N) k)).coeff n) := by
    obtain ⟨γ, hγ⟩ := g.property
    rw [← hγ, coe_gammaSlashₗ]
    -- Match the two bundled actions of an integral matrix on functions.
    simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL] using
      f.isAlgebraic_qExpansion_slash_coeff hf γ
  choose D hD hint using fun g : S ↦
    (g : ModularForm (Gamma N) k).exists_integral_multiple_qExpansion_coeff_of_Gamma_le le_rfl
      (hS g)
  let E := ∏ g : S, D g
  refine ⟨E, Finset.prod_ne_zero_iff.mpr (fun g _ ↦ hD g), ?_⟩
  rw [TauCeti.ModularForm.mem_integralAtCusps_iff_qExpansion_coeff_mem le_rfl]
  intro γ n
  let g : S := ⟨gammaSlashₗ γ f, Set.mem_range_self γ⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun g : S ↦ D g) (Finset.mem_univ g)
  have hE : IsIntegral ℤ (E • (qExpansion N (g : ModularForm (Gamma N) k)).coeff n) := by
    dsimp only [E]
    rw [he, mul_comm, mul_smul]
    exact (hint g n).nsmul e
  rw [ModularForm.coe_translate, ← coe_gammaSlashₗ, map_nsmul]
  have hq := congrArg (fun F : PowerSeries ℂ ↦ F.coeff n)
    ((qExpansionAddHom (Nat.cast_pos.mpr (NeZero.pos N))
      (by rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _) k).map_nsmul
      E (gammaSlashₗ γ f))
  simpa only [qExpansionAddHom_apply, map_nsmul] using hq ▸ hE

end ModularForm

namespace TauCeti.ModularForm

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Over a subfield containing the standard primitive `N`-th root of unity, membership in
the forms whose expansions at every cusp lie in that field is detected at `∞`. -/
theorem mem_integralAtCusps_subfield_iff {K : Subfield ℂ}
    (hζ : ZMod.stdAddChar (1 : ZMod N) ∈ K) {f : ModularForm (Gamma N) k} :
    f ∈ integralAtCusps K.toSubring (Gamma N) k ↔
      ∀ n, (qExpansion N f).coeff n ∈ K := by
  rw [mem_integralAtCusps_iff_qExpansion_coeff_mem le_rfl]
  constructor
  · intro hf n
    simpa only [ModularForm.coe_translate, map_one, SlashAction.slash_one,
      Subfield.mem_toSubring] using hf 1 n
  · intro hf γ n
    rw [ModularForm.coe_translate]
    -- The integral-matrix slash and the slash by its real image use the same matrix.
    simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL]
      using f.qExpansion_slash_coeff_mem K hζ hf γ n

end TauCeti.ModularForm
