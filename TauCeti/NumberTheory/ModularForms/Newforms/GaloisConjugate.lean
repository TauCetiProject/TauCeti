/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.HeckeSlash.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.Newforms.OldGaloisConjugate

/-!
# Galois conjugates of newforms

Let `σ` be an automorphism of `ℂ`, continuous or not. The conjugate of a newform `f` of level
`N`, weight `k` and nebentypus `χ` is again a newform, of the same level and weight, with
nebentypus `σ ∘ χ` and the `q`-expansion of `f` with `σ` applied to every coefficient
(Diamond–Shurman, §6.5). For embeddings of its coefficient field into ℂ,
`Newforms.Embedding.Realization` gives the unique such newform and the induced nebentypus.

The conjugate `g` of `f ∈ S_k(N, χ)` lies in `S_k(N, σ ∘ χ)`
(`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_eq_map`), and `σ` carries `Tₚ f = aₚ(f) f`
to `Tₚ g = σ(aₚ(f)) g` at every prime
(`HeckeRing.GL2.heckeTCuspNat_eq_smul_iff_of_qExpansion_eq_map`).
The conjugate is not old, since conjugating an oldform back by `σ⁻¹` gives an oldform, so it is
new and normalized.

## Main results

* `HeckeRing.GL2.Newform.exists_χ_eq_and_qExpansion_eq_map`: the conjugate of a newform is a
  newform of the same level with nebentypus `σ ∘ χ`.
* `HeckeRing.GL2.Newform.exists_newform_qExpansion_coeff_eq_map`: the positive-index Fourier
  coefficients of a conjugate newform.

## Provenance

The character-space argument, the oldspace argument and the Hecke recurrence follow David Kurniadi
Angdinata in [LeanBridge](https://github.com/CBirkbeck/LeanBridge), Apache-2.0, commit `ac7c63720660`,
in `LeanBridge/ForMathlib/NumberTheory/ModularForms/GaloisAction/Gamma1.lean` and
`LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/GaloisConjugateExists.lean`.
Xiangmiao Yin adapted these proofs to the native newspace and coefficient-field API. We use
the diamond-compatible conjugation theorem on cusp forms at level Γ₁(N) from
[David Roe’s formalization](https://github.com/TauCetiProject/TauCeti/commit/65971fdc).
For realization and uniqueness, see also LeanBridge's
`Newform/GaloisActionOnNewforms.lean` and `Newform/Embedding.lean`.

## References

* P. Deligne and J.-P. Serre, [*Formes modulaires de poids 1*](https://doi.org/10.24033/asens.1277),
  §2.7.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §6.5.
-/

public section

open UpperHalfPlane TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The Galois conjugate of a newform is a newform** (Diamond–Shurman, §6.5). For a
newform `f` of level `N`, weight `k` and nebentypus `χ`, and an automorphism `σ` of `ℂ`, there is a
newform `g` of the same level and weight with nebentypus `σ ∘ χ` whose `q`-expansion is that of
`f` with `σ` applied to every coefficient. -/
theorem exists_χ_eq_and_qExpansion_eq_map (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ g : Newform N k, g.χ = (Units.map σ.toMonoidHom).comp f.χ ∧
      qExpansion 1 g.toCuspForm = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f.toCuspForm) := by
  have h1 := one_mem_strictPeriods_Gamma1_map N
  obtain ⟨F, hχ, hQ⟩ := exists_mem_cuspFormCharSpace_qExpansion_eq_map f.mem_charSpace σ
  have hold : F ∉ cuspFormsOld N k := by
    intro hF
    obtain ⟨x, hx, hQx⟩ := exists_mem_cuspFormsOld_qExpansion_eq_map σ.symm hF
    have hcancel : qExpansion 1 x = qExpansion 1 f.toCuspForm := by
      rw [hQx, hQ, ← RingHom.comp_apply, ← PowerSeries.map_comp, RingEquiv.symm_comp]
      exact congrFun PowerSeries.map_id _
    have hxf := CuspForm.qExpansion_injective one_pos h1 hcancel
    exact f.ne_zero <| Submodule.disjoint_def.mp (disjoint_cuspFormsOld_cuspFormsNew N k) _
      (hxf ▸ hx) f.isNew
  let g := EigenformAwayFromLevel.ofForallPrime hχ
    (fun h ↦ hold (h ▸ Submodule.zero_mem _)) fun p hp _ ↦
      ⟨_, Subtype.ext <| (coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0
        k _ hp ⟨F, hχ⟩).trans ((heckeTCuspNat_eq_smul_iff_of_qExpansion_eq_map f.mem_charSpace hQ
          hp _).mpr (f.heckeTCuspNat_eq_qExpansion_coeff_smul hp))⟩
  have hg : g.toCuspForm = F := EigenformAwayFromLevel.ofForallPrime_toCuspForm _ _ _
  have hnew : g.toCuspForm ∈ cuspFormsNew N k :=
    g.conductor_eq_self_iff_mem_cuspFormsNew.mp <| by
      by_contra h
      exact hold (hg ▸ g.conductor_ne_self_iff_mem_cuspFormsOld.mp h)
  have hF₁ : (qExpansion 1 g.toCuspForm).coeff 1 = 1 := by simp [hg, hQ, f.isNorm]
  exact ⟨⟨g, hnew, hF₁⟩, EigenformAwayFromLevel.ofForallPrime_χ _ _ _, hg ▸ hQ⟩

/-- Applying a complex automorphism to the Fourier coefficients of a newform yields a newform
of the same level and weight. -/
theorem exists_newform_qExpansion_coeff_eq_map (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ g : Newform N k, ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
      σ ((qExpansion 1 f.toCuspForm).coeff n) := by
  obtain ⟨g, -, hg⟩ := f.exists_χ_eq_and_qExpansion_eq_map σ
  exact ⟨g, fun n ↦ by simp [hg]⟩

end HeckeRing.GL2.Newform
