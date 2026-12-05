/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.Newforms.OldGaloisConjugate
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Galois conjugates of newforms

Every automorphism of ℂ carries the positive-index Fourier coefficients of a newform to those
of a newform of the same level and weight. For embeddings of its coefficient field into ℂ,
`Newforms.Embedding.Realization` gives the unique such newform and the induced nebentypus.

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
-/

public section

open UpperHalfPlane TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

private theorem heckeTCuspNat_eq_smul_of_qExpansion_eq_map (s : ℂ →+* ℂ) (f : Newform N k)
    {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hχ : F ∈ cuspFormCharSpace k ((Units.map (s : ℂ →* ℂ)).comp f.χ))
    (hQ : qExpansion 1 F = PowerSeries.map s (qExpansion 1 f.toCuspForm)) {p : ℕ} (hp : p.Prime) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) F = s ((qExpansion 1 f.toCuspForm).coeff p) • F := by
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp hχ]
  intro m
  have h : (qExpansion 1 f.toCuspForm).coeff (p * m) =
      (qExpansion 1 f.toCuspForm).coeff p * (qExpansion 1 f.toCuspForm).coeff m -
        if p ∣ m then (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) ^ (k - 1) *
          (qExpansion 1 f.toCuspForm).coeff (m / p) else 0 :=
    (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom hp
      f.mem_charSpace _).mp (f.heckeTCuspNat_eq_qExpansion_coeff_smul hp) m
  simp only [hQ, PowerSeries.coeff_map, h, MulChar.ofUnitHom_comp_unitsMap,
    MulChar.ringHomComp_apply]
  split_ifs <;> simp

/-- Applying a complex automorphism to the Fourier coefficients of a newform yields a newform
of the same level and weight. -/
theorem exists_newform_qExpansion_coeff_eq_map (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ g : Newform N k, ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
      σ ((qExpansion 1 f.toCuspForm).coeff n) := by
  have h1 := one_mem_strictPeriods_Gamma1_map N
  obtain ⟨F, hd⟩ := f.toCuspForm.exists_qExpansion_diamondOpCusp_eq_map σ
  have hQ := qExpansion_eq_map_of_diamondOpCusp_eq_map hd
  have hχ := mem_cuspFormCharSpace_of_qExpansion_diamond_eq_map (σ : ℂ →+* ℂ) f.mem_charSpace hd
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
        k _ hp ⟨F, hχ⟩).trans (heckeTCuspNat_eq_smul_of_qExpansion_eq_map σ f hχ hQ hp)⟩
  have hg : g.toCuspForm = F := EigenformAwayFromLevel.ofForallPrime_toCuspForm _ _ _
  have hnew : g.toCuspForm ∈ cuspFormsNew N k :=
    g.conductor_eq_self_iff_mem_cuspFormsNew.mp <| by
      by_contra h
      exact hold (hg ▸ g.conductor_ne_self_iff_mem_cuspFormsOld.mp h)
  have hF₁ : (qExpansion 1 g.toCuspForm).coeff 1 = 1 := by simp [hg, hQ, f.isNorm]
  let G : Newform N k := ⟨g, hnew, hF₁⟩
  have hGF : G.toCuspForm = F := hg
  exact ⟨G, fun n ↦ by simp [hGF, hQ]⟩

end HeckeRing.GL2.Newform
