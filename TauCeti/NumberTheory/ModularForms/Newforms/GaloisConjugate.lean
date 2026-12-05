/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.SelfDual
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField

/-!
# Galois conjugates of newforms

Applying an automorphism of ℂ to the Fourier coefficients of a newform gives a newform
of the same level and weight. The prime Hecke recurrence gives the conjugate eigenvalues.
Conjugation preserves the old subspace because it commutes with level-raising. The conjugate
therefore has conductor equal to the original level. The coefficient field is a number field,
so each embedding extends to an automorphism of ℂ. The positive
Fourier coefficients determine both the resulting newform and its nebentypus.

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

variable {N : ℕ} {k : ℤ}

private theorem mem_cuspFormCharSpace_of_qExpansion_diamond_eq_map (σ : ℂ →+* ℂ)
    {χ : (ZMod N)ˣ →* ℂˣ}
    {f F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    (hd : ∀ d : (ZMod N)ˣ, qExpansion 1 (diamondOpCusp k d F) =
      PowerSeries.map σ (qExpansion 1 (diamondOpCusp k d f))) :
    F ∈ cuspFormCharSpace k ((Units.map (σ : ℂ →* ℂ)).comp χ) := by
  rw [mem_cuspFormCharSpace_iff]
  intro d
  have h1 := one_mem_strictPeriods_Gamma1_map N
  refine CuspForm.qExpansion_injective one_pos h1 ?_
  have hQ : qExpansion 1 F = PowerSeries.map σ (qExpansion 1 f) := by
    simpa only [diamondOpCusp_one, LinearMap.id_apply] using hd 1
  have h := hd d
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d hf, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos h1, PowerSeries.smul_eq_C_mul, map_mul,
    PowerSeries.map_C, ← hQ, ← PowerSeries.smul_eq_C_mul] at h
  beta_reduce
  rw [diamondOpCuspHom_apply, h, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1]
  rfl

variable [NeZero N]

/-- Conjugation preserves the span of the images of the level-raising maps. -/
private theorem exists_mem_cuspFormsOld_qExpansion_eq_map (σ : ℂ ≃+* ℂ)
    {x : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hx : x ∈ cuspFormsOld N k) :
    ∃ x' ∈ cuspFormsOld N k, qExpansion 1 x' = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 x) := by
  have h1 := one_mem_strictPeriods_Gamma1_map N
  let V : Submodule ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    { carrier := {x | ∃ x' ∈ cuspFormsOld N k,
        qExpansion 1 x' = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 x)}
      add_mem' := by
        rintro a b ⟨a', ha', hQa⟩ ⟨b', hb', hQb⟩
        refine ⟨a' + b', add_mem ha' hb', ?_⟩
        rw [FunLike.coe_add, FunLike.coe_add, ModularForm.qExpansion_add one_pos h1,
          ModularForm.qExpansion_add one_pos h1, hQa, hQb, map_add]
      zero_mem' := ⟨0, zero_mem _, by simp [qExpansion_zero]⟩
      smul_mem' := by
        rintro c a ⟨a', ha', hQa⟩
        refine ⟨(σ : ℂ →+* ℂ) c • a', Submodule.smul_mem _ _ ha', ?_⟩
        rw [FunLike.coe_smul, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos h1,
          ModularForm.qExpansion_smul one_pos h1, hQa, PowerSeries.smul_eq_C_mul,
          PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.map_C] }
  refine cuspFormsOld_le (V := V) (fun M d h hM g ↦ ?_) hx
  have : NeZero d := NeZero.of_dvd (dvd_of_mul_right_dvd h)
  have : NeZero M := NeZero.of_dvd (dvd_of_mul_left_dvd h)
  obtain ⟨g', hd⟩ := g.exists_qExpansion_diamondOpCusp_eq_map σ
  have hg' : qExpansion 1 g' = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 g) := by
    simpa only [diamondOpCusp_one, LinearMap.id_apply] using hd 1
  refine ⟨CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h) g',
    levelRaise_mem_cuspFormsOld h hM k g', ?_⟩
  rw [CuspForm.qExpansion_levelRaise (one_mem_strictPeriods_Gamma1_map M),
    CuspForm.qExpansion_levelRaise (one_mem_strictPeriods_Gamma1_map M), hg',
    PowerSeries.map_expand]

private theorem ofUnitHom_comp_units_map_apply (s : ℂ →+* ℂ)
    (χ : (ZMod N)ˣ →* ℂˣ) (x : ZMod N) :
    (MulChar.ofUnitHom ((Units.map (s : ℂ →* ℂ)).comp χ) : DirichletCharacter ℂ N) x =
      s ((MulChar.ofUnitHom χ : DirichletCharacter ℂ N) x) := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    rw [MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    rfl
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx, map_zero]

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
  simp only [hQ, PowerSeries.coeff_map, h, ofUnitHom_comp_units_map_apply]
  split_ifs <;> simp

/-- Applying a complex automorphism to the Fourier coefficients of a newform yields a newform
of the same level and weight. -/
theorem exists_newform_qExpansion_coeff_eq_automorphism (f : Newform N k) (σ : ℂ ≃+* ℂ) :
    ∃ g : Newform N k, ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
      σ ((qExpansion 1 f.toCuspForm).coeff n) := by
  have h1 := one_mem_strictPeriods_Gamma1_map N
  obtain ⟨F, hd⟩ := f.toCuspForm.exists_qExpansion_diamondOpCusp_eq_map σ
  have hQ : qExpansion 1 F = PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f.toCuspForm) := by
    simpa only [diamondOpCusp_one, LinearMap.id_apply] using hd 1
  have hχ := mem_cuspFormCharSpace_of_qExpansion_diamond_eq_map (σ : ℂ →+* ℂ) f.mem_charSpace hd
  have hold : F ∉ cuspFormsOld N k := by
    intro hF
    obtain ⟨x, hx, hQx⟩ := exists_mem_cuspFormsOld_qExpansion_eq_map σ.symm hF
    have hxf : x = f.toCuspForm := CuspForm.qExpansion_injective one_pos h1 <| by
      beta_reduce
      rw [hQx, hQ]
      ext n
      simp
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
  refine ⟨⟨g, hnew, hF₁⟩, fun n ↦ ?_⟩
  change (qExpansion 1 g.toCuspForm).coeff n = _
  simp [hg, hQ]

/-- Every embedding of the coefficient field is realized by a unique newform at the same
level and weight, with the transported nebentypus. -/
theorem existsUnique_qExpansion_coeff_eq_map (f : Newform N k) (φ : CoefficientField f →+* ℂ) :
    ∃! g : Newform N k,
      (∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
        φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩) ∧
      ∀ u : (ZMod N)ˣ, (g.χ u : ℂ) = φ ⟨(f.χ u : ℂ), char_mem_CoefficientField f u⟩ := by
  obtain ⟨σ, hσ⟩ :=
    IntermediateField.exists_ringEquiv_apply_eq_of_isAlgebraic (CoefficientField f) φ
  obtain ⟨g, hg⟩ := f.exists_newform_qExpansion_coeff_eq_automorphism σ
  have hc (n : ℕ+) := (hg n).trans (hσ ⟨_, coeff_mem_CoefficientField f n⟩)
  refine ⟨g, ⟨hc, χ_apply_eq_of_qExpansion_coeff_eq_map φ hc⟩, fun g' hg' ↦ ?_⟩
  exact injective_qExpansion_coeff_pnat (funext fun n ↦ (hg'.1 n).trans (hc n).symm)

/-- Every coefficient-field embedding of a self-dual newform is realized by a self-dual
newform of the same weight and level. -/
theorem IsSelfDual.exists_newform_qExpansion_coeff_eq_map {f : Newform N k} (hf : f.IsSelfDual)
    (φ : CoefficientField f →+* ℂ) : ∃ g : Newform N k, g.IsSelfDual ∧
      ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n =
        φ ⟨(qExpansion 1 f.toCuspForm).coeff n, coeff_mem_CoefficientField f n⟩ := by
  obtain ⟨g, ⟨hg, _⟩, _⟩ := f.existsUnique_qExpansion_coeff_eq_map φ
  exact ⟨g, (isSelfDual_iff_of_qExpansion_coeff_eq_map φ hg).mp hf, hg⟩

end HeckeRing.GL2.Newform
