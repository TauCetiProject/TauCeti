/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.QExpansion.Scalar

/-!
# Integral newform lines

Let `f` be a normalized newform and `R` a subring of the complex numbers containing its
Fourier coefficients. In the full cusp space of its nebentypus, the common kernel of
the Hecke operators annihilating `f` cuts out exactly `R ∙ f` among forms with coefficients
in `R`. It suffices for the operator algebra to contain the good prime operators.

This computes the integral line on the modular forms side of the top de Rham filtration
in Diamond, Flach and Guo, *Adjoint motives of modular forms and the Tamagawa number
conjecture*, §§5.3–5.4 (arXiv:2512.02348v2). The ring can be the ring of integers of
the coefficient field or any of its localizations inside the complex numbers.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open scoped MatrixGroups NumberField

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) {R : Subring ℂ}

/-- Every coefficient belongs to the image of the ring of integers of the coefficient field. -/
theorem qExpansion_coeff_mem_range_ringOfIntegers (n : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff n ∈
      (algebraMap (𝓞 (CoefficientField f)) ℂ).range := by
  cases n with
  | zero => simp [f.qExpansion_coeff_zero]
  | succ n =>
    let a : CoefficientField f := ⟨_, coeff_mem_CoefficientField f ⟨n + 1, by omega⟩⟩
    have ha : IsIntegral ℤ a :=
      (isIntegral_algebraMap_iff (B := ℂ)).mp (f.isIntegral_qExpansion_coeff (n + 1))
    exact ⟨⟨a, ha⟩, rfl⟩

/-- The scalar of an integral multiple of a normalized newform is itself integral. -/
theorem forall_qExpansion_coeff_smul_mem_iff
    (hf : ∀ n, (qExpansion 1 f.toCuspForm).coeff n ∈ R) (c : ℂ) :
    (∀ n, (qExpansion 1 (c • f.toCuspForm)).coeff n ∈ R) ↔ c ∈ R := by
  simp only [CuspForm.qExpansion_one_coeff_smul_Gamma1_map]
  exact ⟨fun h ↦ by simpa using h 1, fun hc n ↦ R.mul_mem hc (hf n)⟩

/-- In the nebentypus space, the forms with coefficients in `R` killed by all operators
in `A` annihilating `f` are precisely the `R`-multiples of `f`. This applies to any
`R`-algebra of complex-linear operators containing the good prime Hecke operators. -/
theorem mem_span_iff_mem_charSpace_and_forall_coeff_mem_and_forall_apply_eq_zero
    (hf : ∀ n, (qExpansion 1 f.toCuspForm).coeff n ∈ R)
    (A : Subalgebra R (Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)))
    (hA : ∀ (p : ℕ) (hp : p.Prime), Nat.Coprime p N →
      heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) ∈ A)
    {F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} :
    F ∈ R ∙ f.toCuspForm ↔ F ∈ cuspFormCharSpace k f.χ ∧
      (∀ n, (qExpansion 1 F).coeff n ∈ R) ∧
      ∀ T ∈ A, T f.toCuspForm = 0 → T F = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.smul_def]
    exact ⟨Submodule.smul_mem _ _ f.mem_charSpace,
      (f.forall_qExpansion_coeff_smul_mem_iff hf c).mpr c.property,
      fun T _ hT ↦ by rw [map_smul, hT, smul_zero]⟩
  rintro ⟨hχ, hF, hker⟩
  refine ⟨⟨_, hF 1⟩, ?_⟩
  rw [Subring.smul_def]
  symm
  apply f.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul hχ
  intro p hp hpN
  let a : R := ⟨_, hf p⟩
  have h := hker _ (A.sub_mem (hA p hp hpN) (A.smul_mem A.one_mem a))
  simp only [Subring.smul_def, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, sub_eq_zero] at h
  rw [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN]
  exact h (f.heckeTCuspNat_eq_qExpansion_coeff_smul hp)

end HeckeRing.GL2.Newform
