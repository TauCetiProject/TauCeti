/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.QExpansion.Scalar

/-!
# Integral newform lines

Let `f` be a normalized newform and `R` a subring of the complex numbers containing its
Fourier coefficients. In the full cusp space of its nebentypus, the common kernel of
the Hecke operators annihilating `f` cuts out exactly `R ∙ f` among forms with coefficients
in `R`. It suffices for the operator algebra to contain the good prime operators.

This common-kernel computation is the q-expansion step in the description of the top
de Rham filtration in Diamond, Flach and Guo, *Adjoint motives of modular forms and the
Tamagawa number conjecture*, §§5.3–5.4 (arXiv:2512.02348v2). The identification of
`Fil^{k-1}` with cusp forms having q-expansions in `O_S[[q]]` remains to be proved.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open scoped MatrixGroups

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) {R : Subring ℂ}

/-- If the Fourier coefficients of `f` lie in `R`, then those of `c • f` lie in `R` if and only
if `c ∈ R`. -/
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
