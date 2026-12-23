/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.JointEigenvectors

/-!
# Spanning by vectors spherical off a set of places

Let `ρ` be a representation of the finite adelic unitary group `G_f` of a CM field `E`, over an
algebraically closed field with an involution, that preserves a sesquilinear form. A
finite-dimensional space `M` on which the form is definite, which the elements of `K₀` trivial on a
set `S` of finite places fix, and which is stable under the Hecke operators at the split places
away from `S`, is spanned by joint eigenvectors of these operators
(`Representation.iSup_inf_iInf_eigenspace_splitHeckeOperator_eq`). This file restates the result
with Hecke polynomials: `M` is spanned by vectors spherical off `S`
(`Representation.IsSphericalOff`).

## Main results

* `Representation.span_isSphericalOff_eq`: `M` is spanned by its vectors spherical off `S`.

## Attribution

Adapted from `New.le_span_isSphericalOff` in
`src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the representation is on algebraic modular forms of a weight.
-/

public section

open IsDedekindDomain NumberField Polynomial Submodule
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝕜 W : Type*} [Field 𝕜] [StarRing 𝕜] [IsAlgClosed 𝕜] [AddCommGroup W] [Module 𝕜 W]
  {ρ : Representation 𝕜 (finiteAdelicUnitaryGroup E (Fin n)) W}

/-- **A Hecke-stable space is spanned by vectors spherical off `S`.** Let `ρ` preserve a
sesquilinear form `B`, and let `M` be a finite-dimensional space of vectors on which `B` is
definite. Suppose that the elements of `K₀` trivial on a set `S` of finite places fix `M`, and that
`M` is stable under `T_{w,j}` for every split `w` with `w` and `conj w` outside `S` and every `j`.
Then `M` is spanned by its vectors that are spherical off `S` for some system of Hecke
polynomials. -/
theorem span_isSphericalOff_eq {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} (hρ : IsInvariantSesqForm ρ B)
    {S : Set (HeightOneSpectrum (𝓞 E))} (M : Submodule 𝕜 W) [FiniteDimensional 𝕜 M]
    (hB : ∀ y ∈ M, B y y = 0 → y = 0)
    (hfix : ∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ,
      ∀ y ∈ M, ρ g y = y)
    (hM : ∀ w (hw : w.conjPlace ≠ w), w ∉ S → w.conjPlace ∉ S → ∀ j, ∀ y ∈ M,
      ρ.splitHeckeOperator w hw j y ∈ M) :
    span 𝕜 {v | v ∈ M ∧ ∃ P, ρ.IsSphericalOff S v P} = M := by
  classical
  refine le_antisymm (span_le.2 fun v hv ↦ hv.1) ?_
  -- the split places `w` with neither `w` nor its conjugate in `S`
  let T : Set (HeightOneSpectrum (𝓞 E)) := {w | w.conjPlace ≠ w ∧ w ∉ S ∧ w.conjPlace ∉ S}
  have hT_conj (w) (hw : w ∈ T) : w.conjPlace ∈ T :=
    ⟨w.conjPlace_conjPlace_ne hw.1, hw.2.2, by simpa using hw.2.1⟩
  have hsph (w) (hw : w ∈ T) : M ≤ ρ.splitSphericalVectors w hw.1 := fun y hy ↦
    weightSpace_le_splitSphericalVectors hw.1 hw.2.1 hw.2.2 <|
      mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun g hg ↦ hfix g hg y hy
  have h_span := iSup_inf_iInf_eigenspace_splitHeckeOperator_eq B
    (isInvariantSesqForm_iff.1 hρ) (S := T) (fun w hw ↦ hw.1) hT_conj M hB hsph
    fun w hw ↦ hM w hw.1 hw.2.1 hw.2.2
  refine h_span.symm.trans_le (iSup_le fun χ v ⟨hvM, hv⟩ ↦ ?_)
  obtain rfl | hv0 := eq_or_ne v 0
  · exact zero_mem _
  -- a nonzero joint eigenvector has the Hecke polynomials formed from its eigenvalues
  let P (w : HeightOneSpectrum (𝓞 E)) : 𝕜[X] :=
    if hw : w ∈ T then glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : 𝕜)
      fun j ↦ χ (⟨w, hw⟩, j) else 0
  refine subset_span ⟨hvM, P, isSphericalOff_iff.2
    ⟨hv0, fun g hg ↦ hfix g hg v hvM, fun w hw hwS hwcS ↦ ?_⟩⟩
  have hwT : w ∈ T := ⟨hw, hwS, hwcS⟩
  simp only [P, dite_eq_left hwT]
  exact hasSplitHeckePolynomialAt_glnHeckePolynomial (hsph w hwT hvM) fun j ↦
    Module.End.mem_eigenspace_iff.1 ((mem_iInf _).1 hv (⟨w, hwT⟩, (j : ℕ)))

end Representation
