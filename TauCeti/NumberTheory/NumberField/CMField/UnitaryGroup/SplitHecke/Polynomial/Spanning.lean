/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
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
(`Representation.IsSphericalOff`). In characteristic zero it is enough that `M` is stable under
the Hecke polynomials `H_w(x)`; then `M` lies in every subspace that contains its vectors spherical
off `S`.

## Main results

* `Representation.span_isSphericalOff_eq`: `M` is spanned by its vectors spherical off `S`.
* `Representation.splitHeckeOperator_apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem`:
  in characteristic zero, the Hecke operators `T_{w,j}` from the Hecke polynomials `H_w(x)`.
* `Representation.span_isSphericalOff_eq_of_glnHeckePolynomialOperator`: the same for `M` stable
  under the Hecke polynomials.
* `Representation.le_of_forall_isSphericalOff_mem`: `M ≤ N` once `N` contains every vector of `M`
  spherical off `S`.

## Attribution

Adapted from `New.le_span_isSphericalOff` in
`src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the representation is on algebraic modular forms of a weight.
`Representation.splitHeckeOperator_apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem` is
adapted from `New.heckeSplit_mem_of_heckePolyOp` in `src/Lib/Weil/Unramified/SplitHecke.lean`, and
`Representation.le_of_forall_isSphericalOff_mem` from `New.Selmer.le_of_isotypic_mem`
in `src/New/Congruences/FirstOrder/HeckeStrings.lean` of the same repository, there for the forms
of a descent pair.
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

omit [StarRing 𝕜] [IsAlgClosed 𝕜] in
/-- **The Hecke operators from the Hecke polynomial.** In characteristic zero, if the Hecke
polynomial `H_w(x) = ∑_{0 ≤ i ≤ n} (-x)^i q^{i(i-1)/2} T_{w,i}` at a split place `w` sends `v`
into a subspace `M` for every `x`, then so does every Hecke operator `T_{w,j}`. -/
theorem splitHeckeOperator_apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem [CharZero 𝕜]
    {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {M : Submodule 𝕜 W} {v : W}
    (h : ∀ x, glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : 𝕜)
      (fun i : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw i) x v ∈ M) (j : ℕ) :
    ρ.splitHeckeOperator w hw j v ∈ M := by
  have hq : (Nat.card (𝓞 E ⧸ w.asIdeal) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rcases le_or_gt n j with hj | hj
  · simpa [splitHeckeOperator_of_le hw ρ hj] using
      apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem hq h (Fin.last n)
  · exact apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem hq h ⟨j, by omega⟩

/-- **A space stable under the Hecke polynomials is spanned by vectors spherical off `S`.** This is
`Representation.span_isSphericalOff_eq` in characteristic zero, with `M` stable under the Hecke
polynomials `H_w(x)` at every split place `w` with `w` and `conj w` outside `S` and every `x`,
instead of under the Hecke operators `T_{w,j}`. -/
theorem span_isSphericalOff_eq_of_glnHeckePolynomialOperator [CharZero 𝕜]
    {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} (hρ : IsInvariantSesqForm ρ B) {S : Set (HeightOneSpectrum (𝓞 E))}
    (M : Submodule 𝕜 W) [FiniteDimensional 𝕜 M] (hB : ∀ y ∈ M, B y y = 0 → y = 0)
    (hfix : ∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ,
      ∀ y ∈ M, ρ g y = y)
    (hM : ∀ w (hw : w.conjPlace ≠ w), w ∉ S → w.conjPlace ∉ S → ∀ x, ∀ y ∈ M,
      glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : 𝕜)
        (fun i : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw i) x y ∈ M) :
    span 𝕜 {v | v ∈ M ∧ ∃ P, ρ.IsSphericalOff S v P} = M :=
  span_isSphericalOff_eq hρ M hB hfix fun w hw hwS hwS' j y hy ↦
    splitHeckeOperator_apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem
      (fun x ↦ hM w hw hwS hwS' x y hy) j

/-- **A Hecke-stable space lies in any space containing its eigenforms.** Let `ρ` preserve a
sesquilinear form `B`, in characteristic zero, and let `M` be a finite-dimensional space of
vectors on which `B` is definite. Suppose that the elements of `K₀` trivial on a set `S` of finite
places fix `M`, and that `M` is stable under the Hecke polynomials `H_w(x)` at every split place
`w` with `w` and `conj w` outside `S` and every `x`. If every vector of `M` spherical off `S` for
some system of Hecke polynomials lies in a subspace `N`, then `M ≤ N`. -/
theorem le_of_forall_isSphericalOff_mem [CharZero 𝕜] {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜}
    (hρ : IsInvariantSesqForm ρ B) {S : Set (HeightOneSpectrum (𝓞 E))} {M : Submodule 𝕜 W}
    [FiniteDimensional 𝕜 M] (N : Submodule 𝕜 W) (hB : ∀ y ∈ M, B y y = 0 → y = 0)
    (hfix : ∀ g ∈ integralAdelicUnitaryGroup E (Fin n) ⊓ supportedOn E (Fin n) Sᶜ,
      ∀ y ∈ M, ρ g y = y)
    (hM : ∀ w (hw : w.conjPlace ≠ w), w ∉ S → w.conjPlace ∉ S → ∀ x, ∀ y ∈ M,
      glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : 𝕜)
        (fun i : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw i) x y ∈ M)
    (hN : ∀ v ∈ M, ∀ P, ρ.IsSphericalOff S v P → v ∈ N) : M ≤ N := by
  refine (span_isSphericalOff_eq_of_glnHeckePolynomialOperator hρ M hB hfix hM).symm.le.trans
    (span_le.2 ?_)
  rintro v ⟨hv, P, hP⟩
  exact hN v hv P hP

end Representation
