/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Indicator
public import TauCeti.GroupTheory.Subgroup.CyclicExtension
public import TauCeti.LinearAlgebra.Eigenspace.Separation
public import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.GroupTheory.Index.Two

/-!
# Involutions from the normalizer and the index-two splitting of modular forms

Let `Γ` be a subgroup of `GL(2, ℝ)` and let `g` normalize `Γ` with `g² ∈ Γ`. Then
`Γ' = Γ ⊔ ⟨g⟩` consists of `Γ` and one more coset (`Subgroup.mem_sup_zpowers_iff_of_sq_mem`).
For a function `f` invariant under `Γ` in weight `k`, `f ∣[k] g` is again `Γ`-invariant, and
slashing by `g` twice gives back `f`. The `Γ'`-invariant functions are those with `f ∣[k] g = f`,
and, when `g ∉ Γ`, the functions transforming under `Γ'` by the sign character of `Γ` in `Γ'`
(`Subgroup.signIndicator`) are those with `f ∣[k] g = -f`.

On modular forms, the slash by `g` is the endomorphism `ModularForm.normalizerSlashₗ` of
`M_k(Γ)`. It is `ℂ`-linear because `det g > 0`: a matrix of negative determinant acts through
complex conjugation and gives an antilinear map instead. Holomorphy and the cusp conditions are
preserved because `g` permutes the cusps of `Γ` (Mathlib's `ModularForm.translate`), and `g` maps
`M_k(Γ)` to itself because it normalizes `Γ`. When `g² ∈ Γ` it is an involution, so `M_k(Γ)` is
the direct sum of its `±1`-eigenspaces (`ModularForm.isCompl_eigenspace_normalizerSlashₗ`), and
the projections `½ (1 ± W)` of `Module.End.eigenProjOfInvolutive` split every form. The
`+1`-eigenspace consists of the forms that come from `M_k(Γ')`
(`ModularForm.mem_eigenspace_one_normalizerSlashₗ_iff_exists`), and for `g ∉ Γ` the
`-1`-eigenspace consists of the forms on which `Γ'` acts by the sign character. No parity of `k`
is involved, and `g` is not assumed central: for `g = -1` the involution is the scalar `(-1)ᵏ`,
which is the degenerate case.

The Fricke and Atkin–Lehner involutions of `Γ₀(N)` have determinant `N` or `Q`, so they are
normalized by a scalar before they square to the identity; they are not instances of this file,
which treats determinant-one normalizing elements without any normalization.

## Main declarations

* `TauCeti.ModularForm.slash_slash_eq_self_of_sq_mem`: slashing a `Γ`-invariant function twice by
  `g` with `g² ∈ Γ` gives it back.
* `TauCeti.ModularForm.forall_mem_sup_zpowers_slash_eq_iff`,
  `TauCeti.ModularForm.forall_mem_sup_zpowers_slash_eq_signIndicator_smul_iff`: invariance and the
  sign character under `Γ ⊔ ⟨g⟩` are detected by `g` alone.
* `ModularForm.normalizerSlashₗ`: the slash by `g` as an endomorphism of `M_k(Γ)`, with
  `ModularForm.normalizerSlashₗ_involutive`.
* `ModularForm.isCompl_eigenspace_normalizerSlashₗ`: `M_k(Γ)` is the direct sum of the `±1`
  eigenspaces, described by `ModularForm.mem_eigenspace_one_normalizerSlashₗ_iff`,
  `ModularForm.mem_eigenspace_one_normalizerSlashₗ_iff_exists` and
  `ModularForm.mem_eigenspace_neg_one_normalizerSlashₗ_iff`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, Lemma 1.2.2 and
  Exercise 1.2.11 (the weight-`k` operators compose, `[γ γ']_k = [γ]_k [γ']_k`), and
  Exercise 1.5.4 (`w_N` normalizes `Γ₀(N)` and gives an involution of `Y₀(N)`).
-/

public section

open Matrix UpperHalfPlane Subgroup
open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti.ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {g : GL (Fin 2) ℝ} {f : ℍ → ℂ}

/-- Slashing a `Γ`-invariant function twice by `g` with `g² ∈ Γ` gives it back. -/
theorem slash_slash_eq_self_of_sq_mem (hf : ∀ γ ∈ Γ, f ∣[k] γ = f) (hsq : g ^ 2 ∈ Γ) :
    (f ∣[k] g) ∣[k] g = f := by
  rw [← SlashAction.slash_mul, ← sq, hf _ hsq]

/-- **Invariance under `Γ ⊔ ⟨g⟩`.** A `Γ`-invariant function is invariant under `Γ ⊔ ⟨g⟩`
exactly when it is fixed by `g`, since the elements fixing a function form a subgroup. Neither
normality nor `g² ∈ Γ` is needed. -/
theorem forall_mem_sup_zpowers_slash_eq_iff (hf : ∀ γ ∈ Γ, f ∣[k] γ = f) :
    (∀ γ ∈ Γ ⊔ zpowers g, f ∣[k] γ = f) ↔ f ∣[k] g = f := by
  refine ⟨fun h ↦ h g (mem_sup_right (mem_zpowers g)), fun h γ hγ ↦ ?_⟩
  let H : Subgroup (GL (Fin 2) ℝ) :=
    { carrier := {γ | f ∣[k] γ = f}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [SlashAction.slash_mul, ha, hb]
      one_mem' := SlashAction.slash_one k f
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [← ha, ← SlashAction.slash_mul, ha, mul_inv_cancel, SlashAction.slash_one] }
  exact (sup_le (fun γ hγ ↦ hf γ hγ) ((zpowers_le (H := H)).mpr h) : Γ ⊔ zpowers g ≤ H) hγ

/-- **The sign character of `Γ` in `Γ ⊔ ⟨g⟩`.** If `g` normalizes `Γ`, `g² ∈ Γ` and `g ∉ Γ`, a
`Γ`-invariant function transforms under `Γ ⊔ ⟨g⟩` by the sign character `γ ↦ ±1` of `Γ`
exactly when `f ∣[k] g = -f`. -/
theorem forall_mem_sup_zpowers_slash_eq_signIndicator_smul_iff (hf : ∀ γ ∈ Γ, f ∣[k] γ = f)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) (hsq : g ^ 2 ∈ Γ) (hg : g ∉ Γ) :
    (∀ γ ∈ Γ ⊔ zpowers g, f ∣[k] γ = ((Γ.signIndicator γ : ℤ) : ℂ) • f) ↔ f ∣[k] g = -f := by
  refine ⟨fun h ↦ ?_, fun h γ hγ ↦ ?_⟩
  · simpa [Γ.signIndicator_of_notMem hg] using h g (mem_sup_right (mem_zpowers g))
  · by_cases hγΓ : γ ∈ Γ
    · simp [Γ.signIndicator_of_mem hγΓ, hf γ hγΓ]
    · have hgγ : g * γ ∈ Γ := ((Γ.mem_sup_zpowers_iff_of_sq_mem hn hsq).mp hγ).resolve_left hγΓ
      have := hf _ hgγ
      rw [SlashAction.slash_mul, h, SlashAction.neg_slash] at this
      rw [Γ.signIndicator_of_notMem hγΓ]
      simpa [neg_eq_iff_eq_neg] using this

end TauCeti.ModularForm

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {g : GL (Fin 2) ℝ}

omit [Γ.HasDetOne] in
/-- An element of the normalizer of `Γ` conjugates `Γ` into itself. -/
private lemma le_conjAct_inv_smul_of_mem_normalizer
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) :
    Γ ≤ ConjAct.toConjAct g⁻¹ • Γ := fun γ hγ ↦ by
  rw [map_inv, Γ.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  exact (mem_normalizer_iff.mp hn γ).mp hγ

/-- **The slash by a normalizing element.** For `g` in the normalizer of `Γ` with `det g > 0`,
`f ↦ f ∣[k] g` is a `ℂ`-linear endomorphism of `M_k(Γ)`. -/
noncomputable def normalizerSlashₗ (hdet : 0 < g.det.val)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) :
    ModularForm Γ k →ₗ[ℂ] ModularForm Γ k :=
  (restrictₗ k ℂ (le_conjAct_inv_smul_of_mem_normalizer hn)).comp (translateₗ g hdet)

@[simp]
lemma coe_normalizerSlashₗ (hdet : 0 < g.det.val)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) (f : ModularForm Γ k) :
    ⇑(normalizerSlashₗ hdet hn f) = ⇑f ∣[k] g := by
  rw [normalizerSlashₗ, LinearMap.comp_apply, translateₗ_apply]
  exact ModularForm.coe_translate f g

/-- If moreover `g² ∈ Γ`, the slash by `g` is an involution of `M_k(Γ)`. -/
theorem normalizerSlashₗ_involutive (hdet : 0 < g.det.val)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ)))
    (hsq : g ^ 2 ∈ Γ) : Function.Involutive (normalizerSlashₗ (k := k) hdet hn) := fun f ↦
  DFunLike.coe_injective <| by
    rw [coe_normalizerSlashₗ, coe_normalizerSlashₗ,
      TauCeti.ModularForm.slash_slash_eq_self_of_sq_mem
        (SlashInvariantFormClass.slash_action_eq f) hsq]

/-- **The index-two splitting of `M_k(Γ)`.** If `g` normalizes `Γ`, `det g > 0` and `g² ∈ Γ`,
then `M_k(Γ)` is the direct sum of the `+1`- and `-1`-eigenspaces of the slash by `g`. -/
theorem isCompl_eigenspace_normalizerSlashₗ (hdet : 0 < g.det.val)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ)))
    (hsq : g ^ 2 ∈ Γ) :
    IsCompl (Module.End.eigenspace (normalizerSlashₗ (k := k) hdet hn) 1)
      (Module.End.eigenspace (normalizerSlashₗ (k := k) hdet hn) (-1)) :=
  TauCeti.isCompl_eigenspace_one_neg_one (isUnit_iff_ne_zero.mpr two_ne_zero)
    (normalizerSlashₗ_involutive hdet hn hsq)

/-- A form lies in the `μ`-eigenspace of the slash by `g` exactly when `f ∣[k] g = μ • f`. -/
lemma mem_eigenspace_normalizerSlashₗ_iff (hdet : 0 < g.det.val)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ)))
    {μ : ℂ} {f : ModularForm Γ k} :
    f ∈ Module.End.eigenspace (normalizerSlashₗ hdet hn) μ ↔ ⇑f ∣[k] g = μ • ⇑f := by
  rw [Module.End.mem_eigenspace_iff, ← DFunLike.coe_fn_eq, coe_normalizerSlashₗ,
    FunLike.coe_smul]

/-- The `+1`-eigenspace of the slash by `g` consists of the forms invariant under `Γ ⊔ ⟨g⟩`. -/
theorem mem_eigenspace_one_normalizerSlashₗ_iff (hdet : 0 < g.det.val)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) {f : ModularForm Γ k} :
    f ∈ Module.End.eigenspace (normalizerSlashₗ hdet hn) 1 ↔
      ∀ γ ∈ Γ ⊔ zpowers g, ⇑f ∣[k] γ = ⇑f := by
  rw [mem_eigenspace_normalizerSlashₗ_iff, one_smul]
  exact (TauCeti.ModularForm.forall_mem_sup_zpowers_slash_eq_iff
    (SlashInvariantFormClass.slash_action_eq f)).symm

/-- For `g ∉ Γ`, the `-1`-eigenspace of the slash by `g` consists of the forms on which
`Γ ⊔ ⟨g⟩` acts by the sign character of `Γ`. -/
theorem mem_eigenspace_neg_one_normalizerSlashₗ_iff (hdet : 0 < g.det.val)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) (hsq : g ^ 2 ∈ Γ) (hg : g ∉ Γ)
    {f : ModularForm Γ k} :
    f ∈ Module.End.eigenspace (normalizerSlashₗ hdet hn) (-1) ↔
      ∀ γ ∈ Γ ⊔ zpowers g, ⇑f ∣[k] γ = ((Γ.signIndicator γ : ℤ) : ℂ) • ⇑f := by
  rw [mem_eigenspace_normalizerSlashₗ_iff, neg_one_smul]
  exact (TauCeti.ModularForm.forall_mem_sup_zpowers_slash_eq_signIndicator_smul_iff
    (SlashInvariantFormClass.slash_action_eq f) hn hsq hg).symm

omit [Γ.HasDetOne] in
/-- Every cusp of `Γ ⊔ ⟨g⟩` is a cusp of `Γ`: the index of `Γ` in `Γ ⊔ ⟨g⟩` divides `2`, since a
product of two elements outside `Γ` lies in `Γ`. -/
private lemma isCusp_of_isCusp_sup_zpowers
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) (hsq : g ^ 2 ∈ Γ)
    {c : OnePoint ℝ} (hc : IsCusp c (Γ ⊔ zpowers g)) : IsCusp c Γ := by
  have hmem (a : GL (Fin 2) ℝ) : a ∈ Γ ⊔ zpowers g ↔ a ∈ Γ ∨ g * a ∈ Γ :=
    Γ.mem_sup_zpowers_iff_of_sq_mem hn hsq
  have hdvd : Γ.relIndex (Γ ⊔ zpowers g) ∣ 2 := by
    refine index_dvd_two_of_mul_mem fun a b ha hb ↦ ?_
    rw [mem_subgroupOf] at ha hb ⊢
    have ha' := ((hmem a).mp a.property).resolve_left ha
    have hb' := ((hmem b).mp b.property).resolve_left hb
    have h1 : g⁻¹ * (g * a) * g⁻¹⁻¹ ∈ Γ := (mem_normalizer_iff.mp (inv_mem hn) _).mp ha'
    have h2 := mul_mem (mul_mem h1 (inv_mem hsq)) hb'
    have e : g⁻¹ * (g * (a : GL (Fin 2) ℝ)) * g⁻¹⁻¹ * (g ^ 2)⁻¹ * (g * b) = a * b := by group
    rw [e] at h2
    simpa using h2
  have : Γ.IsFiniteRelIndex (Γ ⊔ zpowers g) :=
    ⟨fun h ↦ two_ne_zero (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))⟩
  exact hc.of_isFiniteRelIndex

/-- **The `+1`-eigenspace is the image of `M_k(Γ ⊔ ⟨g⟩)`.** A form for `Γ` is fixed by the slash
by `g` exactly when it is the restriction of a modular form for `Γ ⊔ ⟨g⟩`. -/
theorem mem_eigenspace_one_normalizerSlashₗ_iff_exists (hdet : 0 < g.det.val)
    (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) (hsq : g ^ 2 ∈ Γ) {f : ModularForm Γ k} :
    f ∈ Module.End.eigenspace (normalizerSlashₗ hdet hn) 1 ↔
      ∃ F : ModularForm (Γ ⊔ zpowers g) k, ⇑F = ⇑f := by
  rw [mem_eigenspace_one_normalizerSlashₗ_iff hdet hn]
  refine ⟨fun h ↦ ⟨ofSlashInvariant (fun _ hc ↦ isCusp_of_isCusp_sup_zpowers hn hsq hc) f h,
    coe_ofSlashInvariant _ f h⟩, ?_⟩
  rintro ⟨F, hF⟩ γ hγ
  rw [← hF]
  exact F.slash_action_eq' γ hγ

end ModularForm
