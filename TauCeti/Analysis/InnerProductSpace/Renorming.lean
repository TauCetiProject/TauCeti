/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EnergySpace
import TauCeti.Analysis.Normed.Module.Dual.Separable

/-!
# A coercive form gives an equivalent inner product

Let `B` be a bounded bilinear form on a real normed space `V`. If `B` is coercive,
`C ‖v‖² ≤ B v v` for some `C > 0`, then its symmetric part `(B x y + B y x) / 2` is a
coercive Hermitian form (`IsCoercive.coerciveHermitianForm`). It is an inner product on `V`, and the
norm it defines is equivalent to the given one, so `V` is linearly homeomorphic to its energy space
(`TauCeti.CoerciveHermitianForm.toEnergySpace`). If `V` is a separable Banach space, the energy
space is a separable Hilbert space (`IsCoercive.exists_hilbert_continuousLinearEquiv`), so the dual
of `V` is separable (`IsCoercive.separableSpace_strongDual`).

Sobolev spaces are often given an equivalent norm that does not come from an inner product, for
example when their derivatives are measured in operator norm. This result lets theorems about
Hilbert spaces apply to them.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §5.3, where
  the equivalent inner product appears in the symmetric case of the Lax–Milgram theorem.
-/

public section

open TauCeti TopologicalSpace

universe u

/-- The symmetric part `(B x y + B y x) / 2` of a coercive bounded bilinear form `B` on a real
normed space, as a coercive Hermitian form. Its energy space is an inner product space, and
`hB.coerciveHermitianForm.toEnergySpace` is a linear homeomorphism from `V` onto it. If `B` is
symmetric, the inner product corresponds to `B` itself. -/
noncomputable def IsCoercive.coerciveHermitianForm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) : CoerciveHermitianForm ℝ V where
  form := ((2⁻¹ : ℝ) • (B + B.flip) : V →L[ℝ] V →L[ℝ] ℝ)
  form_apply_eq_star x y := by simpa using add_comm _ _
  exists_coercive := by
    obtain ⟨C, hC, hB⟩ := hB
    refine ⟨C, hC, fun x ↦ ?_⟩
    simpa [← two_mul, pow_two, mul_assoc] using hB x

/-- The form of `hB.coerciveHermitianForm` is the symmetric part of `B`. -/
@[simp]
theorem IsCoercive.coerciveHermitianForm_form_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (x y : V) :
    hB.coerciveHermitianForm.form x y = (B x y + B y x) / 2 := by
  simp [coerciveHermitianForm, div_eq_inv_mul, mul_add]

/-- A separable Banach space with a coercive bounded bilinear form is linearly homeomorphic to a
separable Hilbert space. -/
theorem IsCoercive.exists_hilbert_continuousLinearEquiv {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [SeparableSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W),
      CompleteSpace W ∧ SeparableSpace W ∧ Nonempty (W ≃L[ℝ] V) :=
  let e := hB.coerciveHermitianForm.toEnergySpace
  ⟨hB.coerciveHermitianForm.EnergySpace, inferInstance, inferInstance, inferInstance,
    e.surjective.denseRange.separableSpace e.continuous, ⟨e.symm⟩⟩

/-- If a separable Banach space carries a coercive bounded bilinear form, then its dual is
separable. -/
theorem IsCoercive.separableSpace_strongDual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [SeparableSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    SeparableSpace (StrongDual ℝ V) := by
  obtain ⟨W, _, _, _, _, ⟨e⟩⟩ := hB.exists_hilbert_continuousLinearEquiv
  refine Function.Surjective.denseRange (fun φ ↦ ⟨φ.comp (e : W →L[ℝ] V), ?_⟩) |>.separableSpace
    (ContinuousLinearMap.precomp ℝ (e.symm : V →L[ℝ] W)).continuous
  ext v
  simp
