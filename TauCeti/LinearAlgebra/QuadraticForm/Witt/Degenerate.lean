/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Nonsingular
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# Witt decomposition for degenerate forms

A possibly degenerate quadratic form splits as the zero form on its radical and a regular form.
This identifies the part discarded on passing to the regular quotient, before applying the usual
Witt decomposition to the nondegenerate summand.

Over any field, the zero summand, the number of hyperbolic planes, and the isometry class of
the anisotropic summand classify the form. This is Elman, Karpenko and Merkurjev,
*The Algebraic and Geometric Theory of Quadratic Forms*, Chapter II, Theorem 8.5.

For invertible two, the complement argument follows Lam,
*Introduction to Quadratic Forms over Fields*, Chapter I, §4.

All three summands of a decomposition `Q ≅ 0 ⊥ m ℍ ⊥ A` are determined by `Q`: the zero summand
lives on a copy of the radical
(`QuadraticMap.nonempty_linearEquiv_radical_of_equivalent_zero_prod`), and `m` and the class of `A`
are the Witt index and the anisotropic part of the class of the regular part
`Q.lift Q.radical le_rfl`.

## Main results

* `QuadraticForm.exists_equivalent_zero_prod_pi_binaryQuadraticForm_zero_prod` and
  `TauCeti.equivalent_zero_prod_pi_binaryQuadraticForm_zero_prod_iff`: existence and uniqueness
  of the decomposition in every characteristic.
* `QuadraticForm.exists_equivalent_zero_radical_wittDecomposition`: **Witt decomposition** of a
  possibly degenerate form, `Q ≅ 0 ⊥ m ℍ ⊥ A` with the zero form on the radical.
* `TauCeti.wittIndex_formClass_lift_radical_eq`,
  `TauCeti.anisotropicPart_formClass_lift_radical_eq`: uniqueness of the hyperbolic and anisotropic
  summands of a decomposition of a possibly degenerate form.
-/

public section

namespace QuadraticForm

open TauCeti

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)]
  {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A possibly degenerate finite-dimensional quadratic form is a zero form on its radical,
orthogonally summed with the usual Witt decomposition of a nondegenerate complement. The integer
`m` is the Witt index of that complement and `p` is its anisotropic diagonal part. -/
theorem exists_equivalent_zero_radical_wittDecomposition (Q : QuadraticForm K V) :
    ∃ (C : Submodule K V) (m : ℕ) (p : RegularFormPresentation K),
      IsCompl Q.radical C ∧ (presentedForm p).Anisotropic ∧
        Module.finrank K V = Module.finrank K Q.radical + 2 * m + p.1 ∧
        Q.Equivalent ((0 : QuadraticForm K Q.radical).prod
          ((presentedForm (hyperbolicPresentation K m)).prod (presentedForm p))) := by
  obtain ⟨C, hC, hCreg, hzero⟩ := exists_equivalent_zero_radical_prod Q
  obtain ⟨p, hp, hdim, hrest⟩ :=
    QuadraticForm.exists_equivalent_hyperbolicPresentation_prod (Q.restrict C) hCreg
  obtain ⟨e₁⟩ := hzero
  obtain ⟨e₂⟩ := hrest
  refine ⟨C, RegularFormClass.wittIndex (formClass (Q.restrict C) hCreg), p,
    hC, hp, ?_, ?_⟩
  · have hdimC := Submodule.finrank_sup_add_finrank_inf_eq Q.radical C
    rw [hC.sup_eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot,
      add_zero] at hdimC
    omega
  · have e₀ : (0 : QuadraticForm K Q.radical).IsometryEquiv 0 :=
      QuadraticMap.IsometryEquiv.refl _
    exact ⟨e₁.trans (e₀.prod e₂)⟩

end QuadraticForm

namespace TauCeti

section Uniqueness

variable {K : Type u} [Field K] [Invertible (2 : K)]
  {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {T : Type*} [AddCommGroup T] [Module K T] {W : Type*} [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

-- The class of the regular part, read off a decomposition `Q ≅ 0 ⊥ m ℍ ⊥ A`.
private theorem formClass_lift_radical_eq_nsmul_hyperbolicClass_add {Q : QuadraticForm K V}
    {m : ℕ} {A : QuadraticForm K W} (hA : A.Anisotropic)
    (h : Q.Equivalent ((0 : QuadraticForm K T).prod
      ((presentedForm (hyperbolicPresentation K m)).prod A))) :
    formClass _ Q.nondegenerate_lift_radical =
      m • hyperbolicClass K + formClass A hA.nondegenerate := by
  rw [formClass_lift_radical_eq ((nondegenerate_presentedForm _).prod hA.nondegenerate) h,
    formClass_prod _ (nondegenerate_presentedForm _) _ hA.nondegenerate, formClass_presentedForm,
    mk_hyperbolicPresentation]

/-- **Uniqueness of the Witt index** in a Witt decomposition of a possibly degenerate form: in any
decomposition `Q ≅ 0 ⊥ m ℍ ⊥ A` with `A` anisotropic, `m` is the Witt index of the regular part
of `Q`. -/
theorem wittIndex_formClass_lift_radical_eq {Q : QuadraticForm K V}
    {m : ℕ} {A : QuadraticForm K W} (hA : A.Anisotropic)
    (h : Q.Equivalent ((0 : QuadraticForm K T).prod
      ((presentedForm (hyperbolicPresentation K m)).prod A))) :
    RegularFormClass.wittIndex (formClass _ Q.nondegenerate_lift_radical) = m :=
  RegularFormClass.wittIndex_eq ((A.anisotropic_formClass hA.nondegenerate).mpr hA)
    (formClass_lift_radical_eq_nsmul_hyperbolicClass_add hA h)

/-- **Uniqueness of the anisotropic part** in a Witt decomposition of a possibly degenerate form:
in any decomposition `Q ≅ 0 ⊥ m ℍ ⊥ A` with `A` anisotropic, the class of `A` is the anisotropic
part of the regular part of `Q`. -/
theorem anisotropicPart_formClass_lift_radical_eq {Q : QuadraticForm K V}
    {m : ℕ} {A : QuadraticForm K W} (hA : A.Anisotropic)
    (h : Q.Equivalent ((0 : QuadraticForm K T).prod
      ((presentedForm (hyperbolicPresentation K m)).prod A))) :
    RegularFormClass.anisotropicPart (formClass _ Q.nondegenerate_lift_radical) =
      formClass A hA.nondegenerate :=
  RegularFormClass.anisotropicPart_eq ((A.anisotropic_formClass hA.nondegenerate).mpr hA)
    (formClass_lift_radical_eq_nsmul_hyperbolicClass_add hA h)

end Uniqueness

end TauCeti

open QuadraticMap TauCeti

namespace QuadraticForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Witt decomposition** in every characteristic. The zero summand is carried by the
quadratic radical and the anisotropic summand is the restriction to an ambient subspace. -/
theorem exists_equivalent_zero_prod_pi_binaryQuadraticForm_zero_prod [FiniteDimensional K V]
    (Q : QuadraticForm K V) :
    ∃ (m : ℕ) (W : Submodule K V), (Q.restrict W).Anisotropic ∧
      Q.Equivalent ((0 : QuadraticForm K Q.radical).prod
        ((QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0).prod (Q.restrict W))) := by
  obtain ⟨C, hC⟩ := Q.radical.exists_isCompl
  have hreg : (Q.restrict C).radical = ⊥ := by
    rw [← (IsometryEquiv.restrictComplementLiftRadical Q C hC).symm.map_radical,
      Q.radical_lift_radical, Submodule.map_bot]
  obtain ⟨m, W, hW, hdec⟩ :=
    exists_equivalent_pi_binaryQuadraticForm_zero_prod (Q.restrict C) hreg
  have hmap := (Q.subtypeIsometry C).equivalent_restrict_map C.injective_subtype W
  refine ⟨m, W.map C.subtype, hmap.anisotropic_iff.mp hW, ?_⟩
  exact Equivalent.trans ⟨(IsometryEquiv.restrictProdRadicalOfIsCompl Q C hC).symm⟩
    (Equivalent.trans ⟨IsometryEquiv.prodComm _ _⟩
      ((Equivalent.refl _).prod (hdec.trans ((Equivalent.refl _).prod hmap))))

end QuadraticForm

namespace TauCeti

variable {K : Type*} [Field K]
  {T U V W : Type*} [AddCommGroup T] [Module K T] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **Uniqueness of Witt decomposition** for possibly singular forms. The space of the zero
summand, the Witt index and the anisotropic form together classify the orthogonal sum. -/
theorem equivalent_zero_prod_pi_binaryQuadraticForm_zero_prod_iff
    {A : QuadraticForm K V} {B : QuadraticForm K W} (hA : A.Anisotropic) (hB : B.Anisotropic)
    {m n : ℕ} :
    ((0 : QuadraticForm K T).prod
      ((QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0).prod A)).Equivalent
      ((0 : QuadraticForm K U).prod
        ((QuadraticMap.pi fun _ : Fin n ↦ binaryQuadraticForm K 0 0).prod B)) ↔
      Nonempty (T ≃ₗ[K] U) ∧ m = n ∧ A.Equivalent B := by
  rw [equivalent_zero_prod_iff
    (by simp [radical_prod_of_nondegenerate_polarBilin _
      nondegenerate_polarBilin_pi_binaryQuadraticForm_zero, hA.radical_eq_bot])
    (by simp [radical_prod_of_nondegenerate_polarBilin _
      nondegenerate_polarBilin_pi_binaryQuadraticForm_zero, hB.radical_eq_bot])]
  apply and_congr_right'
  refine ⟨eq_and_equivalent_of_equivalent_pi_binaryQuadraticForm_zero_prod hA hB, ?_⟩
  rintro ⟨rfl, h⟩
  exact (Equivalent.refl _).prod h

end TauCeti
