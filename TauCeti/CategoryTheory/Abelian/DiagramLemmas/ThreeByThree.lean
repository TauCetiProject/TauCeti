/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.Algebra.Homology.ShortComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Crossing short exact sequences in a `3 × 3` diagram

In an abelian category, two short exact sequences with the same middle term are the middle row and
the middle column of a `3 × 3` diagram all of whose rows and columns are short exact
(`CategoryTheory.ShortComplex.ShortExact.exists_shortExact_of_shortExact`). Its corners are the
subquotients in the Zassenhaus comparison of two filtrations of length two.

The `3 × 3` lemma itself, which deduces that one row or column is short exact from the others, is
proved for exact categories in `TauCeti.CategoryTheory.Exact.ThreeByThree`.
-/

public section

namespace CategoryTheory.ShortComplex

open Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- **Two short exact sequences with the same middle term cross in a `3 × 3` diagram.** Let
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence `S` in an abelian category, and let
`0 ⟶ K ⟶ X₂ ⟶ Q ⟶ 0` be another one through its middle term. Then `S` is the middle row of a
`3 × 3` diagram with short exact rows and columns whose middle column is the second sequence: the
top row `S₁` is `0 ⟶ K ∩ X₁ ⟶ K ⟶ K / (K ∩ X₁) ⟶ 0`, and the bottom row `S₃` is the quotient. -/
theorem ShortExact.exists_shortExact_of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    {K Q : C} {i : K ⟶ S.X₂} {p : S.X₂ ⟶ Q} {w : i ≫ p = 0}
    (h : (ShortComplex.mk i p w).ShortExact) :
    ∃ (S₁ S₃ : ShortComplex C) (φ : S₁ ⟶ S) (ψ : S ⟶ S₃) (hφψ : φ ≫ ψ = 0) (e₁ : S₁.X₂ ≅ K)
      (e₃ : S₃.X₂ ≅ Q), S₁.ShortExact ∧ S₃.ShortExact ∧ (ShortComplex.mk φ ψ hφψ).ShortExact ∧
        (ShortComplex.mk φ.τ₁ ψ.τ₁ (by rw [← comp_τ₁, hφψ, zero_τ₁])).ShortExact ∧
        (ShortComplex.mk φ.τ₃ ψ.τ₃ (by rw [← comp_τ₃, hφψ, zero_τ₃])).ShortExact ∧
        φ.τ₂ = e₁.hom ≫ i ∧ ψ.τ₂ ≫ e₃.hom = p := by
  have := hS.mono_f
  have : Mono i := h.mono_f
  let S₁ := ShortComplex.mk _ _ (comp_factorThruImage_eq_zero (kernel.condition (i ≫ S.g)))
  have hS₁ : S₁.ShortExact := (exact_kernel (i ≫ S.g)).shortExact_factorThruImage
  have hk : (kernel.ι (i ≫ S.g) ≫ i) ≫ S.g = 0 := by simp
  let φ : S₁ ⟶ S :=
    { τ₁ := hS.exact.lift _ hk
      τ₂ := i
      τ₃ := image.ι (i ≫ S.g)
      comm₁₂ := hS.exact.lift_f _ hk
      comm₂₃ := (image.fac (i ≫ S.g)).symm }
  have : Mono φ.τ₃ := inferInstanceAs (Mono (image.ι _))
  have : Mono φ.τ₁ := by
    have := hS₁.mono_f
    have : Mono (φ.τ₁ ≫ S.f) := by rw [φ.comm₁₂]; infer_instance
    exact mono_of_mono _ S.f
  have : Mono φ := ⟨fun a b h ↦ hom_ext _ _
    ((cancel_mono φ.τ₁).1 congr(($h).τ₁)) ((cancel_mono i).1 congr(($h).τ₂))
    ((cancel_mono φ.τ₃).1 congr(($h).τ₃))⟩
  have := hS₁.epi_g
  -- The bottom row is the cokernel of `φ`; its middle term is the cokernel `Q` of `i`.
  have hφ := TauCeti.cokernelSequence_shortExact φ
  have hc₁ := hφ.map_of_exact π₁
  have hc₂ := hφ.map_of_exact π₂
  have hc₃ := hφ.map_of_exact π₃
  rw [map_π₁_eq] at hc₁
  rw [map_π₂_eq] at hc₂
  rw [map_π₃_eq] at hc₃
  -- The middle component of `φ` is `i` by definition.
  have hφ₂ : IsColimit (CokernelCofork.ofπ (f := i) (cokernel.π φ).τ₂
    (congrArg Hom.τ₂ (cokernel.condition φ))) := hc₂.gIsCokernel
  exact ⟨S₁, cokernel φ, φ, cokernel.π φ, cokernel.condition φ, Iso.refl _,
    hφ₂.coconePointUniqueUpToIso h.gIsCokernel, hS₁,
    hS.of_isColimit_cokernelCofork hS₁.exact φ _ (cokernel.condition φ) (cokernelIsCokernel φ),
    hφ, hc₁, hc₃, (Category.id_comp i).symm,
    hφ₂.comp_coconePointUniqueUpToIso_hom h.gIsCokernel .one⟩

end CategoryTheory.ShortComplex
