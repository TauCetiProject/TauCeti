/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.LinearAlgebra.Exact

/-!
# Low-degree finiteness and the Ext dimension difference

For a short exact sequence `0 → A → B → Q → 0`, finiteness of `Extⁿ(P,Q)` and vanishing of
`Extⁿ⁺¹(P,Q)` make finiteness of `Extⁿ⁺¹(P,A)` equivalent to finiteness of `Extⁿ⁺¹(P,B)`.
In degrees zero and one, the dimension difference `dim Hom - dim Ext¹` is additive when
`Ext¹(P,Q)` vanishes. No finiteness or vanishing in degree two or above is required.

For the contravariant functor `Hom(-,Y)` the dimension is additive on the sequence when `Ext¹(Q,Y)`
vanishes (`TauCeti.rank_hom_eq_add_of_ext_one_eq_zero`). This is an equality of cardinals and needs
no finiteness.

This is the algebraic input for the point-twist induction in analytic Riemann–Roch: Q is a
skyscraper sheaf, its H⁰ is one-dimensional and its H¹ vanishes. It does not prove analytic
cohomology finiteness; that argument must first establish finiteness for the structure sheaf.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §16.
* C. Weibel, *An Introduction to Homological Algebra*, §§2.4–2.7.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Module

namespace TauCeti

universe w v u t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (k : Type t) [Field k] [Linear k C] {S : ShortComplex C} (hS : S.ShortExact) (P : C)

omit [HasExt C] in
/-- Composition with an epimorphism is injective, as a linear map. -/
private theorem injective_leftComp_of_epi {X Z : C} (g : X ⟶ Z) [Epi g] (Y : C) :
    Function.Injective (Linear.leftComp k Y g) := fun a b h => by
  rw [Linear.leftComp_apply, Linear.leftComp_apply] at h
  exact (cancel_epi g).mp h

include hS

omit [HasExt C] in
/-- `Hom(S.X₃, Y) → Hom(S.X₂, Y) → Hom(S.X₁, Y)` is exact in the middle. -/
theorem exact_leftComp (Y : C) :
    Function.Exact (Linear.leftComp k Y S.g) (Linear.leftComp k Y S.f) := fun a => by
  have := hS.epi_g
  simp only [Linear.leftComp_apply, Set.mem_range]
  constructor
  · exact fun ha => ⟨hS.exact.desc a ha, hS.exact.g_desc a ha⟩
  · rintro ⟨b, rfl⟩
    rw [S.zero_assoc, zero_comp]

/-- Finiteness propagates in both directions across an extension with a finite cohomology
contribution in degree n and no contribution in degree n+1. No later Ext group is constrained. -/
theorem finiteDimensional_ext_succ_iff_of_subsingleton (n : ℕ)
    [FiniteDimensional k (Ext.{w} P S.X₃ n)] [Subsingleton (Ext.{w} P S.X₃ (n + 1))] :
    FiniteDimensional k (Ext.{w} P S.X₁ (n + 1)) ↔
      FiniteDimensional k (Ext.{w} P S.X₂ (n + 1)) := by
  constructor
  · intro _
    exact (exact_postcompOfLinear k hS P (n + 1)).moduleFinite
  · intro _
    exact (exact_postcompOfLinear₁ k hS P n (n + 1) rfl).moduleFinite

/-- The degree-zero/one dimension difference is additive across a short exact sequence with
vanishing Ext¹ of the quotient. This needs only the displayed low-degree finiteness. -/
theorem finrank_ext_zero_sub_finrank_ext_one_add
    [FiniteDimensional k (Ext.{w} P S.X₂ 0)]
    [FiniteDimensional k (Ext.{w} P S.X₁ 1)]
    [Subsingleton (Ext.{w} P S.X₃ 1)] :
    (finrank k (Ext.{w} P S.X₂ 0) : ℤ) - finrank k (Ext.{w} P S.X₂ 1) =
      ((finrank k (Ext.{w} P S.X₁ 0) : ℤ) - finrank k (Ext.{w} P S.X₁ 1)) +
        finrank k (Ext.{w} P S.X₃ 0) := by
  have : FiniteDimensional k (Ext.{w} P S.X₃ 0) :=
    (exact_postcompOfLinear₃ k hS P 0 1 rfl).moduleFinite
  have : FiniteDimensional k (Ext.{w} P S.X₂ 1) :=
    (finiteDimensional_ext_succ_iff_of_subsingleton k hS P 0).1 inferInstance
  have := hS.mono_f
  let f₀ := Ext.postcompOfLinear (Ext.mk₀ S.f) k P (add_zero 0)
  let g₀ := Ext.postcompOfLinear (Ext.mk₀ S.g) k P (add_zero 0)
  let δ : Ext.{w} P S.X₃ 0 →ₗ[k] Ext.{w} P S.X₁ 1 :=
    Ext.postcompOfLinear hS.extClass k P rfl
  let f₁ := Ext.postcompOfLinear (Ext.mk₀ S.f) k P (add_zero 1)
  let g₁ := Ext.postcompOfLinear (Ext.mk₀ S.g) k P (add_zero 1)
  have hfg₀ : Function.Exact f₀ g₀ := exact_postcompOfLinear k hS P 0
  have hgδ : Function.Exact g₀ δ := exact_postcompOfLinear₃ k hS P 0 1 rfl
  have hδf : Function.Exact δ f₁ := exact_postcompOfLinear₁ k hS P 0 1 rfl
  have hfg₁ : Function.Exact f₁ g₁ := exact_postcompOfLinear k hS P 1
  have hf₀ : Function.Injective f₀ := Ext.postcomp_mk₀_injective_of_mono P S.f
  have hf₁ : Function.Surjective f₁ := fun x ↦ (hfg₁ x).1 (Subsingleton.elim _ _)
  have : FiniteDimensional k (Ext.{w} P S.X₁ 0) := Module.Finite.of_injective f₀ hf₀
  have hdim := f₀.finrank_sub_finrank_sub_finrank_of_exact g₀ δ f₁ hfg₀ hgδ hδf
  rw [LinearMap.ker_eq_bot.2 hf₀, finrank_bot] at hdim
  have hdimf₁ := f₁.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hf₁, finrank_top] at hdimf₁
  omega

/-- The dimension of `Hom(-, Y)` is additive on a short exact sequence whose third term has no
first extensions by `Y`. -/
theorem rank_hom_eq_add_of_ext_one_eq_zero {Y : C} (h : ∀ x : Ext.{w} S.X₃ Y 1, x = 0) :
    Module.rank k (S.X₂ ⟶ Y) = Module.rank k (S.X₁ ⟶ Y) + Module.rank k (S.X₃ ⟶ Y) := by
  have := hS.epi_g
  have hf : Function.Surjective (Linear.leftComp k Y S.f) := fun a => by
    simpa only [Linear.leftComp_apply] using hS.exists_f_comp_eq_of_ext_eq_zero h a
  rw [← LinearMap.rank_range_add_rank_ker (Linear.leftComp k Y S.f), rank_range_of_surjective _ hf,
    (exact_leftComp k hS Y).linearMap_ker_eq,
    rank_range_of_injective _ (injective_leftComp_of_epi k S.g Y)]

end TauCeti
