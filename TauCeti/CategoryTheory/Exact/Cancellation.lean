/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import TauCeti.CategoryTheory.Exact.Opposite
import TauCeti.CategoryTheory.Exact.BaseChange
import TauCeti.CategoryTheory.Exact.Biproduct
import TauCeti.CategoryTheory.Exact.Split
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel

/-!
# Cancellation of inflations and deflations

In an exact category, if `f ≫ g` is an inflation then `f` need not be one, even when `g` is an
inflation. For example, let `X ⟶ Y` be a split monomorphism of finitely generated free modules
whose cokernel `P` is stably free but not free, and let `Y ⟶ Y ⊕ F` be the inclusion, where `P ⊕ F`
is free. For the split exact structure on finitely generated free modules both `Y ⟶ Y ⊕ F` and the
composite are inflations, but `X ⟶ Y` is not.

This file studies the exact categories in which inflations can be cancelled.

* If every split epimorphism of the category has a kernel, then `f` is an inflation as soon as some
  composite `f ≫ g` is. This includes the idempotent complete categories. Dually,
  in an idempotent complete category `g` is a deflation as soon as some composite `f ≫ g` is.
* If `f` is an inflation whenever `f ≫ g` and `g` are, then dually `g` is a deflation whenever
  `f ≫ g` and `f` are.

Both properties are expressed by Mathlib's classes `MorphismProperty.HasOfPostcompProperty` and
`MorphismProperty.HasOfPrecompProperty`.

## Main results

* `TauCeti.ExactStructure.hasOfPostcompProperty_inflations_top`: cancellation of inflations if the
  split epimorphisms have kernels, with an instance for idempotent complete categories and a dual
  instance for deflations.
* `TauCeti.ExactStructure.hasOfPrecompProperty_deflations_iff`: cancellation of deflations among
  deflations is equivalent to cancellation of inflations among inflations.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Section 7, in particular Proposition 7.6.
-/

public section

open CategoryTheory Limits

universe v u

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- If `f ≫ g` is an inflation, then so is the morphism `(f, 0) : X ⟶ Y ⊞ Z`. -/
private theorem isInflation_biprod_lift_zero {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : E.IsInflation (f ≫ g)) : E.IsInflation (biprod.lift f (0 : X ⟶ Z)) := by
  have h₁ := E.isInflation_of_split_isInflation (split_isInflation_biprod_lift_id_right f)
  have h₂ := E.isInflation_comp _ _ h₁ (E.isInflation_id_biprod h Y)
  -- The shear `(y, z) ↦ (y, z - g y)` carries the inflation `(f, f ≫ g)` to `(f, 0)`.
  let e : Y ⊞ Z ≅ Y ⊞ Z := Biprod.unipotentUpper (-g)
  have he : (biprod.lift f (𝟙 X) ≫ biprod.map (𝟙 Y) (f ≫ g)) ≫ e.hom = biprod.lift f 0 := by
    ext <;> simp [e]
  exact he ▸ E.isInflation_comp _ _ h₂ (E.isInflation_of_isIso e.hom)

/-- **Cancellation of inflations.** If every split epimorphism has a kernel, then a morphism `f` is
an inflation as soon as some composite `f ≫ g` is one. -/
theorem hasOfPostcompProperty_inflations_top
    (hC : ∀ ⦃X Y : C⦄ (p : X ⟶ Y) [IsSplitEpi p], HasKernel p) :
    E.inflations.HasOfPostcompProperty ⊤ where
  of_postcomp {X Y Z} f g _ h := by
    obtain ⟨Q, c, hc, hS⟩ := (E.isInflation_iff _).1 (E.isInflation_biprod_lift_zero h)
    have hpair := E.isKernelCokernelPair _ hS
    -- The cokernel `Q` of `(f, 0)` has `Z` as a direct summand. The kernel `K` of `Q ⟶ Z` is the
    -- cokernel of `f`.
    obtain ⟨p, hp⟩ : ∃ p : Q ⟶ Z, c ≫ p = biprod.snd :=
      ⟨hpair.desc biprod.snd (by simp), hpair.g_desc _ _⟩
    have : IsSplitEpi p := ⟨⟨biprod.inr ≫ c, by simp [hp]⟩⟩
    have := hC p
    have sq : IsPullback biprod.inl (kernel.lift p (biprod.inl ≫ c) (by simp [hp])) c
        (kernel.ι p) := by
      refine .of_bot ?_ (by simp) (IsPullback.kernel_ι p)
      simp [hp]
    have hf : baseChangeι (ShortComplex.mk _ c hc) sq = f := by
      rw [← cancel_mono (biprod.inl : Y ⟶ Y ⊞ Z), baseChangeι_fst]
      ext <;> simp
    have h' := E.conflation_baseChange hS sq
    rw [baseChange_def] at h'
    exact hf ▸ E.isInflation_f h'

/-- In an exact category which is idempotent complete, a morphism `f` is an inflation as soon as
some composite `f ≫ g` is one. -/
instance [IsIdempotentComplete C] : E.inflations.HasOfPostcompProperty ⊤ :=
  E.hasOfPostcompProperty_inflations_top fun X Y p _ ↦ by
    have := (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels C).1 inferInstance X
      (p ≫ section_ p) (by simp)
    exact ⟨⟨_, isKernelOfComp (section_ p) _ (kernelIsKernel (p ≫ section_ p))
      (by simp [← cancel_mono (section_ p)]) rfl⟩⟩

/-- In an exact category which is idempotent complete, a morphism `g` is a deflation as soon as
some composite `f ≫ g` is one. -/
instance [IsIdempotentComplete C] : E.deflations.HasOfPrecompProperty ⊤ where
  of_precomp f g _ h := by
    have hop : E.op.IsInflation (g.op ≫ f.op) := (E.op_isInflation_iff _).2 h
    exact (E.op_isInflation_iff _).1 (E.op.inflations.of_postcomp (W' := ⊤) _ _ trivial hop)

/-- In an exact category which is idempotent complete, inflations can be cancelled among
inflations. -/
instance [IsIdempotentComplete C] : E.inflations.HasOfPostcompProperty E.inflations :=
  .of_le _ ⊤ le_top

/-- **Cancellation of deflations.** If inflations can be cancelled among inflations, then `q` is a
deflation whenever `p ≫ q` and `p` are. -/
instance hasOfPrecompProperty_deflations [E.inflations.HasOfPostcompProperty E.inflations] :
    E.deflations.HasOfPrecompProperty E.deflations where
  of_precomp {X Y Z} p q hp hpq := by
    -- The kernel of `p` is contained in that of `p ≫ q` through an inflation, and the quotient is
    -- the kernel of `q` by the Noether isomorphism.
    obtain ⟨K, k, hk, hS⟩ := (E.isDeflation_iff _).1 hp
    obtain ⟨L, l, hl, hT⟩ := (E.isDeflation_iff _).1 hpq
    have hpair := E.isKernelCokernelPair _ hT
    obtain ⟨m, rfl⟩ : ∃ m : K ⟶ L, m ≫ l = k :=
      ⟨hpair.lift k (by simp [reassoc_of% hk]), hpair.lift_f _ _⟩
    have hm : E.IsInflation m :=
      E.inflations.of_postcomp (W' := E.inflations) m l (E.isInflation_f hT) (E.isInflation_f hS)
    obtain ⟨N, n, hn, hR⟩ := (E.isInflation_iff _).1 hm
    obtain ⟨α, β, hαβ, hU, -, hβ⟩ := E.exists_conflation_of_conflation_comp hR hT hS
    have : Epi p := ConflationClass.IsDeflation.epi hp
    obtain rfl : β = q := (cancel_epi p).1 hβ
    exact E.isDeflation_g hU

/-- Deflations can be cancelled among deflations exactly when inflations can be cancelled among
inflations. -/
theorem hasOfPrecompProperty_deflations_iff :
    E.deflations.HasOfPrecompProperty E.deflations ↔
      E.inflations.HasOfPostcompProperty E.inflations := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ E.hasOfPrecompProperty_deflations⟩
  have : E.op.inflations.HasOfPostcompProperty E.op.inflations := by
    rw [op_inflations]
    infer_instance
  have h := E.op.hasOfPrecompProperty_deflations
  rw [op_deflations] at h
  simpa only [MorphismProperty.unop_op] using
    (inferInstance : E.inflations.op.unop.HasOfPostcompProperty E.inflations.op.unop)

end TauCeti.ExactStructure
