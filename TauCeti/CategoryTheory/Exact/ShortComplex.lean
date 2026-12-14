/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Biproduct
public import TauCeti.Algebra.Homology.ShortComplex.Preadditive
public import TauCeti.CategoryTheory.Exact.Functor

/-!
# The componentwise exact structure on short complexes

Let `E` be a Quillen exact structure on an additive category `C`. The category `ShortComplex C`
carries the **componentwise exact structure** `E.shortComplex`. A short complex of short
complexes `D : ShortComplex (ShortComplex C)` is a commutative `3 × 3` diagram with rows `D.X₁`,
`D.X₂`, `D.X₃` and columns `D.map ShortComplex.π₁`, `D.map ShortComplex.π₂`,
`D.map ShortComplex.π₃`; it is a conflation when its three columns are conflations of `E`.

No limits or colimits are assumed in `C`: the kernels, cokernels, pushouts and pullbacks that the
axioms require are those supplied by `E` in each component, assembled into short complexes by
Mathlib's componentwise (co)limits in `ShortComplex C`, which the three projections preserve. The
construction follows the degreewise exact structure `TauCeti.ExactStructure.homologicalComplex` of
`TauCeti/CategoryTheory/Exact/HomologicalComplex.lean`, with the three projections in place of the
evaluations.

By the `3 × 3` lemma the conflations of `E` form an extension-closed full subcategory of
`ShortComplex C` for this structure, which is the exact category of conflations
`TauCeti.ExactStructure.conflationCategory`.

## Main definitions

* `TauCeti.ExactStructure.shortComplex`: the componentwise exact structure on `ShortComplex C`.

## Main results

* `TauCeti.IsKernelCokernelPair.of_π`: a short complex of short complexes whose three columns
  are kernel–cokernel pairs is a kernel–cokernel pair.
* `TauCeti.ExactStructure.shortComplex_conflation_iff`,
  `TauCeti.ExactStructure.shortComplex_isInflation_iff` and
  `TauCeti.ExactStructure.shortComplex_isDeflation_iff`: conflations, inflations and deflations
  are detected componentwise.
* `TauCeti.ExactStructure.isConflationExact_π₁_shortComplex`, `.isConflationExact_π₂_shortComplex`
  and `.isConflationExact_π₃_shortComplex`: the three projections preserve conflations.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Definition 2.1.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

/-- A short complex of short complexes whose three columns are kernel–cokernel pairs is a
kernel–cokernel pair: kernels and cokernels of short complexes may be computed componentwise. -/
theorem IsKernelCokernelPair.of_π [HasZeroMorphisms C] {D : ShortComplex (ShortComplex C)}
    (h₁ : IsKernelCokernelPair (D.map ShortComplex.π₁))
    (h₂ : IsKernelCokernelPair (D.map ShortComplex.π₂))
    (h₃ : IsKernelCokernelPair (D.map ShortComplex.π₃)) : IsKernelCokernelPair D where
  nonempty_fIsKernel := ⟨ShortComplex.isLimitOfIsLimitπ _
    ((isLimitMapConeForkEquiv' ShortComplex.π₁ D.zero).symm h₁.fIsKernel)
    ((isLimitMapConeForkEquiv' ShortComplex.π₂ D.zero).symm h₂.fIsKernel)
    ((isLimitMapConeForkEquiv' ShortComplex.π₃ D.zero).symm h₃.fIsKernel)⟩
  nonempty_gIsCokernel := ⟨ShortComplex.isColimitOfIsColimitπ _
    ((isColimitMapCoconeCoforkEquiv' ShortComplex.π₁ D.zero).symm h₁.gIsCokernel)
    ((isColimitMapCoconeCoforkEquiv' ShortComplex.π₂ D.zero).symm h₂.gIsCokernel)
    ((isColimitMapCoconeCoforkEquiv' ShortComplex.π₃ D.zero).symm h₃.gIsCokernel)⟩

namespace ExactStructure

variable [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C)

/-- The componentwise conflation class on short complexes. -/
private def shortComplexConflationClass : ConflationClass (ShortComplex C) where
  Conflation D := E.Conflation (D.map ShortComplex.π₁) ∧ E.Conflation (D.map ShortComplex.π₂) ∧
    E.Conflation (D.map ShortComplex.π₃)
  isKernelCokernelPair _ hD := .of_π (E.isKernelCokernelPair _ hD.1)
    (E.isKernelCokernelPair _ hD.2.1) (E.isKernelCokernelPair _ hD.2.2)
  isClosedUnderIsomorphisms := ⟨fun e hD =>
    ⟨E.conflation_of_iso (ShortComplex.π₁.mapShortComplex.mapIso e) hD.1,
      E.conflation_of_iso (ShortComplex.π₂.mapShortComplex.mapIso e) hD.2.1,
      E.conflation_of_iso (ShortComplex.π₃.mapShortComplex.mapIso e) hD.2.2⟩⟩

variable {E}

/-- A span of short complexes whose first leg is an inflation in each component is computed
componentwise: its composites with the three projections have colimits, namely the pushouts of
those inflations supplied by `E`. -/
private theorem hasColimit_span_comp_π {S T U : ShortComplex C} {f : S ⟶ T} (g : S ⟶ U)
    (hf : E.IsInflation f.τ₁ ∧ E.IsInflation f.τ₂ ∧ E.IsInflation f.τ₃) :
    HasColimit (span f g ⋙ ShortComplex.π₁) ∧ HasColimit (span f g ⋙ ShortComplex.π₂) ∧
      HasColimit (span f g ⋙ ShortComplex.π₃) :=
  have := E.hasPushouts_inflations.hasPushout g.τ₁ hf.1
  have := E.hasPushouts_inflations.hasPushout g.τ₂ hf.2.1
  have := E.hasPushouts_inflations.hasPushout g.τ₃ hf.2.2
  ⟨hasColimit_of_iso (F := span f.τ₁ g.τ₁) (spanCompIso ShortComplex.π₁ f g),
    hasColimit_of_iso (F := span f.τ₂ g.τ₂) (spanCompIso ShortComplex.π₂ f g),
    hasColimit_of_iso (F := span f.τ₃ g.τ₃) (spanCompIso ShortComplex.π₃ f g)⟩

/-- A cospan of short complexes whose first leg is a deflation in each component is computed
componentwise: its composites with the three projections have limits, namely the pullbacks of
those deflations supplied by `E`. -/
private theorem hasLimit_cospan_comp_π {S T U : ShortComplex C} {f : S ⟶ T} (g : U ⟶ T)
    (hf : E.IsDeflation f.τ₁ ∧ E.IsDeflation f.τ₂ ∧ E.IsDeflation f.τ₃) :
    HasLimit (cospan f g ⋙ ShortComplex.π₁) ∧ HasLimit (cospan f g ⋙ ShortComplex.π₂) ∧
      HasLimit (cospan f g ⋙ ShortComplex.π₃) :=
  have := E.hasPullbacks_deflations.hasPullback g.τ₁ hf.1
  have := E.hasPullbacks_deflations.hasPullback g.τ₂ hf.2.1
  have := E.hasPullbacks_deflations.hasPullback g.τ₃ hf.2.2
  ⟨hasLimit_of_iso (F := cospan f.τ₁ g.τ₁) (cospanCompIso ShortComplex.π₁ f g).symm,
    hasLimit_of_iso (F := cospan f.τ₂ g.τ₂) (cospanCompIso ShortComplex.π₂ f g).symm,
    hasLimit_of_iso (F := cospan f.τ₃ g.τ₃) (cospanCompIso ShortComplex.π₃ f g).symm⟩

/-- A morphism of short complexes which is an inflation in each component is the first map of a
componentwise conflation, whose second map is its cokernel in `ShortComplex C`. -/
private theorem shortComplexConflationClass_isInflation_iff {S T : ShortComplex C}
    (φ : S ⟶ T) : (shortComplexConflationClass E).IsInflation φ ↔
      E.IsInflation φ.τ₁ ∧ E.IsInflation φ.τ₂ ∧ E.IsInflation φ.τ₃ := by
  rw [ConflationClass.isInflation_iff]
  refine ⟨fun ⟨_, _, _, h₁, h₂, h₃⟩ =>
    ⟨E.isInflation_f h₁, E.isInflation_f h₂, E.isInflation_f h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  -- A component of `φ` which is an inflation has a cokernel, that of the conflation witnessing it,
  -- so `φ` has a cokernel in `ShortComplex C`, computed componentwise.
  have hc (G : ShortComplex C ⥤ C) [G.PreservesZeroMorphisms] (h : E.IsInflation (G.map φ)) :
      HasColimit (parallelPair φ 0 ⋙ G) := by
    obtain ⟨M, p, zero, hS⟩ := (ConflationClass.isInflation_iff _ _).mp h
    have : HasCokernel (G.map φ) := ⟨⟨⟨_, (E.isKernelCokernelPair _ hS).gIsCokernel⟩⟩⟩
    exact hasColimit_of_iso (F := parallelPair (G.map φ) 0) (diagramIsoParallelPair _ ≪≫
      parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp))
  have := hc ShortComplex.π₁ h₁
  have := hc ShortComplex.π₂ h₂
  have := hc ShortComplex.π₃ h₃
  -- Each projection carries the cokernel of `φ` to a cokernel of the corresponding inflation.
  have hS (G : ShortComplex C ⥤ C) [G.PreservesZeroMorphisms]
      [PreservesColimit (parallelPair φ 0) G] (h : E.IsInflation (G.map φ)) :
      E.Conflation ((ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)).map G) :=
    E.conflation_of_isColimit_of_isInflation
      ((isColimitMapCoconeCoforkEquiv' G (cokernel.condition φ))
        (isColimitOfPreserves G (cokernelIsCokernel φ))) h
  exact ⟨cokernel φ, cokernel.π φ, cokernel.condition φ, hS _ h₁, hS _ h₂, hS _ h₃⟩

/-- A morphism of short complexes which is a deflation in each component is the second map of a
componentwise conflation, whose first map is its kernel in `ShortComplex C`. -/
private theorem shortComplexConflationClass_isDeflation_iff {S T : ShortComplex C}
    (φ : S ⟶ T) : (shortComplexConflationClass E).IsDeflation φ ↔
      E.IsDeflation φ.τ₁ ∧ E.IsDeflation φ.τ₂ ∧ E.IsDeflation φ.τ₃ := by
  rw [ConflationClass.isDeflation_iff]
  refine ⟨fun ⟨_, _, _, h₁, h₂, h₃⟩ =>
    ⟨E.isDeflation_g h₁, E.isDeflation_g h₂, E.isDeflation_g h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  -- A component of `φ` which is a deflation has a kernel, that of the conflation witnessing it,
  -- so `φ` has a kernel in `ShortComplex C`, computed componentwise.
  have hk (G : ShortComplex C ⥤ C) [G.PreservesZeroMorphisms] (h : E.IsDeflation (G.map φ)) :
      HasLimit (parallelPair φ 0 ⋙ G) := by
    obtain ⟨M, i, zero, hS⟩ := (ConflationClass.isDeflation_iff _ _).mp h
    have : HasKernel (G.map φ) := ⟨⟨⟨_, (E.isKernelCokernelPair _ hS).fIsKernel⟩⟩⟩
    exact hasLimit_of_iso (F := parallelPair (G.map φ) 0) (Iso.symm (diagramIsoParallelPair _ ≪≫
      parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)))
  have := hk ShortComplex.π₁ h₁
  have := hk ShortComplex.π₂ h₂
  have := hk ShortComplex.π₃ h₃
  -- Each projection carries the kernel of `φ` to a kernel of the corresponding deflation.
  have hS (G : ShortComplex C ⥤ C) [G.PreservesZeroMorphisms]
      [PreservesLimit (parallelPair φ 0) G] (h : E.IsDeflation (G.map φ)) :
      E.Conflation ((ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)).map G) :=
    E.conflation_of_isLimit_of_isDeflation
      ((isLimitMapConeForkEquiv' G (kernel.condition φ))
        (isLimitOfPreserves G (kernelIsKernel φ))) h
  exact ⟨kernel φ, kernel.ι φ, kernel.condition φ, hS _ h₁, hS _ h₂, hS _ h₃⟩

variable (E)

/-- Pushouts of componentwise inflations exist, computed componentwise. -/
private theorem shortComplex_hasPushouts :
    (shortComplexConflationClass E).inflations.HasPushouts where
  hasPushout {_ _ _ f} g hf := by
    obtain ⟨_, _, _⟩ :=
      hasColimit_span_comp_π g ((shortComplexConflationClass_isInflation_iff f).1 hf)
    infer_instance

/-- Pullbacks of componentwise deflations exist, computed componentwise. -/
private theorem shortComplex_hasPullbacks :
    (shortComplexConflationClass E).deflations.HasPullbacks where
  hasPullback {_ _ _ f} g hf := by
    obtain ⟨_, _, _⟩ :=
      hasLimit_cospan_comp_π g ((shortComplexConflationClass_isDeflation_iff f).1 hf)
    infer_instance

/-- Componentwise inflations are stable under cobase change: the three projections preserve the
pushout square, which is computed componentwise. -/
private theorem shortComplex_isStableUnderCobaseChange :
    (shortComplexConflationClass E).inflations.IsStableUnderCobaseChange where
  of_isPushout {_ _ _ _ f g _ _} sq hf := by
    have h := (shortComplexConflationClass_isInflation_iff f).1 hf
    obtain ⟨_, _, _⟩ := hasColimit_span_comp_π g h
    obtain ⟨h₁, h₂, h₃⟩ := h
    exact (shortComplexConflationClass_isInflation_iff _).2
      ⟨E.isStableUnderCobaseChange_inflations.of_isPushout (sq.flip.map ShortComplex.π₁).flip h₁,
        E.isStableUnderCobaseChange_inflations.of_isPushout (sq.flip.map ShortComplex.π₂).flip h₂,
        E.isStableUnderCobaseChange_inflations.of_isPushout (sq.flip.map ShortComplex.π₃).flip h₃⟩

/-- Componentwise deflations are stable under base change: the three projections preserve the
pullback square, which is computed componentwise. -/
private theorem shortComplex_isStableUnderBaseChange :
    (shortComplexConflationClass E).deflations.IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ f g _ _} sq hg := by
    have h := (shortComplexConflationClass_isDeflation_iff g).1 hg
    obtain ⟨_, _, _⟩ := hasLimit_cospan_comp_π f h
    obtain ⟨h₁, h₂, h₃⟩ := h
    exact (shortComplexConflationClass_isDeflation_iff _).2
      ⟨E.isStableUnderBaseChange_deflations.of_isPullback (sq.map ShortComplex.π₁) h₁,
        E.isStableUnderBaseChange_deflations.of_isPullback (sq.map ShortComplex.π₂) h₂,
        E.isStableUnderBaseChange_deflations.of_isPullback (sq.map ShortComplex.π₃) h₃⟩

/-- **The componentwise exact structure on short complexes.** A short complex of short complexes
is a conflation when its three columns are conflations of `E`. -/
noncomputable def shortComplex : ExactStructure (ShortComplex C) where
  toConflationClass := shortComplexConflationClass E
  isInflation_id S := (shortComplexConflationClass_isInflation_iff _).2
    ⟨E.isInflation_id S.X₁, E.isInflation_id S.X₂, E.isInflation_id S.X₃⟩
  isDeflation_id S := (shortComplexConflationClass_isDeflation_iff _).2
    ⟨E.isDeflation_id S.X₁, E.isDeflation_id S.X₂, E.isDeflation_id S.X₃⟩
  isInflation_comp f g hf hg := by
    obtain ⟨hf₁, hf₂, hf₃⟩ := (shortComplexConflationClass_isInflation_iff f).1 hf
    obtain ⟨hg₁, hg₂, hg₃⟩ := (shortComplexConflationClass_isInflation_iff g).1 hg
    exact (shortComplexConflationClass_isInflation_iff _).2 ⟨E.isInflation_comp _ _ hf₁ hg₁,
      E.isInflation_comp _ _ hf₂ hg₂, E.isInflation_comp _ _ hf₃ hg₃⟩
  isDeflation_comp f g hf hg := by
    obtain ⟨hf₁, hf₂, hf₃⟩ := (shortComplexConflationClass_isDeflation_iff f).1 hf
    obtain ⟨hg₁, hg₂, hg₃⟩ := (shortComplexConflationClass_isDeflation_iff g).1 hg
    exact (shortComplexConflationClass_isDeflation_iff _).2 ⟨E.isDeflation_comp _ _ hf₁ hg₁,
      E.isDeflation_comp _ _ hf₂ hg₂, E.isDeflation_comp _ _ hf₃ hg₃⟩
  hasPushouts_inflations := shortComplex_hasPushouts E
  isStableUnderCobaseChange_inflations := shortComplex_isStableUnderCobaseChange E
  hasPullbacks_deflations := shortComplex_hasPullbacks E
  isStableUnderBaseChange_deflations := shortComplex_isStableUnderBaseChange E

/-- A short complex of short complexes is a conflation for the componentwise exact structure
exactly when its three columns are conflations. -/
@[simp]
theorem shortComplex_conflation_iff (D : ShortComplex (ShortComplex C)) :
    E.shortComplex.Conflation D ↔ E.Conflation (D.map ShortComplex.π₁) ∧
      E.Conflation (D.map ShortComplex.π₂) ∧ E.Conflation (D.map ShortComplex.π₃) :=
  Iff.rfl

/-- A morphism of short complexes is an inflation for the componentwise exact structure exactly
when its three components are inflations. -/
@[simp]
theorem shortComplex_isInflation_iff {S T : ShortComplex C} (φ : S ⟶ T) :
    E.shortComplex.IsInflation φ ↔
      E.IsInflation φ.τ₁ ∧ E.IsInflation φ.τ₂ ∧ E.IsInflation φ.τ₃ :=
  shortComplexConflationClass_isInflation_iff φ

/-- A morphism of short complexes is a deflation for the componentwise exact structure exactly
when its three components are deflations. -/
@[simp]
theorem shortComplex_isDeflation_iff {S T : ShortComplex C} (φ : S ⟶ T) :
    E.shortComplex.IsDeflation φ ↔
      E.IsDeflation φ.τ₁ ∧ E.IsDeflation φ.τ₂ ∧ E.IsDeflation φ.τ₃ :=
  shortComplexConflationClass_isDeflation_iff φ

/-- The first projection preserves conflations of the componentwise exact structure. -/
theorem isConflationExact_π₁_shortComplex :
    E.shortComplex.IsConflationExact E ShortComplex.π₁ :=
  ⟨fun hD => hD.1⟩

/-- The second projection preserves conflations of the componentwise exact structure. -/
theorem isConflationExact_π₂_shortComplex :
    E.shortComplex.IsConflationExact E ShortComplex.π₂ :=
  ⟨fun hD => hD.2.1⟩

/-- The third projection preserves conflations of the componentwise exact structure. -/
theorem isConflationExact_π₃_shortComplex :
    E.shortComplex.IsConflationExact E ShortComplex.π₃ :=
  ⟨fun hD => hD.2.2⟩

end ExactStructure

end TauCeti
