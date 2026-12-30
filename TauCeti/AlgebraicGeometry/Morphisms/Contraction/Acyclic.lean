/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.FirstCohomology
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine

/-!
# Contractions with vanishing first direct image

For a morphism `p : D ⟶ S`, we call `c : C ⟶ D` a *one-acyclic contraction over `S`*
(`IsOneAcyclicContraction c p`) if, after every base change `S' ⟶ S`, it is a contraction with
`R¹ c_* 𝒪_C = 0`, as is the contraction of a curve to its stable model (the Stacks Project,
[Lemma 53.25.2, Tag 0E7Q](https://stacks.math.columbia.edu/tag/0E7Q)). Base change of `S` and
composition preserve this.
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u

variable {C D S : Scheme.{u}}

namespace TauCeti.AlgebraicGeometry

/-- For `p : D ⟶ S`, a morphism `c : C ⟶ D` is a **one-acyclic contraction over `S`** if its base
change `c' : C ×_S S' ⟶ D ×_S S'` along every `S' ⟶ S` is a contraction with `R¹ c'_* 𝒪 = 0`. -/
structure IsOneAcyclicContraction (c : C ⟶ D) (p : D ⟶ S) : Prop where
  /-- The base change to every scheme over `S` is a contraction. -/
  isContraction ⦃S' D' C' : Scheme.{u}⦄ ⦃b : S' ⟶ S⦄ ⦃p' : D' ⟶ S'⦄ ⦃b₁ : D' ⟶ D⦄
    ⦃c' : C' ⟶ D'⦄ ⦃b₂ : C' ⟶ C⦄ (H₁ : IsPullback b₁ p' p b) (H₂ : IsPullback b₂ c' c b₁) :
    IsContraction c'
  /-- The first direct image of the structure sheaf vanishes after every base change of `S`. -/
  isZero_higherDirectImage_one ⦃S' D' C' : Scheme.{u}⦄ ⦃b : S' ⟶ S⦄ ⦃p' : D' ⟶ S'⦄ ⦃b₁ : D' ⟶ D⦄
    ⦃c' : C' ⟶ D'⦄ ⦃b₂ : C' ⟶ C⦄ (H₁ : IsPullback b₁ p' p b) (H₂ : IsPullback b₂ c' c b₁) :
    IsZero ((c'.higherDirectImage 1).obj (InvertibleSheaf.trivial C').obj)

/-- `IsOneAcyclicContraction c p` as a single condition on each base change along `S' ⟶ S`. -/
theorem isOneAcyclicContraction_iff (c : C ⟶ D) (p : D ⟶ S) :
    IsOneAcyclicContraction c p ↔ ∀ ⦃S' D' C' : Scheme.{u}⦄ ⦃b : S' ⟶ S⦄ ⦃p' : D' ⟶ S'⦄
      ⦃b₁ : D' ⟶ D⦄ ⦃c' : C' ⟶ D'⦄ ⦃b₂ : C' ⟶ C⦄, IsPullback b₁ p' p b → IsPullback b₂ c' c b₁ →
        IsContraction c' ∧
          IsZero ((c'.higherDirectImage 1).obj (InvertibleSheaf.trivial C').obj) :=
  ⟨fun h _ _ _ _ _ _ _ _ H₁ H₂ ↦ ⟨h.isContraction H₁ H₂, h.isZero_higherDirectImage_one H₁ H₂⟩,
    fun h ↦ ⟨fun _ _ _ _ _ _ _ _ H₁ H₂ ↦ (h H₁ H₂).1, fun _ _ _ _ _ _ _ _ H₁ H₂ ↦ (h H₁ H₂).2⟩⟩

namespace IsOneAcyclicContraction

variable {c : C ⟶ D} {p : D ⟶ S}

/-- A one-acyclic contraction over `S` is a contraction. -/
theorem toIsContraction (h : IsOneAcyclicContraction c p) : IsContraction c :=
  h.isContraction (IsPullback.id_horiz p) (IsPullback.id_horiz c)

/-- A one-acyclic contraction `c : C ⟶ D` over `S` has `R¹ c_* 𝒪_C = 0`. -/
theorem isZero_higherDirectImage_one_trivial (h : IsOneAcyclicContraction c p) :
    IsZero ((c.higherDirectImage 1).obj (InvertibleSheaf.trivial C).obj) :=
  h.isZero_higherDirectImage_one (IsPullback.id_horiz p) (IsPullback.id_horiz c)

/-- An isomorphism `C ⟶ D` is a one-acyclic contraction over every `S`. -/
theorem of_isIso (c : C ⟶ D) [IsIso c] (p : D ⟶ S) : IsOneAcyclicContraction c p where
  isContraction _ _ _ _ _ _ _ _ _ H₂ := have := H₂.isIso_snd_of_isIso; inferInstance
  isZero_higherDirectImage_one _ _ _ _ _ _ c' _ _ H₂ :=
    have := H₂.isIso_snd_of_isIso; c'.isZero_higherDirectImage_succ_of_isAffineHom _ 0

/-- One-acyclic contractions over `S` are stable under base change of `S`. -/
theorem of_isPullback (h : IsOneAcyclicContraction c p) {S' D' C' : Scheme.{u}} {b : S' ⟶ S}
    {p' : D' ⟶ S'} {b₁ : D' ⟶ D} {c' : C' ⟶ D'} {b₂ : C' ⟶ C} (H₁ : IsPullback b₁ p' p b)
    (H₂ : IsPullback b₂ c' c b₁) : IsOneAcyclicContraction c' p' where
  isContraction _ _ _ _ _ _ _ _ K₁ K₂ := h.isContraction (K₁.paste_horiz H₁) (K₂.paste_horiz H₂)
  isZero_higherDirectImage_one _ _ _ _ _ _ _ _ K₁ K₂ :=
    h.isZero_higherDirectImage_one (K₁.paste_horiz H₁) (K₂.paste_horiz H₂)

/-- One-acyclic contractions over `S` are stable under composition: if `c : C ⟶ D` and `d : D ⟶ E`
are one-acyclic contractions over `S`, for `q : E ⟶ S` and `d ≫ q : D ⟶ S`, then so is `c ≫ d`. -/
theorem comp {E : Scheme.{u}} {c : C ⟶ D} {d : D ⟶ E} {q : E ⟶ S}
    (hc : IsOneAcyclicContraction c (d ≫ q)) (hd : IsOneAcyclicContraction d q) :
    IsOneAcyclicContraction (c ≫ d) q := by
  refine (isOneAcyclicContraction_iff _ _).mpr fun S' E' C' b q' b₁ e b₂ H₁ H ↦ ?_
  -- The base change `e` of `c ≫ d` is the composite of base changes `c'` of `c` and `d'` of `d`.
  have K₂ := IsPullback.of_hasPullback d b₁
  obtain ⟨c', rfl, K₁⟩ : ∃ c', c' ≫ pullback.snd d b₁ = e ∧
      IsPullback b₂ c' c (pullback.fst d b₁) := ⟨_, K₂.lift_snd _ _ _, H.of_bot' K₂⟩
  have := hc.isContraction (K₂.paste_vert H₁) K₁
  have := hd.isContraction H₁ K₂
  exact ⟨inferInstance, (c'.higherDirectImageOneTrivialCompIso IsContraction.isIso_app
    (hc.isZero_higherDirectImage_one (K₂.paste_vert H₁) K₁) _).isZero_iff.mpr
      (hd.isZero_higherDirectImage_one H₁ K₂)⟩

end IsOneAcyclicContraction

end TauCeti.AlgebraicGeometry
