/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AlmostSplit.Sequence
public import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.CategoryTheory.AlmostSplit.Minimal
import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Derived
import TauCeti.CategoryTheory.Exact.YonedaExt.AlmostSplit

/-!
# Almost-split maps and their derived extension classes

The first map of a short exact sequence is left almost split exactly when its extension
class is nonzero and is killed by pushforward along every map out of the first term
that is not a split monomorphism. This converts an extension class constructed by
Auslander–Reiten duality into the factorization property of an actual sequence.

The factorization test uses the kernel of `TauCeti.homBoundary`, computed from Mathlib's
contravariant long exact Ext sequence. No finiteness or linearity assumption is needed.

When the right-hand end has a local endomorphism ring, the same condition characterizes almost-split
sequences (`CategoryTheory.ShortComplex.ShortExact.isAlmostSplit_iff_extClass`).

For an almost-split sequence with endpoints `X` and `Z` and extension class `δ`,
pushforward kills `δ` along every radical morphism out of `X`, and pullback kills `δ`
along every radical morphism into `Z`. When `Z` admits a projective presentation,
the classes in `Ext¹(Z, X)` killed by the radical of `End X` are precisely the
pushforwards of `δ` by endomorphisms of `X`. The pullbacks of `δ` by endomorphisms of
`Z` similarly form the annihilator of the radical of `End Z`. Both descriptions follow
from the corresponding results for Yoneda extensions by comparison with derived Ext.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge University Press (1995), Section V.1.
* O. Iyama, H. Nakaoka, Y. Palu, *Auslander–Reiten theory in extriangulated categories*,
  arXiv:1805.03776v3, Proposition 2.14(2).
-/

public section

namespace CategoryTheory.ShortComplex

open CategoryTheory.Abelian TauCeti TauCeti.ExactStructure

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {S : ShortComplex C}

namespace ShortExact

/-- A short exact sequence starts with a left almost-split map exactly when its class
is nonzero and every pushforward along a map that is not a split monomorphism vanishes. -/
theorem isLeftAlmostSplit_f_iff_extClass (hS : S.ShortExact) :
    IsLeftAlmostSplit S.f ↔ hS.extClass ≠ 0 ∧
      ∀ (N : C) (g : S.X₁ ⟶ N), ¬ IsSplitMono g →
        hS.extClass.comp (Ext.mk₀ g) (add_zero 1) = 0 := by
  have hfactor (N : C) (g : S.X₁ ⟶ N) :
      hS.extClass.comp (Ext.mk₀ g) (add_zero 1) = 0 ↔
        ∃ h : S.X₂ ⟶ N, S.f ≫ h = g := by
    simpa only [LinearMap.mem_ker, homBoundary_apply, LinearMap.mem_range,
      Linear.leftComp_apply] using
      (SetLike.ext_iff.mp (ker_homBoundary ℤ hS N) g)
  constructor
  · intro hf
    refine ⟨?_, fun N g hg ↦ (hfactor N g).mpr (hf.factors N g hg)⟩
    intro hz
    obtain ⟨r, hr⟩ := (hfactor S.X₁ (𝟙 S.X₁)).mp (by simp [hz])
    exact hf.not_isSplitMono (IsSplitMono.mk' ⟨r, hr⟩)
  · rintro ⟨hne, hkill⟩
    refine isLeftAlmostSplit_iff.mpr ⟨?_, fun N g hg ↦ (hfactor N g).mp (hkill N g hg)⟩
    intro hs
    have hz := (hfactor S.X₁ (𝟙 S.X₁)).mpr
      ⟨retraction S.f, IsSplitMono.id S.f⟩
    exact hne (by simpa using hz)

/-- **The extension-class criterion in an abelian category**: a short exact sequence with local
right-hand endomorphism ring is almost split exactly when its class is nonzero and is killed by
pushforward along every map out of the first term that is not a split monomorphism. -/
theorem isAlmostSplit_iff_extClass (hS : S.ShortExact) [IsLocalRing (End S.X₃)] :
    S.IsAlmostSplit ↔ hS.extClass ≠ 0 ∧
      ∀ (N : C) (g : S.X₁ ⟶ N), ¬ IsSplitMono g →
        hS.extClass.comp (Ext.mk₀ g) (add_zero 1) = 0 :=
  hS.isAlmostSplit_iff_isLeftAlmostSplit.trans hS.isLeftAlmostSplit_f_iff_extClass

/-- Pushing forward along a radical map kills the class of a short exact sequence
whose first map is left almost split. -/
theorem extClass_comp_of_mem_jacobsonRadical (hS : S.ShortExact) (hi : IsLeftAlmostSplit S.f)
    {Y : C} {f : S.X₁ ⟶ Y} (hf : f ∈ jacobsonRadical S.X₁ Y) :
    hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 := by
  have := hi.isLocalRing_end
  exact (hS.isLeftAlmostSplit_f_iff_extClass.mp hi).2 Y f
    (mem_jacobsonRadical_iff_not_isSplitMono.mp hf)

/-- Pulling back along a radical map kills the class of a short exact sequence
whose last map is right almost split. -/
theorem comp_extClass_of_mem_jacobsonRadical (hS : S.ShortExact) (hp : IsRightAlmostSplit S.g)
    {Y : C} {f : Y ⟶ S.X₃} (hf : f ∈ jacobsonRadical Y S.X₃) :
    (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 := by
  have := hp.isLocalRing_end
  obtain ⟨g, rfl⟩ := hp.factors Y f (mem_jacobsonRadical_iff_not_isSplitEpi.mp hf)
  rw [← Ext.mk₀_comp_mk₀_assoc, hS.comp_extClass, Ext.comp_zero]

/-- Every nonzero class with the same right endpoint can be pushed forward to the
class of a short exact sequence whose last map is right almost split. -/
theorem exists_postcomp_eq_extClass_of_isRightAlmostSplit (hS : S.ShortExact)
    (hg : IsRightAlmostSplit S.g) {X : C} [Nonempty (CategoryTheory.ProjectivePresentation S.X₃)]
    {α : Ext.{w} S.X₃ X 1} (hα : α ≠ 0) :
    ∃ a : X ⟶ S.X₁, α.comp (Ext.mk₀ a) (add_zero 1) = hS.extClass := by
  let e := Extension.ofShortExact S hS
  obtain ⟨ξ, rfl⟩ := Ext1.toExt_surjective _ _ α
  have he := (congrArg (fun T : ShortComplex C ↦ IsRightAlmostSplit T.g)
    (Extension.ofShortExact_shortComplex S hS)).mpr hg
  obtain ⟨a, ha⟩ := e.exists_pushout_eq_mk_of_isRightAlmostSplit he
    ((Ext1.toExt_eq_zero_iff ξ).not.mp hα)
  refine ⟨a, ?_⟩
  rw [← Ext1.toExt_pushout, ha]
  exact Ext1.toExt_mk_ofShortExact S hS

/-- Every nonzero class with the same left endpoint can be pulled back to the
class of a short exact sequence whose first map is left almost split. -/
theorem exists_precomp_eq_extClass_of_isLeftAlmostSplit (hS : S.ShortExact)
    (hf : IsLeftAlmostSplit S.f) {Z : C} [Nonempty (CategoryTheory.ProjectivePresentation Z)]
    {α : Ext.{w} Z S.X₁ 1} (hα : α ≠ 0) :
    ∃ c : S.X₃ ⟶ Z, (Ext.mk₀ c).comp α (zero_add 1) = hS.extClass := by
  let e := Extension.ofShortExact S hS
  obtain ⟨ξ, rfl⟩ := Ext1.toExt_surjective _ _ α
  have he := (congrArg (fun T : ShortComplex C ↦ IsLeftAlmostSplit T.f)
    (Extension.ofShortExact_shortComplex S hS)).mpr hf
  obtain ⟨c, hc⟩ := e.exists_pullback_eq_mk_of_isLeftAlmostSplit he
    ((Ext1.toExt_eq_zero_iff ξ).not.mp hα)
  refine ⟨c, ?_⟩
  rw [← Ext1.toExt_pullback, hc]
  exact Ext1.toExt_mk_ofShortExact S hS

end ShortExact

namespace IsAlmostSplit

variable [Nonempty (CategoryTheory.ProjectivePresentation S.X₃)]

/-- The classes killed by all radical endomorphisms of the left endpoint are exactly
the pushforwards of the almost-split class by endomorphisms of that endpoint. -/
theorem forall_radical_postcomp_eq_zero_iff (hS : S.IsAlmostSplit) (α : Ext.{w} S.X₃ S.X₁ 1) :
    (∀ a ∈ jacobsonRadical S.X₁ S.X₁, α.comp (Ext.mk₀ a) (add_zero 1) = 0) ↔
      ∃ b : S.X₁ ⟶ S.X₁, hS.shortExact.extClass.comp (Ext.mk₀ b) (add_zero 1) = α := by
  let e := Extension.ofShortExact S hS.shortExact
  obtain ⟨ξ, rfl⟩ := Ext1.toExt_surjective _ _ α
  have he : e.shortComplex.IsAlmostSplit := by
    simpa only [e, Extension.ofShortExact_shortComplex] using hS
  rw [← Ext1.toExt_mk_ofShortExact S hS.shortExact]
  simpa only [← Ext1.toExt_pushout, Ext1.toExt_eq_zero_iff,
    Ext1.toExt_injective.eq_iff] using
    e.forall_radical_pushout_eq_zero_iff he ξ

/-- The classes killed by all radical endomorphisms of the right endpoint are exactly
the pullbacks of the almost-split class by endomorphisms of that endpoint. -/
theorem forall_radical_precomp_eq_zero_iff (hS : S.IsAlmostSplit) (α : Ext.{w} S.X₃ S.X₁ 1) :
    (∀ c ∈ jacobsonRadical S.X₃ S.X₃, (Ext.mk₀ c).comp α (zero_add 1) = 0) ↔
      ∃ d : S.X₃ ⟶ S.X₃, (Ext.mk₀ d).comp hS.shortExact.extClass (zero_add 1) = α := by
  let e := Extension.ofShortExact S hS.shortExact
  obtain ⟨ξ, rfl⟩ := Ext1.toExt_surjective _ _ α
  have he : e.shortComplex.IsAlmostSplit := by
    simpa only [e, Extension.ofShortExact_shortComplex] using hS
  rw [← Ext1.toExt_mk_ofShortExact S hS.shortExact]
  simpa only [← Ext1.toExt_pullback, Ext1.toExt_eq_zero_iff,
    Ext1.toExt_injective.eq_iff] using
    e.forall_radical_pullback_eq_zero_iff he ξ

end IsAlmostSplit

end CategoryTheory.ShortComplex
