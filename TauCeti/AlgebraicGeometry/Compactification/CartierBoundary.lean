/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Final
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Compactification.Cofiltered
public import TauCeti.AlgebraicGeometry.Compactification.Strict
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Compactifications with effective Cartier boundary

A compactification `C` of `f : X ⟶ S` has *Cartier boundary* if its boundary `C.Xbar ∖ C.j(X)` is
the support of an effective Cartier divisor on `C.Xbar`. The empty divisor is allowed, so the
identity compactification of a proper morphism has Cartier boundary. Every compactification with
Cartier boundary is dense, since the complement of an effective Cartier divisor is
scheme-theoretically dense.

Given a compactification `C` and an ideal sheaf `I` of finite type on `C.Xbar` that pulls back to
an effective Cartier divisor on the interior, for instance one whose support is disjoint from the
interior, the blowup `Bl_I C.Xbar` is again a compactification of `f`
(`Compactification.blowup`): the blowup is proper, and the interior lifts to it by the universal
property of the blowup, as an open immersion onto the preimage of the old interior. So its map to
`C` is strict. When the support of `I` is exactly the boundary, the inverse image of `I` on the
blowup is an effective Cartier divisor supported on the new boundary. On a locally noetherian
ambient scheme the vanishing ideal of the boundary is such an ideal, so every compactification of
a morphism to a locally noetherian base has a strict refinement with Cartier boundary, and these
compactifications form an initial full subcategory of all compactifications. Initiality uses the
cofilteredness of compactifications.

If `X` is closed in `C.Xbar`, the boundary is open, so it is not the support of an effective
Cartier divisor unless it is empty. Blowing up along an ideal sheaf supported exactly on such a
boundary removes it: the blowup lies over the closure of the interior. For example, `X ⨿ X`
compactifies a proper morphism `X ⟶ S` by its first copy of `X`; for nonempty `X` its boundary,
the second copy, is not effective Cartier, and the blowup along it is a strict refinement with
empty boundary, which misses the whole boundary of `X ⨿ X`.

## Main declarations

* `TauCeti.Compactification.cartierBoundaryProperty`: compactifications whose boundary is the
  support of an effective Cartier divisor.
* `TauCeti.Compactification.blowup`, `TauCeti.Compactification.blowupHom`: the blowup of a
  compactification along an ideal sheaf of finite type that is effective Cartier on the interior,
  and its strict map to the original compactification
  (`TauCeti.Compactification.strict_blowupHom`).
* `TauCeti.Compactification.isSchemeTheoreticallyDominant_of_cartierBoundaryProperty`:
  compactifications with Cartier boundary are dense.
* `TauCeti.Compactification.cartierBoundaryProperty_blowup`: blowing up along an ideal supported
  exactly on the boundary gives Cartier boundary.
* `TauCeti.Compactification.surjective_j_of_cartierBoundaryProperty`: a compactification with
  Cartier boundary in which `X` is closed has empty boundary.
* `TauCeti.Compactification.range_blowupHom_hom_h`,
  `TauCeti.Compactification.opensRange_blowup_j_eq_top`: if `X` is closed, blowing up along an
  ideal supported exactly on the boundary gives empty boundary, and the image of the blowup is the
  interior.
* `TauCeti.Compactification.not_cartierBoundaryProperty_coprodSelf`,
  `TauCeti.Compactification.opensRange_blowup_coprodSelf_j`,
  `TauCeti.Compactification.range_blowupHom_coprodSelf`: the example `X ⨿ X`.
* `TauCeti.Compactification.exists_strict_cartierBoundary`: on a locally noetherian ambient
  scheme, every compactification is strictly refined by one with Cartier boundary.
* `TauCeti.Compactification.initial_ι_cartierBoundaryProperty`: over a locally noetherian base,
  the compactifications with Cartier boundary form an initial full subcategory.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Lemma 2.1.5; the
  blowup is taken on the ambient compactification, along the ideal of its boundary.
* The Stacks Project, Section 31.32, *Blowing up* (tag 01OF).
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData

universe u

namespace TauCeti

variable {X S : Scheme.{u}} {f : X ⟶ S}

namespace Compactification

variable (f) in
/-- The compactifications with *Cartier boundary*: those whose boundary is the support of an
effective Cartier divisor on the ambient scheme. -/
def cartierBoundaryProperty : ObjectProperty (Compactification f) :=
  fun C ↦ ∃ I : C.Xbar.IdealSheafData, I.IsEffectiveCartier ∧ I.support.compl = C.j.opensRange

@[simp]
theorem cartierBoundaryProperty_iff (C : Compactification f) :
    cartierBoundaryProperty f C ↔
      ∃ I : C.Xbar.IdealSheafData, I.IsEffectiveCartier ∧ I.support.compl = C.j.opensRange :=
  (Iff.rfl)

instance : (cartierBoundaryProperty f).IsClosedUnderIsomorphisms where
  of_iso {C D} e := fun ⟨I, hI, hIC⟩ ↦ ⟨I.comap e.inv.hom.h, hI.comap _, by
    rw [compl_support_comap, hIC]
    exact (strict_iff _).mp (strict_of_isIso e.inv)⟩

/-- The identity compactification of a proper morphism has Cartier boundary, the empty
divisor. -/
theorem cartierBoundaryProperty_identity [IsProper f] : cartierBoundaryProperty f (identity f) :=
  ⟨⊤, isEffectiveCartier_top X, by ext; simp⟩

/-- A compactification with Cartier boundary is dense: the complement of an effective Cartier
divisor is scheme-theoretically dense. -/
theorem isSchemeTheoreticallyDominant_of_cartierBoundaryProperty {C : Compactification f}
    (hC : cartierBoundaryProperty f C) : IsSchemeTheoreticallyDominant C.j := by
  obtain ⟨I, hI, hIC⟩ := hC
  have := hI.isSchemeTheoreticallyDominant_support_compl_ι
  rw [← C.j.isoOpensRange_hom_ι, ← C.Xbar.isoOfEq_hom_ι hIC.symm, ← Category.assoc]
  infer_instance

/-- A compactification with Cartier boundary in which `X` is closed has empty boundary: an
effective Cartier divisor with open support is empty. -/
theorem surjective_j_of_cartierBoundaryProperty {C : Compactification f}
    (hC : cartierBoundaryProperty f C) (h : IsClosed (Set.range C.j)) :
    Function.Surjective C.j := by
  obtain ⟨I, hI, hIC⟩ := hC
  have hsupp : (I.support : Set C.Xbar) = (Set.range C.j)ᶜ := by
    rw [← Scheme.Hom.coe_opensRange, ← hIC, TopologicalSpace.Closeds.coe_compl, compl_compl]
  obtain rfl := hI.isOpen_support_iff.mp (hsupp ▸ h.isOpen_compl)
  rw [← Set.range_eq_univ, ← compl_compl (Set.range C.j), ← hsupp, support_top,
    TopologicalSpace.Closeds.coe_bot, Set.compl_empty]

section Blowup

variable (C : Compactification f) (I : C.Xbar.IdealSheafData)
  (hI : (I.comap C.j).IsEffectiveCartier) (hfg : ∀ U : C.Xbar.affineOpens, (I.ideal U).FG)

/-- The **blowup of a compactification** `C` along an ideal sheaf `I` of finite type on `C.Xbar`
that pulls back to an effective Cartier divisor on the interior, for instance one whose support
is disjoint from the interior: the blowup `Bl_I C.Xbar` is proper over the base, and the interior
lifts to it as a quasi-compact open. -/
-- Exposure and implicit reducibility let the projection formulas below state its ambient scheme
-- and maps as the blowup and its maps.
@[expose, implicit_reducible]
noncomputable def blowup : Compactification f :=
  have := I.isProper_blowupToBase hfg
  have := I.isOpenImmersion_blowupLift C.j hI
  have : QuasiCompact (I.blowupLift C.j hI) :=
    have : QuasiCompact (I.blowupLift C.j hI ≫ I.blowupToBase) := by
      rw [blowupLift_blowupToBase]
      infer_instance
    QuasiCompact.of_comp _ I.blowupToBase
  ofHom (I.blowupLift C.j hI) (I.blowupToBase ≫ C.p) (by simp)

@[simp]
theorem blowup_Xbar : (C.blowup I hI hfg).Xbar = I.blowup :=
  (rfl)

@[simp]
theorem blowup_j : (C.blowup I hI hfg).j = I.blowupLift C.j hI :=
  (rfl)

@[simp]
theorem blowup_p : (C.blowup I hI hfg).p = I.blowupToBase ≫ C.p :=
  (rfl)

/-- The map from the blowup of a compactification to the compactification. -/
noncomputable def blowupHom : C.blowup I hI hfg ⟶ C :=
  ObjectProperty.homMk
    { h := I.blowupToBase
      ι_h := I.blowupLift_blowupToBase C.j hI }

@[simp]
theorem blowupHom_hom_h : (C.blowupHom I hI hfg).hom.h = I.blowupToBase :=
  (rfl)

/-- The map from the blowup of a compactification is strict. -/
theorem strict_blowupHom : strict f (C.blowupHom I hI hfg) :=
  (strict_iff _).mpr (I.opensRange_blowupLift C.j hI).symm

/-- Blowing up a compactification along an ideal sheaf whose support is exactly the boundary
gives Cartier boundary: the inverse image of the ideal is an effective Cartier divisor supported
on the new boundary. -/
theorem cartierBoundaryProperty_blowup (hIC : I.support.compl = C.j.opensRange) :
    cartierBoundaryProperty f (C.blowup I hI hfg) :=
  ⟨I.comap I.blowupToBase, I.isEffectiveCartier_comap_blowupToBase,
    ((compl_support_comap _ _).trans (congrArg (I.blowupToBase ⁻¹ᵁ ·) hIC)).trans
      (I.opensRange_blowupLift C.j hI).symm⟩

/-- Blowing up a compactification in which `X` is closed, along an ideal sheaf whose support is
exactly the boundary: the image of the blowup is the interior, since the blowup lies over the
closure of the interior. -/
theorem range_blowupHom_hom_h (hIC : I.support.compl = C.j.opensRange)
    (h : IsClosed (Set.range C.j)) : Set.range (C.blowupHom I hI hfg).hom.h = Set.range C.j := by
  refine (Set.range_subset_iff.mpr fun x ↦ ?_).antisymm ?_
  · have hx := I.range_blowupToBase_subset_closure ⟨x, rfl⟩
    rwa [hIC, Scheme.Hom.coe_opensRange, h.closure_eq] at hx
  · rintro _ ⟨x, rfl⟩
    exact ⟨(C.blowup I hI hfg).j x, by
      rw [blowupHom_hom_h, blowup_j, ← Scheme.Hom.comp_apply, blowupLift_blowupToBase]⟩

/-- Blowing up a compactification in which `X` is closed, along an ideal sheaf whose support is
exactly the boundary, gives empty boundary. -/
theorem opensRange_blowup_j_eq_top (hIC : I.support.compl = C.j.opensRange)
    (h : IsClosed (Set.range C.j)) : (C.blowup I hI hfg).j.opensRange = ⊤ := by
  refine (I.opensRange_blowupLift C.j hI).trans (eq_top_iff.mpr fun x _ ↦ ?_)
  exact (range_blowupHom_hom_h C I hI hfg hIC h).le ⟨x, rfl⟩

end Blowup

/-- **Compactifications with Cartier boundary are cofinal.** If the ambient scheme of `C` is
locally noetherian, then `C` is strictly refined by a compactification with Cartier boundary:
the blowup of `C` along the vanishing ideal of its boundary. -/
theorem exists_strict_cartierBoundary (C : Compactification f) [IsLocallyNoetherian C.Xbar] :
    ∃ (D : Compactification f) (g : D ⟶ C), strict f g ∧ cartierBoundaryProperty f D := by
  set I := vanishingIdeal C.j.opensRange.compl
  have hIC : I.support.compl = C.j.opensRange := by
    simp only [I, support_vanishingIdeal, TopologicalSpace.Opens.compl_compl]
  have hI := I.isEffectiveCartier_comap_of_range_subset C.j hIC.ge
  exact ⟨_, C.blowupHom I hI I.fg_ideal, strict_blowupHom ..,
    cartierBoundaryProperty_blowup C I hI I.fg_ideal hIC⟩

/-- **Compactifications with Cartier boundary form an initial subcategory.** Over a locally
noetherian base, the inclusion of the full subcategory of compactifications with Cartier boundary
is an initial functor. -/
instance initial_ι_cartierBoundaryProperty [IsLocallyNoetherian S] :
    (cartierBoundaryProperty f).ι.Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ fun C ↦ by
    have := LocallyOfFiniteType.isLocallyNoetherian C.p
    obtain ⟨D, g, -, hD⟩ := exists_strict_cartierBoundary C
    exact ⟨⟨D, hD⟩, ⟨g⟩⟩

section CoprodSelf

open CategoryTheory.Limits

variable (f) [IsProper f]

/-- The boundary of the compactification `X ⨿ X` of a proper morphism, the second copy of `X`, is
the support of the kernel of its inclusion. -/
theorem compl_support_ker_inr :
    (coprod.inr : X ⟶ X ⨿ X).ker.support.compl = (coprodSelf f).j.opensRange := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Closeds.coe_compl, Scheme.Hom.support_ker,
    (coprod.inr : X ⟶ X ⨿ X).isClosedEmbedding.isClosed_range.closure_eq,
    (isCompl_range_inl_inr X X).symm.compl_eq, Scheme.Hom.coe_opensRange, coprodSelf_j]

/-- For nonempty `X`, the boundary of the compactification `X ⨿ X` of a proper morphism is not an
effective Cartier divisor: it is open and nonempty. -/
theorem not_cartierBoundaryProperty_coprodSelf [Nonempty X] :
    ¬ cartierBoundaryProperty f (coprodSelf f) := fun hC ↦ by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := surjective_j_of_cartierBoundaryProperty hC
    (coprod.inl : X ⟶ X ⨿ X).isClosedEmbedding.isClosed_range ((coprod.inr : X ⟶ X ⨿ X) x)
  exact inl_ne_inr X X y x hy

/-- The kernel of the inclusion of the second copy of `X` in `X ⨿ X` pulls back to an effective
Cartier divisor on the first copy, which its support does not meet. -/
theorem isEffectiveCartier_comap_ker_inr :
    ((coprod.inr : X ⟶ X ⨿ X).ker.comap (coprodSelf f).j).IsEffectiveCartier :=
  isEffectiveCartier_comap_of_range_subset _ (compl_support_ker_inr f).ge

/-- Blowing up `X ⨿ X` along its boundary, the second copy of `X`, gives a compactification with
empty boundary. -/
theorem opensRange_blowup_coprodSelf_j :
    ((coprodSelf f).blowup _ (isEffectiveCartier_comap_ker_inr f)
      (IsClosedImmersion.locallyOfFinitePresentation_iff.mp inferInstance)).j.opensRange = ⊤ :=
  opensRange_blowup_j_eq_top _ _ _ _ (compl_support_ker_inr f)
    (coprod.inl : X ⟶ X ⨿ X).isClosedEmbedding.isClosed_range

/-- The blowup of `X ⨿ X` along its boundary, the second copy of `X`, maps onto the first copy,
missing the whole boundary. -/
theorem range_blowupHom_coprodSelf :
    Set.range ((coprodSelf f).blowupHom _ (isEffectiveCartier_comap_ker_inr f)
      (IsClosedImmersion.locallyOfFinitePresentation_iff.mp inferInstance)).hom.h =
      Set.range (coprod.inl : X ⟶ X ⨿ X) :=
  range_blowupHom_hom_h _ _ _ _ (compl_support_ker_inr f)
    (coprod.inl : X ⟶ X ⨿ X).isClosedEmbedding.isClosed_range

end CoprodSelf

end Compactification

end TauCeti
