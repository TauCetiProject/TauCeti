/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Extending equivalence edges to coherent isomorphisms

An edge of a quasicategory is an equivalence precisely when it extends to a map from
Mathlib's coherent isomorphism. More generally, coherent extensions of equivalences lift along
categorical fibrations over a quasicategory. These results supply the extension properties for
attaching walking equivalences in quasicategory localization.

## References

* R. Haugseng, [*Introduction to ∞-Categories*]
  (https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Haugseng-intro.pdf),
  Proposition 5.5.3, for extending equivalences through the Kan core.
-/

public section

universe u

open CategoryTheory Limits Simplicial
open SSet.modelCategoryQuillen

namespace SSet

/-- An extension to the coherent isomorphism witnesses an equivalence in any simplicial set. -/
theorem isEquivalence_of_extension_coherentIso {D : SSet.{u}}
    {f : Δ[1] ⟶ D} {g : coherentIso ⟶ D} (h : coherentIso.edgeInclusion ≫ g = f) :
    (Edge.mk' (yonedaEquiv f)).IsEquivalence := by
  subst f
  exact (coherentIso.invStructOfEqMapHom (g := g) (by simp [yonedaEquiv_comp])).isEquivalence

/-- **Equivalences lift coherently along a categorical fibration over a quasicategory**: an
equivalence `f` of `X` and an extension of its image in `Y` to a coherent isomorphism lift to an
extension of `f` to a coherent isomorphism of `X`. -/
theorem CategoricalFibration.exists_lift_coherentIso {X Y : SSet.{u}} [Quasicategory Y]
    (p : X ⟶ Y) [CategoricalFibration p] (f : Δ[1] ⟶ X) (g : coherentIso ⟶ Y)
    (h : f ≫ p = coherentIso.edgeInclusion ≫ g) (hf : (Edge.mk' (yonedaEquiv f)).IsEquivalence) :
    ∃ l : coherentIso ⟶ X, coherentIso.edgeInclusion ≫ l = f ∧ l ≫ p = g := by
  have hr := (range_le_core_iff_isEquivalence_yonedaEquiv f).2 hf
  have := coherentIso.anodyneExtensions_edgeInclusion _
    (HomotopicalAlgebra.mem_fibrations (core.map p))
  have sq : CommSq (Subcomplex.lift f hr) coherentIso.edgeInclusion (core.map p)
      (Subcomplex.lift g (range_le_core_of_kanComplex g)) :=
    ⟨by rw [← cancel_mono Y.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc, h,
      Category.assoc, Subcomplex.lift_ι]⟩
  refine ⟨sq.lift ≫ X.core.ι, ?_, ?_⟩
  · rw [← Category.assoc, sq.fac_left, Subcomplex.lift_ι]
  · rw [Category.assoc, ← core.map_ι, ← Category.assoc, sq.fac_right, Subcomplex.lift_ι]

/-- An edge of a quasicategory extends to the coherent isomorphism exactly when it is
an equivalence. -/
theorem exists_extension_coherentIso_iff {D : SSet.{u}} [Quasicategory D]
    (f : Δ[1] ⟶ D) :
    (∃ g : coherentIso ⟶ D, coherentIso.edgeInclusion ≫ g = f) ↔
      (Edge.mk' (yonedaEquiv f)).IsEquivalence := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, hg⟩
    exact isEquivalence_of_extension_coherentIso hg
  · have := kanComplex_of_isTerminal (terminalIsTerminal (C := SSet.{u}))
    obtain ⟨l, hl, -⟩ := CategoricalFibration.exists_lift_coherentIso (terminal.from D) f
      (terminal.from _) (terminal.hom_ext _ _) hf
    exact ⟨l, hl⟩

end SSet
