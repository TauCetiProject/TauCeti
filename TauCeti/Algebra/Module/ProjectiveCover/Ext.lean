/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Detecting extensions on the support of a finite-length module

If a finite-length module is supported on a set of simple labels, every
extension-closed class containing zero and the corresponding simples contains the
module. Applied to the left Ext orthogonal in a fixed degree, this detects nonvanishing
on a simple in the support, with no finiteness requirement on the other argument.
-/

public section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.LabelledCovers

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  {s : Set I} {M : ModuleCat.{v} R} [IsNoetherian R M] [IsArtinian R M]

/-- An extension-closed property containing zero can be checked on the allowed
simple labels of a finite-length module. -/
theorem prop_of_supportedOn (hM : D.supportedOn s M) (P : ObjectProperty (ModuleCat.{v} R))
    [P.ContainsZero] [P.IsClosedUnderExtensions]
    (h : ∀ i ∈ s, P (D.L i)) : P M := by
  have := P.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  have hfin : IsFiniteLength R M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  refine M.prop_of_isFiniteLength hfin (fun X ↦ D.supportedOn s X → P X)
    (fun _ hX _ ↦ P.prop_of_isZero hX) ?_ ?_ hM
  · intro X hX hs
    have : Simple X := (simple_iff_isSimpleModule' X).mpr hX
    obtain ⟨i, ⟨e⟩⟩ := D.complete X
    exact P.prop_of_iso e.symm (h i ((D.supportedOn_simple_iff s i).mp
      ((D.supportedOn s).prop_of_iso e hs)))
  · intro S hS h₁ h₃ hs
    have := hS.mono_f
    have := hS.epi_g
    exact P.prop_X₂_of_shortExact hS (h₁ ((D.supportedOn s).prop_of_mono S.f hs))
      (h₃ ((D.supportedOn s).prop_of_epi S.g hs))

section

variable [HasExt.{t} (ModuleCat.{v} R)] {N : ModuleCat.{v} R} {n : ℕ}

/-- A nonzero extension from a finite-length module yields a nonzero extension
in the same degree from a simple at an allowed label. -/
theorem exists_simple_ext_ne_zero_of_supportedOn (hM : D.supportedOn s M)
    {x : Ext.{t} M N n} (hx : x ≠ 0) :
    ∃ i ∈ s, ∃ y : Ext.{t} (D.L i) N n, y ≠ 0 := by
  by_contra! h
  suffices ho : (ObjectProperty.singleton N).extLeftOrthogonal n M from
    hx (ObjectProperty.extLeftOrthogonal_iff.mp ho ((ObjectProperty.singleton_iff N N).mpr rfl) x)
  apply D.prop_of_supportedOn hM
  intro i hi
  rw [ObjectProperty.extLeftOrthogonal_iff]
  intro Y hY
  obtain rfl := (ObjectProperty.singleton_iff N Y).mp hY
  exact h i hi

end

/-- A common projective dimension bound on the allowed simples bounds every
finite-length module supported on those labels. -/
theorem hasProjectiveDimensionLT_of_supportedOn (hM : D.supportedOn s M) {d : ℕ}
    (hb : ∀ i ∈ s, HasProjectiveDimensionLT (D.L i) d) : HasProjectiveDimensionLT M d := by
  let := HasExt.standard (ModuleCat.{v} R)
  rw [hasProjectiveDimensionLT_iff]
  intro n hn N x
  by_contra hx
  obtain ⟨i, hi, y, hy⟩ := D.exists_simple_ext_ne_zero_of_supportedOn hM hx
  have := hb i hi
  exact hy (y.eq_zero_of_hasProjectiveDimensionLT d hn)

end TauCeti.LabelledCovers
