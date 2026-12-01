/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RepresentationTheory.LinearCharacter.Filtration.Lattice

/-!
# Checks for the character filtration of a `p`-adic lattice

A finitely generated `ℤ_p`-module is `p`-adically separated, so the hypotheses of
`Representation.charFiltration_eq_top_of_isHausdorff_of_span_range_eq_top` are met by a
`G`-stable finitely generated `ℤ_p`-lattice spanning a `ℚ_p`-representation. With top index four,
the exhaustiveness `V_0 = V` of Fontaine's filtration by the powers `χ ^ 3, χ ^ 2, χ, 1` of a
character then follows from its exhaustiveness at every finite level `T ⧸ p ^ m T`.
-/

open Representation

example {p : ℕ} [Fact p.Prime] {G T V : Type*} [Monoid G] [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Finite ℤ_[p] T] [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] {ρ : Representation ℤ_[p] G T}
    {σ : Representation ℚ_[p] G V} {χ : G →* ℤ_[p]ˣ} (f : T →ₗ[ℤ_[p]] V)
    (hf : ∀ g t, f (ρ g t) = σ g (f t)) (hspan : Submodule.span ℚ_[p] (Set.range f) = ⊤)
    (h : ∀ m : ℕ, (ρ.quotient (Ideal.span {(p : ℤ_[p])} ^ m • ⊤) fun g ↦
      Submodule.smul_top_le_comap_smul_top _ (ρ g)).charFiltration χ 4 0 = ⊤) :
    σ.charFiltration ((Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p])).comp χ) 4 0 = ⊤ :=
  have : IsHausdorff (Ideal.span {(p : ℤ_[p])}) T :=
    .of_isLocalRing _ _ (Ideal.span_singleton_ne_top PadicInt.p_nonunit)
  charFiltration_eq_top_of_isHausdorff_of_span_range_eq_top _ f hf hspan h
