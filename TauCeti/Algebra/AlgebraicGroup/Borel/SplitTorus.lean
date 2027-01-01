/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Bijective
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# The Borel subgroup of a split torus

Let `G` be an affine group over a commutative ring `k` which is equal to a chosen split maximal
torus. Then `G` is smooth, and its geometric fibres are tori, so they are connected and solvable.
Hence `G` is a Borel subgroup of itself.

## Main results

* `TauCeti.SplitMaximalTorus.isBorelOver_bot`: a split torus is its own Borel subgroup.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §5.2.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ}

/-- **A split torus is its own Borel subgroup**, over every base. -/
theorem isBorelOver_bot (T : SplitMaximalTorus k H r)
    (hT : T.definingIdeal = ⊥) : (⊥ : HopfIdeal k H).IsBorelOver k H := by
  have hH := T.reductive_of_definingIdeal_eq_bot hT
  have : Algebra.Smooth k H := hH.smooth
  refine .mk ?_ fun K _ _ _ ↦ ?_
  · let e : H ≃ₐc[k] CommHopfAlgCat.quotient H ⊥ :=
      _root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBotIso H).symm
    exact Algebra.Smooth.of_equiv (A := H) (e : H ≃ₐ[k] CommHopfAlgCat.quotient H ⊥)
  · rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
    have hmax := (T.baseChange K).isMaximalTorus_definingIdeal
    rw [T.definingIdeal_baseChange K, hT, CommHopfAlgCat.baseChangeHopfIdeal_bot] at hmax
    exact (HopfIdeal.isBorelOverAlgClosed_iff ..).mpr
      ⟨inferInstance, HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate hmax.torus,
        fun _ _ _ ↦ bot_le⟩

end TauCeti.SplitMaximalTorus
