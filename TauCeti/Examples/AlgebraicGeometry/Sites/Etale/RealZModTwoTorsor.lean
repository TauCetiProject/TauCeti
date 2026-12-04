/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.ConstantSheaf
public import TauCeti.FieldTheory.Galois.Complex

/-!
# Étale `ℤ/2`-torsors over `ℝ`

On the small étale site of `Spec ℝ`, the constant sheaf of groups `ℤ/2`
(`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf`, written multiplicatively) has exactly
two classes of torsors (`TauCeti.Examples.RealZModTwoTorsor.natCard_nonabelianH1`): the trivial
one and the one split by `Spec ℂ ⟶ Spec ℝ`. Torsors under a constant commutative group over a
field are classified by the continuous homomorphisms from the Galois group
(`TauCeti.FiniteEtaleScheme.constantNonabelianH1EquivOfComm`), here the homomorphisms from
`Gal(ℂ/ℝ)`, a group of order `2` with the discrete topology, to `ℤ/2`, of which there are two.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.FiniteEtaleScheme

namespace TauCeti.Examples.RealZModTwoTorsor

/-- There are exactly two group homomorphisms from `ℤ/2` to itself. -/
private theorem natCard_addMonoidHom_zmod_two : Nat.card (ZMod 2 →+ ZMod 2) = 2 := by
  -- `ZMod.lift 2` identifies these with the homomorphisms `ℤ →+ ZMod 2` that kill `2`, and in
  -- characteristic `2` every homomorphism kills `2 = 1 + 1`.
  have h (f : ℤ →+ ZMod 2) : f (2 : ℕ) = 0 := by
    rw [Nat.cast_ofNat, show (2 : ℤ) = 1 + 1 by norm_num, map_add, CharTwo.add_self_eq_zero]
  rw [← Nat.card_congr (ZMod.lift 2), Nat.card_congr (Equiv.subtypeUnivEquiv h),
    ← Nat.card_congr (zmultiplesHom (ZMod 2)), Nat.card_zmod]

/-- **Two classes of étale `ℤ/2`-torsors over `ℝ`.** The constant étale sheaf of groups `ℤ/2` on
`Spec ℝ` has exactly two isomorphism classes of torsors. -/
theorem natCard_nonabelianH1 :
    Nat.card (Sheaf.NonabelianH1
      (Scheme.etaleLocallyConstantGrpSheaf (Spec (.of ℝ)) (Multiplicative (ZMod 2)))) = 2 := by
  rw [Nat.card_congr (constantNonabelianH1EquivOfComm ℝ ℂ (Multiplicative (ZMod 2)))]
  have hG : Nat.card Gal(ℂ/ℝ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Complex.finrank_real_complex]
  let e : Gal(ℂ/ℝ) ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq (p := 2) hG (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  -- The Krull topology on the finite group `Gal(ℂ/ℝ)` is discrete, so every homomorphism is
  -- continuous.
  let c : (Gal(ℂ/ℝ) →ₜ* Multiplicative (ZMod 2)) ≃ (Gal(ℂ/ℝ) →* Multiplicative (ZMod 2)) :=
    { toFun φ := φ.toMonoidHom
      invFun ψ := ⟨ψ, continuous_of_discreteTopology⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr
    (c.trans (e.monoidHomCongrLeftEquiv.trans AddMonoidHom.toMultiplicative.symm))]
  exact natCard_addMonoidHom_zmod_two

end TauCeti.Examples.RealZModTwoTorsor
