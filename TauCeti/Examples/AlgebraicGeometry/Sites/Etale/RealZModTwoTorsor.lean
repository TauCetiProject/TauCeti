/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.Module.ZMod.Dual
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.ConstantSheaf
public import TauCeti.FieldTheory.Galois.Complex

/-!
# Étale `ℤ/2`-torsors over `ℝ`

On the small étale site of `Spec ℝ`, the constant sheaf of groups `ℤ/2`
(`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf`, written multiplicatively) has exactly
two classes of torsors (`TauCeti.Examples.RealZModTwoTorsor.natCard_nonabelianH1`). Torsors under
a constant commutative group over a field are classified by the continuous homomorphisms from the
Galois group (`TauCeti.FiniteEtaleScheme.constantNonabelianH1EquivOfComm`), here the homomorphisms
from `Gal(ℂ/ℝ)`, a group of order `2` with the discrete topology, to `ℤ/2`, of which there are
two.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.FiniteEtaleScheme

namespace TauCeti.Examples.RealZModTwoTorsor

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
  rw [natCard_addMonoidHom_zmod (ZModModule.char_nsmul_eq_zero 2), Nat.card_zmod]

end TauCeti.Examples.RealZModTwoTorsor
