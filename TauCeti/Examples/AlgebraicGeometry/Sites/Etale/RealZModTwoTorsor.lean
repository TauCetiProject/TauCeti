/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.Module.ZMod.Dual
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
public import TauCeti.FieldTheory.Galois.Complex

/-!
# Étale `ℤ/2`-torsors over `ℝ`

On the small étale site of `Spec ℝ`, the constant sheaf of groups `ℤ/2`
(`AlgebraicGeometry.Scheme.etaleLocallyConstantGrpSheaf`, written multiplicatively) has exactly
two classes of torsors (`TauCeti.Examples.RealZModTwoTorsor.natCard_nonabelianH1`). Torsors under
a constant commutative group over a field are classified by the continuous homomorphisms from the
Galois group (`TauCeti.FiniteEtaleScheme.constantNonabelianH1EquivOfComm`), here the homomorphisms
from `Gal(ℂ/ℝ)`, a group of order `2` with the discrete topology, to `ℤ/2`, of which there are
two. Via `CategoryTheory.Sheaf.NonabelianH1.equivSheafH` this gives the additive isomorphism
`TauCeti.Examples.RealZModTwoTorsor.sheafHAddEquivZModTwo` from first étale cohomology to `ℤ/2`.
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

/-- The first étale cohomology group of `Spec ℝ` with constant coefficients `ℤ/2`
has exactly two elements. -/
theorem natCard_sheafH :
    Nat.card (Sheaf.H.{0} ((constantSheaf (Spec (.of ℝ)).smallEtaleTopology
      AddCommGrpCat.{0}).obj (.of (ZMod 2))) 1) = 2 := by
  rw [Nat.card_congr (Sheaf.NonabelianH1.equivSheafH _).symm,
    Nat.card_congr (Sheaf.NonabelianH1.mapEquiv
      (Scheme.constantSheafAbIsoEtaleLocallyConstantGrpSheaf _ (ZMod 2)))]
  exact natCard_nonabelianH1

/-- The first étale cohomology group of the real point with constant coefficients
`ℤ/2` is isomorphic to `ℤ/2`. -/
noncomputable def sheafHAddEquivZModTwo :
    Sheaf.H.{0} ((constantSheaf (Spec (.of ℝ)).smallEtaleTopology
      AddCommGrpCat.{0}).obj (.of (ZMod 2))) 1 ≃+ ZMod 2 :=
  addEquivOfPrimeCardEq natCard_sheafH (Nat.card_zmod 2)

end TauCeti.Examples.RealZModTwoTorsor
