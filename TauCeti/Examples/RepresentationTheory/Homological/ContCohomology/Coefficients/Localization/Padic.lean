/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Padics.Cohomology.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.Localization.Padic.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Checks: rationalisation of lattice cohomology

Checks that the hypotheses of `TauCeti.ContinuousCohomology.rationalizationEquiv` are met by the
inclusion `ℤ_p → ℚ_p` with the trivial action of a compact group `G`, so that
`ℚ_p ⊗[ℤ_p] Hⁿ(G, ℤ_p) ≃ Hⁿ(G, ℚ_p)` in every degree.

For `G = ℤ_p` with the trivial action, first cohomology is computed on both sides of the
comparison: `H¹(ℤ_p, ℤ_p) = ℤ_p` and `H¹(ℤ_p, ℚ_p) = Hom_cts(ℤ_p, ℚ_p) = ℚ_p`, by evaluation of
a continuous character at `1` (`TauCeti.padicIntH1LinearEquiv`).

A local condition `L` on `Hⁿ(G, V)` with torsion-free quotient propagates along `T ⟶ V` to a
preimage with torsion-free quotient (`Submodule.isTorsionFree_quotient_comap`) and along `V ⟶ W`
to a divisible image (`TauCeti.ContinuousCohomology.isSMulDivisible_map_coeffMap`). For the
trivial representation `ℚ_p` the cohomology is divisible by `p`.
-/

open CategoryTheory TauCeti.ContinuousCohomology
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G]

/-- The inclusion `ℤ_p → ℚ_p` of trivial representations of a compact group satisfies the
hypotheses of `rationalizationEquiv`: its scalar extension `ℚ_p ⊗ ℤ_p → ℚ_p` is bijective. -/
noncomputable example [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (n : ℕ) :
    ℚ_[p] ⊗[ℤ_[p]] continuousCohomology n (TopRep.of (ContRepresentation.trivial ℤ_[p] G ℤ_[p]))
      ≃ₗ[ℤ_[p]] continuousCohomology n (TopRep.of (ContRepresentation.trivial ℤ_[p] G ℚ_[p])) :=
  rationalizationEquiv
    (ι := (TopRep.ofHom
      { toLinearMap := Algebra.linearMap ℤ_[p] ℚ_[p]
        cont := continuous_subtypeVal
        isIntertwining' _ := rfl } :
      TopRep.of (ContRepresentation.trivial ℤ_[p] G ℤ_[p]) ⟶
        TopRep.of (ContRepresentation.trivial ℤ_[p] G ℚ_[p])))
    (IsBaseChange.linearMap ℤ_[p] ℚ_[p]).liftBaseChange_bijective n

section PadicIntH1

open TauCeti TauCeti.ContCohomology

/-! `ℤ_p` also acts on itself by translation (Mathlib's `Multiplicative.smul`), so the
`ℤ_p`-coefficient check names the action it refers to. -/

/-- For the trivial action of `ℤ_p`, `H¹(ℤ_p, ℤ_p) = ℤ_p`. -/
noncomputable example [i : DistribMulAction (Multiplicative ℤ_[p]) ℤ_[p]]
    [@ContinuousSMul (Multiplicative ℤ_[p]) ℤ_[p] i.toSMul _ _]
    [@SMulCommClass (Multiplicative ℤ_[p]) ℤ_[p] ℤ_[p] i.toSMul _]
    (htriv : ∀ (g : Multiplicative ℤ_[p]) (a : ℤ_[p]), SMul.smul (self := i.toSMul) g a = a) :
    H1 (Multiplicative ℤ_[p]) ℤ_[p] ≃ₗ[ℤ_[p]] ℤ_[p] :=
  padicIntH1LinearEquiv htriv

/-- For the trivial action of `ℤ_p`, `H¹(ℤ_p, ℚ_p) = Hom_cts(ℤ_p, ℚ_p) = ℚ_p`. -/
noncomputable example [i : DistribMulAction (Multiplicative ℤ_[p]) ℚ_[p]]
    [@ContinuousSMul (Multiplicative ℤ_[p]) ℚ_[p] i.toSMul _ _]
    [@SMulCommClass (Multiplicative ℤ_[p]) ℤ_[p] ℚ_[p] i.toSMul _]
    (htriv : ∀ (g : Multiplicative ℤ_[p]) (a : ℚ_[p]), g • a = a) :
    H1 (Multiplicative ℤ_[p]) ℚ_[p] ≃ₗ[ℤ_[p]] ℚ_[p] :=
  padicIntH1LinearEquiv htriv

/-- The class in `H¹(ℤ_p, ℚ_p)` with value `1/p` at `1` is the character `x ↦ x / p`. -/
example [i : DistribMulAction (Multiplicative ℤ_[p]) ℚ_[p]]
    [@ContinuousSMul (Multiplicative ℤ_[p]) ℚ_[p] i.toSMul _ _]
    (htriv : ∀ (g : Multiplicative ℤ_[p]) (a : ℚ_[p]), g • a = a) (x : ℤ_[p]) :
    Multiplicative.toAdd ((H1EquivOfSmulEqSelf htriv
      ((padicIntH1Equiv htriv).symm (p : ℚ_[p])⁻¹)).toMul (Multiplicative.ofAdd x)) =
      (x : ℚ_[p]) / p := by
  simp [Algebra.smul_def, div_eq_mul_inv]

end PadicIntH1

section Propagation

variable [TopologicalSpace G] [IsTopologicalGroup G] {T V W : TopRep.{0} ℤ_[p] G} (n : ℕ)
  (L : Submodule ℤ_[p] (continuousCohomology n V))

/-- The condition propagated to a lattice `T ⟶ V` has torsion-free quotient. -/
example (ι : T ⟶ V) [Module.IsTorsionFree ℤ_[p] (continuousCohomology n V ⧸ L)] :
    Module.IsTorsionFree ℤ_[p] (continuousCohomology n T ⧸
      L.comap ((continuousCohomologyFunctor _ _ n).map ι).hom.toLinearMap) :=
  Submodule.isTorsionFree_quotient_comap _ _

/-- The condition propagated to a quotient `V ⟶ W` is divisible by `p`. -/
example [Module ℚ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [ContinuousConstSMul ℚ_[p] V]
    (π : V ⟶ W) [Module.IsTorsionFree ℤ_[p] (continuousCohomology n V ⧸ L)] :
    TauCeti.IsSMulDivisible (p : ℤ_[p])
      (L.map ((continuousCohomologyFunctor _ _ n).map π).hom.toLinearMap) :=
  isSMulDivisible_map_coeffMap ℚ_[p] π n L (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

/-- The cohomology of the trivial representation `ℚ_p` is divisible by `p`. -/
example : TauCeti.IsSMulDivisible (p : ℤ_[p])
    (continuousCohomology n (TopRep.of (ContRepresentation.trivial ℤ_[p] G ℚ_[p]))) :=
  isSMulDivisible_continuousCohomology ℚ_[p] n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

end Propagation
