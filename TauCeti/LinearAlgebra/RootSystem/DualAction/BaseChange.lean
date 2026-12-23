/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Hom
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.RepresentationTheory.BaseChange

/-!
# Extension of scalars of the dual action on a root pairing

Let a group `Γ` act on a root pairing `P` over `R` by `μ : Γ →* P.Aut`. Its dual action on
`P.flip` (`RootPairing.dualGaloisAction`) extends to an action on the coweight space `S ⊗ N` over
an `R`-algebra `S`. For the root datum of a reductive group and `S = ℚ`, this is the Galois action
on rational cocharacters. This file identifies it with the extension of the representation of `Γ`
on `N`, and records how it varies with an equivalence `e : P ≃ Q`: two actions which correspond
under `e` up to the Weyl group, as for an inner twisting, still do so on coweights over `S`.

## Main results

* `RootPairing.baseChangeHom_dualGaloisAction_smul`: the extension of the dual action is the
  extension of the coweight representation.
* `RootPairing.Equiv.dualBaseChange_mul_inv_mem`: actions which correspond under `e` up to the Weyl
  group have dual extensions which correspond under `e.dualBaseChange S` up to the Weyl group.

## References

* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1.
-/

public section

open TensorProduct

namespace RootPairing

variable {ι ι₂ R M N M₂ N₂ Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂] [Monoid Γ]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂}
  (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
  [Module.Free R M] [Module.Finite R M] [Module.Free R M₂] [Module.Finite R M₂]

omit [Module.Free R M₂] [Module.Finite R M₂] in
/-- The extension of the dual action acts on coweights through the extension of the coweight
representation. -/
theorem baseChangeHom_dualGaloisAction_smul (μ : Γ →* P.Aut) (σ : Γ) (x : S ⊗[R] N) :
    Equiv.baseChangeHom P.flip S (dualGaloisAction μ σ) • x =
      (P.dualGaloisRepresentation μ).baseChange S σ x := by
  rw [Representation.baseChange_apply, Equiv.baseChangeHom_smul]
  exact congr(LinearMap.baseChange S $(LinearMap.ext fun y ↦
    (P.dualGaloisRepresentation_apply μ σ y).symm) x)

namespace Equiv

/-- If the action `ν` on `Q` and the action `μ` on `P` correspond under `e` up to the Weyl group,
then so do the induced actions on the dual pairings over `S`. -/
theorem dualBaseChange_mul_inv_mem (e : P.Equiv Q) {μ : Γ →* P.Aut} {ν : Γ →* Q.Aut} {σ : Γ}
    (h : ν σ * (e.autCongr (μ σ))⁻¹ ∈ Q.weylGroup) :
    baseChangeHom Q.flip S (dualGaloisAction ν σ) *
      ((e.dualBaseChange S).autCongr (baseChangeHom P.flip S (dualGaloisAction μ σ)))⁻¹ ∈
        (Q.flip.baseChange S).weylGroup := by
  rw [dualBaseChange_def, ← baseChangeHom_autCongr, ← map_inv, ← map_mul]
  exact baseChangeHom_mem_weylGroup S (dualGaloisAction_mul_inv_mem_weylGroup μ e h)

end Equiv

end RootPairing
