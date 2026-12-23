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

## Main definitions

* `RootPairing.Equiv.dualBaseChange`: the equivalence `P.flip.baseChange S ≃ Q.flip.baseChange S`
  induced by `e : P ≃ Q`.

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

omit [Module.Free R M₂] [Module.Finite R M₂] in
/-- Two coweights over `S` have the same image in `S ⊗ (N ⧸ RΦ^∨)` exactly when they agree modulo
the span of the coroots, the root span of the dual pairing over `S`. -/
theorem baseChange_mkQ_corootSpan_eq_iff {x y : S ⊗[R] N} :
    (P.corootSpan R).mkQ.baseChange S x = (P.corootSpan R).mkQ.baseChange S y ↔
      (Submodule.Quotient.mk x : (S ⊗[R] N) ⧸ (P.flip.baseChange S).rootSpan S) =
        Submodule.Quotient.mk y :=
  -- The coroot span of `P` is the root span of `P.flip` by definition.
  baseChange_mkQ_rootSpan_eq_iff (P := P.flip) S

namespace Equiv

/-- **The equivalence of dual pairings over `S` induced by `e : P ≃ Q`**: the extension to `S` of
the inverse of `e.flip`. On coweights it is the extension of the inverse of the contravariant
coweight map of `e`. -/
noncomputable def dualBaseChange (e : P.Equiv Q) :
    (P.flip.baseChange S).Equiv (Q.flip.baseChange S) :=
  (Equiv.symm Q.flip P.flip e.flip).baseChange S

/-- The action of `RootPairing.Equiv.dualBaseChange` on coweights. -/
theorem dualBaseChange_weightEquiv (e : P.Equiv Q) (x : S ⊗[R] N) :
    (e.dualBaseChange S).weightEquiv x =
      (e.coweightEquiv.symm : N →ₗ[R] N₂).baseChange S x := by
  rw [dualBaseChange, weightEquiv_baseChange, weightEquiv_symm_flip]

/-- Composing `e` with an automorphism `w` of the target composes the induced equivalences. -/
theorem dualBaseChange_comp_aut (e : P.Equiv Q) (w : Q.Aut) :
    (Equiv.comp w e).dualBaseChange S =
      Equiv.comp (baseChangeHom Q.flip S (autFlip Q w)) (e.dualBaseChange S) := by
  rw [dualBaseChange, flip_comp, symm_comp, baseChange_comp, dualBaseChange, autFlip_apply,
    baseChangeHom_apply, flip_inv]
  -- The inverse in the automorphism group is the inverse equivalence by definition.
  rfl

/-- If the action `ν` on `Q` and the action `μ` on `P` correspond under `e` up to the Weyl group,
then so do the induced actions on the dual pairings over `S`. -/
theorem dualBaseChange_mul_inv_mem (e : P.Equiv Q) {μ : Γ →* P.Aut} {ν : Γ →* Q.Aut} {σ : Γ}
    (h : ν σ * (e.autCongr (μ σ))⁻¹ ∈ Q.weylGroup) :
    baseChangeHom Q.flip S (dualGaloisAction ν σ) *
      ((e.dualBaseChange S).autCongr (baseChangeHom P.flip S (dualGaloisAction μ σ)))⁻¹ ∈
        (Q.flip.baseChange S).weylGroup := by
  rw [dualBaseChange, ← baseChangeHom_autCongr, ← map_inv, ← map_mul]
  exact baseChangeHom_mem_weylGroup S (dualGaloisAction_mul_inv_mem_weylGroup μ e h)

end Equiv

end RootPairing
