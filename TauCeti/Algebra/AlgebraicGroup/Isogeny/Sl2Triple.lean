/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Etale
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent

/-!
# `sl₂` triples under isogenies

An isogeny `f : G₂ → G₁` of affine groups of finite type over a field of characteristic zero is an
isomorphism on Lie algebras. So an `sl₂` triple in `Lie(G₁)` comes from a unique `sl₂` triple in
`Lie(G₂)`, and `f` maps the cocharacter of the second triple (`IsSl2Triple.cocharacter`) to that of
the first.

## Main results

* `TauCeti.CommHopfAlgCat.IsIsogeny.exists_isSl2Triple`: an `sl₂` triple in `Lie(G₁)` whose lowering
  element is the image of `N` lifts to an `sl₂` triple in `Lie(G₂)` with lowering element `N`,
  compatibly with cocharacters.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, proof of Theorem 5.4.
-/

public section

open CategoryTheory TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CommHopfAlgCat.IsIsogeny

universe u

variable {k : Type u} [Field k] [CharZero k] {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} {f : H₁ ⟶ H₂}
  {N : Derivation k H₂ (Bialgebra.CounitAlgebra k H₂ k)}

/-- **`sl₂` triples lift through isogenies.** Let `f : G₂ → G₁` be an isogeny in characteristic
zero, and let the image of a tangent vector `N` of `G₂` be the lowering element of an `sl₂` triple
of `G₁`. Then `N` is the lowering element of an `sl₂` triple of `G₂` that maps to the given one, and
`f` maps its cocharacter to the given one. The finite type of `G₂` follows from that of `G₁`. -/
theorem exists_isSl2Triple [Algebra.FiniteType k H₁] (hf : IsIsogeny f)
    {h e : Derivation k H₁ (Bialgebra.CounitAlgebra k H₁ k)}
    (t : IsSl2Triple h e (derivationComp f.hom N)) :
    haveI := hf.finiteType_target
    ∃ (h' e' : Derivation k H₂ (Bialgebra.CounitAlgebra k H₂ k)) (t' : IsSl2Triple h' e' N),
      derivationComp f.hom h' = h ∧ derivationComp f.hom e' = e ∧
        t'.cocharacter.comp f.hom = t.cocharacter := by
  have := hf.finiteType_target
  let T := hf.lieEquivOfEtaleKernel (B := k) hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  have hT (d) : T d = derivationComp f.hom d := hf.lieEquivOfEtaleKernel_apply _ d
  have t' := t.mapLieEquiv T.symm
  rw [← hT, T.symm_apply_apply] at t'
  have hh : derivationComp f.hom (T.symm h) = h := by rw [← hT, T.apply_symm_apply]
  have he : derivationComp f.hom (T.symm e) = e := by rw [← hT, T.apply_symm_apply]
  refine ⟨T.symm h, T.symm e, t', hh, he, ?_⟩
  have hmap := t'.cocharacter_map f (by rw [derivationCompLieHom_apply, hh]; exact t.h_ne_zero)
  simp only [derivationCompLieHom_apply, hh, he] at hmap
  exact hmap.symm

end TauCeti.CommHopfAlgCat.IsIsogeny
