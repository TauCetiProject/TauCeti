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
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity

/-!
# `sl₂` triples under isogenies

An isogeny `f : G₂ → G₁` of affine groups of finite type over a field of characteristic zero is an
isomorphism on Lie algebras. So an `sl₂` triple in `Lie(G₁)` comes from a unique `sl₂` triple in
`Lie(G₂)`, and `f` maps the cocharacter of the second triple (`IsSl2Triple.cocharacter`) to that of
the first. In the same way every homomorphism `SL₂ → G₁` lifts uniquely to `G₂`.

## Main results

* `TauCeti.CommHopfAlgCat.IsIsogeny.exists_isSl2Triple`: an `sl₂` triple in `Lie(G₁)` whose lowering
  element is the image of `N` lifts to an `sl₂` triple in `Lie(G₂)` with lowering element `N`,
  compatibly with cocharacters.
* `TauCeti.CommHopfAlgCat.IsIsogeny.existsUnique_comp_eq_specialLinear`: a homomorphism `SL₂ → G₁`
  lifts uniquely to `G₂`.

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

/-- **Homomorphisms from `SL₂` lift through isogenies.** Let `f : G₂ → G₁` be an isogeny of affine
groups of finite type over a field of characteristic zero. Every homomorphism `SL₂ → G₁` lifts to a
unique homomorphism `SL₂ → G₂`. The kernel of `f` need not be central. -/
theorem existsUnique_comp_eq_specialLinear [Algebra.FiniteType k H₁] (hf : IsIsogeny f)
    (s : H₁ ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    ∃! s' : H₂ ⟶ SpecialLinear.coordinateHopfAlgebra k 2, f ≫ s' = s := by
  have := hf.finiteType_target
  let T := hf.lieEquivOfEtaleKernel (B := k) hf.algebraEtale_quotient_kernelHopfIdeal_of_charZero
  have hT : T.toLieHom = derivationCompLieHom (B := k) f.hom := hf.lieEquivOfEtaleKernel_toLieHom _
  have key (s' : H₂ ⟶ SpecialLinear.coordinateHopfAlgebra k 2) : f ≫ s' = s ↔
      derivationCompLieHom (B := k) s'.hom =
        T.symm.toLieHom.comp (derivationCompLieHom (B := k) s.hom) := by
    refine ⟨?_, fun h ↦ (f ≫ s').eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2) s ?_⟩
    · rintro rfl
      rw [CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, ← hT]
      exact LieHom.ext fun d ↦ (T.symm_apply_apply _).symm
    · rw [CommHopfAlgCat.hom_comp, derivationCompLieHom_comp, ← hT, h]
      exact LieHom.ext fun d ↦ T.apply_symm_apply _
  simpa only [key] using SpecialLinear.existsUnique_derivationCompLieHom_eq _

end TauCeti.CommHopfAlgCat.IsIsogeny
