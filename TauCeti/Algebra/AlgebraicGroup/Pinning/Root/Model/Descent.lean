/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Rigidity

/-!
# Pinned automorphisms and pinned isomorphisms over an extension of the base

Let `p` be a pinning of a smooth reductive group `G` over a ring `R` with connected spectrum, with a
root model `M` for the based root datum `(P, b)`, and let `R → S` be a map to a ring with connected
spectrum. This file compares the pinned automorphisms of `G` with those of `G_S`.

The homomorphism from the pinned automorphisms to the automorphisms of `(P, b)` commutes with base
change. So if it is surjective over `R`, then it is surjective over `S`, and if moreover pinned
automorphisms are determined by their action on characters, then base change is a bijection from the
pinned automorphisms of `G` to those of `G_S`.

Over a field `k` of characteristic zero these conditions hold by the isomorphism theorem
(`TauCeti.SplitMaximalTorus.RootModel.existsUnique_pinning_comapOfIso_eq_reindex`). For a domain `S`
which contains `k` this gives the isomorphism theorem for the base changes to `S` of pinned groups
over `k`, and it shows that every pinned isomorphism between them is defined over `k`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutHom_pinnedAutBaseChange`: base change does not
  change the based automorphism of a pinned automorphism.
* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutBaseChange_bijective_of_surjective`: a criterion for
  base change to be a bijection on pinned automorphisms, in every characteristic. For tori with
  root groups see `TauCeti.SplitMaximalTorus.RootModel.pinnedAutBaseChange_bijective_of_rootGroups`.
* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutBaseChange_bijective`: it is a bijection from a
  field of characteristic zero to a domain.
* `TauCeti.SplitMaximalTorus.RootModel.baseChange_pinnedAutEquiv_symm_apply`: the equivalence of
  pinned and based automorphisms is compatible with extension of the base field.
* `TauCeti.SplitMaximalTorus.RootModel.isPinnedIso_baseChange_iff`: an isomorphism over the field
  is pinned if and only if its base change is.
* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_isPinnedIso_baseChange`: the isomorphism theorem
  over a domain which contains a field of characteristic zero.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.existsUnique_mapIso_eq`: pinned isomorphisms are
  defined over the base field.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25 and Remark 23.26.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section PinnedAutHom

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r}
  (M : p.torus.RootModel p.borel b)
  (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]

/-- **Base change does not change the based automorphism of a pinned automorphism.** -/
@[simp]
theorem pinnedAutHom_pinnedAutBaseChange (σ : p.pinnedAut) :
    (M.baseChange S).pinnedAutHom (p.pinnedAutBaseChange S σ) = M.pinnedAutHom σ := by
  refine Subtype.ext (eq_of_smul_eq_smul fun x : X ↦ M.characterEquiv.injective ?_)
  rw [characterEquiv_pinnedAutHom_smul, ← M.baseChange_characterEquiv S,
    characterEquiv_pinnedAutHom_smul, Pinning.characterAction_pinnedAutBaseChange]

/-- If every based automorphism of the root datum comes from a pinned automorphism over `R`, then
so it does over every `R`-algebra `S` with connected spectrum. -/
theorem baseChange_pinnedAutHom_surjective (h : Function.Surjective M.pinnedAutHom) :
    Function.Surjective (M.baseChange S).pinnedAutHom :=
  .of_comp (g := p.pinnedAutBaseChange S) <| by
    simpa only [Function.comp_def, pinnedAutHom_pinnedAutBaseChange] using h

/-- **Pinned automorphisms do not change under base change**, if every based automorphism of the
root datum comes from a pinned automorphism over `R`, and pinned automorphisms are determined by
their action on the characters over `R` and over `S`. -/
theorem pinnedAutBaseChange_bijective_of_surjective (h : Function.Surjective M.pinnedAutHom)
    (hR : Function.Injective p.characterAction)
    (hS : Function.Injective (p.baseChange S).characterAction) :
    Function.Bijective (p.pinnedAutBaseChange S) := by
  refine ⟨p.pinnedAutBaseChange_injective S hR, fun τ ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := h ((M.baseChange S).pinnedAutHom τ)
  exact ⟨σ, (M.baseChange S).pinnedAutHom_injective_iff.mpr hS (by simpa using hσ)⟩

/-- **Pinned automorphisms do not change under base change between Noetherian rings with connected
spectra, in every characteristic**, if every based automorphism of the root datum comes from a
pinned automorphism over `R` and the torus of `p` has root groups for a root datum with a base of
simple roots of `p`. -/
theorem pinnedAutBaseChange_bijective_of_rootGroups [IsNoetherianRing R] [IsNoetherianRing S]
    {κ Z : Type*} [AddCommGroup Z] {Q : RootDatum κ (ULift.{u} (Fin r) →₀ ℤ) Z}
    (D : p.torus.RootGroups Q) (c : Q.Base)
    (hc : ∀ i ∈ c.support, p.torus.IsSimpleRoot p.borel (Q.root i))
    (h : Function.Surjective M.pinnedAutHom) : Function.Bijective (p.pinnedAutBaseChange S) :=
  M.pinnedAutBaseChange_bijective_of_surjective S h
    (p.characterAction_injective_of_rootGroups D c hc)
    (p.baseChange_characterAction_injective_of_rootGroups D c hc S)

end PinnedAutHom

section Field

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {b : P.Base} {b' : P'.Base}
  {k : Type u} [Field k] [CharZero k]
  {H H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] [Algebra.Smooth k H'] {r : ℕ} {p : Pinning k H r} {p' : Pinning k H' r}
  (M : p.torus.RootModel p.borel b) (M' : p'.torus.RootModel p'.borel b')
  (S : Type u) [CommRing S] [IsDomain S] [Algebra k S]

include M in
/-- **Pinned automorphisms do not change under extension of scalars** from a field of characteristic
zero to a domain. -/
theorem pinnedAutBaseChange_bijective : Function.Bijective (p.pinnedAutBaseChange S) :=
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  M.pinnedAutBaseChange_bijective_of_surjective S M.pinnedAutHom_surjective
    p.characterAction_injective (p.baseChange S).characterAction_injective

/-- **The pinned automorphisms over a domain containing a field of characteristic zero are the based
automorphisms of the root datum.** -/
theorem baseChange_pinnedAutHom_bijective :
    Function.Bijective (M.baseChange S).pinnedAutHom :=
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  ⟨(M.baseChange S).pinnedAutHom_injective,
    M.baseChange_pinnedAutHom_surjective S M.pinnedAutHom_surjective⟩

/-- **The equivalence of pinned and based automorphisms is compatible with extension of the base
field.** The pinned automorphism of `G_K` attached to a based automorphism `δ` is the base change of
the pinned automorphism of `G` attached to `δ`. -/
theorem baseChange_pinnedAutEquiv_symm_apply (K : Type u) [Field K] [CharZero K] [Algebra k K]
    (δ : b.basedAut) :
    (M.baseChange K).pinnedAutEquiv.symm δ =
      p.pinnedAutBaseChange K (M.pinnedAutEquiv.symm δ) := by
  rw [MulEquiv.symm_apply_eq, pinnedAutEquiv_apply, pinnedAutHom_pinnedAutBaseChange,
    pinnedAutHom_pinnedAutEquiv_symm]

/-- **The isomorphism theorem in terms of pinned isomorphisms.** Over a field of characteristic zero
there is exactly one pinned isomorphism over each isomorphism of based root data. -/
theorem existsUnique_isPinnedIso (g : P.Equiv P') (h : b.map g = b') :
    ∃! e : H ≅ H', M.IsPinnedIso M' g e := by
  have hg : M.characterCongr M' g =
      (M.characterEquiv.symm.trans (g.weightEquiv.trans M'.characterEquiv)).toAddEquiv :=
    AddEquiv.ext <| M.characterEquiv.surjective.forall.mpr fun x ↦ by simp
  simpa only [isPinnedIso_iff, hg] using M.existsUnique_pinning_comapOfIso_eq_reindex M' g h

variable {M M'} in
/-- An isomorphism of pinned groups over a field of characteristic zero is pinned over `g` if and
only if its base change to a domain is pinned over `g`. -/
theorem isPinnedIso_baseChange_iff {g : P.Equiv P'} {e : H ≅ H'} :
    (M.baseChange S).IsPinnedIso (M'.baseChange S) g
      ((CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso e) ↔ M.IsPinnedIso M' g e := by
  refine ⟨fun h ↦ ?_, .baseChange S⟩
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  obtain ⟨e', he', -⟩ := M.existsUnique_isPinnedIso M' g h.map_base_eq
  have heq : e' = e := Iso.ext <| CommHopfAlgCat.baseChangeMap_injective_hom (K := S)
    (algebraMap k S).injective (congrArg Iso.hom ((he'.baseChange S).eq h))
  rwa [← heq]

variable {S} in
/-- **Pinned isomorphisms are defined over the base field.** Let `G` and `G'` be pinned groups over
a field `k` of characteristic zero, and let `S` be a domain containing `k`. Every pinned isomorphism
between their base changes to `S` is the base change of exactly one isomorphism over `k`, and this
isomorphism is pinned over the same equivalence of root data. -/
theorem IsPinnedIso.existsUnique_mapIso_eq {g : P.Equiv P'}
    {f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S) H'}
    (hf : (M.baseChange S).IsPinnedIso (M'.baseChange S) g f) :
    ∃! e : H ≅ H', M.IsPinnedIso M' g e ∧
      (CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso e = f := by
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  obtain ⟨e, he, -⟩ := M.existsUnique_isPinnedIso M' g hf.map_base_eq
  exact ⟨e, ⟨he, (he.baseChange S).eq hf⟩, fun e' h ↦ h.1.eq he⟩

/-- **The isomorphism theorem over a domain containing a field of characteristic zero.** Let `G` and
`G'` be pinned groups over a field `k` of characteristic zero, and let `S` be a domain containing
`k`. Over every isomorphism `g` of the based root data there is exactly one pinned isomorphism
between the base changes of `G` and `G'` to `S`. -/
theorem existsUnique_isPinnedIso_baseChange (g : P.Equiv P') (h : b.map g = b') :
    ∃! f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S) H',
      (M.baseChange S).IsPinnedIso (M'.baseChange S) g f := by
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  obtain ⟨e, he, -⟩ := M.existsUnique_isPinnedIso M' g h
  exact ⟨_, he.baseChange S, fun f hf ↦ hf.eq (he.baseChange S)⟩

end Field

end TauCeti.SplitMaximalTorus.RootModel
