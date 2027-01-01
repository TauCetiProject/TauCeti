/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem

/-!
# The pinned lift of a based action

Let `G` be a split reductive group with a pinning `p`, and let a root model realize a based root
datum `(P, b)` on the torus of `p`. This file compares the homomorphisms from a monoid `Q` to the
automorphisms of `(P, b)` with the homomorphisms from `Q` to the pinned automorphisms of `G`.

Over a base ring with connected spectrum, a pinned automorphism of `G` is pinned over the
automorphism of `(P, b)` that it induces. So every action of `Q` by pinned automorphisms is a lift
of the based action that it induces, in the sense of
`TauCeti.SplitMaximalTorus.RootModel.PinnedAction`. Over a field of characteristic zero the
isomorphism theorem gives the converse: every based action has a lift to `G`. The lift is unique,
and it is given by the isomorphism of the group of based automorphisms with the group of pinned
automorphisms.

For the dual group of a reductive group over a field `k` and the dual of the action of the absolute
Galois group of `k` on the based root datum, the lift is the action of the Galois group on the dual
group in the definition of the L-group.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.ofPinnedAut`: an action by pinned automorphisms,
  as a lift of the based action that it induces.
* `TauCeti.SplitMaximalTorus.RootModel.pinnedLift`: the lift of a based action, over a field of
  characteristic zero.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.isPinnedIso_asIso_iff`: a pinned automorphism is pinned over
  exactly one automorphism of the root datum, the one that it induces.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.pinnedAutHom_coordinate`: a lift of `a` induces
  the based action `a`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.coordinate_apply`: every lift of `a` is given by
  the isomorphism of the based with the pinned automorphisms.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {r : ℕ} {Q : Type*} [Monoid Q]

section Connected

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H]
  {p : Pinning R H r} (M : p.torus.RootModel p.borel b)

/-- **A pinned automorphism is pinned over the based automorphism that it induces**, and over no
other automorphism of the root datum. -/
theorem isPinnedIso_asIso_iff (σ : p.pinnedAut) {g : P.Aut} :
    M.IsPinnedIso M g (σ : Aut H).asIso ↔ (M.pinnedAutHom σ : P.Aut) = g := by
  have hsmul (g : P.Aut) (x : X) :
      M.characterCongr M g (M.characterEquiv x) = M.characterEquiv (g • x) := by
    rw [characterCongr_characterEquiv, ← RootPairing.Equiv.weightHom_apply_eq_smul,
      RootPairing.Equiv.weightHom_apply]
  rw [isPinnedIso_iff, ← p.toAdd_characterAction_eq_iff]
  refine ⟨fun h ↦ eq_of_smul_eq_smul fun x : X ↦ M.characterEquiv.injective ?_, ?_⟩
  · rw [characterEquiv_pinnedAutHom_smul, h, hsmul]
  · rintro rfl
    refine AddEquiv.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
    rw [← characterEquiv_pinnedAutHom_smul, hsmul]

/-- **An action by pinned automorphisms is a lift of the based action that it induces.** -/
def PinnedAction.ofPinnedAut (c : Q →* p.pinnedAut) : M.PinnedAction (M.pinnedAutHom.comp c) :=
  .ofIsPinnedIso (p.pinnedAut.subtype.comp c) fun q ↦ (M.isPinnedIso_asIso_iff (c q)).mpr rfl

/-- The lift given by an action by pinned automorphisms is this action. -/
@[simp]
theorem PinnedAction.ofPinnedAut_coordinate (c : Q →* p.pinnedAut) :
    (PinnedAction.ofPinnedAut M c).coordinate = p.pinnedAut.subtype.comp c :=
  PinnedAction.ofIsPinnedIso_coordinate _ _

variable {M} in
/-- **The based automorphism induced by the automorphism of `q` in a lift of `a` is `a q`.** -/
@[simp]
theorem PinnedAction.pinnedAutHom_coordinate {a : Q →* b.basedAut} (L : M.PinnedAction a) (q : Q) :
    M.pinnedAutHom ⟨L.coordinate q, L.coordinate_mem_pinnedAut q⟩ = a q :=
  Subtype.ext ((M.isPinnedIso_asIso_iff _).mp (L.isPinnedIso_coordinate q))

end Connected

section Field

variable {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {p : Pinning k H r}
  (M : p.torus.RootModel p.borel b) (a : Q →* b.basedAut)

/-- **The pinned lift of a based action** to a pinned split reductive group over a field of
characteristic zero. It is unique (`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.subsingleton`),
and `q` acts through the pinned automorphism which corresponds to `a q`
(`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.coordinate_apply`). -/
def pinnedLift : M.PinnedAction a :=
  .ofIsPinnedIso (p.pinnedAut.subtype.comp (M.pinnedAutEquiv.symm.toMonoidHom.comp a)) fun q ↦
    (M.isPinnedIso_asIso_iff (M.pinnedAutEquiv.symm (a q))).mpr (by simp)

/-- The lift of the restriction of a based action along `g` is the restriction of its lift. -/
@[simp]
theorem pinnedLift_comp {Q' : Type*} [Monoid Q'] (g : Q' →* Q) :
    M.pinnedLift (a.comp g) = (M.pinnedLift a).comp g :=
  Subsingleton.elim _ _

/-- Every based action has exactly one lift over a field of characteristic zero. -/
instance : Unique (M.PinnedAction a) :=
  Unique.mk' _ (h₁ := ⟨M.pinnedLift a⟩)

variable {M a}

/-- **Every lift of a based action `a` over a field of characteristic zero** acts by the pinned
automorphisms which correspond to the values of `a`. -/
theorem PinnedAction.coordinate_apply (L : M.PinnedAction a) (q : Q) :
    L.coordinate q = (M.pinnedAutEquiv.symm (a q) : Aut H) := by
  rw [← L.pinnedAutHom_coordinate q, pinnedAutEquiv_symm_pinnedAutHom]

end Field

end TauCeti.SplitMaximalTorus.RootModel
