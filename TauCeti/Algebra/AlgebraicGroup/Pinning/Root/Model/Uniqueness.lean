/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness

/-!
# Uniqueness of homomorphisms from a pinned group with a root model

Let `p` be a pinning of a reductive group `G` over a domain of characteristic zero whose torus and
Borel subgroup realize a based root datum. This file states `TauCeti.Pinning.hom_ext` in terms of
the root datum: a homomorphism from `G` is determined by the image of the universal point of the
torus and by the images of the simple root vectors. So an action on `G` is determined by its effect
on the universal point and on the simple root vectors.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.hom_ext`: homomorphisms from `G` that agree on the universal
  point of the torus and on the simple root vectors are equal.
* `TauCeti.SplitMaximalTorus.RootModel.action_ext`: the same for actions on `G`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17.
-/

public section

noncomputable section

open CategoryTheory WithConv

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [IsDomain k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

/-- A homomorphism from the pinned group is determined by the image of the universal point of the
torus and by the images of the simple root vectors. No condition is needed on the target. -/
theorem hom_ext {L : _root_.CommHopfAlgCat.{u} k} {f g : L ⟶ H}
    (htorus : BialgHom.mapDomain f.hom
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits) =
      BialgHom.mapDomain g.hom
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits))
    (hroot : ∀ i, Derivation.dualCotangentMap f.hom (M.simpleRootVector i) =
      Derivation.dualCotangentMap g.hom (M.simpleRootVector i)) : f = g := by
  refine p.hom_ext ?_ ?_
  · refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦
      M.torusPointsMulEquiv_universal_injective ?_)
    have hx := DFunLike.congr_fun (congrArg ofConv htorus) x
    rwa [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, torusPoints_apply,
      torusPoints_apply, ← _root_.CommHopfAlgCat.comp_apply,
      ← _root_.CommHopfAlgCat.comp_apply] at hx
  · rintro ⟨α, hα⟩
    obtain ⟨i, hi, rfl⟩ := (M.isSimpleRoot_iff α).mp hα
    simpa only [simpleRootVector_eq_rootVector] using hroot ⟨i, hi⟩

/-- An action on the pinned group is determined by the action on the universal point of the torus
and on the simple root vectors. -/
theorem action_ext {Q : Type*} [Monoid Q] {ρ ρ' : Q →* Aut H}
    (htorus : ∀ q, CommHopfAlgCat.pointsAction ρ _ q
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits) =
      CommHopfAlgCat.pointsAction ρ' _ q
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits))
    (hroot : ∀ q i, Derivation.dualCotangentMap (ρ q).asIso.inv.hom (M.simpleRootVector i) =
      Derivation.dualCotangentMap (ρ' q).asIso.inv.hom (M.simpleRootVector i)) : ρ = ρ' := by
  refine MonoidHom.ext fun q ↦ Aut.ext (Iso.ext_inv (M.hom_ext ?_ (hroot q)))
  have h := htorus q
  rwa [CommHopfAlgCat.pointsAction_apply, CommHopfAlgCat.pointsAction_apply, Aut.inv_asIso,
    Aut.inv_asIso, Iso.symm_hom, Iso.symm_hom] at h

end TauCeti.SplitMaximalTorus.RootModel
