/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The twisted Weyl group of a closed diagonalizable subgroup

Let `G = Spec H` be an affine group over a commutative ring `R` with connected spectrum, let `σ` be
an endomorphism of `G`, and let `D(X)` be a closed diagonalizable subgroup, given by a surjective
map `π : H →ₐc[R] R[X]`. The rational points of the normalizer of `D(X)` that are fixed by `σ` act
on the character group `X`. Their image is a subgroup `twistedWeylGroup σ π hπ` of the Weyl group.

Suppose that `σ` acts on `D(X)` through an endomorphism `f` of `X`. Then the twisted Weyl group
commutes with `f`, so it acts on the group `X ^ f` of characters fixed by `f`. This file defines its
invariants in the group algebra `R[X ^ f]`.

## Main definitions

* `BialgHom.twistedWeylGroup`: the automorphisms of `X` induced by the points of the normalizer that
  are fixed by `σ`.
* `BialgHom.twistedWeylInvariants`: the invariants of this group in `R[X ^ f]`.

## Main results

* `BialgHom.comp_comm_of_mem_twistedWeylGroup`: the twisted Weyl group commutes with `f`.
* `BialgHom.twistedWeylGroup_id`: for `σ = 1` this is the Weyl group.
* `BialgHom.mem_twistedWeylInvariants_iff_domCongr`: the invariants in terms of the action on
  `X ^ f`.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv

namespace BialgHom

noncomputable section

variable {R H X : Type*} [CommGroup X]
variable [CommRing R] [CommRing H] [HopfAlgebra R H] [ConnectedSpace (PrimeSpectrum R)]
variable (σ : H →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)
  {f : X →* X}

/-- The **twisted Weyl group** of a closed diagonalizable subgroup `D(X)` of `G` for an endomorphism
`σ` of `G`: the automorphisms of `X` induced by the rational points of the normalizer of `D(X)` that
are fixed by `σ`. For the maximal torus of a pinned split reductive group over a field and an
automorphism `σ` that preserves the pinning, this is the subgroup of the Weyl group fixed by `σ`.
The analogue for root data is `RootPairing.fixedWeylGroup`. -/
def twistedWeylGroup : Subgroup (MulAut X) :=
  ((fixedSubgroup σ.mapDomain).subgroupOf (normalizerPoints π hπ)).map
    (normalizerCharacterHom π hπ)

variable {σ π hπ}

/-- An automorphism of `X` is in the twisted Weyl group exactly when some rational point fixed by
`σ` acts on `D(X)` through it. -/
theorem mem_twistedWeylGroup_iff_exists_conjugatesBy {w : MulAut X} :
    w ∈ twistedWeylGroup σ π hπ ↔
      ∃ n : WithConv (H →ₐ[R] R), σ.mapDomain n = n ∧ π.ConjugatesBy n w.toMonoidHom := by
  rw [twistedWeylGroup, Subgroup.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨(n⁻¹ : normalizerPoints π hπ), ?_, ?_⟩
    · rw [Subgroup.coe_inv, map_inv, mem_fixedSubgroup.mp (Subgroup.mem_subgroupOf.mp hn)]
    · simpa only [inv_inv] using conjugatesBy_normalizerCharacterHom hπ n⁻¹
  · rintro ⟨n, hn, h⟩
    have h' : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom n⁻¹⁻¹) =
        (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom := by
      rw [inv_inv]
      exact conjugatesBy_toMonoidHom_iff_comp_pointConjugationAlgHom.mp h
    refine ⟨_, ?_, normalizerCharacterHom_of_comp_eq π hπ n⁻¹ w h'⟩
    rw [Subgroup.mem_subgroupOf, mem_fixedSubgroup, map_inv, hn]

variable (σ π hπ) in
/-- The twisted Weyl group is a subgroup of the Weyl group. -/
theorem twistedWeylGroup_le_weylGroup : twistedWeylGroup σ π hπ ≤ weylGroup π hπ := fun _ hw ↦
  (mem_weylGroup_iff_exists_normalizerCharacterHom_eq π hπ).mpr <|
    MonoidHom.mem_range.mp (Subgroup.map_le_range (normalizerCharacterHom π hπ) _ hw)

variable (π hπ) in
/-- For the identity endomorphism the twisted Weyl group is the Weyl group. -/
@[simp]
theorem twistedWeylGroup_id : twistedWeylGroup (.id R H) π hπ = weylGroup π hπ :=
  Subgroup.ext fun w ↦ by
    simp [mem_twistedWeylGroup_iff_exists_conjugatesBy, mem_weylGroup_iff_exists_conjugatesBy]

/-- If `σ` acts on `D(X)` through `f`, then the twisted Weyl group commutes with `f`. -/
theorem comp_comm_of_mem_twistedWeylGroup
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) {w : MulAut X}
    (hw : w ∈ twistedWeylGroup σ π hπ) : (w : X →* X).comp f = f.comp (w : X →* X) := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  obtain ⟨n, hn, h⟩ := mem_twistedWeylGroup_iff_exists_conjugatesBy.mp hw
  exact h.comp_comm_of_mapDomain hπ hσ (hn.symm ▸ h)

variable (σ π hπ f) in
/-- The **twisted Weyl invariants**: the elements of `R[X ^ f]` that are fixed by the twisted Weyl
group as functions on `D(X)`. If `σ` acts on `D(X)` through `f`, then the twisted Weyl group acts on
`X ^ f` and these are the invariants of the action
(`BialgHom.mem_twistedWeylInvariants_iff_domCongr`). -/
def twistedWeylInvariants : Subalgebra R (MonoidAlgebra R (fixedSubgroup f)) :=
  ⨅ w : twistedWeylGroup σ π hπ, AlgHom.equalizer
    ((MonoidAlgebra.domCongr R R (w : MulAut X)).toAlgHom.comp
      (MonoidAlgebra.mapDomainAlgHom R R (fixedSubgroup f).subtype))
    (MonoidAlgebra.mapDomainAlgHom R R (fixedSubgroup f).subtype)

/-- An element of `R[X ^ f]` is a twisted Weyl invariant exactly when the twisted Weyl group fixes
it as a function on `D(X)`. -/
@[simp]
theorem mem_twistedWeylInvariants_iff {q : MonoidAlgebra R (fixedSubgroup f)} :
    q ∈ twistedWeylInvariants σ π hπ f ↔ ∀ w ∈ twistedWeylGroup σ π hπ,
      MonoidAlgebra.domCongr R R w (MonoidAlgebra.mapDomain Subtype.val q) =
        MonoidAlgebra.mapDomain Subtype.val q := by
  simp [twistedWeylInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]

/-- If `σ` acts on `D(X)` through `f`, then an element of `R[X ^ f]` is a twisted Weyl invariant
exactly when it is fixed by the action of the twisted Weyl group on `X ^ f`. -/
theorem mem_twistedWeylInvariants_iff_domCongr
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)
    {q : MonoidAlgebra R (fixedSubgroup f)} :
    q ∈ twistedWeylInvariants σ π hπ f ↔ ∀ (w : MulAut X) (hw : w ∈ twistedWeylGroup σ π hπ),
      MonoidAlgebra.domCongr R R
        (fixedSubgroupCongr w (comp_comm_of_mem_twistedWeylGroup hσ hw)) q = q := by
  rw [mem_twistedWeylInvariants_iff]
  refine forall₂_congr fun w hw ↦ ?_
  rw [← (MonoidAlgebra.mapDomain_injective (R := R) Subtype.val_injective).eq_iff]
  simp only [MonoidAlgebra.domCongr_eq_mapDomainRingHom, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_mapDomain]
  exact Eq.congr_left (congrArg (MonoidAlgebra.mapDomain · q)
    (funext fun x ↦ (coe_fixedSubgroupCongr_apply w _ x).symm))

end

end BialgHom
