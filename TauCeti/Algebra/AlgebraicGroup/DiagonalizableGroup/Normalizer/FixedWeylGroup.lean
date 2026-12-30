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
# The fixed Weyl group of a diagonalizable subgroup

Let `G = Spec H` be an affine group over a commutative semiring `R`, let `σ` be an endomorphism of
`G`, and let `D(X) → G` be a homomorphism from a diagonalizable group, given by
`π : H →ₐc[R] R[X]`. The automorphisms of the character group `X` through which rational points of
`G` fixed by `σ` act on `D(X)` form a group `fixedWeylGroup σ π`. If `R` is a ring with connected
spectrum and `D(X)` is a closed subgroup, then this is a subgroup of the Weyl group.

Suppose that `D(X)` is a closed subgroup, that `R` is nonzero and that `σ` acts on `D(X)` through an
endomorphism `f` of `X`. Then the fixed Weyl group commutes with `f`, so it acts on the group
`X ^ f` of characters fixed by `f`. This file defines its invariants in the group algebra
`R[X ^ f]`.

## Main definitions

* `BialgHom.fixedWeylGroup`: the automorphisms of `X` through which the rational points fixed by
  `σ` act on `D(X)`.
* `BialgHom.fixedWeylInvariants`: the invariants of this group in `R[X ^ f]`.

## Main results

* `BialgHom.comp_comm_of_mem_fixedWeylGroup`: the fixed Weyl group commutes with `f`.
* `BialgHom.fixedWeylGroup_le_weylGroup`, `BialgHom.fixedWeylGroup_id`: the fixed Weyl group is a
  subgroup of the Weyl group, and for `σ = 1` it is the Weyl group.
* `BialgHom.mem_fixedWeylInvariants_iff_domCongr`: the invariants in terms of the action on
  `X ^ f`.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv

namespace BialgHom

noncomputable section

variable {R H X : Type*} [CommGroup X]

section Semiring

variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable (σ : H →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R X) {f : X →* X}

/-- The **fixed Weyl group** of a diagonalizable group `D(X) → G` for an endomorphism `σ` of `G`:
the automorphisms of `X` through which the rational points of `G` fixed by `σ` act on `D(X)`. For
the maximal torus of a pinned split reductive group over a field and an automorphism `σ` that
preserves the pinning, this is the subgroup of the Weyl group fixed by `σ`. The analogue for root
data is `RootPairing.fixedWeylGroup`. -/
def fixedWeylGroup : Subgroup (MulAut X) where
  carrier := {w | ∃ n : WithConv (H →ₐ[R] R), σ.mapDomain n = n ∧ π.ConjugatesBy n w.toMonoidHom}
  one_mem' := ⟨1, map_one _, conjugatesBy_one⟩
  mul_mem' := fun ⟨n, hn, h⟩ ⟨m, hm, h'⟩ ↦ ⟨m * n, by rw [map_mul, hm, hn], h'.mul h⟩
  inv_mem' := fun ⟨n, hn, h⟩ ↦ ⟨n⁻¹, by rw [map_inv, hn], h.inv⟩

variable {σ π}

/-- An automorphism of `X` is in the fixed Weyl group exactly when some rational point fixed by
`σ` acts on `D(X)` through it. -/
theorem mem_fixedWeylGroup_iff_exists_conjugatesBy {w : MulAut X} :
    w ∈ fixedWeylGroup σ π ↔
      ∃ n : WithConv (H →ₐ[R] R), σ.mapDomain n = n ∧ π.ConjugatesBy n w.toMonoidHom :=
  Iff.rfl

/-- If `D(X)` is a closed subgroup and `σ` acts on it through `f`, then the fixed Weyl group
commutes with `f`. -/
theorem comp_comm_of_mem_fixedWeylGroup [Nontrivial R] (hπ : Function.Surjective π)
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) {w : MulAut X}
    (hw : w ∈ fixedWeylGroup σ π) : (w : X →* X).comp f = f.comp (w : X →* X) := by
  obtain ⟨n, hn, h⟩ := mem_fixedWeylGroup_iff_exists_conjugatesBy.mp hw
  exact h.comp_eq_comp_of_mapDomain hπ hσ (hn.symm ▸ h)

variable (σ π f) in
/-- The **fixed Weyl invariants**: the elements of `R[X ^ f]` that are fixed by the fixed Weyl
group as functions on `D(X)`. If `D(X)` is a closed subgroup, `R` is nonzero and `σ` acts on `D(X)`
through `f`, then the fixed Weyl group acts on `X ^ f` and these are the invariants of the action
(`BialgHom.mem_fixedWeylInvariants_iff_domCongr`). -/
def fixedWeylInvariants : Subalgebra R (MonoidAlgebra R (fixedSubgroup f)) :=
  (FixedPoints.subalgebra R (MonoidAlgebra R X)
    ((fixedWeylGroup σ π).map (MonoidAlgebra.domCongrAut (R := R) (A := R)))).comap
      (MonoidAlgebra.mapDomainAlgHom R R (fixedSubgroup f).subtype)

/-- An element of `R[X ^ f]` is a fixed Weyl invariant exactly when the fixed Weyl group fixes
it as a function on `D(X)`. -/
@[simp]
theorem mem_fixedWeylInvariants_iff {q : MonoidAlgebra R (fixedSubgroup f)} :
    q ∈ fixedWeylInvariants σ π f ↔ ∀ w ∈ fixedWeylGroup σ π,
      MonoidAlgebra.domCongr R R w (MonoidAlgebra.mapDomain Subtype.val q) =
        MonoidAlgebra.mapDomain Subtype.val q := by
  simp [fixedWeylInvariants, FixedPoints.mem_subalgebra, Subgroup.smul_def]

/-- If `D(X)` is a closed subgroup and `σ` acts on it through `f`, then an element of `R[X ^ f]` is
a fixed Weyl invariant exactly when it is fixed by the action of the fixed Weyl group on
`X ^ f`. -/
theorem mem_fixedWeylInvariants_iff_domCongr [Nontrivial R] (hπ : Function.Surjective π)
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)
    {q : MonoidAlgebra R (fixedSubgroup f)} :
    q ∈ fixedWeylInvariants σ π f ↔ ∀ (w : MulAut X) (hw : w ∈ fixedWeylGroup σ π),
      MonoidAlgebra.domCongr R R
        (fixedSubgroupCongr w (comp_comm_of_mem_fixedWeylGroup hπ hσ hw)) q = q := by
  rw [mem_fixedWeylInvariants_iff]
  refine forall₂_congr fun w hw ↦ ?_
  rw [← (MonoidAlgebra.mapDomain_injective (R := R) Subtype.val_injective).eq_iff]
  simp only [MonoidAlgebra.domCongr_eq_mapDomainRingHom, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_mapDomain]
  exact Eq.congr_left (congrArg (MonoidAlgebra.mapDomain · q)
    (funext fun x ↦ (coe_fixedSubgroupCongr_apply w _ x).symm))

end Semiring

section Ring

variable [CommRing R] [CommRing H] [HopfAlgebra R H] [ConnectedSpace (PrimeSpectrum R)]
variable (σ : H →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- The fixed Weyl group of a closed subgroup `D(X)` is a subgroup of the Weyl group. -/
theorem fixedWeylGroup_le_weylGroup : fixedWeylGroup σ π ≤ weylGroup π hπ := fun _ hw ↦
  have ⟨n, _, h⟩ := mem_fixedWeylGroup_iff_exists_conjugatesBy.mp hw
  (mem_weylGroup_iff_exists_conjugatesBy π hπ).mpr ⟨n, h⟩

/-- For the identity endomorphism the fixed Weyl group is the Weyl group. -/
theorem fixedWeylGroup_id : fixedWeylGroup (.id R H) π = weylGroup π hπ :=
  Subgroup.ext fun w ↦ by
    simp [mem_fixedWeylGroup_iff_exists_conjugatesBy, mem_weylGroup_iff_exists_conjugatesBy]

end Ring

end

end BialgHom
