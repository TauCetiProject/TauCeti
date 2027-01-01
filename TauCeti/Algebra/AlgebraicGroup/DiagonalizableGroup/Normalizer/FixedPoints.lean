/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.MonoidAlgebra.CocycleTwist
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The Weyl group of the fixed points of an endomorphism

Let `G = Spec H` be an affine group over a commutative semiring `R`, let `σ` be an endomorphism of
`G`, and let `D(X) → G` be a homomorphism from a diagonalizable group, given by
`π : H →ₐc[R] R[X]`. The automorphisms of the character group `X` through which rational points of
`G` fixed by `σ` act on `D(X)` form a group `weylGroupOfFixedPoints σ π`. If `R` is a ring with
connected spectrum and `D(X)` is a closed subgroup, then this is a subgroup of the Weyl group.

Suppose that `D(X)` is a closed subgroup, that `R` is nonzero and that `σ` acts on `D(X)` through an
endomorphism `f` of `X`. Then the elements of `weylGroupOfFixedPoints σ π` commute with `f`, so this
group acts on the group `X ^ f` of characters fixed by `f`. This file defines its invariants in the
group algebra `R[X ^ f]`.

An element of the Weyl group that commutes with `f` need not have a representative fixed by `σ`. For
`GL₂` over `ℚ`, the diagonal torus and the conjugation `σ` by `diag(2, 1)`, the endomorphism `f` is
the identity, but `weylGroupOfFixedPoints σ π` is trivial.

## Main definitions

* `BialgHom.weylGroupOfFixedPoints`: the automorphisms of `X` through which the rational points
  fixed by `σ` act on `D(X)`.
* `BialgHom.weylInvariantsOfFixedPoints`: the invariants of this group in `R[X ^ f]`.
* `BialgHom.weylGroupOfFixedPointsHom`: the action of this group on `X ^ f`.

## Main results

* `BialgHom.comp_comm_of_mem_weylGroupOfFixedPoints`: the elements of this group commute with `f`.
* `BialgHom.weylGroupOfFixedPoints_le_weylGroup`, `BialgHom.weylGroupOfFixedPoints_id`: this group
  is a subgroup of the Weyl group, and for `σ = 1` it is the Weyl group.
* `BialgHom.finite_weylGroupOfFixedPoints`: it is finite if the Weyl group is finite, for example if
  `G` is of finite type over a field.
* `BialgHom.exists_coe_eq_apply_and_coeff_eq_of_mem_weylInvariantsOfFixedPoints`: the support of an
  invariant is stable under this group, and the coefficients are constant on orbits.
* `BialgHom.mem_weylInvariantsOfFixedPoints_iff_domCongr`: the invariants in terms of the action on
  `X ^ f`.
* `BialgHom.weylInvariantsOfFixedPoints_eq_monoidAlgebraInvariants`: they are the invariants, in the
  sense of `TauCeti.CrossedCocycle.monoidAlgebraInvariants`, for the trivial cocycle.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv

namespace BialgHom

noncomputable section

variable {R H X : Type*} [CommGroup X]

section Semiring

variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable (σ : H →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R X) {f : X →* X}

/-- The **Weyl group of the fixed points** of an endomorphism `σ` of `G`, for a diagonalizable group
`D(X) → G`: the automorphisms of `X` through which the rational points of `G` fixed by `σ` act on
`D(X)`. For the maximal torus of a pinned split reductive group over a field and an automorphism `σ`
that preserves the pinning, this is the subgroup of the Weyl group fixed by `σ`, whose analogue for
root data is `RootPairing.fixedWeylGroup`; in characteristic zero this is
`TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.weylGroupOfFixedPoints_eq_map`. In general it can
be smaller than that subgroup. -/
def weylGroupOfFixedPoints : Subgroup (MulAut X) where
  carrier := {w | ∃ n : WithConv (H →ₐ[R] R), σ.mapDomain n = n ∧ π.ConjugatesBy n w.toMonoidHom}
  one_mem' := ⟨1, map_one _, conjugatesBy_one⟩
  mul_mem' := fun ⟨n, hn, h⟩ ⟨m, hm, h'⟩ ↦ ⟨m * n, by rw [map_mul, hm, hn], h'.mul h⟩
  inv_mem' := fun ⟨n, hn, h⟩ ↦ ⟨n⁻¹, by rw [map_inv, hn], h.inv⟩

variable {σ π}

/-- An automorphism of `X` is in the Weyl group of the fixed points of `σ` exactly when some
rational point fixed by `σ` acts on `D(X)` through it. -/
theorem mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy {w : MulAut X} :
    w ∈ weylGroupOfFixedPoints σ π ↔
      ∃ n : WithConv (H →ₐ[R] R), σ.mapDomain n = n ∧ π.ConjugatesBy n w.toMonoidHom :=
  Iff.rfl

/-- If `D(X)` is a closed subgroup and `σ` acts on it through `f`, then the elements of the Weyl
group of the fixed points of `σ` commute with `f`. -/
theorem comp_comm_of_mem_weylGroupOfFixedPoints [Nontrivial R] (hπ : Function.Surjective π)
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) {w : MulAut X}
    (hw : w ∈ weylGroupOfFixedPoints σ π) : (w : X →* X).comp f = f.comp (w : X →* X) := by
  obtain ⟨n, hn, h⟩ := mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy.mp hw
  exact h.comp_eq_comp_of_mapDomain hπ hσ (hn.symm ▸ h)

variable (σ π f) in
/-- The **invariants of the Weyl group of the fixed points** of `σ`: the elements of `R[X ^ f]` that
are fixed by `weylGroupOfFixedPoints σ π` as functions on `D(X)`. If `D(X)` is a closed subgroup,
`R` is nonzero and `σ` acts on `D(X)` through `f`, then this group acts on `X ^ f` and these are the
invariants of the action (`BialgHom.mem_weylInvariantsOfFixedPoints_iff_domCongr`). -/
def weylInvariantsOfFixedPoints : Subalgebra R (MonoidAlgebra R (fixedSubgroup f)) :=
  (FixedPoints.subalgebra R (MonoidAlgebra R X)
    ((weylGroupOfFixedPoints σ π).map (MonoidAlgebra.domCongrAut (R := R) (A := R)))).comap
      (MonoidAlgebra.mapDomainAlgHom R R (fixedSubgroup f).subtype)

/-- An element of `R[X ^ f]` is in `weylInvariantsOfFixedPoints σ π f` exactly when the Weyl group
of the fixed points of `σ` fixes it as a function on `D(X)`. -/
@[simp]
theorem mem_weylInvariantsOfFixedPoints_iff {q : MonoidAlgebra R (fixedSubgroup f)} :
    q ∈ weylInvariantsOfFixedPoints σ π f ↔ ∀ w ∈ weylGroupOfFixedPoints σ π,
      MonoidAlgebra.domCongr R R w (MonoidAlgebra.mapDomain Subtype.val q) =
        MonoidAlgebra.mapDomain Subtype.val q := by
  simp [weylInvariantsOfFixedPoints, FixedPoints.mem_subalgebra, Subgroup.smul_def]

/-- **The support of an invariant is stable.** If `x` is in the support of an element of
`weylInvariantsOfFixedPoints σ π f` and `w` is in the Weyl group of the fixed points of `σ`, then
`w x` is again fixed by `f`, and the coefficients at `x` and at `w x` are equal. -/
theorem exists_coe_eq_apply_and_coeff_eq_of_mem_weylInvariantsOfFixedPoints
    {q : MonoidAlgebra R (fixedSubgroup f)} (hq : q ∈ weylInvariantsOfFixedPoints σ π f)
    {w : MulAut X} (hw : w ∈ weylGroupOfFixedPoints σ π) {x : fixedSubgroup f}
    (hx : q.coeff x ≠ 0) : ∃ y : fixedSubgroup f, (y : X) = w x ∧ q.coeff y = q.coeff x := by
  have hc (z : fixedSubgroup f) : (MonoidAlgebra.mapDomain Subtype.val q).coeff (z : X) =
      q.coeff z := by
    rw [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  have h : (MonoidAlgebra.mapDomain Subtype.val q).coeff (w x) = q.coeff x := by
    rw [← mem_weylInvariantsOfFixedPoints_iff.mp hq w hw, ← hc x]
    simp
  -- The extension of `q` by zero vanishes outside `X ^ f`.
  obtain ⟨y, hy⟩ : w x ∈ Set.range (Subtype.val : fixedSubgroup f → X) := by
    by_contra hwx
    rw [MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range _ _ hwx] at h
    exact hx h.symm
  exact ⟨y, hy, by rw [← hc y, hy, h]⟩

/-- If `D(X)` is a closed subgroup and `σ` acts on it through `f`, then an element of `R[X ^ f]` is
in `weylInvariantsOfFixedPoints σ π f` exactly when it is fixed by the action of the Weyl group of
the fixed points of `σ` on `X ^ f`. -/
theorem mem_weylInvariantsOfFixedPoints_iff_domCongr [Nontrivial R] (hπ : Function.Surjective π)
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)
    {q : MonoidAlgebra R (fixedSubgroup f)} :
    q ∈ weylInvariantsOfFixedPoints σ π f ↔ ∀ (w : MulAut X) (hw : w ∈ weylGroupOfFixedPoints σ π),
      MonoidAlgebra.domCongr R R
        (fixedSubgroupCongr w (comp_comm_of_mem_weylGroupOfFixedPoints hπ hσ hw)) q = q := by
  rw [mem_weylInvariantsOfFixedPoints_iff]
  refine forall₂_congr fun w hw ↦ ?_
  rw [← (MonoidAlgebra.mapDomain_injective (R := R) Subtype.val_injective).eq_iff]
  simp only [MonoidAlgebra.domCongr_eq_mapDomainRingHom, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_mapDomain]
  exact Eq.congr_left (congrArg (MonoidAlgebra.mapDomain · q)
    (funext fun x ↦ (coe_fixedSubgroupCongr_apply w _ x).symm))

/-- **The action of the Weyl group of the fixed points on `X ^ f`**, for a closed subgroup `D(X)` on
which `σ` acts through `f`. The value at `w` is the restriction of `w` to `X ^ f`. -/
def weylGroupOfFixedPointsHom [Nontrivial R] (hπ : Function.Surjective π)
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) :
    weylGroupOfFixedPoints σ π →* MulAut (fixedSubgroup f) where
  toFun w := fixedSubgroupCongr w.val (comp_comm_of_mem_weylGroupOfFixedPoints hπ hσ w.property)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp]
theorem coe_weylGroupOfFixedPointsHom_apply [Nontrivial R] (hπ : Function.Surjective π)
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)
    (w : weylGroupOfFixedPoints σ π) (x : fixedSubgroup f) :
    (weylGroupOfFixedPointsHom hπ hσ w x : X) = w.val x :=
  coe_fixedSubgroupCongr_apply ..

@[simp]
theorem coe_weylGroupOfFixedPointsHom_symm_apply [Nontrivial R] (hπ : Function.Surjective π)
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π)
    (w : weylGroupOfFixedPoints σ π) (x : fixedSubgroup f) :
    ((weylGroupOfFixedPointsHom hπ hσ w).symm x : X) = w.val.symm x :=
  coe_fixedSubgroupCongr_symm_apply ..

/-- The invariants of the Weyl group of the fixed points are the invariants of the action
`weylGroupOfFixedPointsHom` twisted by the trivial cocycle. -/
theorem weylInvariantsOfFixedPoints_eq_monoidAlgebraInvariants [Nontrivial R]
    (hπ : Function.Surjective π) (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom R f).comp π) :
    weylInvariantsOfFixedPoints σ π f = (1 : CrossedCocycle
      ((weylGroupOfFixedPointsHom hπ hσ).dualAction Rˣ)).monoidAlgebraInvariants := by
  ext q
  rw [mem_weylInvariantsOfFixedPoints_iff_domCongr hπ hσ,
    CrossedCocycle.mem_monoidAlgebraInvariants_one_iff, Subtype.forall]
  -- `weylGroupOfFixedPointsHom` is by definition `fixedSubgroupCongr` at each element.
  rfl

end Semiring

section Ring

variable [CommRing R] [CommRing H] [HopfAlgebra R H] [ConnectedSpace (PrimeSpectrum R)]
variable (σ : H →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- For a closed subgroup `D(X)`, the Weyl group of the fixed points of `σ` is a subgroup of the
Weyl group. -/
theorem weylGroupOfFixedPoints_le_weylGroup :
    weylGroupOfFixedPoints σ π ≤ weylGroup π hπ := fun _ hw ↦
  have ⟨n, _, h⟩ := mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy.mp hw
  (mem_weylGroup_iff_exists_conjugatesBy π hπ).mpr ⟨n, h⟩

/-- For the identity endomorphism, the Weyl group of the fixed points is the Weyl group. -/
theorem weylGroupOfFixedPoints_id : weylGroupOfFixedPoints (.id R H) π = weylGroup π hπ :=
  Subgroup.ext fun w ↦ by
    simp [mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy, mem_weylGroup_iff_exists_conjugatesBy]

/-- If the Weyl group of a closed subgroup `D(X)` is finite, then so is the Weyl group of the fixed
points of `σ`. If `G` is of finite type over a field, then the Weyl group is finite by
`BialgHom.finite_weylGroup`. -/
theorem finite_weylGroupOfFixedPoints {π : H →ₐc[R] MonoidAlgebra R X}
    (hπ : Function.Surjective π) [Finite (weylGroup π hπ)] : Finite (weylGroupOfFixedPoints σ π) :=
  .of_injective _ (Subgroup.inclusion_injective (weylGroupOfFixedPoints_le_weylGroup σ π hπ))

end Ring

end

end BialgHom
