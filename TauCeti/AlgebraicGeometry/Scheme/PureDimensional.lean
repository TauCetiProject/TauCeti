/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.Topology.PureDimension
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.Topology.Sober

/-!
# Points and local rings of pure-dimensional schemes over a field

Let `X` be a scheme locally of finite type over a field `k` and pure of dimension `d`: every
irreducible component of `X` has dimension `d`. Since the closure of a point `x` has dimension
`trdeg_k κ(x)`, the transcendence degrees of the residue fields of `X` are at most `d`, and they
reach `d` exactly at the generic points of the irreducible components. A point `η` with
`trdeg_k κ(η) ≥ d` therefore has no proper generization.

Read in a local ring `𝒪_{X,x}`, whose primes are the generizations of `x`, this says that a prime
`P` of `𝒪_{X,x}` whose residue field has transcendence degree at least `d` over `k` is a minimal
prime. At a closed point `x`, whose closure is a point, `dim_x X = dim 𝒪_{X,x} + dim {x}⁻` gives
`dim 𝒪_{X,x} = d`.

These are the two dimension inputs to the proof that a reduced scheme of pure dimension `d` over a
field of characteristic zero whose differentials have a locally free quotient of rank `d` is
smooth: at a closed point, the local algebra argument shows the quotient is an isomorphism when
every prime with residue field of transcendence degree at least `d` is minimal, and the local ring
is then regular as soon as its dimension is at least `d`.

## Main results

All in the namespace `TauCeti.AlgebraicGeometry`:

* `isPureDimensional_opens_iff_of_dense`: pure dimension can be tested on a dense open.
* `trdeg_residueField_le_of_isPureDimensional`: `trdeg_k κ(x) ≤ d` at every point.
* `mem_genericPoints_iff_trdeg_residueField_eq`: the generic points of the irreducible components
  are the points with `trdeg_k κ(x) = d`.
* `mem_minimalPrimes_stalk_of_le_trdeg`: a prime of `𝒪_{X,x}` whose residue field has
  transcendence degree at least `d` over `k` is a minimal prime.
* `isPureDimensional_vanishingIdeal_closure_singleton`: the reduced closure of a point of
  codimension `p` is pure of dimension `d - p`.
* `ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed`: at a closed point `x`,
  `dim 𝒪_{X,x} = d`.

## References

* HodgeConjecture, Lemmas/AlgebraicGeometry/Cycle/Component/SmoothClosedLift.lean, by the
  Formal Conjectures authors, for the dimension of the reduced closure.

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 2, proof of Proposition 2.3
  (the dimension count at a minimal prime over the annihilator of the differentials).
* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0) (dimension of finite type
  algebras over a field).
-/

public section

open CategoryTheory AlgebraicGeometry Topology IsLocalRing

namespace TauCeti.AlgebraicGeometry

universe u

/-- A scheme locally of finite type over a field is pure of dimension `d` exactly when a dense open
subscheme is. -/
theorem isPureDimensional_opens_iff_of_dense {k : Type u} [Field k] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of k)) [LocallyOfFiniteType g] (U : X.Opens) (hU : Dense (U : Set X)) {d : ℕ} :
    IsPureDimensional d U ↔ IsPureDimensional d X := by
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have hdim (Z) (hZ : Z ∈ irreducibleComponents X) (V : Set X) (hV : IsOpen V)
      (hne : (Z ∩ V).Nonempty) : topologicalKrullDim ↥(Z ∩ V) = topologicalKrullDim Z :=
    topologicalKrullDim_inter_eq_of_locallyOfFiniteType g hZ.1
      (isClosed_of_mem_irreducibleComponents Z hZ) hV hne
  refine isPureDimensional_iff_of_isOpenEmbedding hdim U.ι.isOpenEmbedding fun Z hZ ↦ ?_
  -- As `X` is locally Noetherian, the dense open `U` meets every irreducible component `Z`.
  rw [Scheme.Opens.range_ι, Set.inter_comm, ← closure_nonempty_iff,
    U.closure_inter_eq_of_dense hU hZ]
  exact hZ.1.nonempty

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ}

/-- On a scheme locally of finite type over `k` and pure of dimension `d`, the residue field at the
generic point of an irreducible component has transcendence degree `d` over `k`. -/
private theorem trdeg_residueField_eq_of_mem_genericPoints (h : IsPureDimensional d X) {x : X}
    (hx : x ∈ genericPoints X) : Algebra.trdeg k (X.residueField x) = d := by
  have hdim := topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField k x
  rw [isPureDimensional_iff.mp h _ hx] at hdim
  have hd : d = (Algebra.trdeg k (X.residueField x)).toNat := by exact_mod_cast hdim
  rw [hd, Cardinal.cast_toNat_of_lt_aleph0 (trdeg_residueField_lt_aleph0 k x)]

include k in
/-- Every point `x` has a generization `ξ ⤳ x` that is the generic point of an irreducible
component, and the closure of `ξ` has dimension `d`. -/
private theorem exists_le_mem_genericPoints (h : IsPureDimensional d X) (x : X) :
    ∃ ξ ∈ genericPoints X, x ≤ ξ ∧ Order.height ξ = d := by
  obtain ⟨ξ, -, hξx, hmax⟩ := isClosed_univ.exists_maximal_specializes (Set.mem_univ x)
  have hξ : ξ ∈ genericPoints X :=
    TauCeti.mem_genericPoints_iff.mpr fun y hy ↦ hmax y (Set.mem_univ y) hy
  refine ⟨ξ, hξ, hξx, ?_⟩
  rw [height_eq_toNat_trdeg_residueField k, trdeg_residueField_eq_of_mem_genericPoints k h hξ,
    Cardinal.toNat_natCast]

/-- **Transcendence degrees of residue fields on a pure-dimensional scheme.** On a scheme locally
of finite type over a field `k` and pure of dimension `d`, every residue field has transcendence
degree at most `d` over `k`. -/
theorem trdeg_residueField_le_of_isPureDimensional (h : IsPureDimensional d X) (x : X) :
    Algebra.trdeg k (X.residueField x) ≤ d := by
  obtain ⟨ξ, -, hxξ, hξ⟩ := exists_le_mem_genericPoints k h x
  have hle := Order.height_mono hxξ
  rw [hξ, height_eq_toNat_trdeg_residueField k] at hle
  rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_residueField_lt_aleph0 k x)]
  exact_mod_cast hle

/-- **Generic points of a pure-dimensional scheme.** On a scheme locally of finite type over a
field `k` and pure of dimension `d`, a point is the generic point of an irreducible component if
and only if its residue field has transcendence degree `d` over `k`. -/
theorem mem_genericPoints_iff_trdeg_residueField_eq (h : IsPureDimensional d X) (x : X) :
    x ∈ genericPoints X ↔ Algebra.trdeg k (X.residueField x) = d := by
  refine ⟨trdeg_residueField_eq_of_mem_genericPoints k h, fun hx ↦ ?_⟩
  obtain ⟨ξ, hξ, hxξ, hξd⟩ := exists_le_mem_genericPoints k h x
  have hxd : Order.height x = d := by
    rw [height_eq_toNat_trdeg_residueField k, hx, Cardinal.toNat_natCast]
  -- A proper generization `ξ` of `x` would have larger height, but both heights are `d`.
  have hξx : ξ ≤ x := by
    by_contra hξx
    have hlt := Order.height_strictMono (lt_of_le_not_ge hxξ hξx)
      (hxd.trans_lt (ENat.natCast_lt_top d))
    rw [hxd, hξd] at hlt
    exact lt_irrefl _ hlt
  rwa [(Specializes.antisymm hξx hxξ).eq]

/-- **Minimal primes of a local ring of a pure-dimensional scheme.** Let `X` be a scheme locally of
finite type over a field `k` and pure of dimension `d`, and let `x ∈ X`. A prime `P` of the local
ring `𝒪_{X,x}` whose residue field has transcendence degree at least `d` over `k` is a minimal
prime of `𝒪_{X,x}`. -/
theorem mem_minimalPrimes_stalk_of_le_trdeg (h : IsPureDimensional d X) (x : X)
    (P : Ideal (X.presheaf.stalk x)) [P.IsPrime]
    (hP : (d : Cardinal) ≤ Algebra.trdeg k P.ResidueField) :
    P ∈ minimalPrimes (X.presheaf.stalk x) := by
  -- `P` is the prime of a generization `η` of `x`, of codimension the height of `P`.
  obtain ⟨η, hcoh, hηx, rfl⟩ :=
    Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq P
  have hη : η ∈ genericPoints X :=
    (mem_genericPoints_iff_trdeg_residueField_eq k h η).mpr <|
      (trdeg_residueField_le_of_isPureDimensional k h η).antisymm
        (hP.trans (Scheme.residueFieldAlgEquivOfSpecializes k hηx).trdeg_eq.le)
  rw [← Ideal.height_eq_zero_iff, ← hcoh, Order.coheight_eq_zero]
  exact fun y hy ↦ (TauCeti.mem_genericPoints_iff.mp hη y hy).le

include k in
/-- On a scheme locally of finite type over a field and pure of dimension `d`, the codimension
of any point plus the transcendence degree of its residue field equals `d`. -/
theorem coheight_add_trdeg_eq_of_isPureDimensional (h : IsPureDimensional d X) (x : X) :
    Order.coheight x + (Algebra.trdeg k (X.residueField x)).toNat = d := by
  have hdim := topologicalKrullDimAt_eq_ringKrullDim_stalk_add_toNat_trdeg_residueField k x
  rw [topologicalKrullDimAt_eq_of_isPureDimensional k h x, ringKrullDim_stalk_eq_coheight] at hdim
  exact_mod_cast hdim.symm

open Scheme.IdealSheafData in
/-- In a scheme pure of dimension `d` and locally of finite type over a field, the reduced
closure of a point of codimension `p` is pure of dimension `d - p`. -/
theorem isPureDimensional_vanishingIdeal_closure_singleton
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {d p : ℕ}
    (hd : IsPureDimensional d X) (ξ : X) (hp : Order.coheight ξ = p) :
    p ≤ d ∧ IsPureDimensional (d - p)
      (vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).subscheme := by
  have h := coheight_add_trdeg_eq_of_isPureDimensional k hd ξ
  rw [hp] at h
  have hdim : p + (Algebra.trdeg k (X.residueField ξ)).toNat = d := by exact_mod_cast h
  let I := vanishingIdeal (X := X) ⟨closure {ξ}, isClosed_closure⟩
  refine ⟨by omega, ?_⟩
  rw [isPureDimensional_iff_topologicalKrullDim_eq, I.topologicalKrullDim_subscheme,
    coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
    ← height_eq_topologicalKrullDim_closure_singleton, height_eq_toNat_trdeg_residueField k]
  rw [show (Algebra.trdeg k (X.residueField ξ)).toNat = d - p by omega]
  norm_cast

include k in
/-- **Local rings at closed points of a pure-dimensional scheme.** On a scheme locally of finite
type over a field and pure of dimension `d`, the local ring at a closed point has dimension `d`. -/
theorem ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed (h : IsPureDimensional d X)
    {x : X} (hx : IsClosed {x}) : ringKrullDim (X.presheaf.stalk x) = d := by
  -- A closed point has no proper specialization, so its closure has dimension zero.
  have hmin : IsMin x := fun y (hy : x ⤳ y) ↦ (Set.mem_singleton_iff.mp (hy.mem_closed hx rfl)).ge
  have hdim := topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure k x
  rw [topologicalKrullDimAt_eq_of_isPureDimensional k h x,
    ← height_eq_topologicalKrullDim_closure_singleton, Order.height_eq_zero.mpr hmin] at hdim
  simpa using hdim.symm

end TauCeti.AlgebraicGeometry
