/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.TotallyDisconnected
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical

/-!
# Representing chains of fundamental classes of degree zero

Let `X` be a totally disconnected space and `B ⊆ X`. This file reads the facts of
`TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.TotallyDisconnected` for elements
of the algebra of normalized cubical chains representing a fundamental class of `H₀(X, B)`
relative to `B` (`TauCeti.IsFundamentalClassRel`), the form in which they are applied to the
finite discrete spaces of rigid Morse trajectories and to the one-point spaces met at the critical
points of index `0`.

Such a class is a fundamental class exactly when its representing chains give every point outside
`B` a unit coefficient, and these coefficients do not depend on the representing chain. So when
`B` has finite complement, fundamental classes of `H₀(X, B)` exist with any prescribed unit
coefficients; with integral coefficients these are any signs, an orientation of the finitely many
points outside `B`.

## Main results

* `TauCeti.IsRepresentingChain.zeroEquiv_apply_eq`: two chains representing the same class of
  `H₀(X, B)` have the same coefficient at every point outside `B`.
* `TauCeti.IsRepresentingChain.isFundamentalClassRel_iff`: a class of `H₀(X, B)` is a fundamental
  class relative to `B` exactly when a chain representing it gives every point outside `B` a unit
  coefficient.
* `TauCeti.IsRepresentingChain.isUnit_zeroEquiv_apply_of_isFundamentalClassRel`: a chain
  representing a fundamental class of `H₀(X, B)` gives every point outside `B` a unit coefficient.
* `TauCeti.IsRepresentingChain.isUnit_augment_of_isFundamentalClassRel`: on a space with at most
  one point, such a chain has unit augmentation as soon as some point lies outside `B`.
* `TauCeti.exists_isFundamentalClassRel_forall_isRepresentingChain_zeroEquiv_eq`: when `B` has
  finite complement, `H₀(X, B)` has a fundamental class whose representing chains have any
  prescribed unit coefficients outside `B`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 5.2.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

open NormalizedCubicalChain

namespace IsRepresentingChain

variable {k : Type u} [CommRing k] {X : TopCat.{u}} {B : Set X}
  {μ : ((TopPair.ofSubset B).cubicalChainComplex k).homology 0}
  {a : normalizedCubicalChainAlgebra X k}

/-- **Representing chains of degree `0` agree off the boundary.** Let `X` be a totally
disconnected space and `B ⊆ X`. Two chains representing the same class of `H₀(X, B; k)` have the
same coefficient at every point `r ∉ B`. -/
theorem zeroEquiv_apply_eq [TotallyDisconnectedSpace X] (ha : IsRepresentingChain a μ)
    {b : normalizedCubicalChainAlgebra X k} (hb : IsRepresentingChain b μ) {r : X} (hr : r ∉ B) :
    zeroEquiv X k (a 0) r = zeroEquiv X k (b 0) r := by
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff _ μ).1 ha
  obtain ⟨d, rfl, hd⟩ := (isRepresentingChain_iff _ μ).1 hb
  simp only [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative hr hc hd

/-- **Fundamental chains of degree `0` are the chains with unit coefficients off the boundary.**
Let `X` be a totally disconnected space and `B ⊆ X`. If `a` represents a class `μ` of
`H₀(X, B; k)`, then `μ` is a fundamental class relative to `B` exactly when the `0`-dimensional
part of `a` gives every point `r ∉ B` a unit coefficient. -/
theorem isFundamentalClassRel_iff [TotallyDisconnectedSpace X] (ha : IsRepresentingChain a μ) :
    IsFundamentalClassRel μ ↔ ∀ r ∉ B, IsUnit (zeroEquiv X k (a 0) r) := by
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff _ μ).1 ha
  simp only [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  rw [TauCeti.isFundamentalClassRel_iff]
  exact forall₂_congr fun r hr ↦
    TopPair.span_singularHomologyMap_eq_top_iff_isUnit_zeroEquiv_apply hr hc

/-- **A fundamental chain of degree `0` gives every point outside the boundary a unit
coefficient.** Let `X` be a totally disconnected space and `B ⊆ X`. If `a` represents a
fundamental class of `H₀(X, B; k)` relative to `B`, then its `0`-dimensional part gives every point
`r ∉ B` a unit coefficient. -/
theorem isUnit_zeroEquiv_apply_of_isFundamentalClassRel [TotallyDisconnectedSpace X]
    (ha : IsRepresentingChain a μ) (hμ : IsFundamentalClassRel μ) {r : X} (hr : r ∉ B) :
    IsUnit (zeroEquiv X k (a 0) r) :=
  ha.isFundamentalClassRel_iff.1 hμ r hr

/-- **A fundamental chain of a point has unit augmentation.** Let `X` be a space with at most one
point and `B ⊆ X` a subset missing some point `r`, so that `B` is empty and `X = {r}`. If `a`
represents a fundamental class of `H₀(X, B; k)` relative to `B`, then its `0`-dimensional part has
unit augmentation. -/
theorem isUnit_augment_of_isFundamentalClassRel [Subsingleton X]
    (ha : IsRepresentingChain a μ) (hμ : IsFundamentalClassRel μ) {r : X} (hr : r ∉ B) :
    IsUnit (augment X k (a 0)) := by
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff _ μ).1 ha
  rw [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact TopPair.isUnit_augment_of_span_singularHomologyMap_eq_top hr hc
    ((TauCeti.isFundamentalClassRel_iff μ).1 hμ r hr)

end IsRepresentingChain

variable {k : Type u} [CommRing k] {X : TopCat.{u}} {B : Set X}

/-- **Fundamental classes of degree `0` with prescribed coefficients.** Let `X` be a totally
disconnected space and `B ⊆ X` a subset with finite complement, such as the empty boundary of a
finite discrete space, and let `u r` be a unit of `k` at every point. Then `H₀(X, B; k)` has a
fundamental class relative to `B` whose representing chains give every point `r ∉ B` the
coefficient `u r`: the class of the chain `∑_{r ∉ B} u r • r`. With integral coefficients the
units are signs, and the class is that of an orientation of the points outside `B`.

The degree is any `n` equal to `0`, so that the statement applies to the classes of degree
`(ind x - ind y).toNat` of the rigid moduli spaces of a chain system. -/
theorem exists_isFundamentalClassRel_forall_isRepresentingChain_zeroEquiv_eq
    [TotallyDisconnectedSpace X] (hB : Bᶜ.Finite) (u : X → kˣ) {n : ℕ} (hn : n = 0) :
    ∃ μ : ((TopPair.ofSubset B).cubicalChainComplex k).homology n, IsFundamentalClassRel μ ∧
      ∀ a : normalizedCubicalChainAlgebra X k, IsRepresentingChain a μ →
        ∀ r ∉ B, zeroEquiv X k (a 0) r = u r := by
  classical
  subst hn
  -- The chain `∑_{r ∉ B} u r • r`, as a finitely supported function.
  let f : X →₀ k := Finsupp.ofSupportFinite (fun r ↦ if r ∈ B then 0 else (u r : k))
    (hB.subset fun r hr hrB ↦ Function.mem_support.1 hr (by simp [hrB]))
  obtain ⟨μ, hμ⟩ := TopPair.exists_isCubicalRepresentative_of_dim_zero
    (P := TopPair.ofSubset B) ((zeroEquiv X k).symm f)
  have hc : IsRepresentingChain (cubicalChainLof X k 0 ((zeroEquiv X k).symm f)) μ :=
    (isRepresentingChain_iff _ μ).2 ⟨_, rfl, hμ⟩
  have hcoeff (r : X) (hr : r ∉ B) :
      zeroEquiv X k (cubicalChainLof X k 0 ((zeroEquiv X k).symm f) 0) r = u r := by
    simp [cubicalChainLof, DirectSum.lof_eq_of, f, Finsupp.ofSupportFinite_coe, hr]
  refine ⟨μ, hc.isFundamentalClassRel_iff.2 fun r hr ↦ hcoeff r hr ▸ (u r).isUnit,
    fun a ha r hr ↦ (ha.zeroEquiv_apply_eq hc hr).trans (hcoeff r hr)⟩

end TauCeti
