/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.TotallyDisconnected
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical

/-!
# Relative classes of degree zero at a point of a totally disconnected space

Let `r` be a point of a totally disconnected space `X`, such as a discrete one. A normalized
`0`-chain of `X` is a formal combination of points
(`TauCeti.NormalizedCubicalChain.zeroEquiv`), and `X` has no normalized chains of positive
dimension (`TauCeti.NormalizedCubicalChain.instSubsingletonSuccOfTotallyDisconnectedSpace`), so a
relative `0`-chain of the pair `(X, X ∖ {r})` bounds only when it is a chain of `X ∖ {r}`, and its
coefficient at `r` is then zero. The point `r` represents a multiple `s • μ` of any generator `μ`
of `H₀(X, X ∖ {r})`. Two `0`-chains representing the same class have the same coefficient at
`r` (`TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative`), so if a `0`-chain `a` represents
`μ`, comparing the coefficients at `r` of the point and of `s • a` gives `s * a(r) = 1`: the
coefficient of the chain at `r` is a unit
(`TopPair.isUnit_zeroEquiv_apply_of_span_eq_top`). The same holds for the local homology
`H₀(X, X ∖ {r})` in singular homology, the form in which fundamental classes relative to the
boundary are defined, through the relative comparison of cubical and simplicial singular homology
(`TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top`). In particular, a chain
of the algebra of normalized cubical chains representing a fundamental class of degree zero
relative to `A` gives every point outside `A` a unit coefficient
(`TauCeti.IsRepresentingChain.isUnit_zeroEquiv_apply_of_isFundamentalClassRel`).

For the compactified spaces of Morse trajectories between critical points whose indices differ by
one, which are finite and discrete, this says that a chain representing the fundamental class
gives every trajectory a unit coefficient, the coefficient `1` modulo two.

## Main results

* `TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative`: two `0`-chains representing the same
  class of the relative cubical homology `H₀(X, X ∖ {r})` have the same coefficient at `r`.
* `TopPair.isUnit_zeroEquiv_apply_of_span_eq_top`: a `0`-chain representing a generator of the
  relative cubical homology `H₀(X, X ∖ {r})` has a unit coefficient at `r`.
* `TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top`: a `0`-chain representing a
  class of `H₀(X, A)` whose image generates the local singular homology `H₀(X, X ∖ {r})` at a point
  `r ∉ A` has a unit coefficient at `r`.
* `TauCeti.IsRepresentingChain.isUnit_zeroEquiv_apply_of_isFundamentalClassRel`: a chain
  representing a fundamental class of degree zero relative to `A` has a unit coefficient at every
  point outside `A`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 5.2.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti NormalizedCubicalChain

universe u

namespace TopPair

variable {k : Type u} {X : TopCat.{u}} [TotallyDisconnectedSpace X]

section Ring

variable [Ring k]

/-- **Representatives of a class of `H₀(X, X ∖ {r})` agree at `r`.** Let `r` be a point of a
totally disconnected space `X`. Two `0`-chains of `X` representing the same class of the relative
cubical homology `H₀(X, X ∖ {r})` have the same coefficient at `r`: their difference is a relative
boundary, and `X` has no normalized `1`-chains, so it is a chain of `X ∖ {r}`. -/
theorem zeroEquiv_apply_eq_of_isCubicalRepresentative {r : X} {a b : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset ({r}ᶜ : Set X)).cubicalChainComplex k).homology 0}
    (ha : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k a μ)
    (hb : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k b μ) :
    zeroEquiv X k a r = zeroEquiv X k b r := by
  obtain ⟨c, e, he⟩ := ((ha.sub hb).eq_zero_iff).1 (sub_self μ)
  -- The space has no normalized `1`-chains, so `a - b` is a chain of `X ∖ {r}`, whose
  -- coefficient at `r` vanishes.
  obtain rfl : c = 0 :=
    (normalizedCubicalChainComplexXEquiv (R := k) X 1).injective (Subsingleton.elim _ _)
  rw [map_zero, sub_zero] at he
  have he' : NormalizedCubicalChain.map k (ContinuousMap.subtypeVal ({r}ᶜ : Set X)) 0 e =
      a - b :=
    (normalizedCubicalChainComplex_map_f_apply _ _ _).symm.trans he
  have h := DFunLike.congr_fun (zeroEquiv_map k (ContinuousMap.subtypeVal ({r}ᶜ : Set X)) e) r
  rw [he', Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ ↦ y.property hy] at h
  simpa [sub_eq_zero] using h

end Ring

variable [CommRing k]

/-- **A generator of `H₀(X, X ∖ {r})` has a unit coefficient at `r`.** Let `r` be a point of a
totally disconnected space `X`. If a `0`-chain `a` of `X` represents a class generating the
relative cubical homology `H₀(X, X ∖ {r})`, then the coefficient of `a` at `r` is a unit. -/
theorem isUnit_zeroEquiv_apply_of_span_eq_top {r : X} {a : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset ({r}ᶜ : Set X)).cubicalChainComplex k).homology 0}
    (ha : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k a μ) (hμ : k ∙ μ = ⊤) :
    IsUnit (zeroEquiv X k a r) := by
  -- The point `r` represents a multiple `s • μ` of `μ`, which `s • a` also represents.
  obtain ⟨ν, hν⟩ := exists_isCubicalRepresentative_of_dim_zero (P := ofSubset ({r}ᶜ : Set X))
    (ofCube X k (SingularCube.point r))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hμ ▸ Submodule.mem_top : ν ∈ k ∙ μ)
  have h := zeroEquiv_apply_eq_of_isCubicalRepresentative hν (hs ▸ ha.smul s)
  have hsa : zeroEquiv X k (s • a) r = s * zeroEquiv X k a r :=
    (DFunLike.congr_fun ((zeroEquiv X k).map_smul s a) r).trans (smul_eq_mul _ _)
  rw [zeroEquiv_ofCube_point, Finsupp.single_eq_same] at h
  exact IsUnit.of_mul_eq_one_right s (h.trans hsa).symm

/-- **A chain representing a local generator at `r` has a unit coefficient at `r`.** Let `r` be a
point of a totally disconnected space `X`, outside a subset `A`. If a `0`-chain `a` of `X`
represents a class of `H₀(X, A)` whose image generates the local singular homology
`H₀(X, X ∖ {r})`, then the coefficient of `a` at `r` is a unit. -/
theorem isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top {A : Set X} {r : X} (hr : r ∉ A)
    {a : NormalizedCubicalChain X k 0} {μ : ((ofSubset A).cubicalChainComplex k).homology 0}
    (ha : (ofSubset A).IsCubicalRepresentative k a μ)
    (hμ : (k ∙ ((ofSubset A).singularHomologyMap (ofSubsetMap (𝟙 X)
      (Set.subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) 0).hom
        ((singularCubicalHomologyIso k (ofSubset A) 0).inv.hom μ)) = ⊤) :
    IsUnit (zeroEquiv X k a r) := by
  -- Read the local class in relative cubical homology, where `a` still represents it.
  have hmap := ha.map (ofSubsetMap (𝟙 X) (Set.subset_compl_singleton_iff.2 hr))
  -- The map of ambient spaces is the identity, so the pushed-forward chain is `a` itself.
  have hid : NormalizedCubicalChain.map k
      (Hom.fst (ofSubsetMap (𝟙 X) (Set.subset_compl_singleton_iff.2 hr))).hom 0 a = a := by
    rw [ofSubsetMap_fst (B := A) (𝟙 X) (Set.subset_compl_singleton_iff.2 hr)]
    exact LinearMap.congr_fun (map_id k 0) a
  refine isUnit_zeroEquiv_apply_of_span_eq_top (hid ▸ hmap) ?_
  rw [← ModuleCat.comp_apply, ← singularCubicalHomologyIso_inv_naturality,
    ModuleCat.comp_apply] at hμ
  -- The comparison isomorphism carries generators to generators.
  rw [← Submodule.map_eq_top_iff (e := (singularCubicalHomologyIso k _ 0).toLinearEquiv.symm)]
  simpa [Submodule.map_span] using hμ

end TopPair

namespace TauCeti

variable {k : Type u} [CommRing k] {X : TopCat.{u}} [TotallyDisconnectedSpace X]

/-- **A fundamental class of degree zero has unit coefficients.** Let `A` be a subset of a
totally disconnected space `X`. If a chain `a` of the algebra of normalized cubical chains of `X`
represents a fundamental class of degree `n = 0` relative to `A`, then its `0`-dimensional part
has a unit coefficient at every point `r ∉ A`. The degree is a separate hypothesis so that the
class may live in a degree that is only provably zero. -/
theorem IsRepresentingChain.isUnit_zeroEquiv_apply_of_isFundamentalClassRel {A : Set X} {n : ℕ}
    (hn : n = 0) {μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology n}
    (hμ : IsFundamentalClassRel μ) {a : normalizedCubicalChainAlgebra X k}
    (ha : IsRepresentingChain a μ) {r : X} (hr : r ∉ A) :
    IsUnit (zeroEquiv X k (a 0) r) := by
  subst hn
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff a μ).1 ha
  rw [DirectSum.lof_apply]
  exact TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top hr hc
    ((isFundamentalClassRel_iff μ).1 hμ r hr)

end TauCeti
