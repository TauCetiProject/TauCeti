/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.TotallyDisconnected

/-!
# Relative classes of degree zero at a point of a totally disconnected space

Let `r` be a point of a totally disconnected space `X`, such as a discrete one. A normalized
`0`-chain of `X` is a formal combination of points
(`TauCeti.NormalizedCubicalChain.zeroEquiv`), and `X` has no normalized chains of positive
dimension (`TauCeti.NormalizedCubicalChain.instSubsingletonSuccOfTotallyDisconnectedSpace`), so a
relative `0`-chain of the pair `(X, X ∖ {r})` bounds only when it is a chain of `X ∖ {r}`, and its
coefficient at `r` is then zero. The point `r` represents a multiple `s • μ` of any generator `μ`
of `H₀(X, X ∖ {r})`, so if a `0`-chain represents `μ`, comparing coefficients at `r` gives
`s * a(r) = 1`: the coefficient of the chain at `r` is a unit
(`TopPair.isUnit_zeroEquiv_apply_of_span_eq_top`). The same holds for the local homology
`H₀(X, X ∖ {r})` in singular homology, the form in which fundamental classes relative to the
boundary are defined, through the relative comparison of cubical and simplicial singular homology
(`TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top`).

For the compactified spaces of Morse trajectories between critical points whose indices differ by
one, which are finite and discrete, this says that a chain representing the fundamental class
gives every trajectory a unit coefficient, the coefficient `1` modulo two.

## Main results

* `TopPair.isUnit_zeroEquiv_apply_of_span_eq_top`: a `0`-chain representing a generator of the
  relative cubical homology `H₀(X, X ∖ {r})` has a unit coefficient at `r`.
* `TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top`: a `0`-chain representing a
  class of `H₀(X, A)` whose image generates the local singular homology `H₀(X, X ∖ {r})` at a point
  `r ∉ A` has a unit coefficient at `r`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 5.2.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti NormalizedCubicalChain

universe u

namespace TopPair

variable {k : Type u} [CommRing k] {X : TopCat.{u}} [TotallyDisconnectedSpace X]

/-- A `0`-chain pushed forward along a map missing a point `r` has coefficient zero at `r`. -/
private theorem zeroEquiv_map_apply_eq_zero {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) {r : Z} (hr : ∀ y, g y ≠ r) (e : NormalizedCubicalChain Y k 0) :
    zeroEquiv Z k (NormalizedCubicalChain.map k g 0 e) r = 0 := by
  induction e using NormalizedCubicalChain.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul s a ha => simp [ha]
  | ofCube c =>
    rw [map_ofCube, SingularCube.eq_point c, SingularCube.comp_point, zeroEquiv_ofCube_point,
      Finsupp.single_eq_of_ne' (hr _)]

/-- **A generator of `H₀(X, X ∖ {r})` has a unit coefficient at `r`.** Let `r` be a point of a
totally disconnected space `X`. If a `0`-chain `a` of `X` represents a class generating the
relative cubical homology `H₀(X, X ∖ {r})`, then the coefficient of `a` at `r` is a unit. -/
theorem isUnit_zeroEquiv_apply_of_span_eq_top {r : X} {a : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset ({r}ᶜ : Set X)).cubicalChainComplex k).homology 0}
    (ha : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k a μ) (hμ : k ∙ μ = ⊤) :
    IsUnit (zeroEquiv X k a r) := by
  -- The point `r` represents a multiple `s • μ` of `μ`, so `r - s • a` is a relative boundary.
  obtain ⟨ν, hν⟩ := exists_isCubicalRepresentative_of_dim_zero (P := ofSubset ({r}ᶜ : Set X))
    (ofCube X k (SingularCube.point r))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hμ ▸ Submodule.mem_top : ν ∈ k ∙ μ)
  obtain ⟨b, e, he⟩ := ((hν.sub (ha.smul s)).eq_zero_iff).1 (by rw [hs, sub_self])
  -- The space has no normalized `1`-chains, so `r - s • a` is a chain of `X ∖ {r}`, whose
  -- coefficient at `r` vanishes.
  obtain rfl : b = 0 :=
    (normalizedCubicalChainComplexXEquiv (R := k) X 1).injective (Subsingleton.elim _ _)
  rw [map_zero, sub_zero] at he
  have he' : NormalizedCubicalChain.map k (ContinuousMap.subtypeVal ({r}ᶜ : Set X)) 0 e =
      ofCube X k (SingularCube.point r) - s • a :=
    (normalizedCubicalChainComplex_map_f_apply _ _ _).symm.trans he
  have h := zeroEquiv_map_apply_eq_zero (ContinuousMap.subtypeVal ({r}ᶜ : Set X))
    (fun y ↦ y.property) e
  rw [he', map_sub, map_smul, zeroEquiv_ofCube_point, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, sub_eq_zero] at h
  exact IsUnit.of_mul_eq_one_right s h.symm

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
      (Hom.fst (ofSubsetMap (𝟙 X) (Set.subset_compl_singleton_iff.2 hr))).hom 0 a = a :=
    (congrArg (fun g ↦ NormalizedCubicalChain.map k g 0 a)
      ((congrArg TopCat.Hom.hom (ofSubsetMap_fst (B := A) (𝟙 X)
        (Set.subset_compl_singleton_iff.2 hr))).trans TopCat.hom_id)).trans
      (LinearMap.congr_fun (NormalizedCubicalChain.map_id (X := X) k 0) a)
  refine isUnit_zeroEquiv_apply_of_span_eq_top (hid ▸ hmap) ?_
  rw [← ModuleCat.comp_apply, ← singularCubicalHomologyIso_inv_naturality,
    ModuleCat.comp_apply] at hμ
  -- The comparison isomorphism carries generators to generators.
  refine Submodule.eq_top_iff'.2 fun z ↦ Submodule.mem_span_singleton.2 ?_
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1
    (hμ ▸ Submodule.mem_top : (singularCubicalHomologyIso k _ 0).inv.hom z ∈ _)
  refine ⟨s, (singularCubicalHomologyIso k _ 0).toLinearEquiv.symm.injective ?_⟩
  rw [map_smul]
  exact hs

end TopPair
