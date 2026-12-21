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
relative `0`-chain of a pair `(X, A)` bounds only when it is a chain of `A`, and its coefficients
off `A` are then zero. So two `0`-chains representing the same class of `H₀(X, A)` have the same
coefficient at every point outside `A`
(`TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative`). Conversely, a `0`-chain with the same
coefficients off `A` as a representative of a class represents it too
(`TopPair.IsCubicalRepresentative.of_forall_zeroEquiv_apply_eq`).

At a single point this identifies the generators of `H₀(X, X ∖ {r})`: a `0`-chain `a` represents
a generator exactly when its coefficient `a(r)` is a unit
(`TopPair.span_eq_top_iff_isUnit_zeroEquiv_apply`). The point `r` represents a multiple `s • μ` of
a generator `μ` represented by `a`, and comparing the coefficients at `r` of the point and of
`s • a` gives `s * a(r) = 1`. Conversely, when `a(r)` is a unit, every class is represented by a
chain `b`, and `b` differs from `b(r) a(r)⁻¹ • a` by a chain of `X ∖ {r}`. The same holds for the
local homology `H₀(X, X ∖ {r})` in singular homology, the form in which fundamental classes
relative to the boundary are defined, through the relative comparison of cubical and simplicial
singular homology (`TopPair.span_singularHomologyMap_eq_top_iff_isUnit_zeroEquiv_apply`). On a
space with at most one point a `0`-chain is that coefficient times the point, so its augmentation
is then a unit (`TopPair.isUnit_augment_of_span_singularHomologyMap_eq_top`).

For the compactified spaces of Morse trajectories between critical points whose indices differ by
one, which are finite and discrete, this says that the chains representing a fundamental class are
those giving every trajectory a unit coefficient, the coefficient `1` modulo two and a sign over
`ℤ`.

## Main results

* `TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative`: two `0`-chains representing the same
  class of the relative cubical homology `H₀(X, A)` have the same coefficient at every point
  outside `A`.
* `TopPair.IsCubicalRepresentative.of_forall_zeroEquiv_apply_eq`: conversely, a `0`-chain with the
  same coefficients off `A` as a representative represents the same class.
* `TopPair.span_eq_top_iff_isUnit_zeroEquiv_apply`: a `0`-chain represents a generator of the
  relative cubical homology `H₀(X, X ∖ {r})` exactly when its coefficient at `r` is a unit.
* `TopPair.span_singularHomologyMap_eq_top_iff_isUnit_zeroEquiv_apply`: a `0`-chain represents a
  class of `H₀(X, A)` whose image generates the local singular homology `H₀(X, X ∖ {r})` at a
  point `r ∉ A` exactly when its coefficient at `r` is a unit.
* `TopPair.isUnit_augment_of_span_singularHomologyMap_eq_top`: on a space with at most one point,
  such a chain has unit augmentation.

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

/-- **Representatives of a class of `H₀(X, A)` agree off `A`.** Let `r` be a point of a totally
disconnected space `X` outside a subset `A`. Two `0`-chains of `X` representing the same class of
the relative cubical homology `H₀(X, A)` have the same coefficient at `r`: their difference is a
relative boundary, and `X` has no normalized `1`-chains, so it is a chain of `A`. -/
theorem zeroEquiv_apply_eq_of_isCubicalRepresentative {A : Set X} {r : X} (hr : r ∉ A)
    {a b : NormalizedCubicalChain X k 0} {μ : ((ofSubset A).cubicalChainComplex k).homology 0}
    (ha : (ofSubset A).IsCubicalRepresentative k a μ)
    (hb : (ofSubset A).IsCubicalRepresentative k b μ) :
    zeroEquiv X k a r = zeroEquiv X k b r := by
  obtain ⟨c, e, he⟩ := ((ha.sub hb).eq_zero_iff).1 (sub_self μ)
  -- The space has no normalized `1`-chains, so `a - b` is a chain of `A`, whose coefficient at
  -- `r` vanishes.
  obtain rfl : c = 0 :=
    (normalizedCubicalChainComplexXEquiv (R := k) X 1).injective (Subsingleton.elim _ _)
  rw [map_zero, sub_zero] at he
  have he' : NormalizedCubicalChain.map k (ContinuousMap.subtypeVal A) 0 e = a - b :=
    (normalizedCubicalChainComplex_map_f_apply _ _ _).symm.trans he
  have h := DFunLike.congr_fun (zeroEquiv_map k (ContinuousMap.subtypeVal A) e) r
  rw [he', Finsupp.mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ ↦ hr (hy ▸ y.property)] at h
  simpa [sub_eq_zero] using h

omit [TotallyDisconnectedSpace X] in
/-- **Chains agreeing off `A` represent the same class of `H₀(X, A)`.** Let `A` be a subset of a
space `X`. If a `0`-chain `b` of `X` represents a class `μ` of the relative cubical homology
`H₀(X, A)`, then so does every `0`-chain `a` with the same coefficient as `b` at every point outside
`A`: their difference is a chain of `A`. This is the converse of
`TopPair.zeroEquiv_apply_eq_of_isCubicalRepresentative`. -/
theorem IsCubicalRepresentative.of_forall_zeroEquiv_apply_eq {A : Set X}
    {a b : NormalizedCubicalChain X k 0} {μ : ((ofSubset A).cubicalChainComplex k).homology 0}
    (hb : (ofSubset A).IsCubicalRepresentative k b μ)
    (h : ∀ r ∉ A, zeroEquiv X k a r = zeroEquiv X k b r) :
    (ofSubset A).IsCubicalRepresentative k a μ := by
  refine hb.of_sub_mem_range ?_
  rw [NormalizedCubicalChain.range_map_eq_supportedIn_range k
    (ofSubset A).isEmbedding_map.isInducing, range_ofSubset_map]
  refine (NormalizedCubicalChain.mem_supportedIn_zero_iff k).2 fun x hx ↦ ?_
  -- The chains of the pair's ambient space are those of `X`; read the coefficient in `X`.
  change zeroEquiv X k (a - b) x = 0
  rw [map_sub, sub_apply, h x hx, sub_self]

end Ring

variable [CommRing k]

/-- **The generators of `H₀(X, X ∖ {r})` are the classes with a unit coefficient at `r`.** Let `r`
be a point of a totally disconnected space `X`. A `0`-chain `a` of `X` represents a class
generating the relative cubical homology `H₀(X, X ∖ {r})` exactly when the coefficient of `a` at
`r` is a unit. -/
theorem span_eq_top_iff_isUnit_zeroEquiv_apply {r : X} {a : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset ({r}ᶜ : Set X)).cubicalChainComplex k).homology 0}
    (ha : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k a μ) :
    k ∙ μ = ⊤ ↔ IsUnit (zeroEquiv X k a r) := by
  have hr : r ∉ ({r}ᶜ : Set X) := fun h ↦ h (Set.mem_singleton r)
  refine ⟨fun hμ ↦ ?_, fun hu ↦ eq_top_iff.2 fun ν _ ↦ ?_⟩
  · -- The point `r` represents a multiple `s • μ` of `μ`, which `s • a` also represents.
    obtain ⟨ν, hν⟩ := exists_isCubicalRepresentative_of_dim_zero (P := ofSubset ({r}ᶜ : Set X))
      (ofCube X k (SingularCube.point r))
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hμ ▸ Submodule.mem_top : ν ∈ k ∙ μ)
    have h := zeroEquiv_apply_eq_of_isCubicalRepresentative hr hν (hs ▸ ha.smul s)
    have hsa : zeroEquiv X k (s • a) r = s * zeroEquiv X k a r :=
      (DFunLike.congr_fun ((zeroEquiv X k).map_smul s a) r).trans (smul_eq_mul _ _)
    rw [zeroEquiv_ofCube_point, Finsupp.single_eq_same] at h
    exact IsUnit.of_mul_eq_one_right s (h.trans hsa).symm
  · -- A representative `b` of `ν` agrees at `r` with `c • a` for `c = b(r) a(r)⁻¹`, so the two
    -- differ by a chain of `X ∖ {r}` and `ν = c • μ`.
    obtain ⟨b, hb⟩ : ∃ b : NormalizedCubicalChain X k 0, _ :=
      exists_isCubicalRepresentative k (ofSubset ({r}ᶜ : Set X)) ν
    have hc : (ofSubset ({r}ᶜ : Set X)).IsCubicalRepresentative k
        ((zeroEquiv X k b r * ↑hu.unit⁻¹) • a) ν := by
      refine hb.of_forall_zeroEquiv_apply_eq fun x hx ↦ ?_
      rw [Set.mem_singleton_iff.1 (not_not.1 hx)]
      simp [mul_assoc, hu.val_inv_mul]
    exact Submodule.mem_span_singleton.2 ⟨_, (ha.smul _).unique hc⟩

/-- **The local generators of `H₀(X, X ∖ {r})` are the classes with a unit coefficient at `r`.**
Let `r` be a point of a totally disconnected space `X`, outside a subset `A`. A `0`-chain `a` of
`X` represents a class of `H₀(X, A)` whose image generates the local singular homology
`H₀(X, X ∖ {r})` exactly when the coefficient of `a` at `r` is a unit. -/
theorem span_singularHomologyMap_eq_top_iff_isUnit_zeroEquiv_apply {A : Set X} {r : X}
    (hr : r ∉ A) {a : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset A).cubicalChainComplex k).homology 0}
    (ha : (ofSubset A).IsCubicalRepresentative k a μ) :
    (k ∙ ((ofSubset A).singularHomologyMap (ofSubsetMap (𝟙 X)
      (Set.subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) 0).hom
        ((singularCubicalHomologyIso k (ofSubset A) 0).inv.hom μ)) = ⊤ ↔
      IsUnit (zeroEquiv X k a r) := by
  -- Read the local class in relative cubical homology, where `a` still represents it.
  have hmap := ha.map (ofSubsetMap (𝟙 X) (Set.subset_compl_singleton_iff.2 hr))
  -- The map of ambient spaces is the identity, so the pushed-forward chain is `a` itself.
  have hid : NormalizedCubicalChain.map k
      (Hom.fst (ofSubsetMap (𝟙 X) (Set.subset_compl_singleton_iff.2 hr))).hom 0 a = a := by
    rw [ofSubsetMap_fst (B := A) (𝟙 X) (Set.subset_compl_singleton_iff.2 hr)]
    exact LinearMap.congr_fun (map_id k 0) a
  refine Iff.trans ?_ (span_eq_top_iff_isUnit_zeroEquiv_apply (hid ▸ hmap))
  rw [← ModuleCat.comp_apply, ← singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply]
  -- The comparison isomorphism carries generators to generators.
  rw [← Submodule.map_eq_top_iff (e := (singularCubicalHomologyIso k _ 0).toLinearEquiv),
    Submodule.map_span, Set.image_singleton]
  simp only [LinearEquiv.coe_toLinearMap, Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply]

omit [TotallyDisconnectedSpace X] in
/-- **A local generator of a one-point space has unit augmentation.** Let `r` be a point outside a
subset `A` of a space `X` with at most one point. If a `0`-chain `a` of `X` represents a class of
`H₀(X, A)` whose image generates the local singular homology `H₀(X, X ∖ {r})`, then the
augmentation of `a` is a unit. -/
theorem isUnit_augment_of_span_singularHomologyMap_eq_top [Subsingleton X] {A : Set X} {r : X}
    (hr : r ∉ A) {a : NormalizedCubicalChain X k 0}
    {μ : ((ofSubset A).cubicalChainComplex k).homology 0}
    (ha : (ofSubset A).IsCubicalRepresentative k a μ)
    (hμ : (k ∙ ((ofSubset A).singularHomologyMap (ofSubsetMap (𝟙 X)
      (Set.subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) 0).hom
        ((singularCubicalHomologyIso k (ofSubset A) 0).inv.hom μ)) = ⊤) :
    IsUnit (augment X k a) := by
  have : DiscreteTopology X := Subsingleton.discreteTopology
  -- On a space with at most one point, a `0`-chain is its coefficient at `r` times the point `r`,
  -- and that coefficient is a unit by `span_singularHomologyMap_eq_top_iff_isUnit_zeroEquiv_apply`.
  have hs : zeroEquiv X k a = Finsupp.single r (zeroEquiv X k a r) := by
    ext y
    rw [Subsingleton.elim y r, Finsupp.single_eq_same]
  have haug : augment X k a = zeroEquiv X k a r := by
    conv_lhs => rw [← (zeroEquiv X k).symm_apply_apply a, hs, zeroEquiv_symm_single]
    simp
  rw [haug]
  exact (span_singularHomologyMap_eq_top_iff_isUnit_zeroEquiv_apply hr ha).1 hμ

end TopPair
