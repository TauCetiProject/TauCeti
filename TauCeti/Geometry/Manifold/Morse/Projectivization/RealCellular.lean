/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Geometry.Manifold.Morse.Projectivization.Sublevel

/-!
# The cellular chain complex of `ℝℙⁿ` and the sublevel homology of the moment function

Let `f [x] = (∑ j, j * x j ^ 2) / ∑ j, x j ^ 2` be the moment function with the standard weights
on `ℝℙⁿ = ℙ ℝ (Fin (n + 1) → ℝ)`, and let `X = RealProjectiveSpace n` carry the standard CW
structure `TauCeti.RealProjectiveSpace.cwComplex`, with one cell in each dimension `0, …, n`. This
file compares the relative homology `Hₖ(Xᵐ, Xᵐ⁻¹)` of consecutive skeleta, which in degree `m` is
the cellular chain group `TauCeti.cellularChainGroup`, with the relative homology
`Hₖ({f ≤ b}, {f ≤ a})` of a sublevel pair of `f` across its critical level `m`, the value of `f`
at its critical point `[eₘ]` of index `m`, for bounds `m - 1 ≤ a < m ≤ b < m + 1`.

**The skeletal pair lies in the sublevel pair.** Read in `ℙ ℝ (Fin (n + 1) → ℝ)` through
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, the skeleton `skeletonLT k` is the set of
lines in the span of the coordinate vectors `eⱼ` with `j < k`
(`TauCeti.RealProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex`), and on such
a line `f` is at most the largest of these weights `j`. So the `m`-skeleton lies in `{f ≤ m}`
and the `(m - 1)`-skeleton in `{f ≤ m - 1}`, and for `m - 1 ≤ a ≤ b` with `m ≤ b` the
homeomorphism is a map of pairs from the skeletal pair `(Xᵐ, Xᵐ⁻¹)` to the sublevel pair
`({f ≤ b}, {f ≤ a})` (`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap`).

**It induces isomorphisms on relative homology.** For `m - 1 ≤ a < m ≤ b < m + 1` both of its
components are homotopy equivalences: the sublevel `{f ≤ c}` with `k ≤ c < k + 1` deformation
retracts onto the image of the `k`-skeleton
(`TauCeti.exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real`), which
applies to `c = b` and, for `m ≥ 1`, to `c = a`; for `m = 0` both subspaces are empty. By the five
lemma (`TauCeti.TopPair.isIso_singularHomologyMap_of_homotopyEquiv`) the map of pairs induces
isomorphisms `Hₖ(Xᵐ, Xᵐ⁻¹; R) ≅ Hₖ({f ≤ b}, {f ≤ a}; R)` in every degree `k`
(`TauCeti.RealProjectiveSpace.isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`). In
degree `m` this identifies the cellular chain group of the CW structure with the Morse relative
homology of the critical level. Being induced by a map of pairs of spaces, this identification
involves no choice of generators of the two groups. Since the bounds are independent, the sublevel
pairs at consecutive critical levels `m` and `m + 1` can share their middle bound.

**The cellular differentials are the Morse connecting maps.** For `m - 1 ≤ a ≤ b ≤ c` with
`m ≤ b` and `m + 1 ≤ c`, the homeomorphism is also a map from the skeletal triple
`(Xᵐ⁺¹, Xᵐ, Xᵐ⁻¹)` to the sublevel triple `({f ≤ c}, {f ≤ b}, {f ≤ a})`. The cellular differential
is the connecting map of the skeletal triple (`TauCeti.cellularDifferential_eq_singularHomologyδ`),
so by naturality of connecting maps (`TauCeti.TopTriple.singularHomologyδ_naturality`) the two maps
of pairs above carry it to the connecting map `Hₘ₊₁({f ≤ c}, {f ≤ b}) ⟶ Hₘ({f ≤ b}, {f ≤ a})` of
the sublevel triple
(`cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap`).
These connecting maps are the first-page differentials of the spectral sequence of the filtration
by sublevels (`TauCeti.filteredSpaceSpectralSequence_first_page_d_eq`). With the bounds of the
previous paragraph the maps of pairs are isomorphisms, so the incidence numbers of the CW structure
compute the Morse connecting maps: they vanish out of odd degrees for every ring of coefficients,
and over a division ring in which `2 ≠ 0` the one out of degree `m + 1` has rank `1` for odd
`m < n` and `0` otherwise. Over `ℚ` these ranks are the coefficients of the polynomial `Q` in
`Σ cⱼ tʲ = Σ bⱼ tʲ + (1 + t) Q(t)` for the moment function.

## Main results

All in the namespace `TauCeti.RealProjectiveSpace`:

* `projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`: the skeleton
  `skeletonLT k` of `ℝℙⁿ` lies in the sublevel `{f ≤ c}` when every `j < k` has `j ≤ c`.
* `projectiveMomentSkeletonPairMap`: the skeletal pair `(Xᵐ, Xᵐ⁻¹)` maps into the sublevel pair
  `({f ≤ b}, {f ≤ a})` for `m - 1 ≤ a ≤ b` with `m ≤ b`.
* `isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`: for `m - 1 ≤ a < m ≤ b < m + 1`
  this map induces isomorphisms on relative singular homology in every degree.
* `cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap`: these maps
  carry the cellular differential to the connecting map of the sublevel triple.
* `singularHomologyδ_projectiveMomentFunction_eq_zero_of_even`: the connecting map
  `Hₘ₊₁({f ≤ c}, {f ≤ b}) ⟶ Hₘ({f ≤ b}, {f ≤ a})` vanishes for even `m`, over every ring.
* `finrank_range_singularHomologyδ_projectiveMomentFunction_of_two_ne_zero`: over a division ring
  in which `2 ≠ 0`, it has rank `1` for odd `m < n` and `0` otherwise.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 0.4 (the cell structure of `ℝℙⁿ`) and Section 2.2 (cellular homology).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex Projectivization
open scoped ContinuousMap LinearAlgebra.Projectivization

universe u v

namespace TauCeti.RealProjectiveSpace

attribute [local instance] cwComplex

variable {n : ℕ}

/-- **The skeleta of `ℝℙⁿ` lie in sublevels of the moment function.** If every `j < k` satisfies
`j ≤ c`, the moment function `f` with the standard weights is at most `c` on the image in
`ℙ ℝ (Fin (n + 1) → ℝ)` of the skeleton `skeletonLT k` of the standard CW structure: that image is
the set of lines spanned by the coordinate vectors `eⱼ` with `j < k`. -/
theorem projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT {c : ℝ} {k : ℕ}
    (hc : ∀ j : ℕ, j < k → (j : ℝ) ≤ c) {x : RealProjectiveSpace n}
    (hx : x ∈ (skeletonLT (univ : Set (RealProjectiveSpace n)) (k : ℕ∞) :
      Set (RealProjectiveSpace n))) :
    projectiveMomentFunction ℝ (fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
      (homeomorphProjectivization n x) ≤ c := by
  have hx' := mem_image_of_mem (homeomorphProjectivization n) hx
  rw [image_homeomorphProjectivization_skeletonLT_cwComplex, SetLike.mem_coe,
    Submodule.mem_projectivization_iff_submodule_le] at hx'
  refine projectiveMomentFunction_le_of_mem_projectivization ?_
  rw [Submodule.mem_projectivization_iff_submodule_le]
  exact hx'.trans (Submodule.span_mono (image_mono fun j hj ↦ hc j hj))

/-- **The skeletal pair of `ℝℙⁿ` in the sublevel pair.** For `m - 1 ≤ a ≤ b` with `m ≤ b`, the
homeomorphism `TauCeti.RealProjectiveSpace.homeomorphProjectivization` as a map of pairs from the
skeletal pair `(Xᵐ, Xᵐ⁻¹)` of the standard CW structure on `ℝℙⁿ` to the sublevel pair
`({f ≤ b}, {f ≤ a})` of the moment function with the standard weights: the `m`-skeleton lies in
`{f ≤ m}` and the `(m - 1)`-skeleton in `{f ≤ m - 1}`, by
`projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`. -/
def projectiveMomentSkeletonPairMap (m : ℕ) {a b : ℝ} (ha : (m : ℝ) - 1 ≤ a) (hb : (m : ℝ) ≤ b)
    (hab : a ≤ b) :
    skeletonPair (univ : Set (RealProjectiveSpace n)) m ⟶
      sublevelPair (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab :=
  TopPair.ofInclusionMap _ _
    { toFun x := ⟨homeomorphProjectivization n x,
        projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT
          (fun j hj ↦ by
            have : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
            linarith) x.property⟩
      continuous_toFun := ((homeomorphProjectivization n).continuous.comp
        continuous_subtypeVal).subtype_mk _ }
    fun x hx ↦ projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT
      (fun j hj ↦ by
        have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
        linarith) hx

/-- On the ambient spaces, `TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` is the
homeomorphism `TauCeti.RealProjectiveSpace.homeomorphProjectivization`. Not `@[simp]`: its left
side is not in simp normal form, since `simp` rewrites the subtype of the target inside
`Subtype.val` (`Set.mem_ofPred_eq`) and the skeleton inside the source (`SetLike.coe_sort_coe`). -/
theorem coe_projectiveMomentSkeletonPairMap_fst_apply (m : ℕ) {a b : ℝ} (ha : (m : ℝ) - 1 ≤ a)
    (hb : (m : ℝ) ≤ b) (hab : a ≤ b)
    (x : skeletonLT (univ : Set (RealProjectiveSpace n)) ((m + 1 : ℕ) : ℕ∞)) :
    (TopPair.Hom.fst (projectiveMomentSkeletonPairMap m ha hb hab) x).val =
      homeomorphProjectivization n x := by
  simp only [projectiveMomentSkeletonPairMap, TopPair.ofInclusionMap_fst_apply,
    ContinuousMap.coe_mk]

/-- On the subspaces, `TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` is the
homeomorphism `TauCeti.RealProjectiveSpace.homeomorphProjectivization`. Not `@[simp]`, for the
same reason as `TauCeti.RealProjectiveSpace.coe_projectiveMomentSkeletonPairMap_fst_apply`. -/
theorem coe_projectiveMomentSkeletonPairMap_snd_apply (m : ℕ) {a b : ℝ} (ha : (m : ℝ) - 1 ≤ a)
    (hb : (m : ℝ) ≤ b) (hab : a ≤ b)
    (x : skeletonLT (univ : Set (RealProjectiveSpace n)) (m : ℕ∞)) :
    (TopPair.Hom.snd (projectiveMomentSkeletonPairMap m ha hb hab) x).val =
      homeomorphProjectivization n x := by
  simp only [projectiveMomentSkeletonPairMap, TopPair.ofInclusionMap_snd_apply,
    ContinuousMap.coe_mk]

/-- The `(m - 1)`-skeleton of `ℝℙⁿ` is homotopy equivalent to the sublevel `{f ≤ c}` through
the homeomorphism `TauCeti.RealProjectiveSpace.homeomorphProjectivization`, for
`m - 1 ≤ c < m`. For `m = 0` both are empty. -/
private theorem exists_homotopyEquiv_skeletonLT_sublevel_sub (m : ℕ) {c : ℝ}
    (hc : (m : ℝ) - 1 ≤ c) (hcm : c < m) :
    ∃ e : (skeletonLT (univ : Set (RealProjectiveSpace n)) (m : ℕ∞) :
          Set (RealProjectiveSpace n)) ≃ₕ
        {x : ℙ ℝ (Fin (n + 1) → ℝ) |
          projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      ∀ x, (e x : ℙ ℝ (Fin (n + 1) → ℝ)) = homeomorphProjectivization n x := by
  cases m with
  | zero =>
    have : IsEmpty (skeletonLT (univ : Set (RealProjectiveSpace n)) ((0 : ℕ) : ℕ∞) :
        Set (RealProjectiveSpace n)) := by
      rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty]
      infer_instance
    have : IsEmpty {x : ℙ ℝ (Fin (n + 1) → ℝ) |
        projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c} :=
      ⟨fun x ↦ by
        have := le_projectiveMomentFunction (𝕜 := ℝ) (w := fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (c := 0) (fun i ↦ Nat.cast_nonneg _) x
        have := x.property
        simp only [mem_ofPred_eq] at this
        push_cast at hcm
        linarith⟩
    exact ⟨Homeomorph.empty.toHomotopyEquiv, isEmptyElim⟩
  | succ m =>
    exact exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real
      (by push_cast at hc; linarith) (by exact_mod_cast hcm)

/-- **The cellular chains of `ℝℙⁿ` are the Morse relative homology of the moment function.** For
`m - 1 ≤ a < m ≤ b < m + 1`, the map of pairs
`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` induced by the homeomorphism
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, from the skeletal pair `(Xᵐ, Xᵐ⁻¹)` of the
standard CW structure on `ℝℙⁿ` to the sublevel pair `({f ≤ b}, {f ≤ a})` of the moment function,
induces isomorphisms on relative singular homology in every degree `k`, with coefficients in any
abelian category with coproducts. In degree `m` the source is the cellular chain group
`TauCeti.cellularChainGroup`. -/
theorem isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (m : ℕ) {a b : ℝ}
    (ha : (m : ℝ) - 1 ≤ a) (ham : a < m) (hb : (m : ℝ) ≤ b) (hbm : b < m + 1) {A : Type u}
    [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A) (k : ℕ) :
    IsIso ((skeletonPair (univ : Set (RealProjectiveSpace n)) m).singularHomologyMap
      (projectiveMomentSkeletonPairMap m ha hb (ham.le.trans hb)) R k) := by
  obtain ⟨e₁, he₁⟩ :=
    exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real (n := n)
      (c := b) (m := m) hb hbm
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_skeletonLT_sublevel_sub (n := n) m ha ham
  refine TopPair.isIso_singularHomologyMap_of_homotopyEquiv _ e₁ e₂ ?_ ?_ R k
  · ext x : 2
    exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_fst_apply m ha hb _ x).trans
      (he₁ x).symm)
  · ext x : 2
    exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_snd_apply m ha hb _ x).trans
      (he₂ x).symm)

/-! ### The cellular differentials are the Morse connecting maps -/

/-- The skeletal triple `(Xᵐ⁺¹, Xᵐ, Xᵐ⁻¹)` of `ℝℙⁿ` maps into the sublevel triple
`({f ≤ c}, {f ≤ b}, {f ≤ a})` by `TauCeti.RealProjectiveSpace.homeomorphProjectivization`, for
`m - 1 ≤ a ≤ b ≤ c` with `m ≤ b` and `m + 1 ≤ c`. Its inner and outer pair maps are
`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` at `m` and `m + 1`. -/
private def projectiveMomentSkeletonTripleMap (m : ℕ) {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a)
    (hb : (m : ℝ) ≤ b) (hc : (m : ℝ) + 1 ≤ c) (hab : a ≤ b) (hbc : b ≤ c) :
    skeletonTriple (univ : Set (RealProjectiveSpace n)) m ⟶
      TopTriple.ofInclusions (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab)
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hbc) :=
  TopTriple.homMk (TopPair.Hom.snd (projectiveMomentSkeletonPairMap m ha hb hab))
    (TopPair.Hom.fst (projectiveMomentSkeletonPairMap m ha hb hab))
    (TopPair.Hom.fst (projectiveMomentSkeletonPairMap (m + 1) (by push_cast; linarith)
      (by push_cast; linarith) hbc))
    (by
      ext x
      exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_fst_apply m ha hb hab _).trans
        (coe_projectiveMomentSkeletonPairMap_snd_apply m ha hb hab x).symm))
    (by
      ext x
      exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_fst_apply (m + 1) _ _ hbc _).trans
        (coe_projectiveMomentSkeletonPairMap_fst_apply m ha hb hab x).symm))

/-- **The cellular differential of `ℝℙⁿ` is the Morse connecting map of the moment function.**
For `m - 1 ≤ a ≤ b ≤ c` with `m ≤ b` and `m + 1 ≤ c`, the maps of pairs
`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` at `m` and `m + 1` carry the cellular
differential `Hₘ₊₁(Xᵐ⁺¹, Xᵐ) ⟶ Hₘ(Xᵐ, Xᵐ⁻¹)` of the standard CW structure to the connecting map
`Hₘ₊₁({f ≤ c}, {f ≤ b}) ⟶ Hₘ({f ≤ b}, {f ≤ a})` of the sublevel triple of the moment function,
with coefficients in any abelian category with coproducts. Both are connecting maps of triples,
the first of the skeletal triple `(Xᵐ⁺¹, Xᵐ, Xᵐ⁻¹)`
(`TauCeti.cellularDifferential_eq_singularHomologyδ`), and the homeomorphism is a map from that
triple to the sublevel triple. For `m - 1 ≤ a < m ≤ b < m + 1 ≤ c < m + 2` the two maps of pairs
induce isomorphisms
(`TauCeti.RealProjectiveSpace.isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`), so the
connecting maps of the sublevel triples, the first-page differentials of the Morse spectral
sequence, are the cellular differentials. -/
@[reassoc]
theorem cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap (m : ℕ)
    {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a) (hb : (m : ℝ) ≤ b) (hc : (m : ℝ) + 1 ≤ c) (hab : a ≤ b)
    (hbc : b ≤ c) {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A) :
    cellularDifferential (univ : Set (RealProjectiveSpace n)) R m ≫
        TopPair.singularHomologyMap (projectiveMomentSkeletonPairMap m ha hb hab) R m =
      TopPair.singularHomologyMap (projectiveMomentSkeletonPairMap (m + 1)
          (by push_cast; linarith) (by push_cast; linarith) hbc) R (m + 1) ≫
        (TopTriple.ofInclusions (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab)
          (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
            hbc)).singularHomologyδ R (m + 1) m := by
  have h := TopTriple.singularHomologyδ_naturality
    (projectiveMomentSkeletonTripleMap (n := n) m ha hb hc hab hbc) R (m + 1) m
  rwa [TopPair.hom_ext_of_fst (f := TopTriple.innerPair.map _)
      (g := projectiveMomentSkeletonPairMap m ha hb hab) rfl,
    TopPair.hom_ext_of_fst (f := TopTriple.outerPair.map _)
      (g := projectiveMomentSkeletonPairMap (m + 1) (by push_cast; linarith)
        (by push_cast; linarith) hbc) rfl, ← cellularDifferential_eq_singularHomologyδ] at h

/-- **The Morse connecting maps of `ℝℙⁿ` out of odd degrees vanish.** For even `m` and bounds
`m - 1 ≤ a ≤ b ≤ c` with `m ≤ b < m + 1 ≤ c < m + 2`, the connecting map
`Hₘ₊₁({f ≤ c}, {f ≤ b}; R) ⟶ Hₘ({f ≤ b}, {f ≤ a}; R)` of the sublevel triple of the moment function
vanishes, for every ring `R`. Through the isomorphisms induced by
`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` it is the cellular differential out
of degree `m + 1`, whose incidence numbers `1 + (-1) ^ (m + 1)` vanish
(`TauCeti.RealProjectiveSpace.cellularIncidence_cwComplex_eq_zero_of_even`). -/
theorem singularHomologyδ_projectiveMomentFunction_eq_zero_of_even (R : Type) [Ring R] {m : ℕ}
    (hm : Even m) {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a) (hb : (m : ℝ) ≤ b) (hbm : b < m + 1)
    (hc : (m : ℝ) + 1 ≤ c) (hcm : c < m + 2) (hab : a ≤ b) (hbc : b ≤ c) :
    (TopTriple.ofInclusions (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab)
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          hbc)).singularHomologyδ (ModuleCat.of R R) (m + 1) m = 0 := by
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) (m + 1) (a := b)
    (b := c) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (ModuleCat.of R R) (m + 1)
  have key := cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap
    (n := n) m ha hb hc hab hbc (ModuleCat.of R R)
  rw [(cellularDifferential_eq_zero_iff _ R m).2 fun c c' ↦
    cellularIncidence_cwComplex_eq_zero_of_even R hm c c', zero_comp] at key
  exact (cancel_epi _).1 (key.symm.trans comp_zero.symm)

/-- **Ranks of the Morse connecting maps of `ℝℙⁿ` away from characteristic two.** If `2 ≠ 0` in
the division ring `F`, then for bounds `m - 1 ≤ a ≤ b ≤ c` with `m ≤ b < m + 1 ≤ c < m + 2`, the
connecting map `Hₘ₊₁({f ≤ c}, {f ≤ b}; F) ⟶ Hₘ({f ≤ b}, {f ≤ a}; F)` of the sublevel triple of the
moment function has rank `1` for odd `m < n` and rank `0` otherwise, as the cellular differential
of the standard CW structure does
(`TauCeti.RealProjectiveSpace.finrank_range_cellularChainComplex_d_of_two_ne_zero`). Over `ℚ` on
`ℝℙ²` the critical counts are `1, 1, 1`, the Betti numbers `1, 0, 0`, and the connecting maps out
of degrees `1` and `2` have ranks `0` and `1`. -/
theorem finrank_range_singularHomologyδ_projectiveMomentFunction_of_two_ne_zero {F : Type}
    [DivisionRing F] (h2 : (2 : F) ≠ 0) (m : ℕ) {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a) (ham : a < m)
    (hb : (m : ℝ) ≤ b) (hbm : b < m + 1) (hc : (m : ℝ) + 1 ≤ c) (hcm : c < m + 2) (hab : a ≤ b)
    (hbc : b ≤ c) :
    Module.finrank F (LinearMap.range ((TopTriple.ofInclusions
        (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab)
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          hbc)).singularHomologyδ (ModuleCat.of F F) (m + 1) m).hom) =
      if Odd m ∧ m < n then 1 else 0 := by
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) m ha ham hb hbm
    (ModuleCat.of F F) m
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) (m + 1) (a := b)
    (b := c) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (ModuleCat.of F F) (m + 1)
  have key := cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap
    (n := n) m ha hb hc hab hbc (ModuleCat.of F F)
  have hsq := (ModuleCat.hom_comp _ _).symm.trans
    ((congrArg ModuleCat.Hom.hom key.symm).trans (ModuleCat.hom_comp _ _))
  refine (LinearMap.finrank_range_eq_of_comp_eq _ (e₂ := (asIso (TopPair.singularHomologyMap
      (projectiveMomentSkeletonPairMap m ha hb hab) (ModuleCat.of F F) m)).toLinearEquiv)
      (ConcreteCategory.bijective_of_isIso _).2 hsq).trans ?_
  rw [← finrank_range_cellularChainComplex_d_of_two_ne_zero h2]
  -- The differential of the cellular chain complex is the cellular differential, up to the
  -- identifications `TauCeti.cellularChainComplex_X` of its objects with the cellular chain groups.
  have hK : eqToHom (cellularChainComplex_X univ (ModuleCat.of F F) (m + 1)).symm ≫
      (cellularChainComplex (univ : Set (RealProjectiveSpace n)) (ModuleCat.of F F)).d (m + 1) m =
        cellularDifferential univ (ModuleCat.of F F) m ≫
          eqToHom (cellularChainComplex_X univ (ModuleCat.of F F) m).symm := by
    simp only [cellularChainComplex_d, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact (LinearMap.finrank_range_eq_of_comp_eq _
    (eqToIso (cellularChainComplex_X univ (ModuleCat.of F F) m)).symm.toLinearEquiv
    (ConcreteCategory.bijective_of_isIso (eqToHom _)).2 ((ModuleCat.hom_comp _ _).symm.trans
      ((congrArg ModuleCat.Hom.hom hK).trans (ModuleCat.hom_comp _ _)))).symm

end TauCeti.RealProjectiveSpace
