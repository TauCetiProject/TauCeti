/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.SpectralSequence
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

**The skeletal spectral sequence is the Morse spectral sequence.** Cut the levels of `f` by a
monotone `a : ℤ → ℝ` with `k ≤ a k` at every `k : ℕ` and `a q < q + 1` at every `q : ℤ`, so that
`{f ≤ a q}` contains exactly the critical points `[eⱼ]` with `j ≤ q`. Then the homeomorphism maps
the `q`-skeleton into `{f ≤ a q}`, and on each step of the two filtrations it is a map of pairs as
above, whose components are homotopy equivalences. By the comparison theorem for filtered spaces
(`TauCeti.isIso_filteredSpaceSpectralSequenceMap`) it induces an isomorphism from the skeletal
spectral sequence of `ℝℙⁿ` (`TauCeti.skeletalSpectralSequence`) to the spectral sequence of the
filtration `q ↦ {f ≤ a q}` by sublevels
(`TauCeti.RealProjectiveSpace.skeletalSpectralSequenceIsoProjectiveMomentFunction`), on every
page and for any coefficients. The cellular computations of the skeletal spectral sequence
(`TauCeti.AlgebraicTopology.Cellular.RealProjective.SpectralSequence`) therefore hold for the
Morse spectral sequence, over every ring `R`. Its first differential from `[eₖ₊₁]` to `[eₖ]`
vanishes for even `k` and is multiplication by `2` in suitable coordinates for odd `k`; its
second page is `R / 2R` at `[eₖ]` for odd `k < n` (so `ℤ/2` with integer coefficients), and the
`2`-torsion of `R` for even `0 < k ≤ n`, which is zero when `2` is not a zero divisor. So with
integer coefficients the first page `ℤ, ℤ, …, ℤ` of the moment function is not yet its second
page, which consists of the integral homology groups of `ℝℙⁿ` in degrees `0 < k < n`.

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
* `mapsTo_homeomorphProjectivization_preimageSkeleton` and
  `skeletalSpectralSequenceIsoProjectiveMomentFunction`: the `q`-skeleton lies in `{f ≤ a q}`, and
  the skeletal spectral sequence of `ℝℙⁿ` is isomorphic to the spectral sequence of the filtration
  `q ↦ {f ≤ a q}` by sublevels.
* `filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_zero_of_even` and
  `exists_linearEquiv_filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_two_mul`:
  the first differentials of the sublevel spectral sequence are `0` into even indices and `2`
  into odd ones.
* `nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_odd`,
  `nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_zmod`,
  `nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even` and
  `isZero_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even`: its second
  page is `R / 2R` (`ℤ/2` over `ℤ`) at odd indices `k < n` and the `2`-torsion of `R` at even
  indices `0 < k ≤ n`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 0.4 (the cell structure of `ℝℙⁿ`) and Section 2.2 (cellular homology).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 2.2 (the spectral sequence of a filtered complex) and Chapter 3 (the comparison of
  spectral sequences).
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
`m - 1 ≤ c < m`. For `m = 0` both are empty, for every `c < 0`. -/
private theorem exists_homotopyEquiv_skeletonLT_sublevel_sub (m : ℕ) {c : ℝ}
    (hc : 0 < m → (m : ℝ) - 1 ≤ c) (hcm : c < m) :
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
      (by have := hc m.succ_pos; push_cast at this; linarith) (by exact_mod_cast hcm)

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
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_skeletonLT_sublevel_sub (n := n) m (fun _ ↦ ha) ham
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
with coefficients in any abelian category with coproducts. For
`m - 1 ≤ a < m ≤ b < m + 1 ≤ c < m + 2` the two maps of pairs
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
  rwa [TopPair.hom_ext_of_fst
      (f := TopTriple.innerPair.map (projectiveMomentSkeletonTripleMap m ha hb hc hab hbc))
      (g := projectiveMomentSkeletonPairMap m ha hb hab)
      ((TopTriple.innerPair_map_fst _).trans (TopTriple.homSnd_homMk ..)),
    TopPair.hom_ext_of_fst
      (f := TopTriple.outerPair.map (projectiveMomentSkeletonTripleMap m ha hb hc hab hbc))
      (g := projectiveMomentSkeletonPairMap (m + 1) (by push_cast; linarith)
        (by push_cast; linarith) hbc)
      ((TopTriple.outerPair_map_fst _).trans (TopTriple.homFst_homMk ..)),
    ← cellularDifferential_eq_singularHomologyδ] at h

/-- **The Morse connecting maps of `ℝℙⁿ` out of odd degrees vanish.** For even `m` and bounds
`m - 1 ≤ a ≤ b` with `m ≤ b < m + 1 ≤ c < m + 2`, the connecting map
`Hₘ₊₁({f ≤ c}, {f ≤ b}; R) ⟶ Hₘ({f ≤ b}, {f ≤ a}; R)` of the sublevel triple of the moment function
vanishes, for every ring `R`. -/
theorem singularHomologyδ_projectiveMomentFunction_eq_zero_of_even (R : Type) [Ring R] {m : ℕ}
    (hm : Even m) {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a) (hb : (m : ℝ) ≤ b) (hbm : b < m + 1)
    (hc : (m : ℝ) + 1 ≤ c) (hcm : c < m + 2) (hab : a ≤ b) :
    (TopTriple.ofInclusions (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) hab)
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (hbm.le.trans hc))).singularHomologyδ (ModuleCat.of R R) (m + 1) m = 0 := by
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) (m + 1) (a := b)
    (b := c) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (ModuleCat.of R R) (m + 1)
  have key := cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap
    (n := n) m ha hb hc hab (hbm.le.trans hc) (ModuleCat.of R R)
  rw [(cellularDifferential_eq_zero_iff _ R m).2 fun c c' ↦
    cellularIncidence_cwComplex_eq_zero_of_even R hm c c', zero_comp] at key
  exact (cancel_epi _).1 (key.symm.trans comp_zero.symm)

/-- **Ranks of the Morse connecting maps of `ℝℙⁿ` away from characteristic two.** If `2 ≠ 0` in
the division ring `F`, then for bounds `m - 1 ≤ a < m ≤ b < m + 1 ≤ c < m + 2`, the connecting
map `Hₘ₊₁({f ≤ c}, {f ≤ b}; F) ⟶ Hₘ({f ≤ b}, {f ≤ a}; F)` of the sublevel triple of the moment
function has rank `1` for odd `m < n` and rank `0` otherwise, as the cellular differential of the
standard CW structure does
(`TauCeti.RealProjectiveSpace.finrank_range_cellularChainComplex_d_of_two_ne_zero`). Over `ℚ` on
`ℝℙ²` the critical counts are `1, 1, 1`, the Betti numbers `1, 0, 0`, and the connecting maps out
of degrees `1` and `2` have ranks `0` and `1`. -/
theorem finrank_range_singularHomologyδ_projectiveMomentFunction_of_two_ne_zero {F : Type}
    [DivisionRing F] (h2 : (2 : F) ≠ 0) (m : ℕ) {a b c : ℝ} (ha : (m : ℝ) - 1 ≤ a) (ham : a < m)
    (hb : (m : ℝ) ≤ b) (hbm : b < m + 1) (hc : (m : ℝ) + 1 ≤ c) (hcm : c < m + 2) :
    Module.finrank F (LinearMap.range ((TopTriple.ofInclusions
        (X := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (ham.le.trans hb))
        (sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (hbm.le.trans hc))).singularHomologyδ (ModuleCat.of F F) (m + 1) m).hom) =
      if Odd m ∧ m < n then 1 else 0 := by
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) m ha ham hb hbm
    (ModuleCat.of F F) m
  have := isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) (m + 1) (a := b)
    (b := c) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (ModuleCat.of F F) (m + 1)
  rw [ModuleCat.finrank_range_hom_eq_of_comp_eq
    (cellularDifferential_comp_singularHomologyMap_projectiveMomentSkeletonPairMap (n := n) m ha hb
      hc (ham.le.trans hb) (hbm.le.trans hc) (ModuleCat.of F F)).symm,
    ← finrank_range_cellularChainComplex_d_of_two_ne_zero h2]
  -- The differential of the cellular chain complex is the cellular differential, up to the
  -- identifications `TauCeti.cellularChainComplex_X` of its objects with the cellular chain groups.
  refine (ModuleCat.finrank_range_hom_eq_of_comp_eq
    (e₁ := eqToHom (cellularChainComplex_X univ (ModuleCat.of F F) (m + 1)).symm)
    (e₂ := eqToHom (cellularChainComplex_X univ (ModuleCat.of F F) m).symm) ?_).symm
  simp only [cellularChainComplex_d, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-! ### The skeletal spectral sequence is the sublevel spectral sequence -/

section SpectralSequence

variable {a : ℤ → ℝ}

/-- The stage `q` of the skeletal filtration of `ℝℙⁿ`, the `q`-skeleton, is homotopy equivalent
to the sublevel `{f ≤ c}` through the homeomorphism
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, for `q ≤ c < q + 1`. For `q < 0` both
are empty, for every `c < q + 1`. -/
private theorem exists_homotopyEquiv_preimageSkeleton_sublevel {q : ℤ} {c : ℝ}
    (hqc : 0 ≤ q → (q : ℝ) ≤ c) (hcq : c < q + 1) :
    ∃ e : preimageSkeleton (univ : Set (RealProjectiveSpace n))
          (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n) q ≃ₕ
        {x : ℙ ℝ (Fin (n + 1) → ℝ) |
          projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ c},
      ∀ x, (e x : ℙ ℝ (Fin (n + 1) → ℝ)) = homeomorphProjectivization n x := by
  have hq : (q : ℝ) + 1 ≤ ((q + 1).toNat : ℕ) := by exact_mod_cast Int.self_le_toNat (q + 1)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_skeletonLT_sublevel_sub (n := n) (q + 1).toNat (c := c)
    (fun h ↦ by
      have h₀ : (0 : ℤ) < q + 1 := by exact_mod_cast Int.lt_toNat.1 h
      have h' : (((q + 1).toNat : ℕ) : ℝ) = q + 1 := by
        exact_mod_cast Int.toNat_of_nonneg h₀.le
      linarith [hqc (by lia)])
    (by linarith)
  exact ⟨(Homeomorph.setCongr ((preimageSkeleton_def _ _).trans
    Set.preimage_id)).toHomotopyEquiv.trans e, fun x ↦ he _⟩

/-- **The skeleta of `ℝℙⁿ` lie in the sublevels of a cut.** For a monotone `a : ℤ → ℝ` with
`k ≤ a k` at every `k : ℕ`, the homeomorphism
`TauCeti.RealProjectiveSpace.homeomorphProjectivization` carries the stage `q` of the skeletal
filtration of `ℝℙⁿ`, the `q`-skeleton, into the sublevel `{f ≤ a q}` of the moment function `f`
with the standard weights. -/
theorem mapsTo_homeomorphProjectivization_preimageSkeleton (ha : Monotone a)
    (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) (q : ℤ) :
    MapsTo (TopCat.ofHom (homeomorphProjectivization n).toContinuousMap :
        TopCat.of (RealProjectiveSpace n) ⟶ TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
      (preimageSkeleton (univ : Set (RealProjectiveSpace n))
        (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n) q)
      {x | projectiveMomentFunction ℝ (fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ)) x ≤ a q} :=
  fun x hx ↦ projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT
    (k := (q + 1).toNat) (fun j hj ↦ (hle j).trans (ha (by have := Int.lt_toNat.1 hj; lia)))
    (by rwa [preimageSkeleton_def] at hx)

/-- The morphism of spectral sequences induced by the homeomorphism
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, from the skeletal filtration of `ℝℙⁿ` to
the filtration `q ↦ {f ≤ a q}` by sublevels of the moment function, is an isomorphism: on every
step it is a map of pairs whose two components are homotopy equivalences. -/
private theorem isIso_filteredSpaceSpectralSequenceMap_homeomorphProjectivization
    (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u}
    [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A) :
    IsIso (filteredSpaceSpectralSequenceMap R
      (monotone_preimageSkeleton (C := (univ : Set (RealProjectiveSpace n)))
        (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n))
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp ha)
      _ (mapsTo_homeomorphProjectivization_preimageSkeleton ha hle)) := by
  refine isIso_filteredSpaceSpectralSequenceMap R _ _ _ _ fun q k ↦ ?_
  have hqc (q : ℤ) (hq : 0 ≤ q) : (q : ℝ) ≤ a q := by
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    exact_mod_cast hle j
  obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_preimageSkeleton_sublevel (n := n) (q := q + 1)
    (hqc (q + 1)) (by simpa using hlt (q + 1))
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_preimageSkeleton_sublevel (n := n) (q := q)
    (hqc q) (hlt q)
  refine TopPair.isIso_singularHomologyMap_of_homotopyEquiv _ e₁ e₂ ?_ ?_ R k
  · ext x : 2
    exact Subtype.ext ((filteredSpaceStepMap_fst_apply ..).trans (he₁ x).symm)
  · ext x : 2
    exact Subtype.ext ((filteredSpaceStepMap_snd_apply ..).trans (he₂ x).symm)

/-- **The skeletal and the sublevel spectral sequences of `ℝℙⁿ` agree.** Let `a : ℤ → ℝ` be a
monotone cut with `k ≤ a k` at every `k : ℕ` and `a q < q + 1` at every `q : ℤ`, so that the
sublevel `{f ≤ a q}` of the moment function `f` contains the critical points `[eⱼ]` with `j ≤ q`
and no other. The homeomorphism `TauCeti.RealProjectiveSpace.homeomorphProjectivization` carries
the `q`-skeleton of the standard CW structure into `{f ≤ a q}`
(`TauCeti.RealProjectiveSpace.mapsTo_homeomorphProjectivization_preimageSkeleton`), and it induces
an isomorphism from the skeletal spectral sequence of `ℝℙⁿ` (`TauCeti.skeletalSpectralSequence`)
to the spectral sequence of the filtration `q ↦ {f ≤ a q}` by sublevels, with coefficients in any
abelian category with coproducts. On every page the cell of dimension `k` and the critical point
`[eₖ]`, of index `k`, both sit at `(1 - 2k, k - 1)` (`TauCeti.skeletalLineEmbedding`). -/
def skeletalSpectralSequenceIsoProjectiveMomentFunction (ha : Monotone a)
    (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u} [Category.{v} A]
    [Abelian A] [HasCoproducts.{0} A] (R : A) :
    skeletalSpectralSequence (RealProjectiveSpace n) R ≅
      filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) R
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha) :=
  @asIso _ _ _ _ _
    (isIso_filteredSpaceSpectralSequenceMap_homeomorphProjectivization ha hlt hle R)

/-- The isomorphism
`TauCeti.RealProjectiveSpace.skeletalSpectralSequenceIsoProjectiveMomentFunction` is the morphism
of spectral sequences induced by the homeomorphism
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. -/
@[simp]
lemma skeletalSpectralSequenceIsoProjectiveMomentFunction_hom (ha : Monotone a)
    (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {A : Type u} [Category.{v} A]
    [Abelian A] [HasCoproducts.{0} A] (R : A) :
    (skeletalSpectralSequenceIsoProjectiveMomentFunction ha hlt hle R).hom =
      filteredSpaceSpectralSequenceMap R
        (monotone_preimageSkeleton (C := (univ : Set (RealProjectiveSpace n)))
          (id : TopCat.of (RealProjectiveSpace n) → RealProjectiveSpace n))
        ((sublevel_mono _).comp ha) _
        (mapsTo_homeomorphProjectivization_preimageSkeleton ha hle) := by
  simp only [skeletalSpectralSequenceIsoProjectiveMomentFunction, asIso_hom]

/-! ### The first two pages of the sublevel spectral sequence -/

section Ring

variable (R : Type) [Ring R] (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1)
  (hle : ∀ k : ℕ, (k : ℝ) ≤ a k)

include hlt hle

/-- The objects of the `r`th pages of the skeletal spectral sequence of `ℝℙⁿ` and of the sublevel
spectral sequence of the moment function, identified by
`TauCeti.RealProjectiveSpace.skeletalSpectralSequenceIsoProjectiveMomentFunction`. -/
private def pageXIso (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((skeletalSpectralSequence (RealProjectiveSpace n) (ModuleCat.of R R)).page r).X pq ≅
      ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page r).X pq :=
  HomologicalComplex.Hom.isoApp ((SpectralSequence.pageFunctor _ _ _ r hr).mapIso
    (skeletalSpectralSequenceIsoProjectiveMomentFunction ha hlt hle (ModuleCat.of R R))) pq

/-- The identification `pageXIso` commutes with the differentials of the two pages. -/
private lemma pageXIso_hom_comp_d (r : ℤ) (hr : 2 ≤ r) (i j : ℤ × ℤ) :
    (pageXIso R ha hlt hle r hr i).hom ≫
        ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page r).d i j =
      ((skeletalSpectralSequence (RealProjectiveSpace n) (ModuleCat.of R R)).page r).d i j ≫
        (pageXIso R ha hlt hle r hr j).hom :=
  ((skeletalSpectralSequenceIsoProjectiveMomentFunction ha hlt hle
    (ModuleCat.of R R)).hom.hom r hr).comm i j

/-- **The first differentials of the moment function on `ℝℙⁿ` vanish into even indices.** For
even `k`, the differential of the first page of the spectral sequence of the filtration
`q ↦ {f ≤ a q}` by sublevels of the moment function, from the critical point `[eₖ₊₁]` to the
critical point `[eₖ]`, is zero, for every ring `R`. -/
theorem filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_zero_of_even
    {k : ℕ} (hk : Even k) :
    ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ModuleCat.of R R)
      ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
        ha)).page 2).d
      (skeletalLineEmbedding.f (k + 1)) (skeletalLineEmbedding.f k) = 0 := by
  rw [← cancel_epi (pageXIso R ha hlt hle 2 le_rfl _).hom, pageXIso_hom_comp_d,
    skeletalSpectralSequence_page_two_d_eq_zero_of_even R hk, zero_comp, comp_zero]

/-- **The first differentials of the moment function on `ℝℙⁿ` into odd indices are `2`.** For
odd `k` with `k + 1 ≤ n`, the objects of the first page of the spectral sequence of the filtration
`q ↦ {f ≤ a q}` by sublevels of the moment function at the critical points `[eₖ₊₁]` and `[eₖ]`
are both `R`, in coordinates in which the differential between them is multiplication by `2`, for
every ring `R`. -/
theorem
    exists_linearEquiv_filteredSpaceSpectralSequence_page_two_d_projectiveMomentFunction_eq_two_mul
    {k : ℕ} (hk : Odd k) (hkn : k + 1 ≤ n) :
    ∃ (φ : ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 2).X
          (skeletalLineEmbedding.f (k + 1)) ≃ₗ[R] R)
      (ψ : ((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 2).X
          (skeletalLineEmbedding.f k) ≃ₗ[R] R), ∀ x,
      ψ (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) (ModuleCat.of R R)
            ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
              ha)).page 2).d
          (skeletalLineEmbedding.f (k + 1)) (skeletalLineEmbedding.f k) x) = 2 * φ x := by
  obtain ⟨φ, ψ, h⟩ := exists_linearEquiv_skeletalSpectralSequence_page_two_d_eq_two_mul R hk hkn
  refine ⟨(pageXIso R ha hlt hle 2 le_rfl _).symm.toLinearEquiv ≪≫ₗ φ,
    (pageXIso R ha hlt hle 2 le_rfl _).symm.toLinearEquiv ≪≫ₗ ψ, fun x ↦ ?_⟩
  -- Evaluating `pageXIso_hom_comp_d` at the preimage of `x` expresses the sublevel differential
  -- through the skeletal one, which `h` computes.
  have hx := congr($(pageXIso_hom_comp_d (n := n) R ha hlt hle 2 le_rfl
    (skeletalLineEmbedding.f (k + 1)) (skeletalLineEmbedding.f k))
      ((pageXIso R ha hlt hle 2 le_rfl (skeletalLineEmbedding.f (k + 1))).inv x))
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hx
  simp [hx, h]

/-- **The second page of the moment function on `ℝℙⁿ` at odd indices.** For odd `k < n`, the
object at the critical point `[eₖ]` on the page after the first of the spectral sequence of the
filtration `q ↦ {f ≤ a q}` by sublevels of the moment function is `R / 2R`, although on the first
page it is `R`. -/
theorem nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_odd
    {k : ℕ} (hk : Odd k) (hkn : k < n) :
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 3).X
        (skeletalLineEmbedding.f k) ≃ₗ[R] R ⧸ R ∙ (2 : R)) :=
  ⟨(pageXIso R ha hlt hle 3 (by lia) _).symm.toLinearEquiv ≪≫ₗ
    skeletalSpectralSequencePageThreeXLinearEquivOfOdd R hk hkn⟩

/-- **The second page of the moment function on `ℝℙⁿ` at even indices.** For even `k` with
`0 < k ≤ n`, the object at the critical point `[eₖ]` on the page after the first of the spectral
sequence of the filtration `q ↦ {f ≤ a q}` by sublevels of the moment function is the `2`-torsion
`{r : R | r * 2 = 0}` of `R`, although on the first page it is `R`. -/
theorem nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even
    {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) (hkn : k ≤ n) :
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of R R)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 3).X
        (skeletalLineEmbedding.f k) ≃ₗ[R] LinearMap.ker (LinearMap.toSpanSingleton R R 2)) :=
  ⟨(pageXIso R ha hlt hle 3 (by lia) _).symm.toLinearEquiv ≪≫ₗ
    skeletalSpectralSequencePageThreeXLinearEquivOfEven R hk hk0 hkn⟩

/-- **The second page of the moment function on `ℝℙⁿ` vanishes at even indices.** If right
multiplication by `2` is injective on `R`, then for even `k > 0` the object at the critical point
`[eₖ]` on the page after the first of the spectral sequence of the filtration `q ↦ {f ≤ a q}` by
sublevels of the moment function is zero, although on the first page it is `R` for `k ≤ n`. -/
theorem isZero_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_of_even
    (h2 : IsRightRegular (2 : R)) {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
        (ModuleCat.of R R)
        ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
          ha)).page 3).X
      (skeletalLineEmbedding.f k)) :=
  (isZero_skeletalSpectralSequence_page_three_X_of_even R h2 hk hk0).of_iso
    (pageXIso R ha hlt hle 3 (by lia) _).symm

end Ring

/-- **The integral second page of the moment function on `ℝℙⁿ` at odd indices.** For odd `k < n`,
the object at the critical point `[eₖ]` on the page after the first of the spectral sequence of the
filtration `q ↦ {f ≤ a q}` by sublevels of the moment function, with integer coefficients, is
`ℤ/2`, although on the first page it is `ℤ`. -/
theorem nonempty_filteredSpaceSpectralSequence_page_three_X_projectiveMomentFunction_zmod
    (ha : Monotone a) (hlt : ∀ q : ℤ, a q < q + 1) (hle : ∀ k : ℕ, (k : ℝ) ≤ a k) {k : ℕ}
    (hk : Odd k) (hkn : k < n) :
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
          (ModuleCat.of ℤ ℤ)
          ((sublevel_mono (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))).comp
            ha)).page 3).X
        (skeletalLineEmbedding.f k) ≃ₗ[ℤ] ZMod 2) :=
  ⟨(pageXIso ℤ ha hlt hle 3 (by lia) _).symm.toLinearEquiv ≪≫ₗ
    skeletalSpectralSequencePageThreeXIntLinearEquivOfOdd hk hkn⟩

end SpectralSequence

end TauCeti.RealProjectiveSpace
