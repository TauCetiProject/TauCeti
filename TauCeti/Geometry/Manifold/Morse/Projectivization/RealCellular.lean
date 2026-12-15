/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Chains
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Geometry.Manifold.Morse.Projectivization.Sublevel

/-!
# The cellular chains of `ℝℙⁿ` are the Morse relative homology of the moment function

Let `f [x] = (∑ j, j * x j ^ 2) / ∑ j, x j ^ 2` be the moment function with the standard weights
on `ℝℙⁿ = ℙ ℝ (Fin (n + 1) → ℝ)`, and let `X = RealProjectiveSpace n` carry the standard CW
structure `TauCeti.RealProjectiveSpace.cwComplex`, with one cell in each dimension `0, …, n`. This
file compares the relative homology `Hₖ(Xᵐ, Xᵐ⁻¹)` of consecutive skeleta, which in degree `m` is
the cellular chain group `TauCeti.cellularChainGroup`, with the relative homology
`Hₖ({f ≤ m + ε}, {f ≤ m - ε})` of the sublevel pair of `f` across its critical level `m`, the
value of `f` at its critical point `[eₘ]` of index `m`.

**The skeletal pair lies in the sublevel pair.** Read in `ℙ ℝ (Fin (n + 1) → ℝ)` through
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`, the skeleton `skeletonLT k` is the set of
lines in the span of the coordinate vectors `eⱼ` with `j < k`
(`TauCeti.RealProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex`), and on such
a line `f` is at most the largest of these weights `j`. So the `m`-skeleton lies in `{f ≤ m}`
and the `(m - 1)`-skeleton in `{f ≤ m - 1}`, and for `0 ≤ ε ≤ 1` the homeomorphism is a map of
pairs from the skeletal pair `(Xᵐ, Xᵐ⁻¹)` to the sublevel pair
(`TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap`).

**It induces isomorphisms on relative homology.** For `0 < ε < 1` both of its components are
homotopy equivalences: the sublevel `{f ≤ c}` with `k ≤ c < k + 1` deformation retracts onto the
image of the `k`-skeleton
(`TauCeti.exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real`), which
applies to `c = m + ε` and, for `m ≥ 1`, to `c = m - ε`; for `m = 0` both subspaces are empty. By
the five lemma (`TauCeti.TopPair.isIso_singularHomologyMap_of_homotopyEquiv`) the map of pairs
induces isomorphisms `Hₖ(Xᵐ, Xᵐ⁻¹; R) ≅ Hₖ({f ≤ m + ε}, {f ≤ m - ε}; R)` in every degree `k`
(`TauCeti.RealProjectiveSpace.isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`). In
degree `m` this identifies the cellular chain group of the CW structure with the Morse relative
homology of the critical level. Being induced by a map of pairs of spaces, this identification
involves no choice of generators of the two groups.

## Main results

All in the namespace `TauCeti.RealProjectiveSpace`:

* `projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`: the skeleton
  `skeletonLT k` of `ℝℙⁿ` lies in the sublevel `{f ≤ c}` when every `j < k` has `j ≤ c`.
* `projectiveMomentSkeletonPairMap`: the skeletal pair `(Xᵐ, Xᵐ⁻¹)` maps into the sublevel pair
  `({f ≤ m + ε}, {f ≤ m - ε})` for `0 ≤ ε ≤ 1`.
* `isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`: for `0 < ε < 1` this map induces
  isomorphisms on relative singular homology in every degree.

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

/-- **The skeletal pair of `ℝℙⁿ` in the sublevel pair.** For `0 ≤ ε ≤ 1`, the homeomorphism
`TauCeti.RealProjectiveSpace.homeomorphProjectivization` as a map of pairs from the skeletal pair
`(Xᵐ, Xᵐ⁻¹)` of the standard CW structure on `ℝℙⁿ` to the sublevel pair
`({f ≤ m + ε}, {f ≤ m - ε})` of the moment function with the standard weights: the `m`-skeleton
lies in `{f ≤ m}` and the `(m - 1)`-skeleton in `{f ≤ m - 1}`, by
`projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`. -/
def projectiveMomentSkeletonPairMap (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    skeletonPair (univ : Set (RealProjectiveSpace n)) m ⟶
      sublevelPair (projectiveMomentFunction ℝ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
        (a := (m : ℝ) - ε) (b := (m : ℝ) + ε) (by linarith) :=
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
homeomorphism `TauCeti.RealProjectiveSpace.homeomorphProjectivization`. -/
theorem coe_projectiveMomentSkeletonPairMap_fst_apply (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (x : skeletonLT (univ : Set (RealProjectiveSpace n)) ((m + 1 : ℕ) : ℕ∞)) :
    (TopPair.Hom.fst (projectiveMomentSkeletonPairMap m hε hε₁) x).val =
      homeomorphProjectivization n x := by
  simp only [projectiveMomentSkeletonPairMap, TopPair.ofInclusionMap_fst_apply,
    ContinuousMap.coe_mk]

/-- On the subspaces, `TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` is the
homeomorphism `TauCeti.RealProjectiveSpace.homeomorphProjectivization`. -/
theorem coe_projectiveMomentSkeletonPairMap_snd_apply (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (x : skeletonLT (univ : Set (RealProjectiveSpace n)) (m : ℕ∞)) :
    (TopPair.Hom.snd (projectiveMomentSkeletonPairMap m hε hε₁) x).val =
      homeomorphProjectivization n x := by
  simp only [projectiveMomentSkeletonPairMap, TopPair.ofInclusionMap_snd_apply,
    ContinuousMap.coe_mk]

/-- The `(m - 1)`-skeleton of `ℝℙⁿ` is homotopy equivalent to the sublevel `{f ≤ m - ε}` through
the homeomorphism `TauCeti.RealProjectiveSpace.homeomorphProjectivization`, for `0 < ε ≤ 1`. For
`m = 0` both are empty. -/
private theorem exists_homotopyEquiv_skeletonLT_sublevel_sub (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ e : (skeletonLT (univ : Set (RealProjectiveSpace n)) (m : ℕ∞) :
          Set (RealProjectiveSpace n)) ≃ₕ
        {x : ℙ ℝ (Fin (n + 1) → ℝ) |
          projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ (m : ℝ) - ε},
      ∀ x, (e x : ℙ ℝ (Fin (n + 1) → ℝ)) = homeomorphProjectivization n x := by
  cases m with
  | zero =>
    have : IsEmpty (skeletonLT (univ : Set (RealProjectiveSpace n)) ((0 : ℕ) : ℕ∞) :
        Set (RealProjectiveSpace n)) := by
      rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty]
      infer_instance
    have : IsEmpty {x : ℙ ℝ (Fin (n + 1) → ℝ) |
        projectiveMomentFunction ℝ (fun i ↦ ((i : ℕ) : ℝ)) x ≤ ((0 : ℕ) : ℝ) - ε} :=
      ⟨fun x ↦ by
        have := le_projectiveMomentFunction (𝕜 := ℝ) (w := fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
          (c := 0) (fun i ↦ Nat.cast_nonneg _) x
        have := x.property
        simp only [mem_ofPred_eq, Nat.cast_zero] at this
        linarith⟩
    exact ⟨Homeomorph.empty.toHomotopyEquiv, isEmptyElim⟩
  | succ m =>
    exact exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real
      (by push_cast; linarith) (by push_cast; linarith)

/-- **The cellular chains of `ℝℙⁿ` are the Morse relative homology of the moment function.** For
`0 < ε < 1`, the inclusion `TauCeti.RealProjectiveSpace.projectiveMomentSkeletonPairMap` of the
skeletal pair `(Xᵐ, Xᵐ⁻¹)` of the standard CW structure on `ℝℙⁿ` into the sublevel pair
`({f ≤ m + ε}, {f ≤ m - ε})` of the moment function induces isomorphisms on relative singular
homology in every degree `k`, with coefficients in any abelian category with coproducts. In degree
`m` the source is the cellular chain group `TauCeti.cellularChainGroup`. Both components of the map
are homotopy equivalences, since each sublevel deformation retracts onto the image of a skeleton. -/
theorem isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε < 1) {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{0} A] (R : A)
    (k : ℕ) :
    IsIso ((skeletonPair (univ : Set (RealProjectiveSpace n)) m).singularHomologyMap
      (projectiveMomentSkeletonPairMap m hε.le hε₁.le) R k) := by
  obtain ⟨e₁, he₁⟩ :=
    exists_homotopyEquiv_skeletonLT_sublevel_projectiveMomentFunction_natCast_real (n := n)
      (c := (m : ℝ) + ε) (m := m) (by linarith) (by linarith)
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_skeletonLT_sublevel_sub (n := n) m hε hε₁.le
  refine TopPair.isIso_singularHomologyMap_of_homotopyEquiv _ e₁ e₂ ?_ ?_ R k
  · ext x : 2
    exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_fst_apply m hε.le hε₁.le x).trans
      (he₁ x).symm)
  · ext x : 2
    exact Subtype.ext ((coe_projectiveMomentSkeletonPairMap_snd_apply m hε.le hε₁.le x).trans
      (he₂ x).symm)

end TauCeti.RealProjectiveSpace
