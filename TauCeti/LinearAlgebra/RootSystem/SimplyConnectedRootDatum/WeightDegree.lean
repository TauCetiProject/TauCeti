/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Height
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.KostantForm

/-!
# The height degree of pinned integral weights

The pinned rational root system of a valid Dynkin type has the simple roots as a basis of its
weight space. Summing the coordinates in this basis gives a rational-valued degree on integral
weights. This file packages that functional as `TauCeti.DynkinType.weightDegree` and identifies
its value on the weights of Geck's defining representation.

On the coordinate indexed by a root `alpha`, `TauCeti.DynkinType.geckWeight` is the vector of
Cartan pairings of `alpha` against the numbered simple coroots. In the pinned fundamental-weight
coordinates this is the root itself. Its degree is therefore the height of `alpha`; in particular,
it is positive on every positive root and sends each simple-root Cartan row to one. These are the
facts needed to order a finite weight basis so that positive root subgroups act by upper
unitriangular matrices, the triangular input to the Borel component of a pinning.

## Main definitions

* `TauCeti.DynkinType.weightDegree`: the simple-root height functional on integral weights.

## Main results

* `TauCeti.DynkinType.weightDegree_geckWeight_inr`: the degree of a root coordinate is its root
  height.
* `TauCeti.DynkinType.weightDegree_geckWeight_inr_pos`: positive-root coordinates have positive
  degree.
* `TauCeti.DynkinType.weightDegree_root_pos_iff`, `TauCeti.DynkinType.weightDegree_root_neg_iff`:
  a root has positive, respectively negative, degree exactly when it is positive, respectively
  negative; `TauCeti.DynkinType.neg_weightDegree_root_pos_iff` restates the second for the
  negated degree.
* `TauCeti.DynkinType.exists_forall_pos_imp_pos_and_neg`: if a degree is not positive on a root,
  some degree is negative on it and still positive on the roots on which the given one is.
* `TauCeti.DynkinType.max_lt_degree_of_root_eq_nsmul_add`: for any degree, a root `jα + kβ` with
  `j, k > 0` and `α`, `β` of positive degree has larger degree than both.
* `TauCeti.DynkinType.mem_of_root_eq_nsmul_add_of_degree`: a set of roots of positive degree that
  contains, with a root, every root of larger degree is closed under positive combinations.
* `TauCeti.DynkinType.weightDegree_cartanMatrix_row`: every simple-root Cartan row has degree one.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Sections 10 and 26.
* R. W. Carter, *Simple Groups of Lie Type*, Sections 4.4 and 8.2.
-/

public section

namespace TauCeti.DynkinType

noncomputable section

variable (t : DynkinType) (ht : t.Valid)

/-- **The simple-root height degree on integral weights of a valid Dynkin type.** An integral
weight is first read in the rational weight space, then evaluated by the linear extension of root
height from the pinned simple-root basis. -/
def weightDegree : (Fin t.rank → ℤ) →+ ℚ :=
  (heightLinearMap (t.rationalRootSystem ht) (t.rationalBase ht)).toAddMonoidHom.comp
    (AddMonoidHom.piMap fun _ ↦ Int.castAddHom ℚ)

/-- The weight degree is obtained by casting an integral weight to the rational weight space and
applying the height functional there. -/
theorem weightDegree_apply (μ : Fin t.rank → ℤ) :
    t.weightDegree ht μ = heightLinearMap (t.rationalRootSystem ht) (t.rationalBase ht)
      (fun i ↦ (μ i : ℚ)) :=
  (rfl)

/-- The degree of an integral root is its height relative to the pinned base. -/
@[simp]
theorem weightDegree_root (γ : Fin t.numRoots) :
    t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ) =
      ((t.rationalBase ht).height γ : ℚ) := by
  simp only [weightDegree_apply, ← root_rationalRootSystem, heightLinearMap_root]

/-- Every positive root has strictly positive weight degree. -/
theorem weightDegree_root_pos {γ : Fin t.numRoots}
    (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    0 < t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ) := by
  rw [weightDegree_root]
  exact_mod_cast lt_of_lt_of_le Int.zero_lt_one
    (one_le_height_of_mem_posRoots (t.rationalRootSystem ht) (t.rationalBase ht) hγ)

/-- Every negative root has strictly negative weight degree. -/
theorem weightDegree_root_neg {γ : Fin t.numRoots}
    (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ) < 0 := by
  rw [weightDegree_root]
  exact_mod_cast height_neg_of_mem_negRoots (t.rationalRootSystem ht) (t.rationalBase ht) hγ

/-- A root has positive weight degree exactly when it is positive. -/
theorem weightDegree_root_pos_iff {γ : Fin t.numRoots} :
    0 < t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ) ↔
      γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
  ⟨fun h => (mem_posRoots_or_mem_negRoots _ _ γ).resolve_right fun hγ =>
    (t.weightDegree_root_neg ht hγ).not_gt h, t.weightDegree_root_pos ht⟩

/-- A root has negative weight degree exactly when it is negative. -/
theorem weightDegree_root_neg_iff {γ : Fin t.numRoots} :
    t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ) < 0 ↔
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
  ⟨fun h => (mem_posRoots_or_mem_negRoots _ _ γ).resolve_left fun hγ =>
    (t.weightDegree_root_pos ht hγ).not_gt h, t.weightDegree_root_neg ht⟩

/-- No root has weight degree zero. -/
theorem weightDegree_root_ne_zero (γ : Fin t.numRoots) :
    t.weightDegree ht ((t.simplyConnectedRootDatum ht).root γ) ≠ 0 :=
  (mem_posRoots_or_mem_negRoots _ _ γ).elim (fun h ↦ (t.weightDegree_root_pos ht h).ne')
    fun h ↦ (t.weightDegree_root_neg ht h).ne

/-- **A degree can be made negative on a root on which it is not positive.** For a degree on the
weights and a root `γ` on which it is not positive, there is a degree which is negative on `γ` and
still positive on every root on which the given one is positive. -/
theorem exists_forall_pos_imp_pos_and_neg (degree : (Fin t.rank → ℤ) →+ ℚ) {γ : Fin t.numRoots}
    (hγ : degree ((t.simplyConnectedRootDatum ht).root γ) ≤ 0) :
    ∃ degree' : (Fin t.rank → ℤ) →+ ℚ,
      (∀ δ, 0 < degree ((t.simplyConnectedRootDatum ht).root δ) →
        0 < degree' ((t.simplyConnectedRootDatum ht).root δ)) ∧
      degree' ((t.simplyConnectedRootDatum ht).root γ) < 0 := by
  -- Add a large multiple of the given degree to the height or its negative.
  obtain ⟨f, hf⟩ : ∃ f : (Fin t.rank → ℤ) →+ ℚ, f ((t.simplyConnectedRootDatum ht).root γ) < 0 :=
    (t.weightDegree_root_ne_zero ht γ).lt_or_gt.elim (⟨_, ·⟩)
      fun h ↦ ⟨-t.weightDegree ht, neg_neg_of_pos h⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ δ, 0 < degree ((t.simplyConnectedRootDatum ht).root δ) →
      -f ((t.simplyConnectedRootDatum ht).root δ) <
        n * degree ((t.simplyConnectedRootDatum ht).root δ) :=
    (Filter.eventually_all.mpr fun δ ↦ Filter.eventually_imp_distrib_left.mpr fun hδ ↦
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ).eventually_gt_atTop _).exists
  refine ⟨n • degree + f, fun δ hδ ↦ ?_, ?_⟩
  · simpa [nsmul_eq_mul] using neg_lt_iff_pos_add.mp (hn δ hδ)
  · simpa [nsmul_eq_mul] using add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hγ) hf

variable {t ht}

/-- For roots `α`, `β` of positive degree, a root `δ = jα + kβ` with `j, k > 0` has degree larger
than those of `α` and `β`. -/
theorem max_lt_degree_of_root_eq_nsmul_add (degree : (Fin t.rank → ℤ) →+ ℚ)
    {α β δ : Fin t.numRoots} {j k : ℕ}
    (hα : 0 < degree ((t.simplyConnectedRootDatum ht).root α))
    (hβ : 0 < degree ((t.simplyConnectedRootDatum ht).root β)) (hj : 0 < j) (hk : 0 < k)
    (hδ : (t.rationalRootSystem ht).root δ =
      j • (t.rationalRootSystem ht).root α + k • (t.rationalRootSystem ht).root β) :
    max (degree ((t.simplyConnectedRootDatum ht).root α))
        (degree ((t.simplyConnectedRootDatum ht).root β)) <
      degree ((t.simplyConnectedRootDatum ht).root δ) := by
  have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rw [(t.root_rationalRootSystem_eq_nsmul_add_nsmul_iff ht α β δ j k).mp hδ, map_add, map_nsmul,
    map_nsmul, nsmul_eq_mul, nsmul_eq_mul, max_lt_iff]
  constructor <;> nlinarith

/-- A set of roots of positive degree that contains, with a root, every root of larger degree is
closed under sums with positive coefficients. -/
theorem mem_of_root_eq_nsmul_add_of_degree {S : Set (Fin t.numRoots)}
    (degree : (Fin t.rank → ℤ) →+ ℚ)
    (hS₀ : ∀ γ ∈ S, 0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    (hS : ∀ γ ∈ S, ∀ δ, degree ((t.simplyConnectedRootDatum ht).root γ) <
      degree ((t.simplyConnectedRootDatum ht).root δ) → δ ∈ S) :
    ∀ α ∈ S, ∀ β ∈ S, ∀ (δ : Fin t.numRoots) (j k : ℕ), 0 < j → 0 < k →
      (t.rationalRootSystem ht).root δ =
        j • (t.rationalRootSystem ht).root α + k • (t.rationalRootSystem ht).root β → δ ∈ S :=
  fun α hα β hβ δ _ _ hj hk h ↦ hS β hβ δ <| (le_max_right _ _).trans_lt <|
    max_lt_degree_of_root_eq_nsmul_add degree (hS₀ α hα) (hS₀ β hβ) hj hk h

variable (t ht)

/-- A root has positive degree for the negated weight degree exactly when it is negative. -/
theorem neg_weightDegree_root_pos_iff {γ : Fin t.numRoots} :
    0 < (-t.weightDegree ht) ((t.simplyConnectedRootDatum ht).root γ) ↔
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [neg_apply, neg_pos]
  exact t.weightDegree_root_neg_iff ht

/-- The integral weight of a root coordinate in Geck's representation, cast to `ℚ`, is the
corresponding root of the pinned rational root system. -/
theorem intCast_geckWeight_inr (k : Fin t.numRoots) :
    (fun i ↦ (t.geckWeight ht (Sum.inr k) i : ℚ)) =
      (t.rationalRootSystem ht).root k := by
  ext i
  calc
    (t.geckWeight ht (Sum.inr k) i : ℚ) =
        (t.rationalRootSystem ht).pairing k (t.simpleIndex ht i) := by
      simpa only [geckWeight_inr, coe_simpleSupportEquiv, eq_intCast] using
        (t.rationalRootSystem ht).algebraMap_pairingIn ℤ k (t.simpleSupportEquiv ht i)
    _ = (t.rationalRootSystem ht).root k i := by
      simp only [← RootPairing.root_coroot_eq_pairing, toLinearMap_rationalRootSystem,
        coroot_rationalRootSystem_simpleIndex, dotProduct_single, mul_one]

/-- The degree of a root coordinate in Geck's defining representation is the height of that root
relative to the pinned base. -/
@[simp]
theorem weightDegree_geckWeight_inr (k : Fin t.numRoots) :
    t.weightDegree ht (t.geckWeight ht (Sum.inr k)) =
      ((t.rationalBase ht).height k : ℚ) := by
  rw [weightDegree_apply, intCast_geckWeight_inr, heightLinearMap_root]

/-- A positive-root coordinate in Geck's defining representation has positive degree. -/
theorem weightDegree_geckWeight_inr_pos {k : Fin t.numRoots}
    (hk : k ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    0 < t.weightDegree ht (t.geckWeight ht (Sum.inr k)) := by
  rw [weightDegree_geckWeight_inr, ← weightDegree_root]
  exact t.weightDegree_root_pos ht hk

/-- A Cartan-support coordinate in Geck's defining representation has weight zero, hence degree
zero. -/
@[simp]
theorem weightDegree_geckWeight_inl (x : (t.rationalBase ht).support) :
    t.weightDegree ht (t.geckWeight ht (Sum.inl x)) = 0 := by
  have hzero : t.geckWeight ht (Sum.inl x) = 0 := by
    funext i
    exact geckWeight_inl t ht x i
  rw [hzero, map_zero]

/-- **Every simple-root Cartan row has degree one.** This is the positive-degree input for each
numbered raising generator of the pinned Lie algebra. -/
@[simp]
theorem weightDegree_cartanMatrix_row (i : Fin t.rank) :
    t.weightDegree ht (fun j ↦ t.cartanMatrix i j) = 1 := by
  have hweight : (fun j ↦ t.cartanMatrix i j) =
      t.geckWeight ht (Sum.inr (t.simpleIndex ht i)) := by
    ext j
    simp [pairingIn_simpleIndex]
  have hi := (t.simpleSupportEquiv ht i).property
  rw [coe_simpleSupportEquiv] at hi
  rw [hweight, weightDegree_geckWeight_inr,
    (t.rationalBase ht).height_one_of_mem_support hi]
  simp

/-- Every negative simple-root Cartan row has degree minus one. -/
@[simp]
theorem weightDegree_neg_cartanMatrix_row (i : Fin t.rank) :
    t.weightDegree ht (fun j ↦ -t.cartanMatrix i j) = -1 := by
  rw [← Pi.neg_def, map_neg, weightDegree_cartanMatrix_row]

end

end TauCeti.DynkinType
