/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.EntryFamily
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.NumberTheory.Height.Adelic.GeneralLinear
public import TauCeti.Topology.Algebra.Group.Height
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Heights on the adelic points of an affine group

Let `G = Spec H` be an affine group scheme over a number field `K` and let `r : G → GL_n` be a
representation, given by its coordinate morphism `φ : O(GL_n) ⟶ H`. The **height** of an adelic
point `x ∈ G(𝔸_K)` with respect to `r` is

`‖x‖_r = ∏_w (∑ |r(x)_{ij}|_w ^ 2 + ∑ |r(x⁻¹)_{ij}|_w ^ 2) ^ (mult w / 2)
  * ∏_v max (|r(x)_{ij}|_v, |r(x⁻¹)_{ij}|_v)`,

the product over all places of the local norms of `r ⊕ r^∨`, with `r^∨` the dual representation
(`TauCeti.AdelicPoints.height_eq`); for `n = 0` it is `1`. The absolute values are normalised as in
the product formula: `|·|_w` is raised to the power `mult w = [K_w : ℝ]`, and `|π_v|_v = (N v)⁻¹`.

The height is continuous, at least `1`, submultiplicative and invariant under inversion. When `r` is
a closed immersion, that is when `φ` is surjective, its sublevel sets are compact, only finitely
many rational points have height at most `t`, and it dominates the height of every other
representation up to a constant and a power. No reductivity or connectedness of `G` is assumed.

## Main definitions

* `TauCeti.AdelicPoints.height`: the height `‖·‖_r` on `G(𝔸_K)`.
* `TauCeti.AdelicPoints.groupHeight`: the same function as a height on the topological group
  `G(𝔸_K)` in the sense of `TauCeti.GroupHeight`.

## Main results

* `TauCeti.AdelicPoints.height_mul_le`, `TauCeti.AdelicPoints.height_inv`.
* `TauCeti.AdelicPoints.height_le_of_finiteProjection_eq_one`: replacing the finite component by `1`
  does not increase the height.
* `TauCeti.AdelicPoints.isCompact_setOf_height_le`: heights of closed immersions are proper.
* `TauCeti.AdelicPoints.bddAbove_range_height_iff`: the height of a closed immersion is bounded
  exactly when `G(𝔸_K)` is compact.
* `TauCeti.AdelicPoints.finite_setOf_height_diagonal_le`: finiteness of the rational points of
  bounded height.
* `TauCeti.AdelicPoints.exists_ncard_setOf_height_diagonal_le`: their number is bounded by a
  polynomial in the bound.
* `TauCeti.AdelicPoints.exists_localHeight_le`: the local polynomial comparison, with a constant `1`
  at almost all finite places.
* `TauCeti.AdelicPoints.exists_adelicTupleHeight_apply_le`: regular functions grow at most
  polynomially in the height of a closed immersion.
* `TauCeti.AdelicPoints.exists_height_le`: the comparison `‖x‖_{r'} ≤ C ‖x‖_r ^ N`.
* `TauCeti.AdelicPoints.exists_forall_mem_height_mul_le`: multiplication by a compact set changes
  the height by a bounded factor.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §13, p. 70, which
  uses the height of a matrix group over `ℚ`.
-/

public section

open Function IsDedekindDomain NumberField Topology WithConv
open TauCeti.GeneralLinear TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.AdelicPoints

variable {K : Type*} [Field K] [NumberField K] {H : Type*} [CommRing H] [HopfAlgebra K H] {n m : ℕ}

/-- The **height** on `G(𝔸_K)` with respect to the representation `r : G → GL_n` with coordinate
morphism `φ`: the dual-augmented height of the adelic matrix `r(x)`. -/
noncomputable def height (φ : coordinateHopfAlgebra K n →ₐc[K] H) (x : AdelicPoints (𝓞 K) K H) :
    ℝ :=
  (pointsMulEquiv n (BialgHom.mapDomain φ x)).dualAugmentedHeight

variable (φ : coordinateHopfAlgebra K n →ₐc[K] H)

theorem height_def (x : AdelicPoints (𝓞 K) K H) :
    height φ x = (pointsMulEquiv n (BialgHom.mapDomain φ x)).dualAugmentedHeight := (rfl)

/-- The height as the height of the tuple of the entries of `r(x)` and `r(x)⁻¹`. -/
theorem height_eq_adelicTupleHeight (x : AdelicPoints (𝓞 K) K H) :
    height φ x = adelicTupleHeight (pointsMulEquiv n (BialgHom.mapDomain φ x)).entriesAndInv :=
  Matrix.GeneralLinearGroup.dualAugmentedHeight_def _

/-- **The defining formula of the height in positive rank**, with no lower bound imposed on the
local factors. -/
theorem height_eq [NeZero n] (x : AdelicPoints (𝓞 K) K H) :
    height φ x =
      (∏ w : InfinitePlace K,
        √(∑ s, ‖((pointsMulEquiv n (BialgHom.mapDomain φ x)).entriesAndInv s).1 w‖ ^ 2) ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          ‖fun s ↦ ((pointsMulEquiv n (BialgHom.mapDomain φ x)).entriesAndInv s).2 v‖ :=
  Matrix.GeneralLinearGroup.dualAugmentedHeight_eq _

theorem one_le_height (x : AdelicPoints (𝓞 K) K H) : 1 ≤ height φ x :=
  Matrix.GeneralLinearGroup.one_le_dualAugmentedHeight _

theorem height_pos (x : AdelicPoints (𝓞 K) K H) : 0 < height φ x :=
  one_pos.trans_le (one_le_height φ x)

/-- The height with respect to a representation of rank zero is `1`. -/
@[simp]
theorem height_of_rank_zero (φ : coordinateHopfAlgebra K 0 →ₐc[K] H) (x : AdelicPoints (𝓞 K) K H) :
    height φ x = 1 :=
  Matrix.GeneralLinearGroup.dualAugmentedHeight_of_isEmpty _

/-- The identity has height `√(2 n) ^ [K : ℚ]` for a representation of positive rank `n`. -/
@[simp]
theorem height_one [NeZero n] :
    height φ (1 : AdelicPoints (𝓞 K) K H) = √(2 * n) ^ Module.finrank ℚ K := by
  rw [height, map_one, map_one, Matrix.GeneralLinearGroup.dualAugmentedHeight_one, Fintype.card_fin]

/-- **The height is invariant under inversion.** -/
@[simp]
theorem height_inv (x : AdelicPoints (𝓞 K) K H) : height φ x⁻¹ = height φ x := by
  rw [height, map_inv, map_inv, Matrix.GeneralLinearGroup.dualAugmentedHeight_inv, height]

/-- **The height is submultiplicative.** -/
theorem height_mul_le (x y : AdelicPoints (𝓞 K) K H) :
    height φ (x * y) ≤ height φ x * height φ y := by
  simp only [height, map_mul]
  exact Matrix.GeneralLinearGroup.dualAugmentedHeight_mul_le _ _

/-- **Replacing the finite component by `1` does not increase the height.** -/
theorem height_le_of_finiteProjection_eq_one {x y : AdelicPoints (𝓞 K) K H}
    (hinf : infiniteProjection (𝓞 K) K H x = infiniteProjection (𝓞 K) K H y)
    (hfin : finiteProjection (𝓞 K) K H x = 1) : height φ x ≤ height φ y := by
  refine Matrix.GeneralLinearGroup.dualAugmentedHeight_le_of_map_snd_eq_one ?_ ?_
  · rw [← pointsMulEquiv_infiniteProjection, ← pointsMulEquiv_infiniteProjection,
      infiniteProjection_def, ← BialgHom.mapDomain_mapValue_apply,
      ← BialgHom.mapDomain_mapValue_apply, ← infiniteProjection_def, hinf]
  · rw [← pointsMulEquiv_finiteProjection, finiteProjection_def,
      ← BialgHom.mapDomain_mapValue_apply, ← finiteProjection_def, hfin, map_one, map_one]

/-- **The height is continuous.** -/
@[fun_prop]
theorem continuous_height : Continuous (height φ : AdelicPoints (𝓞 K) K H → ℝ) := by
  simp only [funext (height_eq_adelicTupleHeight φ), entriesAndInv_pointsMulEquiv_mapDomain]
  exact continuous_adelicTupleHeight.comp <|
    continuous_pi fun s ↦ PointTopology.continuous_eval_ofConv _

/-- **The height as a height on the topological group** `G(𝔸_K)`. -/
noncomputable def groupHeight : GroupHeight (AdelicPoints (𝓞 K) K H) where
  toFun := height φ
  continuous' := continuous_height φ
  one_le' := one_le_height φ
  exists_mul_le' := ⟨1, fun x y ↦ by simpa only [one_mul] using height_mul_le φ x y⟩
  exists_inv_le' := ⟨1, 1, fun x ↦ by rw [height_inv, one_mul, pow_one]⟩

@[simp]
theorem coe_groupHeight : ⇑(groupHeight φ) = height φ :=
  (rfl)

/-! ### Multiplication by a compact set -/

/-- **Multiplication by a compact set changes the height by a bounded factor**, on either side. -/
theorem exists_forall_mem_height_mul_le {C : Set (AdelicPoints (𝓞 K) K H)} (hC : IsCompact C) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ k ∈ C, ∀ x,
      (height φ (k * x) ≤ c * height φ x ∧ height φ x ≤ c * height φ (k * x)) ∧
        height φ (x * k) ≤ c * height φ x ∧ height φ x ≤ c * height φ (x * k) := by
  obtain ⟨c, hc⟩ := hC.bddAbove_image (continuous_height φ).continuousOn
  have hk (k) (hk : k ∈ C) : height φ k ≤ max c 1 :=
    (hc (Set.mem_image_of_mem _ hk)).trans (le_max_left _ _)
  refine ⟨max c 1, le_max_right _ _, fun k hkC x ↦ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact (height_mul_le φ k x).trans (by gcongr; exacts [(height_pos φ x).le, hk k hkC])
  · calc height φ x = height φ (k⁻¹ * (k * x)) := by rw [inv_mul_cancel_left]
      _ ≤ height φ k⁻¹ * height φ (k * x) := height_mul_le φ _ _
      _ ≤ _ := by rw [height_inv]; gcongr; exacts [(height_pos φ _).le, hk k hkC]
  · rw [mul_comm]
    exact (height_mul_le φ x k).trans (by gcongr; exacts [(height_pos φ x).le, hk k hkC])
  · calc height φ x = height φ (x * k * k⁻¹) := by rw [mul_inv_cancel_right]
      _ ≤ height φ (x * k) * height φ k⁻¹ := height_mul_le φ _ _
      _ ≤ _ := by rw [height_inv, mul_comm]; gcongr; exacts [(height_pos φ _).le, hk k hkC]

/-! ### Properness -/

variable {φ}

/-- **The height of a closed immersion is proper**: the adelic points of height at most `t` form a
compact set. -/
theorem isCompact_setOf_height_le (hφ : Surjective φ) (t : ℝ) :
    IsCompact {x : AdelicPoints (𝓞 K) K H | height φ x ≤ t} := by
  simp only [height_eq_adelicTupleHeight]
  exact (isClosedEmbedding_entriesAndInv_mapDomain hφ).isCompact_preimage
    (isCompact_setOf_adelicTupleHeight_le t)

/-- The height of a closed immersion is bounded exactly when the group of adelic points is
compact. -/
theorem bddAbove_range_height_iff (hφ : Surjective φ) :
    BddAbove (Set.range (height φ)) ↔ CompactSpace (AdelicPoints (𝓞 K) K H) := by
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨?_⟩, fun _ ↦ (isCompact_range (continuous_height φ)).bddAbove⟩
  rw [← (Set.eq_univ_of_forall fun x ↦ ht (Set.mem_range_self x) :
    {x : AdelicPoints (𝓞 K) K H | height φ x ≤ t} = Set.univ)]
  exact isCompact_setOf_height_le hφ t

/-- If the group of infinite points `G(K_∞)` is not compact, the height of a closed immersion is
unbounded. -/
theorem not_bddAbove_range_height (hφ : Surjective φ) [NoncompactSpace (InfinitePoints K H)] :
    ¬ BddAbove (Set.range (height φ)) := by
  rw [bddAbove_range_height_iff hφ]
  intro _
  exact not_compactSpace_iff.2 ‹_› <|
    (isOpenQuotientMap_infiniteProjection (R := 𝓞 K)).surjective.compactSpace
      continuous_infiniteProjection

/-- The height of a rational point is the height of the tuple of the entries of `r(γ)` and
`r(γ)⁻¹`. -/
theorem height_diagonal (φ : coordinateHopfAlgebra K n →ₐc[K] H) (γ : WithConv (H →ₐ[K] K)) :
    height φ (diagonal (𝓞 K) K H γ) =
      adelicTupleHeight (algebraMap K 𝔸[K] ∘ fun s ↦ γ.ofConv (entryFamily φ s)) := by
  rw [height_eq_adelicTupleHeight, entriesAndInv_pointsMulEquiv_mapDomain]
  simp only [comp_def, diagonal_apply_apply]

/-- **Finitely many rational points of bounded height.** For a closed immersion `r`, only finitely
many `γ ∈ G(K)` satisfy `‖γ‖_r ≤ t`. -/
theorem finite_setOf_height_diagonal_le (hφ : Surjective φ) (t : ℝ) :
    {γ : WithConv (H →ₐ[K] K) | height φ (diagonal (𝓞 K) K H γ) ≤ t}.Finite := by
  simp only [height_diagonal]
  exact (finite_setOf_adelicTupleHeight_le (K := K) t).preimage
    (injective_apply_entryFamily hφ).injOn

/-- **Counting rational points of bounded height.** For a closed immersion `r`, the number of
`γ ∈ G(K)` with `‖γ‖_r ≤ t` is bounded by a polynomial in `t`, for `t ≥ 1`. -/
theorem exists_ncard_setOf_height_diagonal_le (hφ : Surjective φ) :
    ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, 1 ≤ t →
      ({γ : WithConv (H →ₐ[K] K) | height φ (diagonal (𝓞 K) K H γ) ≤ t}.ncard : ℝ) ≤
        C * t ^ N := by
  obtain ⟨C, N, h⟩ := exists_ncard_setOf_adelicTupleHeight_le K (Fin n × Fin n ⊕ Fin n × Fin n)
  refine ⟨C, N, fun t ht ↦ le_trans ?_ (h t ht)⟩
  simp only [height_diagonal]
  exact Nat.cast_le.2 <| Set.ncard_le_ncard_of_injOn
    (fun (γ : WithConv (H →ₐ[K] K)) s ↦ γ.ofConv (entryFamily φ s)) (fun _ hγ ↦ hγ)
    (injective_apply_entryFamily hφ).injOn (finite_setOf_adelicTupleHeight_le t)

/-! ### Comparison of two representations -/

/-- **Local polynomial comparison.** Let `r : G → GL_n` be a closed immersion and `r' : G → GL_m` a
representation. There are an exponent `N ≥ 1` and constants, at least `1` and equal to `1` at almost
all finite places, such that at every place the local height with respect to `r'` is at most the
constant times the `N`-th power of the local height with respect to `r`. Both local heights use the
entries of the matrix and of its inverse. -/
theorem exists_localHeight_le (hφ : Surjective φ) (ψ : coordinateHopfAlgebra K m →ₐc[K] H) :
    ∃ N : ℕ, 1 ≤ N ∧
      (∃ c : HeightOneSpectrum (𝓞 K) → ℝ, (∀ v, 1 ≤ c v) ∧ HasFiniteMulSupport c ∧
        ∀ v (x : LocalPoints (𝓞 K) K H v),
          supLocalHeight (pointsMulEquiv m (BialgHom.mapDomain ψ x)).entriesAndInv ≤
            c v * supLocalHeight (pointsMulEquiv n (BialgHom.mapDomain φ x)).entriesAndInv ^ N) ∧
      ∃ c : InfinitePlace K → ℝ, (∀ w, 1 ≤ c w) ∧
        ∀ w (x : InfiniteLocalPoints K H w),
          euclideanLocalHeight (pointsMulEquiv m (BialgHom.mapDomain ψ x)).entriesAndInv ^ w.mult ≤
            c w * (euclideanLocalHeight
              (pointsMulEquiv n (BialgHom.mapDomain φ x)).entriesAndInv ^ w.mult) ^ N := by
  obtain ⟨p, N, hN1, hN, hp⟩ := exists_entriesAndInv_mapDomain_eq_aeval hφ ψ
  obtain ⟨c, hc1, hcfin, hc⟩ := exists_supLocalHeight_aeval_le hN
  refine ⟨N, hN1, ⟨c, hc1, hcfin, fun v x ↦ ?_⟩,
    fun w ↦ (1 + ∑ s, ‖algebraMap K w.Completion (coeffFamily p s)‖) ^ w.mult,
    fun w ↦ one_le_pow₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)),
    fun w x ↦ ?_⟩
  · rw [hp x]
    exact hc v _
  · rw [hp x, pow_right_comm, ← mul_pow]
    exact pow_le_pow_left₀ (euclideanLocalHeight_pos _).le (euclideanLocalHeight_aeval_le hN _) _

/-- **Regular functions grow at most polynomially.** Let `r : G → GL_n` be a closed immersion and
let `h` be a finite family of elements of the coordinate ring. There are `C, N ≥ 1` such that the
height of the tuple of adeles `(h j (x))_j` is at most `C ‖x‖_r ^ N` for every `x ∈ G(𝔸_K)`. -/
theorem exists_adelicTupleHeight_apply_le (hφ : Surjective φ) {κ : Type*} [Fintype κ] (h : κ → H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ x : AdelicPoints (𝓞 K) K H,
      adelicTupleHeight (fun j ↦ x.ofConv (h j)) ≤ C * height φ x ^ N := by
  obtain ⟨p, N, hN1, hN, hp⟩ := exists_apply_eq_aeval_entriesAndInv hφ h
  obtain ⟨C, hC1, hC⟩ := exists_adelicTupleHeight_aeval_le hN
  refine ⟨C, hC1, N, hN1, fun x ↦ ?_⟩
  rw [height_eq_adelicTupleHeight, hp x]
  exact hC _

/-- **Comparison of heights.** Let `r : G → GL_n` be a closed immersion and `r' : G → GL_m` a
representation. There are `C, N ≥ 1` with `‖x‖_{r'} ≤ C ‖x‖_r ^ N` for every `x ∈ G(𝔸_K)`. When `r'`
is a closed immersion too, exchanging the two gives the converse comparison. -/
theorem exists_height_le (hφ : Surjective φ) (ψ : coordinateHopfAlgebra K m →ₐc[K] H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ x : AdelicPoints (𝓞 K) K H, height ψ x ≤ C * height φ x ^ N := by
  simpa only [height_eq_adelicTupleHeight ψ, entriesAndInv_pointsMulEquiv_mapDomain] using
    exists_adelicTupleHeight_apply_le hφ (entryFamily ψ)

end TauCeti.AdelicPoints
