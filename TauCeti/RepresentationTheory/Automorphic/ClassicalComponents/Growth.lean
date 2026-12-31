/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Basic

/-!
# Growth of the classical components of an adelic function

Let `f` be a left `Γ`-invariant smooth function of level `J` on `G × D`, and let `t` represent the
double cosets of `D` by the projection of `Γ` and by `J`. Let `K` be a height on `G × D`. This file
compares the growth of `f`, measured by `K`, with the growth of its classical components
`x ↦ f (x, t i)`, measured by the height `x ↦ K (x, 1)` on `G`.

A bound for `f` restricts to a bound for each component with the same exponent, see
`TauCeti.adelicSmoothFunctions.isBigO_slice`. For the converse, a point `p` has to be moved by `Γ`
over one of the representatives, and the height of the new point has to be bounded by a power of the
height of `p`. This is the condition `TauCeti.HasPolynomialReduction`. If it holds, the level is
compact and there are finitely many double cosets, then bounds for the components give a bound for
`f`. The exponent may increase, but by a factor that does not depend on `f`. So moderate growth, and
also uniform moderate growth, that is, one exponent for all derivatives of `f` under the enveloping
algebra, are conditions on the components.

The condition does not hold for every `Γ`. Take `G = ℝˣ` and `D = ℤ` with the trivial level, let `Γ`
consist of the pairs `(2 ^ n, n)`, and let `K (x, n) = max |x| |x|⁻¹ * (1 + |n|)`. There is one
double coset, and its arithmetic group is trivial. The function `f (x, n) = 2 ^ (-n) * x` is
invariant, and its component at `0` is `x`. But `f (1, -n) = 2 ^ n` is not bounded by a power of
`K (1, -n) = 1 + n` for `n ≥ 0`.

## Main definitions

* `TauCeti.HasPolynomialReduction K Γ J t`: every point has a translate by `Γ` over a representative
  with height bounded by a power of the height of the point.

## Main results

* `TauCeti.adelicSmoothFunctions.isBigO_slice`: a bound for the function restricts to its slices.
* `TauCeti.HasPolynomialReduction.of_height_le`: it is enough to bound the height of the element
  of `Γ`.
* `TauCeti.adelicSmoothFunctions.exists_forall_isBigO_of_forall_slice`: bounds for the components
  give a bound for the function.
* `TauCeti.adelicSmoothFunctions.hasModerateGrowth_iff_forall_slice`: moderate growth is a condition
  on the components.
* `TauCeti.adelicSmoothFunctions.mem_uniformModerateGrowth_iff_forall_slice`: uniform moderate
  growth is a condition on the components.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3(ii), p. 195.
-/

public section

noncomputable section

open Asymptotics
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

section Group

variable {G D ι : Type*} [TopologicalSpace G] [Group G] [TopologicalSpace D] [Group D]

/-- Every point `p` of `G × D` has a translate `γ * p` by an element of `Γ` whose finite component
lies in some `t i * J`, and whose height is bounded by a fixed power of the height of `p`. -/
def HasPolynomialReduction (K : GroupHeight (G × D)) (Γ : Subgroup (G × D)) (J : Subgroup D)
    (t : ι → D) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℝ, ∀ p, ∃ i, ∃ γ ∈ Γ, (t i)⁻¹ * (γ.2 * p.2) ∈ J ∧ K (γ * p) ≤ C * K p ^ M

variable {K : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D} {t : ι → D}

theorem hasPolynomialReduction_iff :
    HasPolynomialReduction K Γ J t ↔ ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℝ, ∀ p, ∃ i, ∃ γ ∈ Γ,
      (t i)⁻¹ * (γ.2 * p.2) ∈ J ∧ K (γ * p) ≤ C * K p ^ M :=
  Iff.rfl

/-- It is enough to bound the height of the element of `Γ` that moves `p` over a representative. -/
theorem HasPolynomialReduction.of_height_le {C M : ℝ}
    (h : ∀ p, ∃ i, ∃ γ ∈ Γ, (t i)⁻¹ * (γ.2 * p.2) ∈ J ∧ K γ ≤ C * K p ^ M) :
    HasPolynomialReduction K Γ J t := by
  obtain ⟨A, hA, hmul⟩ := K.exists_mul_le
  refine ⟨max M 0 + 1, by positivity, A * C, fun p ↦ ?_⟩
  obtain ⟨i, γ, hγ, hJ, hle⟩ := h p
  have hC : 0 ≤ C := (pos_of_mul_pos_left ((K.pos γ).trans_le hle)
    (Real.rpow_nonneg (K.nonneg p) M)).le
  refine ⟨i, γ, hγ, hJ, (hmul γ p).trans ?_⟩
  rw [Real.rpow_add_one (K.pos p).ne', mul_assoc, ← mul_assoc C]
  have hp := K.nonneg p
  gcongr
  exact hle.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (K.one_le p) (le_max_left M 0)) hC)

end Group

namespace adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D] {ι : Type*}
  {K : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D} {t : ι → D}

/-- A bound for a function by a power of the height restricts to a bound for each of its slices by
the same power of the height on `G`. The exponent can be negative. -/
theorem isBigO_slice {f : adelicSmoothFunctions I G D} {N : ℝ}
    (hf : f.val =O[⊤] fun p ↦ K p ^ N) (d : D) :
    slice I G d f =O[⊤] fun x ↦ K.restrictFst x ^ N := by
  have hK : (fun x ↦ K (x, d) ^ N) =O[⊤] fun x ↦ K.restrictFst x ^ N := by
    have h := (K.isBigO_rpow_comp_mul_right N (1, d)).comp_tendsto
      (Filter.tendsto_top (f := fun x : G ↦ (x, (1 : D))) (l := ⊤))
    simpa only [Function.comp_def, Prod.mk_mul_mk, mul_one, one_mul,
      GroupHeight.restrictFst_apply] using h
  exact ((hf.comp_tendsto (k := fun x : G ↦ (x, d)) Filter.tendsto_top).trans hK).congr_left
    fun x ↦ (slice_apply d f x).symm

/-- **Bounds for the components give a bound for the function.** Let the level be compact, with
finitely many representatives and polynomial reduction. Then there is `M ≥ 0`, independent of the
function, such that bounds of exponent `N ≥ 0` for all components give a bound of exponent `M * N`
for the function. -/
theorem exists_forall_isBigO_of_forall_slice [Finite ι]
    (hK : HasPolynomialReduction K Γ J t) (hJ : IsCompact (J : Set D)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ leftInvariantLevel I Γ J, ∀ N : ℝ, 0 ≤ N →
      (∀ i, slice I G (t i) f =O[⊤] fun x ↦ K.restrictFst x ^ N) →
        f.val =O[⊤] fun p ↦ K p ^ (M * N) := by
  obtain ⟨M, hM, C, hC⟩ := hK
  choose i γ hγ hiJ hle using hC
  -- Multiplication by the representatives and by the level changes the height by a bounded factor.
  obtain ⟨A, hA, hcomp⟩ := K.exists_forall_mem_le_restrictFst (Set.finite_range t).isCompact
  obtain ⟨B, hB, hlevel⟩ := K.exists_forall_mem_mul_le
    ((isCompact_singleton (x := (1 : G))).prod hJ)
  refine ⟨M, hM, fun f hf N hN h ↦ ?_⟩
  have hval (p : G × D) : f.val p = slice I G (t (i p)) f (γ p * p).1 := by
    have := apply_mul_mul_of_mem hf (Γ.inv_mem (hγ p)) (γ p * p).1 (t (i p)) (hiJ p)
    rw [slice_apply, ← this]
    exact congrArg f.val (by simp [Prod.ext_iff])
  have hheight : (fun p ↦ K.restrictFst (γ p * p).1) =O[⊤] fun p ↦ K p ^ M :=
    isBigO_of_le' ⊤ (c := A * (B * C)) fun p ↦ by
      rw [Real.norm_of_nonneg (K.restrictFst.nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (K.nonneg p) M), mul_assoc, mul_assoc]
      refine (hcomp (γ p * p).1 _ ⟨i p, rfl⟩).2.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
      refine .trans ?_ (mul_le_mul_of_nonneg_left (hle p) hB.le)
      simpa [Prod.mul_def] using (hlevel (1, _) ⟨rfl, hiJ p⟩ ((γ p * p).1, t (i p))).2.2
  have hbound : (fun q : ι × G ↦ slice I G (t q.1) f q.2) =O[⊤]
      fun q ↦ K.restrictFst q.2 ^ N := by
    choose B hB using fun j ↦ isBigO_top.mp (h j)
    obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
    exact isBigO_top.mpr ⟨b, fun q ↦ (hB q.1 q.2).trans
      (mul_le_mul_of_nonneg_right (hb ⟨q.1, rfl⟩) (norm_nonneg _))⟩
  exact (hbound.comp_rpow (φ := fun p ↦ (i p, (γ p * p).1)) hN Filter.tendsto_top hheight
    (.of_forall K.nonneg)).congr_left fun p ↦ (hval p).symm

/-- Bounds for the components with different exponents give a bound for the function, with an
exponent that depends only on those of the components. -/
private theorem exists_forall_isBigO_of_forall_slice_rpow [Finite ι]
    (hK : HasPolynomialReduction K Γ J t) (hJ : IsCompact (J : Set D)) (N : ι → ℝ) :
    ∃ N' : ℝ, 0 ≤ N' ∧ ∀ f ∈ leftInvariantLevel I Γ J,
      (∀ i, slice I G (t i) f =O[⊤] fun x ↦ K.restrictFst x ^ N i) →
        f.val =O[⊤] fun p ↦ K p ^ N' := by
  obtain ⟨M, hM, h⟩ := exists_forall_isBigO_of_forall_slice (I := I) hK hJ
  obtain ⟨b, hb⟩ := (Set.finite_range N).bddAbove
  have hb' : 0 ≤ max b 0 := le_max_right _ _
  exact ⟨M * max b 0, mul_nonneg hM hb', fun f hf hN ↦ h f hf _ hb' fun i ↦
    (hN i).rpow_right_of_le (.of_forall K.restrictFst.one_le)
      ((hb ⟨i, rfl⟩).trans (le_max_left _ _))⟩

/-- **Moderate growth is a condition on the components**, for a compact level with finitely many
double cosets and polynomial reduction. -/
theorem hasModerateGrowth_iff_forall_slice [Finite ι]
    (hK : HasPolynomialReduction K Γ J t) (hJ : IsCompact (J : Set D))
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariantLevel I Γ J) :
    HasModerateGrowth K f.val ↔ ∀ i, HasModerateGrowth K.restrictFst (slice I G (t i) f) := by
  simp only [HasModerateGrowth.iff_isBigO K.nonneg,
    HasModerateGrowth.iff_isBigO K.restrictFst.nonneg]
  refine ⟨fun ⟨N, hN, h⟩ i ↦ ⟨N, hN, isBigO_slice h (t i)⟩, fun h ↦ ?_⟩
  choose N _ h using h
  obtain ⟨N', hN', hf'⟩ := exists_forall_isBigO_of_forall_slice_rpow (I := I) hK hJ N
  exact ⟨N', hN', hf' f hf h⟩

section Lie

variable [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open TauCeti.UniversalEnvelopingAlgebra

/-- **Uniform moderate growth is a condition on the components**, for a compact level with finitely
many double cosets and polynomial reduction. For each component one exponent serves all elements of
the enveloping algebra, and the constant may depend on the element. -/
theorem mem_uniformModerateGrowth_iff_forall_slice [Finite ι]
    (hK : HasPolynomialReduction K Γ J t) (hJ : IsCompact (J : Set D))
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariantLevel I Γ J) :
    f ∈ uniformModerateGrowth I K Γ ↔
      ∀ i, ∃ N : ℝ, ∀ u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G),
        representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ u
          (slice I G (t i) f) =O[⊤] fun x ↦ K.restrictFst x ^ N := by
  simp only [mem_uniformModerateGrowth K.one_le, mem_uniformGrowth, ← slice_representation]
  refine ⟨fun ⟨_, N, h⟩ i ↦ ⟨N, fun u ↦ isBigO_slice (h u) (t i)⟩, fun h ↦
    ⟨(mem_leftInvariantLevel_iff.mp hf).1, ?_⟩⟩
  choose N h using h
  obtain ⟨N', -, hf'⟩ := exists_forall_isBigO_of_forall_slice_rpow (I := I) hK hJ N
  exact ⟨N', fun u ↦ hf' _ (representation_mem_leftInvariantLevel hf u) fun i ↦ h i u⟩

end Lie

end adelicSmoothFunctions

end TauCeti
