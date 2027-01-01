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
height of `p`. This is the condition `TauCeti.HasPolynomialReduction`. Suppose that it holds, that
there are finitely many double cosets, and that `K (x, 1) ≤ C * K (x, u)` for all `u ∈ J`. Then
bounds for the components give a bound for `f`. The last condition holds for a compact level, by
`TauCeti.GroupHeight.exists_forall_mem_mk_one_le`, and for the height of a matrix
representation of an adelic group it holds at every level. The exponent may increase, but by a
factor that does not depend on `f`. So moderate growth, and also uniform moderate growth, that is,
one exponent for all derivatives of `f` under the enveloping algebra, are conditions on the
components.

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
* `TauCeti.HasPolynomialReduction.of_isCompact`: it is enough to move every point over a fixed
  compact set of `D`, with the height of the new point bounded by a power of the height of the
  point. In particular groups with a compact quotient have polynomial reduction for every open
  level and every family that meets all of its double cosets, see
  `TauCeti.HasPolynomialReduction.of_isCompact_of_forall_exists_mul_mem`.
* `TauCeti.HasPolynomialReduction.of_isOpen`: if the condition holds for a compact level and
  finitely many representatives, it holds for every open level and every family that meets all of
  its double cosets.
* `TauCeti.HasPolynomialReduction.exists_finset_inf`: if the condition holds for a compact level,
  it holds for the intersection with every open level, for suitable representatives.
* `TauCeti.HasPolynomialReduction.exists_mem_leftInvariantLevel`: if the condition holds for a
  compact level, every left invariant function has a level for which it holds.
* `TauCeti.HasPolynomialReduction.height_change`: the condition is unchanged when the height is
  replaced by a polynomially equivalent one.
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

/-- If polynomial reduction holds, the representatives meet every double coset. -/
theorem HasPolynomialReduction.exists_mul_mul_eq (h : HasPolynomialReduction K Γ J t) (d : D) :
    ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d := by
  obtain ⟨M, -, C, h⟩ := h
  obtain ⟨i, γ, hγ, hJ, -⟩ := h (1, d)
  exact ⟨i, γ⁻¹, Γ.inv_mem hγ, _, hJ, by simp [mul_assoc]⟩

/-- It is enough to bound the height of the element of `Γ` that moves `p` over a representative. -/
theorem HasPolynomialReduction.of_height_le {C M : ℝ}
    (h : ∀ p, ∃ i, ∃ γ ∈ Γ, (t i)⁻¹ * (γ.2 * p.2) ∈ J ∧ K γ ≤ C * K p ^ M) :
    HasPolynomialReduction K Γ J t := by
  obtain ⟨A, hA, hmul⟩ := K.exists_mul_le
  refine ⟨max M 0 + 1, by positivity, A * C, fun p ↦ ?_⟩
  obtain ⟨i, γ, hγ, hJ, hle⟩ := h p
  refine ⟨i, γ, hγ, hJ, (hmul γ p).trans ?_⟩
  rw [Real.rpow_add_one (K.pos p).ne', mul_assoc, ← mul_assoc C]
  have hp := K.nonneg p
  gcongr
  exact K.le_mul_rpow_of_le (K.nonneg γ) hle (le_max_left M 0)

/-- **Reduction to a compact set gives polynomial reduction.** Suppose that every point has a
`Γ`-translate whose finite component lies in a fixed compact set and whose height is bounded by a
fixed power of the height of the point. Then `Γ` has polynomial reduction for every open level `J`
and every family `t` that meets all double cosets. -/
theorem HasPolynomialReduction.of_isCompact [ContinuousConstSMul D D] {S : Set D}
    (hS : IsCompact S) {C M : ℝ}
    (h : ∀ p, ∃ γ ∈ Γ, (γ * p).2 ∈ S ∧ K (γ * p) ≤ C * K p ^ M) (hJ : IsOpen (J : Set D))
    (ht : ∀ d, ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d) : HasPolynomialReduction K Γ J t := by
  choose i γ hγ u hu ht using ht
  -- Finitely many cosets `s * J` cover `S`, and `(γ s)⁻¹` moves `s * J` over a representative.
  obtain ⟨F, -, hF⟩ := hS.elim_nhds_subcover (fun s ↦ (s⁻¹ * ·) ⁻¹' J) fun s _ ↦
    (hJ.preimage (continuous_const_smul s⁻¹)).mem_nhds (by simp)
  obtain ⟨A, hA, hmul⟩ := K.exists_forall_mem_mul_le
    (F.finite_toSet.image fun s ↦ (γ s)⁻¹).isCompact
  refine ⟨max M 0, le_max_right _ _, A * C, fun p ↦ ?_⟩
  obtain ⟨σ, hσ, hσS, hle⟩ := h p
  replace hle := K.le_mul_rpow_of_le (K.nonneg _) hle (le_max_left M 0)
  obtain ⟨s, hs, hsJ⟩ := Set.mem_iUnion₂.mp (hF hσS)
  refine ⟨i s, (γ s)⁻¹ * σ, Γ.mul_mem (Γ.inv_mem (hγ s)) hσ, ?_, ?_⟩
  · have hs' : s⁻¹ = (u s)⁻¹ * ((t (i s))⁻¹ * (γ s).2⁻¹) := by
      simpa only [mul_inv_rev] using (congrArg (·⁻¹) (ht s)).symm
    have he : (t (i s))⁻¹ * (((γ s)⁻¹ * σ).2 * p.2) = u s * (s⁻¹ * (σ * p).2) := by
      rw [hs']
      simp [mul_assoc]
    rw [he]
    exact J.mul_mem (hu s) hsJ
  · rw [mul_assoc, mul_assoc]
    exact (hmul _ ⟨s, hs, rfl⟩ (σ * p)).1.1.trans (mul_le_mul_of_nonneg_left hle hA.le)

/-- **Cocompact groups have polynomial reduction.** If a compact set of `G × D` meets every orbit of
`Γ`, then `Γ` has polynomial reduction for every height, every open level `J` and every family `t`
that meets all double cosets. -/
theorem HasPolynomialReduction.of_isCompact_of_forall_exists_mul_mem [ContinuousConstSMul D D]
    {S : Set (G × D)} (hS : IsCompact S) (h : ∀ p, ∃ γ ∈ Γ, γ * p ∈ S) (hJ : IsOpen (J : Set D))
    (ht : ∀ d, ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d) : HasPolynomialReduction K Γ J t := by
  obtain ⟨C, hC⟩ := hS.bddAbove_image K.continuous.continuousOn
  refine .of_isCompact (hS.image continuous_snd) (C := C) (M := 0) (fun p ↦ ?_) hJ ht
  obtain ⟨γ, hγ, hp⟩ := h p
  exact ⟨γ, hγ, ⟨_, hp, rfl⟩, by simpa using hC (Set.mem_image_of_mem K hp)⟩

/-- **Polynomial reduction passes from a compact level to every open level.** If it holds for a
compact level and finitely many representatives, it holds for every open level and every family that
meets all of its double cosets. -/
theorem HasPolynomialReduction.of_isOpen [ContinuousConstSMul D D] [Finite ι]
    (h : HasPolynomialReduction K Γ J t) (hJ : IsCompact (J : Set D)) {κ : Type*} {J' : Subgroup D}
    {t' : κ → D} (hJ' : IsOpen (J' : Set D))
    (ht' : ∀ d, ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J', γ.2 * t' i * u = d) :
    HasPolynomialReduction K Γ J' t' := by
  obtain ⟨M, -, C, h⟩ := h
  refine .of_isCompact (isCompact_iUnion fun i ↦ hJ.image (continuous_const_smul (t i)))
    (C := C) (M := M) (fun p ↦ ?_) hJ' ht'
  obtain ⟨i, γ, hγ, hi, hle⟩ := h p
  exact ⟨γ, hγ, Set.mem_iUnion.mpr ⟨i, _, hi, by simp⟩, hle⟩

/-- **Polynomial reduction passes from a compact level `J` to its intersection with an open level**
`V`. Each representative `t i` is replaced by finitely many elements `t i * s` with `s ∈ J`. -/
theorem HasPolynomialReduction.exists_finset_inf [ContinuousConstSMul D D]
    (h : HasPolynomialReduction K Γ J t) (hJ : IsCompact (J : Set D)) {V : Subgroup D}
    (hV : IsOpen (V : Set D)) :
    ∃ F : Finset D, (F : Set D) ⊆ J ∧
      HasPolynomialReduction K Γ (J ⊓ V) fun q : ι × F ↦ t q.1 * q.2 := by
  obtain ⟨M, hM, C, h⟩ := h
  -- Finitely many cosets `s * V` with `s ∈ J` cover `J`.
  obtain ⟨F, hFJ, hF⟩ := hJ.elim_nhds_subcover (fun s ↦ (s⁻¹ * ·) ⁻¹' V) fun s _ ↦
    (hV.preimage (continuous_const_smul s⁻¹)).mem_nhds (by simp)
  refine ⟨F, hFJ, M, hM, C, fun p ↦ ?_⟩
  obtain ⟨i, γ, hγ, hi, hle⟩ := h p
  obtain ⟨s, hs, hsV⟩ := Set.mem_iUnion₂.mp (hF hi)
  refine ⟨(i, ⟨s, hs⟩), γ, hγ, ?_, hle⟩
  rw [mul_inv_rev, mul_assoc]
  exact ⟨J.mul_mem (J.inv_mem (hFJ s hs)) hi, hsV⟩

/-- Changing finitely many representatives within their double cosets preserves polynomial
reduction. -/
theorem HasPolynomialReduction.mul_mul [Finite ι] (h : HasPolynomialReduction K Γ J t)
    {γ : ι → G × D} (hγ : ∀ i, γ i ∈ Γ) {u : ι → D} (hu : ∀ i, u i ∈ J) :
    HasPolynomialReduction K Γ J fun i ↦ (γ i).2 * t i * u i := by
  obtain ⟨M, hM, C, h⟩ := h
  obtain ⟨A, hA, hmul⟩ := K.exists_forall_mem_mul_le (Set.finite_range γ).isCompact
  refine ⟨M, hM, A * C, fun p ↦ ?_⟩
  obtain ⟨i, σ, hσ, hi, hle⟩ := h p
  refine ⟨i, γ i * σ, Γ.mul_mem (hγ i) hσ, ?_, ?_⟩
  · simpa [mul_assoc] using J.mul_mem (J.inv_mem (hu i)) hi
  · rw [mul_assoc, mul_assoc]
    exact (hmul _ ⟨i, rfl⟩ (σ * p)).1.1.trans (mul_le_mul_of_nonneg_left hle hA.le)

/-- **Polynomial reduction is unchanged under polynomial equivalence of heights.** -/
theorem HasPolynomialReduction.height_change (h : HasPolynomialReduction K Γ J t)
    {K' : GroupHeight (G × D)} (hK : HasModerateGrowth K K') (hK' : HasModerateGrowth K' K) :
    HasPolynomialReduction K' Γ J t := by
  obtain ⟨M, hM, C, h⟩ := h
  choose i γ hγ hi hle using h
  have h₁ : HasModerateGrowth K fun p ↦ K (γ p * p) :=
    (HasModerateGrowth.iff_isBigO K.nonneg).mpr ⟨M, hM, isBigO_of_le' ⊤ (c := C) fun p ↦ by
      simpa only [Real.norm_of_nonneg (K.nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (K.nonneg p) M)] using hle p⟩
  have h₂ : HasModerateGrowth K' fun p ↦ K' (γ p * p) :=
    (hK.comp (φ := fun p ↦ γ p * p) h₁ K.nonneg).comp (φ := id) hK' K'.nonneg
  obtain ⟨N, hN, B, -, hB⟩ := hasModerateGrowth_iff.mp h₂
  exact ⟨N, hN, B, fun p ↦ ⟨i p, γ p, hγ p, hi p, (Real.le_norm_self _).trans (hB p)⟩⟩

end Group

namespace adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D] {ι : Type*}
  {K : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D} {t : ι → D}

/-- **A left invariant function has a level with polynomial reduction**, if polynomial reduction
holds for one compact level `J` and the representatives `t`. There are a subgroup `V` of `D` and a
finite set `F` such that `f` has level `V`, polynomial reduction holds for `V` and the
representatives `t i * s` with `s ∈ F`, and the height of `(x, u)` bounds that of `(x, 1)` for
`u ∈ V`, up to a constant. -/
theorem _root_.TauCeti.HasPolynomialReduction.exists_mem_leftInvariantLevel
    [ContinuousConstSMul D D] (h : HasPolynomialReduction K Γ J t) (hJ : IsCompact (J : Set D))
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariant I Γ) :
    ∃ (V : Subgroup D) (F : Finset D),
      HasPolynomialReduction K Γ V (fun q : ι × F ↦ t q.1 * q.2) ∧
        (∃ C, ∀ x, ∀ u ∈ V, K (x, 1) ≤ C * K (x, u)) ∧ f ∈ leftInvariantLevel I Γ V := by
  obtain ⟨V, hV⟩ := mem_iff.mp f.property
  obtain ⟨F, -, hF⟩ := h.exists_finset_inf hJ V.isOpen
  obtain ⟨C, hC⟩ := K.exists_forall_mem_mk_one_le hJ
  exact ⟨J ⊓ V, F, hF, ⟨C, fun x u hu ↦ hC x u hu.1⟩,
    mem_leftInvariantLevel_iff.mpr ⟨hf, level_antitone inf_le_right hV⟩⟩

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

/-- Each slice of a function of moderate growth has moderate growth. -/
theorem hasModerateGrowth_slice {f : adelicSmoothFunctions I G D} (hf : HasModerateGrowth K f.val)
    (d : D) : HasModerateGrowth K.restrictFst (slice I G d f) := by
  obtain ⟨N, hN, h⟩ := hf.isBigO
  exact (HasModerateGrowth.iff_isBigO K.restrictFst.nonneg).mpr ⟨N, hN, isBigO_slice h d⟩

/-- **Bounds for the components give a bound for the function.** Assume polynomial reduction with
finitely many representatives, and that the height of `(x, u)` bounds that of `(x, 1)` for `u ∈ J`,
as it does for a compact level. Then there is `M ≥ 0`, independent of the
function, such that bounds of exponent `N ≥ 0` for all components give a bound of exponent `M * N`
for the function. -/
theorem exists_forall_isBigO_of_forall_slice [Finite ι]
    (hK : HasPolynomialReduction K Γ J t)
    (hJ : ∃ C, ∀ x, ∀ u ∈ J, K (x, 1) ≤ C * K (x, u)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ leftInvariantLevel I Γ J, ∀ N : ℝ, 0 ≤ N →
      (∀ i, slice I G (t i) f =O[⊤] fun x ↦ K.restrictFst x ^ N) →
        f.val =O[⊤] fun p ↦ K p ^ (M * N) := by
  obtain ⟨M, hM, C, hC⟩ := hK
  choose i γ hγ hiJ hle using hC
  -- Multiplication by the representatives changes the height by a bounded factor.
  obtain ⟨A, hA, hmul⟩ := K.exists_forall_mem_mul_le
    (Set.finite_range fun i ↦ ((1 : G), t i)).isCompact
  obtain ⟨B, hlevel⟩ := hJ
  have hB : 0 ≤ B := (pos_of_mul_pos_left ((K.pos (1, 1)).trans_le (hlevel 1 1 J.one_mem))
    (K.nonneg _)).le
  refine ⟨M, hM, fun f hf N hN h ↦ ?_⟩
  have hval (p : G × D) : f.val p = slice I G (t (i p)) f (γ p * p).1 := by
    have := apply_mul_mul_of_mem hf (Γ.inv_mem (hγ p)) (γ p * p).1 (t (i p)) (hiJ p)
    rw [slice_apply, ← this]
    exact congrArg f.val (by simp [Prod.ext_iff])
  have hheight : (fun p ↦ K.restrictFst (γ p * p).1) =O[⊤] fun p ↦ K p ^ M :=
    isBigO_of_le' ⊤ (c := B * (A * C)) fun p ↦ by
      rw [Real.norm_of_nonneg (K.restrictFst.nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (K.nonneg p) M), mul_assoc, mul_assoc,
        GroupHeight.restrictFst_apply]
      refine (hlevel (γ p * p).1 _ (hiJ p)).trans (mul_le_mul_of_nonneg_left ?_ hB)
      refine .trans ?_ (mul_le_mul_of_nonneg_left (hle p) hA.le)
      simpa [Prod.mul_def] using
        (hmul _ ⟨i p, rfl⟩ ((γ p * p).1, (t (i p))⁻¹ * ((γ p).2 * p.2))).1.2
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
    (hK : HasPolynomialReduction K Γ J t)
    (hJ : ∃ C, ∀ x, ∀ u ∈ J, K (x, 1) ≤ C * K (x, u)) (N : ι → ℝ) :
    ∃ N' : ℝ, 0 ≤ N' ∧ ∀ f ∈ leftInvariantLevel I Γ J,
      (∀ i, slice I G (t i) f =O[⊤] fun x ↦ K.restrictFst x ^ N i) →
        f.val =O[⊤] fun p ↦ K p ^ N' := by
  obtain ⟨M, hM, h⟩ := exists_forall_isBigO_of_forall_slice (I := I) hK hJ
  obtain ⟨b, hb⟩ := (Set.finite_range N).bddAbove
  have hb' : 0 ≤ max b 0 := le_max_right _ _
  exact ⟨M * max b 0, mul_nonneg hM hb', fun f hf hN ↦ h f hf _ hb' fun i ↦
    (hN i).rpow_right_of_le (.of_forall K.restrictFst.one_le)
      ((hb ⟨i, rfl⟩).trans (le_max_left _ _))⟩

/-- **Moderate growth is a condition on the components**, if there are finitely many double cosets,
with polynomial reduction, and the height of `(x, u)` bounds that of `(x, 1)` for `u ∈ J`. -/
theorem hasModerateGrowth_iff_forall_slice [Finite ι]
    (hK : HasPolynomialReduction K Γ J t)
    (hJ : ∃ C, ∀ x, ∀ u ∈ J, K (x, 1) ≤ C * K (x, u))
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariantLevel I Γ J) :
    HasModerateGrowth K f.val ↔ ∀ i, HasModerateGrowth K.restrictFst (slice I G (t i) f) := by
  refine ⟨fun h i ↦ hasModerateGrowth_slice h (t i), fun h ↦ ?_⟩
  choose N _ h using fun i ↦ (h i).isBigO
  obtain ⟨N', hN', hf'⟩ := exists_forall_isBigO_of_forall_slice_rpow (I := I) hK hJ N
  exact (HasModerateGrowth.iff_isBigO K.nonneg).mpr ⟨N', hN', hf' f hf h⟩

section Lie

variable [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open TauCeti.UniversalEnvelopingAlgebra

/-- **Uniform moderate growth is a condition on the components**, if there are finitely many
double cosets, with polynomial reduction, and the height of `(x, u)` bounds that of `(x, 1)` for
`u ∈ J`. For each component one exponent serves all elements of
the enveloping algebra, and the constant may depend on the element. -/
theorem mem_uniformModerateGrowth_iff_forall_slice [Finite ι]
    (hK : HasPolynomialReduction K Γ J t)
    (hJ : ∃ C, ∀ x, ∀ u ∈ J, K (x, 1) ≤ C * K (x, u))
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
