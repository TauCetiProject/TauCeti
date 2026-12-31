/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
public import TauCeti.RepresentationTheory.Automorphic.CuspForm
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic
import TauCeti.Geometry.Lie.Exponential.Smoothness

/-!
# Rapid decay of cuspidal functions where a unipotent radical is contracted

Let `G` be a real Lie group with Lie algebra `𝔤`, `D` a topological group, for instance the finite
adelic points of a reductive group, and `Γ` and `N` subgroups of `G × D` such that `Γ ∩ N` is
discrete and cocompact in `N`. Let `f` be a smooth function on `G × D`, left invariant under `Γ`
and right invariant under an open subgroup `J` of `D`, whose constant term along `N` vanishes. This
file shows that `f` is small at the points `g` where `g⁻¹ N g` is small modulo `Γ ∩ N`, if all the
derivatives of `f` satisfy one growth estimate.

For a subset `B` of `𝔤` we say that `N` is *contracted into `B` at `g`*
(`TauCeti.IsContractedAt`) if every `n ∈ N` has a translate `γ n`, with `γ ∈ Γ ∩ N`, for which
`g⁻¹ (γ n) g = (exp X, j)` with `X ∈ B` and `j ∈ J`. For a reductive group with
a proper rational parabolic subgroup, reduction theory provides at every point `g` of a Siegel set a
maximal one whose unipotent radical is contracted into `r B`, where `B` is a fixed compact set and
`r` is at most a multiple of a negative power of the height of `g`, once the centre is divided out.
Then cusp forms decrease on the Siegel set faster than any power of the height.

The constant term of `f` at `g` is an average of the values `f(n g)`, so `|f(g)|` is at most the
largest value of `|f(n g) - f(g)| = |f(g exp X) - f(g)|`. For `X = r Y` with `Y ∈ B`, the mean value
theorem bounds this difference by `|r|` times the derivative of `f` along `Y`. The derivatives of
`f` are cuspidal along `N` too, so the argument can be repeated: `m` steps give the factor `|r| ^ m`
at the cost of `m` derivatives. The derivatives are needed at the points `g y` for `y` in a compact
subset of `G`, where they satisfy the same growth estimate as at `g`.

## Main definitions

* `TauCeti.IsContractedAt`: the unipotent subgroup `N` is contracted into a set `B` at a point.

## Main results

* `TauCeti.adelicSmoothFunctions.exists_forall_norm_apply_mul_le_of_isContractedAt`: the estimate
  after `m` steps, with constants that do not depend on `f`, `N` or the point.
* `TauCeti.adelicSmoothFunctions.representation_isBigO_pow_mul_rpow_of_isContractedAt`: if `f` has
  uniform growth of exponent `a` and is cuspidal, and at each `x ∈ S` one of the subgroups `N i` is
  contracted into `r x • B`, then all derivatives of `f` are `O(r ^ m * H ^ a)` on `S`, for all `m`.
* `TauCeti.adelicSmoothFunctions.representation_isBigO_rpow_of_isContractedAt`: for `r = H ^ (-ε)`
  with `ε > 0`, all derivatives of `f` are `O(H ^ b)` on `S` for every real `b`.
* `TauCeti.adelicSmoothFunctions.representation_isBigO_rpow_of_mem_cuspForms`: the same for cusp
  forms.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge Tracts
  in Mathematics 113 (1995), §I.2.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {D : Type*} [Group D]

section Contraction

variable [T2Space G] [LieGroup I ∞ G] [CompleteSpace E]

variable (I) in
/-- The subgroup `N` of `G × D` is **contracted into `B` at `g`**, relative to `Γ` and the level
`J`: every `n ∈ N` has a translate `γ n` with `γ ∈ Γ ∩ N` such that `γ n g = g (exp X, j)` for some
`X` in the subset `B` of the Lie algebra of `G` and some `j ∈ J`. -/
def IsContractedAt (Γ N : Subgroup (G × D)) (J : Subgroup D) (B : Set (GroupLieAlgebra I G))
    (g : G × D) : Prop :=
  ∀ n ∈ N, ∃ γ ∈ Γ ⊓ N, ∃ X ∈ B, ∃ j ∈ J,
    γ * n * g = g * (mulInvariantExp (I := I) (G := G) X, j)

variable {Γ N : Subgroup (G × D)} {J J' : Subgroup D} {B B' : Set (GroupLieAlgebra I G)}
  {g : G × D}

/-- The defining property of `IsContractedAt`. -/
theorem isContractedAt_iff : IsContractedAt I Γ N J B g ↔
    ∀ n ∈ N, ∃ γ ∈ Γ ⊓ N, ∃ X ∈ B, ∃ j ∈ J,
      γ * n * g = g * (mulInvariantExp (I := I) (G := G) X, j) :=
  Iff.rfl

/-- A subgroup contracted into `B` is contracted into every larger set, also for a larger level. -/
theorem IsContractedAt.mono (h : IsContractedAt I Γ N J B g) (hJ : J ≤ J') (hB : B ⊆ B') :
    IsContractedAt I Γ N J' B' g := fun n hn ↦
  let ⟨γ, hγ, X, hX, j, hj, e⟩ := h n hn
  ⟨γ, hγ, X, hB hX, j, hJ hj, e⟩

end Contraction

namespace adelicSmoothFunctions

open _root_.TauCeti.UniversalEnvelopingAlgebra

variable [FiniteDimensional ℝ E] [T2Space G] [LieGroup I ∞ G] [TopologicalSpace D]

omit [T2Space G] in
/-- The derivative along `r • X` is bounded by `|r|`, the coordinates of `X` in a basis of the Lie
algebra and a bound for the derivatives along the basis. -/
private theorem norm_derivedAction_smul_le {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) (r : ℝ) (X : GroupLieAlgebra I G)
    (f : adelicSmoothFunctions I G D) (p : G × D) {A : ℝ}
    (hA : ∀ i, ‖(derivedAction I G D (1 ⊗ₜ[ℝ] b i) f).val p‖ ≤ A) :
    ‖(derivedAction I G D (1 ⊗ₜ[ℝ] (r • X)) f).val p‖ ≤ |r| * (∑ i, |b.repr X i|) * A := by
  have h (i : κ) : (1 : ℂ) ⊗ₜ[ℝ] ((r * b.repr X i) • b i) =
      ((r * b.repr X i : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b i) := by
    rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, Complex.real_smul, smul_eq_mul]
  have hsum : (derivedAction I G D (1 ⊗ₜ[ℝ] (r • X)) f).val p =
      ∑ i, ((r * b.repr X i : ℝ) : ℂ) * (derivedAction I G D (1 ⊗ₜ[ℝ] b i) f).val p := by
    conv_lhs => rw [← b.sum_repr X, Finset.smul_sum]
    simp only [smul_smul, TensorProduct.tmul_sum, h, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hA i) (by positivity)

omit [T2Space G] in
/-- The coordinates of `Ad(y⁻¹) X` are bounded for `y` and `X` in compact sets. -/
private theorem exists_sum_abs_repr_tangentAd_le {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (GroupLieAlgebra I G)) {Ω : Set G} (hΩ : IsCompact Ω)
    {B : Set (GroupLieAlgebra I G)} (hB : IsCompact B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ Ω, ∀ X ∈ B,
      ∑ i, |b.repr (Lie.tangentAd (I := I) y⁻¹ X) i| ≤ c := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hcont : Continuous fun p : G × GroupLieAlgebra I G ↦
      ∑ i, |b.repr (Lie.tangentAd (I := I) p.1⁻¹ p.2) i| := by
    refine continuous_finsetSum _ fun i _ ↦ Continuous.abs ?_
    have h1 := (Lie.continuous_uncurry_adjointContinuousLinearMap (I := I) (G := G)).comp
      (continuous_fst.inv.prodMk continuous_snd)
    have h2 : Continuous (b.coord i) := LinearMap.continuous_of_finiteDimensional _
    exact (h2.comp h1).congr fun p ↦ congrArg (b.repr · i) (Lie.tangentAd_apply _ _).symm
  obtain ⟨c, hc⟩ := (hΩ.prod hB).exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨max c 0, le_max_right _ _, fun y hy X hX ↦
    ((le_abs_self _).trans (hc (y, X) ⟨hy, hX⟩)).trans (le_max_left _ _)⟩

/-- **The mean value theorem along a one-parameter subgroup**: a bound for the derivative of `f`
along `X` at the points `(x exp (s X), t)` with `0 ≤ s ≤ 1` bounds the difference of the values of
`f` at `(x exp X, t)` and `(x, t)`. -/
theorem norm_apply_mul_mulInvariantExp_sub_le (f : adelicSmoothFunctions I G D)
    (X : GroupLieAlgebra I G) (x : G) (t : D) {C : ℝ} (hC : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(derivedAction I G D (1 ⊗ₜ[ℝ] X) f).val (x * mulInvariantExp (s • X), t)‖ ≤ C) :
    ‖f.val (x * mulInvariantExp X, t) - f.val (x, t)‖ ≤ C := by
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hasDerivAt_apply_mul_mulInvariantExp_smul X f x t s).hasDerivWithinAt)
      fun s hs ↦ hC s (Ico_subset_Icc_self hs)

variable [IsTopologicalGroup G] [IsTopologicalGroup D] {Γ : Subgroup (G × D)} {J : Subgroup D}

section Step

variable {N : Subgroup (G × D)} [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]

/-- **A cuspidal function is bounded by its derivatives where `N` is contracted.** Let `f` have
level `J` and vanishing constant term along `N`, and let `N` be contracted into `B` at `g`. Then
`|f(g y)|` is at most a common bound, for `X ∈ B` and `0 ≤ s ≤ 1`, of the derivatives of `f` along
`Ad(y⁻¹) X` at the points `g exp (s X) y`. -/
theorem norm_apply_mul_le_of_isContractedAt {f : leftInvariant I Γ} (hJ : f.val.val ∈ level I G J)
    (hf : constantTerm I Γ N f = 0) {B : Set (GroupLieAlgebra I G)} {g : G × D}
    (hg : IsContractedAt I Γ N J B g) (y : G) {C : ℝ}
    (hC : ∀ X ∈ B, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(derivedAction I G D (1 ⊗ₜ[ℝ] Lie.tangentAd (I := I) y⁻¹ X) f).val
        (g * (mulInvariantExp (s • X) * y, 1))‖ ≤ C) :
    ‖f.val.val (g * (y, 1))‖ ≤ C := by
  have hinv := mem_leftInvariant_iff.mp f.property
  suffices h : ∀ n ∈ N, ‖f.val.val (n * (g * (y, 1))) - f.val.val (g * (y, 1))‖ ≤ C by
    have h := Subgroup.norm_constantTerm_sub_le (adelicSmoothFunctions.continuous f.val)
      (fun γ hγ ↦ hinv γ hγ.1) h
    rw [← coe_constantTerm, hf] at h
    simpa using h
  intro n hn
  obtain ⟨γ, hγ, X, hX, j, hj, e⟩ := hg n hn
  rw [← hinv γ hγ.1]
  obtain ⟨x, t⟩ := g
  have hconj (s : ℝ) : y * mulInvariantExp (s • Lie.tangentAd (I := I) y⁻¹ X) =
      mulInvariantExp (s • X) * y := by
    rw [← map_smul, ← Lie.conj_mulInvariantExp (I := I) y⁻¹ (s • X)]
    group
  have hval : f.val.val (γ * (n * ((x, t) * (y, 1)))) =
      f.val.val (x * y * mulInvariantExp (Lie.tangentAd (I := I) y⁻¹ X), t) := by
    have h1 := hconj 1
    rw [one_smul, one_smul] at h1
    rw [mul_assoc x, h1, ← mul_assoc, ← mul_assoc, e]
    simpa [mul_assoc] using mem_rightTranslationStabilizer.mp ((mem_level_iff.mp hJ).2 _ hj) t
  rw [hval]
  simp only [Prod.mk_mul_mk, mul_one]
  refine norm_apply_mul_mulInvariantExp_sub_le f.val _ (x * y) t fun s hs ↦ ?_
  rw [mul_assoc, hconj]
  simpa [mul_assoc] using hC X hX s hs

end Step

variable (Γ J) in
/-- **Repeated gain at the points where `N` is contracted.** Fix a compact subset `B` of the Lie
algebra, bounds `R` and `m`, and a compact subset `Ω` of `G`. There are finitely many elements `u`
of the enveloping algebra, a compact set `Ω'` and a constant `C` such that the following holds for
all functions `f` of level `J` cuspidal along `N`, and all `g` where `N` is contracted into `r B`
with `|r| ≤ R`: if the derivatives `u f` are bounded by `A` on `g Ω'`, then `f` is bounded by
`C * |r| ^ m * A` on `g Ω`. -/
theorem exists_forall_norm_apply_mul_le_of_isContractedAt {B : Set (GroupLieAlgebra I G)}
    (hB : IsCompact B) (R : ℝ) (m : ℕ) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∃ (S : Finset (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G))) (Ω' : Set G)
      (C : ℝ), IsCompact Ω' ∧ 0 ≤ C ∧ ∀ (N : Subgroup (G × D)) [LocallyCompactSpace N]
        [SecondCountableTopology N] [T2Space N] [DiscreteTopology (Γ.subgroupOf N)]
        [CompactSpace (N ⧸ Γ.subgroupOf N)] (f : leftInvariant I Γ), f.val.val ∈ level I G J →
        constantTerm I Γ N f = 0 → ∀ (r : ℝ) (g : G × D), |r| ≤ R →
        IsContractedAt I Γ N J (r • B) g → ∀ A : ℝ, 0 ≤ A →
        (∀ u ∈ S, ∀ y ∈ Ω',
          ‖(representation ℂ _ (adelicSmoothFunctions I G D) u f).val (g * (y, 1))‖ ≤ A) →
        ∀ y ∈ Ω, ‖f.val.val (g * (y, 1))‖ ≤ C * |r| ^ m * A := by
  classical
  induction m generalizing Ω with
  | zero =>
    exact ⟨{1}, Ω, 1, hΩ, zero_le_one, fun N _ _ _ _ _ f _ _ r g _ _ A _ h y hy ↦ by
      simpa using h 1 (Finset.mem_singleton_self 1) y hy⟩
  | succ m ih =>
    have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
    let b := Module.finBasis ℝ (GroupLieAlgebra I G)
    -- the points `exp (s X) y` for `|s| ≤ R`, `X ∈ B` and `y ∈ Ω` form a compact set
    let K : Set G := (fun p : ℝ × GroupLieAlgebra I G ↦ mulInvariantExp (p.1 • p.2)) ''
      (Icc (-R) R ×ˢ B)
    have hK : IsCompact K := by
      -- the Lie algebra is definitionally the model space `E`, with the same topology
      have hc : Continuous fun p : ℝ × GroupLieAlgebra I G ↦ p.1 • p.2 := by
        exact continuous_smul (M := ℝ) (X := E)
      exact (isCompact_Icc.prod hB).image
        ((contMDiff_mulInvariantExp (I := I) (G := G)).continuous.comp hc)
    obtain ⟨S, Ω', C, hΩ', hC, h⟩ := ih (hK.mul hΩ)
    obtain ⟨c, hc0, hc⟩ := exists_sum_abs_repr_tangentAd_le b hΩ hB
    refine ⟨(S ×ˢ Finset.univ).image fun p ↦
      p.1 * UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] b p.2), Ω', c * C, hΩ', by positivity,
      fun N _ _ _ _ _ f hJ hf r g hr hg A hA hu y hy ↦ ?_⟩
    refine norm_apply_mul_le_of_isContractedAt hJ hf hg y fun X hX s hs ↦ ?_
    obtain ⟨X, hX, rfl⟩ := hX
    have hmem : mulInvariantExp (s • r • X) * y ∈ K * Ω := by
      refine mul_mem_mul ⟨(s * r, X), ⟨abs_le.mp ?_, hX⟩, by simp [mul_smul]⟩ hy
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg r) hs.2).trans hr
    have hi (i) : ‖(derivedAction I G D (1 ⊗ₜ[ℝ] b i) f).val
        (g * (mulInvariantExp (s • r • X) * y, 1))‖ ≤ C * |r| ^ m * A := by
      refine h N ⟨_, derivedAction_mem_leftInvariant f.property (1 ⊗ₜ[ℝ] b i)⟩ ?_ ?_ r g hr hg A
        hA (fun u hu' z hz ↦ ?_) _ hmem
      · simpa [lie_eq_derivedAction] using
          representation_mem_level hJ (UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ[ℝ] b i))
      · rw [← derivedAction_constantTerm, hf, map_zero]
      · simpa [lie_eq_derivedAction] using hu _ (Finset.mem_image.mpr
          ⟨(u, i), Finset.mem_product.mpr ⟨hu', Finset.mem_univ i⟩, rfl⟩) z hz
    rw [map_smul]
    calc _ ≤ |r| * (∑ i, |b.repr (Lie.tangentAd (I := I) y⁻¹ X) i|) * (C * |r| ^ m * A) :=
          norm_derivedAction_smul_le b r _ f.val _ hi
      _ ≤ |r| * c * (C * |r| ^ m * A) := by
          gcongr
          exact hc y hy X hX
      _ = _ := by ring

section Decay

variable {ι : Type*} {N : ι → Subgroup (G × D)} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, SecondCountableTopology (N i)] [∀ i, T2Space (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]
  {H : GroupHeight (G × D)} {S : Set (G × D)} {r : G × D → ℝ} {f : leftInvariant I Γ} {a : ℝ}

/-- **Decay of cuspidal functions of uniform growth.** Let all derivatives of `f` be `O(H ^ a)`, and
let `f` be cuspidal along the subgroups `N i`. If at every point `x` of `S` one of them is
contracted into `r x • B`, for a compact set `B` and a function `r` bounded on `S`, then every
derivative of `f` is `O(r ^ m * H ^ a)` on `S`, for every `m`. -/
theorem representation_isBigO_pow_mul_rpow_of_isContractedAt (hJ : f.val.val ∈ level I G J)
    (hf : f ∈ cuspidalFunctions I Γ N) (hfH : f.val ∈ uniformGrowth I H a)
    {B : Set (GroupLieAlgebra I G)} (hB : IsCompact B) (hr : r =O[𝓟 S] fun _ ↦ (1 : ℝ))
    (hS : ∀ x ∈ S, ∃ i, IsContractedAt I Γ (N i) J (r x • B) x)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (m : ℕ) :
    (representation ℂ _ (adelicSmoothFunctions I G D) u f).val =O[𝓟 S]
      fun x ↦ r x ^ m * H x ^ a := by
  obtain ⟨R, hR⟩ := hr.bound
  obtain ⟨T, Ω, C, hΩ, -, h⟩ :=
    exists_forall_norm_apply_mul_le_of_isContractedAt Γ J hB R m
      (isCompact_singleton (x := (1 : G)))
  obtain ⟨C₁, k, hC₁, hmul⟩ := H.exists_mul_rpow_le a
  obtain ⟨c, hc⟩ := (hΩ.prod (isCompact_singleton (x := (1 : D)))).exists_bound_of_continuousOn
    (H.continuous.pow k).continuousOn
  choose A hA using fun v ↦ (mem_uniformGrowth_iff_exists_norm_le H.nonneg).mp
    (representation_mem_uniformGrowth hfH u) v
  let M := ∑ v ∈ T, |A v|
  refine .of_bound (C * (M * (C₁ * max c 0))) ?_
  filter_upwards [hR, mem_principal_self S] with x hx hxS
  obtain ⟨i, hi⟩ := hS x hxS
  have hHx := Real.rpow_nonneg (H.nonneg x) a
  have key := h (N i) ⟨_, representation_mem_leftInvariant f.property u⟩
    (representation_mem_level hJ u) ?_ (r x) x (by simpa using hx) hi
    (M * (C₁ * max c 0) * H x ^ a) (by positivity) (fun v hv y hy ↦ ?_) 1 rfl
  · simpa [abs_of_nonneg hHx, Prod.mk_one_one, mul_assoc, mul_comm, mul_left_comm] using key
  · rw [← representation_constantTerm, (mem_cuspidalFunctions_iff.mp hf) i, map_zero]
  · refine (hA v _).trans ?_
    have hy' : H (y, 1) ^ k ≤ max c 0 :=
      ((le_abs_self _).trans (hc (y, 1) ⟨hy, rfl⟩)).trans (le_max_left _ _)
    calc _ ≤ M * (C₁ * (H x ^ a * max c 0)) := by
          refine mul_le_mul ((le_abs_self _).trans
            (Finset.single_le_sum (f := fun v ↦ |A v|) (fun _ _ ↦ abs_nonneg _) hv))
            ((hmul _ _).trans ?_) (Real.rpow_nonneg (H.nonneg _) _) (by positivity)
          gcongr
      _ = _ := by ring

/-- **Rapid decay of cuspidal functions of uniform growth.** If at every point `x` of `S` one of the
subgroups `N i` is contracted into `H x ^ (-ε) • B`, for a compact set `B` and some `ε > 0`, then
every derivative of `f` is `O(H ^ b)` on `S`, for every real `b`. -/
theorem representation_isBigO_rpow_of_isContractedAt (hJ : f.val.val ∈ level I G J)
    (hf : f ∈ cuspidalFunctions I Γ N) (hfH : f.val ∈ uniformGrowth I H a)
    {B : Set (GroupLieAlgebra I G)} (hB : IsCompact B) {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ x ∈ S, ∃ i, IsContractedAt I Γ (N i) J (H x ^ (-ε) • B) x)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (b : ℝ) :
    (representation ℂ _ (adelicSmoothFunctions I G D) u f).val =O[𝓟 S] fun x ↦ H x ^ b := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((a - b) / ε)
  have hr : (fun x ↦ H x ^ (-ε)) =O[𝓟 S] fun _ ↦ (1 : ℝ) := .of_norm_le fun x ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (H.nonneg x) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (H.one_le x) (neg_nonpos.mpr hε.le)
  refine (representation_isBigO_pow_mul_rpow_of_isContractedAt hJ hf hfH hB hr hS u m).trans
    (.of_norm_le fun x ↦ ?_)
  rw [← Real.rpow_mul_natCast (H.nonneg x), ← Real.rpow_add (H.pos x),
    Real.norm_of_nonneg (Real.rpow_nonneg (H.nonneg x) _)]
  refine Real.rpow_le_rpow_of_exponent_le (H.one_le x) ?_
  rw [div_le_iff₀ hε] at hm
  linarith

/-- **Rapid decay of cusp forms.** Suppose that for every open subgroup `J` of `D` there is a
compact subset `B` of the Lie algebra such that at every point `x` of `S` one of the subgroups `N i`
is contracted into `H x ^ (-ε) • B`, where `ε > 0`. Then every derivative of a cusp form is
`O(H ^ b)` on `S`, for every real `b`. -/
theorem representation_isBigO_rpow_of_mem_cuspForms (C : Lie.ReductiveCartanDatum I G)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ cuspForms I Γ C.fixedSubgroup N H.one_le)
    {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ J : Subgroup D, IsOpen (J : Set D) → ∃ B : Set (GroupLieAlgebra I G), IsCompact B ∧
      ∀ x ∈ S, ∃ i, IsContractedAt I Γ (N i) J (H x ^ (-ε) • B) x)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (b : ℝ) :
    (representation ℂ _ (adelicSmoothFunctions I G D) u f).val =O[𝓟 S] fun x ↦ H x ^ b := by
  have hfa := (mem_cuspForms.mp hf).1
  obtain ⟨a, -, ha⟩ := hfa.growth.isBigO
  obtain ⟨J, hJ⟩ := mem_iff.mp f.property
  obtain ⟨B, hB, hSB⟩ := hS J.toSubgroup J.isOpen
  exact representation_isBigO_rpow_of_isContractedAt (f := ⟨f, hfa.left⟩) hJ
    (coe_mem_cuspForms_iff (f := ⟨f, hfa.left⟩) |>.mp hf).2
    (mem_uniformGrowth_of_isBigO C hfa.compactFinite hfa.centerFinite ha) hB hε hSB u b

end Decay

end adelicSmoothFunctions

end TauCeti
