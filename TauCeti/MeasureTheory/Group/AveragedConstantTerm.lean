/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete

/-!
# Averaged constant terms and orbital integrals

Let `N` and `K` be subgroups of a group `G` with measures `dn` and `dk`. The **averaged constant
term** of a function `f` on `G` is

`F(a) = ∫_K ∫_N f(k⁻¹ a n k) dn dk`.

In the applications `G = N M K` is an Iwasawa decomposition, `N` is the unipotent radical of a
parabolic subgroup with Levi subgroup `M`, and `a ∈ M`. The averaged constant term determines the
orbital integrals of `f` at the elements `γ` centralized by `M` for which `n ↦ γ⁻¹ n⁻¹ γ n` is a
bijection of `N`, for instance at the regular elements of a split torus `M`
(`MeasureTheory.Measure.smul_orbitalMeasure_eq_smul_map`): the invariant measure on the conjugacy
class of `γ` is a multiple of the image of `dn dk` under `(n, k) ↦ k⁻¹ γ n k`. So these orbital
integrals vanish if `F = 0`.

A function `f` is **strongly cuspidal** along `N` if `∫_N f(x n y) dn = 0` for all `x, y ∈ G`. This
implies `F = 0`.

The integral over `N × K` which defines `F(a)` converges absolutely if `f` is continuous with
compact support, `N` is closed and `K` is compact, also with a continuous weight on `N`.

## Main definitions

* `MeasureTheory.Measure.averagedConstantTerm`: the averaged constant term.
* `MeasureTheory.Measure.IsStronglyCuspidal`: strongly cuspidal functions.

## Main results

* `MeasureTheory.Measure.averagedConstantTerm_smul_of_forall`: the averaged constant term of the
  product with a function which is constant on the elements `k⁻¹ a n k`.
* `MeasureTheory.Measure.integrable_comp_conj_mul`: the integrand `(n, k) ↦ f(k⁻¹ a n k)` is
  integrable for continuous `f` with compact support; with a continuous weight `θ(n)`, this is
  `MeasureTheory.Measure.integrable_smul_comp_conj_mul`.
* `MeasureTheory.Measure.smul_orbitalMeasure_eq_smul_map`: the measure on the conjugacy class of `γ`
  in Iwasawa coordinates.
* `MeasureTheory.Measure.integral_orbitalMeasure_eq_smul_averagedConstantTerm`: the orbital integral
  as a multiple of the averaged constant term.
* `MeasureTheory.Measure.integrable_comp_mul_mul_of_isProperMap`: convergence of the integrals
  `∫_N f(x n y) dn` for a continuous function `f` that is compactly supported modulo `Z`.
* `MeasureTheory.Measure.IsStronglyCuspidal.averagedConstantTerm_eq_zero`: the averaged constant
  term of a strongly cuspidal function is zero.
* `MeasureTheory.Measure.IsStronglyCuspidal.integral_quotient_eq_zero`: a strongly cuspidal function
  is orthogonal, modulo a normal subgroup, to the left `N`-invariant functions.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] {N K : Subgroup G}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The averaged constant term -/

section AveragedConstantTerm

/-- The **averaged constant term** `F(a) = ∫_K ∫_N f(k⁻¹ a n k) dn dk` of a function `f` on `G`, for
measures `lam` on `N` and `κ` on `K`. -/
noncomputable def averagedConstantTerm (lam : Measure N) (κ : Measure K) (f : G → E) (a : G) : E :=
  ∫ k : K, ∫ n : N, f ((k : G)⁻¹ * (a * n) * k) ∂lam ∂κ

variable (lam : Measure N) (κ : Measure K)

theorem averagedConstantTerm_def (f : G → E) (a : G) :
    lam.averagedConstantTerm κ f a = ∫ k : K, ∫ n : N, f ((k : G)⁻¹ * (a * n) * k) ∂lam ∂κ :=
  (rfl)

@[simp]
theorem averagedConstantTerm_zero : lam.averagedConstantTerm κ (0 : G → E) = 0 := by
  ext a
  simp [averagedConstantTerm_def]

@[simp]
theorem averagedConstantTerm_neg (f : G → E) :
    lam.averagedConstantTerm κ (-f) = -lam.averagedConstantTerm κ f := by
  ext a
  simp [averagedConstantTerm_def, integral_neg]

@[simp]
theorem averagedConstantTerm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : G → E) :
    lam.averagedConstantTerm κ (c • f) = c • lam.averagedConstantTerm κ f := by
  ext a
  simp [averagedConstantTerm_def, integral_smul]

/-- If `f` transforms by the scalar `c` under translation by the central element `z`, then so does
its averaged constant term. -/
theorem averagedConstantTerm_mul_of_mem_center {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] {f : G → E} {z : G} (hz : z ∈ Subgroup.center G)
    {c : 𝕜} (hf : ∀ g, f (z * g) = c • f g) (a : G) :
    lam.averagedConstantTerm κ f (z * a) = c • lam.averagedConstantTerm κ f a := by
  have h (k : K) (n : N) : (k : G)⁻¹ * (z * a * n) * k = z * ((k : G)⁻¹ * (a * n) * k) := by
    simp only [← mul_assoc, Subgroup.mem_center_iff.1 hz (k : G)⁻¹]
  simp [averagedConstantTerm_def, h, hf, integral_smul]

/-- If `Φ` is constant on the elements `k⁻¹ a n k`, multiplication by `Φ` multiplies the averaged
constant term at `a` by `Φ a`. -/
theorem averagedConstantTerm_smul_of_forall {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [CompleteSpace E] (f : G → 𝕜) {Φ : G → E} {a : G}
    (hΦ : ∀ (k : K) (n : N), Φ ((k : G)⁻¹ * (a * n) * k) = Φ a) :
    lam.averagedConstantTerm κ (fun g ↦ f g • Φ g) a = lam.averagedConstantTerm κ f a • Φ a := by
  simp [averagedConstantTerm_def, hΦ, integral_smul_const]

variable {lam κ}

/-- The averaged constant term is additive, for functions integrable over `N × K`. -/
theorem averagedConstantTerm_add [SFinite lam] [SFinite κ] {f g : G → E} {a : G}
    (hf : Integrable (fun p : N × K ↦ f ((p.2 : G)⁻¹ * (a * p.1) * p.2)) (lam.prod κ))
    (hg : Integrable (fun p : N × K ↦ g ((p.2 : G)⁻¹ * (a * p.1) * p.2)) (lam.prod κ)) :
    lam.averagedConstantTerm κ (f + g) a =
      lam.averagedConstantTerm κ f a + lam.averagedConstantTerm κ g a := by
  have h := integral_add hf hg
  rw [integral_prod_symm _ hf, integral_prod_symm _ hg, integral_prod_symm _ (by exact hf.add hg)]
    at h
  simpa only [averagedConstantTerm_def, Pi.add_apply] using h

/-- The averaged constant term at `a` is the integral of `f` for the image of `dn dk` under
`(n, k) ↦ k⁻¹ a n k`. -/
theorem integral_map_eq_averagedConstantTerm [MeasurableMul₂ G] [MeasurableInv G] [SFinite lam]
    [SFinite κ] {f : G → E} {a : G}
    (hf : AEStronglyMeasurable f ((lam.prod κ).map fun p ↦ (p.2 : G)⁻¹ * (a * p.1) * p.2))
    (hi : Integrable (fun p : N × K ↦ f ((p.2 : G)⁻¹ * (a * p.1) * p.2)) (lam.prod κ)) :
    ∫ g, f g ∂(lam.prod κ).map (fun p ↦ (p.2 : G)⁻¹ * (a * p.1) * p.2) =
      lam.averagedConstantTerm κ f a := by
  rw [integral_map (by fun_prop) hf, integral_prod_symm _ hi, averagedConstantTerm_def]

section Integrable

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace K]
  [OpensMeasurableSpace (N × K)] [IsFiniteMeasureOnCompacts lam] [IsFiniteMeasureOnCompacts κ]
  {f : G → E}

omit [NormedSpace ℝ E] in
/-- For a closed subgroup `N`, a compact subgroup `K`, a continuous function `f` with compact
support and a continuous weight `θ` on `N`, the function `(n, k) ↦ θ(n) f(k⁻¹ a n k)` is integrable
on `N × K`. -/
theorem integrable_smul_comp_conj_mul {R : Type*} [TopologicalSpace R] [SMulZeroClass R E]
    [ContinuousSMul R E] (hN : IsClosed (N : Set G)) {θ : N → R} (hθ : Continuous θ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (a : G) :
    Integrable (fun p : N × K ↦ θ p.1 • f ((p.2 : G)⁻¹ * (a * p.1) * p.2)) (lam.prod κ) := by
  -- If `g = k⁻¹ a n k` is in the support of `f`, then `n = a⁻¹ k g k⁻¹` is in a compact set.
  have hS : IsCompact ((fun p : G × G ↦ a⁻¹ * (p.1 * p.2 * p.1⁻¹)) ''
      ((K : Set G) ×ˢ tsupport f)) :=
    ((isCompact_iff_compactSpace.2 ‹_›).prod hfc).image (by fun_prop)
  have hc : HasCompactSupport fun p : N × K ↦ f ((p.2 : G)⁻¹ * (a * p.1) * p.2) := by
    refine .intro ((hN.isClosedEmbedding_subtypeVal.isCompact_preimage hS).prod isCompact_univ) ?_
    rintro ⟨n, k⟩ hnk
    by_contra hne
    exact hnk ⟨⟨(k, (k : G)⁻¹ * (a * n) * k), ⟨k.property, subset_tsupport f hne⟩, by
      simp [mul_assoc]⟩, mem_univ k⟩
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.smul_left

omit [NormedSpace ℝ E] in
/-- For a closed subgroup `N`, a compact subgroup `K` and a continuous function `f` with compact
support, the integrand `(n, k) ↦ f(k⁻¹ a n k)` of the averaged constant term is integrable on
`N × K`. -/
theorem integrable_comp_conj_mul (hN : IsClosed (N : Set G)) (hf : Continuous f)
    (hfc : HasCompactSupport f) (a : G) :
    Integrable (fun p : N × K ↦ f ((p.2 : G)⁻¹ * (a * p.1) * p.2)) (lam.prod κ) := by
  simpa only [one_smul] using
    integrable_smul_comp_conj_mul hN (θ := fun _ ↦ (1 : ℤ)) continuous_const hf hfc a

end Integrable

end AveragedConstantTerm

/-! ### Orbital integrals -/

section Orbital

variable [MeasurableMul₂ G] [MeasurableInv G] {H : Subgroup G}
  {lam : Measure N} [SFinite lam] {κ : Measure K} [SFinite κ]
  {ν : Measure H} [SFinite ν] [HasOrbitCutoff ν G] {μ : Measure G} {γ : G} {c J : ℝ≥0∞}

/-- **The orbital measure in Iwasawa coordinates.** Let `γ` be centralized by `H`. Suppose that
`dm dn dk` is `c μ` in the coordinates `m n k` of `G = H N K`, and that the substitution
`n⁻¹ γ n = γ n'` multiplies integrals over `N` by `J`. Then `c` times the orbital measure of `γ`,
for the measures `μ` on `G` and `ν` on `H`, is `J` times the image of `dn dk` under
`(n, k) ↦ k⁻¹ γ n k`. -/
theorem smul_orbitalMeasure_eq_smul_map (hH : H ≤ Subgroup.centralizer {γ})
    (h_iwa : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ k : K, ∫⁻ m : H, ∫⁻ n : N, f (m * n * k) ∂lam ∂ν ∂κ = c * ∫⁻ g, f g ∂μ)
    (h_comm : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ n : N, f ((n : G)⁻¹ * γ * n) ∂lam = J * ∫⁻ n : N, f (γ * n) ∂lam) :
    c • μ.orbitalMeasure ν hH =
      J • (lam.prod κ).map fun p ↦ (p.2 : G)⁻¹ * (γ * p.1) * p.2 := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := G)
  have hβm := hβ.measurable
  rw [lintegral_smul_measure, lintegral_smul_measure,
    lintegral_orbitalMeasure _ _ _ hf.aemeasurable, lintegral_map hf (by fun_prop),
    lintegral_prod_symm _ (by fun_prop), cutoffMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ hβm (by fun_prop), smul_eq_mul, smul_eq_mul,
    ← h_iwa _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun k ↦ ?_
  rw [← h_comm (fun g ↦ f ((k : G)⁻¹ * g * k)) (by fun_prop),
    lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun n ↦ ?_
  -- The integrand depends on `m` only through the cutoff, whose integral over `H` is `1`.
  have h (m : H) : (m * n * k : G)⁻¹ * γ * (m * n * k) = (k : G)⁻¹ * ((n : G)⁻¹ * γ * n) * k := by
    have hm := Subgroup.mem_centralizer_singleton_iff.1 (hH m.property)
    calc _ = (k : G)⁻¹ * (n : G)⁻¹ * ((m : G)⁻¹ * (γ * m)) * n * k := by group
      _ = _ := by rw [← hm]; group
  have h_one := hβ.lintegral_smul ((n : G) * k)
  simp only [Subgroup.smul_def, smul_eq_mul, ← mul_assoc] at h_one
  simp only [Pi.mul_apply, h]
  rw [lintegral_mul_const _ (by fun_prop), h_one, one_mul]

/-- **Orbital integrals are multiples of averaged constant terms.** In the setting of
`MeasureTheory.Measure.smul_orbitalMeasure_eq_smul_map`, with `0 < c < ∞`, the orbital integral of
`f` at `γ` is `J / c` times the averaged constant term of `f` at `γ`. -/
theorem integral_orbitalMeasure_eq_smul_averagedConstantTerm (hH : H ≤ Subgroup.centralizer {γ})
    (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (h_iwa : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ k : K, ∫⁻ m : H, ∫⁻ n : N, f (m * n * k) ∂lam ∂ν ∂κ = c * ∫⁻ g, f g ∂μ)
    (h_comm : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ n : N, f ((n : G)⁻¹ * γ * n) ∂lam = J * ∫⁻ n : N, f (γ * n) ∂lam)
    {f : G → E}
    (hf : AEStronglyMeasurable f ((lam.prod κ).map fun p ↦ (p.2 : G)⁻¹ * (γ * p.1) * p.2))
    (hi : Integrable (fun p : N × K ↦ f ((p.2 : G)⁻¹ * (γ * p.1) * p.2)) (lam.prod κ)) :
    ∫ g, f g ∂μ.orbitalMeasure ν hH = (J / c).toReal • lam.averagedConstantTerm κ f γ := by
  have h : μ.orbitalMeasure ν hH =
      (J / c) • (lam.prod κ).map fun p ↦ (p.2 : G)⁻¹ * (γ * p.1) * p.2 := by
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← smul_orbitalMeasure_eq_smul_map hH h_iwa h_comm,
      smul_smul, ENNReal.inv_mul_cancel hc₀ hc, one_smul]
  rw [h, integral_smul_measure, integral_map_eq_averagedConstantTerm hf hi]

end Orbital

/-! ### Strongly cuspidal functions -/

section StronglyCuspidal

/-- A function `f` on `G` is **strongly cuspidal** along the subgroup `N` with measure `lam` if
`∫_N f(x n y) dn = 0` for all `x, y ∈ G`. -/
def IsStronglyCuspidal (lam : Measure N) (f : G → E) : Prop :=
  ∀ x y : G, ∫ n : N, f (x * n * y) ∂lam = 0

variable {lam : Measure N} {f g : G → E}

theorem isStronglyCuspidal_iff :
    lam.IsStronglyCuspidal f ↔ ∀ x y : G, ∫ n : N, f (x * n * y) ∂lam = 0 :=
  Iff.rfl

omit [NormedSpace ℝ E] in
/-- **Convergence of the integrals over `N`.** Let `Z` be a normal subgroup of `G`, for instance the
centre, such that `N` maps properly to `G ⧸ Z`. If a continuous function `f` on `G` is supported
over a compact subset of `G ⧸ Z`, then `n ↦ f(x n y)` is integrable on `N` for all `x, y ∈ G`. -/
theorem integrable_comp_mul_mul_of_isProperMap [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [IsFiniteMeasureOnCompacts lam] {Z : Subgroup G} [Z.Normal]
    (hN : IsProperMap fun n : N ↦ ((n : G) : G ⧸ Z)) (hf : Continuous f) {S : Set (G ⧸ Z)}
    (hS : IsCompact S) (hfS : ∀ g ∈ support f, (g : G ⧸ Z) ∈ S) (x y : G) :
    Integrable (fun n : N ↦ f (x * n * y)) lam := by
  refine (hf.comp (by fun_prop : Continuous fun n : N ↦ x * n * y)).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (hN.isCompact_preimage
      (((Homeomorph.mulLeft (x : G ⧸ Z)).trans (.mulRight (y : G ⧸ Z))).isCompact_preimage.2 hS))
      fun n hn ↦ ?_)
  simpa using hfS _ hn

namespace IsStronglyCuspidal

theorem integral_eq_zero (hf : lam.IsStronglyCuspidal f) (x y : G) :
    ∫ n : N, f (x * n * y) ∂lam = 0 :=
  hf x y

variable (lam) in
@[simp]
theorem zero : lam.IsStronglyCuspidal (0 : G → E) := fun _ _ ↦ by simp

theorem neg (hf : lam.IsStronglyCuspidal f) : lam.IsStronglyCuspidal (-f) := fun x y ↦ by
  simp [integral_neg, hf.integral_eq_zero]

theorem add (hf : lam.IsStronglyCuspidal f) (hg : lam.IsStronglyCuspidal g)
    (hfi : ∀ x y : G, Integrable (fun n : N ↦ f (x * n * y)) lam)
    (hgi : ∀ x y : G, Integrable (fun n : N ↦ g (x * n * y)) lam) :
    lam.IsStronglyCuspidal (f + g) := fun x y ↦ by
  simp only [Pi.add_apply]
  rw [integral_add (hfi x y) (hgi x y), hf.integral_eq_zero, hg.integral_eq_zero, add_zero]

theorem const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (hf : lam.IsStronglyCuspidal f) (c : 𝕜) :
    lam.IsStronglyCuspidal (c • f) := fun x y ↦ by
  simp [integral_smul, hf.integral_eq_zero]

/-- Two-sided translates of strongly cuspidal functions are strongly cuspidal. -/
theorem comp_mul_mul (hf : lam.IsStronglyCuspidal f) (a b : G) :
    lam.IsStronglyCuspidal fun g ↦ f (a * g * b) := fun x y ↦ by
  simpa only [mul_assoc] using hf.integral_eq_zero (a * x) (y * b)

/-- **The averaged constant term of a strongly cuspidal function is zero.** -/
theorem averagedConstantTerm_eq_zero (hf : lam.IsStronglyCuspidal f) (κ : Measure K) :
    lam.averagedConstantTerm κ f = 0 := by
  ext a
  simp [averagedConstantTerm_def, ← mul_assoc, hf.integral_eq_zero]

/-- **Orthogonality modulo a normal subgroup.** Let `Z` be a closed normal subgroup of `G`, for
instance the centre, such that `N` maps properly to `G ⧸ Z`. Let `f` be strongly cuspidal along `N`
and `φ` left invariant under `N`, and suppose that `f φ` is the pullback of a function `F` on
`G ⧸ Z`. Then `∫_{G ⧸ Z} F = 0`. Neither `f` nor `φ` need be invariant under `Z`. -/
theorem integral_quotient_eq_zero [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {Z : Subgroup G} [Z.Normal]
    [IsClosed (Z : Set G)] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] [lam.IsHaarMeasure]
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] {f : G → 𝕜} (hf : lam.IsStronglyCuspidal f)
    (hN : IsProperMap fun n : N ↦ ((n : G) : G ⧸ Z)) (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure]
    {φ : G → E} (hφ : ∀ (n : N) (g : G), φ (n * g) = φ g) {F : G ⧸ Z → E}
    (hF : ∀ g : G, F g = f g • φ g) : ∫ x, F x ∂μ = 0 := by
  by_cases hE : CompleteSpace E; swap
  · exact integral_of_not_completeSpace hE
  -- The image of `N` in `G ⧸ Z` is a closed subgroup, and the image of `dn` is its Haar measure.
  let q : N →* N.map (QuotientGroup.mk' Z) := (QuotientGroup.mk' Z).subgroupMap N
  have hq : IsProperMap q := isProperMap_of_comp_of_inj
    ((QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _) continuous_subtypeVal hN
    Subtype.val_injective
  have hcl : IsClosed (N.map (QuotientGroup.mk' Z) : Set (G ⧸ Z)) := by
    convert hN.isClosedMap.isClosed_range
    ext x
    simp
  have : LocallyCompactSpace (N.map (QuotientGroup.mk' Z)) := hcl.locallyCompactSpace
  have : (lam.map q).IsHaarMeasure :=
    isHaarMeasure_map lam q hq.continuous ((QuotientGroup.mk' Z).subgroupMap_surjective N)
      (isProperMap_iff_tendsto_cocompact.1 hq).2
  have := Subgroup.hasOrbitCutoff_of_isClosed (G := G ⧸ Z) (lam.map q).inv
  refine integral_eq_zero_of_forall_integral_smul_eq_zero (ν := lam.map q) fun x ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  by_cases hi : AEStronglyMeasurable (fun h : N.map (QuotientGroup.mk' Z) ↦ F (h • (g : G ⧸ Z)))
    (lam.map q); swap
  · exact integral_non_aestronglyMeasurable hi
  have h (n : N) : F (q n • (g : G ⧸ Z)) = f (1 * n * g) • φ g := by
    rw [← hφ n g, one_mul, ← hF]
    simp [q, Subgroup.smul_def]
  rw [integral_map hq.continuous.aemeasurable hi]
  simp_rw [h, integral_smul_const, hf.integral_eq_zero, zero_smul]

end IsStronglyCuspidal

end StronglyCuspidal

end MeasureTheory.Measure
