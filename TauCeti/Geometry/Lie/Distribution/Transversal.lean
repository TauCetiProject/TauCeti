/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Distribution.EnvelopingAlgebra
public import TauCeti.Geometry.Lie.Distribution.HaarDensity
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Interior
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Geometry.Lie.InvariantVectorField.Exponential
import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Complex
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Derivation.PrincipalSymbol

/-!
# Transversal derivatives of densities on a compact subgroup

Let `K` be a compact subgroup of a real Lie group `G`, with normalized Haar measure `dk`, and let
`X₁, …, Xₙ` be elements of the Lie algebra of `G` which are linearly independent modulo the
directions `Y` with `exp (t Y) ∈ K` for all `t`. This file shows that the distributions
`X_{i₁} * ⋯ * X_{iᵣ} * (a · dk)`, with continuous densities `a` on `K` and with one ordering of the
word `i₁ ⋯ iᵣ` for each exponent vector, are independent: if a finite sum of them vanishes, then
every density is zero.

The proof is the leading order argument for differential operators. There is a smooth function `F`
on `G`, invariant under right translation by `K`, which vanishes at `1` and has prescribed
derivatives `X_i F (1) = ℓ_i`. If `N` is the largest length of a word with a nonzero density, then
the value of the sum at `F ^ N * g` only involves the words of length `N`, and it is `N!` times the
integral over `K` of `∑ ℓ_{i₁} ⋯ ℓ_{i_N} a g`. As `ℓ` varies, this determines the densities `a`.

## Main results

* `TauCeti.CompactlySupportedDistribution.ofLieAlgebra_mul_haarDensity_one_eq_zero_iff`: a direction
  `Y` annihilates `dk` if and only if `exp (t Y) ∈ K` for all `t`.
* `TauCeti.CompactlySupportedDistribution.eq_zero_of_sum_list_prod_mul_haarDensity_eq_zero`:
  the independence of the transversal derivatives of densities.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I and Appendix B.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff LieGroup Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.CompactlySupportedDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [SigmaCompactSpace G]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (I K) in
/-- The average `x ↦ ∫ f (x k) dk` of a smooth function over the right translations by `K`. -/
private def average : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := convolutionOperator (haarDensity I K 1)

private theorem average_apply (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) :
    average I K f x = ∫ k : K, f (x * k) ∂haarProb K := by
  simp [average, convolutionOperator_apply_apply]

/-- The average is right `K`-invariant. -/
private theorem average_apply_mul (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (x : G) (k : K) :
    average I K f (x * k) = average I K f x := by
  have h : delta (k : G) * haarDensity I K 1 = haarDensity I K 1 := by
    rw [delta_mul_haarDensity]
    congr 1
  have h' := congr(convolutionOperator $h f x)
  simpa [map_mul, average] using h'

private theorem average_conj (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    average I K (ContMDiffMap.conj f) = ContMDiffMap.conj (average I K f) := by
  ext x
  simp [average_apply, integral_conj]

section
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **The infinitesimal stabilizer of the Haar measure of `K`.** The distribution `Y * dk` vanishes
if and only if the one-parameter subgroup `t ↦ exp (t Y)` lies in `K`. -/
theorem ofLieAlgebra_mul_haarDensity_one_eq_zero_iff {Y : GroupLieAlgebra I G} :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    ofLieAlgebra Y * haarDensity I K 1 = 0 ↔
      ∀ t : ℝ, mulInvariantExp (I := I) (t • Y) ∈ K := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have hd (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ average I K f (mulInvariantExp (I := I) (s • Y)))
        (convolutionOperator (ofLieAlgebra Y * haarDensity I K 1) f
          (mulInvariantExp (I := I) (t • Y))) t := by
    have hf := ((average I K f).contMDiff.mdifferentiable (by simp)
      (1 * mulInvariantExp (I := I) (t • Y))).hasDerivAt_apply_mul_mulInvariantExp_smul
    simpa [average] using hf
  constructor
  · intro h t
    by_contra ht
    have hdisj : Disjoint ((mulInvariantExp (I := I) (t • Y) * ·) '' (K : Set G)) K := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, hk, rfl⟩ hk'
      exact ht ((K.mul_mem_cancel_right hk).1 hk')
    obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I
      (hK.image (continuous_const_mul _)).isClosed hK.isClosed hdisj
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd (ContMDiffMap.ofReal f) s).differentiableAt)
      (fun s ↦ by rw [(hd _ s).deriv, h]; simp) t 0
    have h0 (k : K) : f (mulInvariantExp (I := I) (t • Y) * k) = 0 := hf0 ⟨k, k.property, rfl⟩
    have h1 (k : K) : f k = 1 := hf1 k.property
    simp [average_apply, h0, h1, mulInvariantExp_zero] at hc
  · intro h
    ext f
    rw [← convolutionOperator_apply_one]
    have h0 := (hd f 0).unique (((hasDerivAt_const (0 : ℝ) (average I K f 1))).congr_of_eventuallyEq
      (.of_forall fun s ↦ by simpa using average_apply_mul f 1 ⟨_, h s⟩))
    simpa [mulInvariantExp_zero] using h0
end

/-! ### The leading order -/

variable {κ : Type*}

/-- Right differentiation in the direction `X`, as a derivation. -/
private def rightDerivation (X : GroupLieAlgebra I G) :
    Derivation ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ :=
  .mk' (smoothRightDeriv X) (smoothRightDeriv_mul X)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [SigmaCompactSpace G] in
private theorem coe_rightDerivation (X : GroupLieAlgebra I G) :
    (rightDerivation X : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) = smoothRightDeriv X := rfl

omit [IsTopologicalGroup G] in
/-- The distribution `X₁ * ⋯ * Xₙ` acts on smooth functions by iterated right differentiation. -/
private theorem convolutionOperator_list_prod_ofLieAlgebra (X : κ → GroupLieAlgebra I G)
    (l : List κ) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    convolutionOperator (l.map fun i ↦ ofLieAlgebra (X i)).prod f =
      (l.map fun i ↦ (rightDerivation (X i) : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)).prod f := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih,
      convolutionOperator_ofLieAlgebra, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      coe_rightDerivation]

omit [IsTopologicalGroup G] in
/-- The value of `X₁ * ⋯ * Xₙ` is an iterated right derivative at the identity. -/
private theorem list_prod_ofLieAlgebra_apply (X : κ → GroupLieAlgebra I G) (l : List κ)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ((l.map fun i ↦ ofLieAlgebra (X i)).prod : CompactlySupportedDistribution I G) f =
      (l.map fun i ↦ (rightDerivation (X i) : Module.End ℂ C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)).prod f 1 := by
  rw [← convolutionOperator_apply_one, convolutionOperator_list_prod_ofLieAlgebra]

omit [IsTopologicalGroup G] in
private theorem list_prod_ofLieAlgebra_apply_pow_mul_of_lt (X : κ → GroupLieAlgebra I G)
    {l : List κ} {F : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} (hF : F 1 = 0) {N : ℕ} (hN : l.length < N)
    (g : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ((l.map fun i ↦ ofLieAlgebra (X i)).prod : CompactlySupportedDistribution I G) (F ^ N * g) =
      0 := by
  have h := apply_pow_smul_mem_smul_top
    (Derivation.list_prod_mem_differentialOperators (R := ℂ) (A := C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯)
      (fun i ↦ rightDerivation (X i)) l) hN (mem_complexSmoothVanishingIdeal_iff.2 hF) g
  rw [smul_eq_mul, Ideal.mul_top, smul_eq_mul, mem_complexSmoothVanishingIdeal_iff] at h
  rw [list_prod_ofLieAlgebra_apply, h]

omit [IsTopologicalGroup G] in
private theorem list_prod_ofLieAlgebra_apply_pow_mul (X : κ → GroupLieAlgebra I G)
    (l : List κ) {F : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} (hF : F 1 = 0) (g : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ((l.map fun i ↦ ofLieAlgebra (X i)).prod : CompactlySupportedDistribution I G)
        (F ^ l.length * g) =
      l.length.factorial * ((l.map fun i ↦
        (ofLieAlgebra (X i) : CompactlySupportedDistribution I G) F).prod * g 1) := by
  have h := Derivation.list_prod_apply_pow_mul_sub_mem (fun i ↦ rightDerivation (X i)) l
    (mem_complexSmoothVanishingIdeal_iff.2 hF) g
  let ev := ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℝ, ℂ)) (n := ∞) (R := ℂ) (1 : G)
  have hev (i : κ) : ev (rightDerivation (X i) F) = ofLieAlgebra (X i) F :=
    (smoothRightDeriv_apply_one (X i) F).trans (ofLieAlgebra_apply (X i) F).symm
  -- Evaluation at the identity is a homomorphism of rings.
  replace h := sub_eq_zero.1
    ((map_sub ev _ _).symm.trans (mem_complexSmoothVanishingIdeal_iff.1 h))
  rw [map_nsmul, map_mul ev (List.prod _) g, map_list_prod, List.map_map, nsmul_eq_mul] at h
  simp only [Function.comp_def, hev] at h
  exact (list_prod_ofLieAlgebra_apply X l _).trans h

/-- **Prescribing the transversal derivatives of a right `K`-invariant function.** -/
private theorem exists_invariant_forall_ofLieAlgebra_apply_eq [Finite κ]
    {X : κ → GroupLieAlgebra I G}
    (hX : LinearIndependent ℂ fun i ↦
      (eval (I := I) (G := G)).flip (ofLieAlgebra (X i) * haarDensity I K 1)) (ℓ : κ → ℂ) :
    ∃ F : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯, F 1 = 0 ∧ (∀ x (k : K), F (x * k) = F x) ∧
      ∀ i, ofLieAlgebra (X i) F = ℓ i := by
  obtain ⟨f, hf⟩ := hX.pi_surjective ℓ
  have hc (X : GroupLieAlgebra I G) : ofLieAlgebra X (1 : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) = 0 := by
    rw [ofLieAlgebra_apply, ContMDiffMap.coe_one, Pi.one_def, mvfderiv_const, zero_apply]
  refine ⟨average I K f - average I K f 1 • 1, by simp,
    fun x k ↦ by simp [average_apply_mul], fun i ↦ ?_⟩
  rw [map_sub, map_smul, hc, smul_zero, sub_zero, ← congrFun hf i]
  simp [average, mul_apply, -ofLieAlgebra_apply]

section
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- If no nontrivial real combination of the `X i` generates a one-parameter subgroup of `K`, then
the functionals `f ↦ (X i * dk) f` are linearly independent over `ℂ`. -/
private theorem linearIndependent_eval_flip [Fintype κ] {X : κ → GroupLieAlgebra I G}
    (hX : haveI : T2Space G := I.t2Space_of_lieGroup ∞
      ∀ c : κ → ℝ, (∀ t : ℝ, mulInvariantExp (I := I) (t • ∑ i, c i • X i) ∈ K) → c = 0) :
    LinearIndependent ℂ fun i ↦
      (eval (I := I) (G := G)).flip (ofLieAlgebra (X i) * haarDensity I K 1) := by
  have hreal (c : κ → ℝ) (hc : ∀ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      ∑ i, (c i : ℂ) * (ofLieAlgebra (X i) * haarDensity I K 1) f = 0) : c = 0 := by
    refine hX c (ofLieAlgebra_mul_haarDensity_one_eq_zero_iff.1 (ext fun f ↦ ?_))
    rw [map_sum, Finset.sum_mul, ← eval_apply, map_sum]
    simp only [map_smul, smul_mul_assoc, ← Complex.coe_smul, eval_apply]
    simpa using hc f
  have hconj (i : κ) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
      (ofLieAlgebra (X i) * haarDensity I K 1) (ContMDiffMap.conj f) =
        (starRingEnd ℂ) ((ofLieAlgebra (X i) * haarDensity I K 1) f) := by
    have h := congr($(smoothRightDeriv_conj (X i) (average I K f)) 1)
    rw [← average_conj] at h
    simpa [average, mul_apply, ← convolutionOperator_apply_one (ofLieAlgebra (X i)),
      -ofLieAlgebra_apply] using h
  -- By conjugation, the real and the imaginary parts of the coefficients also give relations.
  refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
  replace hc (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
      ∑ i, c i * (ofLieAlgebra (X i) * haarDensity I K 1) f = 0 := by
    simpa using congr($hc f)
  have hc' (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
      ∑ i, (starRingEnd ℂ) (c i) * (ofLieAlgebra (X i) * haarDensity I K 1) f = 0 := by
    simpa [hconj] using congr((starRingEnd ℂ) $(hc (ContMDiffMap.conj f)))
  apply Complex.ext
  · refine congrFun (hreal (fun i ↦ (c i).re) fun f ↦ ?_) i
    simp only [Complex.re_eq_add_conj, add_div, add_mul, Finset.sum_add_distrib,
      div_mul_eq_mul_div, ← Finset.sum_div, hc, hc']
    simp
  · refine congrFun (hreal (fun i ↦ (c i).im) fun f ↦ ?_) i
    simp only [Complex.im_eq_sub_conj, sub_div, sub_mul, Finset.sum_sub_distrib,
      div_mul_eq_mul_div, ← Finset.sum_div, hc, hc']
    simp

/-- **The leading order of a sum of transversal derivatives of densities.** Let `F` be right
`K`-invariant with `F 1 = 0`, and let the word `l = i₁ ⋯ iᵣ` have length at most `N`. If `r = N`,
then the value of `X_{i₁} * ⋯ * X_{iᵣ} * (a · dk)` at `F ^ N * g` is `N!` times the product of the
derivatives `X_{iⱼ} F (1)` and of the value of `a · dk` at `g`. If `r < N`, it is zero. -/
private theorem list_prod_ofLieAlgebra_mul_haarDensity_apply_pow_mul (X : κ → GroupLieAlgebra I G)
    {F : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯} (hF1 : F 1 = 0) (hFK : ∀ x (k : K), F (x * k) = F x)
    {l : List κ} {N : ℕ} (hl : l.length ≤ N) (a : C(K, ℂ)) (g : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ((l.map fun i ↦ ofLieAlgebra (X i)).prod * haarDensity I K a) (F ^ N * g) =
      if l.length = N then N.factorial * ((l.map fun i ↦
        (ofLieAlgebra (X i) : CompactlySupportedDistribution I G) F).prod * haarDensity I K a g)
      else 0 := by
  have hR (k : K) : (F ^ N * g).comp (𝑹 I (k : G)) = F ^ N * g.comp (𝑹 I (k : G)) := by
    ext x
    simp [hFK]
  rw [mul_haarDensity_apply]
  simp only [mul_delta_apply, hR]
  split_ifs with hN
  · subst hN
    simp only [list_prod_ofLieAlgebra_apply_pow_mul X l hF1, haarDensity_apply,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    simp only [ContMDiffMap.comp_apply, R_apply, one_mul]
    ring
  · simp [list_prod_ofLieAlgebra_apply_pow_mul_of_lt X hF1 (hl.lt_of_ne hN)]

/-- **Transversal derivatives of densities are independent.** Let `X₁, …, Xₙ` be elements of the Lie
algebra of `G` such that no nontrivial real combination `Y` of them satisfies `exp (t Y) ∈ K` for
all `t`. For every exponent vector `α` choose a word `l α` in which the letter `i` occurs `α i`
times, and let `X_{l α}` be the convolution product of its letters. If
`∑ α, X_{l α} * (a α · dk) = 0`, for continuous densities `a α` on `K`, then all the densities are
zero. -/
theorem eq_zero_of_sum_list_prod_mul_haarDensity_eq_zero [Fintype κ]
    {X : κ → GroupLieAlgebra I G}
    (hX : haveI : T2Space G := I.t2Space_of_lieGroup ∞
      ∀ c : κ → ℝ, (∀ t : ℝ, mulInvariantExp (I := I) (t • ∑ i, c i • X i) ∈ K) → c = 0)
    {l : (κ →₀ ℕ) → List κ} (hl : ∀ α, (l α : Multiset κ) = Finsupp.toMultiset α)
    {a : (κ →₀ ℕ) →₀ C(K, ℂ)}
    (h : (a.sum fun α b ↦ ((l α).map fun i ↦ ofLieAlgebra (X i)).prod * haarDensity I K b) = 0) :
    a = 0 := by
  by_contra ha
  -- Let `N` be the largest length of a word with a nonzero density.
  obtain ⟨α₀, hα₀, hmax⟩ := a.support.exists_max_image (fun α ↦ (l α).length)
    (Finsupp.support_nonempty_iff.2 ha)
  -- The densities of the words of length `N` satisfy `∑ ℓ ^ α a α = 0` for all `ℓ`.
  have hsum (ℓ : κ → ℂ) :
      ∑ α ∈ a.support with (l α).length = (l α₀).length, (∏ i, ℓ i ^ α i) • a α = 0 := by
    have hprod (α : κ →₀ ℕ) : ((l α).map ℓ).prod = ∏ i, ℓ i ^ α i := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, hl, Finsupp.prod_map_toMultiset,
        Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    refine haarDensity_injective (I := I) (ext fun g ↦ ?_)
    obtain ⟨F, hF1, hFK, hF⟩ :=
      exists_invariant_forall_ofLieAlgebra_apply_eq (linearIndependent_eval_flip hX) ℓ
    have h0 := congr(eval (F ^ (l α₀).length * g) $h)
    rw [Finsupp.sum, map_sum, map_zero, Finset.sum_congr rfl fun α hα ↦ (eval_apply _ _).trans
      (list_prod_ofLieAlgebra_mul_haarDensity_apply_pow_mul X hF1 hFK (hmax α hα) (a α) g),
      ← Finset.sum_filter, ← Finset.mul_sum] at h0
    rw [← eval_apply, map_sum, map_sum]
    simpa [Nat.factorial_ne_zero, hF, hprod] using h0
  -- A polynomial with coefficients in a vector space which vanishes everywhere is zero.
  have h0 := eq_zero_of_forall_sum_prod_pow_smul_eq_zero (K := ℂ)
    (s := (a.support.filter fun α ↦ (l α).length = (l α₀).length).map
      Finsupp.equivFunOnFinite.toEmbedding)
    (c := fun α ↦ a (Finsupp.equivFunOnFinite.symm α)) (fun ℓ ↦ by simpa using hsum ℓ)
    (α := α₀) (by simpa using hα₀)
  exact Finsupp.mem_support_iff.1 hα₀ (by simpa using h0)

end

end TauCeti.CompactlySupportedDistribution
