/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Wick
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.Polynomial.Hermite.PerfectMatching

/-!
# The expected determinant of a Gaussian matrix

Let `Δ` be a random square matrix, indexed by a finite type `ι` with `n` elements, whose entries
are jointly Gaussian and centred with covariances

`E Δᵢⱼ Δₖₗ = ℰ(i, j, k, l) - δᵢⱼ δₖₗ`

for a function `ℰ` that is unchanged when the two row indices `i` and `k` are exchanged. Then
`det (Δ - x I)` is integrable and its mean does not depend on `ℰ`:

`E det (Δ - x I) = (-1)ⁿ Hₙ(x)`,

with `Hₙ` the probabilists' Hermite polynomial `Polynomial.hermite n`. This is the computation
behind the mean Euler characteristic of the excursion sets of a stationary Gaussian field: after
normalisation, the Hessian of such a field at a critical point, conditioned on the value of the
field, is a matrix of this kind, and its expected determinant gives the Hermite factor of the
Kac–Rice integrand.
Adler and Taylor state the identity for symmetric `Δ` and a function `ℰ` symmetric in all four
indices; symmetry of `Δ` is not assumed here, and of `ℰ` only the exchange of the row indices
is used.

## Main results

* `TauCeti.integrable_det_sub_smul_one`: the determinant of a matrix with jointly Gaussian
  entries, shifted by a multiple of the identity, is integrable.
* `TauCeti.integral_det_sub_smul_one`: `E det (Δ - x I) = (-1)ⁿ Hₙ(x)`.

## Proof

Expand `det (Δ - x I)` over permutations `σ` and, for each `σ`, the product
`∏ᵢ (Δ_{σ i, i} - x δ_{σ i, i})` over the set `S` of positions where the entry of `Δ` is taken.
The Wick–Isserlis formula
(`ProbabilityTheory.HasGaussianLaw.integral_prod_sub_eq_sum_perfectMatching`) writes the mean of
`∏_{i ∈ S} Δ_{σ i, i}` as a sum over perfect matchings `M` of `S` of products of covariances.
For fixed `S` and `M`, split each covariance into its `ℰ` part and its `δδ` part. A choice that
takes the `ℰ` part on some pair `{a, b}` of `M` cancels against the same choice for `σ ∘ (a b)`:
the sign of the permutation changes, and nothing else does, by the symmetry of `ℰ`. What
survives forces `σ = 1` and contributes `(-1)^{|M|} (-x)^{n - |S|}`. Summed over `S` and `M`
this is `Hₙ(-x)` (`Polynomial.aeval_hermite_card_eq_sum_perfectMatching`, the expansion of `Hₙ`
as the matching polynomial of the complete graph), which is `(-1)ⁿ Hₙ(x)` by parity.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Lemma 11.6.2 and
  Corollary 11.6.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Polynomial Equiv

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Combinatorics

omit [Fintype ι] in
/-- Composing `σ` with the transposition of the two vertices of one edge of a perfect matching
does not change `σ` on the vertices of any other edge. -/
private lemma mul_swap_apply_of_mem_edgeFinset {S : Finset ι} (M : PerfectMatching S)
    (σ : Perm ι) {a : S} {e : Sym2 S} (he : e ∈ M.edgeFinset) (hne : e ≠ s(a, M.val a))
    {d : S} (hd : d ∈ e) : (σ * swap (a : ι) (M.val a)) d = σ d := by
  have hda : d ≠ a := by
    rintro rfl
    exact hne (M.eq_mk_of_mem_edgeFinset he hd)
  have hdb : d ≠ M.val a := by
    rintro rfl
    rw [M.eq_mk_of_mem_edgeFinset he hd, M.apply_apply, Sym2.eq_swap] at hne
    exact hne rfl
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (Subtype.val_injective.ne hda)
    (Subtype.val_injective.ne hdb)]

variable {R : Type*} [CommRing R]

/-- The `δδ` part of the covariance `E Δ_{σ a, a} Δ_{σ b, b}`, with its sign. -/
private def deltaWeight (σ : Perm ι) {S : Finset ι} : Sym2 S → R :=
  Sym2.lift ⟨fun a b ↦ -(if σ a = a ∧ σ b = b then 1 else 0), fun _ _ ↦ by simp only [and_comm]⟩

/-- The `ℰ` part of the covariance `E Δ_{σ a, a} Δ_{σ b, b}`. -/
private def symmWeight {E : ι → ι → ι → ι → R} (hE : ∀ i j k l, E i j k l = E k l i j)
    (σ : Perm ι) {S : Finset ι} : Sym2 S → R :=
  Sym2.lift ⟨fun a b ↦ E (σ a) a (σ b) b, fun _ _ ↦ hE _ _ _ _⟩

/-- For a nonempty set `T` of edges of a perfect matching `M` of `S`, the signed sum over all
permutations `σ` of the product of the `ℰ` parts on `T` and the `δδ` parts on the other edges
vanishes: composing `σ` with the transposition of an edge in `T` reverses the sign and keeps the
rest. -/
private lemma sum_sign_mul_prod_symmWeight_eq_zero {S : Finset ι} (M : PerfectMatching S)
    {E : ι → ι → ι → ι → R} (hEs : ∀ i j k l, E i j k l = E k l i j)
    (hE : ∀ i j k l, E i j k l = E k j i l) (c : ι → R) {T : Finset (Sym2 S)}
    (hT : T ⊆ M.edgeFinset) (hTne : T.Nonempty) :
    ∑ σ : Perm ι, ((Perm.sign σ : ℤ) : R) * ((∏ i ∈ Sᶜ, c i * if σ i = i then 1 else 0) *
      ((∏ e ∈ T, symmWeight hEs σ e) * ∏ e ∈ M.edgeFinset \ T, deltaWeight σ e)) = 0 := by
  obtain ⟨e₀, he₀⟩ := hTne
  obtain ⟨a, rfl⟩ := (M.mem_edgeFinset e₀).1 (hT he₀)
  have hab : (a : ι) ≠ M.val a := Subtype.val_injective.ne (M.apply_ne a).symm
  -- Composing with `swap a (M a)` keeps every factor and reverses the sign.
  have hC (σ : Perm ι) : (∏ i ∈ Sᶜ, c i * if (σ * swap (a : ι) (M.val a)) i = i then 1 else 0) =
      ∏ i ∈ Sᶜ, c i * if σ i = i then 1 else 0 := by
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' : i ∉ S := mem_compl.1 hi
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by rintro rfl; exact hi' a.property)
      (by rintro rfl; exact hi' (M.val a).property)]
  -- Off the edge `{a, M a}`, any weight of the form `w (σ b) b (σ d) d` is unchanged.
  have hoff (w : ι → ι → ι → ι → R) (hw : ∀ i j k l, w i j k l = w k l i j) (σ : Perm ι)
      {e : Sym2 S} (heM : e ∈ M.edgeFinset) (hea : e ≠ s(a, M.val a)) :
      Sym2.lift ⟨fun b d : S ↦ w ((σ * swap (a : ι) (M.val a)) b) b
        ((σ * swap (a : ι) (M.val a)) d) d, fun _ _ ↦ hw _ _ _ _⟩ e =
        Sym2.lift ⟨fun b d : S ↦ w (σ b) b (σ d) d, fun _ _ ↦ hw _ _ _ _⟩ e := by
    induction e using Sym2.ind with
    | _ b d =>
      simp only [Sym2.lift_mk]
      rw [mul_swap_apply_of_mem_edgeFinset M σ heM hea (Sym2.mem_mk_left b d),
        mul_swap_apply_of_mem_edgeFinset M σ heM hea (Sym2.mem_mk_right b d)]
  have hA (σ : Perm ι) :
      ∏ e ∈ T, symmWeight hEs (σ * swap (a : ι) (M.val a)) e = ∏ e ∈ T, symmWeight hEs σ e := by
    refine prod_congr rfl fun e he ↦ ?_
    by_cases hea : e = s(a, M.val a)
    · subst hea
      simp only [symmWeight, Sym2.lift_mk, Perm.mul_apply, swap_apply_left, swap_apply_right]
      exact (hE _ _ _ _).symm
    · exact hoff E hEs σ (hT he) hea
  have hD (σ : Perm ι) : ∏ e ∈ M.edgeFinset \ T, deltaWeight (σ * swap (a : ι) (M.val a)) e =
      ∏ e ∈ M.edgeFinset \ T, deltaWeight (R := R) σ e := by
    refine prod_congr rfl fun e he ↦ ?_
    obtain ⟨heM, heT⟩ := mem_sdiff.1 he
    exact hoff (fun i j k l ↦ -(if i = j ∧ k = l then 1 else 0)) (fun _ _ _ _ ↦ by
      simp only [and_comm]) σ heM fun h ↦ heT (h ▸ he₀)
  refine sum_involution (fun σ _ ↦ σ * swap (a : ι) (M.val a)) (fun σ _ ↦ ?_)
    (fun σ _ _ ↦ ?_) (fun _ _ ↦ mem_univ _) (fun σ _ ↦ mul_swap_mul_self _ _ σ)
  · rw [hC, hA, hD, Perm.sign_mul, Perm.sign_swap hab]
    push_cast
    ring
  · intro h
    exact hab (swap_eq_one_iff.1 (mul_eq_left.1 h))

/-- **The signed count behind the expected determinant.** For a perfect matching `M` of `S`, the
sum over all permutations `σ` of `sign σ` times `∏_{i ∉ S} c i δ_{σ i, i}` times the product over
the edges `{a, b}` of `M` of `K (σ a) a (σ b) b` is `(∏_{i ∉ S} c i) (-1)^{|M|}`, whenever
`K i j k l = ℰ(i, j, k, l) - δᵢⱼ δₖₗ` with `K` symmetric in its two pairs of indices and `ℰ`
symmetric in the row indices `i, k`. -/
private lemma sum_sign_mul_prod_edgeFinset (S : Finset ι) (M : PerfectMatching S)
    {K E : ι → ι → ι → ι → R} (hK : ∀ i j k l, K i j k l = K k l i j)
    (hE : ∀ i j k l, E i j k l = E k j i l)
    (hKE : ∀ i j k l, K i j k l = E i j k l - if i = j ∧ k = l then 1 else 0) (c : ι → R) :
    ∑ σ : Perm ι, ((Perm.sign σ : ℤ) : R) * ((∏ i ∈ Sᶜ, c i * if σ i = i then 1 else 0) *
      ∏ e ∈ M.edgeFinset, Sym2.lift ⟨fun a b : S ↦ K (σ a) a (σ b) b, fun _ _ ↦ hK _ _ _ _⟩ e) =
      (∏ i ∈ Sᶜ, c i) * (-1) ^ #M.edgeFinset := by
  -- `ℰ` inherits the symmetry of `K` under exchanging the two pairs of indices.
  have hEs (i j k l : ι) : E i j k l = E k l i j := by
    have h := hK i j k l
    simp only [hKE, and_comm (a := k = l)] at h
    exact sub_left_injective h
  -- Split each covariance into its `ℰ` part and its `δδ` part, and expand the product.
  have hw (σ : Perm ι) (e : Sym2 S) :
      Sym2.lift ⟨fun a b : S ↦ K (σ a) a (σ b) b, fun _ _ ↦ hK _ _ _ _⟩ e =
        symmWeight hEs σ e + deltaWeight σ e := by
    induction e using Sym2.ind with
    | _ a b => simp [symmWeight, deltaWeight, hKE, sub_eq_add_neg]
  simp_rw [hw, prod_add, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem ∅ (empty_mem_powerset _) fun T hT hTne ↦
    sum_sign_mul_prod_symmWeight_eq_zero M hEs hE c (mem_powerset.1 hT)
      (nonempty_of_ne_empty hTne)]
  -- Only the identity permutation survives when every edge takes its `δδ` part.
  simp only [prod_empty, one_mul, sdiff_empty]
  rw [sum_eq_single (1 : Perm ι)]
  · have h1 (e : Sym2 S) : deltaWeight (R := R) 1 e = -1 := by
      induction e using Sym2.ind with
      | _ a b => simp [deltaWeight]
    simp [h1]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Perm.ext h)
    by_cases hiS : i ∈ S
    · have he : s(⟨i, hiS⟩, M.val ⟨i, hiS⟩) ∈ M.edgeFinset := by simp
      rw [prod_eq_zero he (by simp [deltaWeight, hi]), mul_zero, mul_zero]
    · rw [prod_eq_zero (mem_compl.2 hiS) (by simp [hi]), zero_mul, mul_zero]
  · simp

end Combinatorics

/-- `det (A - x I)` expanded over permutations `σ` and over the set `S` of positions `i` where
the factor `A (σ i) i` is taken rather than `-x δ_{σ i, i}`. -/
private lemma det_sub_smul_one_eq_sum {R : Type*} [CommRing R] (A : Matrix ι ι R) (x : R) :
    (A - x • 1).det = ∑ σ : Perm ι, ((Perm.sign σ : ℤ) : R) *
      ∑ S : Finset ι, (∏ i ∈ S, A (σ i) i) * ∏ i ∈ Sᶜ, -x * if σ i = i then 1 else 0 := by
  rw [Matrix.det_apply']
  refine sum_congr rfl fun σ _ ↦ congrArg _ ?_
  simp_rw [Matrix.sub_apply, sub_eq_add_neg]
  rw [Fintype.prod_add]
  refine sum_congr rfl fun S _ ↦ congrArg _ (prod_congr rfl fun i _ ↦ ?_)
  by_cases h : σ i = i <;> simp [h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : Ω → Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- A product of entries `Δ (σ i) i` of a random matrix with jointly Gaussian entries is
integrable. -/
private lemma integrable_prod_entries [Finite ι]
    (hY : HasGaussianLaw (fun ω (p : ι × ι) ↦ Δ ω p.1 p.2) P)
    (σ : Perm ι) (S : Finset ι) : Integrable (fun ω ↦ ∏ i ∈ S, Δ ω (σ i) i) P :=
  have := Fintype.ofFinite ι
  have := hY.isGaussian_map
  ((IsGaussian.integrable_prod_clm _ S
    (fun i ↦ (ContinuousLinearMap.proj (σ i, i) : (ι × ι → ℝ) →L[ℝ] ℝ))
    (fun _ ↦ (0 : ℝ))).comp_aemeasurable hY.aemeasurable).congr (.of_forall fun ω ↦ by simp)

omit [Fintype ι] in
/-- The Wick–Isserlis formula for a product of entries `Δ (σ i) i` of a centred random matrix with
jointly Gaussian entries. -/
private lemma integral_prod_entries_eq_sum_perfectMatching
    (hY : HasGaussianLaw (fun ω (p : ι × ι) ↦ Δ ω p.1 p.2) P) (hc : ∀ i j, ∫ ω, Δ ω i j ∂P = 0)
    (σ : Perm ι) (S : Finset ι) :
    ∫ ω, ∏ i ∈ S, Δ ω (σ i) i ∂P =
      ∑ M : PerfectMatching S, ∏ e ∈ M.edgeFinset,
        Sym2.lift ⟨fun a b : S ↦ cov[fun ω ↦ Δ ω (σ a) a, fun ω ↦ Δ ω (σ b) b; P],
          fun _ _ ↦ covariance_comm _ _⟩ e := by
  have h := hY.integral_prod_sub_eq_sum_perfectMatching (fun i : S ↦ ((σ i, i) : ι × ι))
  simp only [hc, sub_zero] at h
  exact (integral_congr_ae (.of_forall fun ω ↦ prod_coe_sort S _)).symm.trans h

/-- The determinant of a random square matrix with jointly Gaussian entries, shifted by a
multiple of the identity, is integrable. -/
theorem integrable_det_sub_smul_one
    (hΔ : IsGaussianProcess (fun (p : ι × ι) ω ↦ Δ ω p.1 p.2) P) (x : ℝ) :
    Integrable (fun ω ↦ (Δ ω - x • 1).det) P := by
  simp_rw [det_sub_smul_one_eq_sum]
  exact integrable_finsetSum _ fun σ _ ↦ (integrable_finsetSum _ fun S _ ↦
    (integrable_prod_entries hΔ.hasGaussianLaw_pi σ S).mul_const _).const_mul _

/-- **The expected determinant of a Gaussian matrix.** If the entries of a random `n × n`
matrix `Δ` are jointly Gaussian and centred with `E Δᵢⱼ Δₖₗ = ℰ(i, j, k, l) - δᵢⱼ δₖₗ` for a
function `ℰ` unchanged by exchanging the row indices `i` and `k`, then
`E det (Δ - x I) = (-1)ⁿ Hₙ(x)`, with `Hₙ` the probabilists' Hermite polynomial. -/
theorem integral_det_sub_smul_one
    (hΔ : IsGaussianProcess (fun (p : ι × ι) ω ↦ Δ ω p.1 p.2) P)
    (hc : ∀ i j, ∫ ω, Δ ω i j ∂P = 0) {E : ι → ι → ι → ι → ℝ}
    (hE : ∀ i j k l, E i j k l = E k j i l)
    (hcov : ∀ i j k l, cov[fun ω ↦ Δ ω i j, fun ω ↦ Δ ω k l; P] =
      E i j k l - if i = j ∧ k = l then 1 else 0) (x : ℝ) :
    ∫ ω, (Δ ω - x • 1).det ∂P = (-1) ^ Fintype.card ι * aeval x (hermite (Fintype.card ι)) := by
  have hY := hΔ.hasGaussianLaw_pi
  have hint := integrable_prod_entries hY
  simp_rw [det_sub_smul_one_eq_sum]
  rw [integral_finsetSum _ fun σ _ ↦ (integrable_finsetSum _ fun S _ ↦
    (hint σ S).mul_const _).const_mul _]
  simp_rw [integral_const_mul]
  rw [← hermite_aeval_neg, aeval_hermite_card_eq_sum_perfectMatching]
  -- For each `S` and each matching of `S`, the sum over permutations is a signed count.
  calc ∑ σ : Perm ι, ((Perm.sign σ : ℤ) : ℝ) * ∫ ω, ∑ S : Finset ι,
        (∏ i ∈ S, Δ ω (σ i) i) * ∏ i ∈ Sᶜ, -x * (if σ i = i then 1 else 0) ∂P
      = ∑ σ : Perm ι, ∑ S : Finset ι, ∑ M : PerfectMatching S,
          ((Perm.sign σ : ℤ) : ℝ) * ((∏ i ∈ Sᶜ, -x * if σ i = i then 1 else 0) *
            ∏ e ∈ M.edgeFinset,
              Sym2.lift ⟨fun a b : S ↦ cov[fun ω ↦ Δ ω (σ a) a, fun ω ↦ Δ ω (σ b) b; P],
                fun _ _ ↦ covariance_comm _ _⟩ e) := by
        refine sum_congr rfl fun σ _ ↦ ?_
        rw [integral_finsetSum _ fun S _ ↦ (hint σ S).mul_const _, mul_sum]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [integral_mul_const, integral_prod_entries_eq_sum_perfectMatching hY hc, sum_mul,
          mul_sum]
        exact sum_congr rfl fun M _ ↦ by ring
    _ = ∑ S : Finset ι, ∑ M : PerfectMatching S, (-1) ^ #M.edgeFinset * (-x) ^ #Sᶜ := by
        rw [sum_comm]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun M _ ↦ ?_
        rw [sum_sign_mul_prod_edgeFinset S M
          (K := fun i j k l ↦ cov[fun ω ↦ Δ ω i j, fun ω ↦ Δ ω k l; P])
          (fun _ _ _ _ ↦ covariance_comm _ _) hE hcov, prod_const, mul_comm]

end TauCeti
