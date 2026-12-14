/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ChainRank.Monotone
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

/-!
# PSS comparisons whose generators have degrees of one parity or in a short window

On a target with `ker c₁ ≤ ker ω`, such as a positively monotone one, the Floer and
Piunikhin–Salamon–Schwarz counts are recorded class by class as generating series, subject to the
index condition `e₀ k + 2 c₁(q A) = e₁ i + ε` relative to the reference caps for every class `A`
counted by the `(i, k)` entry of a map of degree `ε`
(`TauCeti.Geometry.Symplectic.Floer.ChainRank.Monotone`). The degree `2 c₁` of a class is even, so
the index condition only allows maps whose degree `ε` has the parity of `e₁ i - e₀ k`. This file
draws two consequences for the PSS comparison.

**Generators of one parity.** If all the critical points of the Morse complex have degrees of one
parity, the Morse differential vanishes, and if all the orbits have degrees of one parity, every
count of odd degree between them vanishes
(`TauCeti.Floer.countMatrix_eq_zero_of_odd_of_modEq`), the Floer differential included. The
identities `Φ Ψ - 1 = M K + K M` and `Ψ Φ - 1 = D K' + K' D` given by the ends of the
one-dimensional moduli spaces then say that the PSS counts are mutually inverse matrices
(`TauCeti.Floer.pss_mul_eq_one_of_modEq_morse`, `TauCeti.Floer.pss_mul_eq_one_of_modEq_floer`),
and the cyclic PSS equivalence, a chain homotopy equivalence between complexes with zero
differentials, is an isomorphism of complexes
(`TauCeti.Floer.isIso_cyclicPSSHomotopyEquiv_hom_of_modEq`).

**Generators in a short window.** If every degree `2 c₁(γ)` of the period group is a multiple of
`N`, as for `N = 2 N_C`, twice the minimal Chern number, and the degrees of the source and target
generators of a count differ by less than `N`, the index condition only allows classes of degree
`0`. Since the degree is injective on the period group, these are the classes of area `0`, so the
Floer image of every entry is a constant series
(`TauCeti.Floer.coefficientComparison_eq_algebraMap_coeff_zero_of_abs_lt`), which vanishes unless
the degrees match. The Floer image of the count matrix is therefore a matrix with entries in the
coefficient ring `R`, supported on pairs of generators of matching degrees
(`TauCeti.Floer.exists_map_coefficientComparison_eq_map_algebraMap`): no recapping enters.

Both situations occur for a small Morse Hamiltonian on complex projective space with a perfect
Morse function, whose degrees are the even integers between `0` and twice the complex dimension,
less than twice the minimal Chern number.

## Main results

* `TauCeti.Floer.countMatrix_eq_zero_of_odd_of_modEq`: counts of odd degree between generators of
  one parity vanish.
* `TauCeti.Floer.pss_mul_eq_one_of_modEq_morse`, `TauCeti.Floer.pss_mul_eq_one_of_modEq_floer`:
  for generators of one parity, the PSS counts are mutually inverse matrices.
* `TauCeti.Floer.isIso_cyclicPSSHomotopyEquiv_hom_of_modEq`: for generators of one parity, the
  cyclic PSS equivalence is an isomorphism of complexes.
* `TauCeti.Floer.exists_map_coefficientComparison_eq_map_algebraMap`: for degrees in a window
  shorter than the period of the degrees, the Floer image of a count matrix has constant entries,
  supported on generators of matching degrees.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229, the monotone case.
-/

public section

noncomputable section

namespace TauCeti.Floer

open CategoryTheory NovikovModule NovikovSeries PeriodGroup

variable {S : Type*} [AddCommGroup S] {ω : S →+ ℝ} {c : S →+ ℤ}
  {G : Type*} [AddMonoid G] {ωG : G →+ ℝ} (q : G →+ PeriodGroup ω c)
  (hq : ∀ A, area ω c (q A) = ωG A)

section Parity

variable {R : Type*} [Semiring R] {ι₁ ι₀ : Type*} {e₁ : ι₁ → ℤ} {e₀ : ι₀ → ℤ}

/-- **Counts of odd degree between generators of one parity vanish.** If the degrees `e₁` of
the rows and `e₀` of the columns of a matrix `X` of class-indexed counts are all congruent
modulo `2`, and every class `A` counted by the `(i, k)` entry satisfies the index condition
`e₀ k + 2 c₁(q A) = e₁ i + ε` for an odd `ε`, then `X = 0`: the degree `2 c₁(q A)` is even, so
no class satisfies the condition. -/
theorem countMatrix_eq_zero_of_odd_of_modEq {ε : ℤ} (hε : Odd ε)
    (he : ∀ i k, e₀ k ≡ e₁ i [ZMOD 2]) {X : Matrix ι₁ ι₀ (NovikovSeries R G ωG)}
    (hX : ∀ i k, ∀ A ∈ (X i k).support, e₀ k + degree ω c (q A) = e₁ i + ε) : X = 0 := by
  refine Matrix.ext fun i k ↦ ?_
  by_contra h
  obtain ⟨A, hA⟩ := support_nonempty_iff.2 h
  have hiA := hX i k A hA
  have hik := he i k
  obtain ⟨m, hm⟩ := even_degree ω c (q A)
  obtain ⟨t, ht⟩ := hε
  rw [Int.ModEq] at hik
  omega

end Parity

section Window

variable {R : Type*} [CommSemiring R] {N : ℤ} (hN : ∀ γ, N ∣ degree ω c γ)
  (hker : c.ker ≤ ω.ker)

include hN in
/-- Under the index condition `e₀ + 2 c₁(q A) = e₁ + ε` with `|e₁ + ε - e₀| < N`, for `N`
dividing every degree of the period group, every counted class `A` has degree `0`. -/
private theorem degree_eq_zero_of_mem_support_of_abs_lt {e₁ e₀ ε : ℤ} {a : NovikovSeries R G ωG}
    (ha : ∀ A ∈ a.support, e₀ + degree ω c (q A) = e₁ + ε) (hlt : |e₁ + ε - e₀| < N) {A : G}
    (hA : A ∈ a.support) : degree ω c (q A) = 0 :=
  Int.eq_zero_of_abs_lt_dvd (hN _) (by rwa [show degree ω c (q A) = e₁ + ε - e₀ by
    linarith [ha A hA]])

include hN hker in
/-- **A count between generators in a short window has a constant Floer image.** Let `N` divide
every degree `2 c₁(γ)` of the period group, for instance `N = 2 N_C`, on a target with
`ker c₁ ≤ ker ω`. If every class `A` counted by a series `a` satisfies the index condition
`e₀ + 2 c₁(q A) = e₁ + ε` and `|e₁ + ε - e₀| < N`, then every counted class has degree `0`, hence
image `0` in the period group, and the Floer image of `a` under `q^A ↦ e^(-q A)` is the constant
series of its coefficient at `0`: no recapping enters. -/
theorem coefficientComparison_eq_algebraMap_coeff_zero_of_abs_lt {e₁ e₀ ε : ℤ}
    {a : NovikovSeries R G ωG} (ha : ∀ A ∈ a.support, e₀ + degree ω c (q A) = e₁ + ε)
    (hlt : |e₁ + ε - e₀| < N) :
    coefficientComparison q hq a =
      algebraMap R (NovikovRing R ω c) ((coefficientComparison q hq a).coeff 0) := by
  have hmem : coefficientComparison q hq a ∈
      NovikovSeries.gradeBy R (-area ω c) (degree ω c) (degree ω c 0) := by
    refine NovikovSeries.mem_gradeBy_iff.2 fun γ hγ ↦ ?_
    obtain ⟨A, hA, rfl⟩ := support_coefficientComparison_subset q hq a hγ
    rw [Set.mem_preimage, Set.mem_singleton_iff, AddMonoidHom.neg_apply, map_neg, map_zero,
      degree_eq_zero_of_mem_support_of_abs_lt q hN ha hlt hA, neg_zero]
  rw [algebraMap_self_apply]
  exact NovikovRing.eq_single_of_mem_gradeBy_degree hker hmem

include hN in
/-- A count between generators in a short window whose degrees do not match vanishes: under the
index condition `e₀ + 2 c₁(q A) = e₁ + ε` with `|e₁ + ε - e₀| < N`, for `N` dividing every degree
of the period group, a nonzero count forces `e₀ = e₁ + ε`. -/
theorem eq_of_ne_zero_of_indexCondition_of_abs_lt {e₁ e₀ ε : ℤ} {a : NovikovSeries R G ωG}
    (ha : ∀ A ∈ a.support, e₀ + degree ω c (q A) = e₁ + ε) (hlt : |e₁ + ε - e₀| < N)
    (h : a ≠ 0) : e₀ = e₁ + ε := by
  obtain ⟨A, hA⟩ := support_nonempty_iff.2 h
  have e := ha A hA
  rwa [degree_eq_zero_of_mem_support_of_abs_lt q hN ha hlt hA, add_zero] at e

include hN hker in
/-- **Count matrices between generators in a short window have constant Floer images, supported
on generators of matching degrees.** Let `N` divide every degree `2 c₁(γ)` of the period group,
for instance `N = 2 N_C`, on a target with `ker c₁ ≤ ker ω`, and let `X` be a matrix of
class-indexed counts satisfying the index condition `e₀ k + 2 c₁(q A) = e₁ i + ε` with
`|e₁ i + ε - e₀ k| < N` for all generators. Then the Floer image of `X` is a matrix `X₀` of
elements of `R`, read as constant series, whose `(i, k)` entry vanishes unless
`e₀ k = e₁ i + ε`. For a PSS map or a continuation map, of degree `0`, between generators of
pairwise distinct degrees, `X₀` therefore has at most one nonzero entry in each row and each
column. -/
theorem exists_map_coefficientComparison_eq_map_algebraMap {ι₁ ι₀ : Type*} {e₁ : ι₁ → ℤ}
    {e₀ : ι₀ → ℤ} {ε : ℤ} {X : Matrix ι₁ ι₀ (NovikovSeries R G ωG)}
    (hX : ∀ i k, ∀ A ∈ (X i k).support, e₀ k + degree ω c (q A) = e₁ i + ε)
    (hlt : ∀ i k, |e₁ i + ε - e₀ k| < N) :
    ∃ X₀ : Matrix ι₁ ι₀ R, X.map (coefficientComparison q hq) = X₀.map (algebraMap R _) ∧
      ∀ i k, X₀ i k ≠ 0 → e₀ k = e₁ i + ε := by
  refine ⟨Matrix.of fun i k ↦ (coefficientComparison q hq (X i k)).coeff 0,
    Matrix.ext fun i k ↦ ?_, fun i k h ↦ ?_⟩
  · exact coefficientComparison_eq_algebraMap_coeff_zero_of_abs_lt q hq hN hker (hX i k) (hlt i k)
  · refine eq_of_ne_zero_of_indexCondition_of_abs_lt q hN (hX i k) (hlt i k) fun h0 ↦ h ?_
    simp [h0]

end Window

section Cyclic

universe u v

variable {R : Type u} [CommRing R] {n : ℕ} (hn : ∀ γ, (n : ℤ) ∣ degree ω c γ)
  (hker : c.ker ≤ ω.ker)
  {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι] [DecidableEq ι₁] [DecidableEq ι]
  {e₁ : ι₁ → ℤ} {e : ι → ℤ} {M : Matrix ι ι R} (hM : ∀ i k, M i k ≠ 0 → e k = e i + 1)
  (hMM : M * M = 0) {D : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
  {Φ : Matrix ι ι₁ (NovikovSeries R G ωG)} {Ψ : Matrix ι₁ ι (NovikovSeries R G ωG)}
  {K : Matrix ι ι (NovikovSeries R G ωG)} {K' : Matrix ι₁ ι₁ (NovikovSeries R G ωG)}
  (hD : ∀ i k, ∀ A ∈ (D i k).support, e₁ k + degree ω c (q A) = e₁ i + 1)
  (hΦ : ∀ i k, ∀ A ∈ (Φ i k).support, e₁ k + degree ω c (q A) = e i)
  (hΨ : ∀ i k, ∀ A ∈ (Ψ i k).support, e k + degree ω c (q A) = e₁ i)
  (hK : ∀ i k, ∀ A ∈ (K i k).support, e k + 1 + degree ω c (q A) = e i)
  (hK' : ∀ i k, ∀ A ∈ (K' i k).support, e₁ k + 1 + degree ω c (q A) = e₁ i)
  (hDD : D * D = 0) (hΦD : M.map (algebraMap R _) * Φ = Φ * D)
  (hΨD : D * Ψ = Ψ * M.map (algebraMap R _))
  (hΦΨ : Φ * Ψ - 1 = M.map (algebraMap R _) * K + K * M.map (algebraMap R _))
  (hΨΦ : Ψ * Φ - 1 = D * K' + K' * D)
  (he₁ : ∀ i j, e₁ i ≡ e₁ j [ZMOD 2]) (he : ∀ k l, e k ≡ e l [ZMOD 2])

omit [DecidableEq ι₁] in
include hM hΦΨ he in
/-- **The PSS counts are inverse to each other on the Morse side when the critical points have
degrees of one parity.** The Morse differential then vanishes, so the identity
`Φ Ψ - 1 = M K + K M` given by the ends of the one-dimensional moduli spaces is `Φ Ψ = 1`. -/
theorem pss_mul_eq_one_of_modEq_morse : Φ * Ψ = 1 := by
  have hM0 := gradedMatrix_eq_zero_of_odd_of_modEq hM odd_one fun i k ↦ he k i
  subst hM0
  rw [Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.mul_zero, add_zero] at hΦΨ
  exact sub_eq_zero.1 hΦΨ

omit [DecidableEq ι] in
include hD hΨΦ he₁ in
/-- **The PSS counts are inverse to each other on the Floer side when the orbits have degrees of
one parity.** The Floer counts `D`, of degree `1`, then vanish
(`TauCeti.Floer.countMatrix_eq_zero_of_odd_of_modEq`), so the identity `Ψ Φ - 1 = D K' + K' D`
given by the ends of the one-dimensional moduli spaces is `Ψ Φ = 1`. -/
theorem pss_mul_eq_one_of_modEq_floer : Ψ * Φ = 1 := by
  have hD0 := countMatrix_eq_zero_of_odd_of_modEq q odd_one (fun i k ↦ he₁ k i) hD
  subst hD0
  rw [Matrix.zero_mul, Matrix.mul_zero, add_zero] at hΨΦ
  exact sub_eq_zero.1 hΨΦ

include hΦ hΨ hK hK' hΦD hΨD hΦΨ hΨΦ he₁ he in
/-- **The cyclic PSS equivalence is an isomorphism for generators of one parity.** Under the
hypotheses of `TauCeti.Floer.cyclicPSSHomotopyEquiv`, if the orbits have degrees of one parity and
the critical points have degrees of one parity, then both the cyclic Floer complex graded modulo
`n` and the Morse complex have zero differentials, the Floer counts `D` and the Morse matrix `M`
being of degree `1`. A chain homotopy equivalence between complexes with zero differentials is an
isomorphism of complexes, since each of its components is the induced map on homology
(`HomologicalComplex.isIso_of_quasiIso_of_d_eq_zero`). So the map of the cyclic PSS equivalence is
an isomorphism, from the cyclic Floer complex to the Morse complex with its degrees read modulo
`n`. -/
theorem isIso_cyclicPSSHomotopyEquiv_hom_of_modEq :
    IsIso (cyclicPSSHomotopyEquiv q hq hn hker hM hMM hD hΦ hΨ hK hK' hDD hΦD hΨD hΦΨ hΨΦ).hom := by
  have hM0 := gradedMatrix_eq_zero_of_odd_of_modEq hM odd_one fun i k ↦ he k i
  have hD0 := countMatrix_eq_zero_of_odd_of_modEq q odd_one (fun i k ↦ he₁ k i) hD
  refine HomologicalComplex.isIso_of_quasiIso_of_d_eq_zero _ (fun a b ↦ ?_)
    (gradedMatrixComplex_d_eq_zero hM0)
  -- The cyclic Floer complex is the graded matrix complex of the cyclic matrix of the Floer counts.
  have h0 : cyclicMatrix (mapKernelOfMatrix (P₁ := fun _ : ι₁ ↦ PeriodGroup ω c)
      (P₀ := fun _ : ι₁ ↦ PeriodGroup ω c) (fun _ ↦ 0) (fun _ ↦ 0)
      (D.map (coefficientComparison q hq))) = 0 := by
    simp only [hD0, Matrix.map_zero _ (map_zero _), mapKernelOfMatrix_zero, cyclicMatrix_zero]
  rw [cyclicFloerComplex_def]
  exact cyclicComplex_d_eq_zero h0 a b

include hker hM hD hΦ hΨ hΦΨ hΨΦ he₁ he in
/-- **PSS matrices of generators of one parity in a short window are mutually inverse matrices
with entries in `R`.** Under the hypotheses of `TauCeti.Floer.cyclicPSSHomotopyEquiv`, let the
orbits have degrees of one parity, the critical points have degrees of one parity, and let `N`
divide every degree `2 c₁(γ)` of the period group, with `|e i - e₁ k| < N` for every critical
point `i` and every orbit `k`. Then the Floer images of the PSS counts `Φ` and `Ψ` are matrices
`Φ₀` and `Ψ₀` of elements of `R`, read as constant series
(`TauCeti.Floer.exists_map_coefficientComparison_eq_map_algebraMap`), supported on pairs of
generators of equal degrees, and they are mutually inverse
(`TauCeti.Floer.pss_mul_eq_one_of_modEq_morse`, `TauCeti.Floer.pss_mul_eq_one_of_modEq_floer`).
When the degrees of the critical points are pairwise distinct, `Φ₀` and `Ψ₀` are therefore
monomial matrices, matching each critical point with the orbit of the same degree. -/
theorem exists_map_coefficientComparison_eq_map_algebraMap_and_mul_eq_one {N : ℤ}
    (hN : ∀ γ, N ∣ degree ω c γ) (hlt : ∀ i k, |e i - e₁ k| < N) :
    ∃ (Φ₀ : Matrix ι ι₁ R) (Ψ₀ : Matrix ι₁ ι R),
      Φ.map (coefficientComparison q hq) = Φ₀.map (algebraMap R _) ∧
      Ψ.map (coefficientComparison q hq) = Ψ₀.map (algebraMap R _) ∧
      Φ₀ * Ψ₀ = 1 ∧ Ψ₀ * Φ₀ = 1 ∧
      (∀ i k, Φ₀ i k ≠ 0 → e₁ k = e i) ∧ (∀ i k, Ψ₀ i k ≠ 0 → e k = e₁ i) := by
  obtain ⟨Φ₀, hΦ₀, hΦ₀e⟩ := exists_map_coefficientComparison_eq_map_algebraMap q hq hN hker
    (ε := 0) (fun i k A hA ↦ by rw [add_zero]; exact hΦ i k A hA)
    fun i k ↦ by rw [add_zero]; exact hlt i k
  obtain ⟨Ψ₀, hΨ₀, hΨ₀e⟩ := exists_map_coefficientComparison_eq_map_algebraMap q hq hN hker
    (ε := 0) (fun i k A hA ↦ by rw [add_zero]; exact hΨ i k A hA)
    fun i k ↦ by rw [add_zero, abs_sub_comm]; exact hlt k i
  have hinj : Function.Injective (algebraMap R (NovikovRing R ω c)) :=
    FaithfulSMul.algebraMap_injective R _
  -- The Floer image of the identities `Φ Ψ = 1` and `Ψ Φ = 1` of counts.
  refine ⟨Φ₀, Ψ₀, hΦ₀, hΨ₀, Matrix.map_injective hinj ?_, Matrix.map_injective hinj ?_,
    fun i k h ↦ by simpa using hΦ₀e i k h, fun i k h ↦ by simpa using hΨ₀e i k h⟩
  · simpa [Matrix.map_mul, ← hΦ₀, ← hΨ₀] using congrArg (Matrix.map · (coefficientComparison q hq))
      (pss_mul_eq_one_of_modEq_morse hM hΦΨ he)
  · simpa [Matrix.map_mul, ← hΦ₀, ← hΨ₀] using congrArg (Matrix.map · (coefficientComparison q hq))
      (pss_mul_eq_one_of_modEq_floer q hD hΨΦ he₁)

end Cyclic


end TauCeti.Floer
