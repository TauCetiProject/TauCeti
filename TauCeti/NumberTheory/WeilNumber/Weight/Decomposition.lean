/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Polynomial.FieldDivision
public import TauCeti.Algebra.Polynomial.Roots
public import TauCeti.NumberTheory.WeilNumber.IotaWeight
public import TauCeti.NumberTheory.WeilNumber.Pure

import TauCeti.Data.Multiset.Filter
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Eigenspace.RootsFactor
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Decomposition of a Frobenius module by weights

Let `K` be a field of characteristic zero, `F` an endomorphism of a finite-dimensional
`K`-vector space `V` and `q` a real number. Following Deligne, `V` splits according to the
weights of the eigenvalues of `F`.

For a polynomial `P` over `K`, the *weight-`n` factor* `TauCeti.weightFactor q n P` is the
product, with multiplicity, of the monic irreducible factors of `P` whose roots are Weil
`q`-numbers of weight `n`. Since the roots of an irreducible factor are conjugate over `ℚ`, they
are Weil numbers of weight `n` all together or not at all, so the roots of the weight-`n` factor
in any field over `K` are exactly the roots of `P` that are Weil numbers of weight `n`, with
their multiplicities. Factors of different weights are coprime, and when every root of a monic
`P` is a Weil number, `P` is the product of its weight factors.

The *weight-`n` part* of `F` is `TauCeti.weightPart q n F`, the kernel of the weight-`n` factor
of the characteristic polynomial evaluated at `F`. It is `F`-stable, the restriction of `F` to it
has the weight-`n` factor as characteristic polynomial and is pure of weight `n`, and its
dimension is the number of characteristic roots of weight `n`. The weight parts are independent,
and when every characteristic root of `F` is a Weil `q`-number they form an internal direct sum
`V = ⊕ₙ Vₙ`, defined over `K` itself. The decomposition is functorial: a linear map intertwining
`F` with an endomorphism `G` of another space carries the weight-`n` part of `F` into that of
`G`. No semisimplicity is assumed; each part may carry Jordan blocks.

The same coprimality argument shows that there are no nonzero equivariant maps between spaces of
different weights, either in the sense of Weil numbers or for real `ι`-weights after a field
embedding `ι` into `ℂ`. Consequently an `F`-stable subspace pure of weight `n` with quotient pure
of a different weight `m` has a unique `F`-stable complement, namely the weight-`m` part. With
equal weights both nonzero maps and nonsplit extensions occur.

## Main definitions

* `TauCeti.weightFactor q n P`: the weight-`n` factor of a polynomial `P`.
* `TauCeti.weightPart q n F`: the weight-`n` part of an endomorphism `F`.

## Main results

* `TauCeti.aroots_weightFactor`: the roots of the weight-`n` factor are the roots of weight `n`.
* `TauCeti.isCoprime_weightFactor`: weight factors of different weights are coprime.
* `TauCeti.prod_weightFactor`: a monic polynomial whose roots are Weil numbers is the product of
  its weight factors.
* `TauCeti.charpoly_restrict_weightPart`, `TauCeti.isPure_restrict_weightPart`,
  `TauCeti.finrank_weightPart`: the restriction of `F` to its weight-`n` part.
* `TauCeti.weightPart_eq_top_iff`, `TauCeti.weightPart_eq_bot_iff`: the weight-`n` part is
  everything exactly when `F` is pure of weight `n`, and zero exactly when no characteristic
  root has weight `n`.
* `TauCeti.weightFactor_eq_rootsFactor`: if `P` splits, its weight-`n` factor is the product of the
  linear factors at its roots of weight `n`.
* `TauCeti.weightPart_eq_iSup_maxGenEigenspace`: if the characteristic polynomial of `F` splits, the
  weight-`n` part is the sum of the generalized eigenspaces at the Weil numbers of weight `n`.
* `TauCeti.le_weightPart_of_isPure`: the weight-`n` part contains every `F`-stable subspace on
  which `F` is pure of weight `n`.
* `TauCeti.mem_weightPart_neg_two_of_apply_eq_inv_smul`: a vector on which `F` acts by `q⁻¹` has
  weight `-2`.
* `TauCeti.isPure_iff_forall_isPure_restrict`: purity is tested on a spanning family of stable
  subspaces.
* `TauCeti.biSup_weightPart_eq_top_iff`: the parts of weights in a set `s` span exactly when all
  characteristic roots have weights in `s`.
* `TauCeti.isInternal_weightPart`: if every characteristic root is a Weil number, `V` is the
  internal direct sum of the weight parts of `F`.
* `LinearMap.map_weightPart_le`: equivariant maps preserve weight parts.
* `LinearMap.map_weightPart_of_surjective`: a surjective equivariant map carries the weight-`n` part
  onto the weight-`n` part.
* `LinearMap.map_weightPart`: for every equivariant map `u`, the image of the weight-`n` part is the
  intersection of the range of `u` with the weight-`n` part.
* `TauCeti.weightPart_restrict`, `TauCeti.inf_biSup_weightPart`: the weight parts of the restriction
  to a stable subspace, and the intersection of such a subspace with a sum of weight parts.
* `TauCeti.eq_zero_of_comp_eq_of_isPure`, `TauCeti.eq_zero_of_comp_eq_of_isIotaPure`: there are
  no nonzero equivariant maps between pure spaces of different weights.
* `TauCeti.existsUnique_isCompl_of_isPure`: an invariant subspace pure of weight `n` with
  quotient pure of weight `m ≠ n` has a unique invariant complement.

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), §1, proof of
  (1.7) ⇒ (1.6).
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.4)–(1.2.5).
-/

public section

open Module Polynomial UniqueFactorizationMonoid

namespace TauCeti

/-! ### The weight factors of a polynomial -/

section WeightFactor

variable {K : Type*} [Field K] [Algebra ℚ K] {q : ℝ} {n m : ℤ} {P : K[X]}

open scoped Classical in
/-- The *weight-`n` factor* of a polynomial `P` over a field of characteristic zero, relative to
`q`: the product, with multiplicity, of the monic irreducible factors of `P` whose roots are Weil
`q`-numbers of weight `n`. Its roots are the roots of `P` of weight `n`, with multiplicity
(`TauCeti.aroots_weightFactor`). -/
noncomputable def weightFactor (q : ℝ) (n : ℤ) (P : K[X]) : K[X] :=
  ((normalizedFactors P).filter fun p ↦
    ∀ α ∈ p.aroots (AlgebraicClosure K), IsWeilNumber q n α).prod

/-- The weight factors of the zero polynomial are `1`. -/
@[simp]
theorem weightFactor_zero : weightFactor q n (0 : K[X]) = 1 := by
  simp [weightFactor]

/-- The weight-`n` factor of a polynomial is monic. -/
theorem weightFactor_monic : (weightFactor q n P).Monic := by
  classical
  rw [weightFactor]
  simpa using monic_multiset_prod_of_monic _ id fun p hp ↦ by
    have hp := Multiset.mem_of_mem_filter hp
    have hP : P ≠ 0 := by rintro rfl; simp at hp
    exact ((Polynomial.mem_normalizedFactors_iff hP).1 hp).2.1

/-- The weight-`n` factor of a polynomial divides it. -/
theorem weightFactor_dvd : weightFactor q n P ∣ P := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · exact dvd_zero _
  exact (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    (prod_normalizedFactors hP).dvd

/-- The roots of the weight-`n` factor of `P`, in any field `Ω` over `K`, are the roots of `P` in
`Ω` that are Weil `q`-numbers of weight `n`, with multiplicity. -/
theorem aroots_weightFactor (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra ℚ Ω]
    [DecidablePred (IsWeilNumber q n : Ω → Prop)] :
    (weightFactor q n P).aroots Ω = (P.aroots Ω).filter (IsWeilNumber q n) := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  conv_rhs => rw [← leadingCoeff_mul_prod_normalizedFactors P,
    aroots_C_mul _ (leadingCoeff_ne_zero.2 hP)]
  rw [weightFactor]
  have hs : ∀ p ∈ normalizedFactors P, Irreducible p := irreducible_of_normalized_factor
  generalize normalizedFactors P = s at hs ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := hs p (Multiset.mem_cons_self p s)
    have hs' : ∀ r ∈ s, Irreducible r := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
    have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (hs' 0 h0).ne_zero rfl
    rw [Multiset.prod_cons, aroots_mul (mul_ne_zero hp.ne_zero hs0), Multiset.filter_add,
      ← ih hs']
    by_cases hW : ∀ α ∈ p.aroots (AlgebraicClosure K), IsWeilNumber q n α
    · have hf0 : (s.filter fun p ↦ ∀ α ∈ p.aroots (AlgebraicClosure K),
          IsWeilNumber q n α).prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 ↦ (hs' 0 (Multiset.mem_of_mem_filter h0)).ne_zero rfl
      rw [Multiset.filter_cons_of_pos _ hW, Multiset.prod_cons,
        aroots_mul (mul_ne_zero hp.ne_zero hf0),
        Multiset.filter_eq_self.2 fun β hβ ↦ (isWeilNumber_iff_of_irreducible hp hβ).2 hW]
    · rw [Multiset.filter_cons_of_neg _ hW,
        Multiset.filter_eq_nil.2 fun β hβ hβW ↦ hW ((isWeilNumber_iff_of_irreducible hp hβ).1 hβW),
        zero_add]

/-- Every root of the weight-`n` factor is a Weil `q`-number of weight `n`. -/
theorem isWeilNumber_of_mem_aroots_weightFactor {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ Ω]
    {α : Ω} (hα : α ∈ (weightFactor q n P).aroots Ω) : IsWeilNumber q n α := by
  classical
  rw [aroots_weightFactor] at hα
  exact (Multiset.mem_filter.1 hα).2

/-- If every root of a monic polynomial in an algebraic closure is a Weil `q`-number of weight
`n`, the polynomial is its own weight-`n` factor. -/
theorem weightFactor_eq_self (hP : P.Monic)
    (h : ∀ α ∈ P.aroots (AlgebraicClosure K), IsWeilNumber q n α) : weightFactor q n P = P := by
  classical
  rw [weightFactor, Multiset.filter_eq_self.2 fun p hp α hα ↦
      h α (Multiset.mem_of_le (aroots_le_of_mem_normalizedFactors hp) hα),
    prod_normalizedFactors_eq hP.ne_zero, hP.normalize_eq_self]

/-- If `P` splits, its weight-`n` factor is the product of the linear factors `X - α` over its roots
`α` that are Weil `q`-numbers of weight `n`, with multiplicity. -/
theorem weightFactor_eq_rootsFactor [DecidablePred (IsWeilNumber q n : K → Prop)]
    (hP : P.Splits) : weightFactor q n P = rootsFactor (IsWeilNumber q n) P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [rootsFactor_def]
  · have h := aroots_weightFactor (q := q) (n := n) (P := P) K
    simp only [aroots_def, Algebra.algebraMap_self, map_id] at h
    rw [(hP.of_dvd hP0 weightFactor_dvd).eq_prod_roots_of_monic weightFactor_monic, h,
      rootsFactor_def]

/-- If no root of `P` in an algebraic closure is a Weil `q`-number of weight `n`, the weight-`n`
factor of `P` is `1`. -/
theorem weightFactor_eq_one (h : ∀ α ∈ P.aroots (AlgebraicClosure K), ¬IsWeilNumber q n α) :
    weightFactor q n P = 1 := by
  classical
  rw [weightFactor, Multiset.filter_eq_nil.2 fun p hp hW ↦ ?_, Multiset.prod_zero]
  obtain ⟨α, hα⟩ := exists_mem_aroots_of_degree_pos (Ω := AlgebraicClosure K)
    (degree_pos_of_irreducible (irreducible_of_normalized_factor p hp))
  exact h α (Multiset.mem_of_le (aroots_le_of_mem_normalizedFactors hp) hα) (hW α hα)

/-- Weight factors of different weights are coprime. -/
theorem isCoprime_weightFactor (h : n ≠ m) (P Q : K[X]) :
    IsCoprime (weightFactor q n P) (weightFactor q m Q) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)]
  refine fun α ↦ not_and_or.1 fun ⟨hn, hm⟩ ↦ h ?_
  exact (isWeilNumber_of_mem_aroots_weightFactor
    (mem_aroots.2 ⟨weightFactor_monic.ne_zero, hn⟩)).unique
      (isWeilNumber_of_mem_aroots_weightFactor (mem_aroots.2 ⟨weightFactor_monic.ne_zero, hm⟩))

/-- If `P = weightFactor q n P * B`, the roots of the complementary factor `B` are the roots of
`P` that are not Weil `q`-numbers of weight `n`, with multiplicity. -/
theorem aroots_of_eq_weightFactor_mul {B : K[X]} (hB : P = weightFactor q n P * B) (Ω : Type*)
    [Field Ω] [Algebra K Ω] [Algebra ℚ Ω] [DecidablePred (IsWeilNumber q n : Ω → Prop)] :
    B.aroots Ω = (P.aroots Ω).filter fun α ↦ ¬IsWeilNumber q n α := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [weightFactor_zero, one_mul] at hB
    simp [← hB]
  have h : (P.aroots Ω).filter (IsWeilNumber q n) + B.aroots Ω =
      (P.aroots Ω).filter (IsWeilNumber q n) +
        (P.aroots Ω).filter fun α ↦ ¬IsWeilNumber q n α := by
    rw [Multiset.filter_add_not, ← aroots_weightFactor, ← aroots_mul (hB ▸ hP), ← hB]
  exact add_left_cancel h

/-- If `Q = weightFactor q n Q * B` with `Q ≠ 0`, the complementary factor `B` is coprime to the
weight-`n` factor of every polynomial: no root of `B` has weight `n`. -/
theorem isCoprime_weightFactor_of_eq_mul {Q B : K[X]} (hQ : Q ≠ 0)
    (hB : Q = weightFactor q n Q * B) (P : K[X]) : IsCoprime (weightFactor q n P) B := by
  classical
  have hB0 : B ≠ 0 := right_ne_zero_of_mul (hB ▸ hQ)
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)]
  refine fun α ↦ not_and_or.1 fun ⟨hn, hb⟩ ↦ ?_
  have hα := mem_aroots.2 ⟨hB0, hb⟩
  rw [aroots_of_eq_weightFactor_mul hB] at hα
  exact (Multiset.mem_filter.1 hα).2
    (isWeilNumber_of_mem_aroots_weightFactor (mem_aroots.2 ⟨weightFactor_monic.ne_zero, hn⟩))

/-- A monic polynomial each of whose roots in an algebraic closure is a Weil `q`-number of some
weight in a finite set `S` is the product of its weight factors over `S`. -/
theorem prod_weightFactor (hP : P.Monic) {S : Finset ℤ}
    (hS : ∀ α ∈ P.aroots (AlgebraicClosure K), ∃ n ∈ S, IsWeilNumber q n α) :
    ∏ n ∈ S, weightFactor q n P = P := by
  classical
  simp only [weightFactor]
  rw [← Multiset.prod_sum, Multiset.sum_filter_eq_self fun p hp ↦ ?_,
    prod_normalizedFactors_eq hP.ne_zero, hP.normalize_eq_self]
  -- Each irreducible factor has a root, whose weight is the unique weight of the factor.
  have hirr := irreducible_of_normalized_factor p hp
  obtain ⟨α, hα⟩ := exists_mem_aroots_of_degree_pos (Ω := AlgebraicClosure K)
    (degree_pos_of_irreducible hirr)
  obtain ⟨n, hn, hαn⟩ := hS α (Multiset.mem_of_le (aroots_le_of_mem_normalizedFactors hp) hα)
  exact ⟨n, ⟨hn, (isWeilNumber_iff_of_irreducible hirr hα).1 hαn⟩,
    fun m ⟨_, hm⟩ ↦ (hm α hα).unique hαn⟩

end WeightFactor

/-! ### The weight parts of an endomorphism -/

section WeightPart

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℝ} {n m : ℤ} {F : End K V}

/-- The *weight-`n` part* of an endomorphism `F`, relative to `q`: the kernel of the weight-`n`
factor of the characteristic polynomial of `F`, evaluated at `F`. It is the largest `F`-stable
subspace on which `F` is pure of weight `n` (`TauCeti.isPure_restrict_weightPart`,
`TauCeti.le_weightPart_of_isPure`). -/
noncomputable def weightPart (q : ℝ) (n : ℤ) (F : End K V) : Submodule K V :=
  LinearMap.ker (aeval F (weightFactor q n F.charpoly))

/-- A vector lies in the weight-`n` part of `F` exactly when the weight-`n` factor of the
characteristic polynomial, evaluated at `F`, kills it. -/
theorem mem_weightPart {x : V} :
    x ∈ weightPart q n F ↔ aeval F (weightFactor q n F.charpoly) x = 0 :=
  LinearMap.mem_ker

/-- The weight-`n` part of `F` is `F`-stable. -/
theorem weightPart_le_comap : weightPart q n F ≤ (weightPart q n F).comap F :=
  Module.End.mapsTo_ker_aeval F _

/-- The characteristic polynomial of `F` is the product of its weight-`n` factor and a
complementary factor coprime to it. -/
private theorem exists_charpoly_eq_weightFactor_mul :
    ∃ B, F.charpoly = weightFactor q n F.charpoly * B ∧
      IsCoprime (weightFactor q n F.charpoly) B := by
  obtain ⟨B, hB⟩ := weightFactor_dvd (q := q) (n := n) (P := F.charpoly)
  exact ⟨B, hB, isCoprime_weightFactor_of_eq_mul F.charpoly_monic.ne_zero hB _⟩

/-- The restriction of `F` to its weight-`n` part has the weight-`n` factor of the characteristic
polynomial of `F` as characteristic polynomial. -/
theorem charpoly_restrict_weightPart :
    (F.restrict (weightPart_le_comap (q := q) (n := n))).charpoly =
      weightFactor q n F.charpoly := by
  obtain ⟨B, hB, hc⟩ := exists_charpoly_eq_weightFactor_mul (q := q) (n := n) (F := F)
  exact LinearMap.charpoly_restrict_ker_aeval hB hc weightFactor_monic

/-- The restriction of `F` to its weight-`n` part is pure of weight `n`. -/
theorem isPure_restrict_weightPart :
    IsPure q n (F.restrict (weightPart_le_comap (q := q) (n := n))) :=
  (isPure_iff_forall_mem_aroots (AlgebraicClosure K)).2 fun _ hα ↦
    isWeilNumber_of_mem_aroots_weightFactor (charpoly_restrict_weightPart (F := F) ▸ hα)

/-- The dimension of the weight-`n` part of `F` is the number of characteristic roots of `F` that
are Weil `q`-numbers of weight `n`, counted with multiplicity. -/
theorem finrank_weightPart [DecidablePred (IsWeilNumber q n : AlgebraicClosure K → Prop)] :
    finrank K (weightPart q n F) =
      (F.charpoly.aroots (AlgebraicClosure K)).countP (IsWeilNumber q n) := by
  rw [← LinearMap.card_aroots_charpoly (F.restrict weightPart_le_comap) (AlgebraicClosure K),
    charpoly_restrict_weightPart, aroots_weightFactor, Multiset.countP_eq_card_filter]

/-- The weight-`n` part of `F` is the whole space exactly when `F` is pure of weight `n`. -/
theorem weightPart_eq_top_iff : weightPart q n F = ⊤ ↔ IsPure q n F := by
  refine ⟨fun h ↦ (isPure_iff_forall_mem_aroots (AlgebraicClosure K)).2 fun α hα ↦ ?_, fun h ↦ ?_⟩
  · have h0 : aeval F (weightFactor q n F.charpoly) = 0 := LinearMap.ker_eq_top.1 h
    exact isWeilNumber_of_mem_aroots_weightFactor (mem_aroots.2 ⟨weightFactor_monic.ne_zero,
      LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero F h0 hα⟩)
  · rw [weightPart, weightFactor_eq_self F.charpoly_monic fun α hα ↦
      h.isWeilNumber_of_mem_aroots hα, LinearMap.aeval_self_charpoly, LinearMap.ker_zero]

/-- The weight-`n` part of `F` is zero exactly when no characteristic root of `F` is a Weil
`q`-number of weight `n`. -/
theorem weightPart_eq_bot_iff :
    weightPart q n F = ⊥ ↔ ∀ α ∈ F.charpoly.aroots (AlgebraicClosure K), ¬IsWeilNumber q n α := by
  classical
  rw [← Submodule.finrank_eq_zero, finrank_weightPart, Multiset.countP_eq_zero]

/-- If `F` is pure of weight `m`, its weight-`n` part is zero for every `n ≠ m`. -/
theorem weightPart_eq_bot_of_isPure (hF : IsPure q m F) (h : n ≠ m) : weightPart q n F = ⊥ :=
  weightPart_eq_bot_iff.2 fun _ hα hαn ↦ h (hαn.unique (hF.isWeilNumber_of_mem_aroots hα))

/-- The weight parts of an endomorphism are independent. -/
theorem iSupIndep_weightPart : iSupIndep fun n ↦ weightPart q n F :=
  Module.End.iSupIndep_ker_aeval F fun _ _ h ↦ isCoprime_weightFactor h _ _

/-- The parts of `F` of weights in a set `s` span the whole space exactly when every characteristic
root of `F` in an algebraic closure is a Weil `q`-number of some weight in `s`. -/
theorem biSup_weightPart_eq_top_iff {s : Set ℤ} :
    ⨆ n ∈ s, weightPart q n F = ⊤ ↔
      ∀ α ∈ F.charpoly.aroots (AlgebraicClosure K), ∃ n ∈ s, IsWeilNumber q n α := by
  classical
  have hker (S : Finset ℤ) : ⨆ n ∈ S, weightPart q n F =
      LinearMap.ker (aeval F (∏ n ∈ S, weightFactor q n F.charpoly)) :=
    Module.End.iSup_ker_aeval_eq_ker_aeval_prod F
      (Pairwise.set_pairwise (fun _ _ h ↦ isCoprime_weightFactor h _ _) _)
  constructor
  · intro h α hα
    -- Only finitely many parts are nonzero, and the product of their weight factors kills `F`.
    have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightPart (q := q) (F := F))
    have htop : ⨆ n ∈ hfin.toFinset.filter (· ∈ s), weightPart q n F = ⊤ := by
      refine eq_top_iff.2 (h.ge.trans (iSup₂_le fun n hn ↦ ?_))
      by_cases h0 : weightPart q n F = ⊥
      · exact h0.trans_le bot_le
      · exact le_iSup₂_of_le n (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 h0, hn⟩) le_rfl
    rw [hker, LinearMap.ker_eq_top] at htop
    have hroot := LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero F htop hα
    rw [map_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨n, hn, h0⟩ := hroot
    exact ⟨n, (Finset.mem_filter.1 hn).2, isWeilNumber_of_mem_aroots_weightFactor
      (mem_aroots.2 ⟨weightFactor_monic.ne_zero, h0⟩)⟩
  · intro h
    -- Collect the finitely many weights that occur.
    choose! w hws hw using h
    set S := ((F.charpoly.aroots (AlgebraicClosure K)).map w).toFinset
    have hS : ∀ n ∈ S, n ∈ s := by simpa [S] using hws
    refine eq_top_iff.2 (le_trans ?_ (biSup_mono hS))
    rw [hker, prod_weightFactor F.charpoly_monic fun α hα ↦
      ⟨w α, Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem w hα), hw α hα⟩,
      LinearMap.aeval_self_charpoly, LinearMap.ker_zero]

/-- If every characteristic root of `F` in an algebraic closure is a Weil `q`-number, the weight
parts of `F` span the whole space. -/
theorem iSup_weightPart_eq_top
    (h : ∀ α ∈ F.charpoly.aroots (AlgebraicClosure K), ∃ n, IsWeilNumber q n α) :
    ⨆ n, weightPart q n F = ⊤ := by
  simpa using biSup_weightPart_eq_top_iff (s := Set.univ).2 (by simpa using h)

/-- **Decomposition by weights.** If every characteristic root of `F` in an algebraic closure is
a Weil `q`-number, `V` is the internal direct sum of the weight parts of `F`. Each part is
`F`-stable (`TauCeti.weightPart_le_comap`) and `F` is pure of weight `n` on the weight-`n` part
(`TauCeti.isPure_restrict_weightPart`). -/
theorem isInternal_weightPart
    (h : ∀ α ∈ F.charpoly.aroots (AlgebraicClosure K), ∃ n, IsWeilNumber q n α) :
    DirectSum.IsInternal fun n ↦ weightPart q n F :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_weightPart
    (iSup_weightPart_eq_top h)

section Map

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] {G : End K W}

-- In the next two lemmas `u` is bound before `F` and `G`: dot notation `u.map_weightPart_le` would
-- otherwise fill the implicit endomorphism `F`, whose type unfolds to a type of linear maps.

/-- **Functoriality of the weight decomposition.** A linear map intertwining `F` and `G` carries
the weight-`n` part of `F` into the weight-`n` part of `G`. -/
theorem _root_.LinearMap.map_weightPart_le (u : V →ₗ[K] W) {F : End K V} {G : End K W}
    (hu : G ∘ₗ u = u ∘ₗ F) : (weightPart q n F).map u ≤ weightPart q n G := by
  obtain ⟨B, hB, -⟩ := exists_charpoly_eq_weightFactor_mul (q := q) (n := n) (F := G)
  exact Module.End.map_ker_aeval_le_ker_aeval_of_isCoprime hu
    (hB ▸ LinearMap.aeval_self_charpoly G)
    (isCoprime_weightFactor_of_eq_mul G.charpoly_monic.ne_zero hB F.charpoly)

/-- **Exactness of the weight decomposition.** A surjective linear map intertwining `F` and `G`
carries the weight-`n` part of `F` onto the weight-`n` part of `G`. -/
theorem _root_.LinearMap.map_weightPart_of_surjective (u : V →ₗ[K] W) {F : End K V} {G : End K W}
    (hu : G ∘ₗ u = u ∘ₗ F) (hsurj : Function.Surjective u) :
    (weightPart q n F).map u = weightPart q n G := by
  refine le_antisymm (u.map_weightPart_le hu) ?_
  obtain ⟨B, hB, s, t, hst⟩ := exists_charpoly_eq_weightFactor_mul (q := q) (n := n) (F := F)
  -- The characteristic polynomial of `F` kills `G`, so its weight-`n` factor kills the
  -- weight-`n` part of `G`.
  have hG : aeval G (weightFactor q n F.charpoly * B) = 0 := by
    rw [← hB, ← LinearMap.cancel_right hsurj, Module.End.aeval_comp_of_comp_eq hu,
      LinearMap.aeval_self_charpoly, LinearMap.comp_zero, LinearMap.zero_comp]
  refine (Module.End.ker_aeval_le_ker_aeval_of_isCoprime hG
    (isCoprime_weightFactor_of_eq_mul F.charpoly_monic.ne_zero hB G.charpoly)).trans_eq ?_
  -- Both kernels are ranges of the same polynomial, which commutes with `u`.
  rw [weightPart, ← Module.End.range_aeval_mul_eq_ker_aeval hst hG,
    ← Module.End.range_aeval_mul_eq_ker_aeval hst (hB ▸ F.aeval_self_charpoly),
    ← LinearMap.range_comp, ← Module.End.aeval_comp_of_comp_eq hu,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)]

/-- An endomorphism `G` is pure of weight `n` if the images of linear maps `uᵢ : Vᵢ → W`,
intertwining endomorphisms `Fᵢ` pure of weight `n` with `G`, span `W`. The family may be infinite,
and the sum of the images need not be direct. -/
theorem isPure_of_iSup_range_eq_top {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)] {F : ∀ i, End K (V i)}
    (hF : ∀ i, IsPure q n (F i)) (u : ∀ i, V i →ₗ[K] W) (hu : ∀ i, G ∘ₗ u i = u i ∘ₗ F i)
    (htop : ⨆ i, LinearMap.range (u i) = ⊤) : IsPure q n G := by
  rw [← weightPart_eq_top_iff, eq_top_iff, ← htop]
  refine iSup_le fun i ↦ ?_
  rw [LinearMap.range_eq_map, ← weightPart_eq_top_iff.2 (hF i)]
  exact (u i).map_weightPart_le (hu i)

/-- If the characteristic polynomial of `F` splits, the weight-`n` part of `F` is the sum of the
maximal generalized eigenspaces of `F` at the Weil `q`-numbers of weight `n`. -/
theorem weightPart_eq_iSup_maxGenEigenspace (hF : F.charpoly.Splits) :
    weightPart q n F = ⨆ (α : K) (_ : IsWeilNumber q n α), F.maxGenEigenspace α := by
  classical
  rw [weightPart, weightFactor_eq_rootsFactor hF,
    Module.End.ker_aeval_rootsFactor_eq_iSup_maxGenEigenspace]

/-- An endomorphism is pure of weight `n` exactly when its restrictions to the members of a spanning
family of stable subspaces are. The family may be infinite, and its sum need not be direct. -/
theorem isPure_iff_forall_isPure_restrict {ι : Type*} {U : ι → Submodule K V}
    (hU : ∀ i, U i ≤ (U i).comap F) (htop : ⨆ i, U i = ⊤) :
    IsPure q n F ↔ ∀ i, IsPure q n (F.restrict (hU i)) :=
  ⟨fun h i ↦ h.of_injective (U i).injective_subtype (LinearMap.ext fun _ ↦ rfl),
    fun h ↦ isPure_of_iSup_range_eq_top h (fun i ↦ (U i).subtype)
      (fun _ ↦ LinearMap.ext fun _ ↦ rfl) (by simpa using htop)⟩

/-- There is no nonzero linear map intertwining an endomorphism pure of weight `n` with one pure
of a different weight `m`. -/
theorem eq_zero_of_comp_eq_of_isPure (hF : IsPure q n F) (hG : IsPure q m G) (hnm : n ≠ m)
    {u : V →ₗ[K] W} (hu : G ∘ₗ u = u ∘ₗ F) : u = 0 := by
  have h := u.map_weightPart_le (q := q) (n := n) hu
  rw [weightPart_eq_top_iff.2 hF, Submodule.map_top, weightPart_eq_bot_of_isPure hG hnm,
    le_bot_iff, LinearMap.range_eq_bot] at h
  exact h

omit [Algebra ℚ K] in
/-- Let `ι` be a field embedding into `ℂ` of an algebraically closed field `Ω` over `K`. There is
no nonzero linear map intertwining an endomorphism whose characteristic roots in `Ω` are all
`ι`-pure of weight `β` with one whose characteristic roots are all `ι`-pure of a different real
weight `γ`. -/
theorem eq_zero_of_comp_eq_of_isIotaPure {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (ι : Ω →+* ℂ) {β γ : ℝ} (hF : ∀ α ∈ F.charpoly.aroots Ω, IsIotaPure ι q β α)
    (hG : ∀ α ∈ G.charpoly.aroots Ω, IsIotaPure ι q γ α) (hβγ : β ≠ γ) {u : V →ₗ[K] W}
    (hu : G ∘ₗ u = u ∘ₗ F) : u = 0 := by
  refine Module.End.eq_zero_of_comp_eq_of_isCoprime_charpoly hu ?_
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K Ω]
  refine fun α ↦ not_and_or.1 fun ⟨hαF, hαG⟩ ↦ hβγ ?_
  exact (hF α ((LinearMap.mem_aroots_charpoly_iff _).2 hαF)).unique
    (hG α ((LinearMap.mem_aroots_charpoly_iff _).2 hαG))

end Map

/-- An `F`-stable subspace on which `F` is pure of weight `n` lies in the weight-`n` part of `F`,
which is therefore the largest such subspace. -/
theorem le_weightPart_of_isPure {U : Submodule K V} (hU : U ≤ U.comap F)
    (h : IsPure q n (F.restrict hU)) : U ≤ weightPart q n F := by
  have := U.subtype.map_weightPart_le (q := q) (n := n) (F := F.restrict hU) (G := F)
    (by ext; simp)
  rwa [weightPart_eq_top_iff.2 h, Submodule.map_top, Submodule.range_subtype] at this

/-- The weight-`n` part of the restriction of `F` to a stable subspace `U` is the intersection of
`U` with the weight-`n` part of `F`. -/
theorem weightPart_restrict {U : Submodule K V} (hU : U ≤ U.comap F) :
    weightPart q n (F.restrict hU) = (weightPart q n F).comap U.subtype := by
  have hle := U.subtype.map_weightPart_le (q := q) (n := n) (F := F.restrict hU) (G := F)
    (LinearMap.ext fun _ ↦ rfl)
  -- `F` preserves the intersection, which embeds into the weight-`n` part of `F`.
  have hstab : (weightPart q n F).comap U.subtype ≤
      ((weightPart q n F).comap U.subtype).comap (F.restrict hU) := by
    intro x hx
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.coe_restrict_apply]
    exact weightPart_le_comap (Submodule.mem_comap.1 hx)
  let i : (weightPart q n F).comap U.subtype →ₗ[K] weightPart q n F :=
    U.subtype.restrict fun _ hx ↦ hx
  have hi : Function.Injective i := fun x y h ↦ Subtype.ext <| Subtype.ext <| by
    simpa only [i, LinearMap.coe_restrict_apply, Submodule.subtype_apply] using
      congrArg Subtype.val h
  exact le_antisymm (Submodule.map_le_iff_le_comap.1 hle) <| le_weightPart_of_isPure hstab <|
    isPure_restrict_weightPart.of_injective hi (LinearMap.ext fun _ ↦ rfl)

/-- **Strictness of the weight decomposition.** The image of the weight-`n` part of `F` under a
linear map `u` intertwining `F` and `G` is the intersection of the range of `u` with the weight-`n`
part of `G`. -/
theorem _root_.LinearMap.map_weightPart {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (u : V →ₗ[K] W) {F : End K V} {G : End K W} (hu : G ∘ₗ u = u ∘ₗ F) :
    (weightPart q n F).map u = LinearMap.range u ⊓ weightPart q n G := by
  rw [← Submodule.map_comap_subtype,
    ← weightPart_restrict (LinearMap.range_le_comap_range_of_comp_eq hu),
    ← u.rangeRestrict.map_weightPart_of_surjective (F := F)
      (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hu x)) u.surjective_rangeRestrict,
    ← Submodule.map_comp, LinearMap.subtype_comp_codRestrict]

/-- The intersection of an `F`-stable subspace `U` with the sum of the parts of `F` of weights in a
set `s` is the sum of its intersections with these parts. -/
theorem inf_biSup_weightPart {U : Submodule K V} (hU : U ≤ U.comap F) (s : Set ℤ) :
    U ⊓ ⨆ n ∈ s, weightPart q n F = ⨆ n ∈ s, U ⊓ weightPart q n F := by
  -- `U` is the kernel of the quotient map, which preserves weight parts.
  have h := U.mkQ.ker_inf_iSup_eq_iSup_inf_of_map_le (A := fun n : s ↦ weightPart q n F)
    ((iSupIndep_weightPart (q := q) (F := U.mapQ U F hU)).comp Subtype.val_injective)
    fun n ↦ U.mkQ.map_weightPart_le (LinearMap.ext fun _ ↦ rfl)
  simpa only [Submodule.ker_mkQ, iSup_subtype] using h

/-- An eigenvector of `F` whose eigenvalue is a Weil `q`-number of weight `n` lies in the weight-`n`
part of `F`. -/
theorem mem_weightPart_of_apply_eq_smul {α : K} (hα : IsWeilNumber q n α) {x : V}
    (hx : F x = α • x) : x ∈ weightPart q n F := by
  have h := (LinearMap.toSpanSingleton K V x).map_weightPart_le (q := q) (n := n)
    (F := α • (1 : End K K)) (G := F) (by ext; simp [hx])
  rw [weightPart_eq_top_iff.2 (isPure_smul_one hα)] at h
  exact h ⟨1, Submodule.mem_top, by simp⟩

/-- Let `1 < q` be a natural number. A vector on which `F` acts by `q⁻¹` lies in the weight-`-2`
part of `F`. -/
theorem mem_weightPart_neg_two_of_apply_eq_inv_smul {q : ℕ} (hq : 1 < q) {x : V}
    (hx : F x = (q : K)⁻¹ • x) : x ∈ weightPart q (-2) F := by
  refine mem_weightPart_of_apply_eq_smul ?_ hx
  simpa using isWeilNumber_ratCast_zpow (K := K) (q := (q : ℚ)) (by exact_mod_cast hq) (-1)

/-- Let `U` be an `F`-stable subspace on which `F` is pure of weight `n`, such that `F` is pure of
a different weight `m` on `V ⧸ U`. Then `U` has a unique `F`-stable complement, the weight-`m`
part of `F`. -/
theorem existsUnique_isCompl_of_isPure (U : Submodule K V) (hU : U ≤ U.comap F)
    (h₁ : IsPure q n (F.restrict hU)) (h₂ : IsPure q m (U.mapQ U F hU)) (hnm : n ≠ m) :
    ∃! U' : Submodule K V, IsCompl U U' ∧ U' ≤ U'.comap F := by
  classical
  have hdisj : Disjoint (weightPart q n F) (weightPart q m F) :=
    iSupIndep_weightPart.pairwiseDisjoint hnm
  have hUn : U ≤ weightPart q n F := le_weightPart_of_isPure hU h₁
  refine ⟨weightPart q m F, ⟨?_, weightPart_le_comap⟩, fun U' ⟨hc, hU'⟩ ↦ ?_⟩
  · -- `U` and the weight-`m` part are disjoint, and their dimensions add up to `dim V`.
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 (hdisj.mono_left hUn)
    have hχ := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U F hU
    have hcount : (F.charpoly.aroots (AlgebraicClosure K)).countP (IsWeilNumber q m) =
        ((U.mapQ U F hU).charpoly.aroots (AlgebraicClosure K)).card := by
      rw [hχ, aroots_mul (hχ ▸ F.charpoly_monic.ne_zero), Multiset.countP_add,
        ← finrank_weightPart (F := F.restrict hU), weightPart_eq_bot_of_isPure h₁ hnm.symm,
        finrank_bot,
        Multiset.countP_eq_card.2 fun α hα ↦ h₂.isWeilNumber_of_mem_aroots hα, zero_add]
    rw [finrank_weightPart, hcount, LinearMap.card_aroots_charpoly,
      add_comm, Submodule.finrank_quotient_add_finrank]
  · -- `F` is pure of weight `m` on `U'`, which maps isomorphically onto `V ⧸ U`.
    have hm : IsPure q m (F.restrict hU') :=
      h₂.of_injective (i := (Submodule.quotientEquivOfIsCompl U U' hc).symm.toLinearMap)
        (LinearEquiv.injective _) (by ext; simp)
    -- So `U'` lies in the weight-`m` part, and the modular law gives equality.
    have h := sup_inf_assoc_of_le U (le_weightPart_of_isPure hU' hm)
    rw [hc.symm.sup_eq_top, top_inf_eq, (hdisj.mono_left hUn).eq_bot, sup_bot_eq] at h
    exact h.symm

end WeightPart

end TauCeti
