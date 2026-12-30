/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Face
public import TauCeti.Algebra.TotalMonoidAlgebra.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Adic completion of a positively graded monoid algebra

Let `P` be a finitely generated additive commutative monoid with an additive degree
`d : P →+ ℕ` that is positive off zero. The completion of `R[P]` at the ideal generated
by the nonconstant monomials is the total monoid algebra `R⟦P⟧`. This identifies completions
along closed strata of affine toric charts once the invertible monomials have been moved
into the coefficient ring.

Modulo the `n`-th power of the ideal one retains the exponents that cannot be written as a
sum of `n` nonzero elements and a remainder. A finite generating set gives only finitely
many such exponents. The degree ensures that each exponent is retained at some level.
The comparison sends a formal series to its compatible finite truncations. For free exponent
monoids on a finite set, see Mathlib's `MvPowerSeries.toAdicCompletionAlgEquiv`.
-/

public section

open scoped Pointwise

namespace TotalAddMonoidAlgebra

variable {P R : Type*} [AddCommMonoid P]

section MonoidAlgebraScalars

variable {S : Type*} [CommSemiring S] [Finset.HasAntidiagonal P] [DecidableEq P]

/-- A polynomial acts on a total monoid algebra through its inclusion as a formal series. -/
noncomputable scoped instance monoidAlgebraAlgebra :
    Algebra (AddMonoidAlgebra S P) (TotalAddMonoidAlgebra S P) :=
  ofAddMonoidAlgebraRingHom.toAlgebra

/-- The scalar map from the monoid algebra is the finitely supported series inclusion. -/
theorem algebraMap_eq_ofAddMonoidAlgebraRingHom :
    algebraMap (AddMonoidAlgebra S P) (TotalAddMonoidAlgebra S P) =
      ofAddMonoidAlgebraRingHom := (rfl)

end MonoidAlgebraScalars

/-- The exponents discarded at level `n` of the completion at the nonconstant monomials. -/
private def discarded (P : Type*) [AddCommMonoid P] (n : ℕ) : Set P :=
  n • ({0} : Set P)ᶜ + Set.univ

private theorem add_mem_discarded {n : ℕ} {a : P} (ha : a ∈ discarded P n) (b : P) :
    b + a ∈ discarded P n := by
  obtain ⟨u, hu, v, -, rfl⟩ := ha
  exact ⟨u, hu, b + v, Set.mem_univ _, by ac_rfl⟩

private theorem discarded_antitone : Antitone (discarded P) := by
  apply antitone_nat_of_succ_le
  intro n a ha
  unfold discarded at ha ⊢
  rw [succ_nsmul, add_assoc] at ha
  obtain ⟨u, hu, v, -, rfl⟩ := ha
  exact ⟨u, hu, v, Set.mem_univ _, rfl⟩

private theorem le_degree_of_mem_discarded (d : P →+ ℕ) (hd : ∀ p ≠ 0, 0 < d p)
    {n : ℕ} {p : P} (hp : p ∈ discarded P n) : n ≤ d p := by
  obtain ⟨q, hq, r, -, rfl⟩ := hp
  suffices n ≤ d q by rw [map_add]; omega
  induction n generalizing q with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [succ_nsmul] at hq
    obtain ⟨a, ha, b, hb, rfl⟩ := hq
    have h₁ := ih a ha
    have h₂ := hd b (by simpa using hb)
    rw [map_add]
    omega

private theorem finite_compl_discarded [IsAddFG P] (n : ℕ) : (discarded P n)ᶜ.Finite := by
  classical
  obtain ⟨s, hs⟩ := AddMonoid.isAddFG_iff.mp (inferInstance : IsAddFG P)
  let t : Set P := (s : Set P) \ {0}
  have ht : AddSubmonoid.closure t = ⊤ := by
    rw [AddSubmonoid.closure_sdiff_singleton_zero, hs]
  have hfinite (k : ℕ) : (k • t).Finite := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul]
      exact ih.add (s.finite_toSet.subset Set.sdiff_subset)
  have hsum (l : List P) (hl : ∀ p ∈ l, p ∈ t) : l.sum ∈ l.length • t := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.sum_cons, List.length_cons, succ_nsmul, add_comm p]
      exact ⟨l.sum, ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq),
        p, hl p List.mem_cons_self, rfl⟩
  refine (Set.finite_iUnion (fun k : Fin n ↦ hfinite k)).subset fun p hp ↦ ?_
  obtain ⟨l, hl, rfl⟩ := AddSubmonoid.exists_list_of_mem_closure
    (show p ∈ AddSubmonoid.closure t by rw [ht]; trivial)
  have hlt : l.length < n := by
    by_contra! hle
    apply hp
    refine discarded_antitone hle ⟨l.sum, ?_, 0, Set.mem_univ _, add_zero _⟩
    exact Set.nsmul_subset_nsmul_left (n := l.length)
      (show t ⊆ ({0} : Set P)ᶜ from fun _ hp ↦ hp.2) (hsum l hl)
  exact Set.mem_iUnion.mpr ⟨⟨l.length, hlt⟩, hsum l hl⟩

variable [CommRing R]

private theorem faceIdeal_bot_pow (n : ℕ) :
    ((⊥ : AddSubmonoid P).faceIdeal R) ^ n =
      Ideal.span (AddMonoidAlgebra.of' R P '' discarded P n) := by
  have huniv : Ideal.span (AddMonoidAlgebra.of' R P '' (Set.univ : Set P)) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    exact Ideal.subset_span ⟨0, Set.mem_univ _, by
      simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]⟩
  rw [discarded, AddMonoidAlgebra.ideal_span_of'_image_add, huniv, Ideal.mul_top,
    AddMonoidAlgebra.ideal_span_of'_image_nsmul, AddSubmonoid.faceIdeal_def,
    AddSubmonoid.coe_bot]

/-- Two polynomials agree modulo the `n`-th power of the ideal of nonconstant monomials
exactly when their coefficients agree at each exponent retained at that level. -/
private theorem quotient_mk_eq_iff {n : ℕ} {f g : AddMonoidAlgebra R P} :
    Ideal.Quotient.mk (((⊥ : AddSubmonoid P).faceIdeal R) ^ n) f =
      Ideal.Quotient.mk (((⊥ : AddSubmonoid P).faceIdeal R) ^ n) g ↔
        ∀ p ∉ discarded P n, f.coeff p = g.coeff p := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, faceIdeal_bot_pow,
    AddMonoidAlgebra.mem_ideal_span_of'_image_iff (fun b _ h ↦ add_mem_discarded h b)]
  simp [AddMonoidAlgebra.coeff_sub, sub_eq_zero]

variable [IsAddFG P]

/-- The polynomial obtained by keeping precisely the exponents retained at level `n`. -/
private noncomputable def truncation (n : ℕ) (f : TotalAddMonoidAlgebra R P) :
    AddMonoidAlgebra R P := by
  classical
  let h := finite_compl_discarded (P := P) n
  exact AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset h.toFinset (fun p ↦ if p ∉ discarded P n then f.coeff p else 0)
      (by intro p hp; by_cases hm : p ∈ discarded P n <;> simp_all))

private theorem coeff_truncation {n : ℕ} {p : P} (hp : p ∉ discarded P n)
    (f : TotalAddMonoidAlgebra R P) : (truncation n f).coeff p = f.coeff p := by
  simp [truncation, AddMonoidAlgebra.coeff_ofCoeff, hp]

variable [Finset.HasAntidiagonal P] [DecidableEq P]

private noncomputable def truncationAlgHom (n : ℕ) :
    TotalAddMonoidAlgebra R P →ₐ[R]
      AddMonoidAlgebra R P ⧸ ((⊥ : AddSubmonoid P).faceIdeal R) ^ n where
  toFun f := Ideal.Quotient.mk _ (truncation n f)
  map_zero' := (quotient_mk_eq_iff (g := 0)).mpr fun p hp ↦ by simp [coeff_truncation hp]
  map_add' f g := by
    rw [← map_add, quotient_mk_eq_iff]
    intro p hp
    simp [coeff_truncation hp]
  map_one' := (quotient_mk_eq_iff (g := 1)).mpr fun p hp ↦ by
    simp [coeff_truncation hp, one_def, AddMonoidAlgebra.one_def, coeff_single,
      Finsupp.single_apply, Pi.single_apply]
  map_mul' f g := by
    rw [← map_mul, quotient_mk_eq_iff]
    intro p hp
    rw [coeff_truncation hp, coeff_mul,
      AddMonoidAlgebra.coeff_mul_antidiag _ _ p _ Finset.mem_antidiagonal]
    apply Finset.sum_congr rfl
    intro ab hab
    have he := Finset.mem_antidiagonal.mp hab
    have ha : ab.1 ∉ discarded P n := fun h ↦ hp <| by
      rw [← he, add_comm]
      exact add_mem_discarded h ab.2
    have hb : ab.2 ∉ discarded P n := fun h ↦ hp (he ▸ add_mem_discarded h ab.1)
    rw [coeff_truncation ha, coeff_truncation hb]
  commutes' r := (quotient_mk_eq_iff (g := algebraMap R (AddMonoidAlgebra R P) r)).mpr
    fun p hp ↦ by
      simp [coeff_truncation hp, algebraMap_apply, AddMonoidAlgebra.coe_algebraMap,
        coeff_single, Finsupp.single_apply, Pi.single_apply]

private theorem truncationAlgHom_factor {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)).comp
      (truncationAlgHom (R := R) (P := P) n) = truncationAlgHom m := by
  ext f : 1
  simp only [AlgHom.comp_apply, truncationAlgHom, AlgHom.coe_mk]
  exact quotient_mk_eq_iff.mpr fun p hp ↦ by
    rw [coeff_truncation (fun hpn ↦ hp (discarded_antitone h hpn)), coeff_truncation hp]

private noncomputable def adicCompletionHom :
    TotalAddMonoidAlgebra R P →ₐ[R]
      AdicCompletion ((⊥ : AddSubmonoid P).faceIdeal R) (AddMonoidAlgebra R P) :=
  AdicCompletion.liftAlgHom (R := R) _ truncationAlgHom truncationAlgHom_factor

private theorem eval_adicCompletionHom (n : ℕ) (f : TotalAddMonoidAlgebra R P) :
    AdicCompletion.evalₐ _ n (adicCompletionHom f) = Ideal.Quotient.mk _ (truncation n f) := by
  rw [adicCompletionHom, AdicCompletion.evalₐ_liftAlgHom]
  rfl

private theorem adicCompletionHom_bijective (d : P →+ ℕ) (hd : ∀ p ≠ 0, 0 < d p) :
    Function.Bijective (adicCompletionHom (R := R) (P := P)) := by
  constructor
  · intro f g hfg
    ext p
    have hp : p ∉ discarded P (d p + 1) := fun h ↦
      (Nat.not_succ_le_self _) (le_degree_of_mem_discarded d hd h)
    have h := congrArg (AdicCompletion.evalₐ _ (d p + 1)) hfg
    simp only [eval_adicCompletionHom, quotient_mk_eq_iff] at h
    simpa only [coeff_truncation hp] using h p hp
  · intro x
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective _ _ x
    have hcompat {m n : ℕ} (h : m ≤ n) :
        ∀ p ∉ discarded P m, (a.val n).coeff p = (a.val m).coeff p :=
      quotient_mk_eq_iff.mp (AdicCompletion.Ideal.mk_eq_mk _ h a)
    refine ⟨ofCoeff (fun p ↦ (a.val (d p + 1)).coeff p), ?_⟩
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [eval_adicCompletionHom, AdicCompletion.evalₐ_mk, quotient_mk_eq_iff]
    intro p hp
    have hdp : p ∉ discarded P (d p + 1) := fun h ↦
      (Nat.not_succ_le_self _) (le_degree_of_mem_discarded d hd h)
    rw [coeff_truncation hp, coeff_ofCoeff]
    exact (hcompat (le_max_right n (d p + 1)) p hdp).symm.trans
      (hcompat (le_max_left n (d p + 1)) p hp)

private theorem adicCompletionHom_of (f : AddMonoidAlgebra R P) :
    adicCompletionHom (ofAddMonoidAlgebraRingHom f) = AdicCompletion.of _ _ f := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [eval_adicCompletionHom, AdicCompletion.evalₐ_of, quotient_mk_eq_iff]
  intro p hp
  simp [coeff_truncation hp]

/-- A formal series over a finitely generated positively graded monoid is the compatible
family of its polynomial truncations modulo powers of the ideal of nonconstant monomials.
The equivalence is over the finitely supported monoid algebra, acting through the inclusion
of polynomials into formal series. -/
noncomputable def adicCompletionEquiv (d : P →+ ℕ) (hd : ∀ p ≠ 0, 0 < d p) :
    TotalAddMonoidAlgebra R P ≃ₐ[AddMonoidAlgebra R P]
      AdicCompletion ((⊥ : AddSubmonoid P).faceIdeal R) (AddMonoidAlgebra R P) := by
  refine AlgEquiv.ofBijective
    { toFun := adicCompletionHom
      map_one' := map_one adicCompletionHom
      map_mul' := map_mul adicCompletionHom
      map_zero' := map_zero adicCompletionHom
      map_add' := map_add adicCompletionHom
      commutes' := fun f ↦ ?_ } (adicCompletionHom_bijective d hd)
  rw [algebraMap_eq_ofAddMonoidAlgebraRingHom, AdicCompletion.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact adicCompletionHom_of f

private theorem adicCompletionEquiv_apply (d : P →+ ℕ) (hd : ∀ p ≠ 0, 0 < d p)
    (f : TotalAddMonoidAlgebra R P) :
    adicCompletionEquiv d hd f = adicCompletionHom f := by
  rw [adicCompletionEquiv, AlgEquiv.ofBijective_apply]
  rfl

/-- At level `n`, a polynomial represents the series exactly when they agree at the exponents
which are not sums of `n` nonzero elements and a remainder. -/
theorem evalₐ_adicCompletionEquiv_eq_iff (d : P →+ ℕ) (hd : ∀ p ≠ 0, 0 < d p)
    (n : ℕ) (f : TotalAddMonoidAlgebra R P) (g : AddMonoidAlgebra R P) :
    AdicCompletion.evalₐ _ n (adicCompletionEquiv d hd f) = Ideal.Quotient.mk _ g ↔
      ∀ p ∉ n • ({0} : Set P)ᶜ + Set.univ, f.coeff p = g.coeff p := by
  rw [adicCompletionEquiv_apply, eval_adicCompletionHom, quotient_mk_eq_iff]
  exact forall_congr' fun p ↦ forall_congr' fun hp ↦ by rw [coeff_truncation hp]

/-- Reduction of the completed series modulo the ideal of nonconstant monomials keeps
its constant coefficient. -/
@[simp]
theorem evalOneₐ_adicCompletionEquiv (d : P →+ ℕ) (hd : ∀ p ≠ 0, 0 < d p)
    (f : TotalAddMonoidAlgebra R P) :
    AdicCompletion.evalOneₐ _ (adicCompletionEquiv d hd f) =
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 (f.coeff 0)) := by
  have h := (evalₐ_adicCompletionEquiv_eq_iff d hd 1 f
    (AddMonoidAlgebra.single 0 (f.coeff 0))).mpr ?_
  · rw [← AdicCompletion.factorₐ_evalₐ_one, h, Ideal.Quotient.factor_mk]
  · intro p hp
    have hz : p = 0 := by
      by_contra hne
      apply hp
      exact ⟨p, by simpa using hne, 0, Set.mem_univ _, add_zero _⟩
    simp [hz]

/-- The comparison takes a finitely supported series to the image of its polynomial
under the canonical map to the adic completion. -/
@[simp]
theorem adicCompletionEquiv_ofAddMonoidAlgebraRingHom (d : P →+ ℕ) (hd : ∀ p ≠ 0, 0 < d p)
    (f : AddMonoidAlgebra R P) :
    adicCompletionEquiv d hd (ofAddMonoidAlgebraRingHom f) = AdicCompletion.of _ _ f := by
  rw [adicCompletionEquiv_apply]
  exact adicCompletionHom_of f

end TotalAddMonoidAlgebra
