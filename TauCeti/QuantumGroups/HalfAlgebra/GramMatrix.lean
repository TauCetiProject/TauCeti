/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
public import TauCeti.RingTheory.GradedAlgebra.Generators

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.QuantumGroups.HalfAlgebra.WordPairing

/-!
# Word Gram matrices of Lusztig's half algebra

The words of a fixed multidegree give a finite Gram matrix for Lusztig's form. Over a
field, the rank of this matrix is the dimension of the span of the images of those words
in the half algebra. A coefficient specialization can only decrease this dimension, by
the criterion for rank in terms of minors. In particular, the dimensions at nonzero
Cartan parameters in arbitrary characteristic are bounded by those over the fraction
field of the integral Laurent polynomial ring.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

noncomputable section

open FreeAlgebra
open scoped LaurentPolynomial

namespace TauCeti

variable {I : Type*}

/-- Words in the simple generators with multidegree `ν`, counting each generator separately. -/
abbrev HalfWords (ν : I →₀ ℕ) :=
  {w : List I // (w.map fun i => Finsupp.single i 1).sum = ν}

instance (ν : I →₀ ℕ) : Finite (HalfWords ν) :=
  (Finsupp.linearIndependent_single_one ℕ I).finite_setOf_sum_map_eq ν

variable {R : Type*} [CommSemiring R] [DecidableEq I]

/-- The Gram matrix of the free half pairing on the words of multidegree `ν`. -/
def halfWordGram (χ : I → I → R) (ν : I →₀ ℕ) : Matrix (HalfWords ν) (HalfWords ν) R :=
  Matrix.of fun u v => freePairing χ (u.val.map (ι R)).prod (v.val.map (ι R)).prod

/-- Entries of the word Gram matrix are values of Lusztig's free half pairing. -/
@[simp]
theorem halfWordGram_apply (χ : I → I → R) (ν : I →₀ ℕ) (u v : HalfWords ν) :
    halfWordGram χ ν u v = freePairing χ (u.val.map (ι R)).prod (v.val.map (ι R)).prod :=
  (rfl)

/-- Applying a coefficient homomorphism to a word Gram matrix specializes the braiding
coefficients entrywise. -/
theorem halfWordGram_map {S : Type*} [CommSemiring S] (χ : I → I → R) (ν : I →₀ ℕ)
    (f : R →+* S) :
    (halfWordGram χ ν).map f = halfWordGram (fun i j => f (χ i j)) ν := by
  classical
  ext u v
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  have hlen := (List.length_eq_degree_of_sum_map_single_one hu).trans
    (List.length_eq_degree_of_sum_map_single_one hv).symm
  let a : Fin u.length → I := u.get
  let b : Fin u.length → I := v.get ∘ Fin.cast hlen
  have ha : List.ofFn a = u := List.ofFn_get _
  have hb : List.ofFn b = v := by
    rw [List.ofFn_congr hlen]
    simp [b]
  simp only [Matrix.map_apply, halfWordGram_apply]
  rw [← ha, ← hb]
  simp only [List.map_ofFn, Function.comp_def, freePairing_prod_ofFn_prod_ofFn, map_sum, map_prod]

private theorem word_degree_eq_of_freePairing_ne_zero (χ : I → I → R) {u v : List I}
    (h : freePairing χ (u.map (ι R)).prod (v.map (ι R)).prod ≠ 0) :
    (u.map fun i => Finsupp.single i (1 : ℕ)).sum =
      (v.map fun i => Finsupp.single i (1 : ℕ)).sum := by
  -- A nonzero summand after a skew derivative supplies a matching letter to remove.
  have aux {m n : ℕ} {a : Fin m → I} {b : Fin n → I}
      (hab : freePairing χ (List.ofFn fun i => ι R (a i)).prod
        (List.ofFn fun i => ι R (b i)).prod ≠ 0) :
      (∑ i, Finsupp.single (a i) (1 : ℕ)) = ∑ i, Finsupp.single (b i) (1 : ℕ) := by
    classical
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => simp
      | succ n =>
        exact (hab (by rw [List.ofFn_succ]; simp)).elim
    | succ m ih =>
      cases n with
      | zero =>
        exact (hab (by rw [List.ofFn_succ]; simp)).elim
      | succ n =>
        rw [List.ofFn_succ, List.prod_cons, freePairing_ι_mul_left, freeRemove_prod_ofFn,
          map_sum] at hab
        obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
        rw [map_smul] at hp
        have hpu : a 0 = b p := by
          by_contra hne
          simp [hne] at hp
        have htail : freePairing χ (List.ofFn fun i => ι R (a i.succ)).prod
            (List.ofFn fun a => ι R (p.removeNth b a)).prod ≠ 0 := by
          intro hz
          exact hp (by rw [hz, smul_zero])
        rw [Fin.sum_univ_succ, p.sum_univ_succAbove, hpu]
        exact congrArg (_ + ·) (ih htail)
  rw [← List.ofFn_get u, ← List.ofFn_get v] at h ⊢
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn] at h ⊢
  exact aux h

private theorem halfPairing_list_prod {K : Type*} [CommRing K]
    (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i) (u v : List I) :
    halfPairing χ hχ (u.map (halfGenerator χ hχ)).prod (v.map (halfGenerator χ hχ)).prod =
      freePairing χ (u.map (ι K)).prod (v.map (ι K)).prod := by
  have hmk (w : List I) :
      halfMk χ hχ (w.map (ι K)).prod = (w.map (halfGenerator χ hχ)).prod := by
    simp [map_list_prod, List.map_map, Function.comp_def]
  rw [← hmk, ← hmk, halfPairing_halfMk]

section Field

variable {K : Type*} [Field K]
variable (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i) (ν : I →₀ ℕ)

local notation "degreeWordSpan" =>
  GradedAlgebra.wordSpan K (halfGenerator χ hχ) (fun i => Finsupp.single i 1)

private theorem halfPairing_eq_zero_of_word_tests {x : Half χ hχ} (hx : x ∈ degreeWordSpan ν)
    (h : ∀ w : HalfWords ν, halfPairing χ hχ x (w.val.map (halfGenerator χ hχ)).prod = 0) :
    x = 0 := by
  apply (halfPairing_nondegenerate χ hχ).1
  let p := LinearMap.ker (halfPairing χ hχ x)
  suffices ⊤ ≤ p from fun y => LinearMap.mem_ker.mp (this (Submodule.mem_top : y ∈ ⊤))
  have hgen : Algebra.adjoin K (Set.range (halfGenerator χ hχ)) = ⊤ := by
    rw [← (halfMk χ hχ).range_eq_top.mpr (halfMk_surjective χ hχ)]
    rw [← Algebra.map_top, ← FreeAlgebra.adjoin_range_ι K I, AlgHom.map_adjoin, ← Set.range_comp]
    simp [Function.comp_def]
  -- Every word has a multidegree and the words span the half algebra.
  rw [← Algebra.top_toSubmodule, ← hgen,
    ← GradedAlgebra.iSup_wordSpan (deg := fun i => Finsupp.single i (1 : ℕ))]
  refine iSup_le fun μ => (GradedAlgebra.wordSpan_le_iff μ p).2 fun w hw => ?_
  apply LinearMap.mem_ker.mpr
  by_cases he : μ = ν
  · exact h ⟨w, hw.trans he⟩
  · refine GradedAlgebra.wordSpan_induction hx ?_ ?_ ?_ ?_
    · intro u hu
      rw [halfPairing_list_prod]
      by_contra hne
      exact he (hw.symm.trans ((word_degree_eq_of_freePairing_ne_zero χ hne).symm.trans hu))
    · simp
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro c a _ ha
      simp [ha]

/-- The rank of the word Gram matrix equals the dimension of the span of the corresponding word
images in the half algebra. -/
theorem rank_halfWordGram :
    (halfWordGram χ ν).rank = Module.finrank K (degreeWordSpan ν) := by
  let e (w : HalfWords ν) := (w.val.map (halfGenerator χ hχ)).prod
  have he : degreeWordSpan ν = Submodule.span K (Set.range e) := by
    rw [GradedAlgebra.wordSpan_def]
    congr 1
    ext x
    exact ⟨fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩, fun ⟨w, h⟩ => ⟨w.val, w.property, h⟩⟩
  let evaluate : Half χ hχ →ₗ[K] (HalfWords ν → K) :=
    LinearMap.pi fun w => (halfPairing χ hχ).flip (e w)
  -- The word evaluations in this degree determine a vector of the span.
  have heval : Function.Injective (evaluate.domRestrict (degreeWordSpan ν)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    apply halfPairing_eq_zero_of_word_tests χ hχ ν x.property
    intro w
    exact congrFun (LinearMap.mem_ker.mp hx) w
  have hrow : (halfWordGram χ ν).row = evaluate ∘ e := by
    funext w u
    simp only [Matrix.row, halfWordGram_apply, Function.comp_apply, evaluate, e, LinearMap.pi_apply,
      LinearMap.BilinForm.flip_apply, halfPairing_list_prod]
  rw [← Matrix.finrank_span_range_row, hrow,
    Set.range_comp, ← Submodule.map_span, ← he, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj heval

end Field

section Specialization

variable {K L A : Type*} [Field K] [Field L] [CommRing A]

/-- The dimension of a word span in Lusztig's half after coefficient specialization is at most
its dimension at an injective realization of the same braiding coefficients. -/
theorem finrank_half_wordSpan_le_of_specialization (χ : I → I → A) (hχ : ∀ i j, χ i j = χ j i)
    (f : A →+* K) (g : A →+* L) (hg : Function.Injective g) (ν : I →₀ ℕ) :
    Module.finrank K (GradedAlgebra.wordSpan K
      (halfGenerator (fun i j => f (χ i j)) (fun i j => congrArg f (hχ i j)))
      (fun i => Finsupp.single i 1) ν) ≤
    Module.finrank L (GradedAlgebra.wordSpan L
      (halfGenerator (fun i j => g (χ i j)) (fun i j => congrArg g (hχ i j)))
      (fun i => Finsupp.single i 1) ν) := by
  rw [← rank_halfWordGram, ← rank_halfWordGram, ← halfWordGram_map, ← halfWordGram_map]
  apply Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mpr
  intro r c
  have h := Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp le_rfl r c
  rw [← RingHom.map_det_submatrix] at h ⊢
  rw [hg (h.trans g.map_zero.symm), map_zero]

end Specialization

/-- At every nonzero field parameter the multidegree word span in the Cartan half has dimension
at most its dimension at the Laurent indeterminate in any field containing the Laurent ring. -/
theorem CartanDatum.finrank_half_wordSpan_le {X Y K L : Type*}
    [AddCommGroup X] [AddCommGroup Y] [Field K] [Field L]
    [Algebra ℤ[T;T⁻¹] L] [FaithfulSMul ℤ[T;T⁻¹] L]
    (D : CartanDatum I X Y) (q : Kˣ) (ν : I →₀ ℕ) :
    Module.finrank K (GradedAlgebra.wordSpan K
      (halfGenerator (cartanBraiding D (q : K)) (cartanBraiding_symm D (q : K)))
      (fun i => Finsupp.single i 1) ν) ≤
    Module.finrank L (GradedAlgebra.wordSpan L
      (halfGenerator (cartanBraiding D (laurentParameter L))
        (cartanBraiding_symm D (laurentParameter L)))
      (fun i => Finsupp.single i 1) ν) := by
  let χ (i j : I) := (LaurentPolynomial.T ((D.symmetrizer i : ℤ) * D.cartan i j) : ℤ[T;T⁻¹])
  have hχ (i j : I) : χ i j = χ j i := congrArg LaurentPolynomial.T (D.symmetrizer_mul_cartan i j)
  let f := (laurentEval (R := ℤ) q).toRingHom
  let g := algebraMap ℤ[T;T⁻¹] L
  have hf : (fun i j => f (χ i j)) = cartanBraiding D (q : K) := by
    funext i j
    simp [f, χ, laurentEval_T, Units.val_zpow_eq_zpow_val, ← zpow_natCast, zpow_mul]
  have hg : (fun i j => g (χ i j)) = cartanBraiding D (laurentParameter L) := by
    funext i j
    simp [g, χ, ← zpow_natCast, zpow_mul]
  -- The matrix ranks let us rewrite the braiding without transporting quotient types.
  rw [← rank_halfWordGram, ← rank_halfWordGram, ← hf, ← hg, rank_halfWordGram, rank_halfWordGram]
  exact finrank_half_wordSpan_le_of_specialization χ hχ f g
    (FaithfulSMul.algebraMap_injective _ _) ν

end TauCeti
