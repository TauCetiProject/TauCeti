/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.Generators

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.QuantumGroups.HalfAlgebra.WordPairing

/-!
# Word Gram matrices of Lusztig's half algebra

The words of a fixed multidegree give a finite Gram matrix for Lusztig's form. Its rank
equals the rank of the span of the images of those words in the half algebra.
The skew deletion formula `freeRemove_prod_ofFn` gives orthogonality in different degrees.
Together with `halfPairing_nondegenerate`, this lets the words detect vectors in their own degree.

The permutation formula `freePairing_prod_ofFn_prod_ofFn` makes the Gram matrix commute
with coefficient maps. The criterion `Matrix.rank_le_iff_forall_det_submatrix_eq_zero` then
bounds the dimension after specialization by the dimension for a field-valued coefficient map
whose kernel is contained in the kernel of the specialization.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

noncomputable section

open FreeAlgebra
open TauCeti.GradedAlgebra (MultidegreeWords)

namespace TauCeti

variable {I : Type*}

variable {R : Type*} [CommSemiring R] [DecidableEq I]

/-- The Gram matrix of the free half pairing on the words of multidegree `ν`. -/
def halfWordGram (χ : I → I → R) (ν : I →₀ ℕ) :
    Matrix (MultidegreeWords ν) (MultidegreeWords ν) R :=
  LinearMap.BilinForm.toMatrixAux (fun w => (w.val.map (ι R)).prod) (freePairing χ)

/-- Entries of the word Gram matrix are values of Lusztig's free half pairing. -/
@[simp]
theorem halfWordGram_apply (χ : I → I → R) (ν : I →₀ ℕ) (u v : MultidegreeWords ν) :
    halfWordGram χ ν u v = freePairing χ (u.val.map (ι R)).prod (v.val.map (ι R)).prod :=
  LinearMap.BilinForm.toMatrixAux_apply _ _ _ _

/-- Applying a coefficient homomorphism to a word Gram matrix specializes the braiding
coefficients entrywise. -/
@[simp]
theorem map_halfWordGram {S : Type*} [CommSemiring S] (χ : I → I → R) (ν : I →₀ ℕ)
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

section WordSpan

variable {K : Type*} [CommRing K]
variable (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i) (ν : I →₀ ℕ)

local notation "degreeWordSpan" =>
  GradedAlgebra.wordSpan K (halfGenerator χ hχ) (fun i => Finsupp.single i 1)

private theorem halfPairing_eq_zero_of_word_tests {x : Half χ hχ} (hx : x ∈ degreeWordSpan ν)
    (h : ∀ w : MultidegreeWords ν, halfPairing χ hχ x (w.val.map (halfGenerator χ hχ)).prod = 0) :
    x = 0 := by
  apply (halfPairing_nondegenerate χ hχ).1
  let p := LinearMap.ker (halfPairing χ hχ x)
  suffices ⊤ ≤ p from fun y => LinearMap.mem_ker.mp (this (Submodule.mem_top : y ∈ ⊤))
  -- Every word has a multidegree and the words span the half algebra.
  rw [← Algebra.top_toSubmodule, ← adjoin_range_halfGenerator χ hχ,
    ← GradedAlgebra.iSup_wordSpan (deg := fun i => Finsupp.single i (1 : ℕ))]
  refine iSup_le fun μ => (GradedAlgebra.wordSpan_le_iff μ p).2 fun w hw => ?_
  apply LinearMap.mem_ker.mpr
  by_cases he : μ = ν
  · exact h ⟨w, hw.trans he⟩
  · refine GradedAlgebra.wordSpan_induction hx ?_ ?_ ?_ ?_
    · intro u hu
      rw [halfPairing_list_prod_map_halfGenerator]
      exact freePairing_list_prod_map_ι_eq_zero_of_multidegree_ne χ
        (fun hdeg => he (hw.symm.trans (hdeg.symm.trans hu)))
    · simp
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro c a _ ha
      simp [ha]

/-- The rank of the word Gram matrix equals the module rank of the span of the corresponding word
images in the half algebra. -/
theorem rank_halfWordGram :
    (halfWordGram χ ν).rank = Module.finrank K (degreeWordSpan ν) := by
  let e (w : MultidegreeWords ν) := (w.val.map (halfGenerator χ hχ)).prod
  have he : degreeWordSpan ν = Submodule.span K (Set.range e) := by
    rw [GradedAlgebra.wordSpan_def]
    exact congrArg (Submodule.span K)
      (Set.image_eq_range (fun w : List I => (w.map (halfGenerator χ hχ)).prod)
        {w | (w.map fun i => Finsupp.single i 1).sum = ν})
  let evaluate : Half χ hχ →ₗ[K] (MultidegreeWords ν → K) :=
    LinearMap.pi fun w => halfPairing χ hχ (e w)
  -- The word evaluations in this degree determine a vector of the span.
  have heval : Function.Injective (evaluate.domRestrict (degreeWordSpan ν)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    apply halfPairing_eq_zero_of_word_tests χ hχ ν x.property
    intro w
    have hw := congrFun (LinearMap.mem_ker.mp hx) w
    simp only [evaluate, LinearMap.domRestrict_apply, LinearMap.pi_apply, Pi.zero_apply] at hw
    rw [(isSymm_halfPairing χ hχ).eq]
    exact hw
  have hcol : (halfWordGram χ ν).col = evaluate ∘ e := by
    funext w u
    simp only [Matrix.col, Matrix.transpose_apply, halfWordGram_apply, Function.comp_apply,
      evaluate, e, LinearMap.pi_apply, halfPairing_list_prod_map_halfGenerator]
  rw [← Matrix.finrank_span_range_col, hcol,
    Set.range_comp, ← Submodule.map_span, ← he, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj heval

end WordSpan

section Specialization

variable {K L A : Type*} [Field K] [Field L] [CommRing A]

/-- The dimension of a word span in Lusztig's half after coefficient specialization is at most
its dimension for a coefficient map whose kernel is contained in the specialization's kernel. -/
theorem finrank_half_wordSpan_le_of_specialization (χ : I → I → A) (hχ : ∀ i j, χ i j = χ j i)
    (f : A →+* K) (g : A →+* L) (hker : RingHom.ker g ≤ RingHom.ker f) (ν : I →₀ ℕ) :
    Module.finrank K (GradedAlgebra.wordSpan K
      (halfGenerator (fun i j => f (χ i j)) (fun i j => congrArg f (hχ i j)))
      (fun i => Finsupp.single i 1) ν) ≤
    Module.finrank L (GradedAlgebra.wordSpan L
      (halfGenerator (fun i j => g (χ i j)) (fun i j => congrArg g (hχ i j)))
      (fun i => Finsupp.single i 1) ν) := by
  rw [← rank_halfWordGram, ← rank_halfWordGram, ← map_halfWordGram, ← map_halfWordGram]
  exact (halfWordGram χ ν).rank_map_le_rank_map_of_ker_le f g hker

end Specialization

end TauCeti
