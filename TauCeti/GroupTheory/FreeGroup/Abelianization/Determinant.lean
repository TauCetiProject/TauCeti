/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Abelianization.Representation
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem

/-!
# The determinant of the abelianization representation

Composing the abelianization representation `B : Aut(F_ι) →* GL_ι(ℤ)` with the determinant gives
a homomorphism `Aut(F_ι) →* ℤˣ`. On the elementary Nielsen automorphisms it takes the value
`sign σ` on the permutation `g_i ↦ g_{σ i}` of the basis, `-1` on the inversion of a single basis
element and `1` on the transvections `g_a ↦ g_a g_b`. By Nielsen's theorem these values determine
it, so `det ∘ B` is the only homomorphism `Aut(F_ι) →* ℤˣ` taking them
(`TauCeti.FreeGroup.eq_det_comp_autToGL_iff`).

Consequently, whenever an automorphism `γ` is written as a product of elementary Nielsen
automorphisms and their inverses, the product of the signs of the permutations used and of `-1`
for each inversion used is `det B(γ)`, whatever the factorization. For example, in rank two the
automorphism `g₀ ↦ g₁`, `g₁ ↦ g₀ g₁` has the matrix with columns `e₁` and `e₀ + e₁`, of
determinant `-1` (`TauCeti.FreeGroup.det_autToGL_eq_neg_one_of_apply_of`). So in every factorization
of it into elementary Nielsen automorphisms and their inverses, the number of inversions plus the
number of odd permutations used is odd. One such factorization is
`nielsenMul 0 1 _ 1 * permAut (Equiv.swap 0 1)`, with a single transposition.

## Main results

* `TauCeti.FreeGroup.eq_det_comp_autToGL_iff`: `det ∘ B` is the unique homomorphism
  `Aut(F_ι) →* ℤˣ` that is the sign on permutations of the basis, `-1` on inversions of a basis
  element and `1` on transvections.
* `TauCeti.FreeGroup.autMatrix_eq_of_apply_of`,
  `TauCeti.FreeGroup.det_autToGL_eq_neg_one_of_apply_of`: the matrix and the determinant of the
  rank-two automorphism `g₀ ↦ g₁`, `g₁ ↦ g₀ g₁`.

## References

* J. Nielsen, *Die Isomorphismengruppe der freien Gruppen*, Math. Ann. 91 (1924), 169–209.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer (1977), Chapter I,
  Proposition 4.1.
-/

public section

namespace TauCeti.FreeGroup

open _root_.FreeGroup Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **The sign of a Nielsen factorization.** `det ∘ B` is the only homomorphism
`Aut(F_ι) →* ℤˣ` sending each permutation automorphism `permAut σ` to `sign σ`, each inversion
`invertAut a` of a basis element to `-1` and each transvection `g_a ↦ g_a g_b` to `1`. -/
theorem eq_det_comp_autToGL_iff {χ : MulAut (FreeGroup ι) →* ℤˣ} :
    χ = GeneralLinearGroup.det.comp autToGL ↔
      (∀ σ, χ (permAut σ) = Equiv.Perm.sign σ) ∧ (∀ a, χ (invertAut a) = -1) ∧
        ∀ (a b : ι) (hab : a ≠ b), χ (nielsenMul a b hab 1) = 1 := by
  refine ⟨?_, fun ⟨hperm, hinv, hmul⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨det_autToGL_permAut, det_autToGL_invertAut, by simp⟩
  · exact monoidHom_ext_elementaryNielsen (by simpa using hperm)
      (fun a ↦ by rw [hinv, MonoidHom.comp_apply, det_autToGL_invertAut]) (by simpa using hmul)

/-- In rank two, an automorphism `γ` with `γ g₀ = g₁` and `γ g₁ = g₀ g₁` has the matrix with
columns `e₁` and `e₀ + e₁`. -/
theorem autMatrix_eq_of_apply_of {γ : MulAut (FreeGroup (Fin 2))} (h₀ : γ (of 0) = of 1)
    (h₁ : γ (of 1) = of 0 * of 1) : autMatrix γ = !![0, 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁, expSum_of]

/-- In rank two, an automorphism `γ` with `γ g₀ = g₁` and `γ g₁ = g₀ g₁` has determinant `-1`. -/
theorem det_autToGL_eq_neg_one_of_apply_of {γ : MulAut (FreeGroup (Fin 2))}
    (h₀ : γ (of 0) = of 1) (h₁ : γ (of 1) = of 0 * of 1) :
    GeneralLinearGroup.det (autToGL γ) = -1 := by
  ext
  simp [GeneralLinearGroup.val_det_apply, autMatrix_eq_of_apply_of h₀ h₁, det_fin_two]

end TauCeti.FreeGroup
