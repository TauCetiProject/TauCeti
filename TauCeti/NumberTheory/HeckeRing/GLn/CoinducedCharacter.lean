/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.LowerTriCosets
public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion

/-!
# The `GL₂` Hecke eigenvalue of a representation induced from the upper triangular subgroup

Let `U` be the image of `GL₂(R)` in `GL₂(K)`, and `σ` a representation of the upper triangular
subgroup of `GL₂(K)` on its coefficient ring which is trivial on its intersection with `U`, where
every element of `GL₂(K)` is a product of an upper triangular element and an element of `U`. We
compute the character of the Hecke operator of `U diag(π, 1) U` on the spherical line of the
coinduced representation: it is `q σ(diag(π, 1)) + σ(diag(1, π))`, where `q` is the number of
residues modulo `ϖ`.

## Main results

* `TauCeti.isCosetSystem_diagGL_upperTriangular`: upper triangular representatives of the left
  cosets in `U diag(π, 1) U`.
* `TauCeti.coindHeckeCharacter_indicatorDoubleCoset_diagGL`: the formula above.
* `TauCeti.coindHeckeCharacter_indicatorDoubleCoset_diagGL_of_eq_sq`: with `q = s²` and the two
  values normalized by `s⁻¹` and `s`, the eigenvalue is `s (t₁ + t₂)`.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.2.
-/

public section

open Matrix
open scoped Pointwise
open Subgroup.HeckeFunctionAlgebra

namespace TauCeti

variable {R K A : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  [CommSemiring A] {ϖ : R} {π : Kˣ} {ι : Type*} {α : ι → R}
  (σ : Representation A (upperTriangularGroup (Fin 2) K) A)
  (hBK : ∀ g : GL (Fin 2) K, ∃ b ∈ upperTriangularGroup (Fin 2) K,
    ∃ k ∈ HeckeRing.GLn.integralGL R K (Fin 2), g = b * k)
  (hσ : ∀ b : upperTriangularGroup (Fin 2) K,
    (b : GL (Fin 2) K) ∈ HeckeRing.GLn.integralGL R K (Fin 2) → σ b = 1)

/-- **An upper triangular coset system of `U diag(π, 1) U`.** If the `α i` enumerate the residues
modulo `ϖ`, then `diag(1, π)` and the products of the upper transvections by `α i` with
`diag(π, 1)` represent the left cosets of `U` in this double coset. -/
theorem isCosetSystem_diagGL_upperTriangular [(Ideal.span {ϖ}).IsMaximal]
    (hπ : algebraMap R K ϖ = π)
    (hα : Function.Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i)) :
    (HeckeRing.GLn.integralGL R K (Fin 2)).IsCosetSystem (HeckeRing.GLn.integralGL R K (Fin 2))
      (GeneralLinearGroup.diagonal ![π, 1]) fun o : Option ι ↦
        o.elim (GeneralLinearGroup.diagonal ![1, π]) fun i ↦
          transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K (α i)) *
            GeneralLinearGroup.diagonal ![π, 1] := by
  set U := HeckeRing.GLn.integralGL R K (Fin 2)
  set w := permutationGL (k := K) (Equiv.swap (1 : Fin 2) 0)
  have hwU : w ∈ U := MonoidHom.mem_range.mpr ⟨permutationGL _, map_permutationGL _ _⟩
  have hconj (a b : Kˣ) :
      w * GeneralLinearGroup.diagonal ![a, b] * w = GeneralLinearGroup.diagonal ![b, a] := by
    have h := permutationGL_mul_diagGL_mul_inv (Equiv.swap (1 : Fin 2) 0) ![a, b]
    rw [permutationGL_swap_inv] at h
    refine h.trans (congrArg _ (funext fun i ↦ ?_))
    fin_cases i <;> simp
  -- conjugate the lower triangular coset system by the swap
  have h := ((isCosetSystem_diagGL (α := α) hπ hα).mul_left_of_mem hwU).mul_right (k := fun _ ↦ w)
    fun _ ↦ hwU
  convert h using 2 with o
  cases o with
  | none => exact (hconj π 1).symm
  | some i =>
    rw [Option.elim_some, Option.elim_some, map_transvectionUnit, ← hconj 1 π,
      ← permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap one_ne_zero]
    simp only [w, mul_assoc]
    rw [← mul_assoc (permutationGL _) (permutationGL _), permutationGL_swap_mul_self, one_mul]

/-- The Hecke operator of `U diag(π, 1) U` acts on the spherical line of the coinduction of `σ`
by `q σ(diag(π, 1)) + σ(diag(1, π))`, where the `α i` enumerate the `q` residues modulo `ϖ`. -/
theorem coindHeckeCharacter_indicatorDoubleCoset_diagGL [Fintype ι] [(Ideal.span {ϖ}).IsMaximal]
    (hπ : algebraMap R K ϖ = π)
    (hα : Function.Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i))
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal ![π, 1]) •
      HeckeRing.GLn.integralGL R K (Fin 2)).IsFiniteRelIndex
        (HeckeRing.GLn.integralGL R K (Fin 2))] :
    σ.coindHeckeCharacter hBK hσ (indicatorDoubleCoset (HeckeRing.GLn.integralGL R K (Fin 2)) A
        (GeneralLinearGroup.diagonal ![π, 1])) =
      Fintype.card ι * σ ⟨_, diagGL_mem_upperTriangularGroup ![π, 1]⟩ 1 +
        σ ⟨_, diagGL_mem_upperTriangularGroup ![1, π]⟩ 1 := by
  set U := HeckeRing.GLn.integralGL R K (Fin 2)
  rw [σ.coindHeckeCharacter_indicatorDoubleCoset hBK hσ
    (isCosetSystem_diagGL_upperTriangular hπ hα), Fintype.sum_option, add_comm]
  have hf (b : upperTriangularGroup (Fin 2) K) :
      ((σ.coindSphericalEquiv hBK hσ).symm 1).val.val b = σ b 1 := by
    simpa using σ.coindSphericalEquiv_symm_apply_mul hBK hσ 1 b U.one_mem
  congr 1
  · have hval (i : ι) :
        ((σ.coindSphericalEquiv hBK hσ).symm 1).val.val
            (transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (algebraMap R K (α i)) *
              GeneralLinearGroup.diagonal ![π, 1]) =
          σ ⟨_, diagGL_mem_upperTriangularGroup ![π, 1]⟩ 1 := by
      let u : upperTriangularGroup (Fin 2) K :=
        ⟨_, transvectionUnit_mem_upperTriangularGroup zero_lt_one (algebraMap R K (α i))⟩
      have hu : σ u = 1 := hσ u <| MonoidHom.mem_range.mpr
        ⟨transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) (α i), map_transvectionUnit _ _ _⟩
      refine (hf (u * ⟨_, diagGL_mem_upperTriangularGroup ![π, 1]⟩)).trans ?_
      rw [map_mul, hu, one_mul]
    simp only [Option.elim_some, hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [Option.elim_none, hf ⟨_, diagGL_mem_upperTriangularGroup ![1, π]⟩]

/-- **The unramified eigenvalue with half-modulus normalization.** If there are `q = s²` residues,
`σ(diag(π, 1)) = s⁻¹ t₁` and `σ(diag(1, π)) = s t₂`, then the eigenvalue is `s (t₁ + t₂)`. -/
theorem coindHeckeCharacter_indicatorDoubleCoset_diagGL_of_eq_sq [Fintype ι]
    [(Ideal.span {ϖ}).IsMaximal]
    (hπ : algebraMap R K ϖ = π)
    (hα : Function.Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i))
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal ![π, 1]) •
      HeckeRing.GLn.integralGL R K (Fin 2)).IsFiniteRelIndex
        (HeckeRing.GLn.integralGL R K (Fin 2))]
    (s : Aˣ) (t₁ t₂ : A) (hq : (Fintype.card ι : A) = (s : A) ^ 2)
    (h₁ : σ ⟨_, diagGL_mem_upperTriangularGroup ![π, 1]⟩ 1 = (↑s⁻¹ : A) * t₁)
    (h₂ : σ ⟨_, diagGL_mem_upperTriangularGroup ![1, π]⟩ 1 = s * t₂) :
    σ.coindHeckeCharacter hBK hσ (indicatorDoubleCoset (HeckeRing.GLn.integralGL R K (Fin 2)) A
        (GeneralLinearGroup.diagonal ![π, 1])) = s * (t₁ + t₂) := by
  rw [coindHeckeCharacter_indicatorDoubleCoset_diagGL σ hBK hσ hπ hα, h₁, h₂, hq, sq,
    mul_assoc, Units.mul_inv_cancel_left, mul_add]

end TauCeti
