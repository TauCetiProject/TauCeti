/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.LowerTriCosets
public import TauCeti.RepresentationTheory.HeckeAlgebra.CoinducedCharacter
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Function.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection

/-!
# The `GL₂` Hecke eigenvalue of a representation coinduced from the upper triangular subgroup

Let `R` be a commutative ring embedded in a commutative ring `K`, let `ϖ ∈ R` generate a maximal
ideal with finite residue ring `R ⧸ ϖ` of `q` elements, and let the image `π` of `ϖ` in `K` be a
unit. Let `U` be the image of `GL₂(R)` in `GL₂(K)`, and `σ` a representation of the upper
triangular subgroup of `GL₂(K)` on its coefficient ring which is trivial on its intersection with
`U`, where every element of `GL₂(K)` is a product of an upper triangular element and an element of
`U`. We compute the character of the Hecke operator of `U diag(π, 1) U` on the spherical line of
the coinduced representation: it is `q σ(diag(π, 1)) + σ(diag(1, π))`.

## Main results

* `Representation.coindHeckeCharacter_indicatorDoubleCoset_diagGL`: the formula above.
* `Representation.coindHeckeCharacter_indicatorDoubleCoset_diagGL_of_eq_sq`: with `q = s²` and the
  two values normalized by `s⁻¹` and `s`, the eigenvalue is `s (t₁ + t₂)`.
* `HeckeRing.GLn.relIndex_diagGL_two`: the double coset has `q + 1` left cosets of `U`.
* `Representation.sphericalFunction_coindHeckeCharacter_diagGL_of_eq_sq`: the value at `diag(π, 1)`
  of the spherical function of the coinduced representation is `s (t₁ + t₂) / (q + 1)`.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.2.
-/

public section

open Matrix
open scoped Pointwise
open Subgroup.HeckeFunctionAlgebra

/-- The double coset `U diag(π, 1) U` in `GL₂(K)`, for `U` the image of `GL₂(R)`, is the union of
`q + 1` left cosets of `U`, if `ϖ R` is a maximal ideal, `π` is the image of `ϖ` in `K` and `R ⧸ ϖ`
is finite with `q` elements. -/
theorem HeckeRing.GLn.relIndex_diagGL_two {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    [FaithfulSMul R K] {ϖ : R} {π : Kˣ} [(Ideal.span {ϖ}).IsMaximal] [Finite (R ⧸ Ideal.span {ϖ})]
    (hπ : algebraMap R K ϖ = π) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![π, 1]) •
      integralGL R K (Fin 2)).relIndex (integralGL R K (Fin 2)) =
        Nat.card (R ⧸ Ideal.span {ϖ}) + 1 := by
  have hα : Function.Bijective fun q : R ⧸ Ideal.span {ϖ} ↦
      Ideal.Quotient.mk (Ideal.span {ϖ}) q.out := by
    simpa only [Ideal.Quotient.mk_out, Function.id_def] using Function.bijective_id
  rw [← (TauCeti.isCosetSystem_diagGL_upperTriangular hπ hα).natCard_eq_relIndex,
    Finite.card_option]

namespace Representation

open TauCeti

variable {R K A : Type*} [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K]
  [CommSemiring A] {ϖ : R} {π : Kˣ}
  (σ : Representation A (upperTriangularGroup (Fin 2) K) A)
  (hBK : ∀ g : GL (Fin 2) K, ∃ b ∈ upperTriangularGroup (Fin 2) K,
    ∃ k ∈ HeckeRing.GLn.integralGL R K (Fin 2), g = b * k)
  (hσ : ∀ b : upperTriangularGroup (Fin 2) K,
    (b : GL (Fin 2) K) ∈ HeckeRing.GLn.integralGL R K (Fin 2) → σ b = 1)

/-- The Hecke operator of `U diag(π, 1) U` acts on the spherical line of the coinduction of `σ`
by `q σ(diag(π, 1)) + σ(diag(1, π))`, if `ϖ R` is a maximal ideal, `π` is the image of `ϖ` in `K`,
and `R ⧸ ϖ` has `q` elements. It is finite, because the double coset has finitely many left cosets
of `U`. -/
theorem coindHeckeCharacter_indicatorDoubleCoset_diagGL [(Ideal.span {ϖ}).IsMaximal]
    (hπ : algebraMap R K ϖ = π)
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal ![π, 1]) •
      HeckeRing.GLn.integralGL R K (Fin 2)).IsFiniteRelIndex
        (HeckeRing.GLn.integralGL R K (Fin 2))] :
    σ.coindHeckeCharacter hBK hσ (indicatorDoubleCoset (HeckeRing.GLn.integralGL R K (Fin 2)) A
        (GeneralLinearGroup.diagonal ![π, 1])) =
      Nat.card (R ⧸ Ideal.span {ϖ}) * σ ⟨_, diagGL_mem_upperTriangularGroup ![π, 1]⟩ 1 +
        σ ⟨_, diagGL_mem_upperTriangularGroup ![1, π]⟩ 1 := by
  set U := HeckeRing.GLn.integralGL R K (Fin 2)
  let α : R ⧸ Ideal.span {ϖ} → R := Quotient.out
  have hα : Function.Bijective fun i ↦ Ideal.Quotient.mk (Ideal.span {ϖ}) (α i) := by
    simpa only [α, Ideal.Quotient.mk_out, Function.id_def] using Function.bijective_id
  have hsys := isCosetSystem_diagGL_upperTriangular (K := K) hπ hα
  have : Finite (Option (R ⧸ Ideal.span {ϖ})) := hsys.finite_of_isFiniteRelIndex
  have : Finite (R ⧸ Ideal.span {ϖ}) := Finite.of_injective _ (Option.some_injective _)
  have := Fintype.ofFinite (R ⧸ Ideal.span {ϖ})
  rw [σ.coindHeckeCharacter_indicatorDoubleCoset hBK hσ hsys, Fintype.sum_option, add_comm]
  have hf (b : upperTriangularGroup (Fin 2) K) :
      ((σ.coindSphericalEquiv hBK hσ).symm 1).val.val b = σ b 1 := by
    simpa using σ.coindSphericalEquiv_symm_apply_mul hBK hσ 1 b U.one_mem
  congr 1
  · have hval (i : R ⧸ Ideal.span {ϖ}) :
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
    simp only [Option.elim_some, hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  · rw [Option.elim_none, hf ⟨_, diagGL_mem_upperTriangularGroup ![1, π]⟩]

/-- **The unramified eigenvalue with half-modulus normalization.** Let `ϖ R` be a maximal ideal, `π`
the image of `ϖ` in `K`, and let `R ⧸ ϖ` have `q` elements. If `q = s²` in `A`,
`σ(diag(π, 1)) = s⁻¹ t₁` and `σ(diag(1, π)) = s t₂`, then the eigenvalue is `s (t₁ + t₂)`. -/
theorem coindHeckeCharacter_indicatorDoubleCoset_diagGL_of_eq_sq
    [(Ideal.span {ϖ}).IsMaximal]
    (hπ : algebraMap R K ϖ = π)
    [(ConjAct.toConjAct (GeneralLinearGroup.diagonal ![π, 1]) •
      HeckeRing.GLn.integralGL R K (Fin 2)).IsFiniteRelIndex
        (HeckeRing.GLn.integralGL R K (Fin 2))]
    (s : Aˣ) (t₁ t₂ : A) (hq : (Nat.card (R ⧸ Ideal.span {ϖ}) : A) = (s : A) ^ 2)
    (h₁ : σ ⟨_, diagGL_mem_upperTriangularGroup ![π, 1]⟩ 1 = (↑s⁻¹ : A) * t₁)
    (h₂ : σ ⟨_, diagGL_mem_upperTriangularGroup ![1, π]⟩ 1 = s * t₂) :
    σ.coindHeckeCharacter hBK hσ (indicatorDoubleCoset (HeckeRing.GLn.integralGL R K (Fin 2)) A
        (GeneralLinearGroup.diagonal ![π, 1])) = s * (t₁ + t₂) := by
  rw [coindHeckeCharacter_indicatorDoubleCoset_diagGL σ hBK hσ hπ, h₁, h₂, hq, sq,
    mul_assoc, Units.mul_inv_cancel_left, mul_add]

/-- **The first value of a spherical function of `GL₂`.** Let `ϖ R` be a maximal ideal, `π` the
image of `ϖ` in `K`, and let `R ⧸ ϖ` have `q` elements. If `q = s²` in the field `A`,
`σ(diag(π, 1)) = s⁻¹ t₁` and `σ(diag(1, π)) = s t₂`, then the spherical function of the coinduction
of `σ` has the value `s (t₁ + t₂) / (q + 1)` at `diag(π, 1)`. -/
theorem sphericalFunction_coindHeckeCharacter_diagGL_of_eq_sq {A : Type*} [Semifield A]
    (σ : Representation A (upperTriangularGroup (Fin 2) K) A)
    (hσ : ∀ b : upperTriangularGroup (Fin 2) K,
      (b : GL (Fin 2) K) ∈ HeckeRing.GLn.integralGL R K (Fin 2) → σ b = 1)
    [(Ideal.span {ϖ}).IsMaximal]
    [FiniteStabilizerOrbits (GL (Fin 2) K)
      (GL (Fin 2) K ⧸ HeckeRing.GLn.integralGL R K (Fin 2))]
    (hπ : algebraMap R K ϖ = π) (s : Aˣ) (t₁ t₂ : A)
    (hq : (Nat.card (R ⧸ Ideal.span {ϖ}) : A) = (s : A) ^ 2)
    (h₁ : σ ⟨_, diagGL_mem_upperTriangularGroup ![π, 1]⟩ 1 = (↑s⁻¹ : A) * t₁)
    (h₂ : σ ⟨_, diagGL_mem_upperTriangularGroup ![1, π]⟩ 1 = s * t₂) :
    Subgroup.HeckeFunctionAlgebra.sphericalFunction (σ.coindHeckeCharacter hBK hσ)
        (GeneralLinearGroup.diagonal ![π, 1]) =
      s * (t₁ + t₂) / (Nat.card (R ⧸ Ideal.span {ϖ}) + 1) := by
  have hα : Function.Bijective fun q : R ⧸ Ideal.span {ϖ} ↦
      Ideal.Quotient.mk (Ideal.span {ϖ}) q.out := by
    simpa only [Ideal.Quotient.mk_out, Function.id_def] using Function.bijective_id
  have : Finite (Option (R ⧸ Ideal.span {ϖ})) :=
    (isCosetSystem_diagGL_upperTriangular (K := K) hπ hα).finite_of_isFiniteRelIndex
  have : Finite (R ⧸ Ideal.span {ϖ}) := Finite.of_injective _ (Option.some_injective _)
  rw [Subgroup.HeckeFunctionAlgebra.sphericalFunction_apply,
    coindHeckeCharacter_indicatorDoubleCoset_diagGL_of_eq_sq σ hBK hσ hπ s t₁ t₂ hq h₁ h₂,
    HeckeRing.GLn.relIndex_diagGL_two hπ, div_eq_inv_mul]
  push_cast
  rfl

end Representation
