/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Composite.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Specialization
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Character

/-!
# The character of a composite is a plethysm

Let `ρ` be a representation of `GL n K`, over a field `K` of characteristic zero, on a space with a
basis `b` indexed by `Fin N`, and let `ψ` be a representation of `GL N K`. Suppose that the torus
characters of `ρ` and `ψ` are the specializations `F(t₁, …, tₙ)` and `G(t₁, …, t_N)` of symmetric
functions `F` and `G`. If `ρ` is spanned by its weight spaces, as every rational representation of
`GL n ℂ` is, then the torus character of the composite `ψ.comp (ρ.matrixHom b)` is the
specialization `G[F](t₁, …, tₙ)` of the plethysm.

The symmetric functions have integer coefficients, and the plethysm is taken for the λ-operations
of `TauCeti.PreLambdaStructure.binomial ℤ`. The basis `b` need not consist of weight vectors, since
a composite does not depend on the basis up to equivalence.

## Main results

* `Representation.character_comp_matrixHom_diagonal_eq_aeval_plethysm`: the character of a
  composite is a plethysm, for a representation spanned by its weight spaces.
* `TauCeti.IsRationalRep.character_comp_matrixHom_diagonal_eq_aeval_plethysm`: the same for a
  rational representation of `GL n ℂ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 2 to Chapter 7, p. 448.
* The result is adapted from `EnumerativeCombinatorics.charLaurent_comp_eq_plethysm` in
  `EnumerativeCombinatorics/GLRepresentation/CompositionPlethysm.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0, by Colin Defant). There `ρ` and `ψ` are
  polynomial representations over `ℂ` and the symmetric functions have rational coefficients.
-/

public section

open MvPolynomial TauCeti SymmetricFunction PreLambdaStructure
open Matrix (GeneralLinearGroup)
open scoped MatrixGroups

/-- **The character of a composite is a plethysm**: if the torus characters of `ρ` and `ψ` are
specializations of the symmetric functions `F` and `G`, and `ρ` is spanned by its weight spaces,
then the torus character of the composite of `ψ` with the matrix form of `ρ` is the specialization
of the plethysm `G[F]`. -/
theorem Representation.character_comp_matrixHom_diagonal_eq_aeval_plethysm {K : Type*} [Field K]
    [CharZero K] {n N : ℕ} {W U : Type*} [AddCommGroup W] [Module K W] [AddCommGroup U]
    [Module K U] {ρ : Representation K (GL (Fin n) K) W}
    (hρ : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤) (b : Module.Basis (Fin N) K W)
    {ψ : Representation K (GL (Fin N) K) U} {F G : SymmetricFunction ℤ}
    (hF : ∀ t : Fin n → Kˣ, ρ.character (GeneralLinearGroup.diagonal t) =
      aeval (fun i ↦ (t i : K)) (specialization ℤ n F : MvPolynomial (Fin n) ℤ))
    (hG : ∀ t : Fin N → Kˣ, ψ.character (GeneralLinearGroup.diagonal t) =
      aeval (fun i ↦ (t i : K)) (specialization ℤ N G : MvPolynomial (Fin N) ℤ))
    (t : Fin n → Kˣ) :
    character (ψ.comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      aeval (fun i ↦ (t i : K))
        (specialization ℤ n (plethysm ℤ (symmetricFunction (binomial ℤ)) F G) :
          MvPolynomial (Fin n) ℤ) := by
  have := Module.Finite.of_basis b
  -- the composite is equivalent to the one in a basis of weight vectors
  obtain rfl : N = Module.finrank K W := by simp [Module.finrank_eq_card_basis b]
  obtain ⟨b', a, hb'⟩ := ρ.exists_basis_forall_mem_weightSpace hρ
  rw [char_iso ((Equiv.refl ρ).compMatrixHom b b' ψ), character_comp_matrixHom_diagonal hb', hG]
  -- and `F(t₁, …, tₙ)` is the sum of the monomials of its weights
  obtain ⟨c, hac, hc⟩ := b'.exists_eq_sum_monomial_of_character_diagonal hb'
    (P := map (Int.castRingHom K) (specialization ℤ n F)) fun t ↦ by
      rw [hF, eval_map, aeval_def, algebraMap_int_eq]
  have hFc : (specialization ℤ n F : MvPolynomial (Fin n) ℤ) = ∑ j, monomial (c j) 1 :=
    map_injective _ (RingHom.injective_int (Int.castRingHom K)) (by simp [hc])
  rw [specialization_plethysm_of_specialization_eq_sum_monomial isLine_binomial_one hFc,
    comp_aeval_apply]
  congr 2
  funext j
  simp [aeval_monomial, Finsupp.prod_fintype, hac]

/-- **The character of a composite with a rational representation is a plethysm**: if the torus
characters of a rational representation `ρ` of `GL n ℂ` and of a representation `ψ` of `GL N ℂ` are
specializations of the symmetric functions `F` and `G`, then the torus character of the composite
of `ψ` with the matrix form of `ρ` is the specialization of the plethysm `G[F]`. -/
theorem TauCeti.IsRationalRep.character_comp_matrixHom_diagonal_eq_aeval_plethysm {n N : ℕ}
    {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ (GL (Fin n) ℂ) W} (hρ : IsRationalRep ρ) (b : Module.Basis (Fin N) ℂ W)
    {ψ : Representation ℂ (GL (Fin N) ℂ) U} {F G : SymmetricFunction ℤ}
    (hF : ∀ t : Fin n → ℂˣ, ρ.character (GeneralLinearGroup.diagonal t) =
      aeval (fun i ↦ (t i : ℂ)) (specialization ℤ n F : MvPolynomial (Fin n) ℤ))
    (hG : ∀ t : Fin N → ℂˣ, ψ.character (GeneralLinearGroup.diagonal t) =
      aeval (fun i ↦ (t i : ℂ)) (specialization ℤ N G : MvPolynomial (Fin N) ℤ))
    (t : Fin n → ℂˣ) :
    Representation.character (ψ.comp (ρ.matrixHom b)) (GeneralLinearGroup.diagonal t) =
      aeval (fun i ↦ (t i : ℂ))
        (specialization ℤ n (plethysm ℤ (symmetricFunction (binomial ℤ)) F G) :
          MvPolynomial (Fin n) ℤ) :=
  Representation.character_comp_matrixHom_diagonal_eq_aeval_plethysm hρ.iSup_weightSpace_eq_top b
    hF hG t
