/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Gram data for the genus of a definite Hermitian lattice

The Gram matrix of a rational basis determines the Hermitian isometry carrying that
basis to another. The integral lattice is then recovered from its generators modulo the
integral span of that basis. The data can be recorded as two matrices: the basis Gram
matrix and the matrix of pairings of the basis with the approximated generators.

The choice of data follows `New.Space.stdClasses_eq_of_gram_eq` in
`New/UpperBound/Size/ClassCount.lean` of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open Matrix IsDedekindDomain.FiniteAdeleRing
open scoped NumberField NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

local notation "O" => integralAdeles (𝓞 E) E
local notation "embed" => GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])
local notation "uembed" => GeneralLinearGroup.map (algebraMap O 𝔸ᶠ[E])
local notation "σ" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (complexConj E))
local notation "σF" => RingEquiv.toRingHom (finiteAdeleConj E)

omit [Fintype n] [DecidableEq n] in
private theorem transpose_map_finiteAdeleConj (X : Matrix n n E) :
    ((X.map (algebraMap E 𝔸ᶠ[E])).map σF)ᵀ = ((X.map σ)ᵀ).map (algebraMap E 𝔸ᶠ[E]) := by
  ext i j : 1
  exact finiteAdeleConj_algebraMap (X j i)

private theorem left_factor_unitary {A B U : GL n E} (hUA : U * A = B)
    (hG : (A.val.map σ)ᵀ * A.val = (B.val.map σ)ᵀ * B.val) :
    (U.val.map σ)ᵀ * U.val = 1 := by
  have h := transpose_map_mul_mul_mul σ 1 U.val A.val
  have h' : (A.val.map σ)ᵀ * ((U.val.map σ)ᵀ * U.val) * A.val =
      (A.val.map σ)ᵀ * 1 * A.val := by
    simpa only [Matrix.mul_one, ← Units.val_mul, hUA, ← hG] using h.symm
  have hA : IsUnit ((A.val.map σ)ᵀ) :=
    (Matrix.isUnit_transpose _).mpr (GeneralLinearGroup.map σ A).isUnit
  exact hA.mul_right_injective (A.isUnit.mul_left_injective h')

private theorem right_factor_unitary {U : GL n E} {g h : GL n 𝔸ᶠ[E]} {V : GL n O}
    (heq : h = embed U * g * uembed V) (hu : (U.val.map σ)ᵀ * U.val = 1)
    (hg : (g.val.map σF)ᵀ * g.val = 1) (hh : (h.val.map σF)ᵀ * h.val = 1) :
    ((uembed V).val.map σF)ᵀ * (uembed V).val = 1 := by
  have huF : ((embed U).val.map σF)ᵀ * (embed U).val = 1 := by
    change ((U.val.map (algebraMap E 𝔸ᶠ[E])).map σF)ᵀ * U.val.map (algebraMap E 𝔸ᶠ[E]) = 1
    rw [transpose_map_finiteAdeleConj, ← Matrix.map_mul, hu,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hug : ((embed U * g).val.map σF)ᵀ * (embed U * g).val = 1 := by
    simpa only [Matrix.mul_one, ← Units.val_mul, huF, hg] using
      transpose_map_mul_mul_mul σF 1 (embed U).val g.val
  symm
  simpa only [Matrix.mul_one, ← Units.val_mul, ← heq, hh, hug] using
    transpose_map_mul_mul_mul σF 1 (embed U * g).val (uembed V).val

/-- Equal basis Gram matrices and equal Gram-weighted generator matrices identify two
adelic Hermitian lattice classes. The matrices `X`, `Y` approximate the generators in
rational basis coordinates modulo the integral finite adeles. The representatives `g`, `h`
are unitary, and their normalized column spans contain the integral coordinate lattice.
The conclusion gives a rational unitary matrix and an integral unitary change of columns,
so the representatives lie in the same unitary double coset. -/
theorem exists_unitary_mul_integral_of_gram_eq
    (A B : GL n E) (g h : GL n 𝔸ᶠ[E]) (X Y : Matrix n n E)
    (hg : (g.val.map σF)ᵀ * g.val = 1) (hh : (h.val.map σF)ᵀ * h.val = 1)
    (hA : Submodule.span O (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ≤
      Submodule.span O (Set.range (↑(embed A⁻¹ * g) : Matrix n n 𝔸ᶠ[E]).col))
    (hB : Submodule.span O (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ≤
      Submodule.span O (Set.range (↑(embed B⁻¹ * h) : Matrix n n 𝔸ᶠ[E]).col))
    (hX : ∀ i j, ((↑(embed A⁻¹ * g) : Matrix n n 𝔸ᶠ[E]) -
      X.map (algebraMap E 𝔸ᶠ[E])) i j ∈ O)
    (hY : ∀ i j, ((↑(embed B⁻¹ * h) : Matrix n n 𝔸ᶠ[E]) -
      Y.map (algebraMap E 𝔸ᶠ[E])) i j ∈ O)
    (hG : (A.val.map σ)ᵀ * A.val = (B.val.map σ)ᵀ * B.val)
    (hGX : (A.val.map σ)ᵀ * A.val * X = (B.val.map σ)ᵀ * B.val * Y) :
    ∃ U : GL n E, ∃ V : GL n O,
      (U.val.map σ)ᵀ * U.val = 1 ∧
      ((uembed V).val.map σF)ᵀ * (uembed V).val = 1 ∧
      h = embed U * g * uembed V := by
  -- The Gram matrix is invertible, so the second datum determines the rational approximation.
  have hAunit : IsUnit ((A.val.map σ)ᵀ) :=
    (Matrix.isUnit_transpose _).mpr (GeneralLinearGroup.map σ A).isUnit
  have hGunit := hAunit.mul A.isUnit
  have hxy := hGunit.mul_right_injective (hGX.trans (congrArg (· * Y) hG).symm)
  subst Y
  let a := embed A⁻¹ * g
  let b := embed B⁻¹ * h
  have hspan (D : Matrix n n 𝔸ᶠ[E]) (hD :
      Submodule.span O (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ≤
        Submodule.span O (Set.range D.col))
      (hDX : ∀ i j, (D - X.map (algebraMap E 𝔸ᶠ[E])) i j ∈ O) :
      Submodule.span O (Set.range D.col) = Submodule.span O (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col) ⊔
        Submodule.span O (Set.range (X.map (algebraMap E 𝔸ᶠ[E])).col) := by
    refine Submodule.span_range_eq_sup_of_sub_mem D.col _ hD fun j ↦
      (mem_span_range_col_one_iff (Subalgebra.toSubring O) _).mpr ?_
    intro i
    simpa only [Pi.sub_apply, Matrix.col_apply, Matrix.sub_apply, Subalgebra.mem_toSubring]
      using hDX i j
  obtain ⟨V, hV⟩ := a.exists_mul_map_eq_of_span_col_eq b (fun _ _ e ↦ Subtype.ext e)
    ((hspan _ hA hX).trans (hspan _ hB hY).symm)
  let U := B * A⁻¹
  have hUA : U * A = B := by simp [U, mul_assoc]
  have heq : h = embed U * g * uembed V := by
    calc h = embed B * b := by simp [b, ← mul_assoc]
      _ = _ := by rw [← hV, ← hUA]; simp [a, ← mul_assoc]
  have hu := left_factor_unitary hUA hG
  exact ⟨U, V, hu, right_factor_unitary heq hu hg hh, heq⟩

end NumberField.IsCMField
