/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
public import TauCeti.Algebra.Category.GradedModuleCat.DualNumberResolution
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
public import TauCeti.Algebra.Category.GradedModuleCat.MinimalResolution
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.DualNumber.Grading
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Bigraded `Ext` over the graded dual numbers

Let `k` be a commutative ring and grade the dual numbers `A = k[ε]` with `ε` in degree two
(`TauCeti.dualNumberIntegerGrade`). The residue module `S = A/(ε)` is concentrated in degree zero.
Multiplication by `ε` raises degrees by two, so the ungraded periodic resolution of `S` becomes
the graded projective resolution

```text
⋯ ⟶ A{4} --ε--> A{2} --ε--> A ⟶ S ⟶ 0
```

whose `n`th term `A{2n}` is generated in internal degree `2n`. Its differentials take values in
`A₊ = (ε)`, so it is minimal, and graded Hom from it into any internal shift of `S` has zero
differentials. Hence `Extⁿ(S, S{j})` is the degree-`2n` piece of `S{j}`, that is the degree
`2n - j` piece of `S`. Over a field this gives

```text
dim_k Extⁿ(S, S{j}) = 1 if j = 2n, and 0 otherwise.
```

Thus every cohomological degree carries exactly one internal degree, and no cohomological degree
vanishes. This is the graded refinement of `TauCeti.finrank_ext_dualNumberResidue`.

## Main definitions

* `TauCeti.dualNumberGradedResidue`: the graded residue module `S = A/(ε)`, the graded head of
  `A`.
* `TauCeti.dualNumberGradedResolution`: the `ε`-periodic graded projective resolution of `S`,
  with `n`th term `A{2n}` (`TauCeti.dualNumberGradedResolution_termObj`).
* `TauCeti.extDualNumberGradedResidueShiftEquiv`: the `k`-linear equivalence
  `Extⁿ(S, S{j}) ≃ₗ[k] S_{2n - j}`.

## Main results

* `TauCeti.isMinimal_dualNumberGradedResolution`: the periodic graded resolution is minimal.
* `TauCeti.finrank_dualNumberGradedResidue_piece`: `S` is one-dimensional, in degree zero.
* `TauCeti.finrank_ext_dualNumberGradedResidue_shiftObj`: over a field,
  `dim_k Extⁿ(S, S{j})` is `1` if `j = 2n` and `0` otherwise.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 2.5 and Chapter 4.
* A. Beilinson, V. Ginzburg and W. Soergel, "Koszul duality patterns in representation theory",
  *Journal of the AMS* 9 (1996), Section 1.2, for computing Ext from minimal graded resolutions.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian TrivSqZeroExt DualNumber

universe w u

attribute [local instance] dualNumberIntegerGradedAlgebra

section CommRing

variable (k : Type u) [CommRing k]

/-- The **graded residue module** `S = k[ε]/(ε)`, concentrated in degree zero: the graded head
`A / A₊` of the regular module `A`. -/
abbrev dualNumberGradedResidue : GradedModuleCat.{u} (dualNumberIntegerGrade k) :=
  gradedPositiveMulQuotient (dualNumberIntegerGrade k) (one_mem_dualNumberIntegerGrade_zero k)

/-- **The `ε`-periodic graded projective resolution** `⋯ ⟶ A{4} ⟶ A{2} ⟶ A ⟶ S ⟶ 0` of the
graded residue module, for `ε` in degree two: the case `d = 2` of
`TauCeti.dualNumberPeriodicResolution`. Every differential is multiplication by `ε`, and the
`n`th term is `A{2n}` (`TauCeti.dualNumberGradedResolution_termObj`). -/
abbrev dualNumberGradedResolution :
    GradedProjectiveResolution.{u, u, u, u} (dualNumberIntegerGrade k)
      (dualNumberGradedResidue k).grading :=
  dualNumberPeriodicResolution (dualNumberIntegerGrade k) two_pos
    (eps_mem_dualNumberIntegerGrade_two k)
    (fun _ hp _ hy => fst_eq_zero_of_mem_dualNumberIntegerGrade k hp hy)

/-- The `n`th term of the periodic graded resolution is the shifted regular module `A{2n}`. -/
theorem dualNumberGradedResolution_termObj (n : ℕ) :
    (dualNumberGradedResolution k).termObj n =
      (GradedModuleCat.regular (𝒜 := dualNumberIntegerGrade k)).shiftObj (2 * n : ℤ) :=
  (rfl)

/-- Every differential of the periodic graded resolution, read through
`TauCeti.dualNumberGradedResolution_termObj` as a map `A{2n + 2} ⟶ A{2n}`, sends `1` to `ε`. -/
theorem dualNumberGradedResolution_differential_hom_one (n : ℕ) :
    (eqToHom (dualNumberGradedResolution_termObj k (n + 1)).symm ≫
        (dualNumberGradedResolution k).differential n ≫
          eqToHom (dualNumberGradedResolution_termObj k n)).hom 1 = ε :=
  -- both transports are identities, and the differential is multiplication by `ε`
  (dualNumberPeriodicResolution_d_apply (dualNumberIntegerGrade k) two_pos
    (eps_mem_dualNumberIntegerGrade_two k)
    (fun _ hp _ hy => fst_eq_zero_of_mem_dualNumberIntegerGrade k hp hy) n
    (1 : DualNumber k)).trans (mul_one ε)

/-- The augmentation of the periodic graded resolution, read through
`TauCeti.dualNumberGradedResolution_termObj` as a map `A ⟶ S`, sends `1` to the class of `1`. -/
theorem dualNumberGradedResolution_augmentation_hom_one :
    (eqToHom (dualNumberGradedResolution_termObj k 0).symm ≫
        (dualNumberGradedResolution k).augmentation).hom 1 =
      gradedPositiveMulQuotientMk (one_mem_dualNumberIntegerGrade_zero k) ⟨1, by simp⟩ :=
  -- the transport is an identity, and the augmentation is the quotient map
  gradedPositiveMulQuotientMkOne_apply (dualNumberIntegerGrade k) 1

/-- **The periodic graded resolution is minimal**: every differential is multiplication by `ε`,
which has positive degree. -/
theorem isMinimal_dualNumberGradedResolution : (dualNumberGradedResolution k).IsMinimal :=
  isMinimal_dualNumberPeriodicResolution _ _ _ _

/-- The graded residue module vanishes outside degree zero. -/
theorem dualNumberGradedResidue_piece_eq_bot {p : ℤ} (hp : p ≠ 0) :
    (dualNumberGradedResidue k).grading.piece p = ⊥ :=
  gradedPositiveMulQuotient_piece_eq_bot (fun _ => dualNumberIntegerGrade_eq_bot_of_neg k)
    IsIdempotentElem.one _ hp

/-- Positive-degree scalars annihilate every internal shift of the graded residue module. -/
theorem positive_smul_top_shiftObj_dualNumberGradedResidue_eq_bot (j : ℤ) :
    (⨆ (i : ℤ) (_ : 0 < i), dualNumberIntegerGrade k i) •
      (⊤ : Submodule k ((dualNumberGradedResidue k).shiftObj j)) = ⊥ :=
  GradedModuleCat.positive_smul_top_eq_bot_of_concentrated _ _
    (GradedModuleCat.shiftObj_piece_eq_bot_of_concentrated
      (fun _ hq => dualNumberGradedResidue_piece_eq_bot k hq) j)

variable [HasExt.{w} (GradedModuleCat.{u} (dualNumberIntegerGrade k))]

/-- **`Extⁿ(S, S{j})` is the degree-`(2n - j)` piece of `S`**, for the graded residue module `S`
of the dual numbers with `ε` in degree two: the minimal periodic resolution identifies it with
graded Hom from `A{2n}` to `S{j}`, that is with the degree-`2n` piece of `S{j}`. -/
def extDualNumberGradedResidueShiftEquiv (n : ℕ) (j : ℤ) :
    Ext.{w} (dualNumberGradedResidue k) ((dualNumberGradedResidue k).shiftObj j) n ≃ₗ[k]
      (dualNumberGradedResidue k).grading.piece (2 * n - j) :=
  ((isMinimal_dualNumberGradedResolution k).extLinearEquiv
      (positive_smul_top_shiftObj_dualNumberGradedResidue_eq_bot k j) n).symm ≪≫ₗ
    GradedModuleCat.regularShiftHomEquiv _ _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (by ext; simp [sub_eq_add_neg])

/-- The inverse of `TauCeti.extDualNumberGradedResidueShiftEquiv` sends `m ∈ S_{2n - j}` to the
class, computed by the minimal periodic resolution, of the graded map `A{2n} ⟶ S{j}` sending `1`
to `m`. -/
theorem extDualNumberGradedResidueShiftEquiv_symm_apply (n : ℕ) (j : ℤ)
    (m : (dualNumberGradedResidue k).grading.piece (2 * n - j)) :
    (extDualNumberGradedResidueShiftEquiv k n j).symm m =
      (isMinimal_dualNumberGradedResolution k).extLinearEquiv
        (positive_smul_top_shiftObj_dualNumberGradedResidue_eq_bot k j) n
        (eqToHom (dualNumberGradedResolution_termObj k n) ≫
          (GradedModuleCat.regularShiftHomEquiv _ _).symm ⟨m, by simp⟩) :=
  (rfl)

end CommRing

section Field

open scoped Pointwise

variable (k : Type u) [Field k]

/-- **The graded residue module is one-dimensional, concentrated in degree zero.** -/
theorem finrank_dualNumberGradedResidue_piece (p : ℤ) :
    Module.finrank k ((dualNumberGradedResidue k).grading.piece p) = if p = 0 then 1 else 0 := by
  have h := congrArg (fun f : LaurentPolynomial ℤ => f.coeff p)
    (smulGradedDimension_gradedIdempotentHead (I := Unit) (e := fun _ => (1 : DualNumber k))
      (fun _ => dualNumberIntegerGrade_eq_bot_of_neg k)
      (CompleteOrthogonalIdempotents.unique_iff.2 rfl).toOrthogonalIdempotents
      (fun _ => one_mem_dualNumberIntegerGrade_zero k)
      (by rw [Set.range_const, dualNumberIntegerGrade_zero_eq_span_one]) () () one_ne_zero)
  simp only [GradedModuleCat.coeff_smulGradedDimension, ite_true,
    LaurentPolynomial.coeff_one] at h
  rw [one_smul (DualNumber k)] at h
  exact_mod_cast h

variable [HasExt.{w} (GradedModuleCat.{u} (dualNumberIntegerGrade k))]

/-- **`dim_k Extⁿ(S, S{j})` is `1` if `j = 2n` and `0` otherwise**, for the graded residue field
`S` of the dual numbers with `ε` in degree two. Each cohomological degree contributes exactly one
internal degree, and none vanishes. -/
theorem finrank_ext_dualNumberGradedResidue_shiftObj (n : ℕ) (j : ℤ) :
    Module.finrank k
        (Ext.{w} (dualNumberGradedResidue k) ((dualNumberGradedResidue k).shiftObj j) n) =
      if j = 2 * n then 1 else 0 := by
  rw [(extDualNumberGradedResidueShiftEquiv k n j).finrank_eq,
    finrank_dualNumberGradedResidue_piece]
  exact if_congr (by omega) rfl rfl

end Field

end TauCeti
