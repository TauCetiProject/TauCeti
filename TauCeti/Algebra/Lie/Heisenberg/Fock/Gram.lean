/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The intrinsic quadratic Fock state of a Gram form

For a nondegenerate bilinear form on a finite-dimensional space, the quadratic
state is defined intrinsically and characterized in every finite basis. When the
basis Gram matrix is scalar with value `k`, the state equals `(2 * k)⁻¹` times the
sum of squares of the creation vectors, including the empty-basis case.

## References

* E. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4,
  §2.3 and §3.2, printed pages 875-06 and 875-12, for the rank-one complex
  Fock space and the conformal vector with quadratic term one half of the square.
* F. K. Popov's HeisenbergN development in
  [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), in the maintained fork
  [jcguu95/Lean_VOA@72b113f](https://github.com/jcguu95/Lean_VOA/tree/72b113f).

The Lean_VOA development is credited as a precursor, with Leonardo Rastelli
credited for the original Lean VOA work. The finite-dimensional bilinear-dual-basis
implementation and proofs here are new. The cited Frenkel pages calibrate the
rank-one complex normalization; they do not assert the arbitrary-field statements
below. The symmetric nonvanishing statement requires a nondegenerate form on a
nontrivial generator space with two nonzero. More generally, a nonalternating
nondegenerate form has a nonzero state when two is nonzero, without assuming symmetry
or separately assuming a nontrivial generator space. These are project proofs.
The previously cited Kac book section has not been verified from its text.

Contribution by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
-/

public section
noncomputable section
open scoped BigOperators
open Module SymmetricAlgebra
namespace TauCeti.HeisenbergFockSpace

variable {R H I : Type*} [Field R] [AddCommGroup H] [Module R H]
variable [FiniteDimensional R H] [Fintype I]

/-- The intrinsic quadratic Fock state, one half of the sum of products of
creation vectors and their bilinear duals. The defining basis is `Module.finBasis`;
`quadraticState_eq_sum` expresses the same state in any finite basis. -/
def quadraticState (B : LinearMap.BilinForm R H) (hn : B.Nondegenerate) :
    HeisenbergFockSpace R H :=
  (2 : R)⁻¹ • ∑ i, ι R (ℕ →₀ H) (Finsupp.single 0 (Module.finBasis R H i)) *
    ι R (ℕ →₀ H) (Finsupp.single 0 (B.dualBasis hn (Module.finBasis R H) i))

/-- In any finite basis, the intrinsic quadratic Fock state is one half of
`∑ i, ι (single 0 (b i)) * ι (single 0 (B.dualBasis hn b i))`. -/
theorem quadraticState_eq_sum [DecidableEq I] (B : LinearMap.BilinForm R H)
    (hn : B.Nondegenerate) (b : Basis I R H) :
    quadraticState B hn = (2 : R)⁻¹ • ∑ i,
      ι R (ℕ →₀ H) (Finsupp.single 0 (b i)) *
        ι R (ℕ →₀ H) (Finsupp.single 0 (B.dualBasis hn b i)) := by
  classical
  let g : H →ₗ[R] HeisenbergFockSpace R H :=
    ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle 0
  let f := (LinearMap.mul R (HeisenbergFockSpace R H)).compl₁₂ g g
  have h := f.sum_apply_dualBasis_eq hn (Module.finBasis R H) b
  simp only [f, g, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, Finsupp.lsingle_apply] at h
  unfold quadraticState
  rw [h]

/-- A scalar Gram matrix gives the normalized sum of squares, including an empty basis. -/
theorem quadraticState_eq_inv_smul_sum_mul_self_of_apply_basis [DecidableEq I]
    (B : LinearMap.BilinForm R H)
    (hn : B.Nondegenerate) (b : Basis I R H) (k : R)
    (hGram : ∀ i j, B (b i) (b j) = if j = i then k else 0) :
    quadraticState B hn = (2 * k)⁻¹ •
      ∑ i, ι R (ℕ →₀ H) (Finsupp.single 0 (b i)) *
        ι R (ℕ →₀ H) (Finsupp.single 0 (b i)) := by
  classical
  -- The indexed nonvanishing proof also permits an empty basis with k = 0.
  have hk (i : I) : k ≠ 0 := by
    intro hk
    apply b.ne_zero i
    apply hn.1
    intro y
    rw [← b.sum_repr y]
    simp only [map_sum, map_smul, hGram, hk, ite_self, smul_zero,
      Finset.sum_const_zero]
  have hd : (B.dualBasis hn b : I → H) = fun i ↦ k⁻¹ • b i := by
    apply (B.dualBasis_eq_iff hn b _).2
    intro i j
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hGram]
    split_ifs with hij
    · simp only [inv_mul_cancel₀ (hk i)]
    · simp only [mul_zero]
  rw [quadraticState_eq_sum B hn b]
  simp only [hd, ← Finsupp.smul_single, map_smul, mul_smul_comm,
    ← Finset.smul_sum, smul_smul]
  rw [mul_inv_rev, mul_comm k⁻¹ (2 : R)⁻¹]

end TauCeti.HeisenbergFockSpace

namespace LinearMap.BilinForm

open TauCeti TauCeti.HeisenbergFockSpace

variable {R H : Type*} [Field R] [AddCommGroup H] [Module R H]
  [FiniteDimensional R H]

/-- A nonalternating nondegenerate form has a nonzero intrinsic quadratic Fock state
when two is nonzero; no symmetry or separate nontrivial-space premise is needed. -/
theorem quadraticState_ne_zero_of_not_isAlt (B : LinearMap.BilinForm R H)
    (hn : B.Nondegenerate) (h2 : (2 : R) ≠ 0) (hB : ¬ B.IsAlt) :
    quadraticState B hn ≠ 0 := by
  classical
  intro hzero
  have hd (x : H) : B x x = 0 := by
    let f : (ℕ →₀ H) →ₗ[R] R := Finsupp.lsum R fun _ ↦ B x
    let e : HeisenbergFockSpace R H →ₐ[R] R := SymmetricAlgebra.lift f
    have he := congrArg e hzero
    rw [quadraticState_eq_sum B hn (Module.finBasis R H)] at he
    simp only [e, f, map_smul, map_sum, map_mul, SymmetricAlgebra.lift_ι_apply,
      Finsupp.lsum_single, map_zero, smul_eq_mul] at he
    have hs := LinearMap.sum_apply_smul_apply_dualBasis B hn (Module.finBasis R H) x x
    simp only [smul_eq_mul] at hs
    rw [hs] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero h2)
  exact hB hd

/-- A symmetric nondegenerate form on a nontrivial generator space has a nonzero
intrinsic quadratic Fock state when two is nonzero. -/
theorem quadraticState_ne_zero [Nontrivial H] (B : LinearMap.BilinForm R H)
    (hB : B.IsSymm) (hn : B.Nondegenerate) (h2 : (2 : R) ≠ 0) :
    quadraticState B hn ≠ 0 := by
  apply B.quadraticState_ne_zero_of_not_isAlt hn h2
  intro hd
  exact hn.ne_zero
    (TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt (IsRegular.of_ne_zero h2).left hB hd)

end LinearMap.BilinForm
