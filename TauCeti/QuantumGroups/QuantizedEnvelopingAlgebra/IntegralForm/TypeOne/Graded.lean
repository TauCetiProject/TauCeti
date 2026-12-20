/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne

/-!
# `U_k`-linear maps between type-1 modules are graded

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at any `q ∈ kˣ` and in any
characteristic. On the weight space `M_μ` of a type-1 module, the toral binomial `[K_y; c choose n]`
acts by the scalar `[⟨μ, y⟩ + c choose n]_q`. These scalars separate the weights: if `μ ≠ ν`, some
`y ∈ Y` has `d = ⟨μ - ν, y⟩ ≠ 0`, and for `d > 0` the binomial `[K_y; -⟨ν, y⟩ choose d]` acts on
`M_μ` by `[d choose d]_q = 1` and on `M_ν` by `[0 choose d]_q = 0` (symmetrically for `d < 0`).

So the weight space `M_μ` is the joint eigenspace of the toral binomials with these eigenvalues
(`SatisfiesWeightLaws.mem_piece_iff`). Hence the grading of a type-1 module is determined by its
`U_k`-module structure (`SatisfiesWeightLaws.unique`), and every `U_k`-linear map between type-1
modules preserves weight spaces (`SatisfiesWeightLaws.map_mem_piece`,
`SatisfiesWeightLaws.isHomogeneous`). For `char k = 0` this is the statement of the
QuantumGroupsAtRootsOfUnity roadmap, §1.1; the argument does not use the characteristic or `q`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.mem_piece_iff`: `M_μ` is the joint
  eigenspace of the toral binomials.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.unique`: a `U_k`-module has at most one
  type-1 grading.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.isHomogeneous`: a `U_k`-linear map
  between type-1 modules is homogeneous of degree `0`.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 31.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

omit [DecidableEq ι] in
variable (D k) in
/-- The toral binomials separate the weights: for `μ ≠ ν` some `[K_y; c choose n]` has different
eigenvalues on `M_μ` and `M_ν`. -/
theorem exists_toralBinomial_eigenvalue_ne {μ ν : X} (h : μ ≠ ν) :
    ∃ (y : Y) (c : ℤ) (n : ℕ),
      algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial (D.pairing μ y + c) n) ≠
        algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial (D.pairing ν y + c) n) := by
  obtain ⟨y, hy⟩ : ∃ y, D.pairing μ y ≠ D.pairing ν y := by
    by_contra! hall
    exact h ((LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext hall))
  have hval (d : ℕ) : algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial (d : ℤ) d) = 1 := by
    rw [signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_self, map_one]
  have hzero (d : ℕ) :
      algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial 0 (d + 1)) = 0 := by
    rw [← Nat.cast_zero, signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_zero_succ,
      map_zero]
  rcases lt_or_gt_of_ne hy with hlt | hlt
  · -- `⟨μ, y⟩ < ⟨ν, y⟩`: shift by `-⟨μ, y⟩` and take `n = ⟨ν, y⟩ - ⟨μ, y⟩`.
    obtain ⟨d, hd⟩ : ∃ d : ℕ, D.pairing ν y - D.pairing μ y = d + 1 :=
      ⟨(D.pairing ν y - D.pairing μ y - 1).toNat, by omega⟩
    refine ⟨y, -D.pairing μ y, d + 1, ?_⟩
    rw [add_neg_cancel, hzero, show D.pairing ν y + -D.pairing μ y = ((d + 1 : ℕ) : ℤ) by
      push_cast; omega, hval]
    exact zero_ne_one
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, D.pairing μ y - D.pairing ν y = d + 1 :=
      ⟨(D.pairing μ y - D.pairing ν y - 1).toNat, by omega⟩
    refine ⟨y, -D.pairing ν y, d + 1, ?_⟩
    rw [add_neg_cancel, hzero, show D.pairing μ y + -D.pairing ν y = ((d + 1 : ℕ) : ℤ) by
      push_cast; omega, hval]
    exact one_ne_zero

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]
  {M' : Type*} [AddCommGroup M'] [Module k M'] [Module (IntegralFormBaseChange D k) M']
  [IsScalarTower k (IntegralFormBaseChange D k) M'] [DecidableEq X]

/-- In a type-1 module, the weight space `M_μ` is the joint eigenspace of the toral binomials
`[K_y; c choose n]` with eigenvalues `[⟨μ, y⟩ + c choose n]_q`. -/
theorem SatisfiesWeightLaws.mem_piece_iff {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) {μ : X} {m : M} :
    m ∈ G.piece μ ↔ ∀ (y : Y) (c : ℤ) (n : ℕ), specializedToralBinomial D k y c n • m =
      algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial (D.pairing μ y + c) n) • m := by
  refine ⟨fun hm y c n => h.toralBinomial_smul hm y c n, fun hm => ?_⟩
  -- Every component of `m` of weight `ν ≠ μ` vanishes.
  have key (ν : X) (hν : ν ≠ μ) : (DirectSum.decompose G.piece m ν : M) = 0 := by
    obtain ⟨y, c, n, hne⟩ := exists_toralBinomial_eigenvalue_ne D k hν
    set b := specializedToralBinomial D k y c n
    have hb : LinearMap.IsHomogeneous (DistribSMul.toLinearMap k M b) G.piece G.piece 0 :=
      LinearMap.isHomogeneous_def.mpr fun p x hx => by
        rw [add_zero, DistribSMul.toLinearMap_apply, h.toralBinomial_smul hx]
        exact Submodule.smul_of_tower_mem _ _ hx
    have h1 := h.toralBinomial_smul (DirectSum.decompose G.piece m ν).property y c n
    have h2 := hb.map_decompose ν m
    rw [DistribSMul.toLinearMap_apply, DistribSMul.toLinearMap_apply, add_zero, hm y c n,
      DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, h1, ← sub_eq_zero,
      ← sub_smul] at h2
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  classical
  rw [← DirectSum.sum_support_decompose G.piece m]
  refine Submodule.sum_mem _ fun ν _ => ?_
  by_cases hν : ν = μ
  · subst hν
    exact (DirectSum.decompose G.piece m ν).property
  · rw [key ν hν]
    exact zero_mem _

/-- A `U_k`-module carries at most one type-1 grading. -/
theorem SatisfiesWeightLaws.unique {G H : InternalGrading k M X}
    (hG : SatisfiesWeightLaws D M G.piece) (hH : SatisfiesWeightLaws D M H.piece) : G = H :=
  InternalGrading.ext fun _ => Submodule.ext fun _ => hG.mem_piece_iff.trans hH.mem_piece_iff.symm

/-- A `U_k`-linear map between type-1 modules maps `M_μ` into `M'_μ`. -/
theorem SatisfiesWeightLaws.map_mem_piece {G : InternalGrading k M X}
    {H : InternalGrading k M' X} (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D M' H.piece) (g : M →ₗ[IntegralFormBaseChange D k] M') {μ : X}
    {m : M} (hm : m ∈ G.piece μ) : g m ∈ H.piece μ :=
  hH.mem_piece_iff.mpr fun y c n => by
    rw [← map_smul, hG.toralBinomial_smul hm, LinearMap.map_smul_of_tower]

/-- A `U_k`-linear map between type-1 modules is homogeneous of degree `0`. -/
theorem SatisfiesWeightLaws.isHomogeneous {G : InternalGrading k M X}
    {H : InternalGrading k M' X} (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D M' H.piece) (g : M →ₗ[IntegralFormBaseChange D k] M') :
    LinearMap.IsHomogeneous (g.restrictScalars k) G.piece H.piece 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hm => by
    rw [add_zero]
    exact hG.map_mem_piece hH g hm

end QuantizedEnvelopingAlgebra

end TauCeti
