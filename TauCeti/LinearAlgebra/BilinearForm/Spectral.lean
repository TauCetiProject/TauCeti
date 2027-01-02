/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.FieldTheory.RealClosure.Root
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Polynomial.RealClosed.SumTwoSquares
import TauCeti.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# The spectral theorem over a real closed field

A self-adjoint endomorphism for a positive definite symmetric bilinear form has an
orthonormal eigenbasis. This gives orthogonal diagonalization of symmetric matrices even
over nonarchimedean real closed fields. In particular the form has an orthonormal basis
(`LinearMap.BilinForm.exists_basis_orthonormal_of_posDef`).

The eigenvalue argument uses `Polynomial.exists_sq_add_C_sq_dvd_of_forall_not_isRoot` and
`Module.End.exists_ne_zero_aeval_apply_eq_zero_of_dvd_minpoly`. A rootless minimal
polynomial would give a nonzero vector killed by a sum of a self-adjoint square and a
strictly positive scalar. Pairing with that vector rules this out.
-/

public section

open Module Polynomial LinearMap

namespace LinearMap.IsSelfAdjoint

variable {R V : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [AddCommGroup V] [Module R V] [FiniteDimensional R V]
  {B : LinearMap.BilinForm R V} {f : Module.End R V}

/-- Over a real closed field, an endomorphism self-adjoint for a bilinear form with
positive definite quadratic form has an eigenvalue in every positive dimension. -/
theorem exists_eigenvalue_of_posDef [Nontrivial V] (hf : B.IsSelfAdjoint f)
    (hp : B.toQuadraticMap.PosDef) : ∃ μ, f.HasEigenvalue μ := by
  by_contra! h
  obtain ⟨u, v, hv, hd⟩ := exists_sq_add_C_sq_dvd_of_forall_not_isRoot
    (p := minpoly R f) (fun μ hμ ↦ h μ (Module.End.hasEigenvalue_iff_isRoot.mpr hμ))
    (minpoly.natDegree_pos (.of_finite R f))
  obtain ⟨x, hx, hzero⟩ := Module.End.exists_ne_zero_aeval_apply_eq_zero_of_dvd_minpoly hd
    (by rw [← C_pow, natDegree_add_C, natDegree_pow, natDegree_X_sub_C]; decide)
  let g := f - u • 1
  have hg : B.IsSelfAdjoint g := IsAdjointPair.sub_smul_one hf u
  have heval : aeval f ((X - C u) ^ 2 + C v ^ 2) = g * g + v ^ 2 • 1 := by
    simp [g, sq, Algebra.algebraMap_eq_smul_one, smul_smul]
  have he : g (g x) + v ^ 2 • x = 0 := by
    rw [heval] at hzero
    simpa using hzero
  -- Pair the equation with x and move one copy of g to the other argument.
  have hpos : 0 < B (g x) (g x) + v ^ 2 * B x x :=
    add_pos_of_nonneg_of_pos (hp.nonneg _) (mul_pos (sq_pos_of_ne_zero hv) (hp x hx))
  rw [hg x (g x), ← B.smul_right, ← map_add, he, map_zero] at hpos
  exact lt_irrefl _ hpos

/-- A unit eigenvector for a self-adjoint endomorphism over a real closed field. -/
theorem exists_apply_eq_smul_and_apply_self_eq_one [Nontrivial V] (hf : B.IsSelfAdjoint f)
    (hp : B.toQuadraticMap.PosDef) : ∃ (μ : R) (x : V), f x = μ • x ∧ B x x = 1 := by
  obtain ⟨μ, hμ⟩ := hf.exists_eigenvalue_of_posDef hp
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxpos : 0 < B x x := hp x hx.2
  obtain ⟨a, ha, ha2⟩ := IsRealClosed.exists_pos_pow_eq_of_pos hxpos two_ne_zero
  refine ⟨μ, a⁻¹ • x, by rw [map_smul, hx.apply_eq_smul, smul_comm], ?_⟩
  rw [B.smul_left, B.smul_right, ← ha2]
  field_simp

private theorem exists_orthonormal_eigenvectors (n : ℕ) (hn : finrank R V = n)
    (hf : B.IsSelfAdjoint f) (hs : B.IsSymm) (hp : B.toQuadraticMap.PosDef) :
    ∃ (b : Fin n → V) (d : Fin n → R),
      (∀ i j, B (b i) (b j) = if i = j then 1 else 0) ∧ ∀ i, f (b i) = d i • b i := by
  induction n generalizing V with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank R V)
    obtain ⟨μ, x, hx, hx1⟩ := hf.exists_apply_eq_smul_and_apply_self_eq_one hp
    -- On the orthogonal complement the dimension drops by one and self-adjointness persists.
    let W := LinearMap.ker (B x)
    have hdim : finrank R W = n := by
      have hne : B x ≠ 0 := fun h ↦ one_ne_zero (hx1.symm.trans (by simp [h]))
      exact Nat.succ.inj ((Dual.finrank_ker_add_one_of_ne_zero hne).trans hn)
    have hW : ∀ y ∈ W, f y ∈ W := by
      intro y hy
      rw [mem_ker, ← hf, hx, B.smul_left, mem_ker.mp hy, mul_zero]
    have hres : (B.restrict W).IsSelfAdjoint (f.restrict hW) := by
      intro y z
      simp only [BilinForm.restrict_apply, domRestrict_apply, LinearMap.coe_restrict_apply]
      exact hf y z
    obtain ⟨b, d, hb, hd⟩ := ih hdim hres (hs.restrict W) (hp.restrict W)
    refine ⟨Fin.cons x (fun i ↦ (b i : V)), Fin.cons μ d, ?_, ?_⟩
    · have hxb (i) : B x (b i) = 0 := mem_ker.mp (b i).property
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [hx1]
      · simp [hxb, Ne.symm (Fin.succ_ne_zero _)]
      · simp [hs.eq _ x, hxb]
      · simpa using hb _ _
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using congrArg Subtype.val (hd i)

/-- **Spectral theorem over a real closed field.** An endomorphism self-adjoint for a
positive definite symmetric bilinear form admits an orthonormal basis of eigenvectors. -/
theorem exists_orthonormal_eigenbasis (hf : B.IsSelfAdjoint f) (hs : B.IsSymm)
    (hp : B.toQuadraticMap.PosDef) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank R V) :
    ∃ (b : Basis ι R V) (d : ι → R),
      (∀ i j, B (b i) (b j) = if i = j then 1 else 0) ∧ ∀ i, f (b i) = d i • b i := by
  obtain ⟨v, d, hv, hd⟩ := exists_orthonormal_eigenvectors _ hι.symm hf hs hp
  let e := Fintype.equivFin ι
  have hg (i j : ι) : B (v (e i)) (v (e j)) = if i = j then 1 else 0 := by simp [hv]
  have ho : B.iIsOrtho (v ∘ e) := BilinForm.iIsOrtho_def.mpr fun i j hij ↦ by
    simp [hg, hij]
  have hlin := BilinForm.linearIndependent_of_iIsOrtho ho (fun i ↦ by simp [hg])
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hlin hι, d ∘ e, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact ⟨hg, fun i ↦ hd (e i)⟩

end LinearMap.IsSelfAdjoint

/-- **A positive definite symmetric bilinear form over a real closed field has an orthonormal
basis**, indexed by any finite type of the right cardinality. -/
theorem LinearMap.BilinForm.exists_basis_orthonormal_of_posDef {R V : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [AddCommGroup V] [Module R V]
    [FiniteDimensional R V] {B : LinearMap.BilinForm R V} (hs : B.IsSymm)
    (hp : B.toQuadraticMap.PosDef) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank R V) :
    ∃ b : Basis ι R V, ∀ i j, B (b i) (b j) = if i = j then 1 else 0 :=
  -- Every basis consists of eigenvectors of the zero endomorphism.
  let ⟨b, _, hb, _⟩ := LinearMap.IsSelfAdjoint.exists_orthonormal_eigenbasis (f := 0)
    (fun x y ↦ by simp) hs hp hι
  ⟨b, hb⟩
