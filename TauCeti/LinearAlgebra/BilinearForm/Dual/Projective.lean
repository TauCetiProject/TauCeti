/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Module.Projective.FiniteOfSpan
import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Reconstruction from a projective lattice and its dual lattice

Let `A` be a domain with field of fractions `K`, and let `B` be a nondegenerate bilinear form on a
finite-dimensional `K`-vector space `V`. A projective `A`-submodule `N` of `V` which spans `V` need
not have a basis, but there are finitely many `mⱼ` in `N` and `dⱼ` in the dual lattice of `N` with
`x = ∑ⱼ B(dⱼ, x) mⱼ` for every `x` in `V`
(`LinearMap.BilinForm.exists_sum_apply_smul_eq_of_projective`). The `mⱼ` need not be linearly
independent, and the `mⱼ` and `dⱼ` need not be biorthogonal.
-/

public section

open Module

/-- Every vector is reconstructed from its pairings with finitely many elements `dⱼ` of the dual
lattice of a projective lattice `N`, as `∑ⱼ B(dⱼ, x) mⱼ` with fixed `mⱼ` in `N`. -/
theorem LinearMap.BilinForm.exists_sum_apply_smul_eq_of_projective {A K V : Type*} [CommRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V]
    [IsScalarTower A K V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (N : Submodule A V) [Module.Projective A N]
    (hN : Submodule.span K (N : Set V) = ⊤) :
    ∃ (n : ℕ) (d m : Fin n → V), (∀ j, d j ∈ B.dualSubmodule N) ∧ (∀ j, m j ∈ N) ∧
      ∀ x, ∑ j, B (d j) x • m j = x := by
  have := IsDomain.of_faithfulSMul A K
  have hfin := N.finite_of_projective K
  have : N.IsFullLattice K :=
    { toIsLattice := Submodule.IsLattice.of_fg K (Module.Finite.iff_fg.1 hfin)
      span_eq_top := hN }
  obtain ⟨n, b, φ, hb⟩ := TauCeti.exists_sum_dual_smul_eq (R := A) (M := N)
  choose d hd using fun j => B.dualSubmoduleToDual_surjective hB N (φ j)
  refine ⟨n, fun j => d j, fun j => b j, fun j => (d j).property, fun j => (b j).property,
    fun x => ?_⟩
  have hx : x ∈ Submodule.span K (N : Set V) := hN ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have h (j : Fin n) : B (d j) x = algebraMap A K (φ j ⟨x, hx⟩) := by
      rw [← B.dualSubmodulePairing_spec (d j) ⟨x, hx⟩]
      exact congrArg _ (LinearMap.congr_fun (hd j) ⟨x, hx⟩)
    simpa [h] using congrArg Subtype.val (hb ⟨x, hx⟩)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx => simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]
