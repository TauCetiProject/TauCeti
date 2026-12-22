/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.Algebra.Module.Projective.FiniteOfSpan
import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice

/-!
# Dual bases of projective lattices

Let `A` be a domain with field of fractions `K`, and let `B` be a nondegenerate bilinear form on a
finite-dimensional `K`-vector space `V`. A projective `A`-submodule `N` of `V` which spans `V` need
not have a basis, but it has a finite dual basis with respect to `B`: there are finitely many `mⱼ`
in `N` and `dⱼ` in the dual lattice of `N` with `x = ∑ⱼ B(dⱼ, x) mⱼ` for every `x` in `V`
(`LinearMap.BilinForm.exists_dualBasis_of_projective`).
-/

public section

open Module nonZeroDivisors

/-- A projective lattice has a finite dual basis with respect to a nondegenerate form, with
functionals in the dual lattice. -/
theorem LinearMap.BilinForm.exists_dualBasis_of_projective {A K V : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [AddCommGroup V] [Module A V] [Module K V]
    [IsScalarTower A K V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (N : Submodule A V) [Module.Projective A N]
    (hN : Submodule.span K (N : Set V) = ⊤) :
    ∃ (n : ℕ) (d m : Fin n → V), (∀ j, d j ∈ B.dualSubmodule N) ∧ (∀ j, m j ∈ N) ∧
      ∀ x, ∑ j, B (d j) x • m j = x := by
  have : Module.IsTorsionFree A K := inferInstance
  have hfin := TauCeti.Submodule.finite_of_projective K N
  have : N.IsFullLattice K :=
    { fg := Module.Finite.iff_fg.1 hfin
      linearIndepOn := fun _ _ h => (LinearIndependent.iff_fractionRing A K).1 h
      span_eq_top := hN }
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A N
  choose d hd using fun j => B.dualSubmoduleToDual_surjective hB N (LinearMap.proj j ∘ₗ g)
  refine ⟨n, fun j => d j, fun j => f (Pi.single j 1), fun j => (d j).property,
    fun j => (f _).property, fun x => ?_⟩
  have hx : x ∈ Submodule.span K (N : Set V) := hN ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have h (j : Fin n) : B (d j) x = algebraMap A K (g ⟨x, hx⟩ j) := by
      rw [← B.dualSubmodulePairing_spec (d j) ⟨x, hx⟩]
      exact congrArg _ (LinearMap.congr_fun (hd j) ⟨x, hx⟩)
    have h' := congrArg Subtype.val (LinearMap.congr_fun hfg ⟨x, hx⟩)
    rw [LinearMap.comp_apply, ← LinearMap.sum_single_apply (fun _ => A) (g ⟨x, hx⟩)] at h'
    simp only [h, algebraMap_smul]
    refine Eq.trans ?_ h'
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Submodule.coe_smul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx => simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, hx]
