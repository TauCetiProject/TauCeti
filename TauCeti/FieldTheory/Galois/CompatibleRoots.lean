/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import TauCeti.Algebra.Group.Hom.CompatibleRoots
import Mathlib.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.FieldTheory.KrullTopology

/-!
# Simultaneous conjugacy of compatible roots

A choice of compatible roots of an algebraic element gives values to all its rational powers.
Two such choices are related by a single field automorphism over the coefficient field exactly
when the roots are conjugate at every level. Compatibility makes the conditions directed,
and compactness applies in the relative algebraic closure even when the ambient field has
transcendental elements.

This uses the group of compatible systems from `TauCeti.Algebra.Group.Hom.CompatibleRoots`
and the extension theorem `AlgEquiv.exists_algEquiv_apply_algebraMap`.
-/

public section

namespace TauCeti.compatibleRoots

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- For compatible systems with algebraic first coordinate, levelwise conjugacy is equivalent
to simultaneous conjugacy by one automorphism of the algebraically closed ambient field. -/
theorem exists_algEquiv_iff_forall_isConjRoot [IsAlgClosed Ω] {s t : compatibleRoots Ωˣ}
    (hs : IsAlgebraic K (s.val 1 : Ω)) :
    (∃ σ : Ω ≃ₐ[K] Ω, ∀ n, σ (s.val n) = (t.val n : Ω)) ↔
      ∀ n, IsConjRoot K (s.val n : Ω) (t.val n : Ω) := by
  constructor
  · rintro ⟨σ, hσ⟩ n
    rw [← hσ]
    exact isConjRoot_of_algEquiv _ _
  intro h
  let A := algebraicClosure K Ω
  have hs' (n : ℕ+) : IsIntegral K (s.val n : Ω) :=
    .of_pow n.pos (by rw [coe_val_pow_eq_val_one]; exact hs.isIntegral)
  let x (n : ℕ+) : A := ⟨s.val n, mem_algebraicClosure_iff'.mpr (hs' n)⟩
  let y (n : ℕ+) : A := ⟨t.val n, mem_algebraicClosure_iff'.mpr ((h n).isIntegral (hs' n))⟩
  let U (n : ℕ+) := {σ : A ≃ₐ[K] A | σ (x n) = y n}
  have hne (n : ℕ+) : (U n).Nonempty :=
    ((isConjRoot_algHom_iff (x := y n) (y := x n) A.val).mp (h n).symm).exists_algEquiv
  have hcl (n : ℕ+) : IsClosed (U n) :=
    (Algebra.IsIntegral.isIntegral (R := K) (x n)).isLocallyConstant_apply.isClosed_fiber (y n)
  have hsub (m n : ℕ+) : U (m * n) ⊆ U n := by
    intro σ hσ
    have hx : x (m * n) ^ (m : ℕ) = x n := Subtype.ext (coe_val_mul_pow_eq_val s m n)
    have hy : y (m * n) ^ (m : ℕ) = y n := Subtype.ext (coe_val_mul_pow_eq_val t m n)
    simp only [U, Set.mem_ofPred_eq] at hσ ⊢
    rw [← hx, map_pow, hσ, hy]
  have hdir : Directed (· ⊇ ·) U := fun m n ↦
    ⟨m * n, mul_comm n m ▸ hsub n m, hsub m n⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    U hdir hne (fun n ↦ (hcl n).isCompact) hcl
  obtain ⟨τ, hτ⟩ := σ.exists_algEquiv_apply_algebraMap (Ω := Ω)
  refine ⟨τ, fun n ↦ ?_⟩
  have hn : σ (x n) = y n := Set.mem_iInter.mp hσ n
  exact (hτ (x n)).trans (congrArg (algebraMap A Ω) hn)

open Polynomial

/-- If every positive-degree binomial `X ^ n - a` is irreducible over `K`, a single
automorphism over `K` transports any two compatible systems of roots of `a`. -/
theorem exists_algEquiv_of_forall_irreducible [IsAlgClosed Ω] {a : K}
    (h : ∀ n : ℕ+, Irreducible (X ^ (n : ℕ) - C a)) {s t : compatibleRoots Ωˣ}
    (hs : (s.val 1 : Ω) = algebraMap K Ω a) (ht : (t.val 1 : Ω) = algebraMap K Ω a) :
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ n, σ (s.val n) = (t.val n : Ω) := by
  refine (exists_algEquiv_iff_forall_isConjRoot
    (K := K) (by rw [hs]; exact isAlgebraic_algebraMap a)).mpr fun n ↦ ?_
  have hmin (u : compatibleRoots Ωˣ) (hu : (u.val 1 : Ω) = algebraMap K Ω a) :
      minpoly K (u.val n : Ω) = X ^ (n : ℕ) - C a :=
    (minpoly.eq_of_irreducible_of_monic (h n)
      (by simp [hu]) (monic_X_pow_sub_C _ n.ne_zero)).symm
  exact isConjRoot_def.mpr ((hmin s hs).trans (hmin t ht).symm)

end TauCeti.compatibleRoots
