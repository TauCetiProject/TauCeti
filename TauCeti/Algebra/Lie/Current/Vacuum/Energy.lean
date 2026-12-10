/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Grading
public import TauCeti.Algebra.Lie.Current.Vacuum.VectorField
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Finite energy eigenspaces of the affine vacuum module

The creation degree of a negative mode x(-n-1) is n+1. The native PBW degree piece is
exactly the eigenspace of the vacuum degree operator with that natural eigenvalue.
Each energy piece is finite-dimensional when the Lie algebra is finite-dimensional: peeling
a creation word into a negative mode and a shorter word yields the native bilinear-image
strong induction. This follows the same source degSpan_fg and eigenspace_finiteDimensional.

The proof follows Fedor Popov's `VOA/Foundations/AffineLie.lean`,
`vacuumRho_ell0_negWord_eq` and `eigenspace_eq_degSpan`, revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. The source ell0 is t∂t; the native degree
operator is its negative. Leonardo Rastelli supplied the informal mathematics.
-/

public section
noncomputable section

open scoped LaurentSeries TensorProduct VertexOperator DirectSum
open LieAlgebra LieModule.Cohomology

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "V" => VacuumModule Φ hΦ hΦs a
local notation "G" => vacuumDegreePiece Φ hΦ hΦs a

/-- The bilinear negative-current action used to bound one energy piece. -/
private def negativeCurrentAction (n : ℕ) : L →ₗ[K] V →ₗ[K] V :=
  (envelopingAction (M := V) Φ hΦ hΦs a).comp
    (TensorProduct.mk K _ _ (HahnSeries.single (-(n : ℤ) - 1) (1 : K)))

omit [CharZero K] in
/-- A degree piece is bounded by finitely many creation images of smaller pieces. -/
private theorem vacuumDegreePiece_le_negativeCurrentImages (d : ℕ) :
    G d ≤ K ∙ vacuum Φ hΦ hΦs a ⊔
      ⨆ n : Fin d, Submodule.map₂ (negativeCurrentAction Φ hΦ hΦs a n) ⊤
        (G (d - 1 - (n : ℕ))) := by
  refine vacuumDegreePiece_induction Φ hΦ hΦs a
    (fun k ↦ K ∙ vacuum Φ hΦ hΦs a ⊔
      ⨆ n : Fin k, Submodule.map₂ (negativeCurrentAction Φ hΦ hΦs a n) ⊤
        (G (k - 1 - (n : ℕ)))) ?_ ?_ d
  · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · intro n k x v hv _
    apply Submodule.mem_sup_right
    apply Submodule.mem_iSup_of_mem ⟨n, by omega⟩
    have heq : n + 1 + k - 1 - n = k := by omega
    rw [heq]
    have hx : x ∈ (⊤ : Submodule K L) := Submodule.mem_top
    simpa only [negativeCurrentAction, LinearMap.comp_apply, TensorProduct.mk_apply,
      envelopingAction_apply] using
      (Submodule.apply_mem_map₂ (negativeCurrentAction Φ hΦ hΦs a n)
        hx hv)

omit [CharZero K] in
/-- Every energy piece of a finite-dimensional affine current algebra is finitely generated. -/
private theorem vacuumDegreePiece_fg [FiniteDimensional K L] (d : ℕ) : (G d).FG := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      have hbound := vacuumDegreePiece_le_negativeCurrentImages Φ hΦ hΦs a d
      have hrhs : (K ∙ vacuum Φ hΦ hΦs a ⊔
          ⨆ n : Fin d, Submodule.map₂ (negativeCurrentAction Φ hΦ hΦs a n) ⊤
            (G (d - 1 - (n : ℕ)))).FG := by
        refine Submodule.FG.sup (Submodule.fg_span_singleton _) ?_
        refine Submodule.fg_iSup _ fun n ↦ Submodule.FG.map₂ _ ?_ (ih _ (by omega))
        exact (Submodule.fg_iff_finiteDimensional _).mpr inferInstance
      rw [Submodule.fg_iff_finiteDimensional] at hrhs ⊢
      have := hrhs
      exact Submodule.finiteDimensional_of_le hbound

omit [CharZero K] in
/-- Every natural energy piece of the affine vacuum module is finite-dimensional. -/
instance finiteDimensional_vacuumDegreePiece [FiniteDimensional K L] (d : ℕ) :
    FiniteDimensional K (G d) :=
  (Submodule.fg_iff_finiteDimensional _).mp (vacuumDegreePiece_fg Φ hΦ hΦs a d)

/-- Every degree-operator eigenspace is finite-dimensional, including the zero off-spectrum ones. -/
instance finiteDimensional_eigenspace_vacuumDegreeOperator [FiniteDimensional K L] (μ : K) :
    FiniteDimensional K ((vacuumDegreeOperator Φ hΦ hΦs a).eigenspace μ) := by
  by_cases h : ∃ n : ℕ, μ = (n : K)
  · obtain ⟨n, rfl⟩ := h
    rw [← vacuumDegreePiece_eq_eigenspace]
    exact finiteDimensional_vacuumDegreePiece Φ hΦ hΦs a n
  · rw [eigenspace_vacuumDegreeOperator_eq_bot Φ hΦ hΦs a
      (fun n hn ↦ h ⟨n, hn.symm⟩)]
    infer_instance

end TauCeti.CurrentAlgebra
