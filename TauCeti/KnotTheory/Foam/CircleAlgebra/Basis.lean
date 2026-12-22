/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Spanning
import TauCeti.KnotTheory.Foam.CircleAlgebra.Roots
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.SubsetEvaluation
import Mathlib.Logic.Equiv.Fintype

/-!
# The equivariant rectangular Schur basis

The prescribed Schur classes in the two-family Chern presentation form a basis over
`R[e₁, …, e_N]` for every commutative ring `R` and every `a ≤ N`. Thus the circle
algebra is finite free of rank `N.choose a`. The basis vectors have quantum degree
`2 * μ.card`.

Generation is supplied by `span_range_schur_eq_top`. For independence, split the
Chern classes into independent roots and permute those roots to evaluate the first
Chern family on every subset. Symmetric coefficient polynomials are unchanged.
The subset Schur evaluation theorem then kills every coefficient, and algebraic
independence of the elementary symmetric polynomials reflects this back to the
coefficient ring. No localization, flatness or characteristic assumption is needed.

The presentation and rectangular Schur classes follow H. Wu, *Equivariant colored
sl(N)-homology for links*, arXiv:1002.2662v2, §2.3. The independence argument uses
Macdonald's bialternant formula through `linearIndependent_subset_diagramSchurPoly`.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial Set.powersetCard

variable (R : Type*) [CommRing R]

private theorem exists_subset_evaluation (a b : ℕ)
    (S : Set.powersetCard (Fin (a + b)) a) :
    ∃ φ : CircleAlgebra R (a + b) a →ₐ[R] MvPolynomial (Fin (a + b)) R,
      (∀ p : MvPolynomial (Fin (a + b)) R,
        φ (algebraMap _ _ p) =
          aeval (fun r : Fin (a + b) ↦ esymm (Fin (a + b)) R (r.val + 1)) p) ∧
      ∀ μ : Set.Iic (YoungDiagram.rect a b),
        φ (schur R (a + b) a μ) =
          rename (ofFinEmbEquiv.symm S) (diagramSchurPoly a R μ) := by
  classical
  let e : Fin a ⊕ Fin (a + b - a) ≃ Fin (a + b) :=
    finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin a ↦ e (Sum.inl i)) (ofFinEmbEquiv.symm S)
    (e.injective.comp Sum.inl_injective) (ofFinEmbEquiv.symm S).injective
  let f := e.trans π
  let φ := (rename f).comp (rootMap R (a + b) a)
  have hf (i : Fin a) : f (Sum.inl i) = ofFinEmbEquiv.symm S i := hπ i
  refine ⟨φ, ?_, ?_⟩
  · intro p
    have heq : φ.comp (IsScalarTower.toAlgHom R
        (MvPolynomial (Fin (a + b)) R) (CircleAlgebra R (a + b) a)) =
        aeval (fun r : Fin (a + b) ↦ esymm (Fin (a + b)) R (r.val + 1)) := by
      ext r
      simp [φ, ← e_def, rename_esymm]
    exact AlgHom.congr_fun heq p
  · intro μ
    have hμ : μ.val.rowLen 0 ≤ a + b - a := by
      have := (YoungDiagram.le_rect_iff.mp μ.property).2
      omega
    simp only [φ, AlgHom.comp_apply, rootMap_schur R (a + b) a μ hμ,
      rename_rename]
    congr 1
    congr 1
    funext i
    exact hf i

/-- The prescribed rectangular Schur classes are independent over the full equivariant
coefficient ring, over an arbitrary commutative base ring. -/
theorem linearIndependent_schur (N a : ℕ) (ha : a ≤ N) :
    LinearIndependent (MvPolynomial (Fin N) R)
      (fun μ : Set.Iic (YoungDiagram.rect a (N - a)) ↦ schur R N a μ) := by
  classical
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  suffices h : LinearIndependent (MvPolynomial (Fin (a + b)) R)
      (fun μ : Set.Iic (YoungDiagram.rect a b) ↦ schur R (a + b) a μ) by
    exact h.comp (fun μ : Set.Iic (YoungDiagram.rect a (a + b - a)) ↦ ⟨μ.val, by
      simpa only [Nat.add_sub_cancel_left] using μ.property⟩)
      (fun _ _ hμν ↦ Subtype.ext
        (congrArg (fun ν : Set.Iic (YoungDiagram.rect a b) ↦ ν.val) hμν))
  apply Fintype.linearIndependent_iff.mpr
  intro p hp μ
  have hev : ∑ ν : Set.Iic (YoungDiagram.rect a b),
      aeval (fun r : Fin (a + b) ↦ esymm (Fin (a + b)) R (r.val + 1)) (p ν) •
        (fun S : Set.powersetCard (Fin (a + b)) a ↦
          rename (ofFinEmbEquiv.symm S) (diagramSchurPoly a R ν)) = 0 := by
    apply funext
    intro S
    obtain ⟨φ, hcoeff, hschur⟩ := exists_subset_evaluation R a b S
    have hterm (ν : Set.Iic (YoungDiagram.rect a b)) :
        φ (p ν • schur R (a + b) a ν) =
          aeval (fun r : Fin (a + b) ↦ esymm (Fin (a + b)) R (r.val + 1)) (p ν) *
            rename (ofFinEmbEquiv.symm S) (diagramSchurPoly a R ν) := by
      calc
        φ (p ν • schur R (a + b) a ν) =
            φ (algebraMap _ _ (p ν) * schur R (a + b) a ν) :=
          congrArg φ (Algebra.smul_def (R := MvPolynomial (Fin (a + b)) R)
            (A := CircleAlgebra R (a + b) a) (p ν) (schur R (a + b) a ν))
        _ = _ := by rw [map_mul, hcoeff, hschur]
    have h := congrArg φ hp
    simpa only [map_sum, hterm, map_zero, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using h
  have hz := Fintype.linearIndependent_iff.mp
    (linearIndependent_subset_diagramSchurPoly R a b) _ hev μ
  exact (algebraicIndependent_iff_injective_aeval.mp
    (algebraicIndependent_esymm R (σ := Fin (a + b)) (n := a + b) (by simp)))
      (hz.trans (map_zero _).symm)

/-- The rectangular Schur basis of the equivariant circle algebra. Its coefficients lie
in the full polynomial parameter ring, without extending the base ring. -/
def schurBasis (N a : ℕ) (ha : a ≤ N) :
    Module.Basis (Set.Iic (YoungDiagram.rect a (N - a)))
      (MvPolynomial (Fin N) R) (CircleAlgebra R N a) :=
  Module.Basis.mk (linearIndependent_schur R N a ha)
    (span_range_schur_eq_top R N a ha).ge

/-- The basis vectors are the specified dual Jacobi–Trudi classes. -/
@[simp] theorem schurBasis_apply (N a : ℕ) (ha : a ≤ N)
    (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    schurBasis R N a ha μ = schur R N a μ := by
  simp [schurBasis]

/-- The Schur basis has the expected quantum degrees. -/
theorem schurBasis_mem_grading (N a : ℕ) (ha : a ≤ N)
    (μ : Set.Iic (YoungDiagram.rect a (N - a))) :
    schurBasis R N a ha μ ∈ grading R N a (2 * (μ.val.card : ℤ)) := by
  rw [schurBasis_apply]
  exact schur_mem_grading R N a μ (YoungDiagram.le_rect_iff.mp μ.property).2

/-- The equivariant circle algebra is free over its polynomial coefficient ring. -/
instance (N a : ℕ) [ha : Fact (a ≤ N)] :
    Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N a) :=
  Module.Free.of_basis (schurBasis R N a ha.out)

/-- Over a nontrivial base ring the rank of the circle algebra is the number of
rectangular Young diagrams, namely the binomial coefficient. -/
theorem finrank_eq_choose [Nontrivial R] (N a : ℕ) (ha : a ≤ N) :
    Module.finrank (MvPolynomial (Fin N) R) (CircleAlgebra R N a) = N.choose a := by
  rw [Module.finrank_eq_card_basis (schurBasis R N a ha), ← Nat.card_eq_fintype_card,
    YoungDiagram.natCard_le_rect, Nat.add_sub_of_le ha]

end TauCeti.CircleAlgebra
