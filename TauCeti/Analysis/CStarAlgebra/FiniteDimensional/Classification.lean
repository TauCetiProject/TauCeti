/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Category.Karoubi
import TauCeti.Analysis.CStarAlgebra.Category.Simple.EndMatrix
import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.Unit
import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Pi
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
import TauCeti.Analysis.CStarAlgebra.Module.Category.Basic
import TauCeti.CategoryTheory.Dagger.Functor

/-!
# Finite-dimensional C⋆-algebras are direct sums of matrix algebras

Every finite-dimensional complex C⋆-algebra `A` is isomorphic, as a star algebra, to a finite
product of matrix algebras `M_{n i}(ℂ)` with every `n i` positive
(`TauCeti.CStarAlgebra.exists_nonempty_starAlgEquiv_pi_cstarMatrix`). A unit is not assumed: it
exists by `TauCeti.CStarAlgebra.isUnital_of_finiteDimensional`. The zero algebra is the product over
the empty family.

The proof takes the result from C⋆-categories. The algebra `A` acts on itself by left
multiplication, and as `A` has a unit this identifies `A` with the endomorphism algebra of the
right Hilbert module `A`. The dagger Karoubi envelope of the C⋆-category of Hilbert modules has
unitary splittings, so there the module is an orthogonal sum of objects with scalar endomorphisms,
and `TauCeti.CStarCategory.exists_nonempty_end_starAlgEquiv_pi_cstarMatrix` applies.

By the dimension formula and the commutativity criterion of
`TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Pi`, a commutative finite-dimensional C⋆-algebra is
`ℂ^d`, with `d` its dimension (`TauCeti.CStarAlgebra.nonempty_starAlgEquiv_pi_of_mul_comm`). If it
embeds in `M_n(ℂ)`, then `d ≤ n`
(`TauCeti.CStarAlgebra.finrank_le_card_of_mul_comm_of_injective`).
-/

public section

open CategoryTheory Module

namespace TauCeti.CStarAlgebra

section Classification

variable {A : Type*} [NonUnitalCStarAlgebra A] [FiniteDimensional ℂ A]

/-- A finite-dimensional C⋆-algebra is the algebra of adjointable operators on itself, as a right
Hilbert module. -/
private theorem bijective_mulLeftStarHom [PartialOrder A] [StarOrderedRing A] :
    Function.Bijective (AdjointableMap.mulLeftStarHom A) := by
  obtain ⟨e, he⟩ := (isUnital_of_finiteDimensional A).isUnital
  rw [AdjointableMap.coe_mulLeftStarHom]
  exact ⟨AdjointableMap.mulLeft_injective,
    AdjointableMap.mulLeft_surjective_of_forall_mul_eq fun a ↦ (he a).1⟩

variable (A) in
/-- **Finite-dimensional C⋆-algebras are direct sums of matrix algebras.** Every finite-dimensional
C⋆-algebra over `ℂ` is isomorphic, as a star algebra, to a finite product of matrix algebras of
positive sizes. The product is empty for the zero algebra. -/
theorem exists_nonempty_starAlgEquiv_pi_cstarMatrix :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, 0 < n i) ∧
      Nonempty (A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (Fin (n i)) (Fin (n i)) ℂ) := by
  let := _root_.CStarAlgebra.spectralOrder A
  have := _root_.CStarAlgebra.spectralOrderedRing A
  let X := HilbertModuleCat.of Aᵐᵒᵖ A
  let Y := (toDaggerKaroubi (HilbertModuleCat Aᵐᵒᵖ)).obj X
  let e : A ≃⋆ₐ[ℂ] End Y :=
    ((StarAlgEquiv.ofBijective _ bijective_mulLeftStarHom).trans X.endStarAlgEquiv.symm).trans
      ((toDaggerKaroubi (HilbertModuleCat Aᵐᵒᵖ)).mapEndStarAlgEquiv ℂ X)
  have : FiniteDimensional ℂ (Y ⟶ Y) := by
    let f : A →ₗ[ℂ] (Y ⟶ Y) :=
      { toFun a := (e a).asHom
        map_add' a b := by simp
        map_smul' c a := by simp }
    exact Module.Finite.of_surjective f fun g ↦ ⟨e.symm (.of g), by simp [f]⟩
  obtain ⟨κ, _, t, -, -, hpos, -, ⟨f⟩⟩ :=
    CStarCategory.exists_nonempty_end_starAlgEquiv_pi_cstarMatrix Y
  let σ := Fintype.equivFin κ
  exact ⟨Fintype.card κ, fun i ↦ finrank ℂ (t (σ.symm i) ⟶ Y), fun i ↦ hpos _,
    ⟨(e.trans f).trans <| .ofAlgEquiv (AlgEquiv.piCongrLeft' ℂ _ σ) fun x ↦ by
      ext i : 1
      simp only [AlgEquiv.piCongrLeft'_apply, Equiv.piCongrLeft'_apply, Pi.star_apply]⟩⟩

end Classification

section Commutative

variable {A : Type*} [NonUnitalCStarAlgebra A] [FiniteDimensional ℂ A]

/-- **Commutative finite-dimensional C⋆-algebras.** A commutative C⋆-algebra of finite dimension `d`
is isomorphic, as a star algebra, to `ℂ^d`. -/
theorem nonempty_starAlgEquiv_pi_of_mul_comm (h : ∀ a b : A, a * b = b * a) :
    Nonempty (A ≃⋆ₐ[ℂ] (Fin (finrank ℂ A) → ℂ)) := by
  obtain ⟨k, n, hn, ⟨e⟩⟩ := exists_nonempty_starAlgEquiv_pi_cstarMatrix A
  have hs := e.forall_mul_comm_iff_forall_subsingleton.1 h
  obtain rfl : n = fun _ ↦ 1 := funext fun i ↦
    le_antisymm (by simpa using Fintype.card_le_one_iff_subsingleton.2 (hs i)) (hn i)
  have hd : finrank ℂ A = k := by simp [e.finrank_eq_sum_card_sq]
  rw [hd]
  exact ⟨e.trans (.piCongrRight fun _ ↦ (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm)⟩

omit [FiniteDimensional ℂ A] in
/-- A commutative C⋆-algebra which embeds in `M_n(ℂ)` has dimension at most `n`. The embedding need
not preserve the unit or the adjoint. -/
theorem finrank_le_card_of_mul_comm_of_injective {n : Type*} [Fintype n]
    (h : ∀ a b : A, a * b = b * a) (f : A →ₙₐ[ℂ] CStarMatrix n n ℂ) (hf : Function.Injective f) :
    finrank ℂ A ≤ Fintype.card n := by
  have : FiniteDimensional ℂ A := .of_injective (LinearMap.ofClass f) hf
  obtain ⟨k, m, -, ⟨e⟩⟩ := exists_nonempty_starAlgEquiv_pi_cstarMatrix A
  have hs := e.forall_mul_comm_iff_forall_subsingleton.1 h
  -- Every block has size at most one, so its dimension is at most its size.
  rw [e.finrank_eq_sum_card_sq]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (e.sum_card_le_card_of_injective f hf)
  have := Fintype.card_le_one_iff_subsingleton.2 (hs i)
  nlinarith

end Commutative

end TauCeti.CStarAlgebra
