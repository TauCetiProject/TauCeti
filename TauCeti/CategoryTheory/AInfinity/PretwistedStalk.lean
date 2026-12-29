/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.MaurerCartan.ArityTwist
public import TauCeti.CategoryTheory.AInfinity.Additive
public import TauCeti.CategoryTheory.Graded.PretwistedStalk

/-!
# The Maurer–Cartan equation and twisting for triangular pretwisted stalks

In Koenig–Külshammer–Ovsienko, *Quasi-hereditary algebras, exact Borel subalgebras,
A-infinity-categories and boxes*, §5.2 (arXiv:1305.2315), triangularity (TM1) makes
the sum in (TM2) finite. For a filtration of length `N`, every operation on `n ≥ N`
endomorphisms lowering that same filtration vanishes, with no restriction on their
degrees. Taking all inputs equal to the twist gives the cutoff without a splitting.

We use the operations of `TauCeti.AInfinityCategory.additiveEnlargement` and the
unsuspended signs of Keller, *Introduction to A-infinity algebras and modules*, §7.6,
equation (7.1). Thus `TauCeti.AInfinityAlgebra.maurerCartanSum` at cutoff `N` tests
(TM2). For lengths two and three the equations on the stalk are respectively
`d α = 0` and `d α = α ∘ α`.

For the mixed operations preceding Lemma 5.3 of Koenig–Külshammer–Ovsienko, apply the
bound in each of the `n + 1` gaps in a word of length `n`. A nonempty block of at least
`N` consecutive lowering maps has zero composite even with arbitrary inputs on either side.
Thus the suspended operations of `TauCeti.AInfinityAlgebra.arityTwist` involve at most
`(n + 1) * (N - 1)` insertions. We twist the total morphism algebra at the single object
supporting the stalk.
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedLinearQuiver

open AdditiveEnlargement

universe u v w z

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- A nonempty consecutive block of at least `N` inputs lowering a common filtration
kills the operation. Inputs in the block may differ and have arbitrary degrees. -/
theorem AdditiveEnlargement.Filtration.m_eq_zero_of_mem_span_lowering_block
    {X : AdditiveEnlargement.{u, w, z} R C} {N : ℕ} (F : Filtration X N)
    (A : AInfinityCategory R C) {n d : ℕ} (hd : N ≤ d + 1) (p : ℕ) (hp : p + (d + 1) ≤ n)
    (x : Fin n → TotalHom R (AdditiveEnlargement.{u, w, z} R C))
    (hx : ∀ k : Fin (d + 1), ∃ y ∈ Submodule.span R
      {t | ∃ (i j : C) (f : X.obj i →ₗ[R] X.obj j), f ∈ F.lowering i j ∧
        ∃ a : homModule (R := R) i j, inclusion X X i j (f ⊗ₜ[R] a) = t},
      homInclusion X X y = x ((k.natAdd p).castLE hp)) :
    A.additiveEnlargement.m n x = 0 :=
  A.additiveEnlargement_m_eq_zero_of_compFin_eq_zero p hp (fun _ ↦ X)
    (fun _ i j ↦ F.lowering i j) (F.compFin_eq_zero hd) x hx

/-- An operation on at least `N` endomorphisms vanishes if every input is spanned by
elementary tensors whose multiplicity maps lower the same filtration of length `N`. -/
theorem AdditiveEnlargement.Filtration.m_eq_zero_of_mem_span_lowering
    {X : AdditiveEnlargement.{u, w, z} R C} {N : ℕ} (F : Filtration X N)
    (A : AInfinityCategory R C) {n : ℕ} (hn : N ≤ n)
    (x : Fin n → homModule (R := R) X X)
    (hx : ∀ k, x k ∈ Submodule.span R
      {t | ∃ (i j : C) (f : X.obj i →ₗ[R] X.obj j), f ∈ F.lowering i j ∧
        ∃ a : homModule (R := R) i j, inclusion X X i j (f ⊗ₜ[R] a) = t}) :
    A.additiveEnlargement.m n (fun k ↦ homInclusion X X (x k)) = 0 := by
  obtain _ | n := n
  · simp
  exact F.m_eq_zero_of_mem_span_lowering_block A hn 0 (by simp) _ fun _ ↦ ⟨_, hx _, rfl⟩

namespace PretwistedStalk

variable {P : PretwistedStalk.{u, v, w, z} R C} {N : ℕ} {F : Filtration P.obj N}

/-- Every operation on at least `N` copies of a twist lowering a filtration of length
`N` vanishes in the total morphism algebra of the additive enlargement. -/
theorem IsTriangularWith.m_twist_eq_zero (h : P.IsTriangularWith F)
    (A : AInfinityCategory R C) (n : ℕ) (hn : N ≤ n) :
    A.additiveEnlargement.m n (fun _ ↦ homInclusion P.obj P.obj P.twist) = 0 :=
  F.m_eq_zero_of_mem_span_lowering A hn (fun _ ↦ P.twist)
    (fun _ ↦ (P.isTriangularWith_iff_mem_span F).mp h)

/-- For any filtration witnessing triangularity, (TM2) is equivalent to the vanishing
of the signed Maurer–Cartan sum over arities strictly below its length. -/
theorem IsTriangularWith.isMaurerCartan_iff (h : P.IsTriangularWith F)
    (A : AInfinityCategory R C) :
    A.additiveEnlargement.IsMaurerCartan (homInclusion P.obj P.obj P.twist) ↔
      A.additiveEnlargement.maurerCartanSum (homInclusion P.obj P.obj P.twist) N = 0 := by
  rw [AInfinityAlgebra.isMaurerCartan_iff (h.m_twist_eq_zero A), A.additiveEnlargement.grading_eq,
    homInclusion_mem_totalGrading_piece_iff, and_iff_right P.twist_mem_piece_one]

/-- With a two-step filtration, (TM2) says that the twist is closed. -/
theorem IsTriangularWith.isMaurerCartan_iff_homDifferential_eq_zero
    {F : Filtration P.obj 2} (h : P.IsTriangularWith F) (A : AInfinityCategory R C) :
    A.additiveEnlargement.IsMaurerCartan (homInclusion P.obj P.obj P.twist) ↔
      A.additiveEnlargement.homDifferential P.obj P.obj P.twist = 0 := by
  rw [h.isMaurerCartan_iff A, ← (homInclusion_injective (R := R) P.obj P.obj).eq_iff]
  simp [AInfinityCategory.homInclusion_homDifferential, Matrix.vec_single_eq_const]

/-- With a three-step filtration, (TM2) says that the differential of the twist is
its square, even when the category has nonzero higher operations. -/
theorem IsTriangularWith.isMaurerCartan_iff_homDifferential_eq_comp
    {F : Filtration P.obj 3} (h : P.IsTriangularWith F) (A : AInfinityCategory R C) :
    A.additiveEnlargement.IsMaurerCartan (homInclusion P.obj P.obj P.twist) ↔
      A.additiveEnlargement.homDifferential P.obj P.obj P.twist =
        A.additiveEnlargement.comp P.obj P.obj P.obj P.twist P.twist := by
  rw [h.isMaurerCartan_iff A, ← (homInclusion_injective (R := R) P.obj P.obj).eq_iff]
  simp [AInfinityCategory.homInclusion_homDifferential, AInfinityCategory.homInclusion_comp,
    Matrix.vec_single_eq_const, Matrix.vecCons_const, ← sub_eq_add_neg, sub_eq_zero]

/-- Only the first `(n + 1) * (N - 1) + 1` terms of the insertion sum can contribute
at positive arity `n`. This holds before imposing the Maurer–Cartan equation. -/
theorem IsTriangularWith.isArityInsertionBound (h : P.IsTriangularWith F)
    (A : AInfinityCategory R C) :
    A.additiveEnlargement.IsArityInsertionBound (homInclusion P.obj P.obj P.twist)
      (fun n ↦ (n + 1) * (N - 1) + 1) := by
  refine AInfinityAlgebra.isArityInsertionBound_of_m_eq_zero_of_block (d := 1) ?_ ?_
  · rw [A.additiveEnlargement.grading_eq, homInclusion_mem_totalGrading_piece_iff]
    exact P.twist_mem_piece_one
  · intro n x p hp hx
    refine F.m_eq_zero_of_mem_span_lowering_block A (by omega) p hp x fun k ↦ ?_
    exact ⟨P.twist, (P.isTriangularWith_iff_mem_span F).mp h,
      (hx _ (Nat.le_add_right p k.val) (Nat.add_lt_add_left k.isLt p)).symm⟩

variable (A : AInfinityCategory R C)

/-- Twist the total morphism algebra of the additive enlargement at a triangular stalk
satisfying the finite Maurer–Cartan equation. -/
noncomputable def IsTriangularWith.twistedAlgebra (h : P.IsTriangularWith F)
    (hMC : A.additiveEnlargement.maurerCartanSum (homInclusion P.obj P.obj P.twist) N = 0) :
    AInfinityAlgebra R (TotalHom R (AdditiveEnlargement.{u, w, z} R C)) :=
  A.additiveEnlargement.arityTwist _ ((h.isMaurerCartan_iff A).mpr hMC)
    _ (h.isArityInsertionBound A)

/-- The stalk twist agrees with the arity twist for any valid family of insertion cutoffs,
including cutoffs sharper than those supplied by the filtration. -/
theorem IsTriangularWith.twistedAlgebra_eq_arityTwist (h : P.IsTriangularWith F)
    (hMC : A.additiveEnlargement.maurerCartanSum (homInclusion P.obj P.obj P.twist) N = 0)
    {U : ℕ → ℕ}
    (g : A.additiveEnlargement.IsArityInsertionBound (homInclusion P.obj P.obj P.twist) U) :
    h.twistedAlgebra A hMC =
      A.additiveEnlargement.arityTwist _ ((h.isMaurerCartan_iff A).mpr hMC) U g := by
  rw [twistedAlgebra]
  exact AInfinityAlgebra.arityTwist_eq_arityTwist _ (h.isArityInsertionBound A) g

/-- The twist preserves the total grading. -/
@[simp]
theorem IsTriangularWith.twistedAlgebra_grading (h : P.IsTriangularWith F)
    (hMC : A.additiveEnlargement.maurerCartanSum (homInclusion P.obj P.obj P.twist) N = 0) :
    (h.twistedAlgebra A hMC).grading = totalGrading R (AdditiveEnlargement.{u, w, z} R C) := by
  rw [twistedAlgebra, AInfinityAlgebra.arityTwist_grading, A.additiveEnlargement.grading_eq]

/-- At each positive length the suspended operation is the finite sum over insertion counts. -/
theorem IsTriangularWith.twistedAlgebra_taylor_of (h : P.IsTriangularWith F)
    (hMC : A.additiveEnlargement.maurerCartanSum (homInclusion P.obj P.obj P.twist) N = 0)
    (n : {n : ℕ // 0 < n})
    (x : TensorPower R n.val (TotalHom R (AdditiveEnlargement.{u, w, z} R C))) :
    (h.twistedAlgebra A hMC).taylor (ReducedTensorWords.of R _ n x) =
      ∑ t ∈ Finset.range ((n.val + 1) * (N - 1) + 1),
        A.additiveEnlargement.insertionTaylor (homInclusion P.obj P.obj P.twist) t
          (TensorWords.of R _ n.val x) := by
  rw [twistedAlgebra, AInfinityAlgebra.arityTwist_taylor, AInfinityAlgebra.arityTwistTaylor_of]

/-- Any two filtrations witnessing triangularity yield the same twisted algebra.
It suffices to check the Maurer–Cartan equation for the first filtration. -/
theorem IsTriangularWith.twistedAlgebra_eq {M : ℕ} {G : Filtration P.obj M}
    (h : P.IsTriangularWith F) (g : P.IsTriangularWith G)
    (hMC : A.additiveEnlargement.maurerCartanSum (homInclusion P.obj P.obj P.twist) N = 0) :
    h.twistedAlgebra A hMC =
      g.twistedAlgebra A ((g.isMaurerCartan_iff A).mp ((h.isMaurerCartan_iff A).mpr hMC)) := by
  rw [h.twistedAlgebra_eq_arityTwist A hMC (g.isArityInsertionBound A), twistedAlgebra]

end PretwistedStalk

end TauCeti.GradedLinearQuiver
