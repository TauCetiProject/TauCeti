/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.MaurerCartan
public import TauCeti.CategoryTheory.AInfinity.Additive
public import TauCeti.CategoryTheory.Graded.PretwistedStalk
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# The Maurer–Cartan equation for triangular pretwisted stalks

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
-/

public section

open scoped TensorProduct

namespace TauCeti.GradedLinearQuiver

open AdditiveEnlargement

universe u v w z

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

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
  let m := (A.additiveEnlargement.m (n + 1)).compLinearMap fun _ ↦ homInclusion X X
  refine (Submodule.mem_bot R).mp (Submodule.span_le.mpr ?_
    (m.map_mem_span_image_pi _ (m := x) hx))
  rintro _ ⟨y, hy, rfl⟩
  choose s t f hf a ha using fun k ↦ hy k (Set.mem_univ _)
  apply (Submodule.mem_bot R).mpr
  rw [← funext ha]
  simp only [m, MultilinearMap.compLinearMap_apply]
  by_cases hst : Fin.tail t = Fin.init s
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin (n + 2) → C, s = Fin.tail i ∧ t = Fin.init i :=
      ⟨Fin.cons (t 0) s, by simp, by rw [Fin.init_cons, ← hst, Fin.cons_self_tail]⟩
    refine (A.additiveEnlargement_m_homInclusion_inclusion_tmul (fun _ ↦ X) i f a).trans ?_
    simp [F.compFin_eq_zero hn i f hf]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hst
    exact A.additiveEnlargement_m_homInclusion_inclusion_tmul_eq_zero_of_ne
      (fun _ ↦ X) (fun _ ↦ X) s t f a k.castSucc k.succ rfl hk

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

end PretwistedStalk

end TauCeti.GradedLinearQuiver
