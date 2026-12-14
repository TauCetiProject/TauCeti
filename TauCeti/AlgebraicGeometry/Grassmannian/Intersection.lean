/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Prod
public import TauCeti.AlgebraicGeometry.Grassmannian.RankLocus
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Intersection of two varying subspaces

The intersection of two subspaces is the kernel of the diagonal map followed
by projection onto the quotient by their direct sum. This identifies a
determinantal condition on a product of Grassmannians with an upper bound
on the codimension of the intersection, including after extending scalars.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Scheme.IdealSheafData

namespace Module.Grassmannian

universe u v w

section Field

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {K : Type w} [Field K] [Algebra R K] {k l : ℕ}

/-- The diagonal rank condition on the direct sum bounds the codimension of the
intersection of the two subspaces. Only the space after scalar extension has to
be finite dimensional. -/
theorem rankLocus_prodBaseChange_diagonal_eq_bot_iff [FiniteDimensional K (K ⊗[R] M)]
    (N : G(k, K ⊗[R] M; K)) (P : G(l, K ⊗[R] M; K)) (s : ℕ) :
    (prodBaseChange N P).rankLocus (LinearMap.range
      ((LinearMap.id : M →ₗ[R] M).prod LinearMap.id)) s = ⊥ ↔
      finrank K (K ⊗[R] M) ≤ s + finrank K ↥(N.toSubmodule ⊓ P.toSubmodule) := by
  let δ := (LinearMap.id : M →ₗ[R] M).prod LinearMap.id
  let q := (prodBaseChange N P).toSubmodule.mkQ
  have hd (x : K ⊗[R] M) : prodRight R K K M M (δ.baseChange K x) = (x, x) := by
    induction x with
    | tmul a m => simp [δ]
    | add x y hx hy => simp [hx, hy]
  have hker : LinearMap.ker (q.comp (δ.baseChange K)) = N.toSubmodule ⊓ P.toSubmodule := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change (prodBaseChange N P).toSubmodule.mkQ _ = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_prodBaseChange_iff, hd]
    rfl
  have h := LinearMap.finrank_range_add_finrank_ker (q.comp (δ.baseChange K))
  rw [hker] at h
  rw [rankLocus_eq_bot_iff, ← LinearMap.range_baseChange, ← LinearMap.range_comp]
  change finrank K (LinearMap.range (q.comp (δ.baseChange K))) ≤ s ↔ _
  omega

end Field

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k l : ℕ}

/-- The closed condition on the product of Grassmannians that the intersection
of the two subspaces has codimension at most `s`, cut out by the minors of the
diagonal in the direct sum of the two universal quotients. -/
noncomputable def schemeIntersectionLocus (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    (k l s : ℕ) : (pullback (toSpec R M k) (toSpec R M l)).IdealSheafData :=
  (schemeRankLocus (k + l) (fun _ : Unit ↦ LinearMap.range
    ((LinearMap.id : M →ₗ[R] M).prod LinearMap.id)) (fun _ ↦ s)).comap (schemeProdHom R M M k l)

/-- Over a field the intersection locus classifies pairs satisfying the
corresponding intersection dimension bound. -/
theorem schemeIntersectionLocus_le_ker_lift_iff {K : Type u} [Field K] [Algebra R K]
    [FiniteDimensional K (K ⊗[R] M)] (N : G(k, K ⊗[R] M; K)) (P : G(l, K ⊗[R] M; K)) (s : ℕ) :
    schemeIntersectionLocus R M k l s ≤
      (pullback.lift (toSchemeHom N) (toSchemeHom P)
        ((toSchemeHom_toSpec N).trans (toSchemeHom_toSpec P).symm)).ker ↔
      finrank K (K ⊗[R] M) ≤ s + finrank K ↥(N.toSubmodule ⊓ P.toSubmodule) := by
  rw [schemeIntersectionLocus, ← le_map_iff_comap_le, map_ker,
    lift_toSchemeHom_comp_schemeProdHom, schemeRankLocus_le_ker_toSchemeHom_iff]
  exact ⟨fun h ↦ (rankLocus_prodBaseChange_diagonal_eq_bot_iff N P s).mp (h ()),
    fun h _ ↦ (rankLocus_prodBaseChange_diagonal_eq_bot_iff N P s).mpr h⟩

end Module.Grassmannian
