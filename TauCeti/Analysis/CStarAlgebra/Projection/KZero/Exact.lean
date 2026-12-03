/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
import TauCeti.Analysis.CStarAlgebra.Unitary.Lift

/-!
# Half-exactness of `K₀`

Let `0 → J → A → Q → 0` be an extension of C⋆-algebras, possibly without unit: a surjective star
homomorphism `π : A → Q` and an injective star homomorphism `ι : J → A` with
`Function.Exact ι π`, that is with image `ker π`. This file proves that the sequence
`K₀(J) → K₀(A) → K₀(Q)` of `K₀`-groups (`TauCeti.UnitizationKZero`) is exact at `K₀(A)`
(`TauCeti.UnitizationKZero.range_map_eq_ker_map`). Only `A` and `Q` need to be C⋆-algebras: `J`
may be any complex star algebra, since only its image `ι(J) = ker π` enters.

The composite vanishes because `π ∘ ι = 0` (`TauCeti.UnitizationKZero.map_comp_map_eq_zero`).
Conversely, let `x ∈ K₀(A)` be killed by `π`. Write `x = [e] - [1ₗ]` for a projection `e` over the
unitization `A⁺`. Its image `[π⁺(e)] - [1ₗ]` vanishes in `K₀(Q⁺)`, so `π⁺(e) ⊕ 1ₖ` and `1ₗ ⊕ 1ₖ`
are Murray–von Neumann equivalent for some `k`. With `E = e ⊕ 1ₖ`, a self-adjoint unitary `w` over
`Q⁺` conjugates `π⁺(E) ⊕ 0` to the scalar projection `0 ⊕ 1`. It lifts to a unitary `W` over `A⁺`
(`IsSelfAdjoint.exists_mem_unitary_matrix_map_eq`), and the projection `W (E ⊕ 0) W⋆` has the
class of `E` and is a scalar matrix modulo `ker π = ι(J)`. So it is the image of a projection `G`
over `J⁺`, and `x` is the image of `[G] - [0 ⊕ 1]` in `K₀(J)`.

## Main statements

* `TauCeti.UnitizationKZero.range_map_eq_ker_map`: for an extension, `K₀(J) → K₀(A) → K₀(Q)` is
  exact at `K₀(A)`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Proposition 4.3.2.
-/

public section

open Matrix Algebra

namespace TauCeti

namespace UnitizationKZero

variable {J A Q : Type*} [NonUnitalSemiring J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] [StarModule ℂ J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q]

/-- **Lifting step.** If `E` is a matrix projection over `A⁺` and `π⁺(E)` is Murray–von Neumann
equivalent to an identity matrix, then `E` is equivalent to a projection `q` over `A⁺` whose entries
are scalars modulo `ker π`: a self-adjoint unitary over `Q⁺` conjugating `π⁺(E) ⊕ 0` to the scalar
projection `0 ⊕ 1` lifts to a unitary `W` over `A⁺`, and `q = W (E ⊕ 0) W⋆`. -/
private theorem exists_isMurrayVonNeumannEquivalent_map_starMap_eq {π : A →⋆ₙₐ[ℂ] Q}
    (hπ : Function.Surjective π) {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {E : Matrix m m (Unitization ℂ A)} (hE : IsStarProjection E)
    (h : IsMurrayVonNeumannEquivalent (E.map (Unitization.starMap π))
      (1 : Matrix n n (Unitization ℂ Q))) :
    ∃ q : Matrix (m ⊕ n) (m ⊕ n) (Unitization ℂ A), IsMurrayVonNeumannEquivalent E q ∧
      ∀ i j, π (q i j).snd = 0 := by
  classical
  obtain ⟨w, hwsa, hwu, hw⟩ := h.exists_isSelfAdjoint_mem_unitary_mul_fromBlocks_mul_star
  obtain ⟨W, hW, hWw⟩ := hwsa.exists_mem_unitary_matrix_map_eq (Unitization.starMap π)
    (Unitization.starMap_surjective hπ) hwu
  have hP : IsStarProjection (fromBlocks E 0 0 (0 : Matrix n n (Unitization ℂ A))) :=
    hE.fromBlocks_zero₁₂_zero₂₁ (.zero _)
  refine ⟨W * fromBlocks E 0 0 0 * star W, hE.isMurrayVonNeumannEquivalent_fromBlocks_zero.trans
    (hP.isMurrayVonNeumannEquivalent_mul_mul_star hW), fun i j ↦ ?_⟩
  -- `π⁺(q) = w (π⁺(E) ⊕ 0) w⋆ = 0 ⊕ 1`, whose entries have zero component in `Q`.
  have hqπ : (W * fromBlocks E 0 0 0 * star W).map (Unitization.starMap π) =
      fromBlocks 0 0 0 1 := by
    rw [← hw, ← hWw, Matrix.map_mul, Matrix.map_mul, star_eq_conjTranspose,
      star_eq_conjTranspose, conjTranspose_map _ (map_star _)]
    simp [fromBlocks_map]
  have hij := congrArg (fun u : Unitization ℂ Q ↦ u.snd) (congr_fun₂ hqπ i j)
  rw [Matrix.map_apply, Unitization.snd_starMap] at hij
  rw [hij]
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, apply_ite]

omit [StarModule ℂ J] in
/-- **Pulling back to the ideal.** For an extension, a matrix projection `q` over `A⁺` whose entries
have components in `A` killed by `π` is the entrywise image under `ι⁺` of a matrix projection over
`J⁺`. -/
private theorem exists_isStarProjection_map_starMap_eq {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q}
    (hι : Function.Injective ι) (h : Function.Exact ι π) {m : Type*} [Fintype m]
    {q : Matrix m m (Unitization ℂ A)} (hq : IsStarProjection q)
    (hqπ : ∀ i j, π (q i j).snd = 0) :
    ∃ G : Matrix m m (Unitization ℂ J), IsStarProjection G ∧
      G.map (Unitization.starMap ι) = q := by
  -- Each entry `q i j = (r, a)` has `a = ι j'`, so it is `ι⁺ (r, j')`.
  have hlift (i j : m) : ∃ y, Unitization.starMap ι y = q i j := by
    obtain ⟨j', hj'⟩ := (h (q i j).snd).1 (hqπ i j)
    exact ⟨Unitization.inl (q i j).fst + (j' : Unitization ℂ J),
      Unitization.ext (by simp) (by simp [hj'])⟩
  choose G hG using hlift
  have hGq : (Matrix.of G).map (Unitization.starMap ι) = q := Matrix.ext hG
  -- `ι⁺` is injective, so `G` inherits the projection identities of `q`.
  have hinj := Matrix.map_injective (m := m) (n := m) (Unitization.starMap_injective hι)
  refine ⟨Matrix.of G, ⟨hinj ?_, hinj ?_⟩, hGq⟩
  · dsimp only
    rw [Matrix.map_mul, hGq, hq.isIdempotentElem.eq]
  · dsimp only
    rw [star_eq_conjTranspose, conjTranspose_map _ (map_star _), hGq, ← star_eq_conjTranspose,
      hq.isSelfAdjoint.star_eq]

/-- **Half-exactness of `K₀`.** For an extension `0 → J → A → Q → 0`, given by a surjective star
homomorphism `π` of C⋆-algebras and an injective star homomorphism `ι` with
`Function.Exact ι π`, the sequence `K₀(J) → K₀(A) → K₀(Q)` is exact at `K₀(A)`. -/
theorem range_map_eq_ker_map {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    (map ι).range = (map π).ker := by
  refine le_antisymm ((AddMonoidHom.range_le_ker_iff _ _).2
    (map_comp_map_eq_zero (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero))) fun x hx ↦ ?_
  -- Write `x = [e] - [1ₗ]` for a projection `e` over `A⁺`. Its image vanishes, so
  -- `π⁺(e) ⊕ 1ₖ ∼ 1ₗ ⊕ 1ₖ` for some `k`.
  obtain ⟨k, e, he, l, hxe⟩ :=
    ProjectionKZero.exists_eq_sub_one (x : ProjectionKZero (Unitization ℂ A))
  have hx' : ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap π))
      (x : ProjectionKZero (Unitization ℂ A)) = 0 := by
    rw [← coe_map, AddMonoidHom.mem_ker.1 hx, ZeroMemClass.coe_zero]
  rw [hxe, map_sub, ProjectionKZero.map_of_mk, ProjectionKZero.map_of_mk, sub_eq_zero,
    ProjectionKZero.of_mk_eq_of_mk_iff_exists_one] at hx'
  obtain ⟨k', hk'⟩ := hx'
  -- So `E = e ⊕ 1ₖ` has `π⁺(E) ∼ 1`, and `E` is equivalent to a projection `q` over `A⁺` which is
  -- scalar modulo `ker π`, hence the image of a projection `G` over `J⁺`.
  have hE : IsStarProjection (fromBlocks e 0 0 (1 : Matrix (Fin k') (Fin k') (Unitization ℂ A))) :=
    he.fromBlocks_zero₁₂_zero₂₁ (.one _)
  obtain ⟨q, hEq, hq_snd⟩ := exists_isMurrayVonNeumannEquivalent_map_starMap_eq hπ hE
    (by simpa [fromBlocks_map, Matrix.map_one] using hk')
  obtain ⟨G, hG, hGq⟩ := exists_isStarProjection_map_starMap_eq hι h hEq.isStarProjection_right
    hq_snd
  -- Then `y = [G] - [0 ⊕ 1]` lies in `K₀(J)` and maps to `[E] - [1] = x`.
  have hC : IsStarProjection (fromBlocks (0 : Matrix (Fin k ⊕ Fin k') (Fin k ⊕ Fin k') _) 0 0
      (1 : Matrix (Fin l ⊕ Fin k') (Fin l ⊕ Fin k') (Unitization ℂ J))) :=
    (IsStarProjection.zero _).fromBlocks_zero₁₂_zero₂₁ (.one _)
  set y : ProjectionKZero (Unitization ℂ J) := GrothendieckAddGroup.of (ProjectionMonoid.mk G hG) -
    GrothendieckAddGroup.of (ProjectionMonoid.mk _ hC) with hy_def
  have hyx : ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap ι)) y =
      x := by
    have hG' : ProjectionMonoid.mk _ (hG.matrix_map
        (NonUnitalStarRingHom.ofClass (Unitization.starMap ι))) =
        ProjectionMonoid.mk e he +
          ProjectionMonoid.mk (1 : Matrix (Fin k') (Fin k') (Unitization ℂ A)) (.one _) := by
      rw [← ProjectionMonoid.mk_fromBlocks, ProjectionMonoid.mk_eq_mk_iff,
        NonUnitalStarRingHom.coe_ofClass, hGq]
      exact hEq.symm
    have hC' : ProjectionMonoid.mk _ (hC.matrix_map
        (NonUnitalStarRingHom.ofClass (Unitization.starMap ι))) =
        ProjectionMonoid.mk (1 : Matrix (Fin l) (Fin l) (Unitization ℂ A)) (.one _) +
          ProjectionMonoid.mk (1 : Matrix (Fin k') (Fin k') (Unitization ℂ A)) (.one _) := by
      rw [← ProjectionMonoid.mk_fromBlocks, ProjectionMonoid.mk_eq_mk_iff]
      simpa [fromBlocks_map, Matrix.map_one] using
        (IsStarProjection.one _).isMurrayVonNeumannEquivalent_zero_fromBlocks.symm
    rw [hy_def, map_sub, ProjectionKZero.map_of_mk, ProjectionKZero.map_of_mk, hG', hC', map_add,
      map_add, add_sub_add_right_eq_sub, hxe]
  refine ⟨⟨y, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_iff, ← augmentation_map_starMap ι, hyx]
    exact (mem_iff _).1 x.property
  · rw [coe_map]
    exact hyx

end UnitizationKZero

end TauCeti
