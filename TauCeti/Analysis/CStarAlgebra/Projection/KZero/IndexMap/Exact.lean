/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Basic
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Exact
import TauCeti.Analysis.CStarAlgebra.Unitary.Lift
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Polar
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Exact
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Exactness of the index map

Let `0 → J → A → Q → 0` be an extension of C⋆-algebras: an injective star homomorphism
`ι : J → A` and a surjective star homomorphism `π : A → Q` with `Function.Exact ι π`. This file
proves that the index map `δ₁ : K₁(Q) → K₀(J)` (`TauCeti.UnitizationKOne.indexMap`) makes the
sequence `K₁(A) → K₁(Q) → K₀(J) → K₀(A)` exact at `K₁(Q)` and at `K₀(J)`. With the half-exactness
of `K₀` and `K₁` (`TauCeti.UnitizationKZero.range_map_eq_ker_map`,
`TauCeti.UnitizationKOne.range_map_eq_ker_map`), this is the exact sequence
`K₁(J) → K₁(A) → K₁(Q) → K₀(J) → K₀(A) → K₀(Q)`, the half of the six-term exact sequence of the
extension that does not involve the exponential map. As for the index map itself, `J` may be any
complex star algebra, since only its image `ι(J) = ker π` enters; for the exactness statements it is
a ring, so that classes of `K₀(J⁺)` are differences `[p] - [1ₗ]`.

Both inclusions `range ⊆ ker` are proved with the index map
(`TauCeti.UnitizationKOne.indexMap_comp_map_eq_zero`,
`TauCeti.UnitizationKOne.map_comp_indexMap_eq_zero`). The converses rest on a more flexible
formula for the index (`TauCeti.UnitizationKOne.coe_unitaryIndex_eq_of_map_eq_fromBlocks`): if a
unitary `W` over `A⁺` lifts a block-diagonal unitary `diag(u, v)` with `v` arbitrary, and
`ι⁺(e) = W diag(1, 0) W⋆`, then the index of `u` is `[e] - [1]`. For the standard lift `W₁` of
`diag(u, u⋆)`, the rectangular matrix `W diag(1, 0) W₁⋆` is scalar modulo `J` and implements
`e₁ ∼ e` over `J⁺`.

* **Exactness at `K₀(J)`.** Let `x = [p] - [1ₗ]` die in `K₀(A)`. After stabilization, `ι⁺(E)` is
  equivalent to an identity matrix `1_N` over `A⁺`, where `E = p ⊕ 1ₖ`. A unitary `w` over `A⁺`
  conjugates `1_N ⊕ 0` to `0 ⊕ ι⁺(E)`; dividing out its scalar part gives a unitary `W` with scalar
  part `1` that still conjugates `diag(1, 0)` to the image of a projection equivalent to `E`.
  Modulo `J`, `W` then fixes `diag(1, 0)`, so it lifts a block-diagonal unitary `diag(u, v)`, and
  `x` is the index of `u`.
* **Exactness at `K₁(Q)`.** Let the index `[e] - [1ₙ]` of `u` vanish, with `W` lifting
  `diag(u, u⋆)`. After stabilization `e ⊕ 1ⱼ ∼ 1ₙ ⊕ 1ⱼ` over `J⁺`, through some `V₀`. Composing
  `ι⁺(V₀)` with the isometry `(W ⊕ 1) E`, where `E` embeds `n ⊕ j` into `(n ⊕ n) ⊕ j`, gives a
  unitary over `A⁺` lifting `T (u ⊕ 1)` for a scalar unitary `T`; correcting by `T⋆` gives a unitary
  lift of `u ⊕ 1`, the stabilization of `u`.

## Main results

* `TauCeti.UnitizationKOne.coe_unitaryIndex_eq_of_map_eq_fromBlocks`: the index of `u` computed from
  any unitary lift of a block-diagonal unitary `diag(u, v)`.
* `TauCeti.UnitizationKOne.range_indexMap_eq_ker_map`: exactness at `K₀(J)`.
* `TauCeti.UnitizationKOne.range_map_eq_ker_indexMap`: exactness at `K₁(Q)`.
* `TauCeti.UnitizationKOne.indexMap_injective_iff`,
  `TauCeti.UnitizationKOne.indexMap_surjective_iff`: the index map is injective exactly when
  `K₁(A) → K₁(Q)` is trivial, and surjective exactly when `K₀(J) → K₀(A)` is zero.
* `TauCeti.UnitizationKOne.indexEquiv`: if `K₀(A) = K₁(A) = 0`, the index map is an isomorphism.
* `TauCeti.UnitizationKZero.map_bijective_of_subsingleton_quotient`: if `K₀(Q) = K₁(Q) = 0`, then
  `K₀(J) → K₀(A)` is bijective.
* `TauCeti.UnitizationKOne.map_bijective_of_subsingleton_ideal`: if `K₀(J) = K₁(J) = 0`, then
  `K₁(A) → K₁(Q)` is bijective.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Section 9.1.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 8.3.
-/

public section

open Matrix Algebra

namespace TauCeti

namespace UnitizationKOne

variable {J A Q : Type*} [NonUnitalSemiring J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] [StarModule ℂ J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q]
  {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} {n : Type*} [Fintype n] [DecidableEq n]

/-- **The index from a block-diagonal lift.** If a unitary `W` over `A⁺` lifts a block-diagonal
unitary `diag(u, v)`, where `v` is any unitary, possibly of another size, and `e` is a projection
over `J⁺` with `ι⁺(e) = W diag(1, 0) W⋆`, then the index of `u` is `[e] - [1ₙ]`. -/
theorem coe_unitaryIndex_eq_of_map_eq_fromBlocks (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {m : Type*} [Fintype m] [DecidableEq m]
    {u : Matrix n n (Unitization ℂ Q)} (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q)))
    {v : Matrix m m (Unitization ℂ Q)} {W : Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ A)}
    (hW : W ∈ unitary (Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ A)))
    (hWu : W.map (Unitization.starMap π) = fromBlocks u 0 0 v)
    {e : Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ J)} (he : IsStarProjection e)
    (heW : e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W) :
    (unitaryIndex ι π hι hπ h u hu : ProjectionKZero (Unitization ℂ J)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
        GrothendieckAddGroup.of
          (ProjectionMonoid.mk (1 : Matrix n n (Unitization ℂ J)) (.one _)) := by
  obtain ⟨W₁, hW₁, hW₁u⟩ := Unitary.exists_mem_unitary_matrix_map_eq_fromBlocks
    (Unitization.starMap π) (Unitization.starMap_surjective hπ) hu
  obtain ⟨e₁, he₁, he₁W⟩ := exists_isStarProjection_map_eq hι h hW₁ hW₁u
  rw [coe_unitaryIndex_eq hι hπ h hu hW₁ hW₁u he₁ he₁W]
  congr 2
  refine ProjectionMonoid.mk_eq_mk ⟨he₁, he, ?_⟩
  -- `V = W E W₁⋆`, with `E = diag(1, 0)` rectangular, implements `ι⁺(e₁) ∼ ι⁺(e)`, and it is the
  -- scalar matrix `E` modulo `J`.
  set E : Matrix (n ⊕ m) (n ⊕ n) (Unitization ℂ A) := fromBlocks 1 0 0 0
  set V := W * E * W₁ᴴ
  have hVπ : V.map (Unitization.starMap π) =
      (fromBlocks (1 : Matrix n n ℂ) 0 0 0 : Matrix (n ⊕ m) (n ⊕ n) ℂ).map
        (algebraMap ℂ (Unitization ℂ Q)) := by
    simp only [V, E, Matrix.map_mul, conjTranspose_map _ (map_star _), hWu, hW₁u]
    simp [fromBlocks_map, fromBlocks_multiply, star_fromBlocks, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hu, Matrix.map_one]
  choose z hz using mem_range_starMap_of_map_starMap_eq_map_algebraMap
    (fun _ ↦ (h _).1) hVπ
  have hZ : (Matrix.of z).map (Unitization.starMap ι) = V :=
    Matrix.ext fun i j ↦ by rw [Matrix.map_apply, Matrix.of_apply, hz]
  refine ⟨Matrix.of z, Matrix.map_injective (Unitization.starMap_injective hι) ?_,
    Matrix.map_injective (Unitization.starMap_injective hι) ?_⟩
  · dsimp only
    rw [Matrix.map_mul, conjTranspose_map _ (map_star _), hZ, he₁W]
    calc Vᴴ * V = W₁ * (Eᴴ * (star W * W) * E) * star W₁ := by
          simp only [V, conjTranspose_mul, ← star_eq_conjTranspose, star_star, Matrix.mul_assoc]
      _ = _ := by
          rw [Unitary.star_mul_self_of_mem hW, Matrix.mul_one]
          simp [E, fromBlocks_conjTranspose, fromBlocks_multiply]
  · dsimp only
    rw [Matrix.map_mul, conjTranspose_map _ (map_star _), hZ, heW]
    calc V * Vᴴ = W * (E * (star W₁ * W₁) * Eᴴ) * star W := by
          simp only [V, conjTranspose_mul, ← star_eq_conjTranspose, star_star, Matrix.mul_assoc]
      _ = _ := by
          rw [Unitary.star_mul_self_of_mem hW₁, Matrix.mul_one]
          simp [E, fromBlocks_conjTranspose, fromBlocks_multiply]

section KZero

/-- **Normalizing the scalar part.** If `ι⁺(E)` is Murray–von Neumann equivalent to `1ₙ` over
`A⁺`, there is a unitary `W` over `A⁺` with scalar part `1` and a projection `e` over `J⁺`
equivalent to `0 ⊕ E` with `ι⁺(e) = W diag(1, 0) W⋆`. A unitary `w` conjugates `1ₙ ⊕ 0` to
`0 ⊕ ι⁺(E)`; with `F` the scalar part of `w`, take `W = F⋆ w` and `e = F⋆ (0 ⊕ E) F`. -/
private theorem exists_mem_unitary_map_fst_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {E : Matrix m m (Unitization ℂ J)} (hE : IsStarProjection E)
    (hEι : IsMurrayVonNeumannEquivalent (1 : Matrix n n (Unitization ℂ A))
      (E.map (Unitization.starMap ι))) :
    ∃ W ∈ unitary (Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ A)),
      W.map (Unitization.fstStarAlgHom ℂ A) = 1 ∧ ∃ e : Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ J),
        IsMurrayVonNeumannEquivalent (fromBlocks (0 : Matrix n n (Unitization ℂ J)) 0 0 E) e ∧
          e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W := by
  obtain ⟨w, hw, hwE⟩ :=
    (isMurrayVonNeumannEquivalent_iff_exists_mem_unitary_mul_fromBlocks_mul_star (.one _)).1 hEι
  set F : Matrix (n ⊕ m) (n ⊕ m) ℂ := w.map (Unitization.fstStarAlgHom ℂ A)
  have hF : F ∈ unitary (Matrix (n ⊕ m) (n ⊕ m) ℂ) :=
    Matrix.map_mem_unitary (Unitization.fstStarAlgHom ℂ A : Unitization ℂ A →+* ℂ)
      (map_star (Unitization.fstStarAlgHom ℂ A)) hw
  refine ⟨(star F).map (algebraMap ℂ (Unitization ℂ A)) * w,
    mul_mem (Matrix.map_mem_unitary _ algebraMap_star_comm (Unitary.star_mem hF)) hw, ?_,
    (star F).map (algebraMap ℂ (Unitization ℂ J)) * fromBlocks 0 0 0 E *
      star ((star F).map (algebraMap ℂ (Unitization ℂ J))),
    ((IsStarProjection.zero _).fromBlocks_zero₁₂_zero₂₁ hE
      ).isMurrayVonNeumannEquivalent_mul_mul_star
        (Matrix.map_mem_unitary _ algebraMap_star_comm (Unitary.star_mem hF)), ?_⟩
  · -- The scalar part of `F⋆ w` is `F⋆ F = 1`.
    have hS : ((star F).map (algebraMap ℂ (Unitization ℂ A))).map
        (Unitization.fstStarAlgHom ℂ A) = star F := by
      ext i j
      simp [Unitization.fstStarAlgHom_apply]
    rw [Matrix.map_mul, hS, Unitary.star_mul_self_of_mem hF]
  · have hS : ((star F).map (algebraMap ℂ (Unitization ℂ J))).map (Unitization.starMap ι) =
        (star F).map (algebraMap ℂ (Unitization ℂ A)) :=
      Matrix.map_map_algebraMap (Unitization.starMap ι).toAlgHom (star F)
    simp only [Matrix.map_mul, star_map, hS, fromBlocks_map, Matrix.map_zero _ (map_zero _),
      ← hwE, star_mul, Matrix.mul_assoc]

omit [StarModule ℂ J] in
/-- If a unitary `W` over `A⁺` with scalar part `1` conjugates `diag(1, 0)` into the image of
`J⁺`, then its image over `Q⁺` fixes `diag(1, 0)`: modulo `J`, the projection `ι⁺(e)` is its scalar
part, `W diag(1, 0) W⋆` with `W` replaced by its scalar part `1`. -/
private theorem map_mul_fromBlocks_one_zero_mul_star_eq (h : Function.Exact ι π) {m : Type*}
    [Fintype m] [DecidableEq m] {W : Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ A)}
    (hW : W.map (Unitization.fstStarAlgHom ℂ A) = 1)
    {e : Matrix (n ⊕ m) (n ⊕ m) (Unitization ℂ J)}
    (heW : e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W) :
    W.map (Unitization.starMap π) * fromBlocks 1 0 0 0 * star (W.map (Unitization.starMap π)) =
      fromBlocks 1 0 0 0 := by
  have hfst : e.map (Unitization.fstHom ℂ J) = fromBlocks 1 0 0 0 := by
    have h' : e.map (Unitization.fstHom ℂ J) =
        (e.map (Unitization.starMap ι)).map (Unitization.fstStarAlgHom ℂ A) := by
      ext i j
      simp [Unitization.fstStarAlgHom_apply]
    rw [h', heW, Matrix.map_mul, Matrix.map_mul, star_map, hW]
    simp [fromBlocks_map]
  calc W.map (Unitization.starMap π) * fromBlocks 1 0 0 0 * star (W.map (Unitization.starMap π))
    _ = (W * fromBlocks 1 0 0 0 * star W).map (Unitization.starMap π) := by
      simp [Matrix.map_mul, star_map, fromBlocks_map, Matrix.map_one]
    _ = fromBlocks 1 0 0 0 := by
      rw [← heW, map_map_starMap_eq_map_map_fst h.apply_apply_eq_zero, hfst]
      simp [fromBlocks_map, Matrix.map_one]

/-- **Projections whose image is trivial are indices.** If `ι⁺(E)` is Murray–von Neumann
equivalent to the identity matrix `1ₙ` over `A⁺`, then `[E] - [1ₙ]` is the index of a unitary over
`Q⁺`: the normalized unitary `W` of `exists_mem_unitary_map_fst_eq_one` fixes `diag(1, 0)` modulo
`J`, so it lifts a block-diagonal unitary `diag(u, v)`, and the index of `u` is `[E] - [1ₙ]`. -/
private theorem exists_coe_unitaryIndex_eq (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {m : Type*} [Fintype m]
    {E : Matrix m m (Unitization ℂ J)} (hE : IsStarProjection E)
    (hEι : IsMurrayVonNeumannEquivalent (1 : Matrix n n (Unitization ℂ A))
      (E.map (Unitization.starMap ι))) :
    ∃ (u : Matrix n n (Unitization ℂ Q)) (hu : u ∈ unitary (Matrix n n (Unitization ℂ Q))),
      (unitaryIndex ι π hι hπ h u hu : ProjectionKZero (Unitization ℂ J)) =
        GrothendieckAddGroup.of (ProjectionMonoid.mk E hE) -
          GrothendieckAddGroup.of
            (ProjectionMonoid.mk (1 : Matrix n n (Unitization ℂ J)) (.one _)) := by
  classical
  obtain ⟨W, hW, hWfst, e, hEe, heW⟩ := exists_mem_unitary_map_fst_eq_one hE hEι
  set X := W.map (Unitization.starMap π)
  have hX : X ∈ unitary _ :=
    Matrix.map_mem_unitary (Unitization.starMap π : Unitization ℂ A →+* Unitization ℂ Q)
      (map_star (Unitization.starMap π)) hW
  -- `X` fixes `diag(1, 0)`, so it commutes with it, and its off-diagonal blocks vanish.
  have hXD : X * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * X := by
    conv_rhs => rw [← map_mul_fromBlocks_one_zero_mul_star_eq h hWfst heW,
      Matrix.mul_assoc _ (star X), Unitary.star_mul_self_of_mem hX, Matrix.mul_one]
  rw [← fromBlocks_toBlocks X, fromBlocks_multiply, fromBlocks_multiply] at hXD
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, Matrix.zero_mul, add_zero,
    fromBlocks_inj] at hXD
  have hblock : X = fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks X, ← hXD.2.1, hXD.2.2.1]
  have hu := (fromBlocks_zero_zero_mem_unitary_iff.1 (hblock ▸ hX)).1
  refine ⟨_, hu, ?_⟩
  rw [coe_unitaryIndex_eq_of_map_eq_fromBlocks hι hπ h hu hW hblock hEe.isStarProjection_right
    heW, ← ProjectionMonoid.mk_eq_mk hEe, ProjectionMonoid.mk_zero_fromBlocks]

end KZero

section KOne

/-- **A unitary lift up to a scalar.** Let `W` be a unitary over `A⁺` lifting `diag(u, u⋆)` and
`e` a projection over `J⁺` with `ι⁺(e) = W diag(1, 0) W⋆`. If `V₀` implements `e ⊕ 1ⱼ ∼ 1` over
`J⁺`, then `b = ι⁺(V₀) (W ⊕ 1) E`, where `E` embeds `n ⊕ j` into `(n ⊕ n) ⊕ j`, is a unitary over
`A⁺` lifting `T (u ⊕ 1)` for the scalar matrix `T = s(V₀) E`: `ι⁺(V₀)` is a coisometry with initial
projection `ι⁺(e) ⊕ 1`, and `(W ⊕ 1) E` an isometry with that final projection. -/
private theorem exists_mem_unitary_map_eq_mul (h : Function.Exact ι π) {j : Type*} [Fintype j]
    [DecidableEq j] {u : Matrix n n (Unitization ℂ Q)}
    {W : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)}
    (hW : W ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ A)))
    (hWu : W.map (Unitization.starMap π) = fromBlocks u 0 0 (star u))
    {e : Matrix (n ⊕ n) (n ⊕ n) (Unitization ℂ J)}
    (heW : e.map (Unitization.starMap ι) = W * fromBlocks 1 0 0 0 * star W)
    (he : IsMurrayVonNeumannEquivalent (fromBlocks e 0 0 (1 : Matrix j j (Unitization ℂ J)))
      (1 : Matrix (n ⊕ j) (n ⊕ j) (Unitization ℂ J))) :
    ∃ b ∈ unitary (Matrix (n ⊕ j) (n ⊕ j) (Unitization ℂ A)), ∃ T : Matrix (n ⊕ j) (n ⊕ j) ℂ,
      b.map (Unitization.starMap π) =
        T.map (algebraMap ℂ (Unitization ℂ Q)) * fromBlocks u 0 0 1 := by
  obtain ⟨-, -, V₀, hV₀e, hV₀1⟩ := he
  set V := V₀.map (Unitization.starMap ι) with hV
  have hVV : Vᴴ * V = fromBlocks (W * fromBlocks 1 0 0 0 * star W) 0 0 1 := by
    rw [hV, ← conjTranspose_map _ (map_star _), ← Matrix.map_mul, hV₀e, fromBlocks_map, heW]
    simp only [Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]
  have hVV' : V * Vᴴ = 1 := by
    rw [hV, ← conjTranspose_map _ (map_star _), ← Matrix.map_mul, hV₀1,
      Matrix.map_one _ (map_zero _) (map_one _)]
  -- The isometry `Y = (W ⊕ 1) E` has final projection `ι⁺(e) ⊕ 1 = V⋆V`.
  set B : Matrix ((n ⊕ n) ⊕ j) ((n ⊕ n) ⊕ j) (Unitization ℂ A) := fromBlocks W 0 0 1 with hB
  have hBu : B ∈ unitary _ := fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hW, one_mem _⟩
  set E : Matrix ((n ⊕ n) ⊕ j) (n ⊕ j) (Unitization ℂ A) := fromBlocks (fromRows 1 0) 0 0 1
  set Y := B * E with hY
  have hYY : Yᴴ * Y = 1 := by
    rw [hY, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hBu, Matrix.one_mul]
    simp [E, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, fromBlocks_one]
  have hYY' : Y * Yᴴ = Vᴴ * V := by
    have hEE : E * Eᴴ = fromBlocks (fromBlocks 1 0 0 0) 0 0 1 := by
      simp only [E, fromBlocks_conjTranspose, fromBlocks_multiply,
        conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]
      simp
    rw [hVV, hY, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, hEE, hB]
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, star_eq_conjTranspose, Matrix.mul_assoc]
  refine ⟨V * Y, mul_mem_unitary_of_mul_conjTranspose_eq_conjTranspose_mul hVV' hYY hYY',
    V₀.map (Unitization.fstHom ℂ J) *
      (fromBlocks (fromRows 1 0) 0 0 1 : Matrix ((n ⊕ n) ⊕ j) (n ⊕ j) ℂ), ?_⟩
  rw [hY, Matrix.map_mul, Matrix.map_mul, hV, map_map_starMap_eq_map_map_fst h.apply_apply_eq_zero,
    hB, fromBlocks_map, hWu, Matrix.map_mul, Matrix.mul_assoc]
  congr 1
  simp [E, fromBlocks_map, fromRows_map, fromBlocks_multiply, fromBlocks_mul_fromRows,
    Matrix.map_one]

end KOne

end UnitizationKOne

section Ring

variable {J A Q : Type*} [NonUnitalRing J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] [StarModule ℂ J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q]
  {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q}

namespace UnitizationKOne

/-- **Exactness at `K₀(J)`.** For an extension `0 → J → A → Q → 0`, the kernel of
`K₀(ι) : K₀(J) → K₀(A)` is the image of the index map `δ₁ : K₁(Q) → K₀(J)`. -/
theorem range_indexMap_eq_ker_map (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (indexMap ι π hι hπ h).range = (UnitizationKZero.map ι).ker := by
  refine le_antisymm ((AddMonoidHom.range_le_ker_iff _ _).2
    (map_comp_indexMap_eq_zero hι hπ h)) fun x hx ↦ ?_
  -- Write `x = [p] - [1ₗ]`; its image vanishes, so `ι⁺(p) ⊕ 1ₖ ∼ 1ₗ ⊕ 1ₖ` for some `k`.
  obtain ⟨k, p, hp, l, hxp⟩ :=
    ProjectionKZero.exists_eq_sub_one (x : ProjectionKZero (Unitization ℂ J))
  have hx' : ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap ι))
      (x : ProjectionKZero (Unitization ℂ J)) = 0 := by
    rw [← UnitizationKZero.coe_map, AddMonoidHom.mem_ker.1 hx, ZeroMemClass.coe_zero]
  rw [hxp, map_sub, ProjectionKZero.map_of_mk, ProjectionKZero.map_of_mk, sub_eq_zero,
    ProjectionKZero.of_mk_eq_of_mk_iff_exists_one] at hx'
  obtain ⟨k', hk'⟩ := hx'
  -- So `E = p ⊕ 1ₖ` has `ι⁺(E) ∼ 1`, and `x = [E] - [1ₗ ⊕ 1ₖ]` is the index of a unitary.
  have hE := hp.fromBlocks_zero₁₂_zero₂₁ (.one (Matrix (Fin k') (Fin k') (Unitization ℂ J)))
  have hEι : IsMurrayVonNeumannEquivalent (1 : Matrix (Fin l ⊕ Fin k') (Fin l ⊕ Fin k')
      (Unitization ℂ A)) ((fromBlocks p 0 0 (1 : Matrix (Fin k') (Fin k') _)).map
        (Unitization.starMap ι)) := by
    simpa [fromBlocks_map, Matrix.map_one, fromBlocks_one] using hk'.symm
  obtain ⟨u, hu, hux⟩ := exists_coe_unitaryIndex_eq hι hπ h hE hEι
  refine ⟨_, (indexMap_mk_toUnits_reindex hι hπ h (Fintype.equivFin _) hu).trans
    (Subtype.ext ?_)⟩
  have h1 : ProjectionMonoid.mk (1 : Matrix (Fin l ⊕ Fin k') (Fin l ⊕ Fin k') (Unitization ℂ J))
      (.one _) = ProjectionMonoid.mk (1 : Matrix (Fin l) (Fin l) _) (.one _) +
        ProjectionMonoid.mk (1 : Matrix (Fin k') (Fin k') _) (.one _) := by
    rw [← ProjectionMonoid.mk_fromBlocks]
    simp only [fromBlocks_one]
  rw [hux, hxp, ProjectionMonoid.mk_fromBlocks hp (.one _), h1, map_add, map_add,
    add_sub_add_right_eq_sub]

/-- **Exactness at `K₁(Q)`.** For an extension `0 → J → A → Q → 0`, the kernel of the index map
`δ₁ : K₁(Q) → K₀(J)` is the image of `K₁(π) : K₁(A) → K₁(Q)`. -/
theorem range_map_eq_ker_indexMap (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (MonoidHom.toAdditive (UnitizationKOne.map π)).range = (indexMap ι π hι hπ h).ker := by
  refine le_antisymm ((AddMonoidHom.range_le_ker_iff _ _).2
    (indexMap_comp_map_eq_zero hι hπ h)) fun x hx ↦ ?_
  -- Write `x = [u]`; the index `[e] - [1ₖ]` of `u` vanishes, so `e ⊕ 1ⱼ ∼ 1ₖ ⊕ 1ⱼ` for some `j`.
  obtain ⟨k, u, hu, hux⟩ := StableComponentGroup.exists_mem_unitary_mk_eq
    (x.toMul : StableComponentGroup (Unitization ℂ Q))
  obtain ⟨W, hW, hWu⟩ := Unitary.exists_mem_unitary_matrix_map_eq_fromBlocks
    (Unitization.starMap π) (Unitization.starMap_surjective hπ) hu
  obtain ⟨e, he, heW⟩ := exists_isStarProjection_map_eq hι h hW hWu
  have h0 := congrArg Subtype.val ((indexMap_eq hι hπ h hu hux.symm).symm.trans
    (AddMonoidHom.mem_ker.1 hx))
  rw [coe_unitaryIndex_eq hι hπ h hu hW hWu he heW, ZeroMemClass.coe_zero, sub_eq_zero,
    ProjectionKZero.of_mk_eq_of_mk_iff_exists_one] at h0
  obtain ⟨j, hj⟩ := h0
  rw [fromBlocks_one] at hj
  -- So `u ⊕ 1ⱼ`, the stabilization of `u`, lifts to a unitary `a` over `A⁺`.
  obtain ⟨b, hb, T, hbT⟩ := exists_mem_unitary_map_eq_mul h hW hWu heW hj
  obtain ⟨a, ha, hau⟩ := Unitary.exists_mem_unitary_matrix_map_eq_of_map_eq_map_algebraMap_mul
    (Unitization.starMap π) (X := fromBlocks (u : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) 0 0 1)
    (fromBlocks_zero_zero_mem_unitary_iff.2 ⟨hu, one_mem _⟩) hb hbT
  set σ : Fin k ⊕ Fin j ≃ Fin (k + j) := finSumFinEquiv
  set g : GL (Fin (k + j)) (Unitization ℂ A) :=
    Unitary.toUnits ⟨reindex σ σ a, submatrix_equiv_mem_unitary.2 ha⟩ with hg
  refine ⟨Additive.ofMul (equivStableComponentGroup.symm (StableComponentGroup.mk _ _ g)),
    Additive.toMul.injective (Subtype.ext ?_)⟩
  have hgu : Units.map ((Unitization.starMap π : Unitization ℂ A →+* Unitization ℂ Q).mapMatrix
      (m := Fin (k + j))).toMonoidHom g = stabilizeGL _ (Nat.le_add_right k j) u := by
    rw [stabilizeGL_eq_reindexGL_fromBlocksGL]
    ext : 1
    simp [σ, hg, ← hau, reindex_apply, ← submatrix_map]
  rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul, toMul_ofMul, UnitizationKOne.coe_map,
    coe_equivStableComponentGroup_symm_apply, StableComponentGroup.map_mk, hgu,
    StableComponentGroup.mk_stabilizeGL, hux]

/-- The index map `δ₁ : K₁(Q) → K₀(J)` of `0 → J → A → Q → 0` is injective exactly when
`K₁(A) → K₁(Q)` is trivial. -/
theorem indexMap_injective_iff (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    Function.Injective (indexMap ι π hι hπ h) ↔ UnitizationKOne.map π = 1 := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← range_map_eq_ker_indexMap, AddMonoidHom.range_eq_bot_iff]
  simp [DFunLike.ext_iff]

/-- The index map `δ₁ : K₁(Q) → K₀(J)` of `0 → J → A → Q → 0` is surjective exactly when
`K₀(J) → K₀(A)` is zero. -/
theorem indexMap_surjective_iff (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    Function.Surjective (indexMap ι π hι hπ h) ↔ UnitizationKZero.map ι = 0 := by
  rw [← AddMonoidHom.range_eq_top, range_indexMap_eq_ker_map, AddMonoidHom.ker_eq_top_iff]

/-- If `K₁(A) = 0`, the index map `δ₁ : K₁(Q) → K₀(J)` of `0 → J → A → Q → 0` is injective. -/
theorem indexMap_injective [Subsingleton (UnitizationKOne ℂ A)] (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Function.Injective (indexMap ι π hι hπ h) :=
  (indexMap_injective_iff hι hπ h).2 (Subsingleton.elim _ _)

/-- If `K₀(A) = 0`, the index map `δ₁ : K₁(Q) → K₀(J)` of `0 → J → A → Q → 0` is surjective. -/
theorem indexMap_surjective [Subsingleton (UnitizationKZero ℂ A)] (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Function.Surjective (indexMap ι π hι hπ h) :=
  (indexMap_surjective_iff hι hπ h).2 <| AddMonoidHom.ext fun _ ↦ Subsingleton.elim _ _

variable (ι π) in
/-- **The index isomorphism.** If `K₀(A) = 0` and `K₁(A) = 0`, the index map of
`0 → J → A → Q → 0` is an isomorphism `K₁(Q) ≃ K₀(J)`. -/
noncomputable def indexEquiv [Subsingleton (UnitizationKOne ℂ A)]
    [Subsingleton (UnitizationKZero ℂ A)] (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Additive (UnitizationKOne ℂ Q) ≃+ UnitizationKZero ℂ J :=
  .ofBijective (indexMap ι π hι hπ h) ⟨indexMap_injective hι hπ h, indexMap_surjective hι hπ h⟩

/-- The index isomorphism is the index map. -/
@[simp]
theorem indexEquiv_apply [Subsingleton (UnitizationKOne ℂ A)]
    [Subsingleton (UnitizationKZero ℂ A)] (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) (x : Additive (UnitizationKOne ℂ Q)) :
    indexEquiv ι π hι hπ h x = indexMap ι π hι hπ h x :=
  (rfl)

end UnitizationKOne

/-- If `K₀(Q)` and `K₁(Q)` are trivial for an extension `0 → J → A → Q → 0`, then `K₀(J) → K₀(A)` is
bijective. -/
theorem UnitizationKZero.map_bijective_of_subsingleton_quotient
    [Subsingleton (UnitizationKZero ℂ Q)] [Subsingleton (UnitizationKOne ℂ Q)]
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (h : Function.Exact ι π) :
    Function.Bijective (map ι) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ : x ∈ (UnitizationKOne.indexMap ι π hι hπ h).range := by
      rwa [UnitizationKOne.range_indexMap_eq_ker_map]
    rw [Subsingleton.elim z 0, _root_.map_zero]
  · rw [← AddMonoidHom.mem_range, range_map_eq_ker_map hι hπ h, AddMonoidHom.mem_ker]
    exact Subsingleton.elim _ _

end Ring

/-- If `K₀(J)` and `K₁(J)` are trivial for an extension `0 → J → A → Q → 0`, then `K₁(A) → K₁(Q)` is
bijective. -/
theorem UnitizationKOne.map_bijective_of_subsingleton_ideal {J A Q : Type*}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q]
    {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} [Subsingleton (UnitizationKZero ℂ J)]
    [Subsingleton (UnitizationKOne ℂ J)] (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : Function.Bijective (map π) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ : x ∈ (map ι).range := by rwa [range_map_eq_ker_map hι hπ h]
    rw [Subsingleton.elim z 1, map_one]
  · obtain ⟨x, hx⟩ : Additive.ofMul y ∈ (MonoidHom.toAdditive (map π)).range := by
      rw [range_map_eq_ker_indexMap hι hπ h, AddMonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    exact ⟨x.toMul, by rw [← toMul_ofMul y, ← hx, MonoidHom.toAdditive_apply_apply, toMul_ofMul]⟩

end TauCeti
