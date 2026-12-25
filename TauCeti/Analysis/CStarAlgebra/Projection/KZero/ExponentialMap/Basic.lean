/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Projection.Rotation
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential.IdentityComponent
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Inducing

/-!
# The exponential map of an extension

Let `0 → J → A → Q → 0` be an extension of C⋆-algebras, possibly without unit: an injective star
homomorphism `ι : J → A` and a surjective star homomorphism `π : A → Q` with
`Function.Exact ι π`, that is with image `ker π`. This file constructs the exponential map
`δ₀ : K₀(Q) → K₁(J)` (`TauCeti.UnitizationKZero.exponentialMap`), the boundary map in the direction
opposite to the index map `δ₁ : K₁(Q) → K₀(J)` (`TauCeti.UnitizationKOne.indexMap`).

Let `e` be a matrix projection over the unitization `Q⁺`, and let `x` be any matrix over `A⁺`
lifting `e`. Then `exp (2πi x)` lifts `exp (2πi e) = 1`, so it is the image of an invertible matrix
`u` over `J⁺` (`TauCeti.UnitizationKZero.exists_units_map_starMap_eq_exp`), and the exponential map
sends the class of `e` to the class of `u`. Since `J⁺ → A⁺` is isometric, a path of matrices over
`A⁺` lifting idempotents gives a path of invertible matrices over `J⁺`. The segment between two
lifts of `e` shows that the class of `u` does not depend on the lift. If `w` lifts a partial
isometry implementing a Murray–von Neumann equivalence of `e` and `f`, the rotation of `w` is a path
from a lift of `diag(e, 0)` to a lift of `diag(0, f)`, so equivalent projections have the same
class. Classes of scalar projections go to zero, and so nothing is lost in restricting from `K₀(Q⁺)`
to `K₀(Q)`.

## Main definitions

* `TauCeti.ProjectionKZero.exponentialMap`: the exponential map on `K₀(Q⁺)`, with values in
  `π₀GL_∞(J⁺)`.
* `TauCeti.UnitizationKZero.exponentialMap`: the exponential map `δ₀ : K₀(Q) → K₁(J)`.

## Main results

* `TauCeti.ProjectionKZero.exponentialMap_of_mk`,
  `TauCeti.UnitizationKZero.coe_toMul_exponentialMap_of_coe_eq_sub`: the exponential map may be
  computed from any lift of a projection, self-adjoint or not.
* `TauCeti.ProjectionKZero.exists_mem_unitary_exponentialMap_of_mk`: a self-adjoint lift gives a
  unitary representative.
* `TauCeti.UnitizationKZero.exponentialMap_comp_map_eq_zero`,
  `TauCeti.UnitizationKZero.map_comp_exponentialMap_eq_zero`: the composites
  `K₀(A) → K₀(Q) → K₁(J)` and `K₀(Q) → K₁(J) → K₁(A)` vanish.
* `TauCeti.UnitizationKZero.exponentialMap_eq_zero_of_comp_eq_id`: the exponential map of a split
  extension is zero.
* `TauCeti.UnitizationKZero.exponentialMap_comp_map`: the exponential map is natural for morphisms
  of extensions.

## Implementation notes

The sign is fixed by the formula: the value of `δ₀` is the class of the matrix over `J⁺` with image
`exp (2πi x)`, not of its inverse. `K₁(J)` is written multiplicatively, so the exponential map takes
values in its additive version `Additive (UnitizationKOne ℂ J)`.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*,
  Cambridge University Press (2000), Chapter 12.
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Theorem 9.3.1 and 9.3.2.
-/

public section

open Matrix Algebra NormedSpace

namespace TauCeti

namespace UnitizationKZero

variable {A Q : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q] {π : A →⋆ₙₐ[ℂ] Q}

section Lift

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unitization of a star homomorphism commutes with `x ↦ exp (c x)` on matrices, for every
scalar `c`. -/
theorem _root_.Matrix.map_starMap_exp_smul (φ : A →⋆ₙₐ[ℂ] Q) (c : ℂ)
    (x : Matrix n n (Unitization ℂ A)) :
    (exp (c • x)).map (Unitization.starMap φ) =
      exp (c • x.map (Unitization.starMap φ)) := by
  let +nondep : NormedAlgebra ℚ (Unitization ℂ A) := .restrictScalars ℚ ℂ _
  rw [← Matrix.map_smul _ _ fun a ↦ map_smul (Unitization.starMap φ) _ a,
    Matrix.exp_map (Unitization.starMap φ) (Unitization.continuous_starMap φ)]

/-- If `π⁺(x)` is idempotent, then `exp (2πi x)` lifts the identity matrix. -/
private theorem map_exp_eq_one {x : Matrix n n (Unitization ℂ A)}
    (hx : IsIdempotentElem (x.map (Unitization.starMap π))) :
    (exp ((2 * Real.pi * Complex.I) • x)).map (Unitization.starMap π) = 1 := by
  rw [map_starMap_exp_smul]
  open scoped Matrix.Norms.Operator in exact hx.exp_two_pi_I_smul

/-- The matrices `exp (2πi x)` form a continuous family of invertible matrices in the identity
component. -/
private theorem exists_continuous_units_exp :
    ∃ E : Matrix n n (Unitization ℂ A) → GL n (Unitization ℂ A), Continuous E ∧
      (∀ x, E x ∈ Subgroup.connectedComponentOfOne _) ∧
      ∀ x, (E x : Matrix n n (Unitization ℂ A)) = exp ((2 * Real.pi * Complex.I) • x) := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (Matrix n n (Unitization ℂ A)) := normedAlgebraRatOfReal
  exact ⟨fun x ↦ expUnit ((2 * Real.pi * Complex.I) • x),
    continuous_expUnit.comp (continuous_const_smul _),
    fun x ↦ expUnit_mem_connectedComponentOfOne _, fun x ↦ expUnit_coe _⟩

variable {J : Type*} [NonUnitalRing J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] {ι : J →⋆ₙₐ[ℂ] A}

/-- **The exponential of a lift of an idempotent.** If a matrix `x` over `A⁺` lifts an idempotent
matrix over `Q⁺`, then `exp (2πi x)` is the image of an invertible matrix over `J⁺`. -/
theorem exists_units_map_starMap_eq_exp (hι : Function.Injective ι)
    (h : ∀ a, π a = 0 → a ∈ Set.range ι) {x : Matrix n n (Unitization ℂ A)}
    (hx : IsIdempotentElem (x.map (Unitization.starMap π))) :
    ∃ u : GL n (Unitization ℂ J), (u : Matrix n n (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • x) := by
  obtain ⟨E, -, -, hE⟩ := exists_continuous_units_exp (A := A) (n := n)
  obtain ⟨u, hu⟩ := exists_units_map_starMap_eq_of_units_map_starMap_eq_one hι h
    (g := E x) (Units.ext (by simpa [hE] using map_exp_eq_one hx))
  exact ⟨u, by simpa [hE] using congrArg Units.val hu⟩

/-- If the lift `x` is self-adjoint, the invertible matrix over `J⁺` with image `exp (2πi x)` is
unitary. -/
theorem mem_unitary_of_map_starMap_eq_exp [StarModule ℂ J] (hι : Function.Injective ι)
    {x : Matrix n n (Unitization ℂ A)} (hx : IsSelfAdjoint x) {u : Matrix n n (Unitization ℂ J)}
    (hu : u.map (Unitization.starMap ι) = exp ((2 * Real.pi * Complex.I) • x)) :
    u ∈ unitary (Matrix n n (Unitization ℂ J)) := by
  rw [← Matrix.map_mem_unitary_iff
    (σ := (Unitization.starMap ι : Unitization ℂ J →+* Unitization ℂ A))
    (Unitization.starMap_injective hι) (map_star (Unitization.starMap ι)), RingHom.coe_coe, hu]
  let +nondep : NormedAlgebra ℚ (Unitization ℂ A) := .restrictScalars ℚ ℂ _
  exact Matrix.exp_mem_unitary_of_mem_skewAdjoint
    (hx.smul_mem_skewAdjoint (by simp [skewAdjoint.mem_iff]))

end Lift

variable {J : Type*} [NonUnitalCStarAlgebra J] {ι : J →⋆ₙₐ[ℂ] A}

/-- **Homotopy of exponentials.** Let `X` be a continuous path of matrices over `A⁺` such that every
`exp (2πi X t)` is the image of an invertible matrix over `J⁺`. Then the invertible matrices over
`J⁺` at the two ends have the same class in `π₀GL_∞(J⁺)`. -/
private theorem mk_eq_mk_of_path (hι : Function.Injective ι) {k : ℕ}
    {x y : Matrix (Fin k) (Fin k) (Unitization ℂ A)} (X : Path x y)
    (hX : ∀ t, ∃ w : GL (Fin k) (Unitization ℂ J),
      (w : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
        exp ((2 * Real.pi * Complex.I) • X t))
    {u v : GL (Fin k) (Unitization ℂ J)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • x))
    (hv : (v : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • y)) :
    StableComponentGroup.mk _ k u = StableComponentGroup.mk _ k v := by
  obtain ⟨E, hEc, -, hE⟩ := exists_continuous_units_exp (A := A) (n := Fin k)
  refine StableComponentGroup.mk_eq_mk_of_joinedIn_range
    (f := (Unitization.starMap ι : Unitization ℂ J →+* Unitization ℂ A))
    (NonUnitalStarAlgHom.isometry (Unitization.starMap ι)
      (Unitization.starMap_injective hι)).isEmbedding.isInducing
    ⟨(X.map hEc).cast (Units.ext ?_) (Units.ext ?_), fun t ↦ ?_⟩
  · simpa [hE] using hu
  · simpa [hE] using hv
  · obtain ⟨w, hw⟩ := hX t
    exact ⟨w, Units.ext (by simpa [hE] using hw)⟩

/-- **Independence of the lift.** If two matrices `x` and `y` over `A⁺` have the same image over
`Q⁺`, then the invertible matrices over `J⁺` with images `exp (2πi x)` and `exp (2πi y)` have the
same class in `π₀GL_∞(J⁺)`. -/
theorem mk_eq_mk_of_map_starMap_eq_exp (hι : Function.Injective ι)
    (h : ∀ a, π a = 0 → a ∈ Set.range ι) {k : ℕ}
    {x y : Matrix (Fin k) (Fin k) (Unitization ℂ A)}
    (hxy : x.map (Unitization.starMap π) = y.map (Unitization.starMap π))
    {u v : GL (Fin k) (Unitization ℂ J)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • x))
    (hv : (v : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • y)) :
    StableComponentGroup.mk _ k u = StableComponentGroup.mk _ k v := by
  obtain ⟨E, -, -, hE⟩ := exists_continuous_units_exp (A := A) (n := Fin k)
  let X : Path x y := ⟨⟨fun t ↦ x + ((t : ℝ) : ℂ) • (y - x), by fun_prop⟩, by simp, by simp⟩
  refine mk_eq_mk_of_path hι X (fun t ↦ ?_) hu hv
  have hXt : (X t).map (Unitization.starMap π) = x.map (Unitization.starMap π) := by
    rw [Path.coe_mk_mk, Matrix.map_add _ (map_add _),
      Matrix.map_smul _ _ fun a ↦ map_smul (Unitization.starMap π) _ a,
      Matrix.map_sub _ (map_sub _), ← hxy, sub_self, smul_zero, add_zero]
  -- `exp (2πi X t)` and `exp (2πi x)` agree over `Q⁺`, so their quotient comes from `J⁺`.
  have hEπ : Units.map ((Unitization.starMap π : Unitization ℂ A →+* Unitization ℂ Q).mapMatrix
      (m := Fin k)).toMonoidHom (E (X t)) = Units.map ((Unitization.starMap π :
        Unitization ℂ A →+* Unitization ℂ Q).mapMatrix (m := Fin k)).toMonoidHom (E x) :=
    Units.ext (by simp [hE, map_starMap_exp_smul, hXt])
  obtain ⟨w, hw⟩ := exists_units_map_starMap_eq_of_units_map_starMap_eq_one hι h
    (g := E (X t) * (E x)⁻¹) (by rw [map_mul, map_inv, hEπ, mul_inv_cancel])
  refine ⟨w * u, ?_⟩
  have hw' := congrArg Units.val hw
  simp only [Units.val_mul] at hw'
  rw [Units.val_mul, Matrix.map_mul, hu, ← hE, ← hE]
  simpa [mul_assoc] using congrArg (· * (E x : Matrix (Fin k) (Fin k) (Unitization ℂ A))) hw'

section Class

/-- Applying the unitization of a star homomorphism to the entries of a relabelled block sum. -/
private theorem map_reindex_fromBlocks (φ : A →⋆ₙₐ[ℂ] Q) {k l : ℕ}
    (x : Matrix (Fin k) (Fin k) (Unitization ℂ A)) (y : Matrix (Fin l) (Fin l) (Unitization ℂ A)) :
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x 0 0 y)).map (Unitization.starMap φ) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (x.map (Unitization.starMap φ)) 0 0 (y.map (Unitization.starMap φ))) := by
  simp only [reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (_root_.map_zero _)]

/-- For an idempotent matrix `x` over `A⁺`, `exp (2πi x) = 1` is the image of the identity. -/
private theorem coe_one_map_eq_exp (ι : J →⋆ₙₐ[ℂ] A) {k : ℕ}
    {x : Matrix (Fin k) (Fin k) (Unitization ℂ A)} (hx : IsIdempotentElem x) :
    ((1 : GL (Fin k) (Unitization ℂ J)) : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map
      (Unitization.starMap ι) = exp ((2 * Real.pi * Complex.I) • x) := by
  rw [Units.val_one, Matrix.map_one _ (_root_.map_zero _) (map_one _)]
  open scoped Matrix.Norms.Operator in exact hx.exp_two_pi_I_smul.symm

/-- Images of block sums: if `u` and `v` over `J⁺` have images `exp (2πi x)` and `exp (2πi y)`, then
`diag(u, v)` has image `exp (2πi diag(x, y))`. -/
private theorem coe_blockSumGL_map_eq_exp {k l : ℕ}
    {x : Matrix (Fin k) (Fin k) (Unitization ℂ A)} {y : Matrix (Fin l) (Fin l) (Unitization ℂ A)}
    {u : GL (Fin k) (Unitization ℂ J)} {v : GL (Fin l) (Unitization ℂ J)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • x))
    (hv : (v : Matrix (Fin l) (Fin l) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • y)) :
    (blockSumGL _ (u, v) : Matrix (Fin (k + l)) (Fin (k + l)) (Unitization ℂ J)).map
        (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) •
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks x 0 0 y)) := by
  let +nondep : NormedAlgebra ℚ (Unitization ℂ A) := .restrictScalars ℚ ℂ _
  have hs : (2 * Real.pi * Complex.I) • reindex finSumFinEquiv finSumFinEquiv (fromBlocks x 0 0 y) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks ((2 * Real.pi * Complex.I) • x) 0 0
        ((2 * Real.pi * Complex.I) • y)) := by
    rw [← coe_reindexLinearEquiv ℂ, ← map_smul, fromBlocks_smul, smul_zero, smul_zero]
  rw [hs, exp_reindex, Matrix.exp_fromBlocks_diagonal, ← hu, ← hv, coe_blockSumGL,
    map_reindex_fromBlocks]

/-- **Murray–von Neumann equivalent projections have the same exponential class.** If `w` lifts a
partial isometry implementing the equivalence of `e` and `f`, the rotation of `w` is a path of lifts
of a path of projections from `diag(e, 0)` to `diag(0, f)`. -/
private theorem mk_eq_mk_of_isMurrayVonNeumannEquivalent (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : ∀ a, π a = 0 → a ∈ Set.range ι) {k l : ℕ}
    {x : Matrix (Fin k) (Fin k) (Unitization ℂ A)} {y : Matrix (Fin l) (Fin l) (Unitization ℂ A)}
    (hxy : IsMurrayVonNeumannEquivalent (x.map (Unitization.starMap π))
      (y.map (Unitization.starMap π)))
    {u : GL (Fin k) (Unitization ℂ J)} {v : GL (Fin l) (Unitization ℂ J)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • x))
    (hv : (v : Matrix (Fin l) (Fin l) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • y)) :
    StableComponentGroup.mk _ k u = StableComponentGroup.mk _ l v := by
  have hx := hxy.isStarProjection_left.isIdempotentElem
  have hy := hxy.isStarProjection_right.isIdempotentElem
  obtain ⟨v₀, hv₀x, hv₀y, hv₀⟩ := hxy.exists_mul_conjTranspose_mul_self_eq
  obtain ⟨w, rfl⟩ := Matrix.map_surjective (Unitization.starMap_surjective hπ) v₀
  -- `w⋆ w` and `w w⋆` are further lifts of the two projections.
  have hwx : (wᴴ * w).map (Unitization.starMap π) = x.map (Unitization.starMap π) := by
    rw [Matrix.map_mul, conjTranspose_map _ fun a ↦ map_star _ a, hv₀x]
  have hwy : (w * wᴴ).map (Unitization.starMap π) = y.map (Unitization.starMap π) := by
    rw [Matrix.map_mul, conjTranspose_map _ fun a ↦ map_star _ a, hv₀y]
  obtain ⟨u', hu'⟩ := exists_units_map_starMap_eq_exp hι h (hwx ▸ hx)
  obtain ⟨v', hv'⟩ := exists_units_map_starMap_eq_exp hι h (hwy ▸ hy)
  have hpath := mk_eq_mk_of_path hι
    (w.projectionRotationPath.map (continuous_id'.matrix_reindex finSumFinEquiv finSumFinEquiv))
    (fun t ↦ exists_units_map_starMap_eq_exp hι h ?_)
    (coe_blockSumGL_map_eq_exp hu' (coe_one_map_eq_exp ι .zero))
    (coe_blockSumGL_map_eq_exp (coe_one_map_eq_exp ι .zero) hv')
  · rw [StableComponentGroup.mk_blockSumGL, StableComponentGroup.mk_blockSumGL, map_one, map_one,
      mul_one, one_mul] at hpath
    rw [mk_eq_mk_of_map_starMap_eq_exp hι h hwx.symm hu hu', hpath,
      mk_eq_mk_of_map_starMap_eq_exp hι h hwy hv' hv]
  · -- The rotation of `w` lifts the rotation of the partial isometry `π⁺(w)`.
    have hrot : (w.projectionRotationPath t).map (Unitization.starMap π) =
        (w.map (Unitization.starMap π)).projectionRotationPath t := by
      simp only [projectionRotationPath_apply, fromBlocks_map, Matrix.map_mul,
        conjTranspose_map _ fun a ↦ map_star (Unitization.starMap π) a,
        Matrix.map_smul _ _ fun a ↦ map_smul (Unitization.starMap π) _ a]
    rw [Path.map_coe, Function.comp_apply, reindex_apply, ← submatrix_map, hrot]
    exact ((isStarProjection_projectionRotationPath hv₀ t).isMurrayVonNeumannEquivalent_reindex
      finSumFinEquiv).isStarProjection_right.isIdempotentElem

/-- A matrix projection over `Q⁺` has a lift `x` over `A⁺` and an invertible matrix over `J⁺` with
image `exp (2πi x)`. -/
private theorem exists_lift (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : ∀ a, π a = 0 → a ∈ Set.range ι) {k : ℕ} {e : Matrix (Fin k) (Fin k) (Unitization ℂ Q)}
    (he : IsStarProjection e) :
    ∃ (x : Matrix (Fin k) (Fin k) (Unitization ℂ A)) (u : GL (Fin k) (Unitization ℂ J)),
      x.map (Unitization.starMap π) = e ∧
        (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
          exp ((2 * Real.pi * Complex.I) • x) := by
  obtain ⟨x, rfl⟩ := Matrix.map_surjective (Unitization.starMap_surjective hπ) e
  obtain ⟨u, hu⟩ := exists_units_map_starMap_eq_exp hι h he.isIdempotentElem
  exact ⟨x, u, rfl, hu⟩

/-- The class in `π₀GL_∞(J⁺)` of the exponential of a lift of a projection over `Q⁺`. -/
private noncomputable def expClass (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : ∀ a, π a = 0 → a ∈ Set.range ι) {k : ℕ} (e : Matrix (Fin k) (Fin k) (Unitization ℂ Q))
    (he : IsStarProjection e) : StableComponentGroup (Unitization ℂ J) :=
  StableComponentGroup.mk _ k (exists_lift hι hπ h he).choose_spec.choose

private theorem expClass_eq (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : ∀ a, π a = 0 → a ∈ Set.range ι) {k l : ℕ} {e : Matrix (Fin k) (Fin k) (Unitization ℂ Q)}
    (he : IsStarProjection e) {x : Matrix (Fin l) (Fin l) (Unitization ℂ A)}
    (hx : IsMurrayVonNeumannEquivalent e (x.map (Unitization.starMap π)))
    {u : GL (Fin l) (Unitization ℂ J)}
    (hu : (u : Matrix (Fin l) (Fin l) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • x)) :
    expClass hι hπ h e he = StableComponentGroup.mk _ l u := by
  obtain ⟨hy, hv⟩ := (exists_lift hι hπ h he).choose_spec.choose_spec
  exact mk_eq_mk_of_isMurrayVonNeumannEquivalent hι hπ h (hy.symm ▸ hx) hv hu

/-- The exponential class of a projection which lifts to an idempotent is trivial. -/
private theorem expClass_eq_one (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : ∀ a, π a = 0 → a ∈ Set.range ι) {k : ℕ} {x : Matrix (Fin k) (Fin k) (Unitization ℂ A)}
    (hx : IsIdempotentElem x) (he : IsStarProjection (x.map (Unitization.starMap π))) :
    expClass hι hπ h _ he = 1 := by
  rw [expClass_eq hι hπ h he (.refl he) (coe_one_map_eq_exp ι hx), map_one]

variable (π ι) in
/-- The exponential map on the projection monoid `V(Q⁺)`. -/
private noncomputable def expProjectionMonoid (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : ∀ a, π a = 0 → a ∈ Set.range ι) :
    ProjectionMonoid (Unitization ℂ Q) →+ Additive (StableComponentGroup (Unitization ℂ J)) where
  toFun := ProjectionMonoid.lift (fun e he ↦ Additive.ofMul (expClass hι hπ h e he))
    fun {k l e f} he hf hef ↦ by
      obtain ⟨x, u, rfl, hu⟩ := exists_lift hι hπ h hf
      rw [expClass_eq hι hπ h he hef hu,
        expClass_eq hι hπ h hf (.refl hf) hu]
  map_zero' := by
    have h0 : (0 : Matrix (Fin 0) (Fin 0) (Unitization ℂ Q)) =
        (0 : Matrix (Fin 0) (Fin 0) (Unitization ℂ A)).map (Unitization.starMap π) :=
      Subsingleton.elim _ _
    rw [← ProjectionMonoid.mk_zero (m := Fin 0), ProjectionMonoid.lift_mk, ← ofMul_one]
    simp only [h0]
    rw [expClass_eq_one hι hπ h .zero]
  map_add' p q := by
    induction p using ProjectionMonoid.ind with | mk k e he => ?_
    induction q using ProjectionMonoid.ind with | mk l f hf => ?_
    obtain ⟨x, u, rfl, hu⟩ := exists_lift hι hπ h he
    obtain ⟨y, v, rfl, hv⟩ := exists_lift hι hπ h hf
    rw [← ProjectionMonoid.mk_fromBlocks he hf,
      ProjectionMonoid.lift_mk_of_equiv _ _ _ finSumFinEquiv, ProjectionMonoid.lift_mk,
      ProjectionMonoid.lift_mk, ← ofMul_mul,
      expClass_eq hι hπ h he (.refl he) hu,
      expClass_eq hι hπ h hf (.refl hf) hv,
      ← StableComponentGroup.mk_blockSumGL (u, v)]
    refine congrArg _ (expClass_eq hι hπ h _ ?_ (coe_blockSumGL_map_eq_exp hu hv))
    rw [map_reindex_fromBlocks]
    exact .refl ((he.fromBlocks_zero₁₂_zero₂₁ hf).isMurrayVonNeumannEquivalent_reindex
      _).isStarProjection_right

/-- The value of the exponential map on `V(Q⁺)` at the class of a projection. -/
private theorem expProjectionMonoid_mk (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : ∀ a, π a = 0 → a ∈ Set.range ι) {k : ℕ} {e : Matrix (Fin k) (Fin k) (Unitization ℂ Q)}
    (he : IsStarProjection e) :
    expProjectionMonoid π ι hι hπ h (ProjectionMonoid.mk e he) =
      Additive.ofMul (expClass hι hπ h e he) := by
  rw [expProjectionMonoid, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ProjectionMonoid.lift_mk]

end Class

end UnitizationKZero

namespace ProjectionKZero

open UnitizationKZero

variable {J A Q : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q] {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q}

variable (ι π) in
/-- **The exponential map on `K₀(Q⁺)`** of an extension `0 → J → A → Q → 0`, with values in
`π₀GL_∞(J⁺)`: the class of a matrix projection `e` over `Q⁺` goes to the class of the invertible
matrix over `J⁺` with image `exp (2πi x)`, for any matrix `x` over `A⁺` lifting `e`
(`TauCeti.ProjectionKZero.exponentialMap_of_mk`). -/
noncomputable def exponentialMap (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    ProjectionKZero (Unitization ℂ Q) →+ Additive (StableComponentGroup (Unitization ℂ J)) :=
  GrothendieckAddGroup.lift (expProjectionMonoid π ι hι hπ fun a ↦ (h a).1)

/-- **The exponential map does not depend on the lift.** If a matrix `x` over `A⁺`, self-adjoint or
not, lifts the projection `e` over `Q⁺`, and the invertible matrix `u` over `J⁺` has image
`exp (2πi x)` (`TauCeti.UnitizationKZero.exists_units_map_starMap_eq_exp`), then the exponential map
sends the class of `e` to the class of `u`. -/
theorem exponentialMap_of_mk (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {k : ℕ} {e : Matrix (Fin k) (Fin k) (Unitization ℂ Q)}
    (he : IsStarProjection e) {x : Matrix (Fin k) (Fin k) (Unitization ℂ A)}
    (hx : x.map (Unitization.starMap π) = e) {u : GL (Fin k) (Unitization ℂ J)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • x)) :
    exponentialMap ι π hι hπ h (GrothendieckAddGroup.of (ProjectionMonoid.mk e he)) =
      Additive.ofMul (StableComponentGroup.mk _ k u) := by
  subst hx
  rw [exponentialMap, GrothendieckAddGroup.lift_apply_of, expProjectionMonoid_mk,
    expClass_eq hι hπ (fun a ↦ (h a).1) he (.refl he) hu]

/-- The exponential map vanishes on the class of a projection over `Q⁺` which lifts to an idempotent
matrix over `A⁺`. -/
theorem exponentialMap_of_mk_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) {k : ℕ} {e : Matrix (Fin k) (Fin k) (Unitization ℂ Q)}
    (he : IsStarProjection e) {x : Matrix (Fin k) (Fin k) (Unitization ℂ A)}
    (hx : IsIdempotentElem x) (hxe : x.map (Unitization.starMap π) = e) :
    exponentialMap ι π hι hπ h (GrothendieckAddGroup.of (ProjectionMonoid.mk e he)) = 0 := by
  rw [exponentialMap_of_mk hι hπ h he hxe (coe_one_map_eq_exp ι hx), map_one, ofMul_one]

/-- **Unitary representatives.** A projection `e` over `Q⁺` has a self-adjoint lift `x` over `A⁺`,
and then `exp (2πi x)` is the image of a unitary matrix over `J⁺`, whose class is the value of the
exponential map at the class of `e`. -/
theorem exists_mem_unitary_exponentialMap_of_mk (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {k : ℕ}
    {e : Matrix (Fin k) (Fin k) (Unitization ℂ Q)} (he : IsStarProjection e) :
    ∃ (x : Matrix (Fin k) (Fin k) (Unitization ℂ A)) (u : GL (Fin k) (Unitization ℂ J)),
      IsSelfAdjoint x ∧ x.map (Unitization.starMap π) = e ∧
        (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)) ∈ unitary _ ∧
        (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
          exp ((2 * Real.pi * Complex.I) • x) ∧
        exponentialMap ι π hι hπ h (GrothendieckAddGroup.of (ProjectionMonoid.mk e he)) =
          Additive.ofMul (StableComponentGroup.mk _ k u) := by
  obtain ⟨y, -, hy, -⟩ := exists_lift hι hπ (fun a ↦ (h a).1) he
  -- The real part of any lift is a self-adjoint lift.
  have hx : ((2⁻¹ : ℂ) • (y + star y)).map (Unitization.starMap π) = e := by
    rw [Matrix.map_smul _ _ fun a ↦ map_smul (Unitization.starMap π) _ a,
      Matrix.map_add _ (map_add _), star_map, hy, he.isSelfAdjoint.star_eq, ← two_smul ℂ e,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hsa : IsSelfAdjoint ((2⁻¹ : ℂ) • (y + star y)) :=
    .smul (by simp [isSelfAdjoint_iff]) (.add_star_self y)
  obtain ⟨u, hu⟩ := exists_units_map_starMap_eq_exp hι (fun a ↦ (h a).1)
    (hx.symm ▸ he.isIdempotentElem)
  exact ⟨_, u, hsa, hx, mem_unitary_of_map_starMap_eq_exp hι hsa hu, hu,
    exponentialMap_of_mk hι hπ h he hx hu⟩

/-- The exponential map vanishes on the image of `K₀(ℂ)` under the scalar inclusion. -/
theorem exponentialMap_comp_inl (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (exponentialMap ι π hι hπ h).comp (UnitizationKZero.inl ℂ Q) = 0 :=
  GrothendieckAddGroup.addHom_ext fun p ↦ by
    induction p using ProjectionMonoid.ind with | mk k q hq => ?_
    rw [AddMonoidHom.comp_apply, UnitizationKZero.inl_def, ProjectionKZero.map_of_mk, zero_apply]
    refine exponentialMap_of_mk_eq_zero hι hπ h _
      (hq.matrix_map (StarAlgHom.ofId ℂ (Unitization ℂ A))).isIdempotentElem ?_
    ext i j : 1
    simp

/-- The exponential map vanishes on every class coming from `K₀(ℂ)` by the scalar inclusion. -/
@[simp]
theorem exponentialMap_inl (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (q : ProjectionKZero ℂ) :
    exponentialMap ι π hι hπ h (UnitizationKZero.inl ℂ Q q) = 0 :=
  DFunLike.congr_fun (exponentialMap_comp_inl hι hπ h) q

/-- The map `K₀(A⁺) → K₀(Q⁺)` induced by `π`, followed by the exponential map, is zero. -/
theorem exponentialMap_comp_map_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (exponentialMap ι π hι hπ h).comp
      (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap π))) = 0 :=
  GrothendieckAddGroup.addHom_ext fun p ↦ by
    induction p using ProjectionMonoid.ind with | mk k e he => ?_
    rw [AddMonoidHom.comp_apply, ProjectionKZero.map_of_mk, zero_apply]
    exact exponentialMap_of_mk_eq_zero hι hπ h _ he.isIdempotentElem
      (by rw [NonUnitalStarRingHom.coe_ofClass])

/-- The exponential map vanishes on every class of `K₀(Q⁺)` that comes from `K₀(A⁺)`. -/
@[simp]
theorem exponentialMap_map_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (x : ProjectionKZero (Unitization ℂ A)) :
    exponentialMap ι π hι hπ h
      (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap π)) x) = 0 :=
  DFunLike.congr_fun (exponentialMap_comp_map_eq_zero hι hπ h) x

/-- The exponential map followed by the map `π₀GL_∞(J⁺) → π₀GL_∞(A⁺)` induced by `ι` is zero. -/
theorem map_comp_exponentialMap_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (MonoidHom.toAdditive (StableComponentGroup.map
      (Unitization.starMap ι : Unitization ℂ J →+* Unitization ℂ A)
      (Unitization.continuous_starMap ι))).comp (exponentialMap ι π hι hπ h) = 0 :=
  GrothendieckAddGroup.addHom_ext fun p ↦ by
    induction p using ProjectionMonoid.ind with | mk k e he => ?_
    obtain ⟨x, u, hx, hu⟩ := exists_lift hι hπ (fun a ↦ (h a).1) he
    obtain ⟨E, -, hEmem, hE⟩ := exists_continuous_units_exp (A := A) (n := Fin k)
    have huE : Units.map ((Unitization.starMap ι :
        Unitization ℂ J →+* Unitization ℂ A).mapMatrix (m := Fin k)).toMonoidHom u = E x :=
      Units.ext (by simpa [hE] using hu)
    rw [AddMonoidHom.comp_apply, exponentialMap_of_mk hι hπ h he hx hu, zero_apply,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, StableComponentGroup.map_mk, huE,
      StableComponentGroup.mk_eq_one_of_mem_connectedComponentOfOne (hEmem x), ofMul_one]

/-- The map `π₀GL_∞(J⁺) → π₀GL_∞(A⁺)` induced by `ι` sends every value of the exponential map to
the identity. -/
@[simp]
theorem map_toMul_exponentialMap_eq_one (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (x : ProjectionKZero (Unitization ℂ Q)) :
    StableComponentGroup.map (Unitization.starMap ι : Unitization ℂ J →+* Unitization ℂ A)
      (Unitization.continuous_starMap ι) (exponentialMap ι π hι hπ h x).toMul = 1 :=
  ofMul_eq_zero.1 <| by
    simpa only [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, zero_apply] using
      DFunLike.congr_fun (map_comp_exponentialMap_eq_zero hι hπ h) x

section Naturality

variable {J' A' Q' : Type*} [NonUnitalCStarAlgebra J'] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra Q'] {ι' : J' →⋆ₙₐ[ℂ] A'} {π' : A' →⋆ₙₐ[ℂ] Q'} {α : J →⋆ₙₐ[ℂ] J'}
  {β : A →⋆ₙₐ[ℂ] A'} {γ : Q →⋆ₙₐ[ℂ] Q'}

/-- **Naturality of the exponential map** on `K₀` of unitizations, for a morphism of extensions
`α : J → J'`, `β : A → A'`, `γ : Q → Q'`. -/
theorem exponentialMap_comp_map (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (hι' : Function.Injective ι') (hπ' : Function.Surjective π')
    (h' : Function.Exact ι' π') (hαβ : β.comp ι = ι'.comp α) (hβγ : π'.comp β = γ.comp π) :
    (exponentialMap ι' π' hι' hπ' h').comp
        (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap γ))) =
      (MonoidHom.toAdditive (StableComponentGroup.map
        (Unitization.starMap α : Unitization ℂ J →+* Unitization ℂ J')
        (Unitization.continuous_starMap α))).comp (exponentialMap ι π hι hπ h) :=
  GrothendieckAddGroup.addHom_ext fun p ↦ by
    induction p using ProjectionMonoid.ind with | mk k e he => ?_
    obtain ⟨x, u, rfl, hu⟩ := exists_lift hι hπ (fun a ↦ (h a).1) he
    rw [AddMonoidHom.comp_apply, ProjectionKZero.map_of_mk, AddMonoidHom.comp_apply,
      exponentialMap_of_mk hι hπ h he rfl hu, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      StableComponentGroup.map_mk]
    refine exponentialMap_of_mk hι' hπ' h' _ (x := x.map (Unitization.starMap β)) ?_ ?_
    · rw [Matrix.map_map, Unitization.starMap_comp_starMap_of_comp_eq hβγ, ← Matrix.map_map,
        NonUnitalStarRingHom.coe_ofClass]
    · rw [← map_starMap_exp_smul, ← hu, Matrix.map_map,
        Unitization.starMap_comp_starMap_of_comp_eq hαβ, ← Matrix.map_map, Units.coe_map]
      simp

/-- Naturality of the exponential map on `K₀` of unitizations, applied to a class. -/
theorem exponentialMap_map (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (hι' : Function.Injective ι') (hπ' : Function.Surjective π')
    (h' : Function.Exact ι' π') (hαβ : β.comp ι = ι'.comp α) (hβγ : π'.comp β = γ.comp π)
    (x : ProjectionKZero (Unitization ℂ Q)) :
    exponentialMap ι' π' hι' hπ' h'
        (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap γ)) x) =
      Additive.ofMul (StableComponentGroup.map
        (Unitization.starMap α : Unitization ℂ J →+* Unitization ℂ J')
        (Unitization.continuous_starMap α) (exponentialMap ι π hι hπ h x).toMul) := by
  simpa only [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply] using
    DFunLike.congr_fun (exponentialMap_comp_map hι hπ h hι' hπ' h' hαβ hβγ) x

end Naturality

end ProjectionKZero

namespace UnitizationKZero

variable {J A Q : Type*} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra Q] {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q}

variable (ι π) in
/-- **The exponential map** `δ₀ : K₀(Q) → K₁(J)` of an extension `0 → J → A → Q → 0` of
C⋆-algebras: if `e` is a matrix projection over `Q⁺` with scalar part `p`, then `[e] - [p]` goes to
the class of the invertible matrix over `J⁺` with image `exp (2πi x)`, for any matrix `x` over `A⁺`
lifting `e` (`TauCeti.UnitizationKZero.coe_toMul_exponentialMap_of_coe_eq_sub`). -/
noncomputable def exponentialMap (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : UnitizationKZero ℂ Q →+ Additive (UnitizationKOne ℂ J) :=
  (MonoidHom.toAdditive UnitizationKOne.equivStableComponentGroup.symm.toMonoidHom).comp
    ((ProjectionKZero.exponentialMap ι π hι hπ h).comp (UnitizationKZero ℂ Q).subtype)

/-- The class underlying `δ₀(x)` is the value of the exponential map on `K₀(Q⁺)`. -/
@[simp]
theorem coe_toMul_exponentialMap (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (x : UnitizationKZero ℂ Q) :
    ((exponentialMap ι π hι hπ h x).toMul : StableComponentGroup (Unitization ℂ J)) =
      (ProjectionKZero.exponentialMap ι π hι hπ h x).toMul :=
  UnitizationKOne.coe_equivStableComponentGroup_symm_apply _

/-- **The exponential map on representatives.** If a class of `K₀(Q)` is `[e] - [q]` for a matrix
projection `e` over `Q⁺` and a scalar projection `q`, the matrix `x` over `A⁺` lifts `e`, and the
invertible matrix `u` over `J⁺` has image `exp (2πi x)`, then `δ₀` sends it to the class of `u`. -/
theorem coe_toMul_exponentialMap_of_coe_eq_sub (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {y : UnitizationKZero ℂ Q} {k : ℕ}
    {e : Matrix (Fin k) (Fin k) (Unitization ℂ Q)} (he : IsStarProjection e)
    {q : ProjectionKZero ℂ}
    (hy : (y : ProjectionKZero (Unitization ℂ Q)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk e he) - inl ℂ Q q)
    {x : Matrix (Fin k) (Fin k) (Unitization ℂ A)} (hx : x.map (Unitization.starMap π) = e)
    {u : GL (Fin k) (Unitization ℂ J)}
    (hu : (u : Matrix (Fin k) (Fin k) (Unitization ℂ J)).map (Unitization.starMap ι) =
      exp ((2 * Real.pi * Complex.I) • x)) :
    ((exponentialMap ι π hι hπ h y).toMul : StableComponentGroup (Unitization ℂ J)) =
      StableComponentGroup.mk _ k u := by
  rw [coe_toMul_exponentialMap, hy, map_sub, ProjectionKZero.exponentialMap_inl, sub_zero,
    ProjectionKZero.exponentialMap_of_mk hι hπ h he hx hu, toMul_ofMul]

/-- The exponential map `δ₀` vanishes on every class of `K₀(Q)` that comes from `K₀(A)`. -/
@[simp]
theorem exponentialMap_map_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (x : UnitizationKZero ℂ A) :
    exponentialMap ι π hι hπ h (map π x) = 0 := by
  apply Additive.toMul.injective
  ext
  rw [coe_toMul_exponentialMap, coe_map, ProjectionKZero.exponentialMap_map_eq_zero, toMul_zero,
    toMul_zero, OneMemClass.coe_one]

/-- **`δ₀ ∘ K₀(π) = 0`.** The map `K₀(A) → K₀(Q)` followed by the exponential map is zero. -/
theorem exponentialMap_comp_map_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) : (exponentialMap ι π hι hπ h).comp (map π) = 0 :=
  AddMonoidHom.ext fun x ↦ by
    rw [AddMonoidHom.comp_apply, exponentialMap_map_eq_zero, zero_apply]

/-- The exponential map of an extension split by a star homomorphism `s : Q → A` is zero. -/
theorem exponentialMap_eq_zero_of_comp_eq_id (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (h : Function.Exact ι π) {s : Q →⋆ₙₐ[ℂ] A}
    (hs : π.comp s = .id ℂ Q) : exponentialMap ι π hι hπ h = 0 := by
  rw [← AddMonoidHom.comp_id (exponentialMap ι π hι hπ h), ← map_id, ← hs, map_comp,
    ← AddMonoidHom.comp_assoc, exponentialMap_comp_map_eq_zero, AddMonoidHom.zero_comp]

/-- The map `K₁(J) → K₁(A)` sends every value of the exponential map `δ₀` to the identity. -/
@[simp]
theorem map_toMul_exponentialMap_eq_one (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (x : UnitizationKZero ℂ Q) :
    UnitizationKOne.map ι (exponentialMap ι π hι hπ h x).toMul = 1 := by
  ext
  rw [UnitizationKOne.coe_map, coe_toMul_exponentialMap,
    ProjectionKZero.map_toMul_exponentialMap_eq_one, OneMemClass.coe_one]

/-- **`K₁(ι) ∘ δ₀ = 0`.** The exponential map followed by the map `K₁(J) → K₁(A)` is zero. -/
theorem map_comp_exponentialMap_eq_zero (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) :
    (MonoidHom.toAdditive (UnitizationKOne.map ι)).comp (exponentialMap ι π hι hπ h) = 0 :=
  AddMonoidHom.ext fun x ↦ by
    rw [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply,
      map_toMul_exponentialMap_eq_one, ofMul_one, zero_apply]

section Naturality

variable {J' A' Q' : Type*} [NonUnitalCStarAlgebra J'] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra Q'] {ι' : J' →⋆ₙₐ[ℂ] A'} {π' : A' →⋆ₙₐ[ℂ] Q'} {α : J →⋆ₙₐ[ℂ] J'}
  {β : A →⋆ₙₐ[ℂ] A'} {γ : Q →⋆ₙₐ[ℂ] Q'}

/-- Naturality of the exponential map, applied to a class: `δ₀'(K₀(γ)(x)) = K₁(α)(δ₀(x))` for a
morphism of extensions `α : J → J'`, `β : A → A'`, `γ : Q → Q'`. -/
theorem exponentialMap_map (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (hι' : Function.Injective ι') (hπ' : Function.Surjective π')
    (h' : Function.Exact ι' π') (hαβ : β.comp ι = ι'.comp α) (hβγ : π'.comp β = γ.comp π)
    (x : UnitizationKZero ℂ Q) :
    exponentialMap ι' π' hι' hπ' h' (map γ x) =
      Additive.ofMul (UnitizationKOne.map α (exponentialMap ι π hι hπ h x).toMul) := by
  apply Additive.toMul.injective
  ext
  rw [coe_toMul_exponentialMap, coe_map,
    ProjectionKZero.exponentialMap_map hι hπ h hι' hπ' h' hαβ hβγ, toMul_ofMul, toMul_ofMul,
    UnitizationKOne.coe_map, coe_toMul_exponentialMap]

/-- **Naturality of the exponential map.** A morphism of extensions, given by star homomorphisms
`α : J → J'`, `β : A → A'` and `γ : Q → Q'` with `β ∘ ι = ι' ∘ α` and `π' ∘ β = γ ∘ π`, intertwines
the exponential maps: `δ₀' ∘ K₀(γ) = K₁(α) ∘ δ₀`. -/
theorem exponentialMap_comp_map (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (h : Function.Exact ι π) (hι' : Function.Injective ι') (hπ' : Function.Surjective π')
    (h' : Function.Exact ι' π') (hαβ : β.comp ι = ι'.comp α) (hβγ : π'.comp β = γ.comp π) :
    (exponentialMap ι' π' hι' hπ' h').comp (map γ) =
      (MonoidHom.toAdditive (UnitizationKOne.map α)).comp (exponentialMap ι π hι hπ h) :=
  AddMonoidHom.ext fun x ↦ by
    rw [AddMonoidHom.comp_apply, exponentialMap_map hι hπ h hι' hπ' h' hαβ hβγ,
      AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply]

end Naturality

end UnitizationKZero

end TauCeti
