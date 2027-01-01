/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.Multivector.Bivector
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.Multivector.Splitting.Basic
import TauCeti.Geometry.Manifold.Multivector.Poisson.Basic
import TauCeti.Geometry.Manifold.Multivector.Splitting.Step
import TauCeti.Geometry.Manifold.Multivector.Splitting.Weinstein

/-!
# Examples of splitting charts

The two extreme cases of a splitting chart `(p, q, y)` of a bivector field, and two bivector fields
whose rank is not constant.

* The zero bivector field has rank zero, and a splitting chart of it on a nonempty domain has an
  empty family `(p, q)` of canonical pairs.
* On the symplectic plane there are no transverse coordinates: the global coordinates `(x, p)` are a
  splitting chart of `∂_x ∧ ∂_p` (`TauCeti.MultivectorField.isSplittingChart_planeCoordEquiv`), so
  its rank is two.
* The bivector field `x ∂_x ∧ ∂_p` on the plane, which vanishes on the line `x = 0`, is
  `∂_p ∧ ∂_q` in suitable coordinates near every point off that line.
* The bivector field of `𝔰𝔬(3)*` is the Poisson bivector field on `ℝ³` with `{x, y} = z`,
  `{y, z} = x` and `{z, x} = y` (`TauCeti.MultivectorField.so3Bivector`). It vanishes at the origin
  and has rank two elsewhere, where it is `∂_p ∧ ∂_q` in coordinates `(p, q, y)` with one transverse
  coordinate `y`.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

/-! ### The zero bivector field -/

example {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) F (((ι → ℝ) × (ι → ℝ)) × F) ∞}
    {θ : MultivectorField 𝓘(ℝ, F) F 2} (h : IsSplittingChart 0 Φ θ) {x : F} (hx : x ∈ Φ.source) :
    IsEmpty ι := by
  by_contra hι
  rw [not_isEmpty_iff] at hι
  exact h.apply_ne_zero hx rfl

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : F) :
    (0 : MultivectorField 𝓘(ℝ, F) F 2).rank x = 0 :=
  rank_zero x

/-! ### The symplectic plane -/

/-- The coordinates `(x, p)` of the plane, as a pair of families indexed by `Unit`, with values in
the zero space as transverse coordinate. -/
def planeCoordEquiv : (ℝ × ℝ) ≃L[ℝ] ((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ) :=
  ((ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm.prodCongr
    (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm).trans
      (ContinuousLinearEquiv.prodUnique ℝ _ (Fin 0 → ℝ)).symm

@[simp]
theorem planeCoordEquiv_apply (z : ℝ × ℝ) :
    planeCoordEquiv z = ((fun _ ↦ z.1, fun _ ↦ z.2), 0) := by
  ext i <;> first | rfl | exact i.elim0

/-- The coordinates `(x, p)` are a splitting chart of the bivector field `∂_x ∧ ∂_p` of the
symplectic plane, with one canonical pair and no transverse coordinates. -/
theorem isSplittingChart_planeCoordEquiv :
    IsSplittingChart planeBivector planeCoordEquiv.toPartialDiffeomorph 0 := by
  rw [isSplittingChart_iff]
  intro z _ α β
  have h1 : planeCoordEquiv (1, 0) = ((Pi.single () 1, 0), 0) :=
    Prod.ext (by ext i <;> simp) (Subsingleton.elim _ _)
  have h2 : planeCoordEquiv (0, 1) = ((0, Pi.single () 1), 0) :=
    Prod.ext (by ext i <;> simp) (Subsingleton.elim _ _)
  let L : ℝ × ℝ →L[ℝ] ((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ) := planeCoordEquiv
  have hL : mvfderiv 𝓘(ℝ, ℝ × ℝ) (planeCoordEquiv.toPartialDiffeomorph (n := ∞)) z = L := by
    rw [ContinuousLinearEquiv.coe_toPartialDiffeomorph, mvfderiv_eq_fderiv,
      ContinuousLinearEquiv.fderiv]
    -- The tangent space of the plane is the plane, by definition.
    rfl
  rw [hL]
  refine (constWedge_apply (1, 0) (0, 1) z ![α.comp L, β.comp L]).trans ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearMap.comp_apply, L,
    ContinuousLinearEquiv.coe_coe, h1, h2]
  simp
  ring

/-- The bivector field of the symplectic plane has rank two at every point. -/
example (z : ℝ × ℝ) : planeBivector.rank z = 2 := by
  have h := isSplittingChart_planeCoordEquiv.rank_eq (x := z) (by simp)
  rwa [rank_zero, Fintype.card_unit] at h

/-! ### A bivector field vanishing on a line -/

example {z : ℝ × ℝ} (hz : z.1 ≠ 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ))
      (ℝ × ℝ) (((Unit → ℝ) × (Unit → ℝ)) × (Fin 0 → ℝ)) ∞,
      z ∈ Φ.source ∧ Φ z = 0 ∧ IsSplittingChart (planeX • planeBivector) Φ 0 := by
  refine BoundarylessManifold.isInteriorPoint.exists_isSplittingChart_zero_of_finrank_eq_two ?_
    (by simp)
  intro h0
  -- At `z` the bracket of `x` and `p` is the first coordinate of `z`.
  have h : (planeX • planeBivector).poissonBracket planeX planeP z = z.1 := by
    rw [smul_poissonBracket, ContMDiffMap.coe_mul, Pi.mul_apply, constWedge_poissonBracket_apply]
    simp
  rw [poissonBracket_apply, h0] at h
  exact hz h.symm

/-! ### The dual of `𝔰𝔬(3)` -/

section SO3

local notation "e" => fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ℝ)

/-- The bivector field `z ∂_x ∧ ∂_y + x ∂_y ∧ ∂_z + y ∂_z ∧ ∂_x` on `ℝ³`, with coordinates
`x = x₀`, `y = x₁`, `z = x₂`. It is the Lie–Poisson structure of `𝔰𝔬(3)*`: `{x, y} = z` and cyclic
permutations. -/
def so3Bivector : MultivectorField 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 2 :=
  coord 2 • constWedge (e 0) (e 1) + coord 0 • constWedge (e 1) (e 2) +
    coord 1 • constWedge (e 2) (e 0)

/-- The linear function `z ↦ ⟨z, a × b⟩` on `ℝ³`, for linear functions `a` and `b`. -/
private def crossFunctional (a b : (Fin 3 → ℝ) →L[ℝ] ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (a (e 0) * b (e 1) - b (e 0) * a (e 1)) • .proj 2 +
    (a (e 1) * b (e 2) - b (e 1) * a (e 2)) • .proj 0 +
    (a (e 2) * b (e 0) - b (e 2) * a (e 0)) • .proj 1

/-- The bracket of two linear functions is the linear function given by their cross product. -/
private theorem so3Bivector_poissonBracket (a b : (Fin 3 → ℝ) →L[ℝ] ℝ) :
    so3Bivector.poissonBracket (.ofContDiff a a.contDiff) (.ofContDiff b b.contDiff) =
      .ofContDiff _ (crossFunctional a b).contDiff := by
  ext z
  simp only [so3Bivector, crossFunctional, add_poissonBracket, smul_poissonBracket,
    ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
    constWedge_poissonBracket_apply, ContMDiffMap.coe_ofContDiff, ContinuousLinearMap.proj_apply,
    add_apply, smul_apply, smul_eq_mul]
  ring

/-- The bivector field of `𝔰𝔬(3)*` is Poisson. -/
theorem isPoisson_so3Bivector : so3Bivector.IsPoisson := by
  refine (isPoisson_iff_jacobi_linear _).2 fun a b c ↦ ?_
  simp only [so3Bivector_poissonBracket]
  ext z
  simp [crossFunctional]
  ring

example : so3Bivector.poissonBracket (coord 0) (coord 1) = coord 2 := by
  refine (so3Bivector_poissonBracket _ _).trans ?_
  ext z
  simp [crossFunctional]

/-- At the origin the bivector field of `𝔰𝔬(3)*` has rank zero. -/
theorem rank_so3Bivector_zero : so3Bivector.rank 0 = 0 := by
  refine rank_eq_zero_iff.2 (ContinuousAlternatingMap.ext fun α ↦ ?_)
  have h (i : Fin 3) (P : MultivectorField 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 2) :
      (coord i • P) 0 = 0 := by
    rw [ContMDiffSection.smul_apply]
    simp
  simp [so3Bivector, h]

/-- Away from the origin the bivector field of `𝔰𝔬(3)*` has rank two: the rank is even, at most
three, and not zero, since the brackets of the coordinate functions are the coordinates. -/
theorem rank_so3Bivector {z : Fin 3 → ℝ} (hz : z ≠ 0) : so3Bivector.rank z = 2 := by
  have hne : so3Bivector z ≠ 0 := by
    intro h0
    have h (i j : Fin 3) : so3Bivector.poissonBracket (coord i) (coord j) z = 0 := by
      rw [poissonBracket_apply, h0]
      rfl
    have hbr (i j : Fin 3) :=
      (congr($(so3Bivector_poissonBracket (.proj i) (.proj j)) z)).symm.trans (h i j)
    have h2 : z 2 = 0 := by simpa [crossFunctional] using hbr 0 1
    have h0 : z 0 = 0 := by simpa [crossFunctional] using hbr 1 2
    have h1 : z 1 = 0 := by simpa [crossFunctional] using hbr 2 0
    exact hz (funext (Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩))
  have h1 := rank_eq_zero_iff.not.2 hne
  have h2 := so3Bivector.rank_le_finrank z
  obtain ⟨r, hr⟩ := so3Bivector.even_rank z
  rw [Module.finrank_fin_fun] at h2
  omega

/-- Near every point of `𝔰𝔬(3)*` other than the origin there are coordinates `(p, q, y)` with one
transverse coordinate `y` in which the bivector field is `∂_p ∧ ∂_q`. -/
example {z : Fin 3 → ℝ} (hz : z ≠ 0) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ((Unit → ℝ) × (Unit → ℝ)) × ℝ)
      (Fin 3 → ℝ) (((Unit → ℝ) × (Unit → ℝ)) × ℝ) ∞,
      z ∈ Φ.source ∧ Φ z = 0 ∧ IsSplittingChart so3Bivector Φ 0 :=
  isPoisson_so3Bivector.exists_isSplittingChart_zero BoundarylessManifold.isInteriorPoint
    ((isOpen_ne.eventually_mem hz).mono fun _ h ↦ rank_so3Bivector h) (by simp)

end SO3

end TauCeti.MultivectorField
