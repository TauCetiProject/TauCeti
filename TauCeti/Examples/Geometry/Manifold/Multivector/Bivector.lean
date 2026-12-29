/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.Multivector.Poisson.Basic
public import TauCeti.Geometry.Manifold.Multivector.Sharp
public import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Examples: brackets of bivector fields on vector spaces

* The constant bivector field `∂_u ∧ ∂_v` on a finite-dimensional real vector space `E` brackets two
  linear functions `ℓ₁`, `ℓ₂` to the constant `ℓ₁(u) ℓ₂(v) - ℓ₂(u) ℓ₁(v)`
  (`TauCeti.MultivectorField.constWedge_poissonBracket_apply`), so the constant-coefficient
  bivector fields `∑ₚ cₚ ∂_{uₚ} ∧ ∂_{vₚ}` are Poisson
  (`TauCeti.MultivectorField.isPoisson_sum_smul_constWedge`).
* On the plane `ℝ × ℝ` with coordinates `(x, p)`, the bivector field `∂_x ∧ ∂_p` has `{x, p} = 1`,
  and its sharp map takes `dx` to `∂_p`, so the derivation `{x, ·}` is `∂_p`. It is nondegenerate
  (`TauCeti.MultivectorField.isInvertible_sharpBundleMap_planeBivector`). Like every bivector
  field on a surface, it is Poisson (`TauCeti.MultivectorField.isPoisson_planeBivector`), and in the
  Poisson algebra of smooth functions under its bracket `⁅x, p⁆ = 1`. So is `x ∂_x ∧ ∂_p`, with a
  non-constant coefficient.
* On `ℝ³` with coordinates `(x, y, z)`, the bivector field `∂_x ∧ ∂_y + y ∂_y ∧ ∂_z` has
  `{x, y} = 1`, `{y, z} = y` and `{x, z} = 0`. Its bracket violates the Jacobi identity:
  `{x, {y, z}} + {y, {z, x}} + {z, {x, y}} = 1`, so it is not a Poisson bivector field
  (`TauCeti.MultivectorField.not_isPoisson_notPoissonBivector`).
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The constant bivector field `∂_u ∧ ∂_v` on a vector space `E`. -/
def constWedge (u v : E) : MultivectorField 𝓘(ℝ, E) E 2 :=
  ((degreeOneEquiv 𝓘(ℝ, E) E).symm (constVectorFieldSection ∞ u)).wedge
    ((degreeOneEquiv 𝓘(ℝ, E) E).symm (constVectorFieldSection ∞ v))

/-- The constant bivector field `∂_u ∧ ∂_v` brackets two linear functions `ℓ₁`, `ℓ₂` to the
constant `ℓ₁(u) ℓ₂(v) - ℓ₂(u) ℓ₁(v)`. -/
theorem constWedge_poissonBracket_apply (u v : E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (z : E) :
    (constWedge u v).poissonBracket (.ofContDiff ℓ₁ ℓ₁.contDiff) (.ofContDiff ℓ₂ ℓ₂.contDiff) z =
      ℓ₁ u * ℓ₂ v - ℓ₂ u * ℓ₁ v := by
  simp [constWedge]

/-- The value of the constant bivector field `∂_u ∧ ∂_v` on two covectors. -/
theorem constWedge_apply (u v z : E) (α : Fin 2 → (E →L[ℝ] ℝ)) :
    constWedge u v z α = α 0 u * α 1 v - α 1 u * α 0 v := by
  have h (ℓ : E →L[ℝ] ℝ) : mvfderiv 𝓘(ℝ, E) ℓ z = ℓ :=
    ContinuousLinearMap.ext fun w ↦
      (mvfderiv_eq_fderiv_apply ℓ z w).trans (DFunLike.congr_fun ℓ.fderiv w)
  rw [← constWedge_poissonBracket_apply u v (α 0) (α 1) z, poissonBracket_apply,
    ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff, h, h]
  exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Exchanging `u` and `v` changes the sign of `∂_u ∧ ∂_v`. -/
theorem constWedge_swap (u v : E) : constWedge v u = -constWedge u v := by
  ext z α
  rw [ContMDiffSection.coe_neg, Pi.neg_apply, _root_.neg_apply]
  refine (constWedge_apply v u z α).trans
    (Eq.trans ?_ (congrArg Neg.neg (constWedge_apply u v z α)).symm)
  ring

/-- The sharp map of the constant bivector field `∂_u ∧ ∂_v` takes the differential of a linear
function `ℓ` to the constant vector field `ℓ(u) ∂_v - ℓ(v) ∂_u`. -/
theorem sharp_constWedge_mvfderivDerivation (u v : E) (ℓ : E →L[ℝ] ℝ) :
    (constWedge u v).sharp (mvfderivDerivation 𝓘(ℝ, E) E (.ofContDiff ℓ ℓ.contDiff)) =
      constVectorFieldSection ∞ (ℓ u • v - ℓ v • u) := by
  ext z
  have : SeparatingDual ℝ (TangentSpace 𝓘(ℝ, E) z) := inferInstanceAs (SeparatingDual ℝ E)
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun β ↦
    ((constWedge u v).apply_sharp_apply _ z β).trans ?_
  simp [constWedge]
  ring

/-- The constant-coefficient bivector field `∑ₚ cₚ ∂_{uₚ} ∧ ∂_{vₚ}` on a vector space is Poisson,
as it brackets linear functions to constants. -/
theorem isPoisson_sum_smul_constWedge {ι : Type*} (s : Finset ι) (c : ι → ℝ) (u v : ι → E) :
    (∑ p ∈ s, c p • constWedge (u p) (v p)).IsPoisson :=
  isPoisson_of_poissonBracket_eq_algebraMap _ fun ℓ₁ ℓ₂ ↦
    ⟨∑ p ∈ s, c p * (ℓ₁ (u p) * ℓ₂ (v p) - ℓ₂ (u p) * ℓ₁ (v p)), by
      ext z
      simp [constWedge]⟩

/-- The constant bivector field `∂_u ∧ ∂_v` is Poisson. -/
theorem isPoisson_constWedge (u v : E) : (constWedge u v).IsPoisson := by
  convert isPoisson_sum_smul_constWedge {()} (fun _ ↦ 1) (fun _ ↦ u) (fun _ ↦ v) using 1
  rw [Finset.sum_singleton]
  -- `simp` does not apply `one_smul` to the scalar action on sections, so it is given explicitly.
  exact (one_smul ℝ (constWedge u v)).symm

/-! ### The canonical bivector field `∂_x ∧ ∂_p` on the plane -/

section Plane

/-- The canonical bivector field `∂_x ∧ ∂_p` on the plane `ℝ × ℝ`. -/
abbrev planeBivector : MultivectorField 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 :=
  constWedge (1, 0) (0, 1)

/-- The position coordinate `x` on the plane. -/
abbrev planeX : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ :=
  .ofContDiff (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff

/-- The momentum coordinate `p` on the plane. -/
abbrev planeP : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ :=
  .ofContDiff (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff

/-- The coordinate covectors `dx` and `dp` on the plane. -/
abbrev planeCovectors : Fin 2 → (ℝ × ℝ →L[ℝ] ℝ) :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]

/-- The canonical bivector field `∂_x ∧ ∂_p` takes the value `1` on `dx`, `dp`. -/
theorem planeBivector_apply_planeCovectors (z : ℝ × ℝ) : planeBivector z planeCovectors = 1 :=
  (constWedge_apply _ _ z planeCovectors).trans (by simp)

/-- The canonical bivector field `∂_x ∧ ∂_p` on the plane is nonzero. -/
theorem planeBivector_ne_zero : planeBivector ≠ 0 := by
  intro h
  have h₁ := planeBivector_apply_planeCovectors 0
  rw [h, ContMDiffSection.coe_zero, Pi.zero_apply] at h₁
  -- `zero_apply` does not rewrite here: `planeCovectors` are covectors of `ℝ × ℝ`, which is the
  -- tangent space at `0` only by definition.
  exact zero_ne_one ((_root_.zero_apply _).symm.trans h₁)

/-- The canonical bivector field `∂_x ∧ ∂_p` on the plane is nondegenerate. -/
theorem isInvertible_sharpBundleMap_planeBivector (z : ℝ × ℝ) :
    (planeBivector.sharpBundleMap z).IsInvertible := by
  refine (planeBivector.isInvertible_sharpBundleMap_iff z).2 fun α hα ↦ ?_
  -- Pairing `α` with `dp` and `dx` gives its two components, up to sign.
  let α' : ℝ × ℝ →L[ℝ] ℝ := α
  have h (ℓ : ℝ × ℝ →L[ℝ] ℝ) : α' (1, 0) * ℓ (0, 1) - ℓ (1, 0) * α' (0, 1) = 0 :=
    (constWedge_apply (1, 0) (0, 1) z ![α', ℓ]).symm.trans (hα ℓ)
  have h₁ : α' (1, 0) = 0 := by simpa using h (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h₂ : α' (0, 1) = 0 := by simpa using h (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hα' : α' = 0 := by
    ext
    · simpa using h₁
    · simpa using h₂
  exact hα'

/-- `{x, p} = 1` for the bivector field `∂_x ∧ ∂_p`. -/
example : planeBivector.poissonBracket planeX planeP = 1 := by
  ext z
  rw [constWedge_poissonBracket_apply]
  simp

/-- `{p, x} = -1` for the bivector field `∂_x ∧ ∂_p`. -/
example : planeBivector.poissonBracket planeP planeX = -1 := by
  ext z
  rw [constWedge_poissonBracket_apply]
  simp

/-- The sharp map of `∂_x ∧ ∂_p` takes `dx` to `∂_p`. -/
example : planeBivector.sharp (mvfderivDerivation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) planeX) =
    constVectorFieldSection ∞ ((0, 1) : ℝ × ℝ) := by
  rw [sharp_constWedge_mvfderivDerivation]
  norm_num

/-- The bivector field `∂_x ∧ ∂_p` on the plane is Poisson, as is every bivector field on a
surface. -/
theorem isPoisson_planeBivector : planeBivector.IsPoisson :=
  isPoisson_of_finrank_le_two _ (by simp)

/-- The Poisson bracket of the Poisson bivector field `∂_x ∧ ∂_p`. -/
abbrev planePoissonBracket : PoissonBracket ℝ C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; ℝ⟯ :=
  isPoisson_planeBivector.toPoissonBracket

/-- In the Poisson algebra of smooth functions of `∂_x ∧ ∂_p`, the bracket of `x` and `p` is `1`. -/
example : ⁅planePoissonBracket.toLie planeX, planePoissonBracket.toLie planeP⁆ = 1 := by
  rw [PoissonBracket.toLie_lie_toLie, ← PoissonBracket.toLie_one]
  congr 1
  ext z
  rw [IsPoisson.toPoissonBracket_apply, constWedge_poissonBracket_apply]
  simp

/-- The plane is a surface, so the bivector field `x ∂_x ∧ ∂_p` with a non-constant coefficient is
Poisson. -/
example : (planeX • planeBivector).IsPoisson :=
  isPoisson_of_finrank_le_two _ (by simp)

end Plane

/-! ### A bivector field on `ℝ³` that is not Poisson -/

section NotPoisson

local notation "e" => fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ℝ)

/-- The coordinate function `x_i` on `ℝ³`. -/
abbrev coord (i : Fin 3) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; ℝ⟯ :=
  .ofContDiff _ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

/-- The bivector field `∂_x ∧ ∂_y + y ∂_y ∧ ∂_z` on `ℝ³`, with coordinates `x = x₀`, `y = x₁`,
`z = x₂`. -/
abbrev notPoissonBivector : MultivectorField 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 2 :=
  constWedge (e 0) (e 1) + coord 1 • constWedge (e 1) (e 2)

/-- The bracket of two coordinate functions for `∂_x ∧ ∂_y + y ∂_y ∧ ∂_z`. -/
theorem notPoissonBivector_poissonBracket_coord_apply (i j : Fin 3) (z : Fin 3 → ℝ) :
    notPoissonBivector.poissonBracket (coord i) (coord j) z =
      (e 0 i * e 1 j - e 0 j * e 1 i) + z 1 * (e 1 i * e 2 j - e 1 j * e 2 i) := by
  simp only [notPoissonBivector, add_poissonBracket, smul_poissonBracket, ContMDiffMap.coe_add,
    ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply, constWedge_poissonBracket_apply,
    ContMDiffMap.coe_ofContDiff, ContinuousLinearMap.proj_apply]

theorem notPoissonBivector_poissonBracket_x_y :
    notPoissonBivector.poissonBracket (coord 0) (coord 1) = 1 := by
  ext z
  rw [notPoissonBivector_poissonBracket_coord_apply]
  simp

theorem notPoissonBivector_poissonBracket_y_z :
    notPoissonBivector.poissonBracket (coord 1) (coord 2) = coord 1 := by
  ext z
  rw [notPoissonBivector_poissonBracket_coord_apply]
  simp

theorem notPoissonBivector_poissonBracket_x_z :
    notPoissonBivector.poissonBracket (coord 0) (coord 2) = 0 := by
  ext z
  rw [notPoissonBivector_poissonBracket_coord_apply]
  simp

/-- The Jacobiator of the coordinate functions is `1`. -/
theorem notPoissonBivector_jacobiator :
    notPoissonBivector.poissonBracket (coord 0)
        (notPoissonBivector.poissonBracket (coord 1) (coord 2)) +
      notPoissonBivector.poissonBracket (coord 1)
        (notPoissonBivector.poissonBracket (coord 2) (coord 0)) +
      notPoissonBivector.poissonBracket (coord 2)
        (notPoissonBivector.poissonBracket (coord 0) (coord 1)) = 1 := by
  rw [notPoissonBivector_poissonBracket_y_z,
    ← poissonBracket_skew notPoissonBivector (coord 2) (coord 0),
    notPoissonBivector_poissonBracket_x_z, neg_zero, notPoissonBivector_poissonBracket_x_y,
    poissonBracket_zero_right, poissonBracket_one_right,
    add_zero, add_zero]

/-- The bracket of `∂_x ∧ ∂_y + y ∂_y ∧ ∂_z` violates the Jacobi identity. -/
theorem not_jacobi_notPoissonBivector :
    ¬ ∀ f g h : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; ℝ⟯,
      notPoissonBivector.poissonBracket f (notPoissonBivector.poissonBracket g h) +
        notPoissonBivector.poissonBracket g (notPoissonBivector.poissonBracket h f) +
        notPoissonBivector.poissonBracket h (notPoissonBivector.poissonBracket f g) = 0 := by
  intro h
  have h₁ := congr($(notPoissonBivector_jacobiator.symm.trans (h (coord 0) (coord 1) (coord 2)))
    (0 : Fin 3 → ℝ))
  simp at h₁

/-- The bivector field `∂_x ∧ ∂_y + y ∂_y ∧ ∂_z` on `ℝ³` is not Poisson: `[π, π] ≠ 0`. -/
theorem not_isPoisson_notPoissonBivector : ¬ notPoissonBivector.IsPoisson :=
  fun h ↦ not_jacobi_notPoissonBivector h.jacobi

end NotPoisson

end TauCeti.MultivectorField
