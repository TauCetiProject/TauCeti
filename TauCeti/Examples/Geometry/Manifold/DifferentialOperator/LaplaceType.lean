/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Euclidean

/-!
# Examples: orders of operators on the line and operators of Laplace type

On the real line `𝕃 = CoordinateSpace 1`, write `∂` for the derivative along the unit vector and
`x` for the coordinate function, so that `∂ x = 1`. The order of an operator on `C^∞(𝕃)`, in
Grothendieck's sense (`TauCeti.differentialOperators`), is detected by iterated commutators with
multiplication by `x`:

* `[∂, x] = Id`, so `∂` has order one and not zero;
* `[[∂², x], x] = 2 Id`, so `∂²` has order two and not one; its third commutator vanishes, and
  dividing by `2!` gives the principal coefficient `1`;
* the fourth commutator of `∂⁴` is `4! = 24`, so `∂⁴` does not have order three, let alone two;
* multiplication by a smooth function has order zero, and multiplication by `3` commutes with
  every multiplication operator without being the zero operator.

For the density `dx` the formal transpose of `D = ∂` is `-∂`, so `D*D = -∂²`. This operator is of
Laplace type with constant `1` (`TauCeti.IsLaplaceType`): its Fourier principal symbol at the
covector `ξ = 2 dx` is `‖ξ‖² = 4`. Rescaling to `-2∂²` changes the constant to `2`, and not `1`,
and the value to `8`, whereas `-∂⁴` is not of Laplace type at all: it does not have order two.
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Examples.LaplaceTypeLine

/-- The real line, as the Euclidean space of dimension `1`. -/
scoped notation "𝕃" => CoordinateSpace 1

/-- The unit vector of the line. -/
scoped notation "𝐞" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- The derivative `∂` along the unit vector, as an endomorphism of `C^∞(𝕃)`. -/
scoped notation "∂" => (lineDerivation ℝ 𝐞 : Module.End ℝ C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯)

/-- The differential operators of order at most `m` on `C^∞(𝕃)`. -/
scoped notation "Diff" =>
  differentialOperators ℝ C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯ C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯ C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯

/-- A positive integer `k` is a nonzero constant function on the line. -/
private theorem nsmul_one_ne_zero {k : ℕ} (hk : k ≠ 0) : k • (1 : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) ≠ 0 :=
  fun h ↦ hk <| by
    have h0 := congr(ContMDiffMap.evalAlgHom (0 : 𝕃) $h)
    rw [map_nsmul, map_one, map_zero, nsmul_eq_mul, mul_one] at h0
    exact_mod_cast h0

/-! ### Orders detected by commutators with `x` -/

/-! The following checks hold for every smooth function `x` with `∂ x = 1`, such as the
coordinate function of the line. -/

-- The coordinate function `x` of the line has `∂ x = 1`.
example : lineDerivation ℝ 𝐞
    ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.smoothCoord 0) = 1 := by
  simpa using (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.lineDerivation_smoothCoord 0 0

-- `[∂, x] = Id`.
example (x : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) (hx : lineDerivation ℝ 𝐞 x = 1) : smulCommutator ℝ x ∂ = 1 :=
  LinearMap.ext fun f ↦ by simp [hx]

-- `∂` has order at most one, but not zero.
example : ∂ ∈ Diff 1 :=
  (lineDerivation ℝ 𝐞).mem_differentialOperators_one

example (x : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) (hx : lineDerivation ℝ 𝐞 x = 1) : ∂ ∉ Diff 0 := by
  simpa using (lineDerivation ℝ 𝐞).pow_succ_notMem_differentialOperators (a := x) (n := 0)
    (by simpa [hx] using nsmul_one_ne_zero (Nat.factorial_ne_zero 1))

-- `[[∂², x], x] = 2 Id`.
example (x : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) (hx : lineDerivation ℝ 𝐞 x = 1) :
    (smulCommutator ℝ x ^ 2) (∂ ^ 2) = 2 := by
  refine LinearMap.ext fun f ↦ ?_
  simpa [hx, Nat.factorial] using (lineDerivation ℝ 𝐞).smulCommutator_pow_pow_apply x 2 f

/-- `∂²` has order at most two. -/
private theorem sq_mem_two : ∂ ^ 2 ∈ Diff 2 := by
  simpa using SetLike.pow_mem_graded 2 (lineDerivation ℝ 𝐞).mem_differentialOperators_one

/-- `-∂²` has order at most two. -/
private theorem neg_sq_mem_two : -∂ ^ 2 ∈ Diff 2 :=
  neg_mem sq_mem_two

-- `∂²` has order at most two, but not one: the double commutator `2 Id` is nonzero.
example : ∂ ^ 2 ∈ Diff 2 :=
  sq_mem_two

example (x : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) (hx : lineDerivation ℝ 𝐞 x = 1) : ∂ ^ 2 ∉ Diff 1 :=
  (lineDerivation ℝ 𝐞).pow_succ_notMem_differentialOperators (a := x) (n := 1)
    (by simpa [hx] using nsmul_one_ne_zero (Nat.factorial_ne_zero 2))

-- The third commutator of `∂²` vanishes.
example (f g h : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) :
    smulCommutator ℝ f (smulCommutator ℝ g (smulCommutator ℝ h (∂ ^ 2))) = 0 :=
  smulCommutator_eq_zero_of_mem_differentialOperators_zero (smulCommutator_mem_differentialOperators
    (smulCommutator_mem_differentialOperators sq_mem_two h) g) f

-- Dividing `[[∂², x], x] 1 = 2` by `2!` gives the principal coefficient `1`: the principal symbol
-- of `∂²` at the covector `dx` is `1`.
example (x : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) (hx : lineDerivation ℝ 𝐞 x = 1) (y : 𝕃) :
    smoothPrincipalSymbol 𝓘(ℝ, 𝕃) (BoundarylessManifold.isInteriorPoint (x := y))
      ⟨∂ ^ 2, sq_mem_two⟩ (mvfderiv 𝓘(ℝ, 𝕃) x y) = 1 := by
  rw [smoothPrincipalSymbol_mvfderiv, (lineDerivation ℝ 𝐞).smulCommutator_pow_pow_apply]
  simp [hx, Nat.factorial, ← ContMDiffMap.evalAlgHom_apply, map_ofNat]

-- The fourth commutator of `∂⁴` is `4! = 24`, so `∂⁴` does not have order three or two.
example (x : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) (hx : lineDerivation ℝ 𝐞 x = 1) :
    (smulCommutator ℝ x ^ 4) (∂ ^ 4) = 24 := by
  refine LinearMap.ext fun f ↦ ?_
  simpa [hx, Nat.factorial] using (lineDerivation ℝ 𝐞).smulCommutator_pow_pow_apply x 4 f

example (x : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) (hx : lineDerivation ℝ 𝐞 x = 1) : ∂ ^ 4 ∉ Diff 2 := fun h ↦
  (lineDerivation ℝ 𝐞).pow_succ_notMem_differentialOperators (a := x) (n := 3)
    (by simpa [hx] using nsmul_one_ne_zero (Nat.factorial_ne_zero 4))
    (differentialOperators_mono (by norm_num) h)

-- Multiplication by a smooth function `a` has order zero, and its value on `f` is `a f`.
example (a f : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) :
    LinearMap.mulLeft ℝ a ∈ Diff 0 ∧ LinearMap.mulLeft ℝ a f = a * f :=
  ⟨LinearMap.mulLeft_mem_differentialOperators_zero a, rfl⟩

-- Multiplication by `3` commutes with every multiplication operator, but is not zero.
example (f : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) :
    smulCommutator ℝ f (LinearMap.mulLeft ℝ (3 : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯)) = 0 :=
  smulCommutator_eq_zero_of_mem_differentialOperators_zero
    (LinearMap.mulLeft_mem_differentialOperators_zero _) f

example : LinearMap.mulLeft ℝ (3 : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) ≠ 0 := fun h ↦ by
  refine nsmul_one_ne_zero (k := 3) (by norm_num) ?_
  simpa using congr($h 1)

/-! ### `D*D = -∂²` and operators of Laplace type -/

-- For `D = ∂` and the density `dx`, the formal transpose is `D* = -∂`, so `D*D = -∂²`.
example : (∂).formalTranspose volume * ∂ = -∂ ^ 2 := by
  rw [LinearMap.formalTranspose_lineDerivation, pow_two]
  exact neg_mul (∂) _

/-- `D*D = -∂²` is of Laplace type with constant `1`. -/
private theorem isLaplaceType_neg_sq : IsLaplaceType (⟨-∂ ^ 2, neg_sq_mem_two⟩ : Diff 2) 1 := by
  convert isLaplaceType_neg_sum_lineDerivation_sq (EuclideanSpace.basisFun (Fin 1) ℝ) using 1
  ext1
  simp

-- `D*D = -∂²` is of Laplace type with constant `1`.
example : IsLaplaceType (⟨-∂ ^ 2, neg_sq_mem_two⟩ : Diff 2) 1 :=
  isLaplaceType_neg_sq

-- Its Fourier principal symbol at the covector `ξ = 2 dx` is `‖ξ‖² = 4`. Replacing `-∂²` by
-- `-2∂²` changes the constant from `1` to `2`, and not `1`, and this value from `4` to `8`.
-- The covector `ξ` is read on the unit vector `𝐞` through the identification
-- `NormedSpace.fromTangentSpace` of the tangent space at `y` with the line.
example (y : 𝕃) (ξ : TangentSpace 𝓘(ℝ, 𝕃) y →L[ℝ] ℝ)
    (hξ : ξ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm 𝐞) = 2) :
    classicalPrincipalSymbol 2 (ContMDiffMap.complexifyLinearMap (-∂ ^ 2)) y ξ = 4 ∧
      IsLaplaceType (⟨(2 : ℝ) • -∂ ^ 2, Submodule.smul_mem _ 2 neg_sq_mem_two⟩ : Diff 2) 2 ∧
      ¬IsLaplaceType (⟨(2 : ℝ) • -∂ ^ 2, Submodule.smul_mem _ 2 neg_sq_mem_two⟩ : Diff 2) 1 ∧
      classicalPrincipalSymbol 2 (ContMDiffMap.complexifyLinearMap ((2 : ℝ) • -∂ ^ 2)) y ξ = 8 := by
  have h1 := isLaplaceType_neg_sq
  have h2 : IsLaplaceType
      (⟨(2 : ℝ) • -∂ ^ 2, Submodule.smul_mem _ 2 neg_sq_mem_two⟩ : Diff 2) 2 := by
    simpa using h1.smul (t := 2) (by norm_num)
  -- A tangent vector `v` of the line is `v₀ 𝐞`, with norm `|v₀|`, so `‖ξ‖ = |ξ 𝐞| = 2`.
  have hξv (v : TangentSpace 𝓘(ℝ, 𝕃) y) : ‖ξ v‖ = 2 * ‖v‖ := by
    set w := NormedSpace.fromTangentSpace (𝕜 := ℝ) y v
    have hw : w = w 0 • 𝐞 := by
      ext i
      fin_cases i
      simp
    have hv : v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (w 0 • 𝐞) := by
      rw [← hw]
      exact ((NormedSpace.fromTangentSpace y).symm_apply_apply v).symm
    rw [norm_tangentSpace_vectorSpace]
    simp only [hv, map_smul, hξ, ContinuousLinearEquiv.apply_symm_apply, norm_smul,
      PiLp.norm_single, norm_one, smul_eq_mul]
    norm_num
    ring
  have hξn : ‖ξ‖ = 2 :=
    ContinuousLinearMap.opNorm_eq_of_bounds (by norm_num) (fun v ↦ (hξv v).le) fun N _ hN ↦ by
      have h1 := hN ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm 𝐞)
      rw [hξv, norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply] at h1
      simpa using h1
  refine ⟨?_, h2, fun h21 ↦ ?_, ?_⟩
  · refine (h1.classicalPrincipalSymbol_complexifyLinearMap y ξ).trans ?_
    rw [hξn]
    norm_num
  · have := h21.unique (BoundarylessManifold.isInteriorPoint (x := (0 : 𝕃))) h2
    norm_num at this
  · refine (h2.classicalPrincipalSymbol_complexifyLinearMap y ξ).trans ?_
    rw [hξn]
    norm_num

-- `-∂⁴` is not of Laplace type: it is not even a differential operator of order at most two, so
-- no operator of order at most two equals it.
example (x : C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) (hx : lineDerivation ℝ 𝐞 x = 1) (D : Diff 2) :
    (D : Module.End ℝ C^∞⟮𝓘(ℝ, 𝕃), 𝕃; ℝ⟯) ≠ -∂ ^ 4 := fun h ↦
  (lineDerivation ℝ 𝐞).pow_succ_notMem_differentialOperators (a := x) (n := 3)
    (by simpa [hx] using nsmul_one_ne_zero (Nat.factorial_ne_zero 4))
    (differentialOperators_mono (by norm_num) (neg_mem_iff.1 (h ▸ D.property)))

end TauCeti.Examples.LaplaceTypeLine
