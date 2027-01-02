/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Symplectic.Manifold.StronglyNondegenerate
import TauCeti.Topology.VectorBundle.Hom

/-!
# Lie brackets of Hamiltonian vector fields

Let `σ` be a closed two-form on a manifold `M`, with the convention `ι_X σ = df` for a Hamiltonian
vector field `X` of `f`. If `X` and `Y` are differentiable Hamiltonian vector fields of `C²`
functions `f` and `g`, then

`d(σ(X, Y)) = -ι_{[X, Y]} σ`,

so the Lie bracket `[X, Y]` is a Hamiltonian vector field of `-σ(X, Y)`, and `-[X, Y]` one of
`σ(X, Y)` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mvfderiv_eval₂`,
`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mlieBracket` and
`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.neg_mlieBracket`). No nondegeneracy is needed, and
the model space may be any Banach space. Two consequences hold in the same generality:

* the **Jacobi identity** `σ([X, Y], Z) + σ([Y, Z], X) + σ([Z, X], Y) = 0` for differentiable
  Hamiltonian vector fields `X`, `Y`, `Z` of `C²` functions
  (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.eval₂_mlieBracket_jacobi`);
* **Poisson's theorem**: if `f` and `g` are stationary along a Hamiltonian vector field `Z`, then
  so is `σ(X, Y)` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mvfderiv_eval₂_apply_eq_zero`).

More generally, the Lie bracket of two symplectic vector fields `X` and `Y`, that is smooth vector
fields with closed contractions `ι_X σ` and `ι_Y σ`, is a Hamiltonian vector field of `σ(Y, X)`
(`TauCeti.SmoothTwoForm.isHamiltonianVectorField_mlieBracket`), although `X` and `Y` themselves
need not be Hamiltonian.

Suppose moreover that the model space is complete and that every flat map `v ↦ σ(v, ·)` is
invertible, as for a strongly nondegenerate form on a Banach manifold or for any nondegenerate form
in finite dimension. Then every `C²` function `f` has the Hamiltonian vector field
`X_f = (σ♭)⁻¹ df`, the Poisson bracket is `{f, g} = σ(X_f, X_g) = df(X_g)`, and the identity above
says

`X_{{f, g}} = -[X_f, X_g]`

(`TauCeti.SmoothTwoForm.hamiltonianVectorField_poissonBracket_of_isInvertible`): the map
`f ↦ -X_f` takes Poisson brackets to Lie brackets of vector fields. It gives the identity
`{f, {g, k}} = {{f, g}, k} - {{f, k}, g}` for `C²` functions
(`TauCeti.SmoothTwoForm.poissonBracket_poissonBracket_of_isInvertible`). The same identity shows
that the Hamiltonian vector fields of two functions commute at every point near which the functions
Poisson-commute
(`TauCeti.SmoothTwoForm.mlieBracket_hamiltonianVectorField_eq_zero_of_isInvertible`). For a
nondegenerate form on a finite-dimensional manifold the flat maps are invertible, which gives the
forms `TauCeti.SmoothTwoForm.IsNondegenerate.hamiltonianVectorField_poissonBracket`,
`TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_poissonBracket` and
`TauCeti.SmoothTwoForm.IsNondegenerate.mlieBracket_hamiltonianVectorField_eq_zero`.

The Jacobi identity comes from a formula for the exterior derivative of a two-form `σ` which is not
assumed closed or nondegenerate. Let the model space be complete, and let `X` and `Y` be Hamiltonian
vector fields of `f` and `g` near `x`, differentiable at `x`, with `f` and `g` of class `C²` at `x`.
Then `dσ(X, Y, v) = -d(σ(X, Y))(v) - σ([X, Y], v)` for every tangent vector `v` at `x`
(`TauCeti.SmoothTwoForm.mextDeriv_apply_of_eventually_flat_eq`). If `Z` is a Hamiltonian vector
field near `x` of a function of class `C²` at `x`, then
`dσ(X, Y, Z) = -(X(σ(Y, Z)) + Y(σ(Z, X)) + Z(σ(X, Y)))` at `x`
(`TauCeti.SmoothTwoForm.mextDeriv_apply_eq_neg_add_of_eventually_flat_eq`, and
`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mextDeriv_apply` for fields which are Hamiltonian
everywhere). On any model space, it follows that at every point where `f`, `g`, `k` are of class
`C²`

`dσ(X_f, X_g, X_k) = {f, {g, k}} + {g, {k, f}} + {k, {f, g}}`

(`TauCeti.SmoothTwoForm.mextDeriv_apply_hamiltonianVectorField`), where both sides vanish if the
flat map of `σ` is not invertible there. So the Poisson bracket of a closed form satisfies the
**Jacobi identity** `{f, {g, k}} + {g, {k, f}} + {k, {f, g}} = 0`
(`TauCeti.SmoothTwoForm.poissonBracket_jacobi`), and a nondegenerate form on a finite-dimensional
Hausdorff manifold is closed exactly when its Poisson bracket of smooth functions satisfies it
(`TauCeti.SmoothTwoForm.IsNondegenerate.isClosed_iff_jacobi`).

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1 (Lie brackets of symplectic and Hamiltonian vector fields, and the Poisson bracket).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.3 (the Poisson bracket and its Jacobi identity).
* R. Abraham, J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.3 (Poisson brackets and the Jacobi identity on strongly symplectic Banach manifolds).
-/

public section

noncomputable section

open Bundle VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {f g : M → ℝ} {X Y : (x : M) → TangentSpace I x} {x : M}

/-! ### The exterior derivative on Hamiltonian vector fields -/

section ExteriorDerivative

variable [CompleteSpace E]

/-- **The exterior derivative of a two-form on two Hamiltonian vector fields.** Let `σ` be a
two-form, not assumed closed or nondegenerate, and let `X`, `Y` be vector fields with `ι_X σ = df`
and `ι_Y σ = dg` near `x`, with `f`, `g` of class `C²` at `x` and `X`, `Y` differentiable at `x`.
Then `dσ(X, Y, v) = -d(σ(X, Y))(v) - σ([X, Y], v)` for every tangent vector `v` at `x`. -/
theorem mextDeriv_apply_of_eventually_flat_eq
    (hX : ∀ᶠ y in 𝓝 x, σ.flat y (X y) = mvfderiv I f y)
    (hY : ∀ᶠ y in 𝓝 x, σ.flat y (Y y) = mvfderiv I g y)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hX' : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY' : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    mextDeriv σ.val x ![X x, Y x, v] =
      -mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (X y) (Y y)) x v -
        SmoothBundleForm.eval₂ σ x (mlieBracket I X Y x) v := by
  have h2 : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  -- Extend `v` to a vector field `W` and evaluate `dσ(X, Y, W)` by the invariant formula.
  set W : (y : M) → TangentSpace I y := FiberBundle.extend E v
  have hW : MDifferentiableAt I I.tangent (fun y ↦ (W y : TangentBundle I M)) x :=
    FiberBundle.mdifferentiableAt_extend I E v
  have hWx : W x = v := FiberBundle.extend_apply_self E v
  -- The terms that differentiate `σ` along the fields.
  have hXW : (fun y ↦ SmoothBundleForm.eval₂ σ y (X y) (W y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I f y (W y) := hX.mono fun y hy ↦ by
    dsimp only; rw [← flat_apply, hy]
  have hYW : (fun y ↦ SmoothBundleForm.eval₂ σ y (Y y) (W y)) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I g y (W y) := hY.mono fun y hy ↦ by
    dsimp only; rw [← flat_apply, hy]
  have hfY : (fun y ↦ mvfderiv I f y (Y y)) =ᶠ[𝓝 x]
      fun y ↦ SmoothBundleForm.eval₂ σ y (X y) (Y y) := hX.mono fun y hy ↦ by
    dsimp only; rw [← flat_apply, hy]
  have hgX : (fun y ↦ mvfderiv I g y (X y)) =ᶠ[𝓝 x]
      fun y ↦ -SmoothBundleForm.eval₂ σ y (X y) (Y y) := hY.mono fun y hy ↦ by
    dsimp only; rw [← hy, flat_apply, SmoothBundleForm.eval₂_swap]
  -- The bracket terms.
  have hXWY : SmoothBundleForm.eval₂ σ x (mlieBracket I X W x) (Y x) =
      -mvfderiv I g x (mlieBracket I X W x) := by
    rw [SmoothBundleForm.eval₂_swap, ← flat_apply, hY.self_of_nhds]
  have hYWX : SmoothBundleForm.eval₂ σ x (mlieBracket I Y W x) (X x) =
      -mvfderiv I f x (mlieBracket I Y W x) := by
    rw [SmoothBundleForm.eval₂_swap, ← flat_apply, hX.self_of_nhds]
  have h := SmoothForm.mextDeriv_apply_two (φ := σ) hX' hY' hW
  simp only [← SmoothBundleForm.eval₂_apply] at h
  rw [hYW.mvfderiv_eq, hXW.mvfderiv_eq, hXWY, hYWX, mvfderiv_mlieBracket hg h2 hX' hW,
    mvfderiv_mlieBracket hf h2 hY' hW, hgX.mvfderiv_eq, hfY.mvfderiv_eq, mvfderiv_fun_neg,
    neg_apply, hWx] at h
  rw [h]
  ring

/-- **The exterior derivative of a two-form on three Hamiltonian vector fields.** Let `σ` be a
two-form, not assumed closed or nondegenerate, and let `X`, `Y`, `Z` be vector fields with
`ι_X σ = df`, `ι_Y σ = dg` and `ι_Z σ = dk` near `x`, with `f`, `g`, `k` of class `C²` at `x` and
`X`, `Y` differentiable at `x`. Then
`dσ(X, Y, Z) = -(X(σ(Y, Z)) + Y(σ(Z, X)) + Z(σ(X, Y)))` at `x`. -/
theorem mextDeriv_apply_eq_neg_add_of_eventually_flat_eq {k : M → ℝ}
    {Z : (x : M) → TangentSpace I x}
    (hX : ∀ᶠ y in 𝓝 x, σ.flat y (X y) = mvfderiv I f y)
    (hY : ∀ᶠ y in 𝓝 x, σ.flat y (Y y) = mvfderiv I g y)
    (hZ : ∀ᶠ y in 𝓝 x, σ.flat y (Z y) = mvfderiv I k y)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hk : ContMDiffAt I 𝓘(ℝ) 2 k x)
    (hX' : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY' : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    mextDeriv σ.val x ![X x, Y x, Z x] =
      -(mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (Z y) (X y)) x (Y x) +
        mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (X y) (Y y)) x (Z x)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  -- `σ([X, Y], Z) = -dk([X, Y])`, and `dk([X, Y]) = X(dk Y) - Y(dk X)`.
  have hkY : (fun y ↦ mvfderiv I k y (Y y)) =ᶠ[𝓝 x]
      fun y ↦ -SmoothBundleForm.eval₂ σ y (Y y) (Z y) := hZ.mono fun y hy ↦ by
    dsimp only; rw [← hy, flat_apply, SmoothBundleForm.eval₂_swap]
  have hkX : (fun y ↦ mvfderiv I k y (X y)) =ᶠ[𝓝 x]
      fun y ↦ SmoothBundleForm.eval₂ σ y (Z y) (X y) := hZ.mono fun y hy ↦ by
    dsimp only; rw [← hy, flat_apply]
  rw [mextDeriv_apply_of_eventually_flat_eq hX hY hf hg hX' hY',
    SmoothBundleForm.eval₂_swap σ x _ (Z x), ← flat_apply, hZ.self_of_nhds,
    mvfderiv_mlieBracket hk (by simp) hX' hY', hkY.mvfderiv_eq, hkX.mvfderiv_eq, mvfderiv_fun_neg,
    neg_apply]
  ring

end ExteriorDerivative

namespace IsHamiltonianVectorField

variable [CompleteSpace E]

/-- For a closed form `σ` and Hamiltonian vector fields `X` of `f` and `Y` of `g`, with `f` and `g`
of class `C²` and `X`, `Y` differentiable at `x`, the differential of `σ(X, Y)` at `x` is
`-ι_{[X, Y]} σ`. -/
theorem mvfderiv_eval₂ (hσ : σ.IsClosed) (hX : σ.IsHamiltonianVectorField f X)
    (hY : σ.IsHamiltonianVectorField g Y) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hX' : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY' : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (X y) (Y y)) x v =
      -SmoothBundleForm.eval₂ σ x (mlieBracket I X Y x) v := by
  have h := mextDeriv_apply_of_eventually_flat_eq
    (.of_forall (isHamiltonianVectorField_iff_flat.1 hX))
    (.of_forall (isHamiltonianVectorField_iff_flat.1 hY)) hf hg hX' hY' v
  rw [(SmoothForm.isClosed_def σ).1 hσ, Pi.zero_apply, zero_apply] at h
  linear_combination h

/-- **The Lie bracket of Hamiltonian vector fields is Hamiltonian.** For a closed form `σ` and
differentiable Hamiltonian vector fields `X` of `f` and `Y` of `g`, with `f` and `g` of class `C²`,
the bracket `[X, Y]` is a Hamiltonian vector field of `-σ(X, Y)`. -/
theorem mlieBracket (hσ : σ.IsClosed) (hX : σ.IsHamiltonianVectorField f X)
    (hY : σ.IsHamiltonianVectorField g Y) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (hX' : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hY' : MDifferentiable I I.tangent (fun y ↦ (Y y : TangentBundle I M))) :
    σ.IsHamiltonianVectorField (fun y ↦ -SmoothBundleForm.eval₂ σ y (X y) (Y y))
      (mlieBracket I X Y) :=
  isHamiltonianVectorField_iff.2 fun x v ↦ by
    rw [mvfderiv_fun_neg, neg_apply,
      hX.mvfderiv_eval₂ hσ hY (hf x) (hg x) (hX' x) (hY' x), neg_neg]

/-- **The pairing of two Hamiltonian vector fields is Hamiltonian.** For a closed form `σ` and
differentiable Hamiltonian vector fields `X` of `f` and `Y` of `g`, with `f` and `g` of class `C²`,
the function `σ(X, Y)` has the Hamiltonian vector field `-[X, Y]`. -/
theorem neg_mlieBracket (hσ : σ.IsClosed) (hX : σ.IsHamiltonianVectorField f X)
    (hY : σ.IsHamiltonianVectorField g Y) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (hX' : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hY' : MDifferentiable I I.tangent (fun y ↦ (Y y : TangentBundle I M))) :
    σ.IsHamiltonianVectorField (fun y ↦ SmoothBundleForm.eval₂ σ y (X y) (Y y))
      (-VectorField.mlieBracket I X Y) :=
  isHamiltonianVectorField_iff.2 fun x v ↦ by
    rw [hX.mvfderiv_eval₂ hσ hY (hf x) (hg x) (hX' x) (hY' x), Pi.neg_apply,
      SmoothBundleForm.eval₂_neg_left]

/-- **The Jacobi identity for Hamiltonian vector fields.** For a closed form `σ` and Hamiltonian
vector fields `X`, `Y`, `Z` of functions `f`, `g`, `k` of class `C²` at `x`, with the three fields
differentiable at `x`, `σ([X, Y], Z) + σ([Y, Z], X) + σ([Z, X], Y) = 0` at `x`. No nondegeneracy is
needed. -/
theorem eval₂_mlieBracket_jacobi (hσ : σ.IsClosed) {k : M → ℝ} {Z : (x : M) → TangentSpace I x}
    (hX : σ.IsHamiltonianVectorField f X) (hY : σ.IsHamiltonianVectorField g Y)
    (hZ : σ.IsHamiltonianVectorField k Z) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hk : ContMDiffAt I 𝓘(ℝ) 2 k x)
    (hX' : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY' : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (hZ' : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x) :
    SmoothBundleForm.eval₂ σ x (VectorField.mlieBracket I X Y x) (Z x) +
      SmoothBundleForm.eval₂ σ x (VectorField.mlieBracket I Y Z x) (X x) +
        SmoothBundleForm.eval₂ σ x (VectorField.mlieBracket I Z X x) (Y x) = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  -- `σ(Z, [X, Y]) = dk([X, Y]) = X(σ(Z, Y)) - Y(σ(Z, X))`, and each derivative is a bracket term.
  have hZY : (fun y ↦ mvfderiv I k y (Y y)) = fun y ↦ SmoothBundleForm.eval₂ σ y (Z y) (Y y) :=
    funext fun y ↦ (isHamiltonianVectorField_iff.1 hZ y (Y y)).symm
  have hZX : (fun y ↦ mvfderiv I k y (X y)) = fun y ↦ SmoothBundleForm.eval₂ σ y (Z y) (X y) :=
    funext fun y ↦ (isHamiltonianVectorField_iff.1 hZ y (X y)).symm
  have h := mvfderiv_mlieBracket hk (by simp) hX' hY'
  rw [hZY, hZX, hZ.mvfderiv_eval₂ hσ hY hk hg hZ' hY', hZ.mvfderiv_eval₂ hσ hX hk hf hZ' hX',
    ← isHamiltonianVectorField_iff.1 hZ x, mlieBracket_swap_apply (V := Z) (W := Y)] at h
  rw [SmoothBundleForm.eval₂_swap σ x (VectorField.mlieBracket I X Y x), h,
    SmoothBundleForm.eval₂_neg_left]
  ring

/-- **The exterior derivative of a two-form on Hamiltonian vector fields.** For a two-form `σ`, not
assumed closed or nondegenerate, and Hamiltonian vector fields `X`, `Y`, `Z` of functions `f`, `g`,
`k` of class `C²` at `x`, with `X` and `Y` differentiable at `x`,
`dσ(X, Y, Z) = -(X(σ(Y, Z)) + Y(σ(Z, X)) + Z(σ(X, Y)))` at `x`. -/
theorem mextDeriv_apply {k : M → ℝ} {Z : (x : M) → TangentSpace I x}
    (hX : σ.IsHamiltonianVectorField f X) (hY : σ.IsHamiltonianVectorField g Y)
    (hZ : σ.IsHamiltonianVectorField k Z) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hk : ContMDiffAt I 𝓘(ℝ) 2 k x)
    (hX' : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY' : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    mextDeriv σ.val x ![X x, Y x, Z x] =
      -(mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (Z y) (X y)) x (Y x) +
        mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (X y) (Y y)) x (Z x)) :=
  mextDeriv_apply_eq_neg_add_of_eventually_flat_eq
    (.of_forall (isHamiltonianVectorField_iff_flat.1 hX))
    (.of_forall (isHamiltonianVectorField_iff_flat.1 hY))
    (.of_forall (isHamiltonianVectorField_iff_flat.1 hZ)) hf hg hk hX' hY'

/-- **Poisson's theorem.** Let `σ` be a closed form and `X`, `Y`, `Z` Hamiltonian vector fields of
`f`, `g`, `k`, with `f`, `g`, `k` of class `C²` at `x` and `X`, `Y` differentiable at `x`. If `f`
and `g` are stationary along `Z` near `x`, then so is `σ(X, Y)` at `x`. No nondegeneracy is needed:
for a nondegenerate form this says that the first integrals of `k` are closed under the bracket
`(f, g) ↦ σ(X_f, X_g)`. -/
theorem mvfderiv_eval₂_apply_eq_zero (hσ : σ.IsClosed) {k : M → ℝ}
    {Z : (x : M) → TangentSpace I x} (hX : σ.IsHamiltonianVectorField f X)
    (hY : σ.IsHamiltonianVectorField g Y) (hZ : σ.IsHamiltonianVectorField k Z)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hg : ContMDiffAt I 𝓘(ℝ) 2 g x)
    (hk : ContMDiffAt I 𝓘(ℝ) 2 k x)
    (hX' : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x)
    (hY' : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x)
    (hfZ : ∀ᶠ y in 𝓝 x, mvfderiv I f y (Z y) = 0) (hgZ : ∀ᶠ y in 𝓝 x, mvfderiv I g y (Z y) = 0) :
    mvfderiv I (fun y ↦ SmoothBundleForm.eval₂ σ y (X y) (Y y)) x (Z x) = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  -- `dk(Y) = σ(Z, Y) = -dg(Z)` and `dk(X) = -df(Z)` vanish near `x`, so `dk([X, Y]) = 0` at `x`.
  have hkY : (fun y ↦ mvfderiv I k y (Y y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hgZ.mono fun y hy ↦ by
    dsimp only
    rw [← isHamiltonianVectorField_iff.1 hZ y, SmoothBundleForm.eval₂_swap,
      isHamiltonianVectorField_iff.1 hY y, hy, neg_zero]
  have hkX : (fun y ↦ mvfderiv I k y (X y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hfZ.mono fun y hy ↦ by
    dsimp only
    rw [← isHamiltonianVectorField_iff.1 hZ y, SmoothBundleForm.eval₂_swap,
      isHamiltonianVectorField_iff.1 hX y, hy, neg_zero]
  have h := mvfderiv_mlieBracket hk (by simp) hX' hY'
  rw [hkY.mvfderiv_eq, hkX.mvfderiv_eq, mvfderiv_const, zero_apply, zero_apply, sub_self] at h
  rw [hX.mvfderiv_eval₂ hσ hY hf hg hX' hY', SmoothBundleForm.eval₂_swap,
    isHamiltonianVectorField_iff.1 hZ x, h, neg_zero, neg_zero]

end IsHamiltonianVectorField

/-- **The bracket of symplectic vector fields is Hamiltonian.** For a closed two-form `σ` and
smooth vector fields `X`, `Y` with closed contractions, `[X, Y]` is a Hamiltonian vector field of
`σ(Y, X)`: `ι_{[X, Y]} σ = d(σ(Y, X))`. -/
theorem isHamiltonianVectorField_mlieBracket (hσ : σ.IsClosed)
    {X Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hX : X ∈ σ.symplecticVectorFields)
    (hY : Y ∈ σ.symplecticVectorFields) :
    σ.IsHamiltonianVectorField (fun x ↦ SmoothBundleForm.eval₂ σ x (Y x) (X x))
      (mlieBracket I X Y) := by
  refine isHamiltonianVectorField_iff.2 fun x v ↦ ?_
  -- Extend `v` to a vector field `Z`, differentiable at `x`.
  let Z : (y : M) → TangentSpace I y := FiberBundle.extend E v
  have hZ : MDifferentiableAt I I.tangent (fun y ↦ (Z y : TangentBundle I M)) x :=
    FiberBundle.mdifferentiableAt_extend I E v
  have hZx : Z x = v := FiberBundle.extend_apply_self E v
  have hXd : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x :=
    X.contMDiff.mdifferentiableAt (by simp)
  have hYd : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x :=
    Y.contMDiff.mdifferentiableAt (by simp)
  -- `L_X σ = 0`, evaluated on `(Y, Z)` by the bracket formula.
  have hL := mlieDerivForm_apply_two (V := X) (σ.mdifferentiableAt x) hYd hZ
  have hL0 : mlieDerivForm X σ.val x ![Y x, Z x] = 0 := by
    rw [(mem_symplecticVectorFields_iff_mlieDerivForm_eq_zero hσ).1 hX]
    rfl
  -- `d(ι_Y σ) = 0`, evaluated on `(X, Z)` by the invariant formula.
  have hd := SmoothForm.mextDeriv_apply_one (φ := σ.interiorₗ Y) hXd hZ
  have hd0 : mextDeriv (σ.interiorₗ Y).val x ![X x, Z x] = 0 := by
    rw [coe_interiorₗ, mem_symplecticVectorFields_iff.1 hY]
    rfl
  rw [hL0] at hL
  rw [hd0, coe_interiorₗ] at hd
  simp only [RoughForm.interior_apply] at hd
  -- Subtracting the two identities leaves `σ([X, Y], Z) = Z(σ(Y, X))`.
  rw [← hZx]
  simp only [SmoothBundleForm.eval₂_apply]
  linarith

section IsInvertible

variable [CompleteSpace E] (hflat : ∀ x, (σ.flat x).IsInvertible)
include hflat

/-- On a Banach manifold, if `σ` is closed and every flat map of `σ` is invertible, the Hamiltonian
vector field of the Poisson bracket of two `C²` functions is `X_{{f, g}} = -[X_f, X_g]`. -/
theorem hamiltonianVectorField_poissonBracket_of_isInvertible (hσ : σ.IsClosed)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    σ.hamiltonianVectorField (σ.poissonBracket f g) =
      -mlieBracket I (σ.hamiltonianVectorField f) (σ.hamiltonianVectorField g) := by
  refine ((isHamiltonianVectorField_iff_eq_of_isInvertible hflat).1 ?_).symm
  rw [show σ.poissonBracket f g = _ from funext (σ.poissonBracket_def f g)]
  exact (isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hflat f).neg_mlieBracket hσ
    (isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hflat g) hf hg
    (mdifferentiable_hamiltonianVectorField_of_isInvertible hflat hf)
    (mdifferentiable_hamiltonianVectorField_of_isInvertible hflat hg)

/-- **Locally Poisson-commuting functions have commuting Hamiltonian vector fields.** On a Banach
manifold, if `σ` is closed and every flat map of `σ` is invertible, and the Poisson bracket of the
`C²` functions `f` and `g` vanishes near `x`, then the Lie bracket `[X_f, X_g]` vanishes at `x`. -/
theorem mlieBracket_hamiltonianVectorField_eq_zero_of_isInvertible (hσ : σ.IsClosed)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g)
    (hfg : σ.poissonBracket f g =ᶠ[𝓝 x] fun _ ↦ 0) :
    mlieBracket I (σ.hamiltonianVectorField f) (σ.hamiltonianVectorField g) x = 0 := by
  have h0 := hamiltonianVectorField_eq_zero_of_eventuallyEq (σ := σ) hfg
  rwa [hamiltonianVectorField_poissonBracket_of_isInvertible hflat hσ hf hg, Pi.neg_apply,
    neg_eq_zero] at h0

/-- On a Banach manifold, if `σ` is closed and every flat map of `σ` is invertible, the Poisson
bracket of `C²` functions satisfies `{f, {g, k}} = {{f, g}, k} - {{f, k}, g}`. -/
theorem poissonBracket_poissonBracket_of_isInvertible (hσ : σ.IsClosed) {k : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) (hk : ContMDiff I 𝓘(ℝ) 2 k) (x : M) :
    σ.poissonBracket f (σ.poissonBracket g k) x =
      σ.poissonBracket (σ.poissonBracket f g) k x -
        σ.poissonBracket (σ.poissonBracket f k) g x := by
  -- With `{f, g} = σ(X_f, X_g)` and `X_{{f, g}} = -[X_f, X_g]`, this is the Jacobi identity for
  -- the Hamiltonian vector fields `X_f`, `X_g`, `X_k`.
  have hJ := (isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hflat f
    ).eval₂_mlieBracket_jacobi hσ
    (isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hflat g)
    (isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hflat k) (hf x) (hg x) (hk x)
    (mdifferentiable_hamiltonianVectorField_of_isInvertible hflat hf x)
    (mdifferentiable_hamiltonianVectorField_of_isInvertible hflat hg x)
    (mdifferentiable_hamiltonianVectorField_of_isInvertible hflat hk x)
  rw [mlieBracket_swap_apply (V := σ.hamiltonianVectorField k),
    SmoothBundleForm.eval₂_neg_left] at hJ
  rw [poissonBracket_def, poissonBracket_def, poissonBracket_def,
    hamiltonianVectorField_poissonBracket_of_isInvertible hflat hσ hg hk,
    hamiltonianVectorField_poissonBracket_of_isInvertible hflat hσ hf hg,
    hamiltonianVectorField_poissonBracket_of_isInvertible hflat hσ hf hk, Pi.neg_apply,
    Pi.neg_apply, Pi.neg_apply, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_neg_left,
    SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_swap σ x (σ.hamiltonianVectorField f x)]
  linear_combination hJ

end IsInvertible

/-- **The exterior derivative of a two-form is the Jacobiator of its Poisson bracket**:
`dσ(X_f, X_g, X_k) = {f, {g, k}} + {g, {k, f}} + {k, {f, g}}` at every point where `f`, `g`, `k` are
of class `C²`. The form `σ` need not be closed, and both sides vanish at the points where the flat
map of `σ` is not invertible. -/
theorem mextDeriv_apply_hamiltonianVectorField {k : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hk : ContMDiffAt I 𝓘(ℝ) 2 k x) :
    mextDeriv σ.val x ![σ.hamiltonianVectorField f x, σ.hamiltonianVectorField g x,
        σ.hamiltonianVectorField k x] =
      σ.poissonBracket f (σ.poissonBracket g k) x + σ.poissonBracket g (σ.poissonBracket k f) x +
        σ.poissonBracket k (σ.poissonBracket f g) x := by
  by_cases hx : (σ.flat x).IsInvertible
  · have := σ.completeSpace_of_isInvertible_flat hx
    have hX (h : M → ℝ) : ∀ᶠ y in 𝓝 x,
        σ.flat y (σ.hamiltonianVectorField h y) = mvfderiv I h y :=
      (σ.contMDiff_flat.continuous.continuousAt.eventually_clm_bundle_isInvertible hx).mono
        fun _ hy ↦ flat_hamiltonianVectorField_of_isInvertible hy h
    rw [mextDeriv_apply_eq_neg_add_of_eventually_flat_eq (hX f) (hX g) (hX k) hf hg hk
      (mdifferentiableAt_hamiltonianVectorField_of_isInvertible hx hf)
      (mdifferentiableAt_hamiltonianVectorField_of_isInvertible hx hg),
      poissonBracket_eq_neg_mvfderiv σ f (σ.poissonBracket g k),
      poissonBracket_eq_neg_mvfderiv σ g (σ.poissonBracket k f),
      poissonBracket_eq_neg_mvfderiv σ k (σ.poissonBracket f g)]
    simp only [← poissonBracket_def]
    ring
  · simp only [poissonBracket_eq_zero_of_not_isInvertible_flat hx, add_zero]
    exact (mextDeriv σ.val x).map_coord_zero 0
      (hamiltonianVectorField_eq_zero_of_not_isInvertible_flat hx f)

/-- **The Jacobi identity for the Poisson bracket** of a closed two-form:
`{f, {g, k}} + {g, {k, f}} + {k, {f, g}} = 0` at every point where `f`, `g`, `k` are of class `C²`.
No nondegeneracy is needed. -/
theorem poissonBracket_jacobi (hσ : σ.IsClosed) {k : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hk : ContMDiffAt I 𝓘(ℝ) 2 k x) :
    σ.poissonBracket f (σ.poissonBracket g k) x + σ.poissonBracket g (σ.poissonBracket k f) x +
      σ.poissonBracket k (σ.poissonBracket f g) x = 0 := by
  rw [← mextDeriv_apply_hamiltonianVectorField hf hg hk, (SmoothForm.isClosed_def σ).1 hσ,
    Pi.zero_apply, zero_apply]

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] (h : σ.IsNondegenerate)
include h

/-- For a nondegenerate closed form on a finite-dimensional manifold, the Hamiltonian vector field
of the Poisson bracket of two `C²` functions is `X_{{f, g}} = -[X_f, X_g]`. -/
theorem hamiltonianVectorField_poissonBracket (hσ : σ.IsClosed) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) :
    σ.hamiltonianVectorField (σ.poissonBracket f g) =
      -mlieBracket I (σ.hamiltonianVectorField f) (σ.hamiltonianVectorField g) :=
  hamiltonianVectorField_poissonBracket_of_isInvertible h.isInvertible_flat hσ hf hg

/-- **Locally Poisson-commuting functions have commuting Hamiltonian vector fields.** For a
nondegenerate closed form on a finite-dimensional manifold and `C²` functions `f` and `g` whose
Poisson bracket vanishes near `x`, the Lie bracket `[X_f, X_g]` vanishes at `x`. -/
theorem mlieBracket_hamiltonianVectorField_eq_zero (hσ : σ.IsClosed) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hfg : σ.poissonBracket f g =ᶠ[𝓝 x] fun _ ↦ 0) :
    mlieBracket I (σ.hamiltonianVectorField f) (σ.hamiltonianVectorField g) x = 0 :=
  mlieBracket_hamiltonianVectorField_eq_zero_of_isInvertible h.isInvertible_flat hσ hf hg hfg

/-- For a nondegenerate closed form on a finite-dimensional manifold, the Poisson bracket of `C²`
functions satisfies `{f, {g, k}} = {{f, g}, k} - {{f, k}, g}`. -/
theorem poissonBracket_poissonBracket (hσ : σ.IsClosed) {k : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hk : ContMDiff I 𝓘(ℝ) 2 k) (x : M) :
    σ.poissonBracket f (σ.poissonBracket g k) x =
      σ.poissonBracket (σ.poissonBracket f g) k x -
        σ.poissonBracket (σ.poissonBracket f k) g x :=
  poissonBracket_poissonBracket_of_isInvertible h.isInvertible_flat hσ hf hg hk x

/-- **A nondegenerate two-form is closed exactly when its Poisson bracket satisfies the Jacobi
identity**, on a finite-dimensional Hausdorff manifold. -/
theorem isClosed_iff_jacobi [T2Space M] :
    σ.IsClosed ↔ ∀ (f g k : C^∞⟮I, M; ℝ⟯) (x : M),
      σ.poissonBracket f (σ.poissonBracket g k) x + σ.poissonBracket g (σ.poissonBracket k f) x +
        σ.poissonBracket k (σ.poissonBracket f g) x = 0 := by
  have h2 (f : C^∞⟮I, M; ℝ⟯) : ContMDiff I 𝓘(ℝ) 2 f := f.contMDiff.of_le (by simp)
  refine ⟨fun hσ f g k x ↦ poissonBracket_jacobi hσ (h2 f x) (h2 g x) (h2 k x), fun hJ ↦ ?_⟩
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro x
  ext v
  -- Every tangent vector at `x` is the value of the Hamiltonian vector field of a smooth function.
  choose F _ hF using fun i ↦ exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (σ.flat x (v i))
  have hv : v = ![σ.hamiltonianVectorField (F 0) x, σ.hamiltonianVectorField (F 1) x,
      σ.hamiltonianVectorField (F 2) x] := by
    have hi (i) : v i = σ.hamiltonianVectorField (F i) x := by
      rw [hamiltonianVectorField_def, hF, (h.isInvertible_flat x).inverse_apply_self]
    funext i
    fin_cases i <;> exact hi _
  rw [hv, mextDeriv_apply_hamiltonianVectorField (h2 _ x) (h2 _ x) (h2 _ x), hJ, zero_apply]

end IsNondegenerate

end SmoothTwoForm

end TauCeti
