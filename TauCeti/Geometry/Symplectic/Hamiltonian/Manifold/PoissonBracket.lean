/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Poisson brackets on symplectic manifolds

Let `σ` be a smooth two-form on a manifold `M`. The **Poisson bracket** of two functions
`f, g : M → ℝ` is `{f, g} = σ(X_f, X_g)` (`TauCeti.SmoothTwoForm.poissonBracket`), where
`X_f = (σ♭)⁻¹ df` is the Hamiltonian vector field (`TauCeti.SmoothTwoForm.hamiltonianVectorField`).

It is antisymmetric, vanishes on constants and at points where the flat map `σ♭` is not
invertible, is bilinear on differentiable functions, and satisfies the Leibniz rule
`{fg, k} = f{g, k} + g{f, k}` in each argument (`TauCeti.SmoothTwoForm.poissonBracket_mul_left`,
`TauCeti.SmoothTwoForm.poissonBracket_mul_right`). Everywhere it equals the directional derivative
`{f, g} = df(X_g) = -dg(X_f)` (`TauCeti.SmoothTwoForm.poissonBracket_eq_mvfderiv`,
`TauCeti.SmoothTwoForm.poissonBracket_eq_neg_mvfderiv`), with both sides vanishing wherever `σ♭` is
not invertible. Its value at `x` only depends on the germs of `f` and `g` at `x`
(`Filter.EventuallyEq.poissonBracket_eq`).

On a Banach manifold where every flat map of `σ` is invertible, the Poisson bracket of two
`C^(n+1)` functions is `C^n` (`TauCeti.SmoothTwoForm.contMDiff_poissonBracket_of_isInvertible`),
and the Poisson bracket of two jointly `C^(n+1)` families of functions is jointly `C^n`
(`TauCeti.SmoothTwoForm.contMDiff_poissonBracket_uncurry_of_isInvertible`), with finite-dimensional
forms `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_poissonBracket` and
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_poissonBracket_uncurry`.

## Main declarations

* `TauCeti.SmoothTwoForm.poissonBracket`: the Poisson bracket `{f, g} = σ(X_f, X_g)`.
* `TauCeti.SmoothTwoForm.poissonBracket_eq_mvfderiv`,
  `TauCeti.SmoothTwoForm.poissonBracket_eq_neg_mvfderiv`: `{f, g} = df(X_g) = -dg(X_f)`.
* `TauCeti.SmoothTwoForm.poissonBracket_mul_left`,
  `TauCeti.SmoothTwoForm.poissonBracket_mul_right`: the Leibniz rule in each argument.
* `TauCeti.SmoothTwoForm.contMDiff_poissonBracket_of_isInvertible`,
  `TauCeti.SmoothTwoForm.contMDiff_poissonBracket_uncurry_of_isInvertible`: regularity of the
  Poisson bracket of functions and families on a Banach manifold with invertible flat maps, with
  the finite-dimensional forms `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_poissonBracket`
  and `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_poissonBracket_uncurry`.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1 (Hamiltonian vector fields and Poisson brackets on symplectic manifolds).
* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Chapter 1.
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {f g : M → ℝ}

/-- The **Poisson bracket** `{f, g}(x) = σ(X_f x, X_g x)` of two functions. It is
`{f, g} = df(X_g)` (`TauCeti.SmoothTwoForm.poissonBracket_eq_mvfderiv`). -/
def poissonBracket (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) : ℝ :=
  SmoothBundleForm.eval₂ σ x (σ.hamiltonianVectorField f x) (σ.hamiltonianVectorField g x)

/-- The Poisson bracket unfolds as `σ` evaluated on the two Hamiltonian vector fields. -/
theorem poissonBracket_def (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) :
    σ.poissonBracket f g x =
      SmoothBundleForm.eval₂ σ x (σ.hamiltonianVectorField f x) (σ.hamiltonianVectorField g x) :=
  (rfl)

/-- **The Poisson bracket is local**: at `x` it depends only on the germs of the two functions at
`x`. -/
theorem _root_.Filter.EventuallyEq.poissonBracket_eq {f₁ f₂ g₁ g₂ : M → ℝ} {x : M}
    (h₁ : f₁ =ᶠ[𝓝 x] g₁) (h₂ : f₂ =ᶠ[𝓝 x] g₂) :
    σ.poissonBracket f₁ f₂ x = σ.poissonBracket g₁ g₂ x := by
  rw [poissonBracket_def, poissonBracket_def, h₁.hamiltonianVectorField_eq,
    h₂.hamiltonianVectorField_eq]

/-- The Poisson bracket is antisymmetric. -/
theorem neg_poissonBracket (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) :
    -σ.poissonBracket g f x = σ.poissonBracket f g x := by
  rw [poissonBracket_def, poissonBracket_def, SmoothBundleForm.eval₂_swap σ x, neg_neg]

@[simp]
theorem poissonBracket_self (σ : SmoothTwoForm I M) (f : M → ℝ) (x : M) :
    σ.poissonBracket f f x = 0 := SmoothBundleForm.eval₂_self σ x _

@[simp]
theorem poissonBracket_const_left (σ : SmoothTwoForm I M) (c : ℝ) (g : M → ℝ) (x : M) :
    σ.poissonBracket (fun _ ↦ c) g x = 0 := by
  rw [poissonBracket_def, hamiltonianVectorField_const, ← SmoothForm.bilinFormAt_apply]
  simp

@[simp]
theorem poissonBracket_const_right (σ : SmoothTwoForm I M) (f : M → ℝ) (c : ℝ) (x : M) :
    σ.poissonBracket f (fun _ ↦ c) x = 0 := by
  rw [poissonBracket_def, hamiltonianVectorField_const, ← SmoothForm.bilinFormAt_apply,
    Pi.zero_apply, map_zero]

/-- The Poisson bracket vanishes at every point where the flat map of `σ` is not invertible, since
both Hamiltonian vector fields vanish there. -/
theorem poissonBracket_eq_zero_of_not_isInvertible_flat {x : M} (hx : ¬(σ.flat x).IsInvertible)
    (f g : M → ℝ) : σ.poissonBracket f g x = 0 := by
  rw [poissonBracket_def, hamiltonianVectorField_eq_zero_of_not_isInvertible_flat hx,
    SmoothBundleForm.eval₂_zero_left]

/-- Adding a constant to the first Hamiltonian does not change the Poisson bracket. -/
@[simp]
theorem poissonBracket_add_const_left (σ : SmoothTwoForm I M) (f : M → ℝ) (c : ℝ) (g : M → ℝ)
    (x : M) : σ.poissonBracket (fun y ↦ f y + c) g x = σ.poissonBracket f g x := by
  rw [poissonBracket_def, poissonBracket_def, hamiltonianVectorField_add_const]

/-- Adding a constant to the second Hamiltonian does not change the Poisson bracket. -/
@[simp]
theorem poissonBracket_add_const_right (σ : SmoothTwoForm I M) (f g : M → ℝ) (c : ℝ) (x : M) :
    σ.poissonBracket f (fun y ↦ g y + c) x = σ.poissonBracket f g x := by
  rw [poissonBracket_def, poissonBracket_def, hamiltonianVectorField_add_const]

/-- The Poisson bracket is additive in its first argument on differentiable functions. -/
theorem poissonBracket_add_left {k : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.poissonBracket (f + g) k x = σ.poissonBracket f k x + σ.poissonBracket g k x := by
  simp only [poissonBracket_def, hamiltonianVectorField_add hf hg,
    ← SmoothForm.bilinFormAt_apply, map_add, LinearMap.add_apply]

/-- If `f` and `g` Poisson-commute with `k` at a point and `g` is differentiable there, then `f + g`
Poisson-commutes with `k` at that point. -/
theorem poissonBracket_add_left_eq_zero {k : M → ℝ} {x : M} (hf : σ.poissonBracket f k x = 0)
    (hg : σ.poissonBracket g k x = 0) (hg' : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.poissonBracket (f + g) k x = 0 := by
  by_cases hf' : MDifferentiableAt I 𝓘(ℝ) f x
  · rw [poissonBracket_add_left hf' hg', hf, hg, add_zero]
  · -- `f + g` is not differentiable at `x`, so its Hamiltonian vector field vanishes there.
    have h : ¬MDifferentiableAt I 𝓘(ℝ) (f + g) x := fun h ↦ hf' (by simpa using h.sub hg')
    rw [poissonBracket_def, hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt h,
      SmoothBundleForm.eval₂_zero_left]

/-- The Poisson bracket is additive in its second argument on differentiable functions. -/
theorem poissonBracket_add_right {k : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.poissonBracket k (f + g) x = σ.poissonBracket k f x + σ.poissonBracket k g x := by
  simp only [poissonBracket_def, hamiltonianVectorField_add hf hg,
    ← SmoothForm.bilinFormAt_apply, map_add]

/-- Negating the first argument negates the Poisson bracket. -/
@[simp]
theorem poissonBracket_neg_left (x : M) : σ.poissonBracket (-f) g x = -σ.poissonBracket f g x := by
  simp only [poissonBracket_def, hamiltonianVectorField_neg, ← SmoothForm.bilinFormAt_apply,
    map_neg, LinearMap.neg_apply]

/-- Negating the second argument negates the Poisson bracket. -/
@[simp]
theorem poissonBracket_neg_right (x : M) : σ.poissonBracket f (-g) x = -σ.poissonBracket f g x := by
  simp only [poissonBracket_def, hamiltonianVectorField_neg, ← SmoothForm.bilinFormAt_apply,
    map_neg]

/-- Multiplication of the first argument by a real constant scales the Poisson bracket. -/
theorem poissonBracket_const_smul_left (c : ℝ) (x : M) :
    σ.poissonBracket (c • f) g x = c • σ.poissonBracket f g x := by
  simp only [poissonBracket_def, hamiltonianVectorField_const_smul c x,
    ← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply]

/-- Multiplication of the second argument by a real constant scales the Poisson bracket. -/
theorem poissonBracket_const_smul_right (c : ℝ) (x : M) :
    σ.poissonBracket f (c • g) x = c • σ.poissonBracket f g x := by
  simp only [poissonBracket_def, hamiltonianVectorField_const_smul c x,
    ← SmoothForm.bilinFormAt_apply, map_smul]

/-- The Poisson bracket is subtractive in its first argument on differentiable functions. -/
theorem poissonBracket_sub_left {k : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.poissonBracket (f - g) k x = σ.poissonBracket f k x - σ.poissonBracket g k x := by
  simp only [poissonBracket_def, hamiltonianVectorField_sub hf hg,
    ← SmoothForm.bilinFormAt_apply, map_sub, LinearMap.sub_apply]

/-- The Poisson bracket is subtractive in its second argument on differentiable functions. -/
theorem poissonBracket_sub_right {k : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.poissonBracket k (f - g) x = σ.poissonBracket k f x - σ.poissonBracket k g x := by
  simp only [poissonBracket_def, hamiltonianVectorField_sub hf hg,
    ← SmoothForm.bilinFormAt_apply, map_sub]

/-- **The Leibniz rule for the Poisson bracket** in its first argument:
`{fg, k} = f{g, k} + g{f, k}` at every point where `f` and `g` are differentiable. -/
theorem poissonBracket_mul_left {k : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.poissonBracket (f * g) k x = f x * σ.poissonBracket g k x + g x * σ.poissonBracket f k x := by
  simp only [poissonBracket_def, hamiltonianVectorField_def, mvfderiv_mul hf hg, map_add, map_smul,
    ← SmoothForm.bilinFormAt_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

/-- **The Leibniz rule for the Poisson bracket** in its second argument:
`{k, fg} = f{k, g} + g{k, f}` at every point where `f` and `g` are differentiable. -/
theorem poissonBracket_mul_right {k : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.poissonBracket k (f * g) x = f x * σ.poissonBracket k g x + g x * σ.poissonBracket k f x := by
  simp only [poissonBracket_def, hamiltonianVectorField_def, mvfderiv_mul hf hg, map_add, map_smul,
    ← SmoothForm.bilinFormAt_apply, smul_eq_mul]

/-- The Poisson bracket is additive in its first argument on finite sums of functions
differentiable at the point: `{∑ fᵢ, g} = ∑ {fᵢ, g}`. -/
theorem poissonBracket_fun_sum_left {ι : Type*} {s : Finset ι} {F : ι → M → ℝ} {x : M}
    (hF : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (F i) x) :
    σ.poissonBracket (fun y ↦ ∑ i ∈ s, F i y) g x = ∑ i ∈ s, σ.poissonBracket (F i) g x := by
  simp only [poissonBracket_def, hamiltonianVectorField_fun_sum hF,
    ← SmoothForm.bilinFormAt_apply, map_sum, LinearMap.sum_apply]

/-- The Poisson bracket is additive in its second argument on finite sums of functions
differentiable at the point: `{f, ∑ gᵢ} = ∑ {f, gᵢ}`. -/
theorem poissonBracket_fun_sum_right {ι : Type*} {s : Finset ι} {G : ι → M → ℝ} {x : M}
    (hG : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (G i) x) :
    σ.poissonBracket f (fun y ↦ ∑ i ∈ s, G i y) x = ∑ i ∈ s, σ.poissonBracket f (G i) x := by
  simp only [poissonBracket_def, hamiltonianVectorField_fun_sum hG,
    ← SmoothForm.bilinFormAt_apply, map_sum]

/-- The Poisson bracket `{f, g}` is minus the derivative of `g` along the Hamiltonian vector
field of `f`. If the flat map `σ.flat x` is not invertible, both Hamiltonian vector fields vanish
at `x` and both sides are zero. -/
theorem poissonBracket_eq_neg_mvfderiv (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) :
    σ.poissonBracket f g x = -mvfderiv I g x (σ.hamiltonianVectorField f x) := by
  by_cases hx : (σ.flat x).IsInvertible
  · rw [← neg_poissonBracket, poissonBracket_def, ← flat_apply]
    simp [hamiltonianVectorField_def, hx.self_apply_inverse]
  · rw [poissonBracket_eq_zero_of_not_isInvertible_flat hx,
      hamiltonianVectorField_eq_zero_of_not_isInvertible_flat hx, map_zero, neg_zero]

/-- The Poisson bracket `{f, g}` is the derivative of `f` along the Hamiltonian vector field of
`g`. -/
theorem poissonBracket_eq_mvfderiv (σ : SmoothTwoForm I M) (f g : M → ℝ) (x : M) :
    σ.poissonBracket f g x = mvfderiv I f x (σ.hamiltonianVectorField g x) := by
  rw [← neg_poissonBracket, poissonBracket_eq_neg_mvfderiv, neg_neg]

section IsInvertible

variable [CompleteSpace E] (hσ : ∀ x, (σ.flat x).IsInvertible)
include hσ

/-- **Regularity of the Poisson bracket.** On a Banach manifold, if every flat map of `σ` is
invertible, the Poisson bracket of two `C^(n+1)` functions is `C^n`, for `n ≤ ∞`. -/
theorem contMDiff_poissonBracket_of_isInvertible {n : WithTop ℕ∞} (hn : n ≤ ∞) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hg : ContMDiff I 𝓘(ℝ) (n + 1) g) :
    ContMDiff I 𝓘(ℝ) n (σ.poissonBracket f g) := by
  -- `{f, g} = df(X_g)`, the derivative of `f` along a `C^n` vector field.
  rw [funext (σ.poissonBracket_eq_mvfderiv f g)]
  exact (hf.contMDiff_mvfderiv_apply le_rfl).comp
    (contMDiff_hamiltonianVectorField_of_isInvertible hσ hn hg)

/-- **Joint regularity of the Poisson bracket of a family.** On a Banach manifold, if every flat
map of `σ` is invertible, and `f g : N → M → ℝ` are two families of functions which are jointly
`C^(n+1)` on `N × M`, the Poisson bracket `(p, x) ↦ {f p, g p}(x)` is jointly `C^n`, for
`n ≤ ∞`. -/
theorem contMDiff_poissonBracket_uncurry_of_isInvertible {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {n : WithTop ℕ∞} (hn : n ≤ ∞) {f g : N → M → ℝ}
    (hf : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry f))
    (hg : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry g)) :
    ContMDiff (J.prod I) 𝓘(ℝ) n (fun q : N × M ↦ σ.poissonBracket (f q.1) (g q.1) q.2) := by
  -- Pair the jointly `C^n` differential of `f` with the jointly `C^n` field `X_g`, in the
  -- trivial line bundle, and read off the fibre component: `{f, g} = df(X_g)`.
  have hc : ContMDiff (J.prod I) 𝓘(ℝ) n _ := fun q ↦
    (hf.contMDiff_totalSpaceMk_mvfderiv_uncurry q).clm_bundle_apply_scalar
      (contMDiff_hamiltonianVectorField_uncurry_of_isInvertible hσ hn hg q)
  exact hc.congr fun _ ↦ σ.poissonBracket_eq_mvfderiv _ _ _

end IsInvertible

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] (h : σ.IsNondegenerate)
include h

/-- **Regularity of the Poisson bracket.** For a nondegenerate two-form on a finite-dimensional
manifold, the Poisson bracket of two `C^(n+1)` functions is `C^n`, for `n ≤ ∞`. -/
theorem contMDiff_poissonBracket {n : WithTop ℕ∞} (hn : n ≤ ∞) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hg : ContMDiff I 𝓘(ℝ) (n + 1) g) :
    ContMDiff I 𝓘(ℝ) n (σ.poissonBracket f g) :=
  contMDiff_poissonBracket_of_isInvertible h.isInvertible_flat hn hf hg

/-- **Joint regularity of the Poisson bracket of a family.** For a nondegenerate two-form on a
finite-dimensional manifold and two families of functions `f g : N → M → ℝ` which are jointly
`C^(n+1)` on `N × M`, the Poisson bracket `(p, x) ↦ {f p, g p}(x)` is jointly `C^n`, for
`n ≤ ∞`. -/
theorem contMDiff_poissonBracket_uncurry {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {n : WithTop ℕ∞} (hn : n ≤ ∞) {f g : N → M → ℝ}
    (hf : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry f))
    (hg : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry g)) :
    ContMDiff (J.prod I) 𝓘(ℝ) n (fun q : N × M ↦ σ.poissonBracket (f q.1) (g q.1) q.2) :=
  contMDiff_poissonBracket_uncurry_of_isInvertible h.isInvertible_flat hn hf hg

end IsNondegenerate

end SmoothTwoForm

end TauCeti
