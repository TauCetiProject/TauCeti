/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Maps preserving distances or inner products

Mathlib knows that a *linear* isometry preserves the inner product
(`LinearIsometry.inner_map_map`), and, through the Mazur--Ulam theorem
(`IsometryEquiv.toRealLinearIsometryEquivOfMapZero`), that a *surjective* isometry of normed spaces
fixing the origin is linear. Between real inner product spaces neither hypothesis is needed, and
neither is a globally defined map: on any set `s` containing the origin, a map that fixes the
origin and preserves distances between points of `s` already preserves the inner product on `s`.

The reason is polarisation. The three quantities `‖x‖`, `‖y‖`, `‖x - y‖` determine `⟪x, y⟫_ℝ`
(`real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two`), and all three
are preserved: the two norms because `0 ∈ s` is a fixed point, so `‖g z‖ = ‖g z - g 0‖ = ‖z - 0‖`,
and the third by hypothesis. Nothing about linearity, surjectivity, or continuity enters, and the
conclusion is available point by point on `s` rather than only after an extension.

A map that preserves the real inner product of every pair of points, into a normed space, is
linear, again with no linearity, continuity or surjectivity assumed. The reason is that the
squared norm of the defect `g (a • z + b • w) - a • g z - b • g w` expands into inner products of
values of `g`, which equal the corresponding inner products in the source, where the defect is
`0`. This is what makes an isonormal process linear in `L²`
(`TauCeti.IsIsonormal.isLinearRandomField`).

## Main results

* `TauCeti.norm_map_of_dist_map_eq` — a map fixing the origin and preserving distances on `s`
  preserves norms on `s`.
* `TauCeti.real_inner_map_map_of_dist_map_eq` — such a map preserves the real inner product.
* `TauCeti.map_smul_add_smul_of_inner_map_map` — a map preserving the real inner product into a
  normed space is linear, again with no linearity or continuity assumed.
* `LinearIsometry.re_inner_map_map` and `LinearIsometryEquiv.re_inner_map_map` — a semilinear
  isometry preserves the real part of the inner product.
* `LinearIsometry.inner_map_map_eq_conj` — a conjugate-linear isometry conjugates inner products.
* `LinearIsometryEquiv.inner_map_map_eq_flip`: an antiunitary map exchanges the arguments of the
  inner product.
* `LinearIsometry.inner_map_comm_of_involutive` and
  `LinearIsometry.real_inner_map_comm_of_involutive` — an involution of this kind gives a
  symmetric pairing. Over the reals the symmetry holds for any involutive semilinear isometry.

The first two feed the classification of the distance-preserving self-maps of a disc of `ℂ`
about the origin, and that of the isometries of the Poincaré disc. There the map is given only on
an open ball, and is assumed neither linear nor bijective; Mazur--Ulam asks for an isometric
equivalence of the whole space, so none of its hypotheses are on hand, and this polarisation is
what replaces it.

The argument is adapted from the original proofs of
`TauCeti.norm_map_of_pseudoHyperbolicExpr_map_eq` and
`TauCeti.real_inner_map_map_of_pseudoHyperbolicExpr_map_eq` in
`TauCeti/Analysis/Complex/Conformal/Poincare/Isometry/Classification.lean`, with the unit disc of
`ℂ` relaxed to an arbitrary set `s` containing the origin. The second of those lemmas now derives
from `TauCeti.real_inner_map_map_of_dist_map_eq`.
-/

public section

namespace TauCeti

open RealInnerProductSpace

section Seminormed

variable {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F] {s : Set E} {g : E → F}

/-- **A distance-preserving map fixing the origin preserves norms.** If `0 ∈ s` is fixed by `g`
and `g` preserves distances between points of `s`, then `g` preserves the norm of every point of
`s`. -/
theorem norm_map_of_dist_map_eq (h0 : (0 : E) ∈ s) (hg0 : g 0 = 0)
    (hg : ∀ z ∈ s, ∀ w ∈ s, dist (g z) (g w) = dist z w) {z : E} (hz : z ∈ s) :
    ‖g z‖ = ‖z‖ := by
  simpa [hg0] using hg z hz 0 h0

end Seminormed

section InnerProduct

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] {s : Set E} {g : E → F}

/-- **A distance-preserving map fixing the origin preserves the real inner product.**

Neither linearity nor surjectivity of `g` is assumed, and `g` need only be distance-preserving
between points of `s`; the conclusion is correspondingly restricted to `s`. -/
theorem real_inner_map_map_of_dist_map_eq (h0 : (0 : E) ∈ s) (hg0 : g 0 = 0)
    (hg : ∀ z ∈ s, ∀ w ∈ s, dist (g z) (g w) = dist z w) {z w : E} (hz : z ∈ s) (hw : w ∈ s) :
    ⟪g z, g w⟫ = ⟪z, w⟫ := by
  simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← dist_eq_norm, hg z hz w hw, norm_map_of_dist_map_eq h0 hg0 hg hz,
    norm_map_of_dist_map_eq h0 hg0 hg hw]

end InnerProduct

section Linear

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F}

/-- **A map preserving the real inner product is linear.** If `g` preserves the real inner product
of every pair of points and its target is a normed (Hausdorff) space, then
`g (a • z + b • w) = a • g z + b • g w`; no linearity, continuity or surjectivity is assumed. -/
theorem map_smul_add_smul_of_inner_map_map (hg : ∀ z w, ⟪g z, g w⟫ = ⟪z, w⟫) (a b : ℝ) (z w : E) :
    g (a • z + b • w) = a • g z + b • g w := by
  -- The squared norm of the defect expands into inner products of values of `g`, which are those
  -- of the defect `(a • z + b • w) - a • z - b • w = 0` in `E`.
  have h : ⟪g (a • z + b • w) - a • g z - b • g w, g (a • z + b • w) - a • g z - b • g w⟫ =
      ⟪(a • z + b • w) - a • z - b • w, (a • z + b • w) - a • z - b • w⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hg]
  simpa [sub_sub, sub_eq_zero] using h

end Linear

end TauCeti

namespace LinearIsometry

open scoped ComplexConjugate InnerProductSpace

variable {𝕜 E E' : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup E'] [InnerProductSpace 𝕜 E']

/-- A semilinear isometry, possibly between inner product spaces over different scalar fields,
preserves the real part of the inner product. The target need only be a module over the codomain
`R₂` of `σ`, unrelated to its scalar field: for instance a real-linear isometry into a complex
inner product space. -/
-- `simp↓`, so that it applies before `inner_map_map_eq_conj` rewrites the inner product.
@[simp↓]
theorem re_inner_map_map {R₂ 𝕜₂ F : Type*} [Semiring R₂] [RCLike 𝕜₂] [SeminormedAddCommGroup F]
    [InnerProductSpace 𝕜₂ F] [Module R₂ F] {σ : 𝕜 →+* R₂} (f : E →ₛₗᵢ[σ] F) (x y : E) :
    RCLike.re ⟪f x, f y⟫_𝕜₂ = RCLike.re ⟪x, y⟫_𝕜 := by
  simp only [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four, ← map_add, ← map_sub,
    norm_map]

/-- A conjugate-linear isometry conjugates the inner product: `⟪f x, f y⟫ = conj ⟪x, y⟫`. -/
@[simp]
theorem inner_map_map_eq_conj (f : E →ₗᵢ⋆[𝕜] E') (x y : E) :
    ⟪f x, f y⟫_𝕜 = conj ⟪x, y⟫_𝕜 := by
  -- Polarize: `f` turns `x ∓ I • y` into `f x ± I • f y`, which swaps the imaginary terms.
  have h₁ : f x - (RCLike.I : 𝕜) • f y = f (x + (RCLike.I : 𝕜) • y) := by
    simp [map_add, map_smulₛₗ, sub_eq_add_neg]
  have h₂ : f x + (RCLike.I : 𝕜) • f y = f (x - (RCLike.I : 𝕜) • y) := by
    simp [map_sub, map_smulₛₗ]
  rw [inner_eq_sum_norm_sq_div_four (f x), inner_eq_sum_norm_sq_div_four x, h₁, h₂, ← map_add,
    ← map_sub, norm_map, norm_map, norm_map, norm_map]
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, RCLike.conj_ofReal, RCLike.conj_I,
    map_ofNat]
  ring

/-- The pairing associated to an involutive conjugate-linear isometry is symmetric. -/
theorem inner_map_comm_of_involutive (J : E →ₗᵢ⋆[𝕜] E) (hJ : Function.Involutive J) (x y : E) :
    ⟪x, J y⟫_𝕜 = ⟪y, J x⟫_𝕜 := by
  have h := J.inner_map_map_eq_conj (J x) y
  rwa [hJ, inner_conj_symm] at h

/-- An involutive semilinear isometry gives a symmetric pairing for any real inner product
inducing the given norm. -/
theorem real_inner_map_comm_of_involutive {R F : Type*} [Semiring R] {σ : R →+* R}
    [SeminormedAddCommGroup F] [Module R F] [InnerProductSpace ℝ F]
    (J : F →ₛₗᵢ[σ] F) (hJ : Function.Involutive J) (x y : F) :
    inner ℝ x (J y) = inner ℝ y (J x) := by
  have h := TauCeti.real_inner_map_map_of_dist_map_eq (s := Set.univ) (g := J)
    (Set.mem_univ _) (map_zero J) (fun z _ w _ => J.dist_map z w)
    (Set.mem_univ (J x)) (Set.mem_univ y)
  rwa [hJ, real_inner_comm y (J x)] at h

end LinearIsometry

namespace LinearIsometryEquiv

/-- The linear map underlying `e.toLinearIsometry` is the one underlying `e.toLinearEquiv`. -/
theorem toLinearIsometry_toLinearMap {R R₂ E E₂ : Type*} [Semiring R] [Semiring R₂]
    {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂]
    (e : E ≃ₛₗᵢ[σ₁₂] E₂) : e.toLinearIsometry.toLinearMap = e.toLinearEquiv.toLinearMap :=
  rfl

open scoped InnerProductSpace

/-- A semilinear isometric equivalence, possibly between inner product spaces over different scalar
fields, preserves the real part of the inner product. -/
-- `simp↓`, so that it applies before `inner_map_map_eq_flip` rewrites the inner product.
@[simp↓]
theorem re_inner_map_map {𝕜 𝕜₂ E F : Type*} [RCLike 𝕜] [RCLike 𝕜₂] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [SeminormedAddCommGroup F] [InnerProductSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂}
    {σ' : 𝕜₂ →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (f : E ≃ₛₗᵢ[σ] F) (x y : E) :
    RCLike.re ⟪f x, f y⟫_𝕜₂ = RCLike.re ⟪x, y⟫_𝕜 :=
  f.toLinearIsometry.re_inner_map_map x y

variable {𝕜 E E' : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup E'] [InnerProductSpace 𝕜 E']

/-- An antiunitary map exchanges the arguments of the inner product: `⟪J x, J y⟫ = ⟪y, x⟫`. -/
@[simp]
theorem inner_map_map_eq_flip (J : E ≃ₗᵢ⋆[𝕜] E') (x y : E) : ⟪J x, J y⟫_𝕜 = ⟪y, x⟫_𝕜 :=
  (J.toLinearIsometry.inner_map_map_eq_conj x y).trans (inner_conj_symm y x)

end LinearIsometryEquiv
