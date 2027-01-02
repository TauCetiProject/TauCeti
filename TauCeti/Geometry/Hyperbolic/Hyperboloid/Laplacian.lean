/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Operator
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedDeriv.Germ
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.PDE.Wave.Lorentz
import TauCeti.Geometry.Hyperbolic.Hyperboloid.Lorentz
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The Laplace–Beltrami operator of real hyperbolic space

Let `ℍⁿ` be the upper sheet of `[x, x] = 1` in `Fin (n + 1) → ℝ`, with the Lorentz form
`[x, y] = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ`. The Laplace–Beltrami operator of `ℍⁿ` is the ambient wave
operator `∂₁² + ⋯ + ∂ₙ² - ∂₀²` applied to the extension `y ↦ f (y / √[y, y])` of `f` that is
homogeneous of degree `0`. The functions have values in a real normed space.

The value at a point of `ℍⁿ` depends only on the restriction of `f` to `ℍⁿ`, and where that
restriction is of class `C²` the operator commutes with `SO₀(n, 1)`. This follows from the
invariance of the wave operator on `ℝ × ℝⁿ` under the isometries of the Minkowski form. For the
functions of one variable `[x, b]` the operator is an ordinary differential operator, and with `b`
the base point `o` this gives the radial part `φ'' + (n - 1) coth t φ'`, where `t = d(o, x)`.

At points outside `ℍⁿ` the operator has no geometric meaning.

## Main definitions

* `TauCeti.RealHyperbolic.hyperbolicLaplacian n f x`: the Laplace–Beltrami operator.

## Main results

* `Filter.EventuallyEq.hyperbolicLaplacian_eq`, `TauCeti.RealHyperbolic.hyperbolicLaplacian_congr`:
  at a point of `ℍⁿ`, the Laplacian depends only on the values of the function on `ℍⁿ` near the
  point.
* `TauCeti.RealHyperbolic.hyperbolicLaplacian_const`, `hyperbolicLaplacian_add`,
  `hyperbolicLaplacian_const_smul`: linearity; the sum rule is for functions of class `C²`.
* `TauCeti.RealHyperbolic.hyperbolicLaplacian_eq_neg_dAlembertian`: for functions of class `C²`, the
  Laplacian is minus the d'Alembertian of the homogeneous extension.
* `TauCeti.RealHyperbolic.hyperbolicLaplacian_comp`: `Δ(f ∘ g) = (Δf) ∘ g` for `g ∈ SO₀(n, 1)` and
  `f` of class `C²`.
* `TauCeti.RealHyperbolic.hyperbolicLaplacian_comp_lorentz`:
  `Δ(φ([·, b])) = ([x, b]² - [b, b]) φ''([x, b]) + n [x, b] φ'([x, b])` for `φ` of class `C²`.
* `TauCeti.RealHyperbolic.hyperbolicLaplacian_lorentz`: `Δ[·, b] = n [·, b]`.
* `TauCeti.RealHyperbolic.hyperbolicLaplacian_comp_hyperbolicDist`: the radial part at any centre.
* `TauCeti.RealHyperbolic.hyperbolicLaplacian_radial`: the radial part, at points other than `o`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, §11.5, (11.5.1)–(11.5.3),
  pp. 411–412.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, vol. 2,
  §9.1.8, (11)–(13), pp. 20–21.
* The definition, and the statement of the formula for `φ([·, b])` and its proof by second
  derivatives along the coordinate lines, are adapted from B. Braams, `lean-SFVK`
  (<https://github.com/bjbraams/lean-SFVK>): `SFVK/RankOne/Basic/Hyperbolic.lean` and
  `SFVK/RankOne/Hyperbolic.lean` (`hyperbolicLaplacian_comp_lorentz`).
-/

public section

open Filter Matrix Set
open scoped ContDiff Topology

namespace TauCeti.RealHyperbolic

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Laplace–Beltrami operator of `ℍⁿ`**: `Δf(x) = (∂₁² + ⋯ + ∂ₙ² - ∂₀²) f(y / √[y, y])` at
`y = x`, the ambient wave operator applied to the extension of `f` that is homogeneous of degree
`0`. It is meant for `x ∈ ℍⁿ`, and there only the values of `f` on `ℍⁿ` matter
(`TauCeti.RealHyperbolic.hyperbolicLaplacian_congr`). -/
noncomputable def hyperbolicLaplacian (n : ℕ) (f : (Fin (n + 1) → ℝ) → F)
    (x : Fin (n + 1) → ℝ) : F :=
  ∑ i : Fin n, iteratedDeriv 2 (fun s : ℝ ↦
      f ((√(lorentz (x + s • Pi.single i.succ 1) (x + s • Pi.single i.succ 1)))⁻¹ •
        (x + s • Pi.single i.succ 1))) 0 -
    iteratedDeriv 2 (fun s : ℝ ↦
      f ((√(lorentz (x + s • Pi.single 0 1) (x + s • Pi.single 0 1)))⁻¹ •
        (x + s • Pi.single 0 1))) 0

/-- The defining formula of `hyperbolicLaplacian`. -/
theorem hyperbolicLaplacian_def (n : ℕ) (f : (Fin (n + 1) → ℝ) → F) (x : Fin (n + 1) → ℝ) :
    hyperbolicLaplacian n f x =
      ∑ i : Fin n, iteratedDeriv 2 (fun s : ℝ ↦
          f ((√(lorentz (x + s • Pi.single i.succ 1) (x + s • Pi.single i.succ 1)))⁻¹ •
            (x + s • Pi.single i.succ 1))) 0 -
        iteratedDeriv 2 (fun s : ℝ ↦
          f ((√(lorentz (x + s • Pi.single 0 1) (x + s • Pi.single 0 1)))⁻¹ •
            (x + s • Pi.single 0 1))) 0 :=
  (rfl)

/-! ### The radial projection onto the hyperboloid -/

/-- The radial projection `y ↦ [y, y] ^ (-1/2) • y`. -/
private noncomputable def normalize (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (√(lorentz y y))⁻¹ • y

/-- The defining formula of the Laplacian, for the extension `f ∘ normalize` of `f`. -/
private lemma hyperbolicLaplacian_eq_normalize (f : (Fin (n + 1) → ℝ) → F)
    (x : Fin (n + 1) → ℝ) : hyperbolicLaplacian n f x =
      ∑ i : Fin n, iteratedDeriv 2 (fun s : ℝ ↦ (f ∘ normalize) (x + s • Pi.single i.succ 1)) 0 -
        iteratedDeriv 2 (fun s : ℝ ↦ (f ∘ normalize) (x + s • Pi.single 0 1)) 0 := by
  simp only [hyperbolicLaplacian_def, Function.comp_apply, normalize]

/-- In the coordinates of `ℝ × ℝⁿ` the radial projection is `hyperboloidNormalize`. -/
private lemma coordEquiv_normalize (y : Fin (n + 1) → ℝ) :
    coordEquiv n (normalize y) = hyperboloidNormalize (coordEquiv n y) := by
  rw [normalize, map_smul, lorentz_self_eq_minkowskiNormSq, hyperboloidNormalize_def]

/-- The radial projection fixes the points of `ℍⁿ`. -/
private lemma normalize_of_mem {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    normalize x = x :=
  (coordEquiv n).injective <| by
    rw [coordEquiv_normalize, hyperboloidNormalize_of_mem (mem_hyperboloid_iff_coordEquiv_mem.1 hx)]

/-- Near a point of `ℍⁿ`, the radial projection takes values in `ℍⁿ`. -/
private lemma eventually_normalize_mem {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    ∀ᶠ y in 𝓝 x, normalize y ∈ hyperboloid n := by
  have hc : Continuous (coordEquiv n) := (coordEquiv n).toLinearMap.continuous_of_finiteDimensional
  have hx' := mem_futureCone.1
    (hyperboloid_subset_futureCone (mem_hyperboloid_iff_coordEquiv_mem.1 hx))
  filter_upwards [hc.snd.norm.continuousAt.eventually_lt hc.fst.continuousAt hx'] with y hy
  rw [mem_hyperboloid_iff_coordEquiv_mem, coordEquiv_normalize]
  exact hyperboloidNormalize_mem (mem_futureCone.2 hy)

/-- The radial projection is smooth at the points of `ℍⁿ`. -/
private lemma contDiffAt_normalize {m : ℕ∞ω} {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    ContDiffAt ℝ m normalize x := by
  have h := contDiffAt_hyperboloidNormalize (m := m) (minkowskiNormSq_pos
    (hyperboloid_subset_futureCone (mem_hyperboloid_iff_coordEquiv_mem.1 hx)))
  have he : normalize = (coordEquiv n).symm ∘ hyperboloidNormalize ∘ coordEquiv n := by
    funext y
    simp only [Function.comp_apply, ← coordEquiv_normalize, LinearEquiv.symm_apply_apply]
  rw [he]
  exact (coordEquiv n).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (h.comp x (coordEquiv n).toContinuousLinearEquiv.contDiff.contDiffAt)

/-- The radial projection is continuous at the points of `ℍⁿ`, with values in `ℍⁿ`. -/
private lemma tendsto_normalize {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    Tendsto normalize (𝓝 x) (𝓝[hyperboloid n] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_normalize_mem hx⟩
  simpa only [normalize_of_mem hx] using
    (contDiffAt_normalize (m := 0) hx).continuousAt.tendsto

/-- Radial extension preserves regularity at points of the hyperboloid. -/
private lemma contDiffAt_comp_normalize {m : ℕ∞ω} {f : (Fin (n + 1) → ℝ) → F}
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hf : ContDiffWithinAt ℝ m f (hyperboloid n) x) : ContDiffAt ℝ m (f ∘ normalize) x := by
  rw [← normalize_of_mem hx] at hf
  exact (hf.comp x (contDiffAt_normalize hx).contDiffWithinAt fun _ h ↦ h).contDiffAt
    (eventually_normalize_mem hx)

/-- The radial projection is smooth along the lines through a point of `ℍⁿ`. -/
private lemma contDiffAt_normalize_add_smul {m : ℕ∞ω} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) (e : Fin (n + 1) → ℝ) :
    ContDiffAt ℝ m (fun s : ℝ ↦ normalize (x + s • e)) 0 :=
  ContDiffAt.comp (g := normalize) (f := fun s : ℝ ↦ x + s • e) 0
    (by simpa using contDiffAt_normalize hx) (by fun_prop)

/-- The extension of a function that is `C²` on `ℍⁿ`, along a line through a point of `ℍⁿ`. -/
private lemma contDiffAt_comp_normalize_add_smul {m : ℕ∞ω} {f : (Fin (n + 1) → ℝ) → F}
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hf : ContDiffWithinAt ℝ m f (hyperboloid n) x) (e : Fin (n + 1) → ℝ) :
    ContDiffAt ℝ m (fun s : ℝ ↦ (f ∘ normalize) (x + s • e)) 0 :=
  ContDiffAt.comp (g := f ∘ normalize) (f := fun s : ℝ ↦ x + s • e) 0
    (by simpa using contDiffAt_comp_normalize hx hf) (by fun_prop)

/-! ### Locality and linearity -/

/-- At a point `x` of `ℍⁿ`, functions that agree on `ℍⁿ` near `x` have the same Laplacian. -/
theorem _root_.Filter.EventuallyEq.hyperbolicLaplacian_eq {f g : (Fin (n + 1) → ℝ) → F}
    {x : Fin (n + 1) → ℝ} (h : f =ᶠ[𝓝[hyperboloid n] x] g) (hx : x ∈ hyperboloid n) :
    hyperbolicLaplacian n f x = hyperbolicLaplacian n g x := by
  have key (e : Fin (n + 1) → ℝ) : iteratedDeriv 2 (fun s : ℝ ↦ (f ∘ normalize) (x + s • e)) 0 =
      iteratedDeriv 2 (fun s : ℝ ↦ (g ∘ normalize) (x + s • e)) 0 := by
    exact Filter.EventuallyEq.iteratedDeriv_comp_add_smul_eq (f := f ∘ normalize)
      (g := g ∘ normalize) ((tendsto_normalize hx).eventually h) e 2
  simp only [hyperbolicLaplacian_eq_normalize, key]

/-- At the points of `ℍⁿ`, the Laplacian depends only on the values of the function on `ℍⁿ`. -/
theorem hyperbolicLaplacian_congr {f g : (Fin (n + 1) → ℝ) → F} (h : EqOn f g (hyperboloid n))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    hyperbolicLaplacian n f x = hyperbolicLaplacian n g x :=
  h.eventuallyEq_nhdsWithin.hyperbolicLaplacian_eq hx

/-- The Laplacian of a constant function is zero. -/
@[simp]
theorem hyperbolicLaplacian_const (c : F) (x : Fin (n + 1) → ℝ) :
    hyperbolicLaplacian n (fun _ ↦ c) x = 0 := by
  simp [hyperbolicLaplacian_def, iteratedDeriv_const]

/-- At a point of `ℍⁿ`, the Laplacian of a sum of functions whose restrictions to `ℍⁿ` are of class
`C²` there is the sum of the Laplacians. -/
theorem hyperbolicLaplacian_add {f g : (Fin (n + 1) → ℝ) → F} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) (hf : ContDiffWithinAt ℝ 2 f (hyperboloid n) x)
    (hg : ContDiffWithinAt ℝ 2 g (hyperboloid n) x) :
    hyperbolicLaplacian n (fun y ↦ f y + g y) x =
      hyperbolicLaplacian n f x + hyperbolicLaplacian n g x := by
  have key (e : Fin (n + 1) → ℝ) :
      iteratedDeriv 2 (fun s : ℝ ↦ ((fun y ↦ f y + g y) ∘ normalize) (x + s • e)) 0 =
        iteratedDeriv 2 (fun s : ℝ ↦ (f ∘ normalize) (x + s • e)) 0 +
          iteratedDeriv 2 (fun s : ℝ ↦ (g ∘ normalize) (x + s • e)) 0 :=
    iteratedDeriv_fun_add (contDiffAt_comp_normalize_add_smul hx hf e)
      (contDiffAt_comp_normalize_add_smul hx hg e)
  simp only [hyperbolicLaplacian_eq_normalize, key, Finset.sum_add_distrib, add_sub_add_comm]

/-- The Laplacian commutes with multiplication by scalars. -/
@[simp]
theorem hyperbolicLaplacian_const_smul {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 F]
    [ContinuousConstSMul 𝕜 F] (c : 𝕜) (f : (Fin (n + 1) → ℝ) → F)
    (x : Fin (n + 1) → ℝ) :
    hyperbolicLaplacian n (fun y ↦ c • f y) x = c • hyperbolicLaplacian n f x := by
  have : SMulCommClass ℝ 𝕜 F := (ContinuousConstSMul.smulCommClass_real 𝕜 F).symm
  have key (e : Fin (n + 1) → ℝ) :
      iteratedDeriv 2 (fun s : ℝ ↦ ((fun y ↦ c • f y) ∘ normalize) (x + s • e)) 0 =
        c • iteratedDeriv 2 (fun s : ℝ ↦ (f ∘ normalize) (x + s • e)) 0 :=
    iteratedDeriv_const_smul_field c _
  simp only [hyperbolicLaplacian_eq_normalize, key, ← Finset.smul_sum, smul_sub]

/-! ### The Laplacian as a wave operator -/

/-- In the coordinates of `ℝ × ℝⁿ` the extension `f ∘ normalize` is composition with
`hyperboloidNormalize`. -/
private lemma comp_symm_hyperboloidNormalize {α : Type*} (f : (Fin (n + 1) → ℝ) → α) :
    (fun p ↦ f ((coordEquiv n).symm (hyperboloidNormalize p))) =
      (f ∘ normalize) ∘ (coordEquiv n).symm.toContinuousLinearEquiv := by
  funext p
  rw [Function.comp_apply, Function.comp_apply, LinearEquiv.coe_toContinuousLinearEquiv',
    ← (coordEquiv n).symm_apply_apply (normalize _), coordEquiv_normalize,
    LinearEquiv.apply_symm_apply]

/-- The extension, in the coordinates of `ℝ × ℝⁿ`, of a function that is `Cᵐ` on `ℍⁿ`. -/
theorem contDiffAt_comp_symm_hyperboloidNormalize {m : ℕ∞ω}
    {f : (Fin (n + 1) → ℝ) → F}
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hf : ContDiffWithinAt ℝ m f (hyperboloid n) x) :
    ContDiffAt ℝ m (fun p ↦ f ((coordEquiv n).symm (hyperboloidNormalize p)))
      (coordEquiv n x) := by
  rw [comp_symm_hyperboloidNormalize]
  refine ContDiffAt.comp _ ?_ (ContinuousLinearEquiv.contDiff _).contDiffAt
  simpa only [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.symm_apply_apply] using
    contDiffAt_comp_normalize hx hf

/-- At a point `x` of `ℍⁿ` where the restriction of `f` to `ℍⁿ` is of class `C²`, the Laplacian of
`f` is minus the d'Alembertian `∂ₜ² - Δ` on `ℝ × ℝⁿ` of the extension of `f` that is homogeneous of
degree `0`. -/
theorem hyperbolicLaplacian_eq_neg_dAlembertian {f : (Fin (n + 1) → ℝ) → F}
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hf : ContDiffWithinAt ℝ 2 f (hyperboloid n) x) :
    hyperbolicLaplacian n f x =
      -dAlembertian (fun p ↦ f ((coordEquiv n).symm (hyperboloidNormalize p)))
        (coordEquiv n x) := by
  have hφ := contDiffAt_comp_symm_hyperboloidNormalize hx hf
  rw [comp_symm_hyperboloidNormalize] at hφ ⊢
  set L := (coordEquiv n).symm.toContinuousLinearEquiv
  have hL (p : ℝ × EuclideanSpace ℝ (Fin n)) : L p = (coordEquiv n).symm p :=
    congrFun (LinearEquiv.coe_toContinuousLinearEquiv' _) p
  have hx' : L (coordEquiv n x) = x := by rw [hL, LinearEquiv.symm_apply_apply]
  -- the second derivative along a line, in the coordinates of `ℝ × ℝⁿ`
  have key (e : ℝ × EuclideanSpace ℝ (Fin n)) :
      iteratedDeriv 2 (fun s : ℝ ↦ (f ∘ normalize) (x + s • L e)) 0 =
        fderiv ℝ (fderiv ℝ ((f ∘ normalize) ∘ L)) (coordEquiv n x) e e := by
    have h := ContDiffAt.deriv_deriv_comp_add_smul (y := e) (t := (0 : ℝ)) (x := coordEquiv n x)
      (by simpa only [zero_smul, add_zero] using hφ)
    have hline : (fun s : ℝ ↦ (f ∘ normalize) (x + s • L e)) =
        fun s ↦ ((f ∘ normalize) ∘ L) (coordEquiv n x + s • e) :=
      funext fun s ↦ by simp only [Function.comp_apply, map_add, map_smul, hx']
    rw [iteratedDeriv_succ, iteratedDeriv_one, hline, h, zero_smul, add_zero]
  have h0 : L (1, 0) = Pi.single 0 1 := by
    ext i; cases i using Fin.cases <;> simp [hL]
  have hsucc (i : Fin n) : L (0, EuclideanSpace.basisFun (Fin n) ℝ i) = Pi.single i.succ 1 := by
    ext j; cases j using Fin.cases <;> simp [hL, Pi.single_apply]
  rw [dAlembertian_eq_sub_sum (EuclideanSpace.basisFun (Fin n) ℝ) hφ, neg_sub,
    hyperbolicLaplacian_eq_normalize]
  simp only [← key, h0, hsucc]

/-- **Invariance of the Laplacian**: `Δ(f ∘ g)(x) = (Δf)(g x)` for `g ∈ SO₀(n, 1)` and `x ∈ ℍⁿ`,
when the restriction of `f` to `ℍⁿ` is of class `C²` at `g x`. -/
theorem hyperbolicLaplacian_comp {f : (Fin (n + 1) → ℝ) → F} (g : lorentzGroup n)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hf : ContDiffWithinAt ℝ 2 f (hyperboloid n) (g • x)) :
    hyperbolicLaplacian n (fun y ↦ f (g • y)) x = hyperbolicLaplacian n f (g • x) := by
  have hgx {y : Fin (n + 1) → ℝ} (hy : y ∈ hyperboloid n) : g • y ∈ hyperboloid n :=
    lorentzGroup_smul_eq_mulVec g y ▸ mulVec_mem_hyperboloid g hy
  have hcd : ContDiff ℝ 2 fun y : Fin (n + 1) → ℝ ↦ g • y := by
    simp only [lorentzGroup_smul_eq_mulVec, ← Matrix.mulVecLin_apply]
    exact (LinearMap.toContinuousLinearMap _).contDiff
  -- `g`, in the coordinates of `ℝ × ℝⁿ`, is an isometry of the Minkowski form
  set c := coordEquiv n
  have hform : ∀ u v, minkowskiForm _ (c u) (c v) =
      ((-1 : ℝˣ) : ℝ) • lorentzBilin n u v := by
    intro u v
    simp [lorentzBilin_apply, lorentz_eq_fst_mul_fst_sub_inner, minkowskiForm_apply, c,
      sub_eq_add_neg, add_comm]
  have hg : Matrix.SpecialLinearGroup.toLin' g.val ∈ (lorentzBilin n).isometryGroup := by
    rw [LinearMap.mem_isometryGroup_iff]
    intro u v
    simpa only [lorentzBilin_apply, Matrix.SpecialLinearGroup.toLin'_apply] using
      lorentz_mulVec g u v
  let G := c.isometryGroupCongrOfSMul (-1 : ℝˣ) hform ⟨_, hg⟩
  have hG (p : ℝ × EuclideanSpace ℝ (Fin n)) :
      (G : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] _) p = c (g • c.symm p) := by
    simp only [G, LinearEquiv.coe_isometryGroupCongrOfSMul_apply,
      Matrix.SpecialLinearGroup.toLin'_apply, lorentzGroup_smul_eq_mulVec]
  have hGx : (G : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] _) (c x) = c (g • x) := by
    rw [hG, LinearEquiv.symm_apply_apply]
  have hext : (fun p ↦ f (g • c.symm (hyperboloidNormalize p))) =
      (fun p ↦ f (c.symm (hyperboloidNormalize p))) ∘
        (G : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] _) := by
    funext p
    have h := hyperboloidNormalize_map (L := LinearMap.toContinuousLinearMap
      (G : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n)).toLinearMap)
      (fun v ↦ by simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
        minkowskiNormSq_map_of_mem_isometryGroup]) p
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap] at h
    rw [Function.comp_apply, h, hG, LinearEquiv.symm_apply_apply]
  have hφ := contDiffAt_comp_symm_hyperboloidNormalize (hgx hx) hf
  rw [hyperbolicLaplacian_eq_neg_dAlembertian (f := fun y ↦ f (g • y)) hx (hf.comp x
      hcd.contDiffWithinAt fun _ ↦ hgx),
    hyperbolicLaplacian_eq_neg_dAlembertian (hgx hx) hf, hext, dAlembertian_apply,
    waveOp_curry_comp_of_mem_isometryGroup G (by rwa [hGx]), hGx, dAlembertian_apply]

/-! ### Functions of `[x, b]` -/

/-- The derivative of `s ↦ [x + s e, x + s e] ^ (-1/2)`. -/
private lemma hasDerivAt_inv_sqrt_lorentz_add_smul {x e : Fin (n + 1) → ℝ} {s : ℝ}
    (hs : 0 < lorentz (x + s • e) (x + s • e)) :
    HasDerivAt (fun s : ℝ ↦ (√(lorentz (x + s • e) (x + s • e)))⁻¹)
      (-(lorentz e x + s * lorentz e e) * (√(lorentz (x + s • e) (x + s • e)))⁻¹ ^ 3) s := by
  have hq : HasDerivAt (fun s : ℝ ↦ lorentz (x + s • e) (x + s • e))
      (2 * (lorentz e x + s * lorentz e e)) s := by
    have h (s : ℝ) : lorentz (x + s • e) (x + s • e) =
        lorentz x x + (2 * lorentz e x) * s + lorentz e e * s ^ 2 := by
      simp only [lorentz_add_left, lorentz_add_right, lorentz_smul_left, lorentz_smul_right,
        lorentz_comm x e]
      ring
    simp only [h]
    exact (hasDerivAt_quadratic _ _ _ s).congr_deriv (by ring)
  refine ((hq.sqrt hs.ne').inv (Real.sqrt_pos.2 hs).ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 hs).ne'
  field_simp

/-- The first two derivatives at `0` of `s ↦ [normalize (x + s e), b]`, for `x ∈ ℍⁿ`. -/
private lemma derivatives_lorentz_normalize (b e : Fin (n + 1) → ℝ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ lorentz (normalize (x + s • e)) b) 0 ∧
      deriv (fun s : ℝ ↦ lorentz (normalize (x + s • e)) b) 0 =
        lorentz e b - lorentz x b * lorentz e x ∧
      iteratedDeriv 2 (fun s : ℝ ↦ lorentz (normalize (x + s • e)) b) 0 =
        lorentz x b * (3 * lorentz e x ^ 2 - lorentz e e) - 2 * lorentz e x * lorentz e b := by
  have h1 := (mem_hyperboloid.1 hx).1
  set r : ℝ → ℝ := fun s ↦ (√(lorentz (x + s • e) (x + s • e)))⁻¹
  have hr0 : r 0 = 1 := by simp [r, h1]
  have hz : (fun s : ℝ ↦ lorentz (normalize (x + s • e)) b) =
      fun s ↦ (lorentz x b + s * lorentz e b) * r s := by
    funext s
    rw [normalize, lorentz_smul_left, lorentz_add_left x (s • e) b, lorentz_smul_left s e b,
      mul_comm]
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < lorentz (x + s • e) (x + s • e) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ x + s • e).tendsto' 0 x (by simp)).eventually
      ((contDiff_id.lorentz contDiff_id (m := 0)).continuous.continuousAt.eventually_const_lt
        (by simp only [id_eq, h1, zero_lt_one]))
  have hl (s : ℝ) : HasDerivAt (fun s ↦ lorentz x b + s * lorentz e b) (lorentz e b) s := by
    simpa using ((hasDerivAt_id' s).mul_const (lorentz e b)).const_add (lorentz x b)
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ (lorentz x b + s * lorentz e b) * r s)
      (lorentz e b * r s + (lorentz x b + s * lorentz e b) *
        (-(lorentz e x + s * lorentz e e) * r s ^ 3)) s :=
    hpos.mono fun s hs ↦ (hl s).mul (hasDerivAt_inv_sqrt_lorentz_add_smul hs)
  have hr' := hasDerivAt_inv_sqrt_lorentz_add_smul hpos.self_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_id.lorentz (contDiff_const (c := b))).contDiffAt.comp 0
      (contDiffAt_normalize_add_smul hx e)
  · rw [hz, hd.self_of_nhds.deriv, hr0]
    ring
  · rw [hz, iteratedDeriv_succ, iteratedDeriv_one]
    refine deriv_deriv_eq_of_hasDerivAt hd
      (((hr'.const_mul _).add ((hl 0).mul ((((hasDerivAt_id' (0 : ℝ)).mul_const
        (lorentz e e)).const_add (lorentz e x)).neg.mul (hr'.pow 3)))).congr_deriv ?_)
    simp [h1]
    ring

/-- The signed sum over the coordinate vectors is minus the Lorentz form. -/
private lemma sum_lorentz_single_mul_sub (x y : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, lorentz (Pi.single i.succ 1) x * lorentz (Pi.single i.succ 1) y -
      lorentz (Pi.single 0 1) x * lorentz (Pi.single 0 1) y = -lorentz x y := by
  have h (i : Fin n) (z : Fin (n + 1) → ℝ) : lorentz (Pi.single i.succ 1) z = -z i.succ := by
    simp [lorentz_def, Pi.single_apply, (Fin.succ_ne_zero _).symm]
  simp [h, ← basePoint_def, lorentz_def x y]

/-- The signed sum of the Lorentz squares of the coordinate vectors is `-(n + 1)`. -/
private lemma sum_lorentz_single_self_sub :
    ∑ i : Fin n, lorentz (Pi.single i.succ 1) (Pi.single i.succ (1 : ℝ)) -
      lorentz (n := n) (Pi.single 0 1) (Pi.single 0 1) = -(n + 1) := by
  have h (i : Fin n) : lorentz (Pi.single i.succ 1) (Pi.single i.succ (1 : ℝ)) = -1 := by
    simp [lorentz_def, Pi.single_apply, (Fin.succ_ne_zero _).symm]
  simp [h, ← basePoint_def]
  ring

/-- The second derivative of `φ ([·, b])`, extended homogeneously, along the line through `x` in the
direction `e`. -/
private lemma iteratedDeriv_two_comp_lorentz_normalize {φ : ℝ → F} (b e : Fin (n + 1) → ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) (hφ : ContDiffAt ℝ 2 φ (lorentz x b)) :
    iteratedDeriv 2 (fun s : ℝ ↦ ((fun y ↦ φ (lorentz y b)) ∘ normalize) (x + s • e)) 0 =
      (lorentz e (b - lorentz x b • x) * lorentz e (b - lorentz x b • x)) •
          iteratedDeriv 2 φ (lorentz x b) +
        (3 * lorentz x b * (lorentz e x * lorentz e x) - lorentz x b * lorentz e e -
          2 * (lorentz e x * lorentz e b)) • deriv φ (lorentz x b) := by
  obtain ⟨hc, hd, hd2⟩ := derivatives_lorentz_normalize b e hx
  have h0 : lorentz (normalize (x + (0 : ℝ) • e)) b = lorentz x b := by
    rw [zero_smul, add_zero, normalize_of_mem hx]
  have h := iteratedDeriv_scomp_two (g := φ) (by rwa [h0]) hc
  rw [hd, hd2, h0] at h
  refine h.trans ?_
  rw [lorentz_sub_right, lorentz_smul_right]
  congr 2 <;> ring

/-- The Laplacian of a function `φ` of `[·, b]` at a point `x` of `ℍⁿ`, for any vector `b` and `φ`
of class `C²` at `[x, b]`: `([x, b]² - [b, b]) φ''([x, b]) + n [x, b] φ'([x, b])`. -/
theorem hyperbolicLaplacian_comp_lorentz {φ : ℝ → F} (b : Fin (n + 1) → ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) (hφ : ContDiffAt ℝ 2 φ (lorentz x b)) :
    hyperbolicLaplacian n (fun y ↦ φ (lorentz y b)) x =
      (lorentz x b ^ 2 - lorentz b b) • iteratedDeriv 2 φ (lorentz x b) +
        (n * lorentz x b) • deriv φ (lorentz x b) := by
  have h1 := (mem_hyperboloid.1 hx).1
  have hA := sum_lorentz_single_mul_sub (b - lorentz x b • x) (b - lorentz x b • x)
  have hB := sum_lorentz_single_mul_sub x x
  have hC := sum_lorentz_single_mul_sub x b
  have hD := sum_lorentz_single_self_sub (n := n)
  have hw : lorentz (b - lorentz x b • x) (b - lorentz x b • x) =
      lorentz b b - lorentz x b ^ 2 := by
    simp only [lorentz_sub_left, lorentz_sub_right, lorentz_smul_left, lorentz_smul_right, h1,
      lorentz_comm b x]
    ring
  rw [hyperbolicLaplacian_eq_normalize]
  simp only [iteratedDeriv_two_comp_lorentz_normalize b _ hx hφ, Finset.sum_add_distrib,
    ← Finset.sum_smul]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul, hA, hw, neg_sub]
  congr 2
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination 3 * lorentz x b * hB - lorentz x b * hD - 2 * hC - 3 * lorentz x b * h1

/-- The linear functions `[·, b]` are eigenfunctions of the Laplacian on `ℍⁿ`, with eigenvalue `n`.
For `b = o` this is `Δx₀ = n x₀`. -/
theorem hyperbolicLaplacian_lorentz (b : Fin (n + 1) → ℝ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) :
    hyperbolicLaplacian n (fun y ↦ lorentz y b) x = n * lorentz x b := by
  simpa [iteratedDeriv_succ] using hyperbolicLaplacian_comp_lorentz b hx (φ := id) contDiffAt_id

/-- The radial Laplacian formula for distance from any centre `p` on the hyperboloid. -/
theorem hyperbolicLaplacian_comp_hyperbolicDist {φ : ℝ → F} {p x : Fin (n + 1) → ℝ}
    (hp : p ∈ hyperboloid n) (hx : x ∈ hyperboloid n) (hxp : x ≠ p)
    (hφ : ContDiffAt ℝ 2 φ (hyperbolicDist p x)) :
    hyperbolicLaplacian n (fun y ↦ φ (hyperbolicDist p y)) x =
      iteratedDeriv 2 φ (hyperbolicDist p x) +
        ((n - 1) * (Real.cosh (hyperbolicDist p x) / Real.sinh (hyperbolicDist p x))) •
          deriv φ (hyperbolicDist p x) := by
  have h1 : 1 < lorentz x p :=
    lt_of_le_of_ne' (one_le_lorentz hx hp) ((lorentz_eq_one_iff hx hp).not.2 hxp)
  simp only [hyperbolicDist_def, lorentz_comm p] at hφ ⊢
  set t := Real.arcosh (lorentz x p)
  have ht : 0 < t := Real.arcosh_pos h1
  have hct : Real.cosh t = lorentz x p := Real.cosh_arcosh h1.le
  -- `φ ∘ arcosh` is `C²` near `[x, p]`, and `φ` is its composition with `cosh` near `t`
  have hψ : ContDiffAt ℝ 2 (φ ∘ Real.arcosh) (Real.cosh t) :=
    hct ▸ hφ.comp (lorentz x p) (Real.contDiffAt_arcosh h1)
  have hcomp : (φ ∘ Real.arcosh) ∘ Real.cosh =ᶠ[𝓝 t] φ :=
    (eventually_gt_nhds ht).mono fun s hs ↦ by
      simp only [Function.comp_apply, Real.arcosh_cosh hs.le]
  have hd : deriv φ t = Real.sinh t • deriv (φ ∘ Real.arcosh) (Real.cosh t) := by
    rw [← hcomp.deriv_eq, deriv.scomp _ (hψ.differentiableAt two_ne_zero)
      Real.differentiableAt_cosh, Real.deriv_cosh]
  have hd2 : iteratedDeriv 2 φ t = Real.sinh t ^ 2 • iteratedDeriv 2 (φ ∘ Real.arcosh)
      (Real.cosh t) + Real.cosh t • deriv (φ ∘ Real.arcosh) (Real.cosh t) := by
    have hc : iteratedDeriv 2 Real.cosh t = Real.cosh t := by simp [iteratedDeriv_succ]
    rw [← hcomp.iteratedDeriv_eq 2, iteratedDeriv_scomp_two hψ Real.contDiff_cosh.contDiffAt,
      Real.deriv_cosh, hc]
  have h := hyperbolicLaplacian_comp_lorentz (φ := φ ∘ Real.arcosh) p hx
    (by rwa [← hct])
  simp only [(mem_hyperboloid.1 hp).1, Function.comp_apply] at h
  have hs := (Real.sinh_pos_iff.2 ht).ne'
  rw [h, hd, hd2, ← hct, smul_smul, add_assoc, ← add_smul, Real.sinh_sq]
  congr 2
  field_simp
  ring

/-- **Radial part of the Laplacian**: at a point `x ≠ o` of `ℍⁿ` with `t = d(o, x)`,
`Δ(φ(d(o, ·)))(x) = φ''(t) + (n - 1) coth t φ'(t)` for `φ` of class `C²` at `t`. -/
theorem hyperbolicLaplacian_radial {φ : ℝ → F} {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hxo : x ≠ basePoint n) (hφ : ContDiffAt ℝ 2 φ (hyperbolicDist (basePoint n) x)) :
    hyperbolicLaplacian n (fun y ↦ φ (hyperbolicDist (basePoint n) y)) x =
      iteratedDeriv 2 φ (hyperbolicDist (basePoint n) x) +
        ((n - 1) * (Real.cosh (hyperbolicDist (basePoint n) x) /
          Real.sinh (hyperbolicDist (basePoint n) x))) •
          deriv φ (hyperbolicDist (basePoint n) x) :=
  hyperbolicLaplacian_comp_hyperbolicDist (basePoint_mem_hyperboloid n) hx hxo hφ

end TauCeti.RealHyperbolic
