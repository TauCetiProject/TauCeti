/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.Manifold.Rescale
import TauCeti.Geometry.Symplectic.Manifold.StronglyNondegenerate

/-!
# Hamiltonian vector fields on symplectic manifolds

Let `σ` be a smooth two-form on a manifold `M`. A vector field `X` is a **Hamiltonian vector field**
of a function `f : M → ℝ` when `ι_X σ = df`, that is `σ(X x, v) = df_x(v)` for every tangent
vector `v` at every point `x` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField`). This is the
sign convention of the vector-space API `TauCeti.SymplecticForm.hamiltonianVectorField`.

The Hamiltonian vector field of `f` is `X_f = (σ♭)⁻¹ df`, the inverse flat map
`TauCeti.SmoothTwoForm.flat` applied to the differential of `f`
(`TauCeti.SmoothTwoForm.hamiltonianVectorField`). Wherever every flat map is invertible, `X_f` is
the unique Hamiltonian vector field of `f`
(`TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_eq_of_isInvertible`), and on a Banach
manifold smoothness of the inverse flat maps makes the Hamiltonian vector field of a `C^(n+1)`
function a `C^n` vector field
(`TauCeti.SmoothTwoForm.contMDiff_hamiltonianVectorField_of_isInvertible`), which is the regularity
needed to integrate it to a Hamiltonian flow. The flat maps are invertible for a nondegenerate form
on a finite-dimensional manifold, where these statements read
`TauCeti.SmoothTwoForm.IsNondegenerate.isHamiltonianVectorField_iff_eq` and
`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_hamiltonianVectorField`, and for a strongly
nondegenerate form on a Banach manifold, one whose flat maps are all onto the continuous dual
(`TauCeti.Geometry.Symplectic.Manifold.StronglyNondegenerate`). Rescaling the form by `c ≠ 0`
rescales the Hamiltonian vector field by `c⁻¹`
(`TauCeti.SmoothTwoForm.IsNondegenerate.hamiltonianVectorField_smul`), and post-composing the
Hamiltonian with a real function `φ` rescales it pointwise by `φ'`, `X_{φ ∘ f} = φ'(f) X_f`
(`TauCeti.SmoothTwoForm.hamiltonianVectorField_comp`). The value of `X_f` at `x` only depends on the
germ of `f` at `x` (`Filter.EventuallyEq.hamiltonianVectorField_eq`). At a point where the flat
map is invertible, `X_f` is the unique vector whose contraction with `σ` is `df`, with no condition
on `σ` elsewhere (`TauCeti.SmoothTwoForm.hamiltonianVectorField_eq_iff_of_isInvertible_flat`).

The predicate itself needs neither finite dimension nor invertible flat maps. With no
nondegeneracy it is linear and satisfies the Leibniz rule: for differentiable `f` and `g` with
Hamiltonian vector fields `X` and `Y`, `X + Y` is one of `f + g` and `f • Y + g • X` one of `f * g`
(`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.add`,
`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mul`), while `c • X` is one of `c • f` for every
`f` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.const_smul`) and `X` is one of `c • f` for
the form `c • σ` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.smul_form`). For a fiberwise
nondegenerate form, whose flat maps are injective but need not be surjective in infinite
dimension, a function has at most one Hamiltonian vector field
(`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.unique`), and its zeros are the critical points
of the function (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.apply_eq_zero_iff`).

Since `σ` is alternating, `df(X) = σ(X, X) = 0` for a Hamiltonian vector field `X` of `f`: the
Hamiltonian is constant along the integral curves of `X`, which is conservation of energy
(`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.apply_eq_of_isMIntegralCurveOn`). The orbits of
`G + f ∘ F`, where `G` is supported in `{F < s}` and `f` is constant on `(-∞, s]`, either stay in
`{F < s}` as orbits of `G` or lie in a level of `F` as orbits of `f'(c) X_F`
(`TauCeti.SmoothTwoForm.IsNondegenerate.isMIntegralCurve_or_exists_of_isMIntegralCurve_add_comp`).

Poisson brackets on manifolds are in
`TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket`, functoriality, naturality,
open restrictions, and comparison with constant symplectic forms are in
`TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality`, and chart-variation helpers for the
first variation of action functionals are in
`TauCeti.Geometry.Symplectic.Hamiltonian.LoopVariation`.

## Main declarations

* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField`: the equation `ι_X σ = df`, also in the
  language of forms (`TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq`).
* `TauCeti.SmoothTwoForm.hamiltonianVectorField`: the Hamiltonian vector field `(σ♭)⁻¹ df`.
* `TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_eq_of_isInvertible`: existence and
  uniqueness of the Hamiltonian vector field when the flat maps are invertible, with the
  finite-dimensional form `TauCeti.SmoothTwoForm.IsNondegenerate.isHamiltonianVectorField_iff_eq`.
* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.add`,
  `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.const_smul`,
  `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.smul_form`,
  `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mul`: linearity and the Leibniz rule of the
  predicate, with no nondegeneracy.
* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.unique`,
  `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.apply_eq_zero_iff`: uniqueness and zeros of
  Hamiltonian vector fields of a fiberwise nondegenerate form, in any model.
* `TauCeti.SmoothTwoForm.contMDiff_hamiltonianVectorField_of_isInvertible`: on a Banach manifold
  with invertible flat maps, a `C^(n+1)` Hamiltonian has a `C^n` Hamiltonian vector field, with the
  version `TauCeti.SmoothTwoForm.contMDiff_hamiltonianVectorField_uncurry_of_isInvertible` for
  jointly `C^(n+1)` families of Hamiltonians, such as time-dependent ones, its pointwise form
  `TauCeti.SmoothTwoForm.contMDiffAt_hamiltonianVectorField_uncurry_of_isInvertible`, and the
  finite-dimensional forms `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_hamiltonianVectorField`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_hamiltonianVectorField_uncurry` and
  `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffAt_hamiltonianVectorField_uncurry`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.continuous_mvfderiv_hamiltonianVectorField`: the
  pushforward `d e (X_{H_t})` by a `C¹` map `e` of the Hamiltonian vector field of a `C¹`
  time-dependent Hamiltonian is continuous, and uniformly bounded on a compact manifold for a
  Hamiltonian periodic in time
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_le`),
  and for a family of Hamiltonians over a compact set of parameters
  (`exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact` in the same namespace), and
  over a compact subset of any manifold
  (`exists_forall_mem_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact` in the same namespace).
* `TauCeti.SmoothTwoForm.IsNondegenerate.eq_of_isMIntegralCurve_hamiltonianVectorField`: an integral
  curve of `X_f` along which `f` is `C²` is determined by its value at one time.
* `TauCeti.SmoothTwoForm.IsNondegenerate.hamiltonianVectorField_smul`: `X^{cσ}_f = c⁻¹ X^σ_f`.
* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.apply_eq_of_isMIntegralCurveOn`: conservation
  of energy along integral curves on preconnected sets of times, with the global case
  `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.apply_eq_of_isMIntegralCurve`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isMIntegralCurve_or_exists_of_isMIntegralCurve_add_comp`:
  the dichotomy for the integral curves of `X_{G + f ∘ F}`.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1 (Hamiltonian vector fields on symplectic manifolds).
* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Chapter 1.
-/

public section

noncomputable section

open scoped ContDiff Manifold Matrix Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {f g : M → ℝ} {X : (x : M) → TangentSpace I x}

/-! ### Hamiltonian vector fields -/

/-- A vector field `X` is a **Hamiltonian vector field** of `f` for the two-form `σ` when
`ι_X σ = df`: `σ(X x, v) = df_x(v)` for every tangent vector `v` at every point `x`. -/
def IsHamiltonianVectorField (σ : SmoothTwoForm I M) (f : M → ℝ)
    (X : (x : M) → TangentSpace I x) : Prop :=
  ∀ x v, SmoothBundleForm.eval₂ σ x (X x) v = mvfderiv I f x v

/-- The defining characterization of a Hamiltonian vector field. -/
theorem isHamiltonianVectorField_iff :
    σ.IsHamiltonianVectorField f X ↔ ∀ x v, SmoothBundleForm.eval₂ σ x (X x) v = mvfderiv I f x v :=
  Iff.rfl

/-- A Hamiltonian vector field is one whose flat is the differential of the Hamiltonian. -/
theorem isHamiltonianVectorField_iff_flat :
    σ.IsHamiltonianVectorField f X ↔ ∀ x, σ.flat x (X x) = mvfderiv I f x := by
  simp only [isHamiltonianVectorField_iff, ContinuousLinearMap.ext_iff, flat_apply]

/-- A Hamiltonian vector field in the language of forms: the interior product `ι_X σ` is the
exterior derivative of the `0`-form of the Hamiltonian. -/
theorem isHamiltonianVectorField_iff_interior_eq :
    σ.IsHamiltonianVectorField f X ↔
      RoughForm.interior X σ.val = mextDeriv (RoughForm.ofFunction I f) := by
  -- Both sides are one-forms of one vector, the images of `σ♭ X` and `df` respectively.
  simp only [isHamiltonianVectorField_iff_flat, funext_iff, interior_apply_eq_ofSubsingleton_flat,
    mextDeriv_ofFunction, EmbeddingLike.apply_eq_iff_eq]

/-- The zero vector field is a Hamiltonian vector field of `f` exactly when the differential of
`f` vanishes everywhere. -/
theorem isHamiltonianVectorField_zero_iff :
    σ.IsHamiltonianVectorField f 0 ↔ ∀ x, mvfderiv I f x = 0 := by
  simp only [isHamiltonianVectorField_iff_flat, Pi.zero_apply, map_zero]
  exact forall_congr' fun _ ↦ eq_comm

/-- The zero vector field is a Hamiltonian vector field of every constant function. -/
@[simp]
theorem isHamiltonianVectorField_const (c : ℝ) : σ.IsHamiltonianVectorField (fun _ ↦ c) 0 :=
  isHamiltonianVectorField_zero_iff.2 fun _ ↦ mvfderiv_const c

namespace IsHamiltonianVectorField

/-- **A Hamiltonian is stationary along its Hamiltonian vector field**: `df(X) = σ(X, X) = 0`. -/
theorem mvfderiv_apply_self (hX : σ.IsHamiltonianVectorField f X) (x : M) :
    mvfderiv I f x (X x) = 0 := by
  rw [← hX x, ← SmoothForm.bilinFormAt_apply]
  exact SmoothForm.isAlt_bilinFormAt σ x (X x)

/-- **Conservation of energy.** A Hamiltonian, differentiable along an integral curve of its
Hamiltonian vector field on an interval of times (or any preconnected set of times), is constant
along that curve. -/
theorem apply_eq_of_isMIntegralCurveOn (hX : σ.IsHamiltonianVectorField f X) {γ : ℝ → M}
    {s : Set ℝ} (hs' : IsPreconnected s) (hγ : IsMIntegralCurveOn γ X s)
    (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t)) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f (γ t) = f (γ t₀) :=
  hγ.apply_eq_of_mvfderiv_apply_eq_zero hs' hf (fun u _ ↦ hX.mvfderiv_apply_self (γ u)) ht₀ ht

/-- **Conservation of energy** along a global integral curve: a Hamiltonian, differentiable along
an integral curve of its Hamiltonian vector field, is constant along that curve. -/
theorem apply_eq_of_isMIntegralCurve (hX : σ.IsHamiltonianVectorField f X) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ X) (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t)) (s t : ℝ) :
    f (γ t) = f (γ s) :=
  hX.apply_eq_of_isMIntegralCurveOn isPreconnected_univ (hγ.isMIntegralCurveOn _)
    (fun t _ ↦ hf t) (Set.mem_univ s) (Set.mem_univ t)

/-! ### Linear combinations and products

No nondegeneracy is needed: the defining equation `ι_X σ = df` is linear in `X` and in `df`. -/

variable {Y : (x : M) → TangentSpace I x}

/-- **Hamiltonian vector fields add.** If `X` and `Y` are Hamiltonian vector fields of the
differentiable functions `f` and `g`, then `X + Y` is a Hamiltonian vector field of `f + g`. -/
theorem add (hX : σ.IsHamiltonianVectorField f X) (hY : σ.IsHamiltonianVectorField g Y)
    (hf : MDifferentiable I 𝓘(ℝ) f) (hg : MDifferentiable I 𝓘(ℝ) g) :
    σ.IsHamiltonianVectorField (f + g) (X + Y) := fun x v ↦ by
  rw [Pi.add_apply, SmoothBundleForm.eval₂_add_left, hX, hY, mvfderiv_add (hf x) (hg x), add_apply]

/-- **Hamiltonian vector fields scale.** If `X` is a Hamiltonian vector field of `f`, then `c • X`
is a Hamiltonian vector field of `c • f`. No differentiability is needed. -/
theorem const_smul (hX : σ.IsHamiltonianVectorField f X) (c : ℝ) :
    σ.IsHamiltonianVectorField (c • f) (c • X) := fun x v ↦ by
  rw [Pi.smul_apply, SmoothBundleForm.eval₂_smul_left, hX, mvfderiv_const_smul_field, smul_apply]

/-- **Rescaling the form rescales the Hamiltonian.** If `X` is a Hamiltonian vector field of `f`
for `σ`, then it is a Hamiltonian vector field of `c • f` for `c • σ`. No differentiability is
needed. -/
theorem smul_form (hX : σ.IsHamiltonianVectorField f X) (c : ℝ) :
    (c • σ).IsHamiltonianVectorField (c • f) X := fun x v ↦ by
  rw [SmoothForm.eval₂_smul, hX, mvfderiv_const_smul_field, smul_apply]

/-- If `X` is a Hamiltonian vector field of `f`, then `-X` is a Hamiltonian vector field of `-f`.
No differentiability is needed. -/
theorem neg (hX : σ.IsHamiltonianVectorField f X) : σ.IsHamiltonianVectorField (-f) (-X) :=
  fun x v ↦ by rw [Pi.neg_apply, SmoothBundleForm.eval₂_neg_left, hX, mvfderiv_neg, neg_apply]

/-- If `X` and `Y` are Hamiltonian vector fields of the differentiable functions `f` and `g`, then
`X - Y` is a Hamiltonian vector field of `f - g`. -/
theorem sub (hX : σ.IsHamiltonianVectorField f X) (hY : σ.IsHamiltonianVectorField g Y)
    (hf : MDifferentiable I 𝓘(ℝ) f) (hg : MDifferentiable I 𝓘(ℝ) g) :
    σ.IsHamiltonianVectorField (f - g) (X - Y) := fun x v ↦ by
  rw [Pi.sub_apply, SmoothBundleForm.eval₂_sub_left, hX, hY, mvfderiv_sub (hf x) (hg x), sub_apply]

/-- **The Leibniz rule for Hamiltonian vector fields.** If `X` and `Y` are Hamiltonian vector
fields of the differentiable functions `f` and `g`, then `f • Y + g • X` is a Hamiltonian vector
field of the product `f * g`. -/
theorem mul (hX : σ.IsHamiltonianVectorField f X) (hY : σ.IsHamiltonianVectorField g Y)
    (hf : MDifferentiable I 𝓘(ℝ) f) (hg : MDifferentiable I 𝓘(ℝ) g) :
    σ.IsHamiltonianVectorField (f * g) (f • Y + g • X) := fun x v ↦ by
  rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply', SmoothBundleForm.eval₂_add_left,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_left, hX, hY,
    mvfderiv_mul (hf x) (hg x), add_apply, smul_apply, smul_apply]

/-! ### Uniqueness and zeros for a nondegenerate form

Fiberwise nondegeneracy says that every flat map `σ♭_x` is injective. In infinite dimension it need
not be surjective, so a function need not have a Hamiltonian vector field, but it has at most one,
and the zeros of that field are located by the differential alone. -/

/-- **Uniqueness of Hamiltonian vector fields.** For a fiberwise nondegenerate form, a function has
at most one Hamiltonian vector field. No finite-dimensionality is needed. -/
theorem unique (hσ : σ.IsNondegenerate) (hX : σ.IsHamiltonianVectorField f X)
    (hY : σ.IsHamiltonianVectorField f Y) : X = Y :=
  hσ.interior_injective <| (isHamiltonianVectorField_iff_interior_eq.1 hX).trans
    (isHamiltonianVectorField_iff_interior_eq.1 hY).symm

/-- **The zeros of a Hamiltonian vector field are the critical points of the Hamiltonian.** For a
fiberwise nondegenerate form, a Hamiltonian vector field `X` of `f` vanishes at `x` exactly when
`df_x = 0`. No finite-dimensionality is needed. -/
theorem apply_eq_zero_iff (hσ : σ.IsNondegenerate) (hX : σ.IsHamiltonianVectorField f X)
    {x : M} : X x = 0 ↔ mvfderiv I f x = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_,
    fun h ↦ isNondegenerate_iff_separatingLeft.1 hσ x _ fun w ↦ ?_⟩
  · rw [zero_apply, ← hX x v, h, SmoothBundleForm.eval₂_zero_left]
  · rw [hX, h, zero_apply]

end IsHamiltonianVectorField

/-- The **Hamiltonian vector field** `X_f = (σ♭)⁻¹ df` of a function `f`. It satisfies
`ι_{X_f} σ = df` when every flat map of `σ` is invertible
(`TauCeti.SmoothTwoForm.isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible`), as for
a nondegenerate form on a finite-dimensional manifold; the inverse is
`ContinuousLinearMap.inverse`, so the field vanishes at points where the flat map is not
invertible. -/
def hamiltonianVectorField (σ : SmoothTwoForm I M) (f : M → ℝ) (x : M) : TangentSpace I x :=
  (σ.flat x).inverse (mvfderiv I f x)

/-- The Hamiltonian vector field unfolds as the inverse flat map applied to `df`. -/
theorem hamiltonianVectorField_def (σ : SmoothTwoForm I M) (f : M → ℝ) (x : M) :
    σ.hamiltonianVectorField f x = (σ.flat x).inverse (mvfderiv I f x) := (rfl)

/-- **The Hamiltonian vector field is local**: at `x` it depends only on the germ of the
Hamiltonian at `x`. -/
theorem _root_.Filter.EventuallyEq.hamiltonianVectorField_eq (σ : SmoothTwoForm I M) {x : M}
    (hfg : f =ᶠ[𝓝 x] g) : σ.hamiltonianVectorField f x = σ.hamiltonianVectorField g x := by
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, hfg.mvfderiv_eq]

/-- The Hamiltonian vector field at `x` depends only on the differential of the Hamiltonian at
`x`. -/
theorem hamiltonianVectorField_eq_of_mvfderiv_eq {x : M} (h : mvfderiv I f x = mvfderiv I g x) :
    σ.hamiltonianVectorField f x = σ.hamiltonianVectorField g x := by
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, h]

/-- At a point where the flat map of `σ` is invertible, the Hamiltonian vector field of `f` is the
unique vector whose contraction with `σ` is `df`. -/
theorem hamiltonianVectorField_eq_iff_of_isInvertible_flat {x : M}
    (hx : (σ.flat x).IsInvertible) {v : TangentSpace I x} :
    σ.hamiltonianVectorField f x = v ↔ ∀ w, SmoothBundleForm.eval₂ σ x v w = mvfderiv I f x w := by
  rw [hamiltonianVectorField_def, hx.inverse_apply_eq, ContinuousLinearMap.ext_iff]
  exact forall_congr' fun w ↦ by rw [flat_apply, eq_comm]

/-- The Hamiltonian vector field of a constant function vanishes. -/
@[simp]
theorem hamiltonianVectorField_const (σ : SmoothTwoForm I M) (c : ℝ) :
    σ.hamiltonianVectorField (fun _ ↦ c) = 0 := by
  funext x
  simp [hamiltonianVectorField_def, mvfderiv_const]

/-- Adding a constant to a Hamiltonian does not change its Hamiltonian vector field. No
differentiability is needed: `f` and `f + c` are differentiable at the same points. -/
@[simp]
theorem hamiltonianVectorField_add_const (σ : SmoothTwoForm I M) (f : M → ℝ) (c : ℝ) :
    σ.hamiltonianVectorField (fun x ↦ f x + c) = σ.hamiltonianVectorField f := by
  funext x
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, mvfderiv_add_const]

/-- The Hamiltonian vector field vanishes at every point near which the Hamiltonian is constant,
for instance outside the topological support of the Hamiltonian. -/
theorem hamiltonianVectorField_eq_zero_of_eventuallyEq {x : M} {c : ℝ}
    (h : f =ᶠ[nhds x] fun _ ↦ c) : σ.hamiltonianVectorField f x = 0 := by
  rw [hamiltonianVectorField_def, h.mvfderiv_eq]
  simp [mvfderiv_const]

/-- The Hamiltonian vector field `X_{K z}` of a family `K` of Hamiltonians vanishes at every point
`(z, x)` off the topological support of the family. -/
theorem hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry (σ : SmoothTwoForm I M)
    {P : Type*} [TopologicalSpace P] {K : P → M → ℝ} {z : P} {x : M}
    (h : (z, x) ∉ tsupport (Function.uncurry K)) : σ.hamiltonianVectorField (K z) x = 0 :=
  hamiltonianVectorField_eq_zero_of_eventuallyEq (c := 0) <|
    (Continuous.prodMk_right z).continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h)

/-- The Hamiltonian vector field vanishes at every point where the Hamiltonian is not
differentiable, by the convention `mfderiv = 0` there. -/
theorem hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt {x : M}
    (h : ¬MDifferentiableAt I 𝓘(ℝ) f x) : σ.hamiltonianVectorField f x = 0 := by
  simp [hamiltonianVectorField_def, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h]

/-- The Hamiltonian vector field vanishes at every point where the flat map of `σ` is not
invertible, by the convention that `ContinuousLinearMap.inverse` is `0` there. -/
theorem hamiltonianVectorField_eq_zero_of_not_isInvertible_flat {x : M}
    (hx : ¬(σ.flat x).IsInvertible) (f : M → ℝ) : σ.hamiltonianVectorField f x = 0 := by
  rw [hamiltonianVectorField_def, ContinuousLinearMap.inverse_of_not_isInvertible hx, zero_apply]

/-- The Hamiltonian vector field is additive on differentiable functions. -/
theorem hamiltonianVectorField_add {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) : σ.hamiltonianVectorField (f + g) x =
      σ.hamiltonianVectorField f x + σ.hamiltonianVectorField g x := by
  simp [hamiltonianVectorField_def, mvfderiv_add hf hg]

/-- **The Leibniz rule for Hamiltonian vector fields**: `X_{fg} = f X_g + g X_f` at points where
`f` and `g` are differentiable. -/
theorem hamiltonianVectorField_mul {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.hamiltonianVectorField (f * g) x =
      f x • σ.hamiltonianVectorField g x + g x • σ.hamiltonianVectorField f x := by
  simp [hamiltonianVectorField_def, mvfderiv_mul hf hg]

/-- The Hamiltonian vector field of `-f` is the opposite of that of `f`. -/
@[simp]
theorem hamiltonianVectorField_neg (x : M) :
    σ.hamiltonianVectorField (-f) x = -σ.hamiltonianVectorField f x := by
  simp [hamiltonianVectorField_def, mvfderiv_neg]

/-- The Hamiltonian vector field commutes with multiplication by a real constant. -/
@[simp]
theorem hamiltonianVectorField_const_smul (c : ℝ) (x : M) :
    σ.hamiltonianVectorField (c • f) x = c • σ.hamiltonianVectorField f x := by
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, mvfderiv_const_smul_field, map_smul]

/-- A bound on the image of a Hamiltonian vector field under the differential of a map `e` into a
normed space persists when the Hamiltonian is multiplied by a constant of absolute value at most
one. -/
theorem norm_mvfderiv_hamiltonianVectorField_const_mul_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : M → F} {t B : ℝ} (ht : |t| ≤ 1) {x : M}
    (h : ‖mvfderiv I e x (σ.hamiltonianVectorField f x)‖ ≤ B) :
    ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦ t * f y) x)‖ ≤ B := by
  have hX : σ.hamiltonianVectorField (fun y ↦ t * f y) x = t • σ.hamiltonianVectorField f x :=
    σ.hamiltonianVectorField_const_smul (f := f) t x
  rw [hX, map_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans h

/-- Adding a real multiple of a differentiable Hamiltonian changes its vector field affinely. -/
theorem hamiltonianVectorField_add_smul {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (r : ℝ) :
    σ.hamiltonianVectorField (f + r • g) x =
      σ.hamiltonianVectorField f x + r • σ.hamiltonianVectorField g x := by
  rw [hamiltonianVectorField_add hf (hg.const_smul r), hamiltonianVectorField_const_smul]

/-- The Hamiltonian vector field is subtractive on differentiable functions. -/
theorem hamiltonianVectorField_sub {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    σ.hamiltonianVectorField (f - g) x =
      σ.hamiltonianVectorField f x - σ.hamiltonianVectorField g x := by
  simp [hamiltonianVectorField_def, mvfderiv_sub hf hg]

/-- The Hamiltonian vector field of a finite sum of functions differentiable at `x` is the sum of
their Hamiltonian vector fields at `x`. -/
theorem hamiltonianVectorField_fun_sum {ι : Type*} {s : Finset ι} {F : ι → M → ℝ} {x : M}
    (hF : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (F i) x) :
    σ.hamiltonianVectorField (fun y ↦ ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, σ.hamiltonianVectorField (F i) x := by
  simp only [hamiltonianVectorField_def, mvfderiv_fun_sum hF, map_sum]

/-- The Hamiltonian vector field of a dot product `v ⬝ᵥ F = ∑ i, vᵢ Fᵢ` with constant
coefficients is the combination `∑ i, vᵢ X_{Fᵢ}` of the Hamiltonian vector fields of the
components. -/
theorem hamiltonianVectorField_dotProduct {ι : Type*} [Fintype ι] {F : M → ι → ℝ} {x : M}
    (hF : ∀ i, MDifferentiableAt I 𝓘(ℝ) (F · i) x) (v : ι → ℝ) :
    σ.hamiltonianVectorField (fun y ↦ v ⬝ᵥ F y) x =
      ∑ i, v i • σ.hamiltonianVectorField (F · i) x := by
  rw [show (fun y ↦ v ⬝ᵥ F y) = fun y ↦ ∑ i, v i * F y i from funext fun y ↦ by rw [dotProduct],
    hamiltonianVectorField_fun_sum (F := fun i y ↦ v i * F y i) fun i _ ↦ (hF i).const_smul (v i)]
  exact Finset.sum_congr rfl fun i _ ↦ hamiltonianVectorField_const_smul (v i) _

/-- At fixed `x`, the derivative in the real coefficient of `f + t • g`, read in the model
space of the tangent fiber, is the Hamiltonian vector of `g` at `x`. -/
theorem hasDerivAt_hamiltonianVectorField_add_smul {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) (r : ℝ) :
    HasDerivAt (fun t : ℝ => (σ.hamiltonianVectorField (f + t • g) x : E))
      (σ.hamiltonianVectorField g x : E) r := by
  -- Work in the model explicitly: instance search does not put a norm on the fiber synonym.
  let w : E := σ.hamiltonianVectorField f x
  let v : E := σ.hamiltonianVectorField g x
  have hd : HasDerivAt (fun t : ℝ => w + t • v) v r := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id r).smul_const v).const_add w
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (hamiltonianVectorField_add_smul hf hg))

/-- **The chain rule for Hamiltonian vector fields.** Post-composing the Hamiltonian with a real
function `φ` differentiable at `f x` rescales the Hamiltonian vector field at `x` by `φ'(f x)`:
`X_{φ ∘ f}(x) = φ'(f x) X_f(x)`. -/
theorem hamiltonianVectorField_comp {φ : ℝ → ℝ} {x : M} (hφ : DifferentiableAt ℝ φ (f x))
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    σ.hamiltonianVectorField (φ ∘ f) x = deriv φ (f x) • σ.hamiltonianVectorField f x := by
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, mvfderiv_scalar_comp hf hφ, map_smul]

/-- **The Hamiltonian vector field of a pulled-back function only depends on the differential
downstairs.** If `p` is differentiable at `x`, and `g` and `g'` are differentiable at `p x` with
the same differential there, then `X_{g ∘ p}` and `X_{g' ∘ p}` agree at `x`. -/
theorem hamiltonianVectorField_comp_eq_of_mvfderiv_eq {F H' B : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace B]
    [ChartedSpace H' B] {p : M → B} {g g' : B → ℝ} {x : M} (hp : MDifferentiableAt I J p x)
    (hg : MDifferentiableAt J 𝓘(ℝ) g (p x)) (hg' : MDifferentiableAt J 𝓘(ℝ) g' (p x))
    (hgg' : mvfderiv J g (p x) = mvfderiv J g' (p x)) :
    σ.hamiltonianVectorField (g ∘ p) x = σ.hamiltonianVectorField (g' ∘ p) x :=
  hamiltonianVectorField_eq_of_mvfderiv_eq <| by
    rw [mvfderiv_comp x hg hp, mvfderiv_comp x hg' hp, hgg']

/-! ### Forms with invertible flat maps

The flat map `σ♭_x` is invertible at every point for a nondegenerate form on a
finite-dimensional manifold (`TauCeti.SmoothTwoForm.IsNondegenerate.isInvertible_flat`) and for a
strongly nondegenerate form on a Banach manifold, one whose flat maps are all onto the continuous
dual (`TauCeti.SmoothTwoForm.isInvertible_flat_iff_surjective`). At such points `X_f` is the
contraction inverse of `df`. -/

section IsInvertible

variable {x : M}

/-- At a point where the flat map is invertible, the flat of the Hamiltonian vector field is the
differential of the Hamiltonian: `σ_x(X_f x, ·) = df_x`. -/
@[simp]
theorem flat_hamiltonianVectorField_of_isInvertible (hx : (σ.flat x).IsInvertible) (f : M → ℝ) :
    σ.flat x (σ.hamiltonianVectorField f x) = mvfderiv I f x := hx.self_apply_inverse _

/-- At a point where the flat map is invertible, contraction with the Hamiltonian vector field is
the differential of the Hamiltonian: `σ_x(X_f x, v) = df_x(v)`. -/
theorem eval₂_hamiltonianVectorField_of_isInvertible (hx : (σ.flat x).IsInvertible) (f : M → ℝ)
    (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (σ.hamiltonianVectorField f x) v = mvfderiv I f x v := by
  rw [← flat_apply, flat_hamiltonianVectorField_of_isInvertible hx]

/-- The simp normal form of `eval₂_hamiltonianVectorField_of_isInvertible`, with `eval₂` unfolded:
`σ_x(X_f, v) = df_x(v)` at a point where the flat map is invertible. -/
@[simp]
theorem apply_hamiltonianVectorField_of_isInvertible (hx : (σ.flat x).IsInvertible) (f : M → ℝ)
    (v : TangentSpace I x) : σ.val x ![σ.hamiltonianVectorField f x, v] = mvfderiv I f x v := by
  rw [← SmoothBundleForm.eval₂_apply, eval₂_hamiltonianVectorField_of_isInvertible hx]

/-- **The zeros of a Hamiltonian vector field are the critical points of the Hamiltonian**, at a
point where the flat map is invertible: `X_f(x) = 0` exactly when `df_x = 0`. -/
theorem hamiltonianVectorField_eq_zero_iff_of_isInvertible (hx : (σ.flat x).IsInvertible) :
    σ.hamiltonianVectorField f x = 0 ↔ mvfderiv I f x = 0 := by
  rw [← flat_hamiltonianVectorField_of_isInvertible hx f]
  exact (map_eq_zero_iff _ hx.injective).symm

/-- **Joint regularity of Hamiltonian vector fields of a family at a point.** On a Banach
manifold, if `H : N → M → ℝ` is a family of Hamiltonians which is jointly `C^(n+1)` at
`q ∈ N × M` and the flat map of `σ` at `q.2` is invertible, the Hamiltonian vector fields
`(p, x) ↦ X_{H p}(x)` are jointly `C^n` at `q`, for `n ≤ ∞`. This applies to families which are
only regular over an open set of parameters, such as Hamiltonian perturbations on a punctured
domain. -/
theorem contMDiffAt_hamiltonianVectorField_uncurry_of_isInvertible [CompleteSpace E]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {H : N → M → ℝ} {q : N × M} (hq : (σ.flat q.2).IsInvertible)
    (hH : ContMDiffAt (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry H) q) :
    ContMDiffAt (J.prod I) I.tangent n
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)) q :=
  (((contMDiffAt_inverse_flat hq).of_le hn).comp q contMDiffAt_snd).clm_bundle_apply
    hH.contMDiffAt_totalSpaceMk_mvfderiv_uncurry

/-- **Regularity of Hamiltonian vector fields at a point.** On a Banach manifold, if the flat map
of `σ` at `x` is invertible and `f` is `C^(n+1)` at `x`, the Hamiltonian vector field of `f` is
`C^n` at `x`, for `n ≤ ∞`. This applies to functions which are only regular on part of the
manifold, such as the radial coordinate of a Liouville completion. -/
theorem contMDiffAt_hamiltonianVectorField_of_isInvertible [CompleteSpace E] {n : WithTop ℕ∞}
    (hn : n ≤ ∞) (hx : (σ.flat x).IsInvertible) (hf : ContMDiffAt I 𝓘(ℝ) (n + 1) f x) :
    ContMDiffAt I I.tangent n (T% (σ.hamiltonianVectorField f)) x :=
  (((contMDiffAt_inverse_flat hx).of_le hn).clm_bundle_apply
    hf.contMDiffAt_totalSpaceMk_mvfderiv).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp only [hamiltonianVectorField_def])

/-- On a Banach manifold, if the flat map of `σ` at `x` is invertible, the Hamiltonian vector field
of a function `C²` at `x` is differentiable at `x`. -/
theorem mdifferentiableAt_hamiltonianVectorField_of_isInvertible [CompleteSpace E]
    (hx : (σ.flat x).IsInvertible) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    MDifferentiableAt I I.tangent (fun y ↦ (σ.hamiltonianVectorField f y : TangentBundle I M)) x :=
  (contMDiffAt_hamiltonianVectorField_of_isInvertible (n := 1) (by simp) hx
    (by norm_num [hf])).mdifferentiableAt one_ne_zero

variable (hσ : ∀ x, (σ.flat x).IsInvertible)
include hσ

/-- If every flat map of `σ` is invertible, the Hamiltonian vector field of any function `f` is a
Hamiltonian vector field of `f`: `ι_{X_f} σ = df`. -/
theorem isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible (f : M → ℝ) :
    σ.IsHamiltonianVectorField f (σ.hamiltonianVectorField f) :=
  isHamiltonianVectorField_iff.2 fun x ↦ eval₂_hamiltonianVectorField_of_isInvertible (hσ x) f

/-- **Existence and uniqueness of Hamiltonian vector fields.** If every flat map of `σ` is
invertible, `X_f` is the only Hamiltonian vector field of `f`. -/
theorem isHamiltonianVectorField_iff_eq_of_isInvertible :
    σ.IsHamiltonianVectorField f X ↔ X = σ.hamiltonianVectorField f := by
  refine ⟨fun hX ↦ funext fun x ↦ (hσ x).injective ?_, fun hX ↦
    hX ▸ isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible hσ f⟩
  rw [flat_hamiltonianVectorField_of_isInvertible (hσ x), isHamiltonianVectorField_iff_flat.1 hX x]

/-- **Regularity of Hamiltonian vector fields.** On a Banach manifold, if every flat map of `σ` is
invertible, the Hamiltonian vector field of a `C^(n+1)` function is a `C^n` vector field, for
`n ≤ ∞`. In particular every smooth function has a smooth Hamiltonian vector field. -/
theorem contMDiff_hamiltonianVectorField_of_isInvertible [CompleteSpace E] {n : WithTop ℕ∞}
    (hn : n ≤ ∞) (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I I.tangent n (T% (σ.hamiltonianVectorField f)) :=
  contMDiff_inverse_flat_apply hσ hn hf.contMDiff_totalSpaceMk_mvfderiv

/-- **Joint regularity of Hamiltonian vector fields of a family.** On a Banach manifold, if every
flat map of `σ` is invertible, and `H : N → M → ℝ` is a family of Hamiltonians which is jointly
`C^(n+1)` on `N × M`, the Hamiltonian vector fields `(p, x) ↦ X_{H p}(x)` are jointly `C^n`, for
`n ≤ ∞`. For `N = ℝ` this is the regularity of the vector field of a time-dependent Hamiltonian,
which is what is needed to integrate it to a time-dependent Hamiltonian flow. -/
theorem contMDiff_hamiltonianVectorField_uncurry_of_isInvertible [CompleteSpace E]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {n : WithTop ℕ∞} (hn : n ≤ ∞) {H : N → M → ℝ}
    (hH : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry H)) :
    ContMDiff (J.prod I) I.tangent n
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)) :=
  fun q ↦ contMDiffAt_hamiltonianVectorField_uncurry_of_isInvertible hn (hσ q.2) (hH q)

/-- On a Banach manifold, if every flat map of `σ` is invertible, the Hamiltonian vector field of a
`C²` function is differentiable. -/
theorem mdifferentiable_hamiltonianVectorField_of_isInvertible [CompleteSpace E]
    (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    MDifferentiable I I.tangent (fun y ↦ (σ.hamiltonianVectorField f y : TangentBundle I M)) :=
  fun x ↦ mdifferentiableAt_hamiltonianVectorField_of_isInvertible (hσ x) hf.contMDiffAt

end IsInvertible

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] (h : σ.IsNondegenerate)
include h

/-- The flat of the Hamiltonian vector field is the differential of the Hamiltonian. -/
@[simp]
theorem flat_hamiltonianVectorField (f : M → ℝ) (x : M) :
    σ.flat x (σ.hamiltonianVectorField f x) = mvfderiv I f x :=
  flat_hamiltonianVectorField_of_isInvertible (h.isInvertible_flat x) f

/-- **The zeros of a Hamiltonian vector field are the critical points of the Hamiltonian**:
`X_f(x) = 0` exactly when `df_x = 0`. -/
theorem hamiltonianVectorField_eq_zero_iff {x : M} :
    σ.hamiltonianVectorField f x = 0 ↔ mvfderiv I f x = 0 :=
  hamiltonianVectorField_eq_zero_iff_of_isInvertible (h.isInvertible_flat x)

/-- **Contraction with the Hamiltonian vector field** is the differential of the Hamiltonian,
`σ(X_f, v) = df(v)`. -/
theorem eval₂_hamiltonianVectorField (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (σ.hamiltonianVectorField f x) v = mvfderiv I f x v :=
  eval₂_hamiltonianVectorField_of_isInvertible (h.isInvertible_flat x) f v

/-- The simp normal form of `eval₂_hamiltonianVectorField`, with `eval₂` unfolded:
`σ_x(X_f, v) = df_x(v)`. -/
@[simp]
theorem apply_hamiltonianVectorField (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    σ.val x ![σ.hamiltonianVectorField f x, v] = mvfderiv I f x v :=
  apply_hamiltonianVectorField_of_isInvertible (h.isInvertible_flat x) f v

/-- **The energy form of a Hamiltonian vector field.** If `C ≥ 0` and `df(v)² ≤ C σ(v, j v)` for
every tangent vector `v` at `x`, where `j` is an almost complex structure on the tangent space at
`x`, then the energy form `σ(X_f, j X_f)` of the Hamiltonian vector field of `f` at `x` is at most
`C`. -/
theorem symplecticFormAt_hamiltonianVectorField_le {x : M}
    {j : AlmostComplexStructure (TangentSpace I x)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ v : TangentSpace I x, mvfderiv I f x v ^ 2 ≤ C * h.symplecticFormAt x v (j v)) :
    h.symplecticFormAt x (σ.hamiltonianVectorField f x) (j (σ.hamiltonianVectorField f x)) ≤
      C := by
  set X := σ.hamiltonianVectorField f x
  set q := h.symplecticFormAt x X (j X)
  have h1 : mvfderiv I f x (j X) = q := by
    rw [← h.eval₂_hamiltonianVectorField, ← h.symplecticFormAt_apply]
  have h2 : h.symplecticFormAt x (j X) (j (j X)) = q := by
    rw [AlmostComplexStructure.apply_apply]
    exact (map_neg _ _).trans ((h.symplecticFormAt x).neg_eq (j X) X)
  have h3 := hf (j X)
  rw [h1, h2] at h3
  by_contra! hlt
  nlinarith

/-- **A primitive on a Hamiltonian vector field.** If the one-form `α` is the contraction `ι_z σ`
at `x` with a tangent vector `z`, then `α(X_K) = σ(z, X_K) = -dK(z)` at `x`. -/
theorem apply_hamiltonianVectorField_of_interior_eq {α : SmoothForm I M ℝ 1} {x : M}
    {z : TangentSpace I x} (hzα : ∀ v, σ.val x ![z, v] = α.val x ![v]) (K : M → ℝ) :
    α.val x ![σ.hamiltonianVectorField K x] = -mvfderiv I K x z := by
  rw [← hzα, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
    h.eval₂_hamiltonianVectorField]

/-- The Hamiltonian vector field of `f` is a Hamiltonian vector field of `f`. -/
theorem isHamiltonianVectorField_hamiltonianVectorField (f : M → ℝ) :
    σ.IsHamiltonianVectorField f (σ.hamiltonianVectorField f) :=
  isHamiltonianVectorField_hamiltonianVectorField_of_isInvertible h.isInvertible_flat f

/-- **Existence and uniqueness of Hamiltonian vector fields.** For a nondegenerate two-form on a
finite-dimensional manifold, `X_f` is the only Hamiltonian vector field of `f`. -/
theorem isHamiltonianVectorField_iff_eq :
    σ.IsHamiltonianVectorField f X ↔ X = σ.hamiltonianVectorField f :=
  isHamiltonianVectorField_iff_eq_of_isInvertible h.isInvertible_flat

/-- **Regularity of Hamiltonian vector fields.** For a nondegenerate two-form on a
finite-dimensional manifold, the Hamiltonian vector field of a `C^(n+1)` function is a `C^n`
vector field, for `n ≤ ∞`. -/
theorem contMDiff_hamiltonianVectorField {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I I.tangent n (T% (σ.hamiltonianVectorField f)) :=
  contMDiff_hamiltonianVectorField_of_isInvertible h.isInvertible_flat hn hf

/-- **Joint regularity of Hamiltonian vector fields of a family at a point.** For a nondegenerate
two-form on a finite-dimensional manifold and a family of Hamiltonians `H : N → M → ℝ` which is
jointly `C^(n+1)` at `q ∈ N × M`, the Hamiltonian vector fields `(p, x) ↦ X_{H p}(x)` are jointly
`C^n` at `q`, for `n ≤ ∞`. This applies to families which are only regular over an open set of
parameters, such as Hamiltonian perturbations on a punctured domain. -/
theorem contMDiffAt_hamiltonianVectorField_uncurry {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {n : WithTop ℕ∞} (hn : n ≤ ∞) {H : N → M → ℝ}
    {q : N × M} (hH : ContMDiffAt (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry H) q) :
    ContMDiffAt (J.prod I) I.tangent n
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)) q :=
  contMDiffAt_hamiltonianVectorField_uncurry_of_isInvertible hn (h.isInvertible_flat q.2) hH

/-- **Joint regularity of Hamiltonian vector fields of a family.** For a nondegenerate two-form on a
finite-dimensional manifold and a family of Hamiltonians `H : N → M → ℝ` which is jointly
`C^(n+1)` on `N × M`, the Hamiltonian vector fields `(p, x) ↦ X_{H p}(x)` are jointly `C^n`, for
`n ≤ ∞`. For `N = ℝ` this is the regularity of the vector field of a time-dependent Hamiltonian,
which is what is needed to integrate it to a time-dependent Hamiltonian flow. -/
theorem contMDiff_hamiltonianVectorField_uncurry {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {n : WithTop ℕ∞} (hn : n ≤ ∞) {H : N → M → ℝ}
    (hH : ContMDiff (J.prod I) 𝓘(ℝ) (n + 1) (Function.uncurry H)) :
    ContMDiff (J.prod I) I.tangent n
      (fun q : N × M ↦ (⟨q.2, σ.hamiltonianVectorField (H q.1) q.2⟩ : TangentBundle I M)) :=
  contMDiff_hamiltonianVectorField_uncurry_of_isInvertible h.isInvertible_flat hn hH

/-- The pushforward `(t, p) ↦ d e_p (X_{H_t}(p))` of the Hamiltonian vector field of a `C¹`
time-dependent Hamiltonian by a `C¹` map `e` into a normed space is continuous. -/
theorem continuous_mvfderiv_hamiltonianVectorField {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : M → F} {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry H)) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    Continuous fun q : ℝ × M ↦ mvfderiv I e q.2 (σ.hamiltonianVectorField (H q.1) q.2) :=
  (he.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp
    (h.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) (by simpa using hH)).continuous

/-- Let `f : N → M → ℝ` be a family of Hamiltonians which is jointly `C¹` at every point of `K × Q`,
for compact sets `K` of parameters and `Q ⊆ M`. Then the pushforwards `d e (X_{f r})` by a `C¹` map
`e` into a normed space are bounded, uniformly in `r ∈ K` and in the point of `Q`. -/
theorem exists_forall_mem_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F} {f : N → M → ℝ} {K : Set N}
    {Q : Set M} (hK : IsCompact K) (hQ : IsCompact Q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (hf : ∀ r ∈ K, ∀ x ∈ Q, ContMDiffAt (J.prod I) 𝓘(ℝ) 1 (Function.uncurry f) (r, x)) :
    ∃ L, ∀ r ∈ K, ∀ x ∈ Q, ‖mvfderiv I e x (σ.hamiltonianVectorField (f r) x)‖ ≤ L := by
  have hcont : ContinuousOn (fun q : N × M ↦ mvfderiv I e q.2
      (σ.hamiltonianVectorField (f q.1) q.2)) (K ×ˢ Q) := fun q hq ↦
    ((he.contMDiff_mvfderiv_apply (m := 0) (by simp)).contMDiffAt.comp q
      (h.contMDiffAt_hamiltonianVectorField_uncurry (n := 0) (by simp)
        (by simpa using hf q.1 hq.1 q.2 hq.2))).continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := (hK.prod hQ).exists_bound_of_continuousOn hcont
  exact ⟨L, fun r hr x hx ↦ hL (r, x) ⟨hr, hx⟩⟩

/-- On a compact manifold, let `f : N → M → ℝ` be a family of Hamiltonians which is jointly `C¹` at
every point of `K × M`, for a compact set `K` of parameters. Then the pushforwards `d e (X_{f r})`
by a `C¹` map `e` into a normed space are bounded, uniformly in `r ∈ K` and in the point of `M`. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact [CompactSpace M]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F} {f : N → M → ℝ} {K : Set N}
    (hK : IsCompact K) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (hf : ∀ r ∈ K, ∀ x, ContMDiffAt (J.prod I) 𝓘(ℝ) 1 (Function.uncurry f) (r, x)) :
    ∃ L, ∀ r ∈ K, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (f r) x)‖ ≤ L := by
  simpa using h.exists_forall_mem_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hK
    isCompact_univ he fun r hr x _ ↦ hf r hr x

/-- On a compact manifold, the pushforwards `d e (X_{H_t})` of the Hamiltonian vector fields of a
`C¹` Hamiltonian `H`, `1`-periodic in time, by a `C¹` map `e` into a normed space are uniformly
bounded. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_le [CompactSpace M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F} {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry H)) (hHper : Function.Periodic H 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ B, ∀ t x, ‖mvfderiv I e x (σ.hamiltonianVectorField (H t) x)‖ ≤ B := by
  obtain ⟨B, hB⟩ := h.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) he fun _ _ _ ↦ hH.contMDiffAt
  refine ⟨B, fun t x ↦ ?_⟩
  obtain ⟨t', ht', hHt⟩ := hHper.exists_mem_Ico₀ one_pos t
  rw [hHt]
  exact hB t' (Set.Ico_subset_Icc_self ht') x

/-- The Hamiltonian vector field of a `C²` function is differentiable. -/
theorem mdifferentiable_hamiltonianVectorField (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    MDifferentiable I I.tangent (fun y ↦ (σ.hamiltonianVectorField f y : TangentBundle I M)) :=
  mdifferentiable_hamiltonianVectorField_of_isInvertible h.isInvertible_flat hf

/-- **Uniqueness of Hamiltonian orbits.** Two integral curves of the Hamiltonian vector field `X_f`
which agree at one time agree everywhere, as soon as `f` is `C²` at every point of the first. The
function `f` need not be regular elsewhere: `X_f` is `C¹` along that curve, which is all that
uniqueness of integral curves uses. This applies to functions which are only regular on part of the
manifold, such as the radial coordinate of a Liouville completion. -/
theorem eq_of_isMIntegralCurve_hamiltonianVectorField [T2Space M] {γ δ : ℝ → M} {t₀ : ℝ}
    (hf : ∀ t, ContMDiffAt I 𝓘(ℝ) 2 f (γ t))
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField f))
    (hδ : IsMIntegralCurve δ (σ.hamiltonianVectorField f)) (h₀ : γ t₀ = δ t₀) : γ = δ :=
  funext fun t ↦ ((isMIntegralCurve_iff_isMIntegralCurveOn.1 hγ).eqOn_of_isPreconnected
    (isMIntegralCurve_iff_isMIntegralCurveOn.1 hδ) isPreconnected_univ (Set.mem_univ t₀)
    (fun s _ ↦ contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp)
      (h.isInvertible_flat _) (by simpa [one_add_one_eq_two] using hf s)) h₀) (Set.mem_univ t)

/-- **Hamiltonian vector fields of a rescaled form.** For a nondegenerate form `σ` and `c ≠ 0`,
`X^{cσ}_f = c⁻¹ X^σ_f`. -/
theorem hamiltonianVectorField_smul {c : ℝ} (hc : c ≠ 0) (f : M → ℝ) :
    (c • σ).hamiltonianVectorField f = c⁻¹ • σ.hamiltonianVectorField f := by
  refine ((h.smul c hc).isHamiltonianVectorField_iff_eq.1 (isHamiltonianVectorField_iff.2
    fun x v ↦ ?_)).symm
  rw [SmoothForm.eval₂_smul, Pi.smul_apply, SmoothBundleForm.eval₂_smul_left,
    h.eval₂_hamiltonianVectorField, smul_inv_smul₀ hc]

/-- Rescaling the form and the Hamiltonian by the same `c ≠ 0` leaves the Hamiltonian vector
field unchanged: `X^{cσ}_{cf} = X^σ_f`. -/
theorem hamiltonianVectorField_smul_smul {c : ℝ} (hc : c ≠ 0) (f : M → ℝ) :
    (c • σ).hamiltonianVectorField (c • f) = σ.hamiltonianVectorField f := by
  funext x
  rw [hamiltonianVectorField_const_smul, h.hamiltonianVectorField_smul hc, Pi.smul_apply,
    smul_inv_smul₀ hc]

end IsNondegenerate

/-- **Orbits of a Hamiltonian enlarged along the levels of `F`.** Let `G` be supported in
`{F < s}`, let `f` be constant on `(-∞, s]`, and let `γ` be an integral curve of the Hamiltonian
vector field of `G + f ∘ F`. Either `γ` stays in `{F < s}` and is an integral curve of `X_G`, or it
lies in a level `F⁻¹(c)` with `c ≥ s`, along which `X_G` vanishes, and is an integral curve of
`f'(c) X_F`. -/
theorem IsNondegenerate.isMIntegralCurve_or_exists_of_isMIntegralCurve_add_comp
    [FiniteDimensional ℝ E]
    (hσ : σ.IsNondegenerate) {F G : M → ℝ} {f : ℝ → ℝ} (hG : MDifferentiable I 𝓘(ℝ) G)
    (hF : MDifferentiable I 𝓘(ℝ) F) (hf : Differentiable ℝ f) {s : ℝ}
    (hGs : tsupport G ⊆ {x | F x < s}) (hfs : ∀ r ≤ s, f r = f s) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (G + f ∘ F))) :
    ((∀ t, F (γ t) < s) ∧ IsMIntegralCurve γ (σ.hamiltonianVectorField G)) ∨
      ∃ c, s ≤ c ∧ (∀ t, F (γ t) = c) ∧ (∀ t, σ.hamiltonianVectorField G (γ t) = 0) ∧
        IsMIntegralCurve γ (deriv f c • σ.hamiltonianVectorField F) := by
  have hXH (x : M) : σ.hamiltonianVectorField (G + f ∘ F) x =
      σ.hamiltonianVectorField G x + deriv f (F x) • σ.hamiltonianVectorField F x := by
    rw [hamiltonianVectorField_add (hG x) ((hf _).comp_mdifferentiableAt (hF x)),
      hamiltonianVectorField_comp (hf _) (hF x)]
  -- `X_G` vanishes off the support of `G`, and `X_{f ∘ F}` vanishes on `{F < s}`.
  have hXG (x : M) (hx : x ∉ tsupport G) : σ.hamiltonianVectorField G x = 0 :=
    hamiltonianVectorField_eq_zero_of_eventuallyEq (c := 0)
      (notMem_tsupport_iff_eventuallyEq.1 hx)
  have hXf (x : M) (hx : F x < s) : deriv f (F x) • σ.hamiltonianVectorField F x = 0 := by
    rw [← hamiltonianVectorField_comp (hf _) (hF x)]
    refine hamiltonianVectorField_eq_zero_of_eventuallyEq (c := f s) ?_
    filter_upwards [(isOpen_lt hF.continuous continuous_const).mem_nhds hx] with y hy
    exact hfs _ (le_of_lt hy)
  by_cases hlt : ∀ t, F (γ t) < s
  · refine Or.inl ⟨hlt, fun t ↦ ?_⟩
    have h := hγ t
    rwa [hXH, hXf _ (hlt t), add_zero] at h
  push Not at hlt
  obtain ⟨t₀, ht₀⟩ := hlt
  -- Off the support of `G`, the field is `f'(F) X_F`, which is tangent to the levels of `F`. So
  -- the set of times at which `γ` lies in the level of `γ t₀`, which is off the support, is open.
  have hconst : ∀ t, F (γ t) = F (γ t₀) := by
    have hγc := hγ.continuous
    have hopen : IsOpen {t | F (γ t) = F (γ t₀)} := by
      refine isOpen_iff_mem_nhds.2 fun t ht ↦ ?_
      have hmem : γ t ∈ (tsupport G)ᶜ := fun h ↦ (hGs h).not_ge (ht.symm ▸ ht₀)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
        ((isClosed_tsupport G).isOpen_compl.preimage hγc) t hmem
      refine Filter.mem_of_superset (Metric.ball_mem_nhds t hε) fun u hu ↦ ?_
      have h := (hγ.isMIntegralCurveOn (Metric.ball t ε)).apply_eq_of_mvfderiv_apply_eq_zero
        (convex_ball t ε).isPreconnected (fun v _ ↦ hF _) (fun v hv ↦ ?_)
        (Metric.mem_ball_self hε) hu
      · exact h.trans ht
      rw [hXH, hXG _ (hball hv), zero_add, map_smul,
        (hσ.isHamiltonianVectorField_hamiltonianVectorField F).mvfderiv_apply_self, smul_zero]
    have hclosed : IsClosed {t | F (γ t) = F (γ t₀)} :=
      isClosed_eq (hF.continuous.comp hγc) continuous_const
    have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, rfl⟩
    exact fun t ↦ (Set.ext_iff.1 huniv t).2 trivial
  have hXG' (t : ℝ) : σ.hamiltonianVectorField G (γ t) = 0 :=
    hXG _ fun h ↦ (hGs h).not_ge ((hconst t).symm ▸ ht₀)
  refine Or.inr ⟨F (γ t₀), ht₀, hconst, hXG', fun t ↦ ?_⟩
  have h : σ.hamiltonianVectorField (G + f ∘ F) (γ t) =
      (deriv f (F (γ t₀)) • σ.hamiltonianVectorField F) (γ t) := by
    rw [hXH, hXG', zero_add, hconst, Pi.smul_apply]
  rw [← h]
  exact hγ t

end SmoothTwoForm

end TauCeti
