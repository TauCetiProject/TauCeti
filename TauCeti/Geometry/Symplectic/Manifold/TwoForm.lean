/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.TwoForm.Closed
public import TauCeti.Geometry.Manifold.TwoForm.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Cayley.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Nondegenerate, tame, and compatible two-forms on manifolds

This file supplies the fiberwise part of a symplectic structure on a smooth manifold. A smooth
two-form is nondegenerate when its value on every tangent space is a nondegenerate alternating
bilinear form. Such a value is therefore a `TauCeti.SymplecticForm`, so the pointwise linear theory
can be reused without restating it.

Tameness and compatibility with a smooth almost complex structure are kept as unbundled
predicates. They are pointwise exactly `SymplecticForm.Tames` and `SymplecticForm.Compatible`.
In particular, tameness already forces fiberwise nondegeneracy. The constant construction shows
that every finite-dimensional symplectic vector space, and especially the standard doubled model,
gives a non-vacuous manifold-level example.

Closedness is the separate predicate `TauCeti.SmoothForm.IsClosed` of
`TauCeti/Geometry/Manifold/DifferentialForm/Closed/Basic.lean`, defined through the exterior
derivative of the coordinate expressions of the form. A **symplectic form** on a manifold is a
smooth two-form which is both closed and fiberwise nondegenerate;
`TauCeti.SmoothTwoForm.IsSymplectic` bundles the two conditions, and a constant symplectic form
on a finite-dimensional vector space is the basic example.

## Main declarations

* `TauCeti.SmoothTwoForm.IsNondegenerate`: fiberwise nondegeneracy of a smooth two-form.
* `TauCeti.SmoothTwoForm.IsSymplectic`: a closed, fiberwise nondegenerate smooth two-form.
* `TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt`: the symplectic form on a tangent fiber.
* `TauCeti.SmoothTwoForm.inChartAt_extChartAt_self_nondegenerate`: nondegeneracy at a point passes
  to the coordinate expression in the preferred chart at that point.
* `TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_transport`: transport of tangent-fiber
  symplectic forms by the differential of a symplectomorphism.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isSymplectomorphism_mfderivToContinuousLinearEquiv`: the
  differential of a symplectomorphism is a linear symplectomorphism of the tangent-fiber forms.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isNondegenerate_mpullback_of_bijective`: a smooth map with
  bijective differentials pulls a nondegenerate form back to a nondegenerate form.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph`: a local
  diffeomorphism pulls a nondegenerate form back to a nondegenerate form.
* `IsLocalDiffeomorph.eq_zero_of_isNondegenerate_mpullback`: a two-form whose pullback along a
  local diffeomorphism `f` is nondegenerate is nondegenerate at every point of the image of `f`.
* `IsLocalDiffeomorph.isNondegenerate_mpullback_iff`: for a surjective
  local diffeomorphism the converse holds as well.
* `IsLocalDiffeomorph.isSymplectic_mpullback_iff`: a surjective local diffeomorphism pulls a
  two-form back to a symplectic form exactly when the form is symplectic.
* `TauCeti.SmoothTwoForm.isNondegenerate_iff_forall_ker_bilinFormAt_mpullback`: nondegeneracy
  characterized by pullback kernels along a surjective smooth map with surjective derivatives.
* `TauCeti.SmoothTwoForm.isSymplectic_iff_of_mpullback_eq`: a form on the base of such a map is
  symplectic exactly when its pullback is closed and has kernel equal to the derivative’s kernel.
* `TauCeti.SmoothTwoForm.Tames` and `TauCeti.SmoothTwoForm.Compatible`: the unbundled pointwise
  relations to a smooth almost complex structure.
* `TauCeti.SmoothTwoForm.IsNondegenerate.tames_iff`, `invariant_iff`, and `compatible_iff`: these
  relations characterized fiber by fiber through the linear theory.
* `TauCeti.SmoothTwoForm.Tames.isUnit_one_sub_toEndomorphism_mul`: for two structures tamed by the
  same form, `1 - J₁ J₀` is invertible on every tangent space.
* `TauCeti.SmoothTwoForm.IsNondegenerate.injective_mvfderiv`: a map into a vector space pulling a
  constant symplectic form back to a nondegenerate form at a point, such as a Darboux chart, is an
  immersion there.
* `TauCeti.SmoothTwoForm.IsNondegenerate.tames_of_isComplexLinearMap_mvfderiv`: such a map with
  surjective differential carries a tamed almost complex structure to one tamed by the constant
  form; `TauCeti.SmoothTwoForm.IsNondegenerate.tames_of_mem_image` is the version for a smooth
  partial diffeomorphism over a set of its source.
* `TauCeti.SmoothTwoForm.isNondegenerate_const_iff`: the constant two-form of an alternating
  continuous bilinear form `B`, in any dimension, is nondegenerate exactly when `B` separates
  points on the left.
* `TauCeti.SymplecticForm.constSmooth`: a symplectic form as a constant smooth two-form, which is
  symplectic (`TauCeti.SymplecticForm.isSymplectic_constSmooth`), together with its `mvfderiv`,
  continuous linear map and partial-diffeomorphism pullback characterizations
  (`TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_eq`,
  `TauCeti.SymplecticForm.eval₂_constSmooth_mfderiv_continuousLinearMap`,
  `TauCeti.SmoothTwoForm.mpullback_constSmooth_eq_mpullback_subtype_val_iff`).
* `TauCeti.SymplecticForm.mpullback_constSmooth_eq_smul`: a continuous linear map `L` with
  `σ (L v) (L w) = c τ v w` pulls `σ.constSmooth` back to `c • τ.constSmooth` (a linear
  symplectic map for `c = 1`, an anti-symplectic one for `c = -1`).
* `TauCeti.SymplecticForm.mpullback_smul_id_constSmooth`: the dilation `v ↦ a v` pulls a constant
  symplectic form back to `a²` times itself.
* `TauCeti.SymplecticForm.mpullback_const_add_constSmooth`: every translation of `V` preserves a
  constant symplectic form.
* `TauCeti.SymplecticForm.IsSymplectomorphism.mpullback_constSmooth`: a linear symplectomorphism
  pulls one constant symplectic form back to the other.

The definitions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Section 2.2.
-/

public section

open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- A smooth two-form is fiberwise nondegenerate when its algebraic bilinear form on every tangent
space is nondegenerate. Closedness is a separate condition. -/
def IsNondegenerate (form : SmoothTwoForm I M) : Prop :=
  ∀ x, (form.bilinFormAt x).Nondegenerate

/-- Fiberwise nondegeneracy in terms of vectors annihilating every vector on the right. For an
alternating form this one-sided condition implies the corresponding condition on the other side. -/
lemma isNondegenerate_iff_separatingLeft :
    form.IsNondegenerate ↔
      ∀ (x : M) (v : TangentSpace I x),
        (∀ w, SmoothBundleForm.eval₂ form x v w = 0) → v = 0 := by
  constructor
  · intro h x v hv
    apply (h x).1 v
    intro w
    simpa only [SmoothForm.bilinFormAt_apply] using hv w
  · intro h x
    have hrefl := (SmoothForm.isAlt_bilinFormAt form x).isRefl
    apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr
    intro v hv
    apply h x v
    intro w
    simpa only [SmoothForm.bilinFormAt_apply] using hv w

/-- Fiberwise nondegeneracy says that the null space `{v | ∀ w, form x v w = 0}` of the form is
zero at every point. -/
lemma isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot :
    form.IsNondegenerate ↔ ∀ x, LinearMap.ker (form.bilinFormAt x) = ⊥ := by
  simp only [isNondegenerate_iff_separatingLeft, LinearMap.ker_eq_bot', LinearMap.ext_iff,
    SmoothForm.bilinFormAt_apply, LinearMap.zero_apply]

/-- On a manifold whose model space is a subsingleton, such as the point, every smooth two-form is
fiberwise nondegenerate, since its tangent spaces are zero. -/
theorem isNondegenerate_of_subsingleton [Subsingleton E] (form : SmoothTwoForm I M) :
    form.IsNondegenerate :=
  isNondegenerate_iff_separatingLeft.2 fun _ v _ ↦ Subsingleton.elim (α := E) v 0

/-- On a manifold of positive dimension, a fiberwise nondegenerate smooth two-form vanishes
nowhere. -/
theorem IsNondegenerate.apply_ne_zero [Nontrivial E] (h : form.IsNondegenerate) (x : M) :
    form.val x ≠ 0 := by
  -- `TangentSpace I x` is the model space `E` by definition
  have : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  rw [ne_eq, ← SmoothForm.bilinFormAt_eq_zero_iff]
  exact (h x).ne_zero

/-- On a manifold of positive dimension, a fiberwise nondegenerate smooth two-form is positive on
some pair of tangent vectors at every point. -/
theorem IsNondegenerate.exists_pos_eval₂ [Nontrivial E] (h : form.IsNondegenerate) (x : M) :
    ∃ v w : TangentSpace I x, 0 < SmoothBundleForm.eval₂ form x v w := by
  -- `TangentSpace I x` is the model space `E` by definition
  have : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  obtain ⟨w, hw⟩ : ∃ w, SmoothBundleForm.eval₂ form x v w ≠ 0 := by
    by_contra! h'
    exact hv (isNondegenerate_iff_separatingLeft.mp h x v h')
  rcases hw.lt_or_gt with hw | hw
  · exact ⟨v, -w, by rw [SmoothBundleForm.eval₂_neg_right]; linarith⟩
  · exact ⟨v, w, hw⟩

/-- The negative of a fiberwise nondegenerate smooth two-form is fiberwise nondegenerate. -/
theorem IsNondegenerate.neg (h : form.IsNondegenerate) : (-form).IsNondegenerate := by
  rw [isNondegenerate_iff_separatingLeft] at h ⊢
  intro x v hv
  exact h x v fun w ↦ by simpa using hv w

/-- A smooth two-form is **symplectic** when it is closed and fiberwise nondegenerate. This is the
manifold-level notion of a symplectic form; a symplectic manifold is a manifold carrying one. -/
structure IsSymplectic (form : SmoothTwoForm I M) : Prop where
  /-- A symplectic form is closed. -/
  isClosed : form.IsClosed
  /-- A symplectic form is fiberwise nondegenerate. -/
  isNondegenerate : form.IsNondegenerate

/-- A fiberwise nondegenerate smooth two-form gives a symplectic form on each tangent space. -/
def IsNondegenerate.symplecticFormAt (h : form.IsNondegenerate) (x : M) :
    SymplecticForm (TangentSpace I x) where
  toBilinForm := form.bilinFormAt x
  isAlt := SmoothForm.isAlt_bilinFormAt form x
  nondegenerate := h x

/-- The tangent-space symplectic form evaluates as the original smooth two-form. -/
@[simp]
lemma IsNondegenerate.symplecticFormAt_apply (h : form.IsNondegenerate) (x : M)
    (v w : TangentSpace I x) :
    h.symplecticFormAt x v w = SmoothBundleForm.eval₂ form x v w :=
  SmoothForm.bilinFormAt_apply form x v w

/-- A fiberwise nondegenerate two-form is nondegenerate on the tangent space at each point. -/
lemma IsNondegenerate.nondegenerate_bilinFormAt (h : form.IsNondegenerate) (x : M) :
    (form.bilinFormAt x).Nondegenerate :=
  h x

/-- A two-form nondegenerate at `x` has a nondegenerate coordinate expression in the preferred
chart at `x`, at the chart point of `x`. -/
theorem inChartAt_extChartAt_self_nondegenerate (form : SmoothTwoForm I M) {x : M}
    (hnd : (form.bilinFormAt x).Nondegenerate) :
    ∀ v, (∀ w, RoughForm.inChartAt form.val x (extChartAt I x x) ![v, w] = 0) → v = 0 :=
  fun v hv ↦ hnd.1 v fun w ↦ by
    have h := hv w
    rw [RoughForm.inChartAt_extChartAt_self] at h
    -- `TangentSpace I x` is the model space `E` by definition.
    let v' : TangentSpace I x := v
    let w' : TangentSpace I x := w
    exact (SmoothForm.bilinFormAt_apply form x v' w').trans
      ((SmoothBundleForm.eval₂_apply form x v' w').trans h)

/-- The bilinear form underlying the tangent-space symplectic form is the value of the two-form. -/
lemma IsNondegenerate.toBilinForm_symplecticFormAt (h : form.IsNondegenerate) (x : M) :
    (h.symplecticFormAt x).toBilinForm = form.bilinFormAt x :=
  (rfl)

section Transport

variable {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {σ : SmoothTwoForm I M} {σ₂ : SmoothTwoForm I₂ M₂}
  (hσ : σ.IsNondegenerate) {hσ₂ : σ₂.IsNondegenerate}

/-- At every point, the differential of a diffeomorphism pulling `σ₂` back to `σ` transports the
tangent-space symplectic form of `σ` to that of `σ₂`. -/
theorem IsNondegenerate.symplecticFormAt_transport (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) (y : M) :
    (hσ.symplecticFormAt y).transport
        (ψ.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv =
      hσ₂.symplecticFormAt (ψ y) := by
  rw [← SymplecticForm.isSymplectomorphism_iff_transport_eq, SymplecticForm.isSymplectomorphism_iff]
  intro v w
  rw [IsNondegenerate.symplecticFormAt_apply, IsNondegenerate.symplecticFormAt_apply, ← hψ,
    SmoothForm.eval₂_mpullback,
    ContinuousLinearEquiv.coe_toLinearEquiv, ← ContinuousLinearEquiv.coe_coe,
    Diffeomorph.mfderivToContinuousLinearEquiv_coe]

/-- At every point, the differential of a diffeomorphism pulling `σ₂` back to `σ` is a linear
symplectomorphism from the tangent-space symplectic form of `σ` to that of `σ₂`. -/
theorem IsNondegenerate.isSymplectomorphism_mfderivToContinuousLinearEquiv (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) (y : M) :
    SymplecticForm.IsSymplectomorphism (hσ.symplecticFormAt y) (hσ₂.symplecticFormAt (ψ y))
      (ψ.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv :=
  SymplecticForm.isSymplectomorphism_iff_transport_eq.2 (hσ.symplecticFormAt_transport ψ hψ y)

include hσ in
/-- A smooth map whose differentials are bijective pulls a nondegenerate form back to a
nondegenerate form. -/
theorem IsNondegenerate.isNondegenerate_mpullback_of_bijective {f : M₂ → M}
    (hf : ContMDiff I₂ I ∞ f) (hd : ∀ x, Function.Bijective (mfderiv I₂ I f x)) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback f hf σ) := fun x ↦
  (nondegenerate_bilinFormAt_mpullback_iff hf σ (hd x)).2 (hσ (f x))

include hσ in
/-- A local diffeomorphism, such as a diffeomorphism, pulls a nondegenerate form back to a
nondegenerate form. -/
theorem IsNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph {f : M₂ → M}
    (hf : IsLocalDiffeomorph I₂ I ∞ f) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback f hf.contMDiff σ) :=
  hσ.isNondegenerate_mpullback_of_bijective _ fun x ↦
    (hf.isInvertible_mfderiv (by simp) x).bijective

/-- A two-form whose pullback along a local diffeomorphism `f` is nondegenerate is nondegenerate at
every point `f x`: a tangent vector at `f x` pairing to zero with every vector is zero. -/
theorem _root_.IsLocalDiffeomorph.eq_zero_of_isNondegenerate_mpullback {f : M₂ → M}
    (hf : IsLocalDiffeomorph I₂ I ∞ f)
    (h : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback f hf.contMDiff σ)) (x : M₂)
    (v : TangentSpace I (f x)) (hv : ∀ w, SmoothBundleForm.eval₂ σ (f x) v w = 0) : v = 0 :=
  have hinv := hf.isInvertible_mfderiv (by simp) x
  ((nondegenerate_bilinFormAt_mpullback_iff _ σ ⟨hinv.injective, hinv.surjective⟩).1 (h x)).1 v
    fun w ↦ (SmoothForm.bilinFormAt_apply σ (f x) v w).trans (hv w)

/-- A surjective local diffeomorphism, such as the projection of a covering space, pulls a two-form
back to a nondegenerate form exactly when the form is nondegenerate. -/
theorem _root_.IsLocalDiffeomorph.isNondegenerate_mpullback_iff {f : M₂ → M}
    (hf : IsLocalDiffeomorph I₂ I ∞ f) (hsurj : Function.Surjective f) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback f hf.contMDiff σ) ↔
      σ.IsNondegenerate := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isNondegenerate_mpullback_of_isLocalDiffeomorph hf⟩
  rw [isNondegenerate_iff_separatingLeft]
  intro y v hv
  obtain ⟨x, rfl⟩ := hsurj y
  exact hf.eq_zero_of_isNondegenerate_mpullback h x v hv

/-- A surjective local diffeomorphism, such as the projection of a covering space, pulls a two-form
back to a symplectic form exactly when the form is symplectic. -/
theorem _root_.IsLocalDiffeomorph.isSymplectic_mpullback_iff {f : M₂ → M}
    (hf : IsLocalDiffeomorph I₂ I ∞ f) (hsurj : Function.Surjective f) :
    SmoothTwoForm.IsSymplectic (SmoothForm.mpullback f hf.contMDiff σ) ↔ σ.IsSymplectic := by
  refine ⟨fun h ↦ ⟨(hf.isClosed_mpullback_iff hsurj).1 h.isClosed,
      (hf.isNondegenerate_mpullback_iff hsurj).1 h.isNondegenerate⟩,
    fun h ↦ ⟨(hf.isClosed_mpullback_iff hsurj).2 h.isClosed,
      (hf.isNondegenerate_mpullback_iff hsurj).2 h.isNondegenerate⟩⟩

end Transport

section Pullback

open Function

variable {E H Z E' H' Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {p : Z → Q} {σ : SmoothTwoForm I Z} {η : SmoothTwoForm J Q}

/-- If the derivative of `p` at `z` is surjective, `η` is nondegenerate at `p z` exactly when the
null space of the pullback `p^* η` at `z` is the kernel of the derivative of `p` at `z`. -/
theorem nondegenerate_bilinFormAt_iff_ker_bilinFormAt_mpullback (hp : ContMDiff I J ∞ p) {z : Z}
    (hdp : Surjective (mfderiv I J p z)) :
    (η.bilinFormAt (p z)).Nondegenerate ↔
      LinearMap.ker ((SmoothForm.mpullback p hp η).bilinFormAt z) = (mfderiv I J p z).ker := by
  rw [ker_bilinFormAt_mpullback hp η hdp]
  refine (SmoothForm.nondegenerate_bilinFormAt_iff_ker_eq_bot η (p z)).trans
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact Submodule.comap_bot _
  · exact Submodule.comap_injective_of_surjective hdp (h.trans (Submodule.comap_bot _).symm)

/-- For a surjective `p` with surjective derivatives, `η` is nondegenerate exactly when, at every
point `z`, the null space of the pullback `p^* η` is the kernel of the derivative of `p`. -/
theorem isNondegenerate_iff_forall_ker_bilinFormAt_mpullback (hp : ContMDiff I J ∞ p)
    (hsurj : Surjective p) (hdp : ∀ z, Surjective (mfderiv I J p z)) :
    η.IsNondegenerate ↔ ∀ z, LinearMap.ker ((SmoothForm.mpullback p hp η).bilinFormAt z) =
      (mfderiv I J p z).ker :=
  hsurj.forall.trans
    (forall_congr' fun z ↦ nondegenerate_bilinFormAt_iff_ker_bilinFormAt_mpullback hp (hdp z))

/-- **Symplectic forms through a smooth surjection.** If `p` is a surjective smooth map with
surjective derivatives and `p^* η = σ`, then `η` is symplectic exactly when `σ` is closed and its
null space at every point is the kernel of the derivative of `p`. -/
theorem isSymplectic_iff_of_mpullback_eq (hp : ContMDiff I J ∞ p) (hsurj : Surjective p)
    (hdp : ∀ z, Surjective (mfderiv I J p z)) (hη : SmoothForm.mpullback p hp η = σ) :
    η.IsSymplectic ↔
      σ.IsClosed ∧ ∀ z, LinearMap.ker (σ.bilinFormAt z) = (mfderiv I J p z).ker := by
  subst hη
  rw [SmoothForm.isClosed_mpullback_iff_of_surjective hp hsurj hdp,
    ← isNondegenerate_iff_forall_ker_bilinFormAt_mpullback hp hsurj hdp]
  exact ⟨fun h ↦ ⟨h.isClosed, h.isNondegenerate⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end Pullback

/-- A smooth two-form tames a smooth almost complex structure when
`form_x(v, J_x v) > 0` for every nonzero tangent vector. -/
def Tames (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ (x : M) (v : TangentSpace I x),
    v ≠ 0 → 0 < SmoothBundleForm.eval₂ form x v (J x v)

/-- Tameness is positivity on each nonzero tangent vector and its complex rotation. -/
theorem tames_iff : form.Tames J ↔
    ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < form.eval₂ x v (J x v) :=
  Iff.rfl

/-- A taming form is nonnegative on every tangent vector and its complex rotation, including the
zero vector. -/
theorem Tames.eval₂_nonneg (h : form.Tames J) (x : M) (v : TangentSpace I x) :
    0 ≤ form.eval₂ x v (J x v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (h x v hv).le

/-- Manifold-level tameness is the pointwise linear tameness condition once nondegeneracy has
identified each tangent-space form as a `SymplecticForm`. -/
lemma IsNondegenerate.tames_iff (h : form.IsNondegenerate) :
    form.Tames J ↔ ∀ x, (h.symplecticFormAt x).Tames (J.almostComplexStructureAt x) := by
  constructor <;> intro htame x v hv
  · simpa only [IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using htame x v hv
  · simpa only [IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using htame x v hv

/-- A tame smooth two-form is fiberwise nondegenerate. -/
lemma Tames.isNondegenerate (h : form.Tames J) : form.IsNondegenerate := by
  rw [isNondegenerate_iff_separatingLeft]
  intro x v hv
  by_contra hv0
  exact (h x v hv0).ne' (hv (J x v))

/-- If `-form` tames `J`, then `form` tames `-J`. -/
theorem Tames.neg (h : (-form).Tames J) : form.Tames (-J) := fun x v hv ↦ by
  rw [SmoothAlmostComplexStructure.neg_apply, SmoothBundleForm.eval₂_neg_right,
    ← SmoothBundleForm.eval₂_neg]
  exact h x v hv

/-- For two smooth almost complex structures tamed by `form`, the endomorphism `1 - J₁ J₀` of every
tangent space is invertible. -/
theorem Tames.isUnit_one_sub_toEndomorphism_mul [FiniteDimensional ℝ E]
    {J₀ J₁ : SmoothAlmostComplexStructure I M} (h₀ : form.Tames J₀) (h₁ : form.Tames J₁) (x : M) :
    IsUnit (1 - J₁.toEndomorphism x * J₀.toEndomorphism x) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hform := h₀.isNondegenerate
  have h := ((hform.tames_iff.1 h₁) x).isUnit_one_sub_mul ((hform.tames_iff.1 h₀) x)
  refine ContinuousLinearMap.isUnit_of_isUnit_toLinearMap_of_finiteDimensional ?_
  simpa using h

/-- **Structures tamed by a common form are nowhere opposite.** If a smooth two-form tames `J₀`
and `J₁`, then `v ↦ J₀ v + J₁ v` is injective on every tangent space. -/
lemma Tames.injective_add {J₀ J₁ : SmoothAlmostComplexStructure I M} (h₀ : form.Tames J₀)
    (h₁ : form.Tames J₁) (x : M) :
    Function.Injective fun v : TangentSpace I x ↦ J₀ x v + J₁ x v := by
  have h := SymplecticForm.Tames.injective_add (h₀.isNondegenerate.tames_iff.1 h₀ x)
    (h₀.isNondegenerate.tames_iff.1 h₁ x)
  simpa only [LinearMap.coe_add, SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe, Pi.add_def] using h

/-- A smooth two-form is invariant under a smooth almost complex structure when applying the
structure in both tangent arguments leaves the form unchanged. -/
def Invariant (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    SmoothBundleForm.eval₂ form x (J x v) (J x w) =
      SmoothBundleForm.eval₂ form x v w

/-- Invariance is preservation of the form on each tangent fibre. -/
theorem invariant_iff : form.Invariant J ↔ ∀ (x : M) (v w : TangentSpace I x),
    form.eval₂ x (J x v) (J x w) = form.eval₂ x v w :=
  Iff.rfl

/-- Apply invariance at a point and two tangent vectors. -/
lemma Invariant.apply (h : form.Invariant J) (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ form x (J x v) (J x w) =
      SmoothBundleForm.eval₂ form x v w :=
  h x v w

/-- For a `J`-invariant form, `form(w, J v) = form(v, J w)`: the bilinear form `form(·, J ·)` is
symmetric. -/
theorem Invariant.eval₂_apply_comm (h : form.Invariant J) {x : M} (v w : TangentSpace I x) :
    form.eval₂ x w (J x v) = form.eval₂ x v (J x w) := by
  rw [← h.apply x w (J x v), J.apply_apply]
  simp only [← SmoothForm.bilinFormAt_apply, map_neg]
  rw [LinearMap.IsAlt.neg (SmoothForm.isAlt_bilinFormAt form x)]

/-- Manifold-level invariance is the pointwise linear invariance condition once nondegeneracy has
identified each tangent-space form as a `SymplecticForm`. -/
lemma IsNondegenerate.invariant_iff (h : form.IsNondegenerate) :
    form.Invariant J ↔ ∀ x, (h.symplecticFormAt x).Invariant (J.almostComplexStructureAt x) := by
  simp only [SymplecticForm.invariant_iff]
  constructor <;> intro hinv x v w
  · simpa only [IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hinv x v w
  · simpa only [IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hinv x v w

/-- Compatibility is the conjunction of invariance and tameness. Neither relation is stored in
the smooth two-form or almost complex structure. -/
structure Compatible (form : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) : Prop where
  /-- Applying the almost complex structure in both entries preserves the two-form. -/
  invariant : form.Invariant J
  /-- The two-form is positive on every complex line. -/
  tames : form.Tames J

/-- Compatibility implies fiberwise nondegeneracy. -/
lemma Compatible.isNondegenerate (h : form.Compatible J) : form.IsNondegenerate :=
  h.tames.isNondegenerate

/-- Manifold-level compatibility is compatibility of the induced linear pair on every tangent
space. -/
lemma IsNondegenerate.compatible_iff (h : form.IsNondegenerate) :
    form.Compatible J ↔ ∀ x, (h.symplecticFormAt x).Compatible (J.almostComplexStructureAt x) := by
  simp only [SymplecticForm.compatible_iff, forall_and]
  constructor
  · intro hcompat
    exact ⟨h.invariant_iff.mp hcompat.invariant, h.tames_iff.mp hcompat.tames⟩
  · rintro ⟨hinv, htame⟩
    exact ⟨h.invariant_iff.mpr hinv, h.tames_iff.mpr htame⟩

/-- Manifold-level compatibility gives the existing compatible-pair structure on each tangent
space. -/
lemma Compatible.compatibleAt (h : form.Compatible J) (x : M) :
    (h.isNondegenerate.symplecticFormAt x).Compatible (J.almostComplexStructureAt x) :=
  h.isNondegenerate.compatible_iff.mp h x

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω₀ : SymplecticForm V} {φ : M → V}
  {x : M}

/-- **A symplectic chart is an immersion.** If `φ` pulls the symplectic form `ω₀` back to the
nondegenerate form `form` at `x`, its differential at `x` is injective. -/
theorem IsNondegenerate.injective_mvfderiv (h : form.IsNondegenerate)
    (hform : ∀ v w : TangentSpace I x,
      form.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w)) :
    Function.Injective (mvfderiv I φ x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  -- `v` pairs to zero with every tangent vector, so it vanishes by nondegeneracy of `form_x`.
  refine (h.symplecticFormAt x).separatingLeft v fun w ↦ ?_
  have hvw := (h.symplecticFormAt_apply x v w).trans (hform v w)
  rw [hv] at hvw
  exact hvw.trans (LinearMap.map_zero₂ _ _)

/-- **Taming in a symplectic chart.** Let `φ` have surjective differential at `x` and pull the
symplectic form `ω₀` back to the nondegenerate form `form` at `x`. If `J` is tamed by `form_x` and
`J'` is `J` read in the chart, `dφ ∘ J = J' ∘ dφ`, then `J'` is tamed by `ω₀`. -/
theorem IsNondegenerate.tames_of_isComplexLinearMap_mvfderiv (h : form.IsNondegenerate)
    (hsurj : Function.Surjective (mvfderiv I φ x))
    (hform : ∀ v w : TangentSpace I x,
      form.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    {J : AlmostComplexStructure (TangentSpace I x)} {J' : AlmostComplexStructure V}
    (hJ : IsComplexLinearMap J J' (mvfderiv I φ x).toLinearMap)
    (hJt : (h.symplecticFormAt x).Tames J) : ω₀.Tames J' := by
  intro w hw
  obtain ⟨v, rfl⟩ := hsurj w
  have hJv := LinearMap.congr_fun hJ v
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hJv
  rw [← hJv, ← hform, ← IsNondegenerate.symplecticFormAt_apply]
  exact hJt v fun hv ↦ hw (by rw [hv, map_zero])

/-- **Tameness in a symplectic chart.** Let a smooth partial diffeomorphism `φ` pull `ω₀` back to
the nondegenerate form `form` at the points of a set `C ⊆ φ.source`, and let `J'` be the structures
`J` read in the chart over `C`, `dφ_x ∘ J x = J' (φ x) ∘ dφ_x`. If `J x` is tamed by `form` for
`x ∈ C`, then `J' y` is tamed by `ω₀` for `y ∈ φ(C)`. -/
theorem IsNondegenerate.tames_of_mem_image (h : form.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {C : Set M}
    {J : (x : M) → AlmostComplexStructure (TangentSpace I x)} {J' : V → AlmostComplexStructure V}
    (hφ : ∀ x ∈ C, ∀ v w : TangentSpace I x,
      form.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ x ∈ C, IsComplexLinearMap (J x) (J' (φ x)) (mvfderiv I φ x).toLinearMap)
    (hCφ : C ⊆ φ.source) (hJt : ∀ x ∈ C, (h.symplecticFormAt x).Tames (J x)) {y : V}
    (hy : y ∈ φ '' C) : ω₀.Tames (J' y) := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact h.tames_of_isComplexLinearMap_mvfderiv
    (φ.bijective_mvfderiv (by simp) (hCφ hx)).surjective (hφ x hx) (hJJ' x hx) (hJt x hx)

end Chart

section Const

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The constant two-form of an alternating continuous bilinear form `B` is nondegenerate exactly
when `B` separates points on the left: no nonzero vector is `B`-orthogonal to everything. The
tangent spaces are identified with `V` by `NormedSpace.fromTangentSpace`. -/
theorem isNondegenerate_const_iff (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v, B v v = 0) :
    (const B).IsNondegenerate ↔ ∀ v, (∀ w, B v w = 0) → v = 0 := by
  rw [isNondegenerate_iff_separatingLeft]
  refine ⟨fun h v hv ↦ ?_, fun h x v hv ↦ ?_⟩
  · simpa using h 0 ((NormedSpace.fromTangentSpace 0).symm v) fun w ↦ by
      rw [const_apply B hB, ContinuousLinearEquiv.apply_symm_apply]
      exact hv _
  · refine (NormedSpace.fromTangentSpace x).injective ?_
    rw [map_zero]
    exact h _ fun w ↦ by
      simpa only [const_apply B hB, ContinuousLinearEquiv.apply_symm_apply] using
        hv ((NormedSpace.fromTangentSpace x).symm w)

end Const

end SmoothTwoForm

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A symplectic form on a finite-dimensional normed vector space, regarded as a constant smooth
two-form on the corresponding model manifold. -/
def constSmooth (omegaForm : SymplecticForm V) :
    SmoothTwoForm (modelWithCornersSelf ℝ V) V :=
  SmoothTwoForm.const omegaForm.toBilinForm.toContinuousBilinearMap

/-- A constant smooth symplectic form evaluates as its defining algebraic form. -/
@[simp]
lemma constSmooth_apply (omegaForm : SymplecticForm V) (x v w : V) :
    SmoothBundleForm.eval₂ omegaForm.constSmooth x v w = omegaForm v w := by
  -- `const_model_apply` is stated in the model-space tangent coordinates, so
  -- convert the two model vectors to the corresponding tangent vectors explicitly.
  change SmoothBundleForm.eval₂ omegaForm.constSmooth x
      ((NormedSpace.fromTangentSpace x).symm v)
      ((NormedSpace.fromTangentSpace x).symm w) = omegaForm v w
  exact (SmoothTwoForm.const_model_apply omegaForm.toBilinForm.toContinuousBilinearMap
    omegaForm.isAlt x v w).trans (by rfl)

/-- The alternating map underlying a constant smooth symplectic form evaluates on a pair as the
defining algebraic form. This is `TauCeti.SymplecticForm.constSmooth_apply` without
`TauCeti.SmoothBundleForm.eval₂`. -/
@[simp]
lemma constSmooth_val_apply_pair (omegaForm : SymplecticForm V) (x v w : V) :
    omegaForm.constSmooth.val x ![v, w] = omegaForm v w :=
  (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (omegaForm.constSmooth_apply x v w)

/-- Under the canonical identification of a self-model tangent fiber with the model space,
evaluating a constant smooth symplectic form is evaluating its defining bilinear form. -/
lemma fromTangentSpace_constSmooth_apply (omegaForm : SymplecticForm V) (x : V)
    (v w : TangentSpace 𝓘(ℝ, V) x) :
    SmoothBundleForm.eval₂ omegaForm.constSmooth x v w =
      omegaForm (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := by
  exact (SmoothTwoForm.const_apply omegaForm.toBilinForm.toContinuousBilinearMap
    omegaForm.isAlt x v w).trans (by rfl)

omit [IsManifold I ∞ M] in
/-- Evaluating the constant smooth two-form `omegaForm.constSmooth` on `mfderiv` of a model-valued
map agrees with evaluating `omegaForm` directly on `mvfderiv`. -/
theorem eval₂_constSmooth_mfderiv_eq (omegaForm : SymplecticForm V) (f : M → V) (x : M)
    (v w : TangentSpace I x) :
    omegaForm.constSmooth.eval₂ (f x) (mfderiv I 𝓘(ℝ, V) f x v) (mfderiv I 𝓘(ℝ, V) f x w) =
      omegaForm (mvfderiv I f x v) (mvfderiv I f x w) := by
  rw [fromTangentSpace_constSmooth_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_apply]

/-- Evaluating the constant smooth two-form `omegaForm.constSmooth` on `mfderiv` of a continuous
linear map `L` evaluates `omegaForm` on the images under `L`. -/
theorem eval₂_constSmooth_mfderiv_continuousLinearMap {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] (omegaForm : SymplecticForm V) (L : U →L[ℝ] V) (x : U)
    (v w : TangentSpace 𝓘(ℝ, U) x) :
    omegaForm.constSmooth.eval₂ (L x) (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, V) L x v)
      (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, V) L x w) = omegaForm (L v) (L w) := by
  rw [L.mfderiv_eq]
  exact constSmooth_apply _ _ _ _

/-- A constant smooth symplectic form is fiberwise nondegenerate. -/
@[simp]
lemma isNondegenerate_constSmooth (omegaForm : SymplecticForm V) :
    omegaForm.constSmooth.IsNondegenerate :=
  (SmoothTwoForm.isNondegenerate_const_iff omegaForm.toBilinForm.toContinuousBilinearMap
    omegaForm.isAlt).2 fun v hv ↦ omegaForm.nondegenerate.1 v fun w ↦ by
      simpa only [LinearMap.toContinuousBilinearMap_apply] using hv w

/-- On every tangent fiber, the symplectic form of a constant smooth symplectic form is the
defining algebraic form. -/
@[simp]
lemma isNondegenerate_constSmooth_symplecticFormAt (omegaForm : SymplecticForm V) (x : V) :
    (isNondegenerate_constSmooth omegaForm).symplecticFormAt x = omegaForm := by
  apply SymplecticForm.toBilinForm_injective
  ext v w
  exact (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply _ x v w).trans
    (constSmooth_apply omegaForm x v w)

/-- A constant smooth symplectic form is closed. -/
lemma isClosed_constSmooth (omegaForm : SymplecticForm V) : omegaForm.constSmooth.IsClosed :=
  SmoothTwoForm.isClosed_const _

/-- **A symplectic vector space is a symplectic manifold**: a constant smooth symplectic form is
symplectic. -/
lemma isSymplectic_constSmooth (omegaForm : SymplecticForm V) :
    omegaForm.constSmooth.IsSymplectic :=
  ⟨isClosed_constSmooth omegaForm, isNondegenerate_constSmooth omegaForm⟩

/-- Tameness of a pair of constant smooth structures is exactly tameness of the underlying linear
pair. -/
@[simp]
lemma tames_constSmooth_iff {omegaForm : SymplecticForm V} {J : AlmostComplexStructure V} :
    omegaForm.constSmooth.Tames J.constSmooth ↔ omegaForm.Tames J := by
  constructor
  · intro h v hv
    simpa only [constSmooth_apply, AlmostComplexStructure.constSmooth_apply] using h 0 v hv
  · intro h x v hv
    -- Use Mathlib's explicit canonical identification of a self-model tangent fiber with `V`.
    let e : TangentSpace 𝓘(ℝ, V) x ≃L[ℝ] V := NormedSpace.fromTangentSpace x
    have hev : e v ≠ 0 := fun hev ↦ hv (e.injective (hev.trans e.map_zero.symm))
    simpa only [e, fromTangentSpace_constSmooth_apply,
      AlmostComplexStructure.fromTangentSpace_constSmooth_apply] using h (e v) hev

/-- Invariance of a pair of constant smooth structures is exactly invariance of the underlying
linear pair. -/
@[simp]
lemma invariant_constSmooth_iff {omegaForm : SymplecticForm V} {J : AlmostComplexStructure V} :
    omegaForm.constSmooth.Invariant J.constSmooth ↔ omegaForm.Invariant J := by
  rw [SymplecticForm.invariant_iff]
  constructor
  · intro h v w
    simpa only [constSmooth_apply, AlmostComplexStructure.constSmooth_apply] using h 0 v w
  · intro h x v w
    -- Use the same canonical identification for both tangent vectors.
    let e : TangentSpace 𝓘(ℝ, V) x ≃L[ℝ] V := NormedSpace.fromTangentSpace x
    simpa only [e, fromTangentSpace_constSmooth_apply,
      AlmostComplexStructure.fromTangentSpace_constSmooth_apply] using h (e v) (e w)

/-- Compatibility of a pair of constant smooth structures is exactly compatibility of the
underlying linear pair. -/
@[simp]
lemma compatible_constSmooth_iff {omegaForm : SymplecticForm V} {J : AlmostComplexStructure V} :
    omegaForm.constSmooth.Compatible J.constSmooth ↔ omegaForm.Compatible J := by
  rw [SymplecticForm.compatible_iff]
  constructor
  · intro h
    exact ⟨invariant_constSmooth_iff.mp h.invariant, tames_constSmooth_iff.mp h.tames⟩
  · rintro ⟨hinv, htame⟩
    exact ⟨invariant_constSmooth_iff.mpr hinv, tames_constSmooth_iff.mpr htame⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- A linear symplectomorphism pulls the constant symplectic form of its target back to that of its
source. -/
theorem IsSymplectomorphism.mpullback_constSmooth {σ₁ : SymplecticForm V} {σ₂ : SymplecticForm W}
    {e : V ≃L[ℝ] W} (he : IsSymplectomorphism σ₁ σ₂ e) :
    SmoothForm.mpullback e.toDiffeomorph e.toDiffeomorph.contMDiff σ₂.constSmooth =
      σ₁.constSmooth := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, ContinuousLinearEquiv.coe_toDiffeomorph,
    ContinuousLinearEquiv.mfderiv_eq, fromTangentSpace_constSmooth_apply,
    fromTangentSpace_constSmooth_apply]
  exact he.apply _ _

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- **Linear maps that rescale constant forms.** If a continuous linear map `L : W → V` between
symplectic vector spaces `(W, τ)` and `(V, σ)` satisfies `σ (L v) (L w) = c τ(v, w)` for all
`v, w`, then `L` pulls the constant form `σ` back to `c τ`. For `c = 1` these are the linear
symplectic maps, and for `c = -1` the anti-symplectic ones, such as a reflection of the plane. -/
theorem mpullback_constSmooth_eq_smul (σ : SymplecticForm V) {τ : SymplecticForm W}
    (L : W →L[ℝ] V) {c : ℝ} (h : ∀ v w, σ (L v) (L w) = c * τ v w) :
    SmoothForm.mpullback L L.contMDiff σ.constSmooth = c • τ.constSmooth := by
  refine SmoothBundleForm.ext_eval₂ fun x u w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, eval₂_constSmooth_mfderiv_continuousLinearMap,
    SmoothForm.eval₂_smul, fromTangentSpace_constSmooth_apply]
  exact h u w

/-- **Dilations are conformally symplectic.** The dilation `v ↦ a v` of a symplectic vector space
`(V, σ)` pulls the constant form `σ` back to `a² σ`. -/
theorem mpullback_smul_id_constSmooth (σ : SymplecticForm V) (a : ℝ) :
    SmoothForm.mpullback (a • ContinuousLinearMap.id ℝ V)
        (a • ContinuousLinearMap.id ℝ V).contMDiff σ.constSmooth = (a ^ 2) • σ.constSmooth :=
  -- On vectors of `V`, `σ (a v) (a v') = a² σ v v'`.
  σ.mpullback_constSmooth_eq_smul _ fun v v' ↦ by
    simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    ring

/-- **Translations preserve a constant symplectic form.** For every `a : V`, the translation
`x ↦ a + x` pulls the constant two-form `σ` back to itself, since its derivative is the
identity. -/
theorem mpullback_const_add_constSmooth (σ : SymplecticForm V) (a : V) :
    SmoothForm.mpullback (fun x : V ↦ a + x) (contMDiff_const.add contMDiff_id) σ.constSmooth =
      σ.constSmooth := by
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  have h : mvfderiv 𝓘(ℝ, V) (fun x : V ↦ a + x) x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x : TangentSpace 𝓘(ℝ, V) x →L[ℝ] V) := by
    rw [mvfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id, ContinuousLinearMap.id_comp]
  rw [SmoothForm.eval₂_mpullback, eval₂_constSmooth_mfderiv_eq, fromTangentSpace_constSmooth_apply,
    h, ContinuousLinearEquiv.coe_coe]

end SymplecticForm

namespace SmoothTwoForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A partial diffeomorphism `chart : M → F` pulls the constant smooth form `form₀.constSmooth`
back to the restriction of `form` on the open submanifold `chart.source` if and only if `form`
agrees pointwise on `chart.source` with `form₀` pulled back by `mvfderiv I chart`. -/
theorem mpullback_constSmooth_eq_mpullback_subtype_val_iff (form : SmoothTwoForm I M)
    (form₀ : SymplecticForm F) (chart : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) :
    SmoothForm.mpullback
        (fun x : (⟨chart.source, chart.open_source⟩ : TopologicalSpace.Opens M) ↦ chart x.val)
        (chart.contMDiffOn_toFun.comp_contMDiff contMDiff_subtypeVal fun x ↦ x.property)
        form₀.constSmooth =
      SmoothForm.mpullback
        (Subtype.val : (⟨chart.source, chart.open_source⟩ : TopologicalSpace.Opens M) → M)
        contMDiff_subtypeVal form ↔
      ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
        form.eval₂ x v w = form₀ (mvfderiv I chart x v) (mvfderiv I chart x w) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let U : TopologicalSpace.Opens M := ⟨chart.source, chart.open_source⟩
  have hpoint (x : U) (v w : TangentSpace I x) :
      (SmoothForm.mpullback (fun y : U ↦ chart y.val)
          (chart.contMDiffOn_toFun.comp_contMDiff contMDiff_subtypeVal fun y ↦ y.property)
          form₀.constSmooth).eval₂ x v w =
        form₀ (mvfderiv I chart x.val (Manifold.tangentSpaceOpenEquiv (I := I) x v))
          (mvfderiv I chart x.val (Manifold.tangentSpaceOpenEquiv (I := I) x w)) := by
    have hmd : MDifferentiableAt I 𝓘(ℝ, F) chart x.val :=
      (chart.contMDiffOn_toFun.contMDiffAt
          (chart.open_source.mem_nhds x.property)).mdifferentiableAt
        (by simp)
    have hsub : MDifferentiableAt I I (Subtype.val : U → M) x :=
      (contMDiff_subtypeVal (n := ∞)).mdifferentiableAt (by simp)
    rw [SmoothForm.eval₂_mpullback]
    refine (form₀.eval₂_constSmooth_mfderiv_eq (chart ∘ Subtype.val) x v w).trans ?_
    rw [mvfderiv_comp_apply x hmd hsub, mvfderiv_comp_apply x hmd hsub,
      Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  rw [SmoothBundleForm.ext_eval₂_iff]
  constructor
  · intro h x hx v w
    let xU : U := ⟨x, hx⟩
    let vU : TangentSpace I xU := (Manifold.tangentSpaceOpenEquiv (I := I) xU).symm v
    let wU : TangentSpace I xU := (Manifold.tangentSpaceOpenEquiv (I := I) xU).symm w
    have hvw := h xU vU wU
    rw [hpoint, SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val] at hvw
    dsimp only [vU, wU, ContinuousLinearEquiv.coe_coe] at hvw
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hvw
    exact hvw.symm
  · intro h x v w
    rw [hpoint, SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val]
    exact (h x.val x.property _ _).symm

end SmoothTwoForm

end TauCeti

end
