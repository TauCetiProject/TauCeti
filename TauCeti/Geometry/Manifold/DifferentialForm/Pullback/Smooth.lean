/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Data.Set.UnionLift
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap.Comp
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Append

/-!
# Smooth pullback of differential forms

Forms on an open cover that agree on overlaps glue to a smooth form
(`TauCeti.SmoothForm.exists_glue_of_apply_eq`). A form is determined by its restrictions
(`TauCeti.SmoothForm.injective_pi_mpullback_inclusion`,
`TauCeti.SmoothForm.injective_pi_mpullback_inclusion_iSup`).

A `C^(n+1)` map pulls a `C^n` fixed-coefficient differential form back to a `C^n` form.
The relative theorem uses derivatives within the source set, so it applies at boundary and
corner points. No invertibility, finite dimensionality, or completeness is required.

For smooth maps, `SmoothForm.mpullback` bundles this operation as a linear map on smooth forms.
Its underlying rough form is the existing `TauCeti.mpullback`. Restriction to an open subset does
not change the values of a smooth form (`TauCeti.SmoothForm.coe_mpullback_subtype_val_apply`), so
a map pulls one form back to another near a set once its restriction to an open subset does
(`TauCeti.SmoothForm.eventually_mpullback_eq_of_subtype_val_comp_eq`). Pulling back along a map
restricted to an open subset is, at each point of the subset, pulling back along the map itself
(`TauCeti.SmoothForm.coe_mpullback_comp_subtypeVal_apply`).
In particular, if `β(df_y v) = c α(v)` for one-forms `α`, `β` at a point `y` of `U`, the pullback
of `β` along the restriction is `c` times the restriction of `α` at `y`
(`TauCeti.SmoothForm.coe_mpullback_comp_subtypeVal_apply_eq_smul`).
If `g = Φ ∘ f` for smooth maps `f` and `g`, the pullback along `g` is computed in two steps as soon
as `Φ` is differentiable at the points of the image of `f`
(`TauCeti.SmoothForm.mpullback_eq_mpullback_of_comp_eq`).
A pullback `f^* φ` is invariant under every map `ψ` with `f ∘ ψ = f` near a point
(`TauCeti.SmoothForm.mpullback_apply_mfderiv_of_eventuallyEq`).
Pullback commutes with wedge products and wedge powers
(`TauCeti.SmoothForm.mpullback_wedge`, `TauCeti.SmoothForm.mpullback_wedgePow`); for wedge powers
this holds pointwise along any map (`TauCeti.mpullback_wedgePow_apply`).
A product map `Prod.map f g` pulls a form pulled back from either factor back through the
corresponding component (`TauCeti.SmoothForm.mpullback_prodMap_mpullback_fst`,
`TauCeti.SmoothForm.mpullback_prodMap_mpullback_snd`), and so the wedge of two such forms
(`TauCeti.SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd`). The pullback of a two-form
along any map `f : M × M' → M''` reads its values on horizontal or vertical vectors through the
slices of `f` (`TauCeti.SmoothForm.eval₂_mpullback_prod_left`,
`TauCeti.SmoothForm.eval₂_mpullback_prod_right`). On a frame whose first vectors
are tangent to the first factor and whose last vectors are tangent to the second, the wedge of a
form pulled back from each factor is the product of their values
(`TauCeti.SmoothForm.wedge_mpullback_fst_snd_apply_append`). Pullback along a smooth map
with a smooth right inverse, such as a vector bundle projection, is injective. The diffeomorphisms
of `M` preserving a smooth form form a subgroup of the diffeomorphism group, its stabilizer
(`TauCeti.SmoothForm.diffeomorphStabilizer`). Stabilizers are natural under intertwining maps: if
a smooth map `g` satisfies `g ∘ f' = f ∘ g` and `f` preserves `σ`, then `f'` preserves `g^* σ`
(`TauCeti.SmoothForm.mem_diffeomorphStabilizer_mpullback_of_semiconj`). A diffeomorphism in the
stabilizer of a two-form preserves its values on pushed-forward tangent vectors
(`TauCeti.SmoothForm.eval₂_mfderiv_of_mem_diffeomorphStabilizer`,
`TauCeti.SmoothForm.eval₂_mfderiv_left_of_mem_diffeomorphStabilizer`).

Evaluated on `C^m` tangent fields, the pullback of a `C^m` form along a `C^(m+1)` map is a `C^m`
function (`ContMDiffAt.mpullback_form_apply`). Along a map `u` from a normed space which is
`C^(m+1)` at a point `z`, the pullback of a form which is `C^m` at `u z` is a `C^m` function into
alternating maps at `z` (`ContMDiffAt.contDiffAt_mpullback`,
`TauCeti.IsSmoothForm.contDiffAt_mpullback`).

Conversely, regularity descends along a local section: if `s` is a `C^n` local section of `f`
through `x`, a form is `C^m` near `f x` exactly when its pullback along `f` is `C^m` near `x`,
for `m + 1 ≤ n` (`TauCeti.contMDiffAt_mpullback_form_iff_of_section`).

In tangent coordinates, pullback precomposes the form's coordinates with those of Mathlib's
`mfderivWithin`, via `ContinuousAlternatingMap.compContinuousLinearMap`. This expresses
pullback regularity in terms of maps between fixed model fibres. For fixed coefficients it is the
case of `ContMDiffWithinAt.compContinuousLinearMap_bundle` in which the linear maps are the
derivatives. For bundle-valued forms, the file provides the coordinate identity
`inCoordinates_bundleMpullbackWithin`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 14.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold I 1 M] [IsManifold I' 1 M']
  {k : ℕ} {m n : WithTop ℕ∞} {f : M → M'} {s : Set M} {t : Set M'} {x : M}
  {ω : RoughForm I' M' F k}

/-- Read with the coefficient trivialization of `V'` at `f x` and the tangent trivializations at
`x` and `f x`, a bundle-valued pullback is the form's coordinates precomposed with the
coordinates of `mfderivWithin`. The target tangent trivialization must be valid at `f y`. -/
theorem inCoordinates_bundleMpullbackWithin
    {V' : M' → Type*} [∀ y, AddCommGroup (V' y)] [∀ y, Module ℝ (V' y)]
    [∀ y, TopologicalSpace (V' y)] [TopologicalSpace (TotalSpace F V')]
    [FiberBundle F V'] [VectorBundle ℝ F V']
    (ω : RoughBundleForm I' M' V' k) (f : M → M') (s : Set M) (x y : M)
    (hyT : f y ∈ (trivializationAt E' (TangentSpace I') (f x)).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F x y (f x) (f y)
      (bundleMpullbackWithin I I' f s ω y) =
      (ContinuousAlternatingMap.inCoordinates E' F (f x) (f y) (f x) (f y)
        (ω (f y))).compContinuousLinearMap
        (inTangentCoordinates I I' id f (mfderivWithin I I' f s) x y) := by
  have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
    (F₁ := E) (F₂ := E') (F₃ := F) (x₀ := x) (z₀ := f x)
    (ω (f y)) (mfderivWithin I I' f s y) hyT
  have hb : bundleMpullbackWithin I I' f s ω y =
      (ω (f y)).compContinuousLinearMap (mfderivWithin I I' f s y) := by
    ext v
    simp only [bundleMpullbackWithin_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def]
  rw [hb, inTangentCoordinates]
  exact h

/-- A form of regularity `C^m` pulls back to a `C^m` section along a `C^n` map when `m + 1 ≤ n`.
The derivative defining pullback is taken within the unique-differentiability set `s`. -/
theorem _root_.ContMDiffWithinAt.mpullbackWithin_form
    (hω : ContMDiffWithinAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) t (f x))
    (hf : ContMDiffWithinAt I I' n f s x) (hmn : m + 1 ≤ n)
    (hst : MapsTo f s t) (hx : x ∈ s) (hs : UniqueMDiffOn I s) :
    ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullbackWithin I I' f s ω y)) s x := by
  have hfm : ContMDiffWithinAt I I' m f s x :=
    hf.of_le ((le_add_of_nonneg_right zero_le_one).trans hmn)
  -- The pullback at `y` is `ω` at `f y` precomposed with the derivative of `f` within `s`.
  have hpull (y : M) : mpullbackWithin I I' f s ω y =
      (ω (f y)).compContinuousLinearMap (mfderivWithin I I' f s y) := by
    ext v
    rw [mpullbackWithin_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def]
  -- The coordinates `inTangentCoordinates` of the derivative are by definition its
  -- `ContinuousLinearMap.inCoordinates` for the tangent bundles.
  exact (ContMDiffWithinAt.compContinuousLinearMap_bundle (V₁ := TangentSpace I)
    (V₂ := TangentSpace I') (b₁ := fun y ↦ y) (α := fun y ↦ ω (f y))
    (L := fun y ↦ mfderivWithin I I' f s y) (hω.comp x hfm hst) contMDiffWithinAt_id
    (hf.mfderivWithin_const hmn hx hs)).congr
      (fun y _ ↦ congrArg (TotalSpace.mk' _ y) (hpull y)) (congrArg (TotalSpace.mk' _ x) (hpull x))

/-- Pullback within a unique-differentiability set preserves `C^m` sections when the map is
`C^n` and `m + 1 ≤ n`. -/
theorem _root_.ContMDiffOn.mpullbackWithin_form
    (hω : ContMDiffOn I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) t)
    (hf : ContMDiffOn I I' n f s) (hmn : m + 1 ≤ n)
    (hst : MapsTo f s t) (hs : UniqueMDiffOn I s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullbackWithin I I' f s ω y)) s :=
  fun x hx ↦ (hω _ (hst hx)).mpullbackWithin_form (hf x hx) hmn hst hx hs

/-- Pointwise regularity of the pullback of a form. -/
theorem _root_.ContMDiffAt.mpullback_form
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) (f x))
    (hf : ContMDiffAt I I' n f x) (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullback I I' f ω y)) x := by
  simpa only [mpullbackWithin_univ, contMDiffWithinAt_univ] using
    ContMDiffWithinAt.mpullbackWithin_form (s := univ) (t := univ)
      hω.contMDiffWithinAt hf.contMDiffWithinAt hmn (mapsTo_univ _ _) (mem_univ x)
      uniqueMDiffOn_univ

/-- Pointwise regularity of a pulled-back form evaluated on tangent fields: if `ω` is `C^m` at
`f x`, `f` is `C^n` at `x` with `m + 1 ≤ n`, and the tangent fields `X i` are `C^m` at `x`, then
`y ↦ (f^* ω)_y (X · y)` is `C^m` at `x`. -/
theorem _root_.ContMDiffAt.mpullback_form_apply
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) (f x))
    (hf : ContMDiffAt I I' n f x) (hmn : m + 1 ≤ n) {X : Fin k → Π y : M, TangentSpace I y}
    (hX : ∀ i, ContMDiffAt I I.tangent m (fun y ↦ TotalSpace.mk' E y (X i y)) x) :
    ContMDiffAt I 𝓘(ℝ, F) m (fun y ↦ mpullback I I' f ω y fun i ↦ X i y) x :=
  (Trivial.contMDiffAt_mk_iff.mp
    ((hω.mpullback_form hf hmn).continuousAlternatingMap_bundle_apply hX)).2

/-- Pointwise differentiability of a pulled-back form evaluated on tangent fields: if `ω` is `C¹`
at `f x`, `f` is `C^n` at `x` with `1 + 1 ≤ n`, and the tangent fields `X i` are differentiable at
`x`, then `y ↦ (f^* ω)_y (X · y)` is differentiable at `x`. -/
theorem _root_.MDifferentiableAt.mpullback_form_apply
    (hω : ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) (f x))
    (hf : ContMDiffAt I I' n f x) (hn : 1 + 1 ≤ n) {X : Fin k → Π y : M, TangentSpace I y}
    (hX : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ TotalSpace.mk' E y (X i y)) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ mpullback I I' f ω y fun i ↦ X i y) x :=
  (Trivial.mdifferentiableAt_mk_iff.mp
    (((hω.mpullback_form hf hn).mdifferentiableAt one_ne_zero)
      |>.continuousAlternatingMap_bundle_apply hX)).2

/-- Let `f` be `C^n` at `x`, `m + 1 ≤ n`, and let `s` be a `C^n` local section of `f` through `x`
over an open neighbourhood `U` of `f x`. Then a form is a `C^m` section near `f x` exactly when its
pullback along `f` is a `C^m` section near `x`: near `f x`, the form is the pullback of its
pullback along `s`. Local inverses of local diffeomorphisms and local sections of submersions are
such sections. -/
theorem contMDiffAt_mpullback_form_iff_of_section {s : M' → M} {U : Set M'} (hU : IsOpen U)
    (hxU : f x ∈ U) (hsx : s (f x) = x) (hs : ContMDiffOn I' I n s U)
    (hfs : ∀ y ∈ U, f (s y) = y) (hf : ContMDiffAt I I' n f x) (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullback I I' f ω y)) x ↔
      ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
        (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) (f x) := by
  have h1n : 1 ≤ n := le_add_self.trans hmn
  have hn : n ≠ 0 := (zero_lt_one.trans_le h1n).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ h.mpullback_form hf hmn⟩
  have hsc : ContMDiffAt I' I n s (f x) := hs.contMDiffAt (hU.mem_nhds hxU)
  refine ((hsx ▸ h).mpullback_form hsc hmn).congr_of_eventuallyEq ?_
  -- `f` is `C^1`, hence differentiable, near `x`, so at `s y` for `y` near `f x`.
  have hfd : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I' f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hf.of_le h1n)).mono fun _ hy ↦
      hy.mdifferentiableAt one_ne_zero
  have hfs' : ∀ᶠ y in 𝓝 (f x), MDifferentiableAt I I' f (s y) :=
    hsc.continuousAt.tendsto.eventually (by rw [hsx]; exact hfd)
  filter_upwards [hfs', hU.mem_nhds hxU] with y hy hyU
  have hsy : MDifferentiableAt I' I s y := (hs.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt hn
  have hid : f ∘ s =ᶠ[𝓝 y] id := eventually_of_mem (hU.mem_nhds hyU) hfs
  rw [← mpullback_comp_at hsy hy, hid.mpullback_eq, mpullback_id]

/-- Pullback of a fixed-coefficient `C^m` form along a `C^n` map is `C^m` for `m + 1 ≤ n`.
In particular, smooth maps pull smooth forms back to smooth forms. -/
theorem IsSmoothBundleForm.mpullback
    (hω : IsSmoothBundleForm I' F (Trivial M' F) m ω)
    (hf : ContMDiff I I' n f) (hmn : m + 1 ≤ n) :
    IsSmoothBundleForm I F (Trivial M F) m (mpullback I I' f ω) := by
  rw [isSmoothBundleForm_def] at hω ⊢
  exact fun x ↦ (hω (f x)).mpullback_form (hf x) hmn

/-- Pullback of a fixed-coefficient `C^m` form along a `C^(m+1)` map is `C^m`.
This is the form-level interface to the general bundle-section pullback theorem. -/
theorem IsSmoothForm.mpullback (hω : IsSmoothForm I' m ω)
    (hf : ContMDiff I I' (m + 1) f) : IsSmoothForm I m (mpullback I I' f ω) := by
  rw [isSmoothForm_def]
  exact (isSmoothBundleForm_def _ _).mp
    (IsSmoothBundleForm.mpullback ((isSmoothBundleForm_def _ _).mpr hω.contMDiff) hf le_rfl)

/-- The pullback of a continuous form along a `C¹` map `u` from a normed space, evaluated on fixed
vectors, is continuous. For `u` a map of the plane this is the integrand of a rectangle
integral. -/
theorem IsSmoothForm.continuous_mpullback_apply {φ : RoughForm I M F k} (hφ : IsSmoothForm I 0 φ)
    {u : E' → M} (hu : ContMDiff 𝓘(ℝ, E') I 1 u) (v : Fin k → E') :
    Continuous fun z ↦ TauCeti.mpullback 𝓘(ℝ, E') I u φ z v := by
  have h := isSmoothForm_modelSpace_iff.mp (hφ.mpullback (by simpa using hu))
  exact (ContinuousAlternatingMap.apply ℝ E' F v).continuous.comp h.continuous

/-- The pullback of a `C^m` form along a `C^(m+1)` map `u` from a normed space, evaluated on fixed
vectors, is `C^m`. -/
theorem IsSmoothForm.contDiff_mpullback_apply {φ : RoughForm I M F k} (hφ : IsSmoothForm I m φ)
    {u : E' → M} (hu : ContMDiff 𝓘(ℝ, E') I (m + 1) u) (v : Fin k → E') :
    ContDiff ℝ m fun z ↦ TauCeti.mpullback 𝓘(ℝ, E') I u φ z v :=
  (ContinuousAlternatingMap.apply ℝ E' F v).contDiff.comp
    (isSmoothForm_modelSpace_iff.mp (hφ.mpullback hu))

/-- Let `u` be a map from a normed space which is `C^n` at `z`, with `m + 1 ≤ n`, and `φ` a form
which is a `C^m` section at `u z`. Then the pullback `u^*φ` is `C^m` at `z`, as a function into the
space of alternating maps. -/
theorem _root_.ContMDiffAt.contDiffAt_mpullback {φ : RoughForm I M F k} {u : E' → M} {z : E'}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) (u z))
    (hu : ContMDiffAt 𝓘(ℝ, E') I n u z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ (F := E' [⋀^Fin k]→L[ℝ] F) m (TauCeti.mpullback 𝓘(ℝ, E') I u φ) z :=
  (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (s := univ)
    (hφ.mpullback_form hu hmn).contMDiffWithinAt).contDiffAt univ_mem

/-- The pullback of a `C^m` form along a map `u` from a normed space which is `C^(m+1)` at `z` is
`C^m` at `z`, as a function into the space of alternating maps. -/
theorem IsSmoothForm.contDiffAt_mpullback {φ : RoughForm I M F k} (hφ : IsSmoothForm I m φ)
    {u : E' → M} {z : E'} (hu : ContMDiffAt 𝓘(ℝ, E') I (m + 1) u z) :
    ContDiffAt ℝ (F := E' [⋀^Fin k]→L[ℝ] F) m (TauCeti.mpullback 𝓘(ℝ, E') I u φ) z :=
  (hφ.contMDiff _).contDiffAt_mpullback hu le_rfl

/-- For a `C^m` one-form `φ` and a `C^(m+1)` map `u` from a normed space, the form evaluated on the
derivative of `u` along a fixed vector, `z ↦ φ (u z) (du_z v)`, is `C^m`. These are the
coefficients of the pullback `u^*φ`. -/
theorem IsSmoothForm.contDiff_apply_mfderiv {φ : RoughForm I M F 1} (hφ : IsSmoothForm I m φ)
    {u : E' → M} (hu : ContMDiff 𝓘(ℝ, E') I (m + 1) u) (v : E') :
    ContDiff ℝ m fun z ↦ φ (u z) ![mfderiv 𝓘(ℝ, E') I u z v] := by
  convert hφ.contDiff_mpullback_apply hu ![v] using 1
  exact funext fun z ↦ (mpullback_apply_one u φ z v).symm

/-- For a continuous two-form `φ` and a `C¹` map `u` from a normed space, the form evaluated on
the derivatives of `u` along two fixed vectors, `z ↦ φ (u z) (du_z a, du_z b)`, is continuous. -/
theorem IsSmoothForm.continuous_apply_mfderiv {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ)
    {u : E' → M} (hu : ContMDiff 𝓘(ℝ, E') I 1 u) (a b : E') :
    Continuous fun z ↦ φ (u z) ![mfderiv 𝓘(ℝ, E') I u z a, mfderiv 𝓘(ℝ, E') I u z b] :=
  (hφ.continuous_mpullback_apply hu ![a, b]).congr fun z ↦ mpullback_apply_pair u φ z a b

/-- The pullback of a continuous form along a map `u` from a normed space which is `C¹` on an open
set `U`, evaluated on fixed vectors, is continuous on `U`. -/
theorem IsSmoothForm.continuousOn_mpullback_apply {φ : RoughForm I M F k}
    (hφ : IsSmoothForm I 0 φ) {u : E' → M} {U : Set E'} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, E') I 1 u U) (v : Fin k → E') :
    ContinuousOn (fun z ↦ TauCeti.mpullback 𝓘(ℝ, E') I u φ z v) U := by
  -- The derivatives along fixed vectors are continuous tangent fields along `u` on `U`.
  have hv (e : E') : ContMDiffOn 𝓘(ℝ, E') I.tangent 0
      (fun w ↦ TotalSpace.mk' E (u w) (mfderiv 𝓘(ℝ, E') I u w e)) U :=
    contMDiffOn_zero_iff.2 fun z hz ↦
      (((hu.contMDiffAt (hU.mem_nhds hz)).continuousAt_tangentMap le_rfl).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous.continuousAt.comp
          (continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i w ↦ mfderiv 𝓘(ℝ, E') I u w (v i))
    (hφ.contMDiff.comp_contMDiffOn (hu.of_le zero_le_one)) fun i ↦ hv (v i)
  exact ((continuous_snd.comp (Trivial.homeomorphProd M F).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ mpullback_apply u φ z v

/-- For a continuous two-form `φ` and a map `u` from a normed space which is `C¹` on an open set
`U`, the form evaluated on the derivatives of `u` along two fixed vectors,
`z ↦ φ (u z) (du_z a, du_z b)`, is continuous on `U`. -/
theorem IsSmoothForm.continuousOn_apply_mfderiv {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : E' → M} {U : Set E'} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, E') I 1 u U) (a b : E') :
    ContinuousOn (fun z ↦ φ (u z) ![mfderiv 𝓘(ℝ, E') I u z a, mfderiv 𝓘(ℝ, E') I u z b]) U :=
  (hφ.continuousOn_mpullback_apply hU hu ![a, b]).congr fun z _ ↦
    (mpullback_apply_pair u φ z a b).symm

omit [IsManifold I 1 M] [IsManifold I' 1 M'] in
/-- Pulling a form back along a diffeomorphism and then along its inverse returns the form. -/
@[simp]
theorem mpullback_symm_mpullback (hn : n ≠ 0) (φ : M ≃ₘ^n⟮I, I'⟯ M')
    (ω : RoughForm I' M' F k) : mpullback I' I φ.symm (mpullback I I' φ ω) = ω := by
  rw [← mpullback_comp (φ.symm.mdifferentiable hn) (φ.mdifferentiable hn),
    show (φ : M → M') ∘ φ.symm = id from funext φ.apply_symm_apply, mpullback_id]

omit [IsManifold I 1 M] in
/-- Pulling back along the retraction `0 ∘ π` of a vector bundle onto its zero section factors
through the restriction to the zero section. -/
theorem mpullback_zeroSection_comp_proj {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {V : M → Type*} [TopologicalSpace (TotalSpace F' V)] [∀ x, AddCommMonoid (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F' V]
    [VectorBundle ℝ F' V] (ω : RoughForm (I.prod 𝓘(ℝ, F')) (TotalSpace F' V) F k) :
    mpullback (I.prod 𝓘(ℝ, F')) (I.prod 𝓘(ℝ, F')) (zeroSection F' V ∘ TotalSpace.proj) ω =
      mpullback (I.prod 𝓘(ℝ, F')) I (π F' V)
        (mpullback I (I.prod 𝓘(ℝ, F')) (zeroSection F' V) ω) :=
  mpullback_comp ((contMDiff_proj (n := 1) V).mdifferentiable one_ne_zero)
    ((contMDiff_zeroSection (n := 1) ℝ V).mdifferentiable one_ne_zero) ω

namespace SmoothForm

open scoped ContDiff

/-- Pullback along a smooth map, as a linear map on smooth fixed-coefficient forms. -/
def mpullback (f : M → M') (hf : ContMDiff I I' ∞ f) :
    SmoothForm I' M' F k →ₗ[ℝ] SmoothForm I M F k where
  toFun φ := ⟨TauCeti.mpullback (F := F) I I' f φ.val,
    mem_smoothBundleForms.mpr (φ.isSmoothBundleForm.mpullback hf (by simp))⟩
  map_add' φ ψ := Subtype.ext (map_add (TauCeti.mpullback (F := F) I I' f) φ.val ψ.val)
  map_smul' c φ := Subtype.ext (TauCeti.mpullback_smul (F := F) f c φ.val)

/-- The underlying rough form of smooth pullback is rough pullback. -/
@[simp]
theorem coe_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f) (φ : SmoothForm I' M' F k) :
    (mpullback f hf φ).val = TauCeti.mpullback (F := F) I I' f φ.val := (rfl)

/-- Pulling a form back along equal maps gives the same form, whatever the smoothness proofs. -/
theorem mpullback_congr {f g : M → M'} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I' ∞ g)
    (h : f = g) (φ : SmoothForm I' M' F k) : mpullback f hf φ = mpullback g hg φ := by
  subst h
  rfl

/-- Pullback of smooth forms commutes with transport of the degree. -/
theorem mpullback_cast {l : ℕ} (h : k = l) (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F k) :
    mpullback f hf
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I' M' F n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h (mpullback f hf φ) := by
  cases h
  rfl

/-- Evaluation of smooth pullback on tangent vectors. Simplification also obtains this from
`coe_mpullback` and the rough pullback's application law. -/
theorem mpullback_apply (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F k) (x : M) (v : Fin k → TangentSpace I x) :
    (mpullback f hf φ).val x v = φ.val (f x) (fun i ↦ mfderiv I I' f x (v i)) := by
  rw [coe_mpullback, TauCeti.mpullback_apply]

/-- Smooth forms which agree at every point of the image of a smooth map `f` have equal pullbacks
along `f`. -/
theorem mpullback_eq_of_forall_apply_eq (hf : ContMDiff I I' ∞ f) {φ ψ : SmoothForm I' M' F k}
    (h : ∀ x, φ.val (f x) = ψ.val (f x)) : mpullback f hf φ = mpullback f hf ψ :=
  Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [mpullback_apply, mpullback_apply, h x])

/-- The value at `x` of the pullback of a zero-form is its value at the image of `x`. -/
theorem mpullback_apply_zero (f : M → M') (hf : ContMDiff I I' ∞ f) (φ : SmoothForm I' M' F 0)
    (x : M) : (mpullback f hf φ).val x 0 = φ.val (f x) 0 := by
  rw [mpullback_apply]
  exact congrArg _ (Subsingleton.elim _ _)

/-- Evaluation of the smooth pullback of a one-form on a tangent vector `v`: it is the form
evaluated on the image of `v` under the differential. -/
theorem mpullback_apply_one (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F 1) (x : M) (v : TangentSpace I x) :
    (mpullback f hf φ).val x ![v] = φ.val (f x) ![mfderiv I I' f x v] := by
  rw [coe_mpullback, TauCeti.mpullback_apply_one]

/-- **Invariance of a pullback under maps commuting with `f`.** If `ψ` is differentiable at `q`
and `f ∘ ψ = f` near `q`, then the pullback `f^* φ` at `ψ q`, evaluated on the images of the
vectors `v i` under `dψ`, is its value at `q` on `v`. -/
theorem mpullback_apply_mfderiv_of_eventuallyEq (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F k) {ψ : M → M} {q : M} (hψ : MDifferentiableAt I I ψ q)
    (hfψ : f ∘ ψ =ᶠ[𝓝 q] f) (v : Fin k → TangentSpace I q) :
    (mpullback f hf φ).val (ψ q) (fun i ↦ mfderiv I I ψ q (v i)) =
      (mpullback f hf φ).val q v := by
  have hd (i : Fin k) := mfderiv_apply_mfderiv_of_eventuallyEq_comp hfψ
    ((hf (ψ q)).mdifferentiableAt (by simp)) hψ (v i)
  rw [mpullback_apply, mpullback_apply, ← hfψ.self_of_nhds]
  exact congrArg _ (funext hd)

/-- Pullback of smooth forms along a surjective smooth map whose derivatives are all surjective is
injective. -/
theorem mpullback_injective_of_surjective {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hsurj : Function.Surjective f) (hdf : ∀ x, Function.Surjective (mfderiv I I' f x)) :
    Function.Injective (mpullback (F := F) (k := k) f hf) := fun _ _ h ↦
  Subtype.ext <| TauCeti.mpullback_injective_of_surjective hsurj hdf
    (by simpa only [coe_mpullback] using congrArg Subtype.val h)

/-- A pullback equation `mpullback f hf φ' = c • φ` of smooth forms, read at the point `x` as an
equation of the underlying rough forms. -/
theorem mpullback_apply_eq_smul_of_mpullback_eq_smul {hf : ContMDiff I I' ∞ f}
    {φ' : SmoothForm I' M' F k} {φ : SmoothForm I M F k} {c : ℝ}
    (h : mpullback f hf φ' = c • φ) (x : M) :
    TauCeti.mpullback (F := F) I I' f φ'.val x = c • φ.val x := by
  have h := congrFun (congrArg Subtype.val h) x
  rwa [coe_mpullback, SetLike.val_smul, Pi.smul_apply] at h

/-- If the pullback of `φ'` is `c` times `φ` at `x`, then the pullback of `-φ'` is `-c` times `φ`
at `x`. -/
theorem mpullback_neg_apply_eq_neg_smul {hf : ContMDiff I I' ∞ f} {φ' : SmoothForm I' M' F k}
    {φ : SmoothForm I M F k} {x : M} {c : ℝ} (h : (mpullback f hf φ').val x = c • φ.val x) :
    (mpullback f hf (-φ')).val x = -c • φ.val x := by
  rw [map_neg, NegMemClass.coe_neg, Pi.neg_apply, h, neg_smul]

/-- Evaluation of the smooth pullback of a two-form on a pair of tangent vectors. -/
theorem eval₂_mpullback (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' F 2) (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂
        (mpullback f hf φ) x v w =
      SmoothBundleForm.eval₂
        φ
        (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) := by
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
  rw [mpullback_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Evaluation of the pullback along the first projection of a product reads the first
components of the tangent vectors. -/
theorem mpullback_fst_apply (φ : SmoothForm I M F k) (p : M × M')
    (v : Fin k → TangentSpace (I.prod I') p) :
    (mpullback Prod.fst contMDiff_fst φ).val p v =
      φ.val p.1 (fun i ↦ (Manifold.tangentSpaceProdEquiv p (v i)).1) := by
  rw [mpullback_apply, mfderiv_fst]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  -- `ContinuousLinearMap.fst` is the projection of the product.
  rfl

/-- Evaluation of the pullback along the second projection of a product reads the second
components of the tangent vectors. -/
theorem mpullback_snd_apply (φ : SmoothForm I' M' F k) (p : M × M')
    (v : Fin k → TangentSpace (I.prod I') p) :
    (mpullback Prod.snd contMDiff_snd φ).val p v =
      φ.val p.2 (fun i ↦ (Manifold.tangentSpaceProdEquiv p (v i)).2) := by
  rw [mpullback_apply, mfderiv_snd]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  -- `ContinuousLinearMap.snd` is the projection of the product.
  rfl

/-- The coordinate one-form `ds` of `ℝ × M'`, pulled back from the real line along the first
projection, reads the `ℝ`-component of a tangent vector. -/
theorem mpullback_fst_realLineCoordForm_apply (p : ℝ × M')
    (v : TangentSpace (𝓘(ℝ).prod I') p) :
    (mpullback Prod.fst contMDiff_fst realLineCoordForm :
      SmoothForm (𝓘(ℝ).prod I') (ℝ × M') ℝ 1).val p ![v] =
      NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
  rw [mpullback_fst_apply, realLineCoordForm_apply]
  simp [NormedSpace.fromTangentSpace_apply]

/-- The pullback of a two-form along the first projection of a product, evaluated on two tangent
vectors, reads their first components. -/
theorem eval₂_mpullback_fst (φ : SmoothForm I M F 2) (p : M × M')
    (v w : TangentSpace (I.prod I') p) :
    SmoothBundleForm.eval₂ (mpullback Prod.fst contMDiff_fst φ) p v w =
      SmoothBundleForm.eval₂ φ p.1 (Manifold.tangentSpaceProdEquiv p v).1
        (Manifold.tangentSpaceProdEquiv p w).1 := by
  rw [eval₂_mpullback, mfderiv_fst]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  -- `ContinuousLinearMap.fst` is the projection of the product.
  rfl

/-- The pullback of a two-form along the second projection of a product, evaluated on two tangent
vectors, reads their second components. -/
theorem eval₂_mpullback_snd (φ : SmoothForm I' M' F 2) (p : M × M')
    (v w : TangentSpace (I.prod I') p) :
    SmoothBundleForm.eval₂ (mpullback Prod.snd contMDiff_snd φ) p v w =
      SmoothBundleForm.eval₂ φ p.2 (Manifold.tangentSpaceProdEquiv p v).2
        (Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [eval₂_mpullback, mfderiv_snd]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  -- `ContinuousLinearMap.snd` is the projection of the product.
  rfl

/-- **Pullback along a graph.** Along the graph `y ↦ (y, f y)` of a map `f` differentiable at
`x`, the form `pr₁^*α - pr₂^*β` on `M × M'` pulls back at `x` to `α - f^*β`. -/
theorem mpullback_graph_mpullback_fst_sub_mpullback_snd (α : SmoothForm I M F k)
    (β : SmoothForm I' M' F k) (hf : MDifferentiableAt I I' f x) :
    TauCeti.mpullback I (I.prod I') (fun y ↦ (y, f y))
        (mpullback Prod.fst contMDiff_fst α - mpullback Prod.snd contMDiff_snd β).val x =
      α.val x - TauCeti.mpullback I I' f β.val x := by
  have hd : mfderiv I (I.prod I') (fun y ↦ (y, f y)) x =
      (ContinuousLinearMap.id ℝ _).prod (mfderiv I I' f x) := by
    rw [← mfderiv_id]
    exact mfderiv_prodMk mdifferentiableAt_id hf
  rw [Submodule.coe_sub, coe_mpullback, coe_mpullback]
  ext v
  simp only [TauCeti.mpullback_apply, Pi.sub_apply, _root_.sub_apply, hd,
    mfderiv_fst, mfderiv_snd]
  -- The two projections of `(v, df v)` are `v` and `df v`.
  rfl

/-- Pullback by the identity is the identity linear map. -/
@[simp]
theorem mpullback_id :
    mpullback (I := I) (I' := I) (M := M) (F := F) (k := k) id contMDiff_id = LinearMap.id := by
  ext φ : 1
  apply Subtype.ext
  simp only [coe_mpullback, LinearMap.id_apply, TauCeti.mpullback_id]

/-- Pullback by the identity diffeomorphism leaves every form unchanged. -/
theorem mpullback_refl (φ : SmoothForm I M F k) :
    mpullback (Diffeomorph.refl I M ∞) (Diffeomorph.refl I M ∞).contMDiff φ = φ :=
  -- The identity diffeomorphism is the identity map, whose pullback is the identity.
  LinearMap.congr_fun mpullback_id φ

variable {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] [TopologicalSpace M''] [ChartedSpace H'' M'']
  {I'' : ModelWithCorners ℝ E'' H''} [IsManifold I'' 1 M'']

/-- Pullback reverses composition of smooth maps. -/
theorem mpullback_comp (f : M → M') (g : M' → M'')
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I'' ∞ g) :
    mpullback (F := F) (k := k) (g ∘ f) (hg.comp hf) =
      (mpullback f hf).comp (mpullback g hg) := by
  ext φ : 1
  apply Subtype.ext
  simp only [coe_mpullback, LinearMap.comp_apply]
  exact TauCeti.mpullback_comp (F := F)
    (hf.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)) φ.val

/-- Pulling a form back along `g` and then along `f` is pulling it back along `g ∘ f`. -/
theorem mpullback_mpullback (f : M → M') (g : M' → M'') (hf : ContMDiff I I' ∞ f)
    (hg : ContMDiff I' I'' ∞ g) (β : SmoothForm I'' M'' F k) :
    mpullback f hf (mpullback g hg β) = mpullback (g ∘ f) (hg.comp hf) β :=
  (LinearMap.congr_fun (mpullback_comp f g hf hg) β).symm

/-- Let `g = Φ ∘ f` with `f` and `g` smooth and `Φ` differentiable at the points `f x`. If `Φ` pulls
`τ` back to `σ` at these points, then `g` pulls `τ` back to the pullback of `σ` along `f`. For
instance, `Φ` may be a partial diffeomorphism whose source contains the image of `f`. -/
theorem mpullback_eq_mpullback_of_comp_eq {f : M → M'} {g : M → M''} {Φ : M' → M''}
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I I'' ∞ g)
    (hΦ : ∀ x, MDifferentiableAt I' I'' Φ (f x)) (hcomp : g = Φ ∘ f)
    {σ : SmoothForm I' M' F k} {τ : SmoothForm I'' M'' F k}
    (h : ∀ x, TauCeti.mpullback I' I'' Φ τ.val (f x) = σ.val (f x)) :
    mpullback g hg τ = mpullback f hf σ := by
  subst hcomp
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [coe_mpullback, coe_mpullback, mpullback_comp_at (hf.mdifferentiable (by simp) x) (hΦ x)]
  exact mpullback_apply_congr (h x)

/-- The pullback of a two-form along a map `f : M × M' → M''`, evaluated on two horizontal vectors
`(v, 0)` and `(w, 0)` at `p`, is the form evaluated on the images of `v` and `w` under the
differential of the slice `x ↦ f (x, p.2)`. -/
theorem eval₂_mpullback_prod_left (f : M × M' → M'') (hf : ContMDiff (I.prod I') I'' ∞ f)
    (φ : SmoothForm I'' M'' F 2) (p : M × M') (v w : TangentSpace I p.1) :
    SmoothBundleForm.eval₂ (mpullback f hf φ) p (v, 0) (w, 0) =
      SmoothBundleForm.eval₂ φ (f p) (mfderiv I I'' (fun x ↦ f (x, p.2)) p.1 v)
        (mfderiv I I'' (fun x ↦ f (x, p.2)) p.1 w) := by
  have hd (u : TangentSpace I p.1) := MDifferentiableAt.mfderiv_apply_inl_eq_of_eventuallyEq
    (hf.mdifferentiable (by simp) p) .rfl u
  exact (eval₂_mpullback _ _ _ _ _ _).trans (congrArg₂ _ (hd v) (hd w))

/-- The pullback of a two-form along a map `f : M × M' → M''`, evaluated on two vertical vectors
`(0, v)` and `(0, w)` at `p`, is the form evaluated on the images of `v` and `w` under the
differential of the slice `y ↦ f (p.1, y)`. -/
theorem eval₂_mpullback_prod_right (f : M × M' → M'') (hf : ContMDiff (I.prod I') I'' ∞ f)
    (φ : SmoothForm I'' M'' F 2) (p : M × M') (v w : TangentSpace I' p.2) :
    SmoothBundleForm.eval₂ (mpullback f hf φ) p (0, v) (0, w) =
      SmoothBundleForm.eval₂ φ (f p) (mfderiv I' I'' (fun y ↦ f (p.1, y)) p.2 v)
        (mfderiv I' I'' (fun y ↦ f (p.1, y)) p.2 w) := by
  have hd (u : TangentSpace I' p.2) := MDifferentiableAt.mfderiv_uncurry_apply_zero_mk
    (f := Function.curry f) (hf.mdifferentiable (by simp) p) u
  exact (eval₂_mpullback _ _ _ _ _ _).trans (congrArg₂ _ (hd v) (hd w))

variable {E''' H''' M''' : Type*} [NormedAddCommGroup E'''] [NormedSpace ℝ E''']
  [TopologicalSpace H'''] [TopologicalSpace M'''] [ChartedSpace H''' M''']
  {I''' : ModelWithCorners ℝ E''' H'''} [IsManifold I''' 1 M''']

/-- Pulling a form back along the two sides of a commuting square of smooth maps gives the same
form. -/
theorem mpullback_mpullback_of_comp_eq {f : M → M'} {g : M' → M''} {f' : M → M'''}
    {g' : M''' → M''} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I'' ∞ g)
    (hf' : ContMDiff I I''' ∞ f') (hg' : ContMDiff I''' I'' ∞ g') (hcomp : g ∘ f = g' ∘ f')
    (β : SmoothForm I'' M'' F k) :
    mpullback f hf (mpullback g hg β) = mpullback f' hf' (mpullback g' hg' β) := by
  simp only [mpullback_mpullback, hcomp]

/-- Pulling back along a product map `Prod.map f g` a form pulled back along the first projection
is pulling it back along `f` and then along the first projection. -/
@[simp]
theorem mpullback_prodMap_mpullback_fst {f : M → M''} {g : M' → M'''}
    (hf : ContMDiff I I'' ∞ f) (hg : ContMDiff I' I''' ∞ g) (α : SmoothForm I'' M'' F k) :
    mpullback (Prod.map f g) (hf.prodMap hg) (mpullback Prod.fst contMDiff_fst α) =
      mpullback Prod.fst contMDiff_fst (mpullback f hf α) :=
  mpullback_mpullback_of_comp_eq _ _ _ _ (Prod.map_fst' f g) α

/-- Pulling back along a product map `Prod.map f g` a form pulled back along the second projection
is pulling it back along `g` and then along the second projection. -/
@[simp]
theorem mpullback_prodMap_mpullback_snd {f : M → M''} {g : M' → M'''}
    (hf : ContMDiff I I'' ∞ f) (hg : ContMDiff I' I''' ∞ g) (β : SmoothForm I''' M''' F k) :
    mpullback (Prod.map f g) (hf.prodMap hg) (mpullback Prod.snd contMDiff_snd β) =
      mpullback Prod.snd contMDiff_snd (mpullback g hg β) :=
  mpullback_mpullback_of_comp_eq _ _ _ _ (Prod.map_snd' f g) β

/-- Restricting a smooth form on `M` to an open subset does not change its value at any point. -/
theorem coe_mpullback_subtype_val_apply {U : TopologicalSpace.Opens M} (σ : SmoothForm I M F k)
    (x : U) : (mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).val x = σ.val x := by
  rw [coe_mpullback, TauCeti.mpullback_subtype_val_apply]

/-- **Restricted smooth pullback laws.** Let `f : U → V` be the restriction of a smooth map
`A : M → M'` to open subsets, that is `Subtype.val ∘ f = A ∘ Subtype.val`. If `A` pulls the smooth
form `φ` back to `ψ`, then `f` pulls the restriction of `φ` to `V` back to the restriction of `ψ`
to `U`. -/
theorem mpullback_mpullback_subtype_val_of_comp_eq {U : TopologicalSpace.Opens M}
    {V : TopologicalSpace.Opens M'} {f : U → V} {A : M → M'} {hA : ContMDiff I I' ∞ A}
    (hcomp : Subtype.val ∘ f = A ∘ Subtype.val) {φ : SmoothForm I' M' F k}
    {ψ : SmoothForm I M F k} (h : mpullback A hA φ = ψ) :
    TauCeti.mpullback (F := F) I I' f (TauCeti.mpullback I' I' (Subtype.val : V → M') φ.val) =
      TauCeti.mpullback (F := F) I I (Subtype.val : U → M) ψ.val := by
  rw [TauCeti.mpullback_mpullback_subtype_val_of_comp_eq hcomp, ← h, coe_mpullback]

/-- Smooth vector-valued zero-forms on an open partition glue to a global smooth zero-form whose
restriction to each piece is the prescribed form. -/
theorem exists_zeroForm_mpullback_eq_of_partition {U : M → TopologicalSpace.Opens M}
    (hx : ∀ x, x ∈ U x) (hU : ∀ {x y}, y ∈ U x → U y = U x)
    (f : (V : Set.range U) → SmoothForm I V.val F 0) :
    ∃ σ : SmoothForm I M F 0, ∀ x,
      mpullback (Subtype.val : U x → M) contMDiff_subtypeVal σ = f ⟨U x, ⟨x, rfl⟩⟩ := by
  let C (x : M) : Set.range U := ⟨U x, ⟨x, rfl⟩⟩
  let g (x : M) (y : U x) := (f (C x)).val y 0
  have hg (i j x : M) (hi : x ∈ U i) (hj : x ∈ U j) :
      g i ⟨x, hi⟩ = g j ⟨x, hj⟩ := by
    have hij : C i = C j := Subtype.ext ((hU hi).symm.trans (hU hj))
    have heval (V W : Set.range U) (h : V = W) (v : V.val) (w : W.val)
        (hvw : (v : M) = w) : (f V).val v 0 = (f W).val w 0 := by
      subst W
      obtain rfl : v = w := Subtype.ext hvw
      rfl
    exact heval _ _ hij _ _ rfl
  have hcover : ⋃ x, (U x : Set M) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩
  let u := Set.liftCover (fun x ↦ (U x : Set M)) g hg hcover
  have heq (x : M) (y : U x) : u y = (f (C x)).val y 0 :=
    Set.liftCover_coe (S := fun x ↦ (U x : Set M)) (f := g) (hf := hg) (hS := hcover) y
  have hu : ContMDiff I 𝓘(ℝ, F) ∞ u := by
    intro x
    let y : U x := ⟨x, hx x⟩
    apply (contMDiffAt_subtype_iff (x := y)).1
    exact (contMDiff_apply_zero (f (C x)) y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ heq x z)
  let σ := ofFunction (I := I) ⟨u, hu⟩
  refine ⟨σ, fun x ↦ ?_⟩
  apply Subtype.ext
  funext z
  rw [coe_mpullback_subtype_val_apply]
  ext v
  rw [Subsingleton.elim v 0]
  exact (congrFun (ofFunction_apply_zero ⟨u, hu⟩) z).trans (heq x z)

/-- Let `Φ : M → M'` be a smooth map which restricts on an open subset `U` of `M` to a smooth map
`Ψ` into an open subset `V` of `M'`. If `Ψ` pulls the restriction of `σ₁` to `V` back to that of
`σ₀` to `U` near a set `K ⊆ U`, then `Φ` pulls `σ₁` back to `σ₀` near the image of `K` in `M`. -/
theorem eventually_mpullback_eq_of_subtype_val_comp_eq {U : TopologicalSpace.Opens M}
    {V : TopologicalSpace.Opens M'} {Φ : M → M'} {Ψ : U → V} (hΦ : ContMDiff I I' ∞ Φ)
    (hΨ : ContMDiff I I' ∞ Ψ) (hcomp : Φ ∘ (Subtype.val : U → M) = Subtype.val ∘ Ψ)
    {σ₀ : SmoothForm I M F k} {σ₁ : SmoothForm I' M' F k} {K : Set U}
    (h : ∀ᶠ x in 𝓝ˢ K, (mpullback Ψ hΨ (mpullback (Subtype.val : V → M') contMDiff_subtypeVal
      σ₁)).val x = (mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ₀).val x) :
    ∀ᶠ x in 𝓝ˢ (Subtype.val '' K), (mpullback Φ hΦ σ₁).val x = σ₀.val x := by
  obtain ⟨W, ⟨hW, hKW⟩, hWΨ⟩ := (hasBasis_nhdsSet K).mem_iff.1 h
  refine mem_of_superset ((U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hW).mem_nhdsSet.2
    (image_mono hKW)) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_ofPred_eq, ← coe_mpullback_subtype_val_apply,
    mpullback_mpullback_of_comp_eq _ _ hΨ contMDiff_subtypeVal hcomp]
  exact (hWΨ hz).trans (coe_mpullback_subtype_val_apply σ₀ z)

/-- Pulling a smooth form back along a map `f` restricted to an open subset `U` evaluates tangent
vectors at `x ∈ U` through the differential of `f` itself. -/
theorem mpullback_comp_subtypeVal_apply {U : TopologicalSpace.Opens M} {f : M → M'}
    (hf : ContMDiff I I' ∞ (f ∘ (Subtype.val : U → M))) (φ : SmoothForm I' M' F k) (x : U)
    (v : Fin k → TangentSpace I x) :
    (mpullback _ hf φ).val x v = φ.val (f x) (fun i ↦ mfderiv I I' f x (v i)) := by
  rw [mpullback_apply]
  exact congrArg (φ.val (f x)) (funext fun i ↦ Manifold.mfderiv_comp_subtype_val_apply (v i))

/-- The pullback of a smooth form along a map `f` restricted to an open subset `U` is, at `x ∈ U`,
the rough pullback of the form along `f` itself at `x`. -/
theorem coe_mpullback_comp_subtypeVal_apply {U : TopologicalSpace.Opens M} {f : M → M'}
    (hf : ContMDiff I I' ∞ (f ∘ (Subtype.val : U → M))) (φ : SmoothForm I' M' F k) (x : U) :
    (mpullback _ hf φ).val x = TauCeti.mpullback (F := F) I I' f φ.val x := by
  rw [coe_mpullback]
  exact TauCeti.mpullback_comp_subtype_val_apply (I := I) (V := F) f φ.val x

/-- **First-order data on an open subset: the values.** Let `f : M → M'` be smooth on an open
subset `U` of `M`, and let `y ∈ U` with `β(df_y v) = c α(v)` for every tangent vector `v`. Then
the pullback of `β` along the restriction of `f` to `U` is `c` times the restriction of `α`
at `y`. -/
theorem coe_mpullback_comp_subtypeVal_apply_eq_smul {U : TopologicalSpace.Opens M} {f : M → M'}
    (hf : ContMDiff I I' ∞ (f ∘ (Subtype.val : U → M))) {α : SmoothForm I M ℝ 1}
    {β : SmoothForm I' M' ℝ 1} {y : U} {c : ℝ}
    (h : ∀ v : TangentSpace I (y : M), β.val (f y) ![mfderiv I I' f y v] = c * α.val y ![v]) :
    (mpullback _ hf β).val y =
      c • (mpullback (Subtype.val : U → M) contMDiff_subtypeVal α).val y := by
  rw [coe_mpullback_comp_subtypeVal_apply, coe_mpullback_subtype_val_apply]
  ext u
  have hu : u = ![u 0] := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  rw [hu, TauCeti.mpullback_apply_one, h]
  -- Both sides are `c * α_y (u 0)`, read on the tangent spaces of `U` and of `M`.
  rfl

/-- Pullback along a smooth map with a smooth right inverse is injective. -/
theorem mpullback_injective_of_rightInverse {f : M → M'} {g : M' → M}
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g) (hfg : Function.RightInverse g f) :
    Function.Injective (mpullback (F := F) (k := k) f hf) := by
  refine Function.LeftInverse.injective (g := mpullback g hg) fun φ ↦ ?_
  rw [mpullback_mpullback]
  simp only [hfg.comp_eq_id, mpullback_id, LinearMap.id_apply]

/-- Pullback along the projection of a smooth vector bundle is injective: the zero section is a
smooth right inverse of the projection. -/
theorem mpullback_proj_injective {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {V : M → Type*} [TopologicalSpace (TotalSpace F' V)] [∀ x, AddCommMonoid (V x)]
    [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F' V]
    [VectorBundle ℝ F' V] [IsManifold (I.prod 𝓘(ℝ, F')) 1 (TotalSpace F' V)] :
    Function.Injective
      (mpullback (I := I.prod 𝓘(ℝ, F')) (I' := I) (F := F) (k := k) (π F' V) (contMDiff_proj V)) :=
  mpullback_injective_of_rightInverse _ (contMDiff_zeroSection ℝ V) fun _ ↦ rfl

/-- Pullback along the second projection `M × M' → M'` is injective when `M` is nonempty: any
slice `y ↦ (x, y)` is a smooth right inverse of the projection. -/
theorem mpullback_snd_injective [Nonempty M] :
    Function.Injective (mpullback (I := I.prod I') (F := F) (k := k) (Prod.snd : M × M' → M')
      contMDiff_snd) :=
  mpullback_injective_of_rightInverse _ (g := Prod.mk (Classical.arbitrary M))
    (contMDiff_const.prodMk contMDiff_id) fun _ ↦ rfl

/-- If a diffeomorphism `φ` pulls `β` back to `α`, then its inverse pulls `α` back to `β`. -/
theorem mpullback_symm_eq_of_mpullback_eq {φ : M ≃ₘ⟮I, I'⟯ M'} {α : SmoothForm I M F k}
    {β : SmoothForm I' M' F k} (h : mpullback φ φ.contMDiff β = α) :
    mpullback φ.symm φ.symm.contMDiff α = β := by
  rw [← h, mpullback_mpullback]
  have hid : ⇑φ ∘ ⇑φ.symm = id := funext φ.apply_symm_apply
  simp only [hid, mpullback_id, LinearMap.id_apply]

/-- Pulling a form back along the inverse of a diffeomorphism `φ` and then along `φ` gives the form
back. -/
@[simp]
theorem mpullback_mpullback_symm (φ : M ≃ₘ⟮I, I'⟯ M') (β : SmoothForm I M F k) :
    mpullback φ φ.contMDiff (mpullback φ.symm φ.symm.contMDiff β) = β :=
  mpullback_symm_eq_of_mpullback_eq (φ := φ.symm) rfl

/-- Pulling a form back along a diffeomorphism `φ` and then along its inverse gives the form back.
-/
@[simp]
theorem mpullback_symm_mpullback (φ : M ≃ₘ⟮I, I'⟯ M') (β : SmoothForm I' M' F k) :
    mpullback φ.symm φ.symm.contMDiff (mpullback φ φ.contMDiff β) = β :=
  mpullback_symm_eq_of_mpullback_eq rfl

/-- A form invariant under pullback by a smooth self-map `f` is invariant under pullback by every
iterate `f^[n]`. -/
theorem mpullback_iterate_eq_self {f : M → M} (hf : ContMDiff I I ∞ f) {β : SmoothForm I M F k}
    (hβ : mpullback f hf β = β) (n : ℕ) : mpullback f^[n] (hf.iterate n) β = β := by
  induction n with
  | zero => exact LinearMap.congr_fun mpullback_id β
  | succ n ih =>
    -- `f^[n + 1]` is `f ∘ f^[n]` by definition of `Nat.iterate`.
    calc mpullback f^[n + 1] (hf.iterate (n + 1)) β
        = mpullback f^[n] (hf.iterate n) (mpullback f hf β) :=
          (mpullback_mpullback f^[n] f (hf.iterate n) hf β).symm
      _ = β := by rw [hβ, ih]

/-- Pullback along a composite of diffeomorphisms is the composite of the pullbacks. -/
theorem mpullback_trans (φ : M ≃ₘ⟮I, I'⟯ M') (ψ : M' ≃ₘ⟮I', I''⟯ M'')
    (γ : SmoothForm I'' M'' F k) :
    mpullback (φ.trans ψ) (φ.trans ψ).contMDiff γ =
      mpullback φ φ.contMDiff (mpullback ψ ψ.contMDiff γ) := by
  rw [← LinearMap.comp_apply, ← mpullback_comp]
  rfl

/-- Pullback along a diffeomorphism `φ` transports pointwise proportionality: at `x`, the
pullback of `α` is `c` times the pullback of `β` exactly when `α` is `c` times `β` at `φ x`. -/
theorem mpullback_apply_eq_smul_iff (φ : M ≃ₘ⟮I, I'⟯ M') (α β : SmoothForm I' M' F k) (c : ℝ)
    (x : M) :
    (mpullback φ φ.contMDiff α).val x = c • (mpullback φ φ.contMDiff β).val x ↔
      α.val (φ x) = c • β.val (φ x) := by
  rw [coe_mpullback, coe_mpullback, ← Pi.smul_apply, ← TauCeti.mpullback_smul]
  exact TauCeti.mpullback_apply_eq_mpullback_apply_iff
    (φ.isInvertible_mfderiv (n := ∞) (by simp) (x := x)).surjective

/-- The **stabilizer** of a smooth form `σ` in the diffeomorphism group of `M`: the smooth
diffeomorphisms `φ` with `φ^* σ = σ`. For a symplectic form `ω` this is the group of
symplectomorphisms `Symp(M, ω)`, and for a volume form the group of volume-preserving
diffeomorphisms. -/
def diffeomorphStabilizer (σ : SmoothForm I M F k) : Subgroup (M ≃ₘ⟮I, I⟯ M) where
  carrier := {φ | mpullback φ φ.contMDiff σ = σ}
  one_mem' := by simp [Diffeomorph.coe_one]
  mul_mem' := fun {φ ψ} hφ hψ ↦ by
    simp only [Set.mem_ofPred_eq, Diffeomorph.coe_mul] at hφ hψ ⊢
    rw [mpullback_comp ψ φ ψ.contMDiff φ.contMDiff, LinearMap.comp_apply, hφ, hψ]
  inv_mem' := fun {φ} hφ ↦ by
    simp only [Set.mem_ofPred_eq, Diffeomorph.coe_inv] at hφ ⊢
    exact mpullback_symm_eq_of_mpullback_eq hφ

/-- A diffeomorphism lies in the stabilizer of `σ` exactly when it pulls `σ` back to itself. -/
@[simp]
theorem mem_diffeomorphStabilizer {σ : SmoothForm I M F k} {φ : M ≃ₘ⟮I, I⟯ M} :
    φ ∈ diffeomorphStabilizer σ ↔ mpullback φ φ.contMDiff σ = σ :=
  Iff.rfl

/-- A diffeomorphism preserves a smooth form exactly when it preserves its value at every point:
`(φ^* σ)_x = σ_x` for all `x`. -/
theorem mem_diffeomorphStabilizer_iff_forall {σ : SmoothForm I M F k} {φ : M ≃ₘ⟮I, I⟯ M} :
    φ ∈ diffeomorphStabilizer σ ↔ ∀ x, TauCeti.mpullback I I φ σ.val x = σ.val x := by
  rw [mem_diffeomorphStabilizer, Subtype.ext_iff, coe_mpullback, funext_iff]

/-- **Naturality of stabilizers.** If a smooth map `g` intertwines two diffeomorphisms,
`g ∘ f' = f ∘ g`, and `f` preserves `σ`, then `f'` preserves the pullback `g^* σ`. -/
theorem mem_diffeomorphStabilizer_mpullback_of_semiconj {σ : SmoothForm I M F k} {g : M' → M}
    (hg : ContMDiff I' I ∞ g) {f' : M' ≃ₘ⟮I', I'⟯ M'} {f : M ≃ₘ⟮I, I⟯ M}
    (h : Function.Semiconj g f' f) (hf : f ∈ diffeomorphStabilizer σ) :
    f' ∈ diffeomorphStabilizer (mpullback g hg σ) := by
  rw [mem_diffeomorphStabilizer] at hf ⊢
  rw [mpullback_mpullback_of_comp_eq f'.contMDiff hg hg f.contMDiff h.comp_eq, hf]

/-- A diffeomorphism preserving a two-form `τ` preserves its values on pushed-forward tangent
vectors: `τ(dφ a, dφ b) = τ(a, b)`. -/
theorem eval₂_mfderiv_of_mem_diffeomorphStabilizer {τ : SmoothForm I M F 2}
    {φ : M ≃ₘ⟮I, I⟯ M} (hφ : φ ∈ diffeomorphStabilizer τ) (x : M) (a b : TangentSpace I x) :
    SmoothBundleForm.eval₂ τ (φ x) (mfderiv I I φ x a) (mfderiv I I φ x b) =
      SmoothBundleForm.eval₂ τ x a b := by
  rw [← eval₂_mpullback φ φ.contMDiff, mem_diffeomorphStabilizer.1 hφ]

/-- A diffeomorphism preserving a two-form `τ` moves a pushed-forward first argument back across
`dφ`: `τ(dφ a, v) = τ(a, d(φ⁻¹) v)`. -/
theorem eval₂_mfderiv_left_of_mem_diffeomorphStabilizer {τ : SmoothForm I M F 2}
    {φ : M ≃ₘ⟮I, I⟯ M} (hφ : φ ∈ diffeomorphStabilizer τ) (x : M) (a : TangentSpace I x)
    (v : TangentSpace I (φ x)) :
    SmoothBundleForm.eval₂ τ (φ x) (mfderiv I I φ x a) v =
      SmoothBundleForm.eval₂ τ x a (mfderiv I I φ.symm (φ x) v) := by
  conv_lhs => rw [← φ.mfderiv_apply_mfderiv_symm_apply (by simp) x v]
  exact eval₂_mfderiv_of_mem_diffeomorphStabilizer hφ x a _

/-- A smooth form preserved by a diffeomorphism `φ` is preserved by every integer power of `φ`. -/
theorem mpullback_zpow_eq_self {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothForm I M F k}
    (hσ : mpullback φ φ.contMDiff σ = σ) (j : ℤ) : mpullback ⇑(φ ^ j) (φ ^ j).contMDiff σ = σ :=
  (diffeomorphStabilizer σ).zpow_mem (x := φ) hσ j

variable {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k l : ℕ}

/-- Smooth pullback is a homomorphism for every fixed continuous coefficient pairing. -/
theorem mpullback_wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (f : M → M')
    (hf : ContMDiff I I' ∞ f) (φ : SmoothForm I' M' F₁ k) (ψ : SmoothForm I' M' F₂ l) :
    mpullback (F := F₃) (k := k + l) f hf (SmoothForm.wedgeWith μ φ ψ) =
      SmoothForm.wedgeWith μ
        (mpullback (F := F₁) (k := k) f hf φ)
        (mpullback (F := F₂) (k := l) f hf ψ) := by
  apply Subtype.ext
  simp only [coe_mpullback, SmoothForm.coe_wedgeWith]
  exact TauCeti.mpullback_wedgeWith μ f φ.val ψ.val

/-- Smooth real-valued pullback is a homomorphism for the usual wedge. -/
theorem mpullback_wedge (f : M → M') (hf : ContMDiff I I' ∞ f)
    (φ : SmoothForm I' M' ℝ k) (ψ : SmoothForm I' M' ℝ l) :
    mpullback (k := k + l) f hf (SmoothForm.wedge φ ψ) =
      SmoothForm.wedge (mpullback (k := k) f hf φ) (mpullback (k := l) f hf ψ) := by
  simpa only [SmoothForm.wedge_def] using
    mpullback_wedgeWith (ContinuousLinearMap.mul ℝ ℝ) f hf φ ψ

omit [IsManifold I 1 M] in
/-- Pullback along any map commutes with wedge powers pointwise: at each point, the rough pullback
of `φ ^ m` is the `m`-th wedge power of the value of the pullback of `φ`. No smoothness of the map
is needed. -/
theorem _root_.TauCeti.mpullback_wedgePow_apply (f : M → M') (φ : SmoothForm I' M' ℝ k) (m : ℕ)
    (x : M) :
    TauCeti.mpullback I I' f (φ.wedgePow m).val x =
      (TauCeti.mpullback I I' f φ.val x).wedgePow m := by
  -- At each point, the pullback is precomposition with the differential `df_x`.
  have hx : TauCeti.mpullback I I' f φ.val x =
      (φ.val (f x)).compContinuousLinearMap (mfderiv I I' f x) := by
    ext w
    rw [TauCeti.mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def]
  ext v
  rw [TauCeti.mpullback_apply, wedgePow_apply, hx,
    ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

/-- Smooth real-valued pullback commutes with wedge powers: `f^* (φ ^ m) = (f^* φ) ^ m`. -/
theorem mpullback_wedgePow (f : M → M') (hf : ContMDiff I I' ∞ f) (φ : SmoothForm I' M' ℝ k)
    (m : ℕ) : mpullback f hf (φ.wedgePow m) = (mpullback f hf φ).wedgePow m :=
  Subtype.ext (funext fun x ↦ by
    rw [coe_mpullback, TauCeti.mpullback_wedgePow_apply, wedgePow_apply, coe_mpullback])

/-- A product map `Prod.map f g` pulls the wedge of a form pulled back from the first factor and a
form pulled back from the second factor back to the wedge of their pullbacks along `f` and `g`. -/
@[simp]
theorem mpullback_prodMap_wedge_mpullback_fst_snd {f : M → M''} {g : M' → M'''}
    (hf : ContMDiff I I'' ∞ f) (hg : ContMDiff I' I''' ∞ g) (α : SmoothForm I'' M'' ℝ k)
    (β : SmoothForm I''' M''' ℝ l) :
    mpullback (k := k + l) (Prod.map f g) (hf.prodMap hg)
        (SmoothForm.wedge (mpullback Prod.fst contMDiff_fst α)
          (mpullback Prod.snd contMDiff_snd β)) =
      SmoothForm.wedge (mpullback Prod.fst contMDiff_fst (mpullback f hf α))
        (mpullback Prod.snd contMDiff_snd (mpullback g hg β)) := by
  rw [mpullback_wedge, mpullback_prodMap_mpullback_fst hf hg, mpullback_prodMap_mpullback_snd hf hg]

/-- **The wedge of pullbacks from the two factors on a block frame.** On a tangent frame of
`M × M'` whose first `k` vectors `(u i, 0)` are tangent to the first factor and whose last `l`
vectors `(0, w j)` are tangent to the second, `pr₁^* α ∧ pr₂^* β` takes the value `α u * β w`. -/
theorem wedge_mpullback_fst_snd_apply_append (α : SmoothForm I M ℝ k) (β : SmoothForm I' M' ℝ l)
    (q : M × M') (u : Fin k → TangentSpace I q.1) (w : Fin l → TangentSpace I' q.2) :
    (SmoothForm.wedge (mpullback Prod.fst contMDiff_fst α)
        (mpullback Prod.snd contMDiff_snd β)).val q
      (Fin.append (fun i ↦ ((u i, 0) : E × E')) fun j ↦ ((0, w j) : E × E')) =
      α.val q.1 u * β.val q.2 w := by
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  refine (ContinuousAlternatingMap.pairedWedge_apply_append_of_forall _ _ _ _ _ _
    fun y i j ↦ ?_).trans ?_
  · -- The second factor vanishes on a frame containing a vector tangent to the first factor.
    exact (mpullback_snd_apply _ q _).trans
      (ContinuousAlternatingMap.map_coord_zero _ j
        ((congrArg Prod.snd (Manifold.tangentSpaceProdEquiv_apply q _)).trans
          (congrArg Prod.snd (Function.update_self j _ y))))
  · rw [ContinuousLinearMap.mul_apply']
    refine (congrArg₂ (· * ·) (mpullback_fst_apply _ q _) (mpullback_snd_apply _ q _)).trans ?_
    exact congrArg₂ (fun u w ↦ α.val q.1 u * β.val q.2 w)
      (funext fun i ↦ congrArg Prod.fst (Manifold.tangentSpaceProdEquiv_apply q _))
      (funext fun j ↦ congrArg Prod.snd (Manifold.tangentSpaceProdEquiv_apply q _))

end SmoothForm

end TauCeti

namespace TauCeti.SmoothForm

open Function TopologicalSpace
open scoped ContDiff

variable {E H M F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {U : ι → Opens M}

/-- A smooth form on an open set covered by the opens `U i` is determined by its restrictions
to the members of the cover. -/
theorem injective_pi_mpullback_inclusion {W : Opens M} (hU : ∀ i, U i ≤ W)
    (hcov : ∀ x : W, ∃ i, (x : M) ∈ U i) :
    Function.Injective (LinearMap.pi fun i ↦ mpullback (I := I) (I' := I) (F := F) (k := k)
      (Opens.inclusion (hU i)) (contMDiff_inclusion (hU i))) := by
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ Subtype.ext (funext fun x ↦ ?_)
  obtain ⟨i, hi⟩ := hcov x
  have h := congrFun (congrArg Subtype.val (congrFun hφ i)) (⟨x, hi⟩ : U i)
  simp only [LinearMap.pi_apply, coe_mpullback, mpullback_inclusion_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply] at h ⊢
  exact h

/-- A smooth form on a union of open sets is determined by its restrictions to the members. -/
theorem injective_pi_mpullback_inclusion_iSup :
    Function.Injective (LinearMap.pi fun i ↦ mpullback (I := I) (I' := I) (F := F) (k := k)
      (Opens.inclusion (le_iSup U i)) (contMDiff_inclusion _)) :=
  injective_pi_mpullback_inclusion (fun i ↦ le_iSup U i) (fun x ↦ Opens.mem_iSup.mp x.property)

/-- Smooth forms on an open cover that agree pointwise on overlaps glue to a smooth form on the
covered open set. Restriction of the glued form recovers each given form. -/
theorem exists_glue_of_apply_eq {E H M F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {W : Opens M} {U : ι → Opens M} (hU : ∀ i, U i ≤ W)
    (hcov : ∀ x : W, ∃ i, (x : M) ∈ U i)
    (α : ∀ i, SmoothForm I (U i) F k)
    (hα : ∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j),
      (α i).val ⟨x, hi⟩ = (α j).val ⟨x, hj⟩) :
    ∃ β : SmoothForm I W F k, ∀ i,
      mpullback (Opens.inclusion (hU i)) (contMDiff_inclusion (hU i)) β = α i := by
  let S : ι → Set M := fun i ↦ U i
  have hW : (W : Set M) ⊆ ⋃ i, S i := by
    intro x hx
    exact Set.mem_iUnion.mpr (hcov ⟨x, hx⟩)
  let f : ∀ i, S i → E [⋀^Fin k]→L[ℝ] F := fun i y ↦ (α i).val y
  have hf : ∀ i j (x : M) (hi : x ∈ S i) (hj : x ∈ S j),
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩ := hα
  let γ : RoughForm I W F k := fun x ↦
    Set.iUnionLift S f hf W hW x
  have he (i : ι) (x : U i) :
      TauCeti.mpullback I I (Opens.inclusion (hU i)) γ x = (α i).val x := by
    rw [mpullback_inclusion_apply]
    exact Set.iUnionLift_of_mem (S := S) (f := f) (hf := hf) (hT := hW)
      (Opens.inclusion (hU i) x) x.property
  have hsm : IsSmoothForm I ∞ γ := by
    refine IsSmoothForm.of_mpullback_inclusion hU hcov fun i ↦ ?_
    have hi : TauCeti.mpullback I I (Opens.inclusion (hU i)) γ = (α i).val := funext (he i)
    rw [hi]
    exact (α i).isSmoothForm
  let β : SmoothForm I W F k := ⟨γ, hsm.mem_smoothBundleForms⟩
  refine ⟨β, fun i ↦ ?_⟩
  apply Subtype.ext
  simp only [coe_mpullback]
  exact funext (he i)

end TauCeti.SmoothForm
