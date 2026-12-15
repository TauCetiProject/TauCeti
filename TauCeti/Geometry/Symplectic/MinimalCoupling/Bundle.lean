/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.TwoForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Connector
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.FiberBundle.Separation

/-!
# The minimal coupling form of a connection on a vector bundle

Let `V → M` be a smooth real vector bundle of finite rank over a finite-dimensional manifold, with
projection `π`, let `∇` be a smooth connection on `V`, let `Ω` be a smooth field of bilinear forms
on the fibres of `V`, and let `σ` be a smooth two-form on `M`. Sternberg's minimal coupling
construction turns these data into a closed two-form on the total space of `V`. When `σ` is
symplectic and `Ω` is a fibrewise symplectic form, the result is symplectic near the zero section,
for every connection; this is the model of a symplectic manifold near a symplectic submanifold with
symplectic normal bundle `(V, Ω)`. The same construction on a trivial bundle `E × V`, for a
connection form, is `TauCeti.minimalCouplingForm`.

The **connector** `K : T_w V → V_(π w)` of `∇` (`IsCovariantDerivativeOn.connector`) is covariant
differentiation, along the projection, of the tautological section `w ↦ w` of `V`
(`CovariantDerivative.alongMap_proj_snd_eq_connector`). The **minimal coupling primitive** is the
one-form

`λ_w(ξ) = Ω_(π w)(w, K ξ) / 2`

on the total space (`CovariantDerivative.minimalCouplingPrimitive`). It is smooth because the
connector of a smooth connection is smooth (`CovariantDerivative.contMDiffAt_connector_apply`).
The **minimal coupling form** is

`ω_∇ = π^* σ + dλ`

(`CovariantDerivative.minimalCouplingForm`).

* It is closed when `σ` is, being a pulled-back closed form plus an exact form
  (`CovariantDerivative.isClosed_minimalCouplingForm`).
* Along a smooth section `s`, the primitive pulls back to `u ↦ Ω(s, ∇_u s) / 2`, and `ω_∇` pulls
  back to `σ + d(s^* λ)`; along the zero section `λ` vanishes and `ω_∇` pulls back to `σ`
  (`CovariantDerivative.mpullback_zeroSection_minimalCouplingForm`).
* At the zero vector over `x`, `dλ(ξ, η) = (Ω_x(K ξ, K η) - Ω_x(K η, K ξ)) / 2`
  (`CovariantDerivative.mextDeriv_minimalCouplingPrimitive_zeroSection`): the tautological
  section vanishes there, so the derivative `∇Ω` does not contribute and no compatibility of `∇`
  with `Ω` is needed (`CovariantDerivative.mvfderiv_apply_alongMap_of_eq_zero`). Along the zero
  section `(dπ, K)` is the canonical splitting `T_(0_x) V ≅ T_x M × V_x`, so for skew-symmetric
  `Ω` the form `ω_∇` is `σ` on base components plus `Ω` on fibre components
  (`CovariantDerivative.eval₂_minimalCouplingForm_zeroSection`). Hence `ω_∇` is
  nondegenerate at `0_x` when `σ` and `Ω` are nondegenerate at `x`
  (`CovariantDerivative.nondegenerate_bilinFormAt_minimalCouplingForm_zeroSection`), and then on
  an open neighbourhood of the zero section
  (`CovariantDerivative.exists_isOpen_nondegenerate_bilinFormAt_minimalCouplingForm`).

No compactness of `M`, no closedness of `σ` and no compatibility `∇Ω = 0` is needed for
nondegeneracy.

## Main definitions

* `CovariantDerivative.minimalCouplingPrimitive`: the one-form `λ_w(ξ) = Ω(w, K ξ) / 2`.
* `CovariantDerivative.minimalCouplingForm`: the two-form `π^* σ + dλ`.

## Main results

* `CovariantDerivative.isClosed_minimalCouplingForm`: the minimal coupling form of a closed form is
  closed.
* `CovariantDerivative.mpullback_minimalCouplingForm`,
  `CovariantDerivative.mpullback_zeroSection_minimalCouplingForm`: its pullback along a section,
  and along the zero section.
* `CovariantDerivative.minimalCouplingForm_zeroSection_apply`,
  `CovariantDerivative.eval₂_minimalCouplingForm_zeroSection`: its value along the zero section.
* `CovariantDerivative.exists_isOpen_nondegenerate_bilinFormAt_minimalCouplingForm`: it is
  nondegenerate on a neighbourhood of the zero section.

## References

* S. Sternberg, *Minimal coupling and the symplectic mechanics of a classical particle in the
  presence of a Yang–Mills field*, Proc. Nat. Acad. Sci. U.S.A. 74 (1977), 5253–5254.
* V. Guillemin, E. Lerman and S. Sternberg, *Symplectic fibrations and multiplicity diagrams*,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic neighbourhood theorem).
* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §11.11 (the connector of a linear connection).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace CovariantDerivative

open TauCeti TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V)

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov ∞]
  {Ω : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ}

/-- The minimal coupling primitive at a point `w` of the total space: `ξ ↦ Ω(w, K ξ) / 2`, for the
connector `K` of `∇`. -/
private def primitiveAt (Ω : Π x : M, V x →L[ℝ] V x →L[ℝ] ℝ) (w : TotalSpace F V) :
    TangentSpace (I.prod 𝓘(ℝ, F)) w →L[ℝ] ℝ :=
  ((2⁻¹ : ℝ) • Ω w.proj w.snd).comp ((cov.isCovariantDerivativeOn (s := univ)).connector w)

/-- The minimal coupling primitive is a smooth section of the cotangent bundle of the total space:
on a smooth vector field `Y` it is `w ↦ Ω(w, K (Y w)) / 2`, a pairing of smooth sections along the
projection, since the connector `K` of a smooth connection is smooth
(`CovariantDerivative.contMDiffAt_connector_apply`). -/
private theorem contMDiff_primitiveAt
    (hΩ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x))) :
    ContMDiff (I.prod 𝓘(ℝ, F)) ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, E × F →L[ℝ] ℝ)) ∞
      (fun w ↦ TotalSpace.mk' (E × F →L[ℝ] ℝ)
        (E := fun w ↦ TangentSpace (I.prod 𝓘(ℝ, F)) w →L[ℝ] ℝ) w (cov.primitiveAt Ω w)) := by
  refine (contMDiff_hom_iff (V := TangentSpace (I.prod 𝓘(ℝ, F)))
    (W := Trivial (TotalSpace F V) ℝ) _).2 fun Y hY w ↦ ?_
  refine Trivial.contMDiffAt_mk_iff.2 ⟨contMDiffAt_id, ?_⟩
  have : ContMDiffVectorBundle (∞ + 1) F V I := .of_le (n := ∞) (by simp)
  have h : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun w ↦ Ω w.proj w.snd ((cov.isCovariantDerivativeOn (s := univ)).connector w (Y w))) w :=
    ((hΩ.comp (contMDiff_proj V) w).contMDiffWithinAt (s := univ)
      |>.clm_bundle_apply₂_trivial (V₁ := V) (V₂ := V) contMDiffWithinAt_id
        (cov.contMDiffAt_connector_apply (hY w)).contMDiffWithinAt).contMDiffAt univ_mem
  simp only [primitiveAt, ContinuousLinearMap.comp_apply, smul_apply]
  exact (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := (2⁻¹ : ℝ))).smul h

variable (Ω) in
/-- The **minimal coupling primitive** of a smooth connection `∇` on `V` and a smooth field `Ω` of
bilinear forms on its fibres: the one-form `λ` on the total space of `V` whose value at a vector
`w` over `x` is

`λ_w(ξ) = Ω_x(w, K ξ) / 2`,

where `K` is the connector of `∇` (`IsCovariantDerivativeOn.connector`). On the derivative of a
section `s` it is `Ω(s, ∇s) / 2` (`CovariantDerivative.mpullback_minimalCouplingPrimitive_apply`),
and on a vertical vector `b` at `w` it is `Ω(w, b) / 2`. -/
def minimalCouplingPrimitive
    (hΩ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x))) :
    SmoothForm (I.prod 𝓘(ℝ, F)) (TotalSpace F V) ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨cov.primitiveAt Ω, cov.contMDiff_primitiveAt hΩ⟩

variable (hΩ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
  (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x (Ω x)))

/-- The minimal coupling primitive at `w` over `x` is `ξ ↦ Ω_x(w, K ξ) / 2`, for the connector `K`
of the connection. -/
@[simp]
theorem minimalCouplingPrimitive_apply (w : TotalSpace F V)
    (v : Fin 1 → TangentSpace (I.prod 𝓘(ℝ, F)) w) :
    (cov.minimalCouplingPrimitive Ω hΩ).val w v =
      Ω w.proj w.snd ((cov.isCovariantDerivativeOn (s := univ)).connector w (v 0)) / 2 := by
  rw [minimalCouplingPrimitive, SmoothForm.degreeOneEquiv_symm_apply_apply]
  simp only [ContMDiffSection.coeFn_mk, primitiveAt, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul]
  ring

/-- **The minimal coupling primitive on vertical vectors.** At a vector `a` over `x`, it sends the
velocity of the vertical line `r ↦ a + r • b` to `Ω_x(a, b) / 2`. -/
theorem minimalCouplingPrimitive_apply_mfderiv_add_smul (x : M) (a b : V x) :
    (cov.minimalCouplingPrimitive Ω hΩ).val ⟨x, a⟩
        ![mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, F)) (fun r : ℝ ↦ TotalSpace.mk' F x (a + r • b)) 0
          (1 : ℝ)] =
      Ω x a b / 2 := by
  rw [minimalCouplingPrimitive_apply]
  -- The velocity `1` is read in the model `ℝ` of the tangent space, so the rewrites must see
  -- through `TangentSpace 𝓘(ℝ) 0 = ℝ`.
  erw [Matrix.cons_val_zero, IsCovariantDerivativeOn.connector_mfderiv_add_smul]

/-- **The minimal coupling primitive vanishes along the zero section.** -/
@[simp]
theorem minimalCouplingPrimitive_zeroSection (x : M) :
    (cov.minimalCouplingPrimitive Ω hΩ).val (zeroSection F V x) = 0 := by
  ext v
  simp only [minimalCouplingPrimitive_apply, zeroSection_snd, map_zero, zero_apply, zero_div]

/-- **The minimal coupling primitive along a section.** Pulled back along a smooth section `s` of
`V`, the minimal coupling primitive is the one-form `u ↦ Ω_x(s x, ∇_u s) / 2`. -/
theorem mpullback_minimalCouplingPrimitive_apply {s : Π x : M, V x} (hs : CMDiff ∞ (T% s))
    (x : M) (v : Fin 1 → TangentSpace I x) :
    (SmoothForm.mpullback (T% s) hs (cov.minimalCouplingPrimitive Ω hΩ)).val x v =
      Ω x (s x) (cov s x (v 0)) / 2 := by
  rw [SmoothForm.mpullback_apply, minimalCouplingPrimitive_apply]
  exact congrArg (· / 2) (congrArg (Ω x (s x))
    ((cov.isCovariantDerivativeOn (s := univ)).connector_mfderiv (mem_univ x)
      ((hs x).mdifferentiableAt (by simp)) (v 0)))

/-- The minimal coupling primitive pulls back to zero along the zero section. -/
@[simp]
theorem mpullback_zeroSection_minimalCouplingPrimitive :
    SmoothForm.mpullback (zeroSection F V) (contMDiff_zeroSection ℝ V)
      (cov.minimalCouplingPrimitive Ω hΩ) = 0 := by
  ext x v
  simp only [SmoothForm.mpullback_apply, minimalCouplingPrimitive_zeroSection]
  simp

/-- The derivative of `w ↦ λ_w(Y w)` at a point `w₀` of the zero section, along a vector `ξ`, is
`Ω(K ξ, K (Y w₀)) / 2`. -/
private theorem mvfderiv_minimalCouplingPrimitive_zeroSection (x : M)
    {Y : Π w : TotalSpace F V, TangentSpace (I.prod 𝓘(ℝ, F)) w}
    (hY : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)).tangent ∞
      (fun w ↦ (Y w : TangentBundle (I.prod 𝓘(ℝ, F)) (TotalSpace F V))) (zeroSection F V x))
    (ξ : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F V x)) :
    mvfderiv (I.prod 𝓘(ℝ, F)) (fun w ↦ (cov.minimalCouplingPrimitive Ω hΩ).val w ![Y w])
        (zeroSection F V x) ξ =
      Ω x ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) ξ)
        ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x)
          (Y (zeroSection F V x))) / 2 := by
  set W : Π w : TotalSpace F V, V w.proj :=
    fun w ↦ (cov.isCovariantDerivativeOn (s := univ)).connector w (Y w)
  have hfun : (fun w ↦ (cov.minimalCouplingPrimitive Ω hΩ).val w ![Y w]) =
      fun w ↦ (2⁻¹ : ℝ) • Ω w.proj w.snd (W w) := by
    funext w
    rw [minimalCouplingPrimitive_apply, Matrix.cons_val_zero, smul_eq_mul, div_eq_inv_mul]
  have : ContMDiffVectorBundle (∞ + 1) F V I := .of_le (n := ∞) (by simp)
  have hWd := (cov.contMDiffAt_connector_apply hY).mdifferentiableAt (by simp)
  have hΩπ := (hΩ.comp (contMDiff_proj V) (zeroSection F V x)).mdifferentiableAt (by simp)
  have hpair : MDiffAt (fun w ↦ Ω w.proj w.snd (W w)) (zeroSection F V x) :=
    hΩπ.clm_bundle_apply₂_trivial (V₁ := V) (V₂ := V) mdifferentiableAt_id hWd
  -- The tautological section vanishes at the zero vector, so only its covariant derivative along
  -- the projection, the connector, contributes to the derivative of the pairing.
  have hprod := mvfderiv_apply_alongMap_of_eq_zero (J := I.prod 𝓘(ℝ, F)) (cov := cov)
    (f := TotalSpace.proj) (V := fun w ↦ w.snd) (W := W)
    (fun _ hZ ↦ hΩπ.clm_bundle_apply₂_trivial (V₁ := V) (V₂ := V)
      (hZ.comp _ (mdifferentiableAt_proj V)) hWd)
    (mdifferentiableAt_proj V) (mdifferentiableAt_sectionCoord_snd _) (zeroSection_snd F V x) ξ
  rw [hfun, TauCeti.mvfderiv_const_smul hpair, smul_apply, hprod, alongMap_proj_snd_eq_connector,
    smul_eq_mul, div_eq_inv_mul]
  dsimp only [zeroSection_proj, W]
  -- The sides differ only in the fibre, `V (zeroSection F V x).proj` or `V x`, in which the
  -- connector values are typed; these agree by definition, as in the statement itself.
  rfl

/-- **The exterior derivative of the minimal coupling primitive along the zero section.** At the
zero vector over `x`,
`dλ(ξ, η) = (Ω_x(K ξ, K η) - Ω_x(K η, K ξ)) / 2`, where `K` is the connector, which along the zero
section is the canonical vertical projection (`IsCovariantDerivativeOn.connector_zeroSection`).
For skew-symmetric `Ω` this is `Ω_x(K ξ, K η)`. -/
theorem mextDeriv_minimalCouplingPrimitive_zeroSection (x : M)
    (ξ η : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F V x)) :
    mextDeriv (cov.minimalCouplingPrimitive Ω hΩ).val (zeroSection F V x) ![ξ, η] =
      (Ω x ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) ξ)
          ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) η) -
        Ω x ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) η)
          ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) ξ)) / 2 := by
  -- Extend `ξ` and `η` to vector fields smooth at the zero vector and expand `dλ` through them.
  obtain ⟨X, hX, rfl⟩ : ∃ X : Π w : TotalSpace F V, TangentSpace (I.prod 𝓘(ℝ, F)) w,
      ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)).tangent ∞
        (fun w ↦ (X w : TangentBundle (I.prod 𝓘(ℝ, F)) (TotalSpace F V))) (zeroSection F V x) ∧
        X (zeroSection F V x) = ξ :=
    ⟨FiberBundle.extend (E × F) ξ, FiberBundle.contMDiffAt_extend (I.prod 𝓘(ℝ, F)) (E × F) ξ,
      FiberBundle.extend_apply_self _ ξ⟩
  obtain ⟨Y, hY, rfl⟩ : ∃ Y : Π w : TotalSpace F V, TangentSpace (I.prod 𝓘(ℝ, F)) w,
      ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)).tangent ∞
        (fun w ↦ (Y w : TangentBundle (I.prod 𝓘(ℝ, F)) (TotalSpace F V))) (zeroSection F V x) ∧
        Y (zeroSection F V x) = η :=
    ⟨FiberBundle.extend (E × F) η, FiberBundle.contMDiffAt_extend (I.prod 𝓘(ℝ, F)) (E × F) η,
      FiberBundle.extend_apply_self _ η⟩
  rw [SmoothForm.mextDeriv_apply_one (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)),
    cov.mvfderiv_minimalCouplingPrimitive_zeroSection hΩ x hY,
    cov.mvfderiv_minimalCouplingPrimitive_zeroSection hΩ x hX,
    minimalCouplingPrimitive_zeroSection]
  -- The primitive vanishes at the zero vector, so the bracket term drops out.
  rw [zero_apply]
  ring

variable (Ω) in
/-- The **minimal coupling form** `ω_∇ = π^* σ + dλ` of a smooth connection `∇` on `V`, a smooth
field `Ω` of bilinear forms on its fibres and a smooth two-form `σ` on the base, where
`π : V → M` is the bundle projection and `λ` is the minimal coupling primitive
(`CovariantDerivative.minimalCouplingPrimitive`). It is closed when `σ` is
(`CovariantDerivative.isClosed_minimalCouplingForm`) and restricts to `σ` along the zero section
(`CovariantDerivative.mpullback_zeroSection_minimalCouplingForm`). -/
def minimalCouplingForm (σ : SmoothTwoForm I M) :
    SmoothTwoForm (I.prod 𝓘(ℝ, F)) (TotalSpace F V) :=
  SmoothForm.mpullback TotalSpace.proj (contMDiff_proj V) σ +
    mextDerivₗ (I.prod 𝓘(ℝ, F)) 1 (cov.minimalCouplingPrimitive Ω hΩ)

/-- The minimal coupling form is `π^* σ + dλ`. -/
theorem minimalCouplingForm_def (σ : SmoothTwoForm I M) :
    cov.minimalCouplingForm Ω hΩ σ =
      SmoothForm.mpullback TotalSpace.proj (contMDiff_proj V) σ +
        mextDerivₗ (I.prod 𝓘(ℝ, F)) 1 (cov.minimalCouplingPrimitive Ω hΩ) :=
  (rfl)

/-- **The minimal coupling form of a closed form is closed**, being the sum of the pullback of a
closed form and an exact form. -/
theorem isClosed_minimalCouplingForm {σ : SmoothTwoForm I M} (hσ : SmoothForm.IsClosed σ) :
    SmoothForm.IsClosed (cov.minimalCouplingForm Ω hΩ σ) :=
  (hσ.mpullback _ _).add (SmoothForm.isClosed_mextDerivₗ _)

/-- **The minimal coupling form along a section.** Pulled back along a smooth section `s` of `V`,
the minimal coupling form is `σ + d(s^* λ)`, where `s^* λ` is the one-form
`u ↦ Ω_x(s x, ∇_u s) / 2` (`CovariantDerivative.mpullback_minimalCouplingPrimitive_apply`). -/
theorem mpullback_minimalCouplingForm {s : Π x : M, V x} (hs : CMDiff ∞ (T% s))
    (σ : SmoothTwoForm I M) :
    SmoothForm.mpullback (T% s) hs (cov.minimalCouplingForm Ω hΩ σ) =
      σ + mextDerivₗ I 1
        (SmoothForm.mpullback (T% s) hs (cov.minimalCouplingPrimitive Ω hΩ)) := by
  rw [minimalCouplingForm_def, map_add, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ contMDiff_id (rfl : TotalSpace.proj ∘ (T% s) = id),
    SmoothForm.mpullback_id, LinearMap.id_apply]

/-- **The minimal coupling form restricts to `σ` along the zero section.** -/
@[simp]
theorem mpullback_zeroSection_minimalCouplingForm (σ : SmoothTwoForm I M) :
    SmoothForm.mpullback (zeroSection F V) (contMDiff_zeroSection ℝ V)
      (cov.minimalCouplingForm Ω hΩ σ) = σ := by
  -- The zero section is the section with value `0` everywhere.
  have h0 : CMDiff ∞ (T% (0 : Π x : M, V x)) := contMDiff_zeroSection ℝ V
  rw [SmoothForm.mpullback_congr (contMDiff_zeroSection ℝ V) h0 rfl,
    mpullback_minimalCouplingForm, ← SmoothForm.mpullback_congr (contMDiff_zeroSection ℝ V) h0 rfl,
    mpullback_zeroSection_minimalCouplingPrimitive, map_zero, add_zero]

/-- **The minimal coupling form along the zero section.** At the zero vector over `x` the minimal
coupling form is
`ω_∇(ξ, η) = σ(dπ ξ, dπ η) + (Ω_x(K ξ, K η) - Ω_x(K η, K ξ)) / 2`, for the connector `K`. -/
theorem minimalCouplingForm_zeroSection_apply (σ : SmoothTwoForm I M) (x : M)
    (ξ η : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F V x)) :
    (cov.minimalCouplingForm Ω hΩ σ).val (zeroSection F V x) ![ξ, η] =
      σ.val x ![mfderiv (I.prod 𝓘(ℝ, F)) I TotalSpace.proj (zeroSection F V x) ξ,
          mfderiv (I.prod 𝓘(ℝ, F)) I TotalSpace.proj (zeroSection F V x) η] +
        (Ω x ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) ξ)
            ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) η) -
          Ω x ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) η)
            ((cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) ξ)) / 2 := by
  rw [minimalCouplingForm_def, Submodule.coe_add, Pi.add_apply,
    add_apply, SmoothForm.mpullback_apply, mextDerivₗ_apply,
    mextDeriv_minimalCouplingPrimitive_zeroSection cov hΩ]
  congr 2
  ext i
  fin_cases i <;> simp

/-- **The minimal coupling form along the zero section, in the canonical splitting.** For
skew-symmetric `Ω_x`, at the zero vector over `x` the minimal coupling form pairs `ξ` and `η` as
`σ` on their base components plus `Ω_x` on their fibre components, for the canonical splitting
`T_(0_x) V ≅ T_x M × V_x` (`TauCeti.Bundle.zeroSectionTangentEquiv`). In particular the zero
section and the fibre are `ω_∇`-orthogonal there. -/
theorem eval₂_minimalCouplingForm_zeroSection (σ : SmoothTwoForm I M) {x : M}
    (hskew : ∀ a b, Ω x a b = -Ω x b a)
    (ξ η : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F V x)) :
    SmoothBundleForm.eval₂ (cov.minimalCouplingForm Ω hΩ σ) (zeroSection F V x) ξ η =
      SmoothBundleForm.eval₂ σ x (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x ξ).1
          (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x η).1 +
        Ω x (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x ξ).2
          (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x η).2 := by
  set e := TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := F) (V := V) x
  have hK (ξ) : (cov.isCovariantDerivativeOn (s := univ)).connector (zeroSection F V x) ξ =
      (e ξ).2 := IsCovariantDerivativeOn.connector_zeroSection _ x ξ
  have hπ (ξ : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F V x)) :
      mfderiv (I.prod 𝓘(ℝ, F)) I TotalSpace.proj (zeroSection F V x) ξ = (e ξ).1 :=
    (Bundle.mfderiv_proj_apply _ ξ).trans
      (congrArg Prod.fst (TauCeti.Bundle.zeroSectionTangentEquiv_apply x ξ)).symm
  rw [SmoothBundleForm.eval₂_apply, minimalCouplingForm_zeroSection_apply cov hΩ,
    SmoothBundleForm.eval₂_apply, hπ, hπ, hK, hK, hskew (e η).2]
  ring

/-- **The minimal coupling form is nondegenerate along the zero section.** If `σ` is nondegenerate
at `x` and `Ω_x` is skew-symmetric and nondegenerate, then the minimal coupling form is
nondegenerate at the zero vector over `x`. -/
theorem nondegenerate_bilinFormAt_minimalCouplingForm_zeroSection {σ : SmoothTwoForm I M} {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate) (hskew : ∀ a b, Ω x a b = -Ω x b a)
    (hsep : ∀ a, (∀ b, Ω x a b = 0) → a = 0) :
    ((cov.minimalCouplingForm Ω hΩ σ).bilinFormAt (zeroSection F V x)).Nondegenerate := by
  set e := TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := F) (V := V) x
  -- Along the zero section the form is `σ` on the base components plus `Ω` on the fibre ones.
  have hval (ξ η) : (cov.minimalCouplingForm Ω hΩ σ).bilinFormAt (zeroSection F V x) ξ η =
      σ.bilinFormAt x (e ξ).1 (e η).1 + Ω x (e ξ).2 (e η).2 := by
    rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply]
    exact cov.eval₂_minimalCouplingForm_zeroSection hΩ σ hskew ξ η
  rw [SmoothForm.nondegenerate_bilinFormAt_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  have h (η) : σ.bilinFormAt x (e ξ).1 (e η).1 + Ω x (e ξ).2 (e η).2 = 0 := by
    rw [← hval]
    exact LinearMap.congr_fun hξ η
  have he : e ξ = 0 := Prod.ext (hσ.1 _ fun u ↦ ?_) (hsep _ fun b ↦ ?_)
  · exact e.map_eq_zero_iff.1 he
  · simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero, add_zero] using
      h (e.symm (u, 0))
  · simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add] using
      h (e.symm (0, b))

/-- **The minimal coupling form is nondegenerate near the zero section.** For a field `Ω` of
skew-symmetric nondegenerate bilinear forms and a nondegenerate two-form `σ`, the minimal coupling
form is nondegenerate on an open neighbourhood of the zero section. -/
theorem exists_isOpen_nondegenerate_bilinFormAt_minimalCouplingForm {σ : SmoothTwoForm I M}
    (hσ : SmoothTwoForm.IsNondegenerate σ) (hskew : ∀ x a b, Ω x a b = -Ω x b a)
    (hsep : ∀ x a, (∀ b, Ω x a b = 0) → a = 0) :
    ∃ U : Set (TotalSpace F V), IsOpen U ∧ range (zeroSection F V) ⊆ U ∧
      ∀ w ∈ U, ((cov.minimalCouplingForm Ω hΩ σ).bilinFormAt w).Nondegenerate :=
  ⟨_, SmoothTwoForm.isOpen_setOf_nondegenerate_bilinFormAt _,
    range_subset_iff.2 fun x ↦ cov.nondegenerate_bilinFormAt_minimalCouplingForm_zeroSection hΩ
      (hσ.nondegenerate_bilinFormAt x) (hskew x) (hsep x), fun _ hw ↦ hw⟩

end CovariantDerivative
