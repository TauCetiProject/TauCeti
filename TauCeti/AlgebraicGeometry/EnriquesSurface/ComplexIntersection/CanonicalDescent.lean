/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical.Determinant
public import TauCeti.Geometry.Manifold.Quotient.Picard
public import TauCeti.Geometry.Manifold.Quotient.Covering
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import Mathlib.Algebra.Group.Int.Units
public import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.LocalInverse
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct

/-!
# Canonical frames descended along a marked complex covering

A top form is transported to the quotient by precomposition with the inverse differential of
its covering map. A character-equivariant form therefore gives character-equivariant frames
in the actual canonical fibers of the target. In particular, a sign change of the source form
changes the transported frame by sign and preserves its tensor square.

The covering and nowhere-zero holomorphic source form are input data. Constructing an explicit
Enriques atlas or residue form, and comparison with singular-cohomology Chern classes, are
separate downstream tasks.

## References

* Jean-Pierre Demailly, Complex Analytic and Differential Geometry, version of 21 June 2012,
  Chapter VII, equation (3.4), p. 334.
* Igor Dolgachev, A Brief Introduction to Enriques Surfaces, arXiv:1412.7744v2, Section 3, pp. 8–9.
-/

public section

noncomputable section

open Bundle Module Set Filter CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology TensorProduct

namespace TauCeti.CanonicalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y]
  {q : X → Y} (hq : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ q)

/-- The frame in the quotient canonical fiber obtained by transporting the given source top form
along the inverse complex differential of the covering map, in every argument. -/
@[expose]
def coveringFrame (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X) :
    CanonicalBundle 𝓘(ℂ, E) Y (q x) :=
  (η x).compContinuousLinearMap
    ((hq x).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap

/-- The transported frame is evaluated on inverse images under the covering differential. -/
@[simp]
theorem coveringFrame_apply (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X)
    (v : Fin (finrank ℂ E) → TangentSpace 𝓘(ℂ, E) (q x)) :
    coveringFrame hq η x v =
      η x (fun i ↦ ((hq x).mfderivToContinuousLinearEquiv (by simp)).symm (v i)) := rfl

/-- Pulling the transported frame back by the actual covering differential recovers the form. -/
theorem coveringFrame_comp_mfderiv (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X) :
    (coveringFrame hq η x).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q x) = η x := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    coveringFrame_apply,
    (hq x).mfderivToContinuousLinearEquiv_symm_mfderiv_apply (by simp)]

/-- A nowhere-zero source form gives a nonzero frame in the actual target canonical fiber. -/
theorem coveringFrame_ne_zero (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    {x : X} (hη : η x ≠ 0) : coveringFrame hq η x ≠ 0 := by
  intro h
  apply hη
  rw [← coveringFrame_comp_mfderiv hq η x, h]
  ext v
  simp

section FiberEquivalence

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- The coefficient of a transported nowhere-zero form in any model-space basis is nonzero. -/
theorem coveringFrame_apply_basis_ne_zero
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) {x : X} (hη : η x ≠ 0)
    (b : Basis (Fin (finrank ℂ E)) ℂ E) : coveringFrame hq η x b ≠ 0 := by
  intro h
  apply coveringFrame_ne_zero hq η hη
  let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := coveringFrame hq η x
  have ha : α b = 0 := h
  change α = 0
  ext v
  exact (α.apply_eq_det_mul b v).trans (by rw [ha, mul_zero]; rfl)

/-- The fiberwise complex linear equivalence defined by a transported nowhere-zero form.
Its inverse divides the coefficient of a top form by the nonzero coefficient of the frame. -/
@[expose]
def coveringFrameEquiv (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X)
    (hη : η x ≠ 0) : ℂ ≃L[ℂ] CanonicalBundle 𝓘(ℂ, E) Y (q x) := by
  let b := finBasis ℂ E
  let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := coveringFrame hq η x
  have hc : α b ≠ 0 := coveringFrame_apply_basis_ne_zero hq η hη b
  let e : ℂ ≃L[ℂ] (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) :=
    { toLinearEquiv :=
        { toFun := fun c ↦ c • α
          invFun := fun β ↦ β b / α b
          left_inv := by
            intro c
            simp only [smul_apply, smul_eq_mul, mul_div_cancel_right₀ c hc]
          right_inv := by
            intro β
            ext v
            rw [smul_apply, smul_eq_mul, α.apply_eq_det_mul b v, β.apply_eq_det_mul b v]
            field_simp
          map_add' := by intro c d; exact add_smul c d α
          map_smul' := by intro c d; exact (smul_smul c d α).symm }
      continuous_toFun := continuous_id.smul continuous_const
      continuous_invFun := (ContinuousAlternatingMap.apply ℂ E ℂ b).continuous.div_const _ }
  exact e

/-- The forward fiber equivalence multiplies the transported canonical frame. -/
@[simp]
theorem coveringFrameEquiv_apply (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X)
    (hη : η x ≠ 0) (c : ℂ) :
    coveringFrameEquiv hq η x hη c = c • coveringFrame hq η x := rfl

/-- The inverse fiber equivalence reads the coefficient and divides by the frame coefficient. -/
@[simp]
theorem coveringFrameEquiv_symm_apply
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X) (hη : η x ≠ 0)
    (α : CanonicalBundle 𝓘(ℂ, E) Y (q x)) :
    (coveringFrameEquiv hq η x hη).symm α =
      α (finBasis ℂ E) / coveringFrame hq η x (finBasis ℂ E) := rfl

end FiberEquivalence

section Equivariance

variable [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
  {G : Type*} [Group G] [MulAction G X] (hp : IsQuotientCoveringMap q G)

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The inverse quotient differentials intertwine a deck differential. This is the chain rule for
`q ∘ (g • ·) = q`, with the quotient differential inverted in the correct direction. -/
theorem covering_inverse_differential_smul (g : G) (x : X) (v : E) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x
        (((hq x).mfderivToContinuousLinearEquiv (by simp)).symm v) =
      ((hq (g • x)).mfderivToContinuousLinearEquiv (by simp)).symm v := by
  let := hp.contMDiffConstSMul hq
  have hchain : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q (g • x)).comp
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x) =
        mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q x := by
    rw [← mfderiv_comp x (hq.contMDiff.mdifferentiable (by simp) (g • x))
      ((contMDiff_const_smul (I := 𝓘(ℂ, E)) (n := ∞) g).mdifferentiable (by simp) x)]
    have hcomp : q ∘ (g • ·) = q := funext fun _ ↦ hp.map_smul g
    rw [hcomp]
  let A : E ≃L[ℂ] E := (hq (g • x)).mfderivToContinuousLinearEquiv (by simp)
  let w : E := ((hq x).mfderivToContinuousLinearEquiv (by simp)).symm v
  let d : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x
  let D : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q (g • x)
  let C : E →L[ℂ] E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q x
  have he : A.toContinuousLinearMap = D :=
    (hq (g • x)).mfderivToContinuousLinearEquiv_coe (by simp)
  have h₁ : A (d w) = C w :=
    (DFunLike.congr_fun he (d w)).trans (DFunLike.congr_fun hchain w)
  have h₂ : C w = v :=
    (hq x).mfderiv_mfderivToContinuousLinearEquiv_symm_apply (by simp) v
  change d w = A.symm v
  exact A.injective (h₁.trans (h₂.trans (A.apply_symm_apply v).symm))

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- A character-equivariant source form gives character-equivariant transported canonical frames.
The assumption is on the pullback of the actual source form under each deck transformation. -/
theorem coveringFrame_smul (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    (χ : G →* ℂˣ) (g : G)
    (hη : ∀ x, (η (g • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x) = (χ g : ℂ) • η x) (x : X) :
    coveringFrame hq η (g • x) = (χ g : ℂ) • coveringFrame hq η x := by
  ext v
  let w : Fin (finrank ℂ E) → E := fun i ↦
    ((hq x).mfderivToContinuousLinearEquiv (by simp)).symm (v i)
  have h := congrArg (fun α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ ↦ α w) (hη x)
  have hw : (fun i ↦
      ((hq (g • x)).mfderivToContinuousLinearEquiv (by simp)).symm (v i)) =
      (fun i ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x : E →L[ℂ] E) (w i)) :=
    funext fun i ↦ (covering_inverse_differential_smul hq hp g x (v i)).symm
  change (η (g • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
    (fun i ↦ ((hq (g • x)).mfderivToContinuousLinearEquiv (by simp)).symm (v i)) =
      (χ g : ℂ) * ((η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) w)
  exact (congrArg (η (g • x)) hw).trans (by
    change (η (g • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (fun i ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x : E →L[ℂ] E) (w i)) =
      (χ g : ℂ) * (η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) w at h
    exact h)

end Equivariance

section Coordinates

variable [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
  [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- The canonical coefficient of the transported frame is the source coefficient multiplied by
the determinant of the inverse covering differential read in the two chart coordinates. -/
theorem coveringFrame_coordinate_eq
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x₀ : X) (y₀ : Y) (x : X)
    (hx : x ∈ (chartAt E x₀).source) (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    (trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (CanonicalBundle 𝓘(ℂ, E) Y) y₀ ⟨q x, coveringFrame hq η x⟩).2 b =
      (trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (CanonicalBundle 𝓘(ℂ, E) X) x₀ ⟨x, η x⟩).2 b *
      LinearMap.det
        (((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).continuousLinearMapAt ℂ x).comp
          (((hq x).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap.comp
            ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) y₀).symmL ℂ (q x))) : E →ₗ[ℂ] E) := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  conv_lhs => rw [coveringFrame, eq_smul_coordForm (b := b) hx (η x)]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    smul_apply, smul_eq_mul, coordForm_apply]
  congr 1
  let L : E →ₗ[ℂ] E :=
    (((trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).continuousLinearMapAt ℂ x).comp
      (((hq x).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap.comp
        ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) y₀).symmL ℂ (q x)))).toLinearMap
  change b.det (fun i ↦ L (b i)) = LinearMap.det L
  simpa only [Function.comp_def, b.det_self, mul_one] using b.det_comp L b

end Coordinates

section HolomorphicPullback

variable [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]

-- The landed rough-form pullback API is real-linear. Here the same native coordinate
-- composition is applied to complex top forms without changing the coefficient field.
private theorem contMDiffAt_complex_pullback
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) {f : Y → X} {y₀ : Y}
    (hη : ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)) (f y₀))
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f y₀) :
    ContMDiffAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) y
        ((η (f y)).compContinuousLinearMap (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f y))) y₀ := by
  have hcoeff := (contMDiffAt_continuousAlternatingMap_bundle _).mp hη |>.2
  have hc := hcoeff.comp y₀ hf
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℂ) (E := E) (F := E) (G := ℂ) (ι := Fin (finrank ℂ E)) ∞
  have hcomp := (hpre.comp_contMDiffAt hd).clm_apply hc
  apply (contMDiffAt_continuousAlternatingMap_bundle _).mpr
  refine ⟨contMDiffAt_id, hcomp.congr_of_eventuallyEq ?_⟩
  have hmem : f ⁻¹' (trivializationAt E (TangentSpace 𝓘(ℂ, E)) (f y₀)).baseSet ∈ 𝓝 y₀ :=
    hf.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) (f y₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (f y₀)))
  filter_upwards [hmem] with y hy
  have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
    (F₁ := E) (F₂ := E) (F₃ := ℂ)
    (V₁ := TangentSpace 𝓘(ℂ, E)) (V₂ := TangentSpace 𝓘(ℂ, E)) (V₃ := fun _ : X ↦ ℂ)
    (x₀ := y₀) (y₀ := f y₀) (z₀ := f y₀) (z := f y)
    (η (f y)) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f y) hy
  ext v
  simpa only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.inCoordinates, ContinuousLinearMap.inCoordinates,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    inTangentCoordinates, id_eq] using congrArg (fun a ↦ a v) h

end HolomorphicPullback

section SignCharacter

variable [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
  [MulAction ℤˣ X] (hp : IsQuotientCoveringMap q ℤˣ)

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- Anti-invariance under the marked nonidentity deck transformation gives a sign change of the
actual transported canonical form. -/
theorem coveringFrame_neg_one
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x) (x : X) :
    coveringFrame hq η ((-1 : ℤˣ) • x) = -coveringFrame hq η x := by
  ext v
  let w : Fin (finrank ℂ E) → E := fun i ↦
    ((hq x).mfderivToContinuousLinearEquiv (by simp)).symm (v i)
  have h := congrArg (fun α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ ↦ α w) (hη x)
  have hw : (fun i ↦
      ((hq ((-1 : ℤˣ) • x)).mfderivToContinuousLinearEquiv (by simp)).symm (v i)) =
      (fun i ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x : E →L[ℂ] E) (w i)) :=
    funext fun i ↦ (covering_inverse_differential_smul hq hp (-1 : ℤˣ) x (v i)).symm
  change (η ((-1 : ℤˣ) • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
    (fun i ↦ ((hq ((-1 : ℤˣ) • x)).mfderivToContinuousLinearEquiv (by simp)).symm (v i)) =
      -((η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) w)
  exact (congrArg (η ((-1 : ℤˣ) • x)) hw).trans (by
    change (η (-1 • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (fun i ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x : E →L[ℂ] E) (w i)) =
      -(η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) w at h
    exact h)

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- A character on the marked double-cover group, nontrivial on the marked generator, acts on
transported canonical frames by exactly that character. Only generator anti-invariance is input. -/
theorem coveringFrame_sign_smul
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (χ : ℤˣ →* ℂˣ)
    (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (g : ℤˣ) (x : X) :
    coveringFrame hq η (g • x) = (χ g : ℂ) • coveringFrame hq η x := by
  rcases Int.isUnit_eq_one_or g.isUnit with h | h
  · have hg : g = 1 := Units.ext h
    subst g
    let α : X → E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := fun z ↦ coveringFrame hq η z
    change α ((1 : ℤˣ) • x) = (χ 1 : ℂ) • α x
    rw [one_smul, map_one, Units.val_one, one_smul]
  · have hg : g = -1 := Units.ext h
    subst g
    let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := coveringFrame hq η x
    let β : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := coveringFrame hq η ((-1 : ℤˣ) • x)
    have hs : (χ (-1) : ℂ) = -1 := congrArg Units.val hχ
    have hb : β = -α := coveringFrame_neg_one hq hp η hη x
    change β = (χ (-1) : ℂ) • α
    rw [hs]
    exact hb.trans (neg_one_smul ℂ α).symm

/-- Every value of a character of the marked double-cover group squares to one. -/
theorem signCharacter_mul_self (χ : ℤˣ →* ℂˣ) (g : ℤˣ) :
    (χ g : ℂ) * (χ g : ℂ) = 1 := by
  have hg : g * g = 1 := Units.ext (Int.isUnit_mul_self g.isUnit)
  have h := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (χ.map_mul g g)
  simpa [hg] using h.symm

/-- The sign character has exact order two, independently of any manifold compactness. -/
theorem orderOf_signCharacter (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1) :
    orderOf χ = 2 := by
  apply orderOf_eq_prime
  · ext g
    simpa [pow_two] using signCharacter_mul_self χ g
  · intro h
    have h' := congrArg (fun f : ℤˣ →* ℂˣ ↦ f (-1)) h
    rw [hχ] at h'
    have h'' := congrArg (fun u : ℂˣ ↦ (u : ℂ)) h'
    norm_num at h''

/-- The actual character line fiber is identified complex linearly with the target canonical
fiber using the preferred lift. This construction needs neither compactness nor connectedness. -/
@[expose]
def characterCanonicalEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) :
    ℂ ≃L[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y :=
  coveringFrameEquiv hq η ((hp.characterCore χ).indexAt y) (hη _)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- In the preferred character-bundle coordinates, the comparison multiplies the canonical
frame transported from the preferred lift. -/
@[simp]
theorem characterCanonicalEquiv_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) (c : ℂ) :
    characterCanonicalEquiv hq hp η hη χ y c =
      (c : ℂ) • coveringFrame hq η ((hp.characterCore χ).indexAt y) := rfl

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- In the character chart through any lift, the comparison is multiplication by the frame
transported from that same lift. Sign self-inverseness makes this independent of the lift. -/
theorem characterCanonicalEquiv_eq_localTriv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (x : X) (c : ℂ) :
    characterCanonicalEquiv hq hp η hη₀ χ (q x) c =
      (((hp.characterCore χ).localTriv x ⟨q x, c⟩).2 : ℂ) • coveringFrame hq η x := by
  change c • (coveringFrame hq η ((hp.characterCore χ).indexAt (q x)) :
    E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) =
    (((hp.characterCore χ).localTriv x ⟨q x, c⟩).2 : ℂ) •
      (coveringFrame hq η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
  rw [VectorBundleCore.localTriv_apply, hp.characterCore_coordChange_apply]
  have hz : q ((hp.characterCore χ).indexAt (q x)) = q x :=
    by
      rw [hp.characterCore_def, hp.associatedCore_eq_automorphyCore,
        hp.automorphyCore_indexAt]
      exact Function.surjInv_eq hp.surjective _
  generalize (hp.characterCore χ).indexAt (q x) = z at hz ⊢
  obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hz.symm
  rw [hp.map_smul, hp.deckChange_self_smul,
    coveringFrame_sign_smul hq hp η χ hχ hη, smul_smul]
  let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := coveringFrame hq η z
  change c • α = (((χ g : ℂ) * c) * (χ g : ℂ)) • α
  have hscalar : ((χ g : ℂ) * c) * (χ g : ℂ) = c := by
    calc
      _ = c * ((χ g : ℂ) * (χ g : ℂ)) := by ring
      _ = c := by rw [signCharacter_mul_self χ g, mul_one]
  exact congrArg (fun k : ℂ ↦ k • α) hscalar.symm

/-- The comparison and its inverse act on the actual native bundle total spaces over the
identity of the quotient. Holomorphic regularity is a separate assertion. -/
@[expose]
def characterCanonicalTotalEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) :
    TotalSpace ℂ (hp.characterCore χ).Fiber ≃
      TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y) where
  toFun p := ⟨p.proj, characterCanonicalEquiv hq hp η hη χ p.proj p.snd⟩
  invFun p := ⟨p.proj, (characterCanonicalEquiv hq hp η hη χ p.proj).symm p.snd⟩
  left_inv p := by
    cases p with
    | mk y c =>
      exact congrArg (fun v : ℂ ↦ (⟨y, v⟩ : TotalSpace ℂ (hp.characterCore χ).Fiber))
        ((characterCanonicalEquiv hq hp η hη χ y).symm_apply_apply c)
  right_inv p := by cases p; simp

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The total-space comparison preserves the actual quotient base point. -/
@[simp]
theorem characterCanonicalTotalEquiv_proj [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (p : TotalSpace ℂ (hp.characterCore χ).Fiber) :
    (characterCanonicalTotalEquiv hq hp η hη χ p).proj = p.proj := rfl

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The inverse total-space comparison also preserves the quotient base point. -/
@[simp]
theorem characterCanonicalTotalEquiv_symm_proj [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ)
    (p : TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y)) :
    ((characterCanonicalTotalEquiv hq hp η hη χ).symm p).proj = p.proj := rfl

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- Switching the marked sheet preserves the square of the actual transported canonical frame. -/
theorem coveringFrame_tensorSquare_neg_one
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x) (x : X) :
    TensorProduct.tmul ℂ (coveringFrame hq η ((-1 : ℤˣ) • x))
        (coveringFrame hq η ((-1 : ℤˣ) • x)) =
      TensorProduct.tmul ℂ (coveringFrame hq η x) (coveringFrame hq η x) := by
  let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := coveringFrame hq η x
  have h : (coveringFrame hq η ((-1 : ℤˣ) • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) = -α :=
    coveringFrame_neg_one hq hp η hη x
  change (coveringFrame hq η ((-1 : ℤˣ) • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
    ⊗ₜ[ℂ] (coveringFrame hq η ((-1 : ℤˣ) • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) =
      α ⊗ₜ[ℂ] α
  exact (congrArg (fun β : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ ↦ β ⊗ₜ[ℂ] β) h).trans
    (by
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      exact neg_neg (α ⊗ₜ[ℂ] α))

omit [IsManifold 𝓘(ℂ, E) 1 Y] in
include hq in
/-- On a compact connected boundaryless complex covering, the sign line has exact holomorphic
Picard order two. Compactness is used only here, not in the fiber comparison. -/
theorem orderOf_signCharacterPicardHom [CompactSpace X] [ConnectedSpace X]
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1) :
    orderOf (hp.characterPicardHom 𝓘(ℂ, E) ∞ χ) = 2 := by
  rw [hp.orderOf_characterPicardHom_eq (hq.contMDiff.mdifferentiable (by simp))
    (by simp) χ, orderOf_signCharacter χ hχ]

section AnalyticBranches

/-- The local canonical frame read through an actual inverse branch of the covering map. -/
@[expose]
def localCanonicalFrame (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (e : X) (y : Y) :
    CanonicalBundle 𝓘(ℂ, E) Y y :=
  (η (hp.isLocalHomeomorph.localInverseAt e y)).compContinuousLinearMap
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (hp.isLocalHomeomorph.localInverseAt e) y)

include hq in
/-- A holomorphic top form pulled back along a local analytic inverse branch is holomorphic on
that branch's open domain. -/
theorem contMDiffOn_localCanonicalFrame
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    (hη : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x))) (e : X) :
    ContMDiffOn 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) y
        (localCanonicalFrame hp η e y)) (hp.isLocalHomeomorph.localInverseAt e).source := by
  intro y hy
  exact (contMDiffAt_complex_pullback η (hη _)
    ((hp.isLocalHomeomorph.contMDiffOn_localInverseAt hq e).contMDiffAt
      ((hp.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds hy))).contMDiffWithinAt

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The differential of a local inverse branch is the actual inverse covering differential.
Thus its pullback frame agrees with inverse-differential transport, in every argument. -/
theorem coveringFrame_eq_localCanonicalFrame
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (e : X) {y : Y}
    (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt e).source) :
    coveringFrame hq η (hp.isLocalHomeomorph.localInverseAt e y) =
      localCanonicalFrame hp η e y := by
  let Φ := hp.isLocalHomeomorph.localInverseAt e
  have hΦ := ((hp.isLocalHomeomorph.contMDiffOn_localInverseAt hq e).contMDiffAt
    (Φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hΦs : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) Φ.symm (Φ y) := by
    simpa only [Φ, IsLocalHomeomorph.localInverseAt_symm] using
      hq.contMDiff.mdifferentiable (by simp) (Φ y)
  have hinv (v : E) : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q (Φ y)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) Φ y v) = v := by
    have h := (hp.isLocalHomeomorph.localInverseAt e).mfderiv_symm_apply_mfderiv_apply
      hy hΦ hΦs v
    rw [hp.isLocalHomeomorph.localInverseAt_symm e] at h
    exact h
  let A : E ≃L[ℂ] E := (hq (Φ y)).mfderivToContinuousLinearEquiv (by simp)
  have hA : A.toContinuousLinearMap = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q (Φ y) :=
    (hq (Φ y)).mfderivToContinuousLinearEquiv_coe (by simp)
  have heq (v : E) : A.symm v = (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) Φ y : E →L[ℂ] E) v := by
    apply A.injective
    exact (A.apply_symm_apply v).trans ((hinv v).symm.trans
      (DFunLike.congr_fun hA _).symm)
  ext v
  change (η (Φ y)) (fun i ↦ A.symm (v i)) =
    (η (Φ y)) (fun i ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) Φ y : E →L[ℂ] E) (v i))
  exact congrArg (η (Φ y)) (funext fun i ↦ heq (v i))

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- In any local inverse-branch chart, the comparison multiplies the local canonical frame by
the character-bundle scalar coordinate. -/
theorem characterCanonicalEquiv_eq_localCanonicalFrame [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (e : X) {y : Y} (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt e).source)
    (c : ℂ) :
    characterCanonicalEquiv hq hp η hη₀ χ y c =
      (((hp.characterCore χ).localTriv e ⟨y, c⟩).2 : ℂ) • localCanonicalFrame hp η e y := by
  let ρ := (Units.map (algebraMap ℂ (ℂ →L[ℂ] ℂ)).toMonoidHom).comp χ
  have hcoords := hp.localTriv_associatedCore_apply_snd ρ (fun _ ↦ (c : ℂ)) hy
  change (((hp.associatedCore ρ).localTriv e ⟨y, c⟩).2 : ℂ) =
    ((hp.associatedSectionEquiv ρ (fun _ ↦ (c : ℂ)) :
      {f : X → ℂ // ∀ g x, f (g • x) = (ρ g : ℂ →L[ℂ] ℂ) (f x)}).val)
      (hp.isLocalHomeomorph.localInverseAt e y) at hcoords
  have hread := hp.associatedSectionEquiv_apply_coe ρ (fun _ ↦ c)
    (hp.isLocalHomeomorph.localInverseAt e y)
  have hcoords' := hcoords.trans hread
  rw [hp.isLocalHomeomorph.apply_localInverseAt_of_mem hy] at hcoords'
  have hcoords : (((hp.characterCore χ).localTriv e ⟨y, c⟩).2 : ℂ) =
      (((hp.characterCore χ).localTriv (hp.isLocalHomeomorph.localInverseAt e y)
        ⟨y, c⟩).2 : ℂ) := by
    rw [hp.characterCore_def]
    exact hcoords'
  have h := characterCanonicalEquiv_eq_localTriv hq hp η hη₀ χ hχ hη
    (hp.isLocalHomeomorph.localInverseAt e y) c
  rw [hp.isLocalHomeomorph.apply_localInverseAt_of_mem hy] at h
  rw [coveringFrame_eq_localCanonicalFrame hq hp η e hy, ← hcoords] at h
  exact h

include hq in
omit [IsManifold 𝓘(ℂ, E) 1 X] in
/-- The canonical chart coefficient of a local transported nowhere-zero frame does not vanish. -/
theorem localCanonicalFrame_coordinate_ne_zero [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (e : X) (y₀ : Y) {y : Y}
    (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt e).source)
    (hy₀ : y ∈ (chartAt E y₀).source) (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    (trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (CanonicalBundle 𝓘(ℂ, E) Y) y₀ ⟨y, localCanonicalFrame hp η e y⟩).2 b ≠ 0 := by
  have hn : localCanonicalFrame hp η e y ≠ 0 := by
    rw [← coveringFrame_eq_localCanonicalFrame hq hp η e hy]
    exact coveringFrame_ne_zero hq η (hη₀ _)
  intro h
  apply hn
  have hf := eq_smul_coordForm (b := b) hy₀ (localCanonicalFrame hp η e y)
  rw [h] at hf
  exact hf.trans (zero_smul ℂ (coordForm 𝓘(ℂ, E) y₀ b y))

omit [IsManifold 𝓘(ℂ, E) 1 X] in
/-- In local character coordinates, the inverse comparison divides the canonical coefficient by
the nonzero coefficient of the local frame. This is the reciprocal-Jacobian direction. -/
theorem characterCanonicalEquiv_symm_coordinate [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (e : X) (y₀ : Y) {y : Y}
    (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt e).source)
    (hy₀ : y ∈ (chartAt E y₀).source) (b : Basis (Fin (finrank ℂ E)) ℂ E)
    (α : CanonicalBundle 𝓘(ℂ, E) Y y) :
    (((hp.characterCore χ).localTriv e
      ⟨y, (characterCanonicalEquiv hq hp η hη₀ χ y).symm α⟩).2 : ℂ) =
      (trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (CanonicalBundle 𝓘(ℂ, E) Y) y₀ ⟨y, α⟩).2 b /
      (trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (CanonicalBundle 𝓘(ℂ, E) Y) y₀ ⟨y, localCanonicalFrame hp η e y⟩).2 b := by
  have h := characterCanonicalEquiv_eq_localCanonicalFrame hq hp η hη₀ χ hχ hη e hy
    ((characterCanonicalEquiv hq hp η hη₀ χ y).symm α)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  conv_rhs => rw [h]
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_apply, smul_eq_mul, Function.comp_def]
  let c : ℂ := ((hp.characterCore χ).localTriv e
    ⟨y, (characterCanonicalEquiv hq hp η hη₀ χ y).symm α⟩).2
  let k : ℂ := (localCanonicalFrame hp η e y) (fun i ↦
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) y₀).symmL ℂ y) (b i))
  have hk : k ≠ 0 := by
    simpa only [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using
      localCanonicalFrame_coordinate_ne_zero hq hp η hη₀ e y₀ hy hy₀ b
  change c = c * k / k
  exact (mul_div_cancel_right₀ c hk).symm

/-- The comparison is holomorphic on the actual character and canonical bundle total spaces.
Its local coefficient is a pulled-back holomorphic form, evaluated in the canonical chart. -/
theorem contMDiff_characterCanonicalTotalEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x))) :
    ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (characterCanonicalTotalEquiv hq hp η hη₀ χ) := by
  apply TauCeti.contMDiff_bundleMap_of_contMDiffAt_coordinates
    (E₁ := (hp.characterCore χ).Fiber)
    (fun y c ↦ characterCanonicalEquiv hq hp η hη₀ χ y c)
  intro a
  let e := (hp.characterCore χ).indexAt a
  let tc := trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
    (CanonicalBundle 𝓘(ℂ, E) Y) a
  let Ψ := fun y ↦ ContinuousLinearMap.toSpanSingleton ℂ
    (tc ⟨y, localCanonicalFrame hp η e y⟩).2
  have ha : a ∈ (hp.isLocalHomeomorph.localInverseAt e).source :=
    by
      simpa only [e, hp.characterCore_def, hp.associatedCore_baseSet] using
        (hp.characterCore χ).mem_baseSet_at a
  have hf := (contMDiffOn_localCanonicalFrame hq hp η hηh e).contMDiffAt
    ((hp.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds ha)
  have hc := (Bundle.contMDiffAt_totalSpace_iff.mp hf).2
  let L : (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) →L[ℂ]
      (ℂ →L[ℂ] E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) :=
    (ContinuousLinearMap.lsmul ℂ ℂ).flip
  have hL : ContDiff ℂ ∞ (ContinuousLinearMap.toSpanSingleton ℂ :
      (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) → (ℂ →L[ℂ] E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) := by
    have h := L.contDiff (𝕜 := ℂ) (n := ∞)
      (E := E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (F := ℂ →L[ℂ] E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
    convert h using 1
    ext v c
    rfl
  have hΨ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ →L[ℂ] E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) ∞ Ψ a :=
    hL.comp_contMDiffAt hc
  refine ⟨Ψ, hΨ, ?_⟩
  intro y hy c
  let d : ℂ := c
  have hys : y ∈ (hp.isLocalHomeomorph.localInverseAt e).source := by
    have h := hy.1
    rw [(hp.characterCore χ).trivializationAt, ← VectorBundleCore.localTrivAt_def] at h
    change y ∈ ((hp.characterCore χ).localTriv e).baseSet at h
    rw [hp.characterCore_def, hp.associatedCore_localTriv_baseSet] at h
    exact h
  change (tc ⟨y, characterCanonicalEquiv hq hp η hη₀ χ y d⟩).2 =
    Ψ y (trivializationAt ℂ (hp.characterCore χ).Fiber a ⟨y, d⟩).2
  rw [(hp.characterCore χ).trivializationAt, ← VectorBundleCore.localTrivAt_def]
  rw [characterCanonicalEquiv_eq_localCanonicalFrame hq hp η hη₀ χ hχ hη e hys d]
  change (tc ⟨y, (((hp.characterCore χ).localTriv e ⟨y, d⟩).2 : ℂ) •
    localCanonicalFrame hp η e y⟩).2 = Ψ y (((hp.characterCore χ).localTriv e ⟨y, d⟩).2)
  simp only [Ψ, ContinuousLinearMap.toSpanSingleton_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd, tc]
  ext v
  simp

/-- The biholomorphism identifying the native sign-character bundle with the actual canonical
bundle. The inverse is holomorphic by the native finite-dimensional bundle inversion theorem. -/
def characterCanonicalDiffeomorph [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x))) :
    TotalSpace ℂ (hp.characterCore χ).Fiber ≃ₘ^∞⟮𝓘(ℂ, E).prod 𝓘(ℂ),
      𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)⟯
      TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y) :=
  TauCeti.bundleDiffeomorph (E₁ := (hp.characterCore χ).Fiber)
    (characterCanonicalEquiv hq hp η hη₀ χ)
    (contMDiff_characterCanonicalTotalEquiv hq hp η hη₀ χ hχ hη hηh)

/-- The native finite-rank sign-character core is a holomorphic presentation of the actual
canonical bundle, through the existing finite-rank character comparison. -/
def canonicalFiniteRankDiffeomorph [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x))) :
    (hp.characterFiniteRankCore χ).core.TotalSpace ≃ₘ^∞⟮
      𝓘(ℂ, E).prod 𝓘(ℂ, Fin (hp.characterFiniteRankCore χ).rank → ℂ),
      𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)⟯
      TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y) :=
  (hp.characterFiniteRankCoreDiffeomorph 𝓘(ℂ, E) ∞ χ).trans
    (characterCanonicalDiffeomorph hq hp η hη₀ χ hχ hη hηh)

/-- Fiberwise formula of the native finite-rank canonical presentation. -/
@[simp]
theorem canonicalFiniteRankDiffeomorph_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)))
    (p : (hp.characterFiniteRankCore χ).core.TotalSpace) :
    canonicalFiniteRankDiffeomorph hq hp η hη₀ χ hχ hη hηh p =
      ⟨p.proj, characterCanonicalEquiv hq hp η hη₀ χ p.proj (p.snd ⟨0, by simp⟩)⟩ := by
  exact (congrArg (characterCanonicalDiffeomorph hq hp η hη₀ χ hχ hη hηh)
    (hp.characterFiniteRankCoreDiffeomorph_apply 𝓘(ℂ, E) ∞ χ p)).trans
      (TauCeti.bundleDiffeomorph_apply (E₁ := (hp.characterCore χ).Fiber)
        (characterCanonicalEquiv hq hp η hη₀ χ)
        (contMDiff_characterCanonicalTotalEquiv hq hp η hη₀ χ hχ hη hηh) _)


/-- The normalized square trivialization of the sign-character presentation, using the native
character tensor isomorphism. It is independent of compactness and connectedness. -/
def signCharacterSquareIso (χ : ℤˣ →* ℂˣ) :
    hp.characterContMDiffCore 𝓘(ℂ, E) ∞ χ ⊗ hp.characterContMDiffCore 𝓘(ℂ, E) ∞ χ ≅
      𝟙_ (TauCeti.ContMDiffFiniteRankBundleCore 𝓘(ℂ, E) ∞ Y) := by
  exact hp.characterContMDiffCoreMulIso 𝓘(ℂ, E) ∞ χ χ ≪≫
    TauCeti.ContMDiffFiniteRankBundleCore.isoTrivialOfCoordChangeEqId
      (hp.characterContMDiffCore 𝓘(ℂ, E) ∞ (χ * χ))
      (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) fun i j y _ _ ↦ by
        rw [hp.toCore_characterContMDiffCore, hp.characterFiniteRankCore_coordChange,
          mul_apply, Units.val_mul, signCharacter_mul_self χ, one_smul]

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
omit [ChartedSpace E X] in
/-- The native sign-square isomorphism preserves the unique tensor coordinate. -/
theorem signCharacterSquareIso_hom_apply (χ : ℤˣ →* ℂˣ) (y : Y)
    (v : (hp.characterFiniteRankCore χ ⊗ hp.characterFiniteRankCore χ).core.Fiber y)
    (i : Fin 1) :
    (signCharacterSquareIso (E := E) hp χ).hom.toHom.fiberMap y v i =
      v (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) := by
  let B := hp.characterContMDiffCore 𝓘(ℂ, E) ∞ (χ * χ)
  have hB : ∀ i j y, y ∈ B.toCore.core.baseSet i → y ∈ B.toCore.core.baseSet j →
      B.toCore.core.coordChange i j y = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
    intro i j y _ _
    have h := hp.characterFiniteRankCore_coordChange (χ * χ) i j y
    rw [mul_apply, Units.val_mul, signCharacter_mul_self χ, one_smul] at h
    exact h
  let t := TauCeti.ContMDiffFiniteRankBundleCore.isoTrivialOfCoordChangeEqId B
    (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) hB
  let m := hp.characterContMDiffCoreMulIso 𝓘(ℂ, E) ∞ χ χ
  have ht : t.hom.toHom.fiberMap y = ContinuousLinearMap.id ℂ (Fin 1 → ℂ) :=
    (congrArg (fun f ↦ f.fiberMap y)
      (TauCeti.ContMDiffFiniteRankBundleCore.isoTrivialOfCoordChangeEqId_hom_toHom
        B (ContinuousLinearEquiv.refl ℂ (Fin 1 → ℂ)) hB)).trans
      (TauCeti.FiniteRankBundleCore.fiberMap_isoTrivialOfCoordChangeEqId_hom _ _ _ y)
  have hm : m.hom.toHom.fiberMap y = (hp.characterMulFiberEquiv χ χ).toContinuousLinearMap :=
    (congrArg (fun f ↦ f.fiberMap y)
      (hp.characterContMDiffCoreMulIso_hom_toHom 𝓘(ℂ, E) ∞ χ χ)).trans
        (hp.fiberMap_characterFiniteRankCoreMulIso_hom χ χ y)
  have hc := (congrArg (fun f ↦ f.fiberMap y)
    (TauCeti.ContMDiffFiniteRankBundleCore.comp_toHom m.hom t.hom)).trans
      (TauCeti.FiniteRankBundleCore.fiberMap_comp _ _ y)
  change (m.hom ≫ t.hom).toHom.fiberMap y v i = _
  refine (congrFun (DFunLike.congr_fun hc v) i).trans ?_
  refine (congrFun (DFunLike.congr_fun ht (m.hom.toHom.fiberMap y v)) i).trans ?_
  refine (congrFun (DFunLike.congr_fun hm v) i).trans ?_
  exact congrArg (fun j : Fin 1 ↦ v j) (Subsingleton.elim _ _)

/-- The normalized fiberwise trivialization of the actual canonical tensor square. The two
inverse character coordinates are multiplied; sign self-inverseness makes the normalization
independent of the chosen lift. -/
@[expose]
def canonicalSquareFiberEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) :
    (CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y) ≃ₗ[ℂ] ℂ :=
  (TensorProduct.congr
    (characterCanonicalEquiv hq hp η hη₀ χ y).symm.toLinearEquiv
    (characterCanonicalEquiv hq hp η hη₀ χ y).symm.toLinearEquiv).trans
      (TensorProduct.lid ℂ ℂ)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The square trivialization multiplies the two inverse character coordinates on pure tensors. -/
@[simp]
theorem canonicalSquareFiberEquiv_tmul [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) (α β : CanonicalBundle 𝓘(ℂ, E) Y y) :
    let a : ℂ := (characterCanonicalEquiv hq hp η hη₀ χ y).symm α
    let b : ℂ := (characterCanonicalEquiv hq hp η hη₀ χ y).symm β
    canonicalSquareFiberEquiv hq hp η hη₀ χ y (TensorProduct.tmul ℂ α β) = a * b := by
  let e : (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) ≃ₗ[ℂ] ℂ :=
    (characterCanonicalEquiv hq hp η hη₀ χ y).symm.toLinearEquiv
  change (TensorProduct.lid ℂ ℂ) ((TensorProduct.congr e e) (α ⊗ₜ[ℂ] β)) = e α * e β
  let a : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := α
  let b : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := β
  change (TensorProduct.lid ℂ ℂ) ((TensorProduct.congr e e) (a ⊗ₜ[ℂ] b)) = e a * e b
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The preferred transported frame has inverse character coordinate one. -/
@[simp]
theorem characterCanonicalEquiv_symm_preferredFrame [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) :
    (characterCanonicalEquiv hq hp η hη₀ χ y).symm
      (coveringFrame hq η ((hp.characterCore χ).indexAt y)) = (1 : ℂ) := by
  let e : ℂ ≃L[ℂ] (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) :=
    characterCanonicalEquiv hq hp η hη₀ χ y
  have h : (coveringFrame hq η ((hp.characterCore χ).indexAt y) :
      E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) = e (1 : ℂ) := (one_smul ℂ _).symm
  exact (congrArg e.symm h).trans (e.symm_apply_apply (1 : ℂ))

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- At any lift, the square of the transported canonical frame is normalized to one. -/
theorem canonicalSquareFiberEquiv_frame [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x) (x : X) :
    canonicalSquareFiberEquiv hq hp η hη₀ χ (q x)
      (TensorProduct.tmul ℂ (coveringFrame hq η x) (coveringFrame hq η x)) = 1 := by
  let z := (hp.characterCore χ).indexAt (q x)
  let e : ℂ ≃L[ℂ] (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) :=
    characterCanonicalEquiv hq hp η hη₀ χ (q x)
  have hz : q z = q x := by
    dsimp only [z]
    rw [hp.characterCore_def, hp.associatedCore_eq_automorphyCore, hp.automorphyCore_indexAt]
    exact Function.surjInv_eq hp.surjective _
  obtain ⟨g, hx⟩ := hp.apply_eq_iff_mem_orbit.1 hz.symm
  have hf : e.symm (coveringFrame hq η z) = (1 : ℂ) :=
    characterCanonicalEquiv_symm_preferredFrame hq hp η hη₀ χ (q x)
  have hframe : (coveringFrame hq η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) =
      (χ g : ℂ) • (coveringFrame hq η z : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) :=
    by
      let F : X → E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := fun w ↦ coveringFrame hq η w
      have h₁ : F x = F (g • z) := congrArg F hx.symm
      have h₂ : F (g • z) = (χ g : ℂ) • F z :=
        coveringFrame_sign_smul hq hp η χ hχ hη g z
      exact h₁.trans h₂
  have hcoeff : e.symm (coveringFrame hq η x) = (χ g : ℂ) :=
    (congrArg e.symm hframe).trans ((e.symm.map_smul (χ g : ℂ) _).trans (by
      change (χ g : ℂ) * e.symm (coveringFrame hq η z) = (χ g : ℂ)
      rw [hf, mul_one]))
  change e.symm (coveringFrame hq η x) * e.symm (coveringFrame hq η x) = 1
  rw [hcoeff]
  exact signCharacter_mul_self χ g

/-- Fiberwise form of the native finite-rank canonical presentation. -/
@[expose]
def canonicalFiniteFiberEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) :
    (hp.characterFiniteRankCore χ).core.Fiber y ≃L[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).trans
    (characterCanonicalEquiv hq hp η hη₀ χ y)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- Evaluating the unique coordinate of the native rank-one core gives the scalar that
multiplies the transported canonical frame. -/
@[simp]
theorem canonicalFiniteFiberEquiv_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) (v : Fin 1 → ℂ) :
    canonicalFiniteFiberEquiv hq hp η hη₀ χ y v =
      characterCanonicalEquiv hq hp η hη₀ χ y (v 0) := by
  let e := characterCanonicalEquiv hq hp η hη₀ χ y
  change e ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ) v) = e (v 0)
  apply congrArg e
  rw [ContinuousLinearEquiv.coe_funUnique]
  exact congrArg v (Subsingleton.elim (default : Fin 1) 0)

/-- The finite-rank canonical presentation is holomorphic as a fiberwise map on total spaces. -/
theorem contMDiff_canonicalFiniteFiberEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x))) :
    ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, Fin (hp.characterFiniteRankCore χ).rank → ℂ))
      (𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun p : (hp.characterFiniteRankCore χ).core.TotalSpace ↦
        TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) p.proj
          (canonicalFiniteFiberEquiv hq hp η hη₀ χ p.proj p.snd)) := by
  convert (canonicalFiniteRankDiffeomorph hq hp η hη₀ χ hχ hη hηh).contMDiff using 1
  funext p
  exact (congrArg (TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) p.proj)
    (canonicalFiniteFiberEquiv_apply hq hp η hη₀ χ p.proj p.snd)).trans
      (canonicalFiniteRankDiffeomorph_apply hq hp η hη₀ χ hχ hη hηh p).symm

include hp hq in
/-- The actual canonical bundle has a native holomorphic rank-one presentation of exact Picard
order two. The presentation is identified with the canonical bundle on both total spaces and
by complex linear equivalences in every fiber over the identity. -/
theorem exists_canonicalPicardPresentation_order_two [FiniteDimensional ℂ E]
    [CompactSpace X] [ConnectedSpace X]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x))) :
    ∃ (A : TauCeti.ContMDiffFiniteRankBundleCore 𝓘(ℂ, E) ∞ Y) (hA : A.toCore.rank = 1)
      (Φ : A.toCore.core.TotalSpace ≃ₘ^∞⟮𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.toCore.rank → ℂ),
        𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)⟯
        TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y)),
      (∀ p, (Φ p).proj = p.proj) ∧
      (∀ y, ∃ e : A.toCore.core.Fiber y ≃L[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y,
        ∀ v, Φ ⟨y, v⟩ = ⟨y, e v⟩) ∧
      orderOf (TauCeti.ContMDiffPicardGroup.ofRankOne A hA) = 2 := by
  refine ⟨hp.characterContMDiffCore 𝓘(ℂ, E) ∞ χ,
    hp.rank_characterContMDiffCore 𝓘(ℂ, E) ∞ χ,
    canonicalFiniteRankDiffeomorph hq hp η hη₀ χ hχ hη hηh, ?_, ?_, ?_⟩
  · intro p
    exact congrArg TotalSpace.proj
      (canonicalFiniteRankDiffeomorph_apply hq hp η hη₀ χ hχ hη hηh p)
  · intro y
    refine ⟨canonicalFiniteFiberEquiv hq hp η hη₀ χ y, ?_⟩
    intro v
    exact (canonicalFiniteRankDiffeomorph_apply hq hp η hη₀ χ hχ hη hηh ⟨y, v⟩).trans
      (congrArg (TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) y)
        (canonicalFiniteFiberEquiv_apply hq hp η hη₀ χ y v).symm)
  · rw [hp.ofRankOne_characterContMDiffCore]
    exact orderOf_signCharacterPicardHom hq hp χ hχ

section TensorComparison

variable [FiniteDimensional ℂ E]
  (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
  (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
  (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
  (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
    𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
    (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)))
  [∀ y, TopologicalSpace ((hp.characterFiniteRankCore χ).core.Fiber y ⊗[ℂ]
    (hp.characterFiniteRankCore χ).core.Fiber y)]
  [∀ y, IsModuleTopology ℂ ((hp.characterFiniteRankCore χ).core.Fiber y ⊗[ℂ]
    (hp.characterFiniteRankCore χ).core.Fiber y)]
  [∀ y, TopologicalSpace (CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ]
    CanonicalBundle 𝓘(ℂ, E) Y y)]
  [∀ y, IsModuleTopology ℂ (CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ]
    CanonicalBundle 𝓘(ℂ, E) Y y)]

/-- The native character tensor core presents the actual canonical tensor-square bundle.
The fiber tensor products carry their module topology, as in the native tensor-bundle API. -/
def canonicalTensorSquareDiffeomorph :
    (hp.characterFiniteRankCore χ ⊗ hp.characterFiniteRankCore χ).core.TotalSpace ≃ₘ^∞⟮
      𝓘(ℂ, E).prod 𝓘(ℂ, Fin (hp.characterFiniteRankCore χ ⊗
        hp.characterFiniteRankCore χ).rank → ℂ),
      𝓘(ℂ, E).prod 𝓘(ℂ, TauCeti.ProjectiveTensor ℂ
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))⟯
      TotalSpace (TauCeti.ProjectiveTensor ℂ (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))
        (fun y ↦ CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y) :=
  (TauCeti.FiniteRankBundleCore.tensorTotalSpaceDiffeomorph
    (hp.characterFiniteRankCore χ) (hp.characterFiniteRankCore χ) 𝓘(ℂ, E) ∞).trans
      (TauCeti.bundleTensorCongrDiffeomorph
        (canonicalFiniteFiberEquiv hq hp η hη₀ χ) (canonicalFiniteFiberEquiv hq hp η hη₀ χ)
        (contMDiff_canonicalFiniteFiberEquiv hq hp η hη₀ χ hχ hη hηh)
        (contMDiff_canonicalFiniteFiberEquiv hq hp η hη₀ χ hχ hη hηh))

/-- The holomorphic trivialization of the actual canonical tensor-square, transferred through
its native character tensor presentation to the native trivial line. -/
def canonicalSquareDiffeomorph :
    TotalSpace (TauCeti.ProjectiveTensor ℂ (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))
      (fun y ↦ CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y) ≃ₘ^∞⟮
      𝓘(ℂ, E).prod 𝓘(ℂ, TauCeti.ProjectiveTensor ℂ
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)),
      𝓘(ℂ, E).prod 𝓘(ℂ, Fin
        (𝟙_ (TauCeti.ContMDiffFiniteRankBundleCore 𝓘(ℂ, E) ∞ Y)).toCore.rank → ℂ)⟯
      (𝟙_ (TauCeti.ContMDiffFiniteRankBundleCore 𝓘(ℂ, E) ∞ Y)).toCore.core.TotalSpace :=
  (canonicalTensorSquareDiffeomorph hq hp η hη₀ χ hχ hη hηh).symm.trans
    (TauCeti.ContMDiffFiniteRankBundleCore.isoToDiffeomorph (signCharacterSquareIso hp χ))

/-- On pure tensors the native holomorphic square trivialization multiplies the inverse
character coordinates. This fixes its normalization on the actual canonical carrier. -/
theorem canonicalSquareDiffeomorph_tmul (y : Y)
    (α β : CanonicalBundle 𝓘(ℂ, E) Y y) :
    canonicalSquareDiffeomorph hq hp η hη₀ χ hχ hη hηh ⟨y, α ⊗ₜ[ℂ] β⟩ =
      ⟨y, fun _ ↦ canonicalSquareFiberEquiv hq hp η hη₀ χ y (α ⊗ₜ[ℂ] β)⟩ := by
  let A := hp.characterFiniteRankCore χ
  let e := canonicalFiniteFiberEquiv hq hp η hη₀ χ y
  have hinv :
      (canonicalTensorSquareDiffeomorph hq hp η hη₀ χ hχ hη hηh).symm
        ⟨y, α ⊗ₜ[ℂ] β⟩ =
      ⟨y, (TauCeti.FiniteRankBundleCore.tensorFiberEquiv A A y).symm
        (e.symm α ⊗ₜ[ℂ] e.symm β)⟩ := by
    simp only [canonicalTensorSquareDiffeomorph, Diffeomorph.symm_trans',
      Diffeomorph.coe_trans, Function.comp_apply, TauCeti.bundleTensorCongrDiffeomorph_symm_apply,
      TauCeti.bundleTensorCongr_symm, TauCeti.bundleTensorCongr_tmul]
    exact TauCeti.FiniteRankBundleCore.tensorTotalSpaceDiffeomorph_symm_apply A A
      (I := 𝓘(ℂ, E)) (n := ∞) _
  change (TauCeti.ContMDiffFiniteRankBundleCore.isoToDiffeomorph
    (signCharacterSquareIso hp χ))
      ((canonicalTensorSquareDiffeomorph hq hp η hη₀ χ hχ hη hηh).symm
        ⟨y, α ⊗ₜ[ℂ] β⟩) = _
  refine (congrArg (TauCeti.ContMDiffFiniteRankBundleCore.isoToDiffeomorph
    (signCharacterSquareIso hp χ)) hinv).trans ?_
  rw [TauCeti.ContMDiffFiniteRankBundleCore.coe_isoToDiffeomorph]
  refine (VectorBundleCore.CoordinateHom.totalSpaceMap_mk
    (signCharacterSquareIso (E := E) hp χ).hom.toHom y _).trans ?_
  apply congrArg (TotalSpace.mk' (Fin 1 → ℂ) y)
  funext i
  refine (signCharacterSquareIso_hom_apply (E := E) hp χ y _ i).trans ?_
  refine (TauCeti.FiniteRankBundleCore.tensorFiberEquiv_symm_tmul_apply A A y
    (e.symm α) (e.symm β) (0 : Fin 1) (0 : Fin 1)).trans ?_
  rw [canonicalSquareFiberEquiv_tmul]
  have he (γ : CanonicalBundle 𝓘(ℂ, E) Y y) :
      e.symm γ (0 : Fin 1) = (characterCanonicalEquiv hq hp η hη₀ χ y).symm γ := by
    apply (characterCanonicalEquiv hq hp η hη₀ χ y).injective
    exact (canonicalFiniteFiberEquiv_apply hq hp η hη₀ χ y (e.symm γ)).symm.trans
      ((e.apply_symm_apply γ).trans
        ((characterCanonicalEquiv hq hp η hη₀ χ y).apply_symm_apply γ).symm)
  rw [he α, he β]

end TensorComparison

section NormalizedSquare

variable [FiniteDimensional ℂ E]
  (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
  (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
  (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
  (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
    𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
    (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)))

/-- The normalized section of the actual canonical tensor square, defined by inverse character
coordinates. Its value at a lift is the square of the transported top form. -/
def normalizedCanonicalSquareSection (y : Y) :
    CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y :=
  (canonicalSquareFiberEquiv hq hp η hη₀ χ y).symm (1 : ℂ)

include hχ hη in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- Every lift gives exactly the same normalized canonical square section. -/
theorem normalizedCanonicalSquareSection_at_lift (x : X) :
    normalizedCanonicalSquareSection hq hp η hη₀ χ (q x) =
      coveringFrame hq η x ⊗ₜ[ℂ] coveringFrame hq η x := by
  let e := canonicalSquareFiberEquiv hq hp η hη₀ χ (q x)
  have h := canonicalSquareFiberEquiv_frame hq hp η hη₀ χ hχ hη x
  exact (congrArg e.symm h).symm.trans (e.symm_apply_apply _)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The normalized canonical square section never vanishes. -/
theorem normalizedCanonicalSquareSection_ne_zero (y : Y) :
    normalizedCanonicalSquareSection hq hp η hη₀ χ y ≠ 0 := by
  intro h
  have h' := congrArg (canonicalSquareFiberEquiv hq hp η hη₀ χ y) h
  have h₀ : (1 : ℂ) = 0 :=
    (canonicalSquareFiberEquiv hq hp η hη₀ χ y).apply_symm_apply 1 |>.symm.trans
      (h'.trans (map_zero _))
  exact one_ne_zero h₀

include hχ hη in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- On an inverse-branch domain the normalized square section is the tensor square of the
holomorphic pulled-back local canonical frame. -/
theorem normalizedCanonicalSquareSection_eq_local (e : X) {y : Y}
    (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt e).source) :
    normalizedCanonicalSquareSection hq hp η hη₀ χ y =
      localCanonicalFrame hp η e y ⊗ₜ[ℂ] localCanonicalFrame hp η e y := by
  have h := normalizedCanonicalSquareSection_at_lift hq hp η hη₀ χ hχ hη
    (hp.isLocalHomeomorph.localInverseAt e y)
  rw [hp.isLocalHomeomorph.apply_localInverseAt_of_mem hy] at h
  have hf := coveringFrame_eq_localCanonicalFrame hq hp η e hy
  exact h.trans (congrArg (fun α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ ↦ α ⊗ₜ[ℂ] α) hf)

variable [∀ y, TopologicalSpace (CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ]
  CanonicalBundle 𝓘(ℂ, E) Y y)]
  [∀ y, IsModuleTopology ℂ (CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ]
    CanonicalBundle 𝓘(ℂ, E) Y y)]

include hχ hη hηh in
/-- The normalized section is holomorphic on the actual canonical tensor-square total space.
This assertion requires no compactness or connectedness. -/
theorem contMDiff_normalizedCanonicalSquareSection :
    ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, TauCeti.ProjectiveTensor ℂ
      (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))) ∞
      (fun y ↦ TotalSpace.mk' (TauCeti.ProjectiveTensor ℂ
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) y
        (normalizedCanonicalSquareSection hq hp η hη₀ χ y)) := by
  intro y
  let e := (hp.characterCore χ).indexAt y
  have hy : y ∈ (hp.isLocalHomeomorph.localInverseAt e).source := by
    simpa only [e, hp.characterCore_def, hp.associatedCore_baseSet] using
      (hp.characterCore χ).mem_baseSet_at y
  have hf := (contMDiffOn_localCanonicalFrame hq hp η hηh e).contMDiffAt
    ((hp.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds hy)
  apply (hf.tmul_section hf).congr_of_eventuallyEq
  filter_upwards [(hp.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds hy] with z hz
  exact congrArg (TotalSpace.mk' (TauCeti.ProjectiveTensor ℂ
    (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) z)
      (normalizedCanonicalSquareSection_eq_local hq hp η hη₀ χ hχ hη e hz)

variable [∀ y, TopologicalSpace ((hp.characterFiniteRankCore χ).core.Fiber y ⊗[ℂ]
  (hp.characterFiniteRankCore χ).core.Fiber y)]
  [∀ y, IsModuleTopology ℂ ((hp.characterFiniteRankCore χ).core.Fiber y ⊗[ℂ]
    (hp.characterFiniteRankCore χ).core.Fiber y)]

/-- The native square trivialization sends the normalized section to the constant unit section.
This comparison uses the actual canonical tensor bundle and requires no compactness. -/
theorem canonicalSquareDiffeomorph_normalizedSection (y : Y) :
    canonicalSquareDiffeomorph hq hp η hη₀ χ hχ hη hηh
      ⟨y, normalizedCanonicalSquareSection hq hp η hη₀ χ y⟩ =
      ⟨y, fun _ ↦ (1 : ℂ)⟩ := by
  obtain ⟨x, rfl⟩ := hp.surjective y
  refine (congrArg (fun t ↦ canonicalSquareDiffeomorph hq hp η hη₀ χ hχ hη hηh
    ⟨q x, t⟩) (normalizedCanonicalSquareSection_at_lift hq hp η hη₀ χ hχ hη x)).trans ?_
  refine (canonicalSquareDiffeomorph_tmul hq hp η hη₀ χ hχ hη hηh (q x)
    (coveringFrame hq η x) (coveringFrame hq η x)).trans ?_
  exact congrArg (TotalSpace.mk' (Fin 1 → ℂ) (q x))
    (funext fun _ ↦ canonicalSquareFiberEquiv_frame hq hp η hη₀ χ hχ hη x)

end NormalizedSquare

end AnalyticBranches

end SignCharacter

end TauCeti.CanonicalBundle
