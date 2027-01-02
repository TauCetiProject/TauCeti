/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.LocalInverse
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Manifold.Quotient.Covering
public import TauCeti.Geometry.Manifold.Quotient.Picard
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical.Pullback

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
open TauCeti TauCeti.CanonicalBundle
open scoped Manifold ContDiff Topology TensorProduct

/-- A character of the group of signs that inverts the marked generator is not the trivial
character. -/
private theorem signCharacter_ne_one {χ : ℤˣ →* ℂˣ} (hχ : χ (-1) = -1) : χ ≠ 1 := by
  intro h
  rw [h, one_apply] at hχ
  have h' : (1 : ℂ) = -1 := congrArg Units.val hχ
  norm_num at h'

namespace IsLocalHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y] {q : X → Y}

/-- The local canonical frame read through an actual inverse branch of a local homeomorphism:
the source form at the branch value, pulled back by the differential of the branch. The branch
through `e` is defined on the open set `(hq.localInverseAt e).source`. -/
def localCanonicalFrame (hq : IsLocalHomeomorph q)
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (e : X) (y : Y) :
    CanonicalBundle 𝓘(ℂ, E) Y y :=
  (η (hq.localInverseAt e y)).compContinuousLinearMap
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (hq.localInverseAt e) y)

/-- The local canonical frame is evaluated on the images under the differential of the branch. -/
@[simp]
theorem localCanonicalFrame_apply (hq : IsLocalHomeomorph q)
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (e : X) (y : Y)
    (v : Fin (finrank ℂ E) → TangentSpace 𝓘(ℂ, E) y) :
    hq.localCanonicalFrame η e y v =
      η (hq.localInverseAt e y)
        (fun i ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (hq.localInverseAt e) y : E →L[ℂ] E) (v i)) := (rfl)

end IsLocalHomeomorph

namespace IsLocalDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y]
  {q : X → Y} (hq : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ q)

/-- The frame in the quotient canonical fiber obtained by transporting the given source top form
along the inverse complex differential of the covering map, in every argument. -/
def coveringFrame (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X) :
    CanonicalBundle 𝓘(ℂ, E) Y (q x) :=
  (η x).compContinuousLinearMap
    ((hq x).mfderivToContinuousLinearEquiv (by simp)).symm.toContinuousLinearMap

/-- The transported frame is evaluated on inverse images under the covering differential. -/
@[simp]
theorem coveringFrame_apply (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X)
    (v : Fin (finrank ℂ E) → TangentSpace 𝓘(ℂ, E) (q x)) :
    hq.coveringFrame η x v =
      η x (fun i ↦ ((hq x).mfderivToContinuousLinearEquiv (by simp)).symm (v i)) := (rfl)

/-- Pulling the transported frame back by the actual covering differential recovers the form. -/
theorem coveringFrame_comp_mfderiv (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X) :
    (hq.coveringFrame η x).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q x) = η x := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    coveringFrame_apply,
    (hq x).mfderivToContinuousLinearEquiv_symm_mfderiv_apply (by simp)]

/-- A nowhere-zero source form gives a nonzero frame in the actual target canonical fiber. -/
theorem coveringFrame_ne_zero (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    {x : X} (hη : η x ≠ 0) : hq.coveringFrame η x ≠ 0 := by
  intro h
  apply hη
  rw [← hq.coveringFrame_comp_mfderiv η x, h]
  ext v
  simp

section FiberEquivalence

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- The coefficient of a transported nowhere-zero form in any model-space basis is nonzero. -/
theorem coveringFrame_apply_basis_ne_zero
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) {x : X} (hη : η x ≠ 0)
    (b : Basis (Fin (finrank ℂ E)) ℂ E) : hq.coveringFrame η x b ≠ 0 :=
  ((hq.coveringFrame η x).map_basis_ne_zero_iff b).2 (hq.coveringFrame_ne_zero η hη)

/-- The fiberwise complex linear equivalence defined by a transported nowhere-zero form.
Its inverse divides the coefficient of a top form by the nonzero coefficient of the frame. -/
def coveringFrameEquiv (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X)
    (hη : η x ≠ 0) : ℂ ≃L[ℂ] CanonicalBundle 𝓘(ℂ, E) Y (q x) := by
  let b := finBasis ℂ E
  let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := hq.coveringFrame η x
  have hc : α b ≠ 0 := hq.coveringFrame_apply_basis_ne_zero η hη b
  let e : ℂ ≃L[ℂ] (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) :=
    { toLinearEquiv :=
        { toFun := fun c ↦ c • α
          invFun := fun β ↦ β b / α b
          left_inv := by
            intro c
            simp only [smul_apply, smul_eq_mul, mul_div_cancel_right₀ c hc]
          right_inv := by
            intro β
            refine b.ext_topForm ?_
            rw [smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc]
          map_add' := by intro c d; exact add_smul c d α
          map_smul' := by intro c d; exact (smul_smul c d α).symm }
      continuous_toFun := continuous_id.smul continuous_const
      continuous_invFun := (ContinuousAlternatingMap.apply ℂ E ℂ b).continuous.div_const _ }
  exact e

/-- The forward fiber equivalence multiplies the transported canonical frame. -/
@[simp]
theorem coveringFrameEquiv_apply (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X)
    (hη : η x ≠ 0) (c : ℂ) :
    hq.coveringFrameEquiv η x hη c = c • hq.coveringFrame η x := (rfl)

/-- The inverse fiber equivalence reads the coefficient and divides by the frame coefficient. -/
@[simp]
theorem coveringFrameEquiv_symm_apply
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (x : X) (hη : η x ≠ 0)
    (α : CanonicalBundle 𝓘(ℂ, E) Y (q x)) :
    (hq.coveringFrameEquiv η x hη).symm α =
      α (finBasis ℂ E) / hq.coveringFrame η x (finBasis ℂ E) := (rfl)

end FiberEquivalence

section Equivariance

variable [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
  {G : Type*} [Group G] [MulAction G X] (hp : IsQuotientCoveringMap q G)

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- **Scalar transport of a canonical frame along a deck transformation.** If the pullback of the
source form under the deck transformation `g` is `c • η` at the single point `x`, then the frames
transported from `g • x` and from `x` differ by the same scalar `c`. Neither a character nor
global equivariance is needed. -/
theorem coveringFrame_smul_of_pullback_eq (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    (c : ℂ) (g : G) {x : X}
    (hη : (η (g • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x) = c • η x) :
    hq.coveringFrame η (g • x) = c • hq.coveringFrame η x := by
  ext v
  let w : Fin (finrank ℂ E) → E := fun i ↦
    ((hq x).mfderivToContinuousLinearEquiv (by simp)).symm (v i)
  have h := congrArg (fun α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ ↦ α w) hη
  have hw : (fun i ↦
      ((hq (g • x)).mfderivToContinuousLinearEquiv (by simp)).symm (v i)) =
      (fun i ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x : E →L[ℂ] E) (w i)) :=
    funext fun i ↦
      (hq.mfderiv_smul_mfderivToContinuousLinearEquiv_symm hp (by simp) g x (v i)).symm
  -- Unfold the canonical fiber to the alternating-map type, so that both sides are literal
  -- applications of an alternating map to a tuple.
  change (η (g • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
    (fun i ↦ ((hq (g • x)).mfderivToContinuousLinearEquiv (by simp)).symm (v i)) =
      c * ((η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) w)
  exact (congrArg (η (g • x)) hw).trans (by
    -- Same unfolding as above, now for the hypothesis `h`.
    change (η (g • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (fun i ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x : E →L[ℂ] E) (w i)) =
      c * (η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) w at h
    exact h)

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- A character-equivariant source form gives character-equivariant transported canonical frames.
The assumption is on the pullback of the actual source form under each deck transformation. -/
theorem coveringFrame_smul (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    (χ : G →* ℂˣ) (g : G) {x : X}
    (hη : (η (g • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (g • ·) x) = (χ g : ℂ) • η x) :
    hq.coveringFrame η (g • x) = (χ g : ℂ) • hq.coveringFrame η x :=
  hq.coveringFrame_smul_of_pullback_eq hp η (χ g : ℂ) g hη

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
        (CanonicalBundle 𝓘(ℂ, E) Y) y₀ ⟨q x, hq.coveringFrame η x⟩).2 b =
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
  -- Unfold the local abbreviation `L` only.
  change b.det (fun i ↦ L (b i)) = LinearMap.det L
  simpa only [Function.comp_def, b.det_self, mul_one] using b.det_comp L b

end Coordinates

section SignCharacter

variable [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y]
  [MulAction ℤˣ X] (hp : IsQuotientCoveringMap q ℤˣ)

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- Anti-invariance under the marked nonidentity deck transformation gives a sign change of the
actual transported canonical form. -/
theorem coveringFrame_neg_one
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) {x : X}
    (hη : (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x) :
    hq.coveringFrame η ((-1 : ℤˣ) • x) = -hq.coveringFrame η x := by
  refine (hq.coveringFrame_smul_of_pullback_eq hp η (-1 : ℂ) (-1 : ℤˣ)
    (hη.trans (neg_one_smul ℂ (η x)).symm)).trans
      (neg_one_smul ℂ (hq.coveringFrame η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- A character on the marked double-cover group, nontrivial on the marked generator, acts on
transported canonical frames by exactly that character. Only generator anti-invariance is input. -/
theorem coveringFrame_sign_smul
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (χ : ℤˣ →* ℂˣ)
    (hχ : χ (-1) = -1) {x : X}
    (hη : (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (g : ℤˣ) :
    hq.coveringFrame η (g • x) = (χ g : ℂ) • hq.coveringFrame η x := by
  rcases Int.isUnit_eq_one_or g.isUnit with h | h
  · have hg : g = 1 := Units.ext h
    subst g
    let α : X → E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := fun z ↦ hq.coveringFrame η z
    -- Unfold the local abbreviation `α` only.
    change α ((1 : ℤˣ) • x) = (χ 1 : ℂ) • α x
    rw [one_smul, map_one, Units.val_one, one_smul]
  · have hg : g = -1 := Units.ext h
    subst g
    let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := hq.coveringFrame η x
    let β : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := hq.coveringFrame η ((-1 : ℤˣ) • x)
    have hs : (χ (-1) : ℂ) = -1 := congrArg Units.val hχ
    have hb : β = -α := hq.coveringFrame_neg_one hp η hη
    -- Unfold the local abbreviations `α` and `β` only.
    change β = (χ (-1) : ℂ) • α
    rw [hs]
    exact hb.trans (neg_one_smul ℂ α).symm

include hp in
omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- Switching the marked sheet preserves the square of the actual transported canonical frame. -/
theorem coveringFrame_tensorSquare_neg_one
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) {x : X}
    (hη : (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x) :
    TensorProduct.tmul ℂ (hq.coveringFrame η ((-1 : ℤˣ) • x))
        (hq.coveringFrame η ((-1 : ℤˣ) • x)) =
      TensorProduct.tmul ℂ (hq.coveringFrame η x) (hq.coveringFrame η x) := by
  let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := hq.coveringFrame η x
  have h : (hq.coveringFrame η ((-1 : ℤˣ) • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) = -α :=
    hq.coveringFrame_neg_one hp η hη
  -- Unfold the canonical fibers to the alternating-map type, where `neg_one_smul` applies.
  change (hq.coveringFrame η ((-1 : ℤˣ) • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
    ⊗ₜ[ℂ] (hq.coveringFrame η ((-1 : ℤˣ) • x) : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) =
      α ⊗ₜ[ℂ] α
  exact (congrArg (fun β : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ ↦ β ⊗ₜ[ℂ] β) h).trans
    (by
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
      exact neg_neg (α ⊗ₜ[ℂ] α))

/-- The actual character line fiber is identified complex linearly with the target canonical
fiber using the preferred lift. This construction needs neither compactness nor connectedness. -/
def characterCanonicalEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) :
    ℂ ≃L[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y :=
  hq.coveringFrameEquiv η ((hp.characterCore χ).indexAt y) (hη _)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- In the preferred character-bundle coordinates, the comparison multiplies the canonical
frame transported from the preferred lift. -/
@[simp]
theorem characterCanonicalEquiv_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) (c : ℂ) :
    hq.characterCanonicalEquiv hp η hη χ y c =
      (c : ℂ) • hq.coveringFrame η ((hp.characterCore χ).indexAt y) := (rfl)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- In the character chart through any lift, the comparison is multiplication by the frame
transported from that same lift. Sign self-inverseness makes this independent of the lift. -/
theorem characterCanonicalEquiv_eq_localTriv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (x : X) (c : ℂ) :
    hq.characterCanonicalEquiv hp η hη₀ χ (q x) c =
      (((hp.characterCore χ).localTriv x ⟨q x, c⟩).2 : ℂ) • hq.coveringFrame η x := by
  -- Unfold `characterCanonicalEquiv`, which is by definition multiplication of the frame
  -- transported from the preferred lift.
  change c • (hq.coveringFrame η ((hp.characterCore χ).indexAt (q x)) :
    E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) =
    (((hp.characterCore χ).localTriv x ⟨q x, c⟩).2 : ℂ) •
      (hq.coveringFrame η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
  rw [VectorBundleCore.localTriv_apply, hp.characterCore_coordChange_apply]
  have hz : q ((hp.characterCore χ).indexAt (q x)) = q x := by
    rw [hp.characterCore_def, hp.associatedCore_indexAt]
    exact Function.surjInv_eq hp.surjective _
  generalize (hp.characterCore χ).indexAt (q x) = z at hz ⊢
  obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hz.symm
  rw [hp.map_smul, hp.deckChange_self_smul,
    hq.coveringFrame_sign_smul hp η χ hχ (hη z) g, smul_smul]
  let α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := hq.coveringFrame η z
  -- Unfold the local abbreviation `α` only.
  change c • α = (((χ g : ℂ) * c) * (χ g : ℂ)) • α
  have hscalar : ((χ g : ℂ) * c) * (χ g : ℂ) = c := by
    calc
      _ = c * ((χ g : ℂ) * (χ g : ℂ)) := by ring
      _ = c := by rw [MonoidHom.signCharacter_val_mul_self χ g, mul_one]
  exact congrArg (fun k : ℂ ↦ k • α) hscalar.symm

/-- The comparison and its inverse act on the actual native bundle total spaces over the
identity of the quotient. Holomorphic regularity is a separate assertion. -/
def characterCanonicalTotalEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) :
    TotalSpace ℂ (hp.characterCore χ).Fiber ≃
      TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y) where
  toFun p := ⟨p.proj, hq.characterCanonicalEquiv hp η hη χ p.proj p.snd⟩
  invFun p := ⟨p.proj, (hq.characterCanonicalEquiv hp η hη χ p.proj).symm p.snd⟩
  left_inv p := by
    cases p with
    | mk y c =>
      exact congrArg (fun v : ℂ ↦ (⟨y, v⟩ : TotalSpace ℂ (hp.characterCore χ).Fiber))
        ((hq.characterCanonicalEquiv hp η hη χ y).symm_apply_apply c)
  right_inv p := by cases p; simp

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The total-space comparison is the fiber comparison over the same quotient point. -/
@[simp]
theorem characterCanonicalTotalEquiv_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (p : TotalSpace ℂ (hp.characterCore χ).Fiber) :
    hq.characterCanonicalTotalEquiv hp η hη χ p =
      ⟨p.proj, hq.characterCanonicalEquiv hp η hη χ p.proj p.snd⟩ := (rfl)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The inverse total-space comparison is the inverse fiber comparison over the same point. -/
@[simp]
theorem characterCanonicalTotalEquiv_symm_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ)
    (p : TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y)) :
    (hq.characterCanonicalTotalEquiv hp η hη χ).symm p =
      ⟨p.proj, (hq.characterCanonicalEquiv hp η hη χ p.proj).symm p.snd⟩ := (rfl)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The total-space comparison preserves the actual quotient base point. -/
@[simp]
theorem characterCanonicalTotalEquiv_proj [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (p : TotalSpace ℂ (hp.characterCore χ).Fiber) :
    (hq.characterCanonicalTotalEquiv hp η hη χ p).proj = p.proj := (rfl)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The inverse total-space comparison also preserves the quotient base point. -/
@[simp]
theorem characterCanonicalTotalEquiv_symm_proj [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ)
    (p : TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y)) :
    ((hq.characterCanonicalTotalEquiv hp η hη χ).symm p).proj = p.proj := (rfl)

section AnalyticBranches

include hq in
omit [MulAction ℤˣ X] in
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
        (hq.isLocalHomeomorph.localCanonicalFrame η e y))
      (hq.isLocalHomeomorph.localInverseAt e).source := by
  intro y hy
  exact (TauCeti.CanonicalBundle.contMDiffAt_pullback η (hη _)
    ((hq.isLocalHomeomorph.contMDiffOn_localInverseAt hq e).contMDiffAt
      ((hq.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds hy))).contMDiffWithinAt

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] [MulAction ℤˣ X] in
/-- The differential of a local inverse branch is the actual inverse covering differential.
Thus its pullback frame agrees with inverse-differential transport, in every argument. -/
theorem coveringFrame_eq_localCanonicalFrame
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (e : X) {y : Y}
    (hy : y ∈ (hq.isLocalHomeomorph.localInverseAt e).source) :
    hq.coveringFrame η (hq.isLocalHomeomorph.localInverseAt e y) =
      hq.isLocalHomeomorph.localCanonicalFrame η e y := by
  let Φ := hq.isLocalHomeomorph.localInverseAt e
  have hΦ := ((hq.isLocalHomeomorph.contMDiffOn_localInverseAt hq e).contMDiffAt
    (Φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hΦs : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) Φ.symm (Φ y) := by
    simpa only [Φ, IsLocalHomeomorph.localInverseAt_symm] using
      hq.contMDiff.mdifferentiable (by simp) (Φ y)
  have hinv (v : E) : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q (Φ y)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) Φ y v) = v := by
    have h := (hq.isLocalHomeomorph.localInverseAt e).mfderiv_symm_apply_mfderiv_apply
      hy hΦ hΦs v
    rw [hq.isLocalHomeomorph.localInverseAt_symm e] at h
    exact h
  let A : E ≃L[ℂ] E := (hq (Φ y)).mfderivToContinuousLinearEquiv (by simp)
  have hA : A.toContinuousLinearMap = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) q (Φ y) :=
    (hq (Φ y)).mfderivToContinuousLinearEquiv_coe (by simp)
  have heq (v : E) : A.symm v = (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) Φ y : E →L[ℂ] E) v := by
    apply A.injective
    exact (A.apply_symm_apply v).trans ((hinv v).symm.trans
      (DFunLike.congr_fun hA _).symm)
  ext v
  -- `ext` left the two sides as applications of the canonical fibers; unfold them to the
  -- alternating-map type.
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
    (e : X) {y : Y} (hy : y ∈ (hq.isLocalHomeomorph.localInverseAt e).source)
    (c : ℂ) :
    hq.characterCanonicalEquiv hp η hη₀ χ y c =
      (((hp.characterCore χ).localTriv e ⟨y, c⟩).2 : ℂ) •
        hq.isLocalHomeomorph.localCanonicalFrame η e y := by
  let ρ := (Units.map (algebraMap ℂ (ℂ →L[ℂ] ℂ)).toMonoidHom).comp χ
  have hcoords := hp.localTriv_associatedCore_apply_snd ρ (fun _ ↦ (c : ℂ)) hy
  -- Unfold `characterCore` to the associated core it is defined to be, as in `characterCore_def`.
  change (((hp.associatedCore ρ).localTriv e ⟨y, c⟩).2 : ℂ) =
    ((hp.associatedSectionEquiv ρ (fun _ ↦ (c : ℂ)) :
      {f : X → ℂ // ∀ g x, f (g • x) = (ρ g : ℂ →L[ℂ] ℂ) (f x)}).val)
      (hq.isLocalHomeomorph.localInverseAt e y) at hcoords
  have hread := hp.associatedSectionEquiv_apply_coe ρ (fun _ ↦ c)
    (hq.isLocalHomeomorph.localInverseAt e y)
  have hcoords' := hcoords.trans hread
  rw [hq.isLocalHomeomorph.apply_localInverseAt_of_mem hy] at hcoords'
  have hcoords : (((hp.characterCore χ).localTriv e ⟨y, c⟩).2 : ℂ) =
      (((hp.characterCore χ).localTriv (hq.isLocalHomeomorph.localInverseAt e y)
        ⟨y, c⟩).2 : ℂ) := by
    rw [hp.characterCore_def]
    exact hcoords'
  have h := hq.characterCanonicalEquiv_eq_localTriv hp η hη₀ χ hχ hη
    (hq.isLocalHomeomorph.localInverseAt e y) c
  rw [hq.isLocalHomeomorph.apply_localInverseAt_of_mem hy] at h
  rw [hq.coveringFrame_eq_localCanonicalFrame η e hy, ← hcoords] at h
  exact h

include hq in
omit [IsManifold 𝓘(ℂ, E) 1 X] [MulAction ℤˣ X] in
/-- The canonical chart coefficient of a local transported frame does not vanish as soon as the
source form is nonzero at the point of the branch. -/
theorem localCanonicalFrame_coordinate_ne_zero
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x)
    (e : X) (y₀ : Y) {y : Y}
    (hy : y ∈ (hq.isLocalHomeomorph.localInverseAt e).source)
    (hη : η (hq.isLocalHomeomorph.localInverseAt e y) ≠ 0)
    (hy₀ : y ∈ (chartAt E y₀).source) (b : Basis (Fin (finrank ℂ E)) ℂ E) :
    (trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (CanonicalBundle 𝓘(ℂ, E) Y) y₀
        ⟨y, hq.isLocalHomeomorph.localCanonicalFrame η e y⟩).2 b ≠ 0 := by
  have hn : hq.isLocalHomeomorph.localCanonicalFrame η e y ≠ 0 := by
    rw [← hq.coveringFrame_eq_localCanonicalFrame η e hy]
    exact hq.coveringFrame_ne_zero η hη
  intro h
  apply hn
  have hf := eq_smul_coordForm (b := b) hy₀ (hq.isLocalHomeomorph.localCanonicalFrame η e y)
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
    (hy : y ∈ (hq.isLocalHomeomorph.localInverseAt e).source)
    (hy₀ : y ∈ (chartAt E y₀).source) (b : Basis (Fin (finrank ℂ E)) ℂ E)
    (α : CanonicalBundle 𝓘(ℂ, E) Y y) :
    (((hp.characterCore χ).localTriv e
      ⟨y, (hq.characterCanonicalEquiv hp η hη₀ χ y).symm α⟩).2 : ℂ) =
      (trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (CanonicalBundle 𝓘(ℂ, E) Y) y₀ ⟨y, α⟩).2 b /
      (trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (CanonicalBundle 𝓘(ℂ, E) Y) y₀
          ⟨y, hq.isLocalHomeomorph.localCanonicalFrame η e y⟩).2 b := by
  have h := hq.characterCanonicalEquiv_eq_localCanonicalFrame hp η hη₀ χ hχ hη e hy
    ((hq.characterCanonicalEquiv hp η hη₀ χ y).symm α)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  conv_rhs => rw [h]
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    smul_apply, smul_eq_mul, Function.comp_def]
  let c : ℂ := ((hp.characterCore χ).localTriv e
    ⟨y, (hq.characterCanonicalEquiv hp η hη₀ χ y).symm α⟩).2
  let k : ℂ := (hq.isLocalHomeomorph.localCanonicalFrame η e y) (fun i ↦
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) y₀).symmL ℂ y) (b i))
  have hk : k ≠ 0 := by
    simpa only [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using
      hq.localCanonicalFrame_coordinate_ne_zero η e y₀ hy (hη₀ _) hy₀ b
  -- Unfold the local abbreviations `c` and `k` only.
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
      (hq.characterCanonicalTotalEquiv hp η hη₀ χ) := by
  apply TauCeti.contMDiff_bundleMap_of_contMDiffAt_coordinates
    (E₁ := (hp.characterCore χ).Fiber)
    (fun y c ↦ hq.characterCanonicalEquiv hp η hη₀ χ y c)
  intro a
  let e := (hp.characterCore χ).indexAt a
  let tc := trivializationAt (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
    (CanonicalBundle 𝓘(ℂ, E) Y) a
  -- Mathlib's bundled scalar-multiplication map `w ↦ (c ↦ c • w)`, used as such: no map is
  -- rebuilt here and no identification with another map is proved.
  let Ψ := fun y ↦ (ContinuousLinearMap.lsmul ℂ ℂ).flip
    (tc ⟨y, hq.isLocalHomeomorph.localCanonicalFrame η e y⟩).2
  have ha : a ∈ (hq.isLocalHomeomorph.localInverseAt e).source := by
    simpa only [e, hp.characterCore_def, hp.associatedCore_baseSet] using
      (hp.characterCore χ).mem_baseSet_at a
  have hf := (hq.contMDiffOn_localCanonicalFrame η hηh e).contMDiffAt
    ((hq.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds ha)
  have hc := (Bundle.contMDiffAt_totalSpace_iff.mp hf).2
  have hΨ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ →L[ℂ] E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) ∞ Ψ a := by
    have h := (ContinuousLinearMap.contDiff (𝕜 := ℂ) (n := ∞)
      (E := E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (F := ℂ →L[ℂ] E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      ((ContinuousLinearMap.lsmul ℂ ℂ).flip)).comp_contMDiffAt hc
    exact h
  refine ⟨Ψ, hΨ, ?_⟩
  intro y hy c
  let d : ℂ := c
  have hys : y ∈ (hq.isLocalHomeomorph.localInverseAt e).source := by
    have h := hy.1
    rw [(hp.characterCore χ).trivializationAt, ← VectorBundleCore.localTrivAt_def] at h
    -- Unfold `characterCore` to the associated core in the membership hypothesis.
    change y ∈ ((hp.characterCore χ).localTriv e).baseSet at h
    rw [hp.characterCore_def, hp.associatedCore_localTriv_baseSet] at h
    exact h
  -- Unfold the local abbreviation `tc` only.
  change (tc ⟨y, hq.characterCanonicalEquiv hp η hη₀ χ y d⟩).2 =
    Ψ y (trivializationAt ℂ (hp.characterCore χ).Fiber a ⟨y, d⟩).2
  rw [(hp.characterCore χ).trivializationAt, ← VectorBundleCore.localTrivAt_def]
  rw [hq.characterCanonicalEquiv_eq_localCanonicalFrame hp η hη₀ χ hχ hη e hys d]
  -- Unfold the local abbreviation `tc` only.
  change (tc ⟨y, (((hp.characterCore χ).localTriv e ⟨y, d⟩).2 : ℂ) •
    hq.isLocalHomeomorph.localCanonicalFrame η e y⟩).2 =
      Ψ y (((hp.characterCore χ).localTriv e ⟨y, d⟩).2)
  simp only [Ψ, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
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
    (hq.characterCanonicalEquiv hp η hη₀ χ)
    (hq.contMDiff_characterCanonicalTotalEquiv hp η hη₀ χ hχ hη hηh)

/-- The biholomorphism is the fiber comparison over the same quotient point. -/
@[simp]
theorem characterCanonicalDiffeomorph_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)))
    (p : TotalSpace ℂ (hp.characterCore χ).Fiber) :
    hq.characterCanonicalDiffeomorph hp η hη₀ χ hχ hη hηh p =
      ⟨p.proj, hq.characterCanonicalEquiv hp η hη₀ χ p.proj p.snd⟩ :=
  TauCeti.bundleDiffeomorph_apply (E₁ := (hp.characterCore χ).Fiber)
    (hq.characterCanonicalEquiv hp η hη₀ χ)
    (hq.contMDiff_characterCanonicalTotalEquiv hp η hη₀ χ hχ hη hηh) p

/-- The inverse biholomorphism is the inverse fiber comparison over the same quotient point. -/
@[simp]
theorem characterCanonicalDiffeomorph_symm_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)))
    (p : TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y)) :
    (hq.characterCanonicalDiffeomorph hp η hη₀ χ hχ hη hηh).symm p =
      ⟨p.proj, (hq.characterCanonicalEquiv hp η hη₀ χ p.proj).symm p.snd⟩ :=
  TauCeti.bundleDiffeomorph_symm_apply (E₁ := (hp.characterCore χ).Fiber)
    (hq.characterCanonicalEquiv hp η hη₀ χ)
    (hq.contMDiff_characterCanonicalTotalEquiv hp η hη₀ χ hχ hη hηh) p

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
    (hq.characterCanonicalDiffeomorph hp η hη₀ χ hχ hη hηh)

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
    hq.canonicalFiniteRankDiffeomorph hp η hη₀ χ hχ hη hηh p =
      ⟨p.proj, hq.characterCanonicalEquiv hp η hη₀ χ p.proj (p.snd ⟨0, by simp⟩)⟩ :=
  (congrArg (hq.characterCanonicalDiffeomorph hp η hη₀ χ hχ hη hηh)
    (hp.characterFiniteRankCoreDiffeomorph_apply 𝓘(ℂ, E) ∞ χ p)).trans
    (hq.characterCanonicalDiffeomorph_apply hp η hη₀ χ hχ hη hηh _)

/-- The inverse of the native finite-rank canonical presentation puts the inverse fiber
comparison into the unique coordinate. -/
@[simp]
theorem canonicalFiniteRankDiffeomorph_symm_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
    (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
    (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
      𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)))
    (p : TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y)) :
    (hq.canonicalFiniteRankDiffeomorph hp η hη₀ χ hχ hη hηh).symm p =
      ⟨p.proj, (fun _ ↦ (hq.characterCanonicalEquiv hp η hη₀ χ p.proj).symm p.snd :
        Fin (hp.characterFiniteRankCore χ).rank → ℂ)⟩ :=
  (congrArg (hp.characterFiniteRankCoreDiffeomorph 𝓘(ℂ, E) ∞ χ).symm
    (hq.characterCanonicalDiffeomorph_symm_apply hp η hη₀ χ hχ hη hηh p)).trans
    (hp.characterFiniteRankCoreDiffeomorph_symm_apply 𝓘(ℂ, E) ∞ χ _)

/-- Fiberwise form of the native finite-rank canonical presentation. -/
def canonicalFiniteFiberEquiv [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) :
    (hp.characterFiniteRankCore χ).core.Fiber y ≃L[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).trans
    (hq.characterCanonicalEquiv hp η hη₀ χ y)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- Evaluating the unique coordinate of the native rank-one core gives the scalar that
multiplies the transported canonical frame. -/
@[simp]
theorem canonicalFiniteFiberEquiv_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) (v : Fin 1 → ℂ) :
    hq.canonicalFiniteFiberEquiv hp η hη₀ χ y v =
      hq.characterCanonicalEquiv hp η hη₀ χ y (v 0) := by
  let e := hq.characterCanonicalEquiv hp η hη₀ χ y
  -- Unfold the local abbreviation `e` only.
  change e ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ) v) = e (v 0)
  apply congrArg e
  rw [ContinuousLinearEquiv.coe_funUnique]
  exact congrArg v (Subsingleton.elim (default : Fin 1) 0)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] in
/-- The inverse of the rank-one fiber comparison, read as a single coordinate. -/
@[simp]
theorem canonicalFiniteFiberEquiv_symm_apply [FiniteDimensional ℂ E]
    (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
    (χ : ℤˣ →* ℂˣ) (y : Y) (α : CanonicalBundle 𝓘(ℂ, E) Y y) (i : Fin 1) :
    (hq.canonicalFiniteFiberEquiv hp η hη₀ χ y).symm α i =
      (hq.characterCanonicalEquiv hp η hη₀ χ y).symm α := (rfl)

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
          (hq.canonicalFiniteFiberEquiv hp η hη₀ χ p.proj p.snd)) := by
  convert (hq.canonicalFiniteRankDiffeomorph hp η hη₀ χ hχ hη hηh).contMDiff using 1
  funext p
  exact (congrArg (TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) p.proj)
    (hq.canonicalFiniteFiberEquiv_apply hp η hη₀ χ p.proj p.snd)).trans
      (hq.canonicalFiniteRankDiffeomorph_apply hp η hη₀ χ hχ hη hηh p).symm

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
    ∃ (A : ContMDiffFiniteRankBundleCore 𝓘(ℂ, E) ∞ Y) (hA : A.toCore.rank = 1)
      (Φ : A.toCore.core.TotalSpace ≃ₘ^∞⟮𝓘(ℂ, E).prod 𝓘(ℂ, Fin A.toCore.rank → ℂ),
        𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)⟯
        TotalSpace (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) Y)),
      (∀ p, (Φ p).proj = p.proj) ∧
      (∀ y, ∃ e : A.toCore.core.Fiber y ≃L[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y,
        ∀ v, Φ ⟨y, v⟩ = ⟨y, e v⟩) ∧
      orderOf (ContMDiffPicardGroup.ofRankOne A hA) = 2 := by
  refine ⟨hp.characterContMDiffCore 𝓘(ℂ, E) ∞ χ,
    hp.rank_characterContMDiffCore 𝓘(ℂ, E) ∞ χ,
    hq.canonicalFiniteRankDiffeomorph hp η hη₀ χ hχ hη hηh, ?_, ?_, ?_⟩
  · intro p
    exact congrArg TotalSpace.proj
      (hq.canonicalFiniteRankDiffeomorph_apply hp η hη₀ χ hχ hη hηh p)
  · intro y
    refine ⟨hq.canonicalFiniteFiberEquiv hp η hη₀ χ y, ?_⟩
    intro v
    exact (hq.canonicalFiniteRankDiffeomorph_apply hp η hη₀ χ hχ hη hηh ⟨y, v⟩).trans
      (congrArg (TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) y)
        (hq.canonicalFiniteFiberEquiv_apply hp η hη₀ χ y v).symm)
  · rw [hp.ofRankOne_characterContMDiffCore]
    exact hp.orderOf_signCharacterPicardHom (hq.contMDiff.mdifferentiable (by simp)) (by simp)
      (signCharacter_ne_one hχ)

section TensorComparison

variable [FiniteDimensional ℂ E]
  (η : ∀ x, CanonicalBundle 𝓘(ℂ, E) X x) (hη₀ : ∀ x, η x ≠ 0)
  (χ : ℤˣ →* ℂˣ) (hχ : χ (-1) = -1)
  (hη : ∀ x, (η ((-1 : ℤˣ) • x)).compContinuousLinearMap
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((-1 : ℤˣ) • ·) x) = -η x)
  (hηh : ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod
    𝓘(ℂ, E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) ∞
    (fun x ↦ TotalSpace.mk' (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) x (η x)))

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hη hηh in
/-- The normalized fiberwise trivialization of the actual canonical tensor square: the two
inverse character coordinates of the preferred lift are multiplied. Its normalization is
independent of the chosen lift exactly because the marked sheet change negates the transported
frame and so preserves its square; see
`IsLocalDiffeomorph.canonicalSquareFiberEquiv_frame`. -/
def canonicalSquareFiberEquiv (y : Y) :
    (CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y) ≃ₗ[ℂ] ℂ :=
  (TensorProduct.congr
    (hq.characterCanonicalEquiv hp η hη₀ χ y).symm.toLinearEquiv
    (hq.characterCanonicalEquiv hp η hη₀ χ y).symm.toLinearEquiv).trans
      (TensorProduct.lid ℂ ℂ)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hη hηh in
/-- The square trivialization multiplies the two inverse character coordinates on pure tensors. -/
@[simp]
theorem canonicalSquareFiberEquiv_tmul (y : Y) (α β : CanonicalBundle 𝓘(ℂ, E) Y y) :
    hq.canonicalSquareFiberEquiv hp η hη₀ χ y (TensorProduct.tmul ℂ α β) =
      ((hq.characterCanonicalEquiv hp η hη₀ χ y).symm α) *
        ((hq.characterCanonicalEquiv hp η hη₀ χ y).symm β) := by
  let e : (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) ≃ₗ[ℂ] ℂ :=
    (hq.characterCanonicalEquiv hp η hη₀ χ y).symm.toLinearEquiv
  let a : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := α
  let b : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := β
  -- Unfold the local abbreviations `e`, `a` and `b` only.
  change (TensorProduct.lid ℂ ℂ) ((TensorProduct.congr e e) (a ⊗ₜ[ℂ] b)) = e a * e b
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hη hηh in
/-- The preferred transported frame has inverse character coordinate one. -/
@[simp]
theorem characterCanonicalEquiv_symm_preferredFrame (y : Y) :
    (hq.characterCanonicalEquiv hp η hη₀ χ y).symm
      (hq.coveringFrame η ((hp.characterCore χ).indexAt y)) = (1 : ℂ) := by
  let e : ℂ ≃L[ℂ] (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) :=
    hq.characterCanonicalEquiv hp η hη₀ χ y
  have h : (hq.coveringFrame η ((hp.characterCore χ).indexAt y) :
      E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) = e (1 : ℂ) := (one_smul ℂ _).symm
  exact (congrArg e.symm h).trans (e.symm_apply_apply (1 : ℂ))

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hηh in
include hη in
/-- At any lift, the square of the transported canonical frame is normalized to one. Only the
anti-invariance of the source form is used: the two lifts differ by a deck transformation, and
the marked one negates the frame, leaving its square unchanged. -/
theorem canonicalSquareFiberEquiv_frame (x : X) :
    hq.canonicalSquareFiberEquiv hp η hη₀ χ (q x)
      (TensorProduct.tmul ℂ (hq.coveringFrame η x) (hq.coveringFrame η x)) = 1 := by
  set z := (hp.characterCore χ).indexAt (q x) with hzdef
  set α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ := hq.coveringFrame η z with hαdef
  have hz : q z = q x := by
    rw [hzdef, hp.characterCore_def, hp.associatedCore_indexAt]
    exact Function.surjInv_eq hp.surjective _
  obtain ⟨g, hx⟩ := hp.apply_eq_iff_mem_orbit.1 hz.symm
  have hf : (hq.characterCanonicalEquiv hp η hη₀ χ (q x)).symm α = (1 : ℂ) :=
    hq.characterCanonicalEquiv_symm_preferredFrame hp η hη₀ χ (q x)
  -- The two lifts differ by a deck element, which is either the identity or the marked one; the
  -- marked one negates the transported frame, so the frame at `x` is the preferred frame up to
  -- sign and its square is normalized either way. No property of `χ` is used.
  have hpm : (hq.coveringFrame η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) = α ∨
      (hq.coveringFrame η x : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) = -α := by
    rcases Int.isUnit_eq_one_or g.isUnit with h | h
    · left
      rw [show g = (1 : ℤˣ) from Units.ext h] at hx
      simp only [one_smul] at hx
      rw [hαdef, hx]
    · right
      rw [show g = (-1 : ℤˣ) from Units.ext h] at hx
      rw [hαdef, ← hx]
      exact hq.coveringFrame_neg_one hp η (hη z)
  rw [hq.canonicalSquareFiberEquiv_tmul hp η hη₀ χ (q x)]
  rcases hpm with h | h
  · rw [h, hf, one_mul]
  · have hs : (hq.characterCanonicalEquiv hp η hη₀ χ (q x)).symm (hq.coveringFrame η x) =
        (-1 : ℂ) := by
      rw [h]
      exact (map_neg _ α).trans (congrArg Neg.neg hf)
    rw [hs]
    norm_num

variable [∀ y, TopologicalSpace ((hp.characterFiniteRankCore χ).core.Fiber y ⊗[ℂ]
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
      𝓘(ℂ, E).prod 𝓘(ℂ, ProjectiveTensor ℂ
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))⟯
      TotalSpace (ProjectiveTensor ℂ (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))
        (fun y ↦ CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y) :=
  (FiniteRankBundleCore.tensorTotalSpaceDiffeomorph
    (hp.characterFiniteRankCore χ) (hp.characterFiniteRankCore χ) 𝓘(ℂ, E) ∞).trans
      (TauCeti.bundleTensorCongrDiffeomorph
        (hq.canonicalFiniteFiberEquiv hp η hη₀ χ) (hq.canonicalFiniteFiberEquiv hp η hη₀ χ)
        (hq.contMDiff_canonicalFiniteFiberEquiv hp η hη₀ χ hχ hη hηh)
        (hq.contMDiff_canonicalFiniteFiberEquiv hp η hη₀ χ hχ hη hηh))

/-- The tensor comparison is the fiberwise tensor square of the rank-one comparison. -/
@[simp]
theorem canonicalTensorSquareDiffeomorph_apply
    (p : (hp.characterFiniteRankCore χ ⊗ hp.characterFiniteRankCore χ).core.TotalSpace) :
    hq.canonicalTensorSquareDiffeomorph hp η hη₀ χ hχ hη hηh p =
      ⟨p.proj, TauCeti.bundleTensorCongr (hq.canonicalFiniteFiberEquiv hp η hη₀ χ)
        (hq.canonicalFiniteFiberEquiv hp η hη₀ χ) p.proj
        ((FiniteRankBundleCore.tensorFiberEquiv (hp.characterFiniteRankCore χ)
          (hp.characterFiniteRankCore χ) p.proj) p.snd)⟩ := by
  refine Eq.trans (congrArg (TauCeti.bundleTensorCongrDiffeomorph
    (hq.canonicalFiniteFiberEquiv hp η hη₀ χ) (hq.canonicalFiniteFiberEquiv hp η hη₀ χ)
    (hq.contMDiff_canonicalFiniteFiberEquiv hp η hη₀ χ hχ hη hηh)
    (hq.contMDiff_canonicalFiniteFiberEquiv hp η hη₀ χ hχ hη hηh))
      (FiniteRankBundleCore.tensorTotalSpaceDiffeomorph_apply _ _ (I := 𝓘(ℂ, E)) (n := ∞) p)) ?_
  exact TauCeti.bundleTensorCongrDiffeomorph_apply _ _ _ _ _

/-- The inverse tensor comparison is the inverse of the fiberwise tensor square of the rank-one
comparison, on every element of the fiber. -/
@[simp]
theorem canonicalTensorSquareDiffeomorph_symm_apply
    (p : TotalSpace (ProjectiveTensor ℂ (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))
      (fun y ↦ CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y)) :
    (hq.canonicalTensorSquareDiffeomorph hp η hη₀ χ hχ hη hηh).symm p =
      ⟨p.proj, (FiniteRankBundleCore.tensorFiberEquiv (hp.characterFiniteRankCore χ)
        (hp.characterFiniteRankCore χ) p.proj).symm
          ((TauCeti.bundleTensorCongr (hq.canonicalFiniteFiberEquiv hp η hη₀ χ)
            (hq.canonicalFiniteFiberEquiv hp η hη₀ χ) p.proj).symm p.snd)⟩ := by
  simp only [canonicalTensorSquareDiffeomorph, Diffeomorph.symm_trans',
    Diffeomorph.coe_trans, Function.comp_apply, TauCeti.bundleTensorCongrDiffeomorph_symm_apply]
  exact FiniteRankBundleCore.tensorTotalSpaceDiffeomorph_symm_apply _ _
    (I := 𝓘(ℂ, E)) (n := ∞) _

/-- The holomorphic trivialization of the actual canonical tensor-square, transferred through
its native character tensor presentation to the native trivial line. -/
def canonicalSquareDiffeomorph :
    TotalSpace (ProjectiveTensor ℂ (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)
      (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))
      (fun y ↦ CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y) ≃ₘ^∞⟮
      𝓘(ℂ, E).prod 𝓘(ℂ, ProjectiveTensor ℂ
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)),
      𝓘(ℂ, E).prod 𝓘(ℂ, Fin
        (𝟙_ (ContMDiffFiniteRankBundleCore 𝓘(ℂ, E) ∞ Y)).toCore.rank → ℂ)⟯
      (𝟙_ (ContMDiffFiniteRankBundleCore 𝓘(ℂ, E) ∞ Y)).toCore.core.TotalSpace :=
  (hq.canonicalTensorSquareDiffeomorph hp η hη₀ χ hχ hη hηh).symm.trans
    (ContMDiffFiniteRankBundleCore.isoToDiffeomorph
      (hp.signCharacterSquareIso 𝓘(ℂ, E) ∞ χ))

/-- **The square trivialization is the normalized fiber comparison.** On every element of the
canonical tensor-square fiber, not only on pure tensors, the holomorphic square trivialization
is the single coordinate `canonicalSquareFiberEquiv`. -/
@[simp]
theorem canonicalSquareDiffeomorph_apply (y : Y)
    (t : CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y) :
    hq.canonicalSquareDiffeomorph hp η hη₀ χ hχ hη hηh ⟨y, t⟩ =
      ⟨y, fun _ ↦ hq.canonicalSquareFiberEquiv hp η hη₀ χ y t⟩ := by
  let A := hp.characterFiniteRankCore χ
  let e := hq.canonicalFiniteFiberEquiv hp η hη₀ χ
  have key : ∀ u : CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y,
      ((FiniteRankBundleCore.tensorFiberEquiv A A y).symm
          ((TauCeti.bundleTensorCongr e e y).symm u))
          (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) =
        hq.canonicalSquareFiberEquiv hp η hη₀ χ y u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul α β =>
      refine Eq.trans ?_ (hq.canonicalSquareFiberEquiv_tmul hp η hη₀ χ y α β).symm
      rw [TauCeti.bundleTensorCongr_symm, TauCeti.bundleTensorCongr_tmul]
      refine (FiniteRankBundleCore.tensorFiberEquiv_symm_tmul_apply A A y
        ((e y).symm α) ((e y).symm β) (0 : Fin 1) (0 : Fin 1)).trans ?_
      rw [hq.canonicalFiniteFiberEquiv_symm_apply hp η hη₀ χ y α (0 : Fin 1),
        hq.canonicalFiniteFiberEquiv_symm_apply hp η hη₀ χ y β (0 : Fin 1)]
    | add u₁ u₂ h₁ h₂ =>
      have hadd : ((FiniteRankBundleCore.tensorFiberEquiv A A y).symm
            ((TauCeti.bundleTensorCongr e e y).symm (u₁ + u₂)))
            (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) =
          ((FiniteRankBundleCore.tensorFiberEquiv A A y).symm
            ((TauCeti.bundleTensorCongr e e y).symm u₁))
            (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) +
          ((FiniteRankBundleCore.tensorFiberEquiv A A y).symm
            ((TauCeti.bundleTensorCongr e e y).symm u₂))
            (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) := by
        rw [map_add, map_add]
        rfl
      rw [hadd, h₁, h₂, map_add]
  -- Unfold `canonicalSquareDiffeomorph` to the composition of the tensor comparison with the
  -- square isomorphism that defines it.
  change (ContMDiffFiniteRankBundleCore.isoToDiffeomorph
    (hp.signCharacterSquareIso 𝓘(ℂ, E) ∞ χ))
      ((hq.canonicalTensorSquareDiffeomorph hp η hη₀ χ hχ hη hηh).symm ⟨y, t⟩) = _
  rw [hq.canonicalTensorSquareDiffeomorph_symm_apply hp η hη₀ χ hχ hη hηh ⟨y, t⟩,
    ContMDiffFiniteRankBundleCore.coe_isoToDiffeomorph]
  refine (VectorBundleCore.CoordinateHom.totalSpaceMap_mk
    (hp.signCharacterSquareIso 𝓘(ℂ, E) ∞ χ).hom.toHom y _).trans ?_
  apply congrArg (TotalSpace.mk' (Fin 1 → ℂ) y)
  funext i
  exact (hp.fiberMap_signCharacterSquareIso_hom 𝓘(ℂ, E) ∞ χ y _ i).trans (key t)

/-- The inverse square trivialization is the inverse of the normalized fiber comparison. -/
@[simp]
theorem canonicalSquareDiffeomorph_symm_apply (y : Y) (v : Fin 1 → ℂ) :
    (hq.canonicalSquareDiffeomorph hp η hη₀ χ hχ hη hηh).symm ⟨y, v⟩ =
      ⟨y, (hq.canonicalSquareFiberEquiv hp η hη₀ χ y).symm (v 0)⟩ := by
  refine (hq.canonicalSquareDiffeomorph hp η hη₀ χ hχ hη hηh).toEquiv.symm_apply_eq.2 ?_
  refine Eq.trans ?_ (hq.canonicalSquareDiffeomorph_apply hp η hη₀ χ hχ hη hηh y
    ((hq.canonicalSquareFiberEquiv hp η hη₀ χ y).symm (v 0))).symm
  exact congrArg (TotalSpace.mk' (Fin 1 → ℂ) y) (funext fun i ↦
    (congrArg v (Subsingleton.elim i (0 : Fin 1))).trans
      ((hq.canonicalSquareFiberEquiv hp η hη₀ χ y).apply_symm_apply (v 0)).symm)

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

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hη hηh in
/-- The normalized section of the actual canonical tensor square: the element whose two inverse
character coordinates multiply to one. At every lift it is the tensor square of the transported
top form (`IsLocalDiffeomorph.normalizedCanonicalSquareSection_at_lift`), which is what makes it
independent of the lift; that statement needs the anti-invariance of the source form, and
holomorphy of the section needs the source form to be holomorphic. -/
def normalizedCanonicalSquareSection (y : Y) :
    CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ] CanonicalBundle 𝓘(ℂ, E) Y y :=
  (hq.canonicalSquareFiberEquiv hp η hη₀ χ y).symm (1 : ℂ)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hη hηh in
/-- The square trivialization sends the normalized section to one. -/
@[simp]
theorem canonicalSquareFiberEquiv_normalizedCanonicalSquareSection (y : Y) :
    hq.canonicalSquareFiberEquiv hp η hη₀ χ y
      (hq.normalizedCanonicalSquareSection hp η hη₀ χ y) = 1 :=
  (hq.canonicalSquareFiberEquiv hp η hη₀ χ y).apply_symm_apply 1

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hηh in
include hη in
/-- Every lift gives exactly the same normalized canonical square section. -/
theorem normalizedCanonicalSquareSection_at_lift (x : X) :
    hq.normalizedCanonicalSquareSection hp η hη₀ χ (q x) =
      hq.coveringFrame η x ⊗ₜ[ℂ] hq.coveringFrame η x := by
  let e := hq.canonicalSquareFiberEquiv hp η hη₀ χ (q x)
  have h := hq.canonicalSquareFiberEquiv_frame hp η hη₀ χ hη x
  exact (congrArg e.symm h).symm.trans (e.symm_apply_apply _)

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hη hηh in
/-- The normalized canonical square section never vanishes. -/
theorem normalizedCanonicalSquareSection_ne_zero (y : Y) :
    hq.normalizedCanonicalSquareSection hp η hη₀ χ y ≠ 0 := by
  intro h
  have h' := congrArg (hq.canonicalSquareFiberEquiv hp η hη₀ χ y) h
  have h₀ : (1 : ℂ) = 0 :=
    (hq.canonicalSquareFiberEquiv hp η hη₀ χ y).apply_symm_apply 1 |>.symm.trans
      (h'.trans (map_zero _))
  exact one_ne_zero h₀

omit [IsManifold 𝓘(ℂ, E) 1 X] [IsManifold 𝓘(ℂ, E) 1 Y] hχ hηh in
include hη in
/-- On an inverse-branch domain the normalized square section is the tensor square of the
pulled-back local canonical frame. -/
theorem normalizedCanonicalSquareSection_eq_local (e : X) {y : Y}
    (hy : y ∈ (hq.isLocalHomeomorph.localInverseAt e).source) :
    hq.normalizedCanonicalSquareSection hp η hη₀ χ y =
      hq.isLocalHomeomorph.localCanonicalFrame η e y ⊗ₜ[ℂ]
        hq.isLocalHomeomorph.localCanonicalFrame η e y := by
  have h := hq.normalizedCanonicalSquareSection_at_lift hp η hη₀ χ hη
    (hq.isLocalHomeomorph.localInverseAt e y)
  rw [hq.isLocalHomeomorph.apply_localInverseAt_of_mem hy] at h
  have hf := hq.coveringFrame_eq_localCanonicalFrame η e hy
  exact h.trans (congrArg (fun α : E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ ↦ α ⊗ₜ[ℂ] α) hf)

variable [∀ y, TopologicalSpace (CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ]
  CanonicalBundle 𝓘(ℂ, E) Y y)]
  [∀ y, IsModuleTopology ℂ (CanonicalBundle 𝓘(ℂ, E) Y y ⊗[ℂ]
    CanonicalBundle 𝓘(ℂ, E) Y y)]

omit hχ in
include hη hηh in
/-- The normalized section is holomorphic on the actual canonical tensor-square total space.
This assertion requires no compactness or connectedness. -/
theorem contMDiff_normalizedCanonicalSquareSection :
    ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, ProjectiveTensor ℂ
      (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ))) ∞
      (fun y ↦ TotalSpace.mk' (ProjectiveTensor ℂ
        (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) y
        (hq.normalizedCanonicalSquareSection hp η hη₀ χ y)) := by
  intro y
  let e := (hp.characterCore χ).indexAt y
  have hy : y ∈ (hq.isLocalHomeomorph.localInverseAt e).source := by
    simpa only [e, hp.characterCore_def, hp.associatedCore_baseSet] using
      (hp.characterCore χ).mem_baseSet_at y
  have hf := (hq.contMDiffOn_localCanonicalFrame η hηh e).contMDiffAt
    ((hq.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds hy)
  apply (hf.tmul_section hf).congr_of_eventuallyEq
  filter_upwards [(hq.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds hy] with z hz
  exact congrArg (TotalSpace.mk' (ProjectiveTensor ℂ
    (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ) (E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ)) z)
      (hq.normalizedCanonicalSquareSection_eq_local hp η hη₀ χ hη e hz)

variable [∀ y, TopologicalSpace ((hp.characterFiniteRankCore χ).core.Fiber y ⊗[ℂ]
  (hp.characterFiniteRankCore χ).core.Fiber y)]
  [∀ y, IsModuleTopology ℂ ((hp.characterFiniteRankCore χ).core.Fiber y ⊗[ℂ]
    (hp.characterFiniteRankCore χ).core.Fiber y)]

/-- The native square trivialization sends the normalized section to the constant unit section.
This comparison uses the actual canonical tensor bundle and requires no compactness. -/
theorem canonicalSquareDiffeomorph_normalizedSection (y : Y) :
    hq.canonicalSquareDiffeomorph hp η hη₀ χ hχ hη hηh
      ⟨y, hq.normalizedCanonicalSquareSection hp η hη₀ χ y⟩ =
      ⟨y, fun _ ↦ (1 : ℂ)⟩ := by
  obtain ⟨x, rfl⟩ := hp.surjective y
  refine (congrArg (fun t ↦ hq.canonicalSquareDiffeomorph hp η hη₀ χ hχ hη hηh
    ⟨q x, t⟩) (hq.normalizedCanonicalSquareSection_at_lift hp η hη₀ χ hη x)).trans ?_
  refine (hq.canonicalSquareDiffeomorph_apply hp η hη₀ χ hχ hη hηh (q x) _).trans ?_
  exact congrArg (TotalSpace.mk' (Fin 1 → ℂ) (q x))
    (funext fun _ ↦ hq.canonicalSquareFiberEquiv_frame hp η hη₀ χ hη x)

end NormalizedSquare

end AnalyticBranches

end SignCharacter

end IsLocalDiffeomorph
