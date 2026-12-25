/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorField.Pullback

import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

-- Access the constructor only to supply its missing public characterization.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Differentials of diffeomorphisms

The differentials of a diffeomorphism and its inverse undo each other, so the differential is
nonzero exactly where the tangent space is nontrivial, pulls back only the zero covector to zero
(`Diffeomorph.comp_mfderiv_eq_zero_iff`), pulls back covectors bijectively
(`Diffeomorph.comp_mfderiv_bijective`), and undoes the pullback of vector fields along the
diffeomorphism. Pulling vector fields back is functorial on diffeomorphisms: pulling back along
`h` and along `h⁻¹` are inverse operations (`Diffeomorph.mpullback_symm_mpullback`,
`Diffeomorph.mpullback_mpullback_symm`), and pulling back along a composite is pulling back along
each factor in turn (`Diffeomorph.mpullback_trans`). These are the global forms, for
diffeomorphisms, of Mathlib's pointwise chain rules `VectorField.mpullbackWithin_comp_of_left` and
`VectorField.mpullbackWithin_comp_of_right`.
Differentiability at a point is also preserved by postcomposition with a diffeomorphism, so the
chain rule for postcomposition holds without differentiability assumptions (both for `mfderiv`
and for vector-valued maps via `Diffeomorph.mvfderiv_diffeomorph_comp`), including for maps
intertwined by diffeomorphisms near a point, injectivity of the differential is preserved by
postcomposition, and the tangent images of a map, the ranges of its differentials, are mapped by
the differential under postcomposition. (The corresponding precomposition results hold more
generally for local diffeomorphisms in `TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition`.)
These facts support inverse isometries, calibrated immersions, and transport of curve
differentiability through diffeomorphisms. The underlying equivalence and function of a
diffeomorphism viewed as a partial diffeomorphism are also characterized, for composition with
partial coordinates, and pulling back a `C^m` maximal-atlas chart along a `C^n` diffeomorphism
(`m ≤ n`) preserves membership in the maximal `C^m` atlas (`Diffeomorph.trans_mem_maximalAtlas`,
`Diffeomorph.trans_mem_maximalAtlas_iff`).
The linear map underlying the differential of a diffeomorphism viewed as a linear equivalence
(`Diffeomorph.mfderivToContinuousLinearEquiv_toLinearMap`) is the differential. A diffeomorphism
that is the `k`-th iterate of `f` has the `k`-th iterate of `f⁻¹` as its inverse
(`Diffeomorph.coe_symm_eq_iterate`), and the inverse of an equivariant diffeomorphism is equivariant
(`Diffeomorph.symm_apply_smul`).
-/

public section

open Bundle Manifold Filter
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω}

namespace Diffeomorph

/-- The inverse of the inverse of a diffeomorphism is the diffeomorphism itself. -/
@[simp]
theorem symm_symm (h : M ≃ₘ^n⟮I, J⟯ N) : h.symm.symm = h :=
  Diffeomorph.ext fun _ ↦ rfl

/-- If a diffeomorphism `g` is the `k`-th iterate of `f`, its inverse is the `k`-th iterate of
`f⁻¹`. -/
theorem coe_symm_eq_iterate {f g : M ≃ₘ^n⟮I, I⟯ M} {k : ℕ} (hg : ⇑g = (⇑f)^[k]) :
    ⇑g.symm = (⇑f.symm)^[k] := by
  funext x
  rw [← g.symm_apply_apply ((⇑f.symm)^[k] x), hg,
    Function.RightInverse.iterate (fun y ↦ f.apply_symm_apply y) k x]

/-- The inverse of an equivariant diffeomorphism is equivariant. -/
theorem symm_apply_smul {Γ : Type*} [SMul Γ M] [SMul Γ N] (e : M ≃ₘ^n⟮I, J⟯ N)
    (he : ∀ (g : Γ) x, e (g • x) = g • e x) (g : Γ) (y : N) : e.symm (g • y) = g • e.symm y := by
  conv_lhs => rw [← e.apply_symm_apply y, ← he, e.symm_apply_apply]

/-- The partial equivalence underlying a diffeomorphism viewed as a partial diffeomorphism
is its everywhere-defined equivalence. -/
@[simp]
theorem toPartialDiffeomorph_toPartialEquiv (h : M ≃ₘ^n⟮I, J⟯ N) :
    h.toPartialDiffeomorph.toPartialEquiv = h.toEquiv.toPartialEquiv := (rfl)

/-- A diffeomorphism viewed as a partial diffeomorphism has the diffeomorphism as its function.
Not a simp lemma: `toPartialDiffeomorph_toPartialEquiv` already lets simp prove it. -/
theorem coe_toPartialDiffeomorph (h : M ≃ₘ^n⟮I, J⟯ N) : ⇑h.toPartialDiffeomorph = h := (rfl)

/-- Pulling back a chart `φ` of the maximal `C^m` atlas of `N'` along a `C^n` diffeomorphism
`h : M ≃ₘ^n⟮I, I⟯ N'` (`m ≤ n`) produces a chart of the maximal `C^m` atlas of `M`. -/
theorem trans_mem_maximalAtlas {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N']
    {m : ℕ∞ω} [IsManifold I m M] (h : M ≃ₘ^n⟮I, I⟯ N') (hm : m ≤ n)
    {φ : OpenPartialHomeomorph N' H} (hφ : φ ∈ IsManifold.maximalAtlas I m N') :
    h.toHomeomorph.toOpenPartialHomeomorph.trans φ ∈ IsManifold.maximalAtlas I m M := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨(contMDiffOn_of_mem_maximalAtlas hφ).comp (h.contMDiff.of_le hm).contMDiffOn
      fun _ hx ↦ hx.2,
    (h.symm.contMDiff.of_le hm).comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono Set.inter_subset_left)⟩

/-- Pulling back `φ` along a `C^n` diffeomorphism `h : M ≃ₘ^n⟮I, I⟯ N'` (`m ≤ n`) produces a chart
of the maximal `C^m` atlas of `M` iff `φ` lies in the maximal `C^m` atlas of `N'`. -/
theorem trans_mem_maximalAtlas_iff {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N']
    {m : ℕ∞ω} [IsManifold I m M] [IsManifold I m N'] (h : M ≃ₘ^n⟮I, I⟯ N') (hm : m ≤ n)
    {φ : OpenPartialHomeomorph N' H} :
    h.toHomeomorph.toOpenPartialHomeomorph.trans φ ∈ IsManifold.maximalAtlas I m M ↔
      φ ∈ IsManifold.maximalAtlas I m N' := by
  refine ⟨fun hφ ↦ ?_, h.trans_mem_maximalAtlas hm⟩
  have heq : h.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (h.toHomeomorph.toOpenPartialHomeomorph.trans φ) = φ := by
    ext x <;> simp
  simpa only [heq] using h.symm.trans_mem_maximalAtlas hm hφ

/-- The differentials of a diffeomorphism and its inverse compose to the identity. -/
@[simp]
theorem mfderiv_apply_mfderiv_symm_apply (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (x : M) (v : TangentSpace J (h x)) :
    mfderiv I J h x (mfderiv J I h.symm (h x) v) = v := by
  have hid : (h : M → N) ∘ h.symm = id := funext h.apply_symm_apply
  have hder : mfderiv J J ((h : M → N) ∘ h.symm) (h x) v =
      mfderiv I J h (h.symm (h x)) (mfderiv J I h.symm (h x) v) :=
    mfderiv_comp_apply (h x) (h.mdifferentiable hn (h.symm (h x)))
      (h.symm.mdifferentiable hn (h x)) v
  rw [hid, mfderiv_id, h.symm_apply_apply] at hder
  exact hder.symm

/-- The differential of the inverse undoes the differential of a diffeomorphism. -/
@[simp]
theorem mfderiv_symm_apply_mfderiv_apply (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (x : M) (v : TangentSpace I x) :
    mfderiv J I h.symm (h x) (mfderiv I J h x v) = v := by
  have hh := mfderiv_apply_mfderiv_symm_apply h.symm hn (h x) v
  rw [h.symm_symm, h.symm_apply_apply] at hh
  exact hh

/-- **A constant differential has a constant inverse differential.** If a diffeomorphism `f` of a
manifold modelled on `E` has differential `A` at every point of a nonempty set `s` mapped into
itself by `f⁻¹`, then `A` has a two-sided inverse `B`, and `f⁻¹` has differential `B` at every
point of `s`. -/
theorem exists_mfderiv_symm_eq (f : M ≃ₘ^n⟮I, I⟯ M) (hn : n ≠ 0) {s : Set M} {A : E →L[𝕜] E}
    (hne : s.Nonempty) (hs : Set.MapsTo f.symm s s) (hA : ∀ x ∈ s, mfderiv I I f x = A) :
    ∃ B : E →L[𝕜] E, A.toLinearMap * B.toLinearMap = 1 ∧ B.toLinearMap * A.toLinearMap = 1 ∧
      ∀ x ∈ s, mfderiv I I f.symm x = B := by
  -- At every `y ∈ s`, `D(f⁻¹)_y` is a two-sided inverse of `A = Df_(f⁻¹ y)`.
  have key (y : M) (hy : y ∈ s) (D : E →L[𝕜] E) (hD : mfderiv I I f.symm y = D) :
      A.toLinearMap * D.toLinearMap = 1 ∧ D.toLinearMap * A.toLinearMap = 1 := by
    obtain ⟨x, rfl⟩ := f.surjective y
    have hx : x ∈ s := f.symm_apply_apply x ▸ hs hy
    subst hD
    have h₁ := f.mfderiv_apply_mfderiv_symm_apply hn x
    have h₂ := f.mfderiv_symm_apply_mfderiv_apply hn x
    rw [hA x hx] at h₁ h₂
    exact ⟨LinearMap.ext h₁, LinearMap.ext h₂⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B, hB⟩ : ∃ B : E →L[𝕜] E, mfderiv I I f.symm x₀ = B := ⟨_, rfl⟩
  obtain ⟨hAB, hBA⟩ := key x₀ hx₀ B hB
  refine ⟨B, hAB, hBA, fun x hx ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : E →L[𝕜] E, mfderiv I I f.symm x = D := ⟨_, rfl⟩
  rw [hD, ContinuousLinearMap.coe_injective (left_inv_eq_right_inv (key x hx D hD).2 hAB)]

/-- The differential of a diffeomorphism at `x` is nonzero exactly when the tangent space at `h x`
is nontrivial. -/
theorem mfderiv_ne_zero_iff (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {x : M} :
    mfderiv I J h x ≠ 0 ↔ Nontrivial (TangentSpace J (h x)) := by
  refine ⟨fun h0 ↦ ?_, fun _ h0 ↦ ?_⟩
  · by_contra hs
    rw [not_nontrivial_iff_subsingleton] at hs
    exact h0 (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  · obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace J (h x))
    have hv' := h.mfderiv_apply_mfderiv_symm_apply hn x v
    rw [h0] at hv'
    exact hv (hv'.symm.trans (zero_apply _))

/-- Pulling a covector back along the differential of a diffeomorphism gives zero only for the
zero covector. -/
@[simp]
theorem comp_mfderiv_eq_zero_iff {G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    [Module 𝕜 G] (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (x : M)
    {ξ : TangentSpace J (h x) →L[𝕜] G} : ξ.comp (mfderiv I J h x) = 0 ↔ ξ = 0 := by
  refine ⟨fun hξ ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun hξ ↦ by
    rw [hξ, ContinuousLinearMap.zero_comp]⟩
  -- Evaluate `ξ ∘ dh_x = 0` at `dh⁻¹ v`, and use `dh_x (dh⁻¹ v) = v`. The vector `dh⁻¹ v` lies in
  -- the tangent space at `h⁻¹ (h x)`, equal to the one at `x` only definitionally, so `h'` is
  -- read through `ContinuousLinearMap.comp_apply` by unfolding rather than by rewriting.
  have h' := DFunLike.congr_fun hξ (mfderiv J I h.symm (h x) v)
  exact (congrArg ξ (h.mfderiv_apply_mfderiv_symm_apply hn x v)).symm.trans h'

/-- Pulling covectors back along the differential of a diffeomorphism is a bijection from the
covectors at `h x` to the covectors at `x`. -/
theorem comp_mfderiv_bijective {G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    [Module 𝕜 G] (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (x : M) :
    Function.Bijective fun ξ : TangentSpace J (h x) →L[𝕜] G ↦ ξ.comp (mfderiv I J h x) :=
  ((h.mfderivToContinuousLinearEquiv hn x).symm.arrowCongrEquiv
    (ContinuousLinearEquiv.refl 𝕜 G)).bijective

/-- The differential of a diffeomorphism maps the pullback of a vector field at `x` to the value
of the field at `h x`. -/
@[simp]
theorem mfderiv_apply_mpullback (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (V : Π y : N, TangentSpace J y)
    (x : M) : mfderiv I J h x (VectorField.mpullback I J h V x) = V (h x) :=
  (h.isInvertible_mfderiv hn).self_apply_inverse _

/-- Pulling a vector field back along a composite of diffeomorphisms is pulling it back along the
second and then along the first. -/
theorem mpullback_trans {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    (h : M ≃ₘ^n⟮I, J⟯ N) (h' : N ≃ₘ^n⟮J, K⟯ P) (hn : n ≠ 0) (V : Π z : P, TangentSpace K z) :
    VectorField.mpullback I K (h.trans h') V =
      VectorField.mpullback I J h (VectorField.mpullback J K h' V) := by
  ext x
  have hcomp := VectorField.mpullbackWithin_comp_of_left (I := I) (I' := J) (I'' := K) (V := V)
    (g := h') (f := h) (s := Set.univ) (t := Set.univ) (x₀ := x)
    (h.mdifferentiable hn x).mdifferentiableWithinAt (Set.mapsTo_univ _ _)
    (uniqueMDiffWithinAt_univ I)
    (by rw [mfderivWithin_univ]; exact h'.isInvertible_mfderiv hn)
  rw [coe_trans]
  simpa only [VectorField.mpullbackWithin_univ] using hcomp

/-- Pulling a vector field back along a diffeomorphism and then along its inverse returns the
vector field. -/
@[simp]
theorem mpullback_symm_mpullback (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (V : Π y : N, TangentSpace J y) :
    VectorField.mpullback J I h.symm (VectorField.mpullback I J h V) = V := by
  rw [← mpullback_trans _ _ hn, symm_trans_self, coe_refl, VectorField.mpullback_id]

/-- Pulling a vector field back along the inverse of a diffeomorphism and then along the
diffeomorphism returns the vector field. -/
@[simp]
theorem mpullback_mpullback_symm (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (V : Π x : M, TangentSpace I x) :
    VectorField.mpullback I J h (VectorField.mpullback J I h.symm V) = V := by
  simpa only [symm_symm] using h.symm.mpullback_symm_mpullback hn V

/-- Applying the tangent map of a diffeomorphism and then that of its inverse returns the
original tangent vector. -/
@[simp]
theorem tangentMap_symm_apply (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (z : TangentBundle I M) :
    tangentMap J I h.symm (tangentMap I J h z) = z := by
  rw [← tangentMap_comp_at z ((h.symm.mdifferentiable hn) (h z.proj))
    ((h.mdifferentiable hn) z.proj)]
  have hinv : (h.symm : N → M) ∘ h = id := funext h.symm_apply_apply
  rw [hinv]
  exact congrFun tangentMap_id z

/-- Applying the tangent map of the inverse of a diffeomorphism and then that of the
diffeomorphism returns the original tangent vector. -/
@[simp]
theorem tangentMap_apply_symm (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (z : TangentBundle J N) :
    tangentMap I J h (tangentMap J I h.symm z) = z := by
  have hh := tangentMap_symm_apply h.symm hn z
  rw [h.symm_symm] at hh
  exact hh

/-- The tangent map of the inverse acts on a fibre by the inverse differential. This holds
for every nonzero differentiability order, including finite orders. -/
theorem tangentMap_symm_mk (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    (x : M) (w : TangentSpace J (h x)) :
    tangentMap J I h.symm (Bundle.TotalSpace.mk' F (h x) w) =
      Bundle.TotalSpace.mk' E x ((mfderiv I J h x).inverse w) := by
  have hleft : Function.LeftInverse (tangentMap J I h.symm) (tangentMap I J h) :=
    h.tangentMap_symm_apply hn
  apply hleft.injective
  rw [h.tangentMap_apply_symm hn]
  exact congrArg (Bundle.TotalSpace.mk' F (h x))
    ((h.isInvertible_mfderiv hn).self_apply_inverse w).symm

/-- Postcomposition with a diffeomorphism preserves differentiability at a point. -/
theorem mdifferentiableAt_diffeomorph_comp_iff (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    {f : P → M} {x : P} :
    MDifferentiableAt K J (h ∘ f) x ↔ MDifferentiableAt K I f x := by
  constructor
  · intro hf
    have hg := (h.symm.mdifferentiable hn (h (f x))).comp x hf
    have heq : (h.symm : N → M) ∘ ((h : M → N) ∘ f) = f := by
      funext y
      exact h.symm_apply_apply (f y)
    rw [heq] at hg
    exact hg
  · intro hf
    exact (h.mdifferentiable hn (f x)).comp x hf

/-- The linear map underlying the differential of a diffeomorphism, viewed as a linear equivalence,
is the differential. -/
theorem mfderivToContinuousLinearEquiv_toLinearMap (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (x : M) :
    (h.mfderivToContinuousLinearEquiv hn x).toLinearEquiv.toLinearMap =
      (mfderiv I J h x).toLinearMap :=
  congrArg ContinuousLinearMap.toLinearMap (h.mfderivToContinuousLinearEquiv_coe hn)

section TangentImage

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G' : Type*} [TopologicalSpace G'] {L : ModelWithCorners 𝕜 F' G'}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace G' Q]

/-- **Chain rule for postcomposition with a diffeomorphism.** The differential of `h ∘ f` at `x`
is `dh ∘ df`. No differentiability of `f` is assumed: when `f` is not differentiable at `x`,
neither is `h ∘ f`, and both sides are zero. -/
theorem mfderiv_diffeomorph_comp (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (f : P → M) (x : P) :
    mfderiv K J (h ∘ f) x = (mfderiv I J h (f x)).comp (mfderiv K I f x) := by
  by_cases hf : MDifferentiableAt K I f x
  · exact mfderiv_comp x (h.mdifferentiable hn (f x)) hf
  · have hhf : ¬MDifferentiableAt K J (h ∘ f) x :=
      (h.mdifferentiableAt_diffeomorph_comp_iff hn).not.mpr hf
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hhf,
      ContinuousLinearMap.comp_zero]

/-- **Chain rule for postcomposition with a normed-space diffeomorphism.** For a map `f` from a
manifold to `E`, the derivative of `h ∘ f` at `x`, read in `F`, is `Dh(f x) ∘ df`. No
differentiability of `f` is assumed: when `f` is not differentiable at `x`, neither is `h ∘ f`,
and both sides vanish. -/
theorem mvfderiv_diffeomorph_comp (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0)
    (f : P → E) (x : P) :
    mvfderiv K (h ∘ f) x = (fderiv 𝕜 h (f x)).comp (mvfderiv K f x) := by
  by_cases hf : MDifferentiableAt K 𝓘(𝕜, E) f x
  · ext v
    exact TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (h.mdifferentiable hn (f x)).differentiableAt hf v
  · have hhf : ¬MDifferentiableAt K 𝓘(𝕜, F) (h ∘ f) x :=
      (h.mdifferentiableAt_diffeomorph_comp_iff hn).not.mpr hf
    rw [TauCeti.mvfderiv_eq_zero_iff.mpr (mfderiv_zero_of_not_mdifferentiableAt hf),
      TauCeti.mvfderiv_eq_zero_iff.mpr (mfderiv_zero_of_not_mdifferentiableAt hhf),
      ContinuousLinearMap.comp_zero]

/-- The linear equivalence `Diffeomorph.mfderivToContinuousLinearEquiv` acts on tangent vectors
by the differential. -/
@[simp]
theorem mfderivToContinuousLinearEquiv_apply (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (x : M)
    (v : TangentSpace I x) : h.mfderivToContinuousLinearEquiv hn x v = mfderiv I J h x v := by
  rw [← ContinuousLinearEquiv.coe_coe, h.mfderivToContinuousLinearEquiv_coe hn]

/-- **Chain rule for a square of diffeomorphisms.** If `h' ∘ f` and `g ∘ h` agree near `x`, for
diffeomorphisms `h` and `h'`, then `dg_(h x) ∘ dh_x = dh'_(f x) ∘ df_x`. This covers conjugation by
a diffeomorphism, `h' = h`. No differentiability of `f` or `g` is assumed. -/
theorem mfderiv_apply_mfderiv_of_comp_eventuallyEq (h : M ≃ₘ^n⟮I, J⟯ N)
    {h' : P ≃ₘ^n⟮K, L⟯ Q} (hn : n ≠ 0) {f : M → P} {g : N → Q} {x : M}
    (hfg : h' ∘ f =ᶠ[𝓝 x] g ∘ h) (v : TangentSpace I x) :
    mfderiv J L g (h x) (mfderiv I J h x v) = mfderiv K L h' (f x) (mfderiv I K f x v) := by
  have h₁ := h'.mfderiv_diffeomorph_comp (K := I) hn f x
  have h₂ := (h.isLocalDiffeomorph x).mfderiv_comp (I' := L) hn g
  have h₃ := congrArg (· v) (hfg.mfderiv_eq (I := I) (I' := L))
  simp only [h₁, h₂, ContinuousLinearMap.comp_apply] at h₃
  exact h₃.symm

/-- Postcomposition with a diffeomorphism maps tangent images by its differential: the range of
the differential of `h ∘ f` at `x` is the image of the range of the differential of `f` under the
linear equivalence `dh`, `Diffeomorph.mfderivToContinuousLinearEquiv`.
No differentiability of `f` is assumed. -/
theorem range_mfderiv_diffeomorph_comp (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) (f : P → M) (x : P) :
    LinearMap.range (mfderiv K J (h ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv K I f x).toLinearMap).map
        (h.mfderivToContinuousLinearEquiv hn (f x)).toLinearEquiv.toLinearMap := by
  rw [h.mfderiv_diffeomorph_comp hn, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    h.mfderivToContinuousLinearEquiv_toLinearMap hn]

/-- Postcomposition with a diffeomorphism preserves injectivity of the differential at the point.
No differentiability of `f` is assumed. -/
theorem mfderiv_diffeomorph_comp_injective_iff (h : M ≃ₘ^n⟮I, J⟯ N) (hn : n ≠ 0) {f : P → M}
    {x : P} :
    Function.Injective (mfderiv K J (h ∘ f) x) ↔ Function.Injective (mfderiv K I f x) := by
  rw [h.mfderiv_diffeomorph_comp hn, ContinuousLinearMap.coe_comp]
  exact (h.isInvertible_mfderiv hn).injective.of_comp_iff _

end TangentImage

end Diffeomorph

end
