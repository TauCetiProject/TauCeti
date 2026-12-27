/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Liouville.Domain
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.PartialDiffeomorph
import TauCeti.Geometry.Symplectic.Liouville.Subdomain

/-!
# Liouville hypersurfaces in contact manifolds

A **Liouville hypersurface** in a contact manifold `(Y, ξ)` is a compact hypersurface with boundary
`F₀ ⊂ Y` together with a contact form `α` for `ξ`, defined near `F₀`, whose restriction makes `F₀` a
Liouville domain: `d(α|_{F₀})` is symplectic and the Liouville field of `α|_{F₀}` points strictly
outwards along `∂F₀`.

Here, as for `TauCeti.IsLiouvilleDomain`, the compact domain `F₀` is given inside a manifold `F` of
the same dimension: `j : F → Y` is a smooth embedding of codimension one, and `F₀ = j(W)` for a
subset `W` of `F` which is a Liouville domain for `d(j^* α)` with primitive `j^* α`
(`TauCeti.IsLiouvilleHypersurface`). The form `α` is defined on all of `Y`, but it is only required
to be a contact form with kernel `ξ` near `j(W)`.

The Reeb vector field of `α` is transverse to a Liouville hypersurface
(`TauCeti.IsLiouvilleHypersurface.reebVectorField_notMem_range_mfderiv`). The notion does not depend
on the coorientation of `ξ`: `α` may be replaced by `c α` for a constant `c ≠ 0`
(`TauCeti.isLiouvilleHypersurface_smul_iff`). It is local near the hypersurface, in `F`
(`TauCeti.IsLiouvilleHypersurface.restrictOpens`) and in `Y`
(`TauCeti.IsLiouvilleHypersurface.of_partialDiffeomorph`).

## Main definitions

* `TauCeti.IsLiouvilleHypersurface`: the image of `W` under a codimension-one embedding is a
  Liouville hypersurface of a hyperplane field, with contact form `α` near it.

## Main results

* `TauCeti.SmoothForm.IsContactForm.isLiouvilleHypersurface_iff`: for a contact form on `Y` and its
  contact distribution, only the dimension and the Liouville domain have to be checked.
* `TauCeti.isLiouvilleHypersurface_iff_kerDistribution`: the hyperplane field only enters through
  the condition that it is the kernel of `α` near the hypersurface.
* `TauCeti.IsLiouvilleHypersurface.reebVectorField_notMem_range_mfderiv`: the Reeb vector field is
  transverse to a Liouville hypersurface.
* `TauCeti.isLiouvilleHypersurface_smul_iff`: rescaling the contact form by a nonzero constant.
* `TauCeti.IsLiouvilleHypersurface.restrictOpens`: shrinking the ambient hypersurface `F` to an open
  neighbourhood of `W`.
* `TauCeti.IsLiouvilleHypersurface.of_partialDiffeomorph`: a partial diffeomorphism preserving the
  contact forms carries Liouville hypersurfaces to Liouville hypersurfaces.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Definition 2.14.
-/

public section

open Filter Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E H Y E' G F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G] {J : ModelWithCorners ℝ E' G}
  [TopologicalSpace F] [ChartedSpace G F] [IsManifold J ∞ F]
  {D : (y : Y) → Submodule ℝ (TangentSpace I y)} {α : SmoothForm I Y ℝ 1}
  {j : SmoothEmbedding J I ∞ F Y} {W : Set F}

/-- Let `D` be a hyperplane field on `Y`, `α` a one-form on `Y`, `j : F → Y` a smooth embedding and
`W` a subset of `F`. Then `j(W)` is a **Liouville hypersurface** of `(Y, D)`, with contact form `α`,
when `F` has codimension one, `α` is a contact form with kernel `D` near `j(W)`, and `W` is a
Liouville domain in `F` for the two-form `d(j^* α)` with primitive `j^* α`. -/
structure IsLiouvilleHypersurface (D : (y : Y) → Submodule ℝ (TangentSpace I y))
    (α : SmoothForm I Y ℝ 1) (j : SmoothEmbedding J I ∞ F Y) (W : Set F) : Prop where
  /-- A Liouville hypersurface has codimension one. -/
  finrank_add_one : finrank ℝ E' + 1 = finrank ℝ E
  /-- Near a Liouville hypersurface, `α` is a contact form with kernel `D`. -/
  eventually_isContactFormAt :
    ∀ᶠ y in 𝓝ˢ (j '' W), IsContactFormAt α.val y ∧ α.kerDistribution y = D y
  /-- The one-form `α` restricts to the primitive of a Liouville domain. -/
  isLiouvilleDomain : IsLiouvilleDomain (mextDerivₗ J 1 (SmoothForm.mpullback j j.contMDiff α))
    (SmoothForm.mpullback j j.contMDiff α) W

/-- The hyperplane field `D` enters the definition of a Liouville hypersurface only through the
condition that it is the kernel of `α` near the hypersurface. -/
theorem isLiouvilleHypersurface_iff_kerDistribution :
    IsLiouvilleHypersurface D α j W ↔
      IsLiouvilleHypersurface α.kerDistribution α j W ∧
        ∀ᶠ y in 𝓝ˢ (j '' W), α.kerDistribution y = D y :=
  ⟨fun h ↦ ⟨⟨h.finrank_add_one, h.eventually_isContactFormAt.mono fun _ hy ↦ ⟨hy.1, rfl⟩,
      h.isLiouvilleDomain⟩, h.eventually_isContactFormAt.mono fun _ hy ↦ hy.2⟩,
    fun h ↦ ⟨h.1.finrank_add_one,
      (h.1.eventually_isContactFormAt.and h.2).mono fun _ hy ↦ ⟨hy.1.1, hy.2⟩,
      h.1.isLiouvilleDomain⟩⟩

/-- For a contact form `α` on `Y`, a codimension-one embedding gives a Liouville hypersurface of
`ker α` exactly when `α` restricts to the primitive of a Liouville domain. -/
theorem SmoothForm.IsContactForm.isLiouvilleHypersurface_iff (hα : α.IsContactForm) :
    IsLiouvilleHypersurface α.kerDistribution α j W ↔
      finrank ℝ E' + 1 = finrank ℝ E ∧
        IsLiouvilleDomain (mextDerivₗ J 1 (SmoothForm.mpullback j j.contMDiff α))
          (SmoothForm.mpullback j j.contMDiff α) W :=
  ⟨fun h ↦ ⟨h.finrank_add_one, h.isLiouvilleDomain⟩, fun h ↦ ⟨h.1, Eventually.of_forall fun y ↦
    ⟨SmoothForm.isContactForm_iff_forall_isContactFormAt.1 hα y, rfl⟩, h.2⟩⟩

namespace IsLiouvilleHypersurface

/-- Near a Liouville hypersurface, the hyperplane field is the kernel of the contact form. -/
theorem eventually_kerDistribution_eq (h : IsLiouvilleHypersurface D α j W) :
    ∀ᶠ y in 𝓝ˢ (j '' W), α.kerDistribution y = D y :=
  (isLiouvilleHypersurface_iff_kerDistribution.1 h).2

/-- The one-form of a Liouville hypersurface is a contact form at its points. -/
theorem isContactFormAt (h : IsLiouvilleHypersurface D α j W) {x : F} (hx : x ∈ W) :
    IsContactFormAt α.val (j x) :=
  (h.eventually_isContactFormAt.self_of_nhdsSet _ (mem_image_of_mem j hx)).1

/-- At the points of a Liouville hypersurface, the hyperplane field is the kernel of the contact
form. -/
theorem kerDistribution_eq (h : IsLiouvilleHypersurface D α j W) {x : F} (hx : x ∈ W) :
    α.kerDistribution (j x) = D (j x) :=
  (h.eventually_isContactFormAt.self_of_nhdsSet _ (mem_image_of_mem j hx)).2

/-- A Liouville hypersurface is a compact subset of the contact manifold. -/
theorem isCompact_image (h : IsLiouvilleHypersurface D α j W) : IsCompact (j '' W) :=
  h.isLiouvilleDomain.isCompact.image j.contMDiff.continuous

/-- **The Reeb vector field is transverse to a Liouville hypersurface.** A tangent vector `v` with
`dj(v) = R_α` would lie in the kernel of `d(j^* α)`, since `ι_{R_α} dα = 0`. That form is
nondegenerate, so `v = 0`, although `α(R_α) = 1`. -/
theorem reebVectorField_notMem_range_mfderiv (h : IsLiouvilleHypersurface D α j W) {x : F}
    (hx : x ∈ W) : α.reebVectorField (j x) ∉ (mfderiv J I j x).range := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (h.finrank_add_one ▸ Nat.succ_pos _)
  have hc := h.isContactFormAt hx
  rintro ⟨v, hv⟩
  have hv' : mfderiv J I j x v = α.reebVectorField (j x) := hv
  have hv0 : v = 0 :=
    SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 h.isLiouvilleDomain.isNondegenerate x v
      fun w ↦ by
        rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.eval₂_mpullback, hv',
          SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
        exact SmoothForm.mextDeriv_reebVectorField_left_of_isContactFormAt hc _
  have h1 := SmoothForm.apply_reebVectorField_of_isContactFormAt hc
  rw [← hv', hv0, map_zero, (α.val (j x)).map_coord_zero 0 rfl] at h1
  exact zero_ne_one h1

/-- Rescaling the contact form of a Liouville hypersurface by a constant `c ≠ 0`, also negative,
gives a Liouville hypersurface of the same hyperplane field. -/
theorem smul (h : IsLiouvilleHypersurface D α j W) {c : ℝ} (hc : c ≠ 0) :
    IsLiouvilleHypersurface D (c • α) j W where
  finrank_add_one := h.finrank_add_one
  eventually_isContactFormAt := h.eventually_isContactFormAt.mono fun y hy ↦ by
    rw [SmoothForm.kerDistribution_smul hc]
    refine ⟨?_, hy.2⟩
    rw [Submodule.coe_smul]
    exact (isContactFormAt_fun_smul_iff mdifferentiableAt_const (α.mdifferentiableAt y) hc).2 hy.1
  isLiouvilleDomain := by
    rw [map_smul, map_smul]
    exact h.isLiouvilleDomain.smul hc

/-- Shrinking the manifold `F` in which a Liouville hypersurface is given to an open neighbourhood
`U` of `W`. -/
theorem restrictOpens [CompleteSpace E'] (h : IsLiouvilleHypersurface D α j W) {U : Opens F}
    (hU : W ⊆ U) : IsLiouvilleHypersurface D α (j.restrictOpens U) (Subtype.val ⁻¹' W) where
  finrank_add_one := h.finrank_add_one
  eventually_isContactFormAt := h.eventually_isContactFormAt.filter_mono <| nhdsSet_mono <| by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (j.restrictOpens_apply U x).symm⟩
  isLiouvilleDomain := by
    have hU' := h.isLiouvilleDomain.mpullback (φ := (Subtype.val : U → F))
      isLocalDiffeomorph_subtype_val Subtype.val_injective (by simpa using hU)
    rw [← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_mpullback] at hU'
    simpa only [SmoothEmbedding.coe_restrictOpens] using hU'

end IsLiouvilleHypersurface

/-- **Liouville hypersurfaces do not see the coorientation**: for a constant `c ≠ 0`, `j(W)` is a
Liouville hypersurface with contact form `c α` exactly when it is one with contact form `α`. -/
@[simp]
theorem isLiouvilleHypersurface_smul_iff {c : ℝ} (hc : c ≠ 0) :
    IsLiouvilleHypersurface D (c • α) j W ↔ IsLiouvilleHypersurface D α j W :=
  ⟨fun h ↦ by simpa [smul_smul, hc] using h.smul (inv_ne_zero hc), fun h ↦ h.smul hc⟩

/-- A subset is a Liouville hypersurface with contact form `-α` exactly when it is one with contact
form `α`. -/
@[simp]
theorem isLiouvilleHypersurface_neg_iff :
    IsLiouvilleHypersurface D (-α) j W ↔ IsLiouvilleHypersurface D α j W := by
  rw [← neg_one_smul ℝ α, isLiouvilleHypersurface_smul_iff (by simp)]

/-- **Transport of Liouville hypersurfaces.** Let `φ` be a partial diffeomorphism from `Y` to `Y'`
with `φ^* α' = α` on its source, and let `j(F)` lie in the source. If `j(W)` is a Liouville
hypersurface with contact form `α`, then `φ(j(W))` is one with contact form `α'`. -/
theorem IsLiouvilleHypersurface.of_partialDiffeomorph {E₁ H₁ Y' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I' : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace Y']
    [ChartedSpace H₁ Y'] [IsManifold I' ∞ Y'] [Nonempty F] (h : IsLiouvilleHypersurface D α j W)
    (φ : PartialDiffeomorph I I' Y Y' ∞) (hj : ∀ x, j x ∈ φ.source) {α' : SmoothForm I' Y' ℝ 1}
    (hα : ∀ y ∈ φ.source, mpullback I I' φ α'.val y = α.val y) (j' : SmoothEmbedding J I' ∞ F Y')
    (hj' : ∀ x, j' x = φ (j x)) :
    IsLiouvilleHypersurface α'.kerDistribution α' j' W := by
  have hφ (y) (hy : y ∈ φ.source) := φ.isLocalDiffeomorphAt I I' ∞ hy
  -- The two embeddings pull the two one-forms back to the same form on `F`.
  have hpull := SmoothForm.mpullback_eq_mpullback_of_partialDiffeomorph (by simp) φ hα j.contMDiff
    j'.contMDiff hj hj'
  refine ⟨?_, ?_, by rw [hpull]; exact h.isLiouvilleDomain⟩
  · obtain ⟨x⟩ := ‹Nonempty F›
    exact h.finrank_add_one.trans
      ((hφ _ (hj x)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  · rw [eventually_nhdsSet_iff_forall]
    rintro _ ⟨x, hx, rfl⟩
    rw [hj', ← φ.toFun'_toOpenPartialHomeomorph,
      ← φ.toOpenPartialHomeomorph.map_nhds_eq (hj x), eventually_map]
    filter_upwards [φ.open_source.mem_nhds (hj x), eventually_nhdsSet_iff_forall.1
      h.eventually_isContactFormAt _ (mem_image_of_mem j hx)] with y hy hcy
    refine ⟨?_, rfl⟩
    have hev : ∀ᶠ z in 𝓝 y, mpullback I I' φ α'.val z = α.val z :=
      eventually_of_mem (φ.open_source.mem_nhds hy) hα
    rw [φ.toFun'_toOpenPartialHomeomorph, ← isContactFormAt_mpullback_iff
      ((hφ y hy).contMDiffAt.of_le (by simp)) (α'.contMDiff.of_le (by simp) _)
      ((hφ y hy).isInvertible_mfderiv (by simp)).bijective]
    refine (isContactFormAt_congr (hα y hy) fun v _ w _ ↦ ?_).2 hcy.1
    rw [mextDeriv_congr_of_eventuallyEq hev]

end TauCeti
