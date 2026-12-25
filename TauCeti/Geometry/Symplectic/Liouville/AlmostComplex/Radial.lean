/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Almost complex structures of contact type for a radial function

Let `ω` be a nondegenerate two-form on a manifold `M`, let `α` be a one-form and let `Z` be the
vector field with `ι_Z ω = α`, the Liouville field when `dα = ω`. Let `ρ` be a positive radial
function of `Z` on an open set `U`: it is smooth on `U` and `dρ(Z) = ρ` there. Examples are the
radial coordinate of the cylindrical end of a Liouville completion
(`TauCeti.liouvilleRadialCoordinate`) and that of a collar of the boundary of a Liouville domain
inside a larger symplectic manifold (`TauCeti.IsLiouvilleDomain.exists_collarRadialFunction`). An
almost complex structure `J` is of **contact type** at a point of `U` when `dρ ∘ J = -α` there.
When moreover `dα = ω` and `J` is `ω`-tame, the function `ρ ∘ u` is subharmonic along
`J`-holomorphic curves `u`, which is the source of the maximum principles that confine the solutions
of Floer's equation.

This file shows that a compatible `J₀` can be changed inside `U` to a compatible structure of
contact type. For a smooth function `χ` with support in `U`, there is a smooth compatible `J` which
equals `J₀` where `χ = 0` and is of contact type where `χ = 1`, where moreover `J Z = -X_ρ` for the
Hamiltonian vector field `X_ρ` of `ρ`
(`TauCeti.SmoothTwoForm.Compatible.exists_compatible_eq_and_mvfderiv_apply_eq_neg`). In particular
`J` can be taken of contact type on a band `{a' ≤ ρ ≤ b'}` of `U` and equal to `J₀` off a larger
band `{a < ρ < b}`, when the band `{a ≤ ρ ≤ b}` of `U` is closed in `M`
(`TauCeti.SmoothTwoForm.Compatible.exists_compatible_eq_and_mvfderiv_apply_eq_neg_band`).

On `U`, `dρ(Z) = ρ`, `α(Z) = 0`, `dρ(X_ρ) = 0` and `α(X_ρ) = -ρ`, so `Z` and `X_ρ` span a plane
whose `ω`-orthogonal complement is `ker α ∩ ker dρ`. Let `g₀ = ω(·, J₀ ·)`, and put `w = χ / ρ` and
`P = id - w dρ ⊗ Z + w α ⊗ X_ρ`. The bilinear forms

  `g(u, v) = g₀(P u, P v) + w² (dρ(u) dρ(v) + α(u) α(v))`

form a smooth Riemannian metric, equal to `g₀` where `χ = 0`. Where `χ = 1`, `P` projects onto
`ker α ∩ ker dρ` along `Z` and `X_ρ`, and `g(Z, v) = dρ(v) / ρ`, `g(X_ρ, v) = -α(v) / ρ`. The
structure `J` is the polar normalization of `ω` for `g`
(`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure`). Where `χ = 0` it is `J₀`, the
polar normalization for the metric of `J₀`. Where `χ = 1` the operator of `ω` for `g` sends `Z` to
`-ρ X_ρ` and `X_ρ` to `ρ Z`, so `J Z = -X_ρ`
(`TauCeti.SymplecticForm.polarComplexStructure_apply_eq_neg`), and since `J` is orthogonal,
`dρ(J v) = ρ g(Z, J v) = ρ g(X_ρ, v) = -α(v)`.

## Main results

In the namespace `TauCeti.SmoothTwoForm.Compatible`:

* `exists_compatible_eq_and_mvfderiv_apply_eq_neg`: a compatible almost complex structure equal to
  a given one where a cut-off function vanishes, and of contact type where it is `1`.
* `exists_compatible_eq_and_mvfderiv_apply_eq_neg_band`: the same for two nested bands of `ρ`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (almost complex structures of contact type on Liouville completions).
* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Section 7.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.5 (polar normalization of a symplectic form against an inner
  product).
-/

public section

open Bundle Filter Set
open scoped Manifold RealInnerProductSpace Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x}
  {ρ w χ : M → ℝ} {U : Set M}

/-- Mathlib's derived `IsNormableSpace` instance on `TangentSpace I x` is stated with the model
space's `Module` instance, so instance search does not find it; restate it. -/
local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

variable (ω α Z ρ w) in
/-- The endomorphism `u ↦ u - w dρ(u) Z + w α(u) X_ρ` of the tangent spaces, for a weight `w`.
Where `w = 1 / ρ`, it projects onto `ker α ∩ ker dρ` along `Z` and `X_ρ`; where `w = 0`, it is the
identity. -/
private noncomputable def contactProjection (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) -
    (w x • mvfderiv I ρ x).smulRight (Z x) +
    (SmoothForm.degreeOneEquiv α x).smulRight (w x • ω.hamiltonianVectorField ρ x)

omit [FiniteDimensional ℝ E] in
private theorem contactProjection_apply (x : M) (u : TangentSpace I x) :
    contactProjection ω α Z ρ w x u = u - (w x * mvfderiv I ρ x u) • Z x +
      (w x * α.val x ![u]) • ω.hamiltonianVectorField ρ x := by
  simp only [contactProjection, add_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_smul]
  rw [smul_eq_mul, mul_comm (α.val x ![u])]

variable (ω α Z ρ w) in
/-- The bilinear forms `g₀(P u, P v) + w² (dρ(u) dρ(v) + α(u) α(v))`, for the projection `P` of
`contactProjection` and the weight `w`. -/
private noncomputable def contactBilin
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g₀.inner x).bilinearComp (contactProjection ω α Z ρ w x) (contactProjection ω α Z ρ w x) +
    (w x • mvfderiv I ρ x).smulRight (w x • mvfderiv I ρ x) +
    (w x • SmoothForm.degreeOneEquiv α x).smulRight (w x • SmoothForm.degreeOneEquiv α x)

omit [FiniteDimensional ℝ E] in
private theorem contactBilin_apply
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v : TangentSpace I x) :
    contactBilin ω α Z ρ w g₀ x u v =
      g₀.inner x (contactProjection ω α Z ρ w x u) (contactProjection ω α Z ρ w x v) +
        w x * mvfderiv I ρ x u * (w x * mvfderiv I ρ x v) +
        w x * α.val x ![u] * (w x * α.val x ![v]) := by
  simp only [contactBilin, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private theorem contactBilin_self_pos
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) {x : M}
    {u : TangentSpace I x} (hu : u ≠ 0) : 0 < contactBilin ω α Z ρ w g₀ x u u := by
  have hg (v : TangentSpace I x) : 0 ≤ g₀.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g₀.pos x v hv).le
  rw [contactBilin_apply]
  by_cases hd : w x * mvfderiv I ρ x u = 0 ∧ w x * α.val x ![u] = 0
  · -- Then `P u = u`, and the first term is positive.
    have hP : contactProjection ω α Z ρ w x u = u := by
      rw [contactProjection_apply, hd.1, hd.2]
      simp
    rw [hP, hd.1, hd.2]
    linarith [g₀.pos x u hu]
  · have := hg (contactProjection ω α Z ρ w x u)
    rcases not_and_or.1 hd with hd | hd
    · nlinarith [mul_self_pos.2 hd, mul_self_nonneg (w x * α.val x ![u])]
    · nlinarith [mul_self_pos.2 hd, mul_self_nonneg (w x * mvfderiv I ρ x u)]

/-- The forms `contactBilin` vary smoothly when `ρ` is smooth on an open set containing the support
of the smooth weight `w`. -/
private theorem contMDiff_contactBilin (hω : ω.IsNondegenerate)
    (hZ : RoughForm.interior Z ω.val = α.val) (hU : IsOpen U)
    (hρ : ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U) (hw : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) w)
    (hwU : tsupport w ⊆ U)
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
          (contactBilin ω α Z ρ w g₀ x)) := by
  have hρU (x : M) (hx : x ∈ U) : ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) ρ x := hρ.contMDiffAt (hU.mem_nhds hx)
  -- The weighted differential `w dρ` and the weighted field `w X_ρ` vanish off the support of `w`.
  have ha : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (w x • mvfderiv I ρ x)) :=
    hw.contMDiffOn.smul_section_of_tsupport hU hwU fun x hx ↦
      (ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv
        ((hρU x hx).of_le (by simp))).contMDiffWithinAt
  have hY : ContMDiff I (I.prod 𝓘(ℝ, E)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' E
      (E := fun x : M ↦ TangentSpace I x) x (w x • ω.hamiltonianVectorField ρ x)) :=
    hw.contMDiffOn.smul_section_of_tsupport hU hwU fun x hx ↦
      (contMDiffAt_hamiltonianVectorField_of_isInvertible (by simp) (hω.isInvertible_flat x)
        ((hρU x hx).of_le (by simp))).contMDiffWithinAt
  have hα := (SmoothForm.degreeOneEquiv α).contMDiff
  have hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (w x • SmoothForm.degreeOneEquiv α x)) :=
    fun x ↦ (hw x).smul_section (hα x)
  -- `Z` is the smooth vector field that `ω` pairs to `α`.
  have hZs : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) := by
    rw [hω.interior_injective (hZ.trans (hω.interior_interiorEquiv_symm α).symm)]
    exact (hω.interiorEquiv.symm α).contMDiff
  have hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
        (contactProjection ω α Z ρ w x)) :=
    fun x ↦ ((contMDiff_id_endomorphism x).sub_section
      ((ha x).clm_bundle_smulRight (hZs x))).add_section ((hα x).clm_bundle_smulRight (hY x))
  exact fun x ↦ (((g₀.contMDiff x).bilinearComp_bundle (hP x)).add_section
    ((ha x).clm_bundle_smulRight (ha x))).add_section ((hb x).clm_bundle_smulRight (hb x))

/-- The smooth metric `g₀(P u, P v) + w² (dρ(u) dρ(v) + α(u) α(v))` of `contactBilin`. -/
private noncomputable def contactMetric (hω : ω.IsNondegenerate)
    (hZ : RoughForm.interior Z ω.val = α.val) (hU : IsOpen U)
    (hρ : ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U) (hw : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) w)
    (hwU : tsupport w ⊆ U)
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x) where
  inner := contactBilin ω α Z ρ w g₀
  symm x u v := by
    rw [contactBilin_apply, contactBilin_apply, g₀.symm]
    ring
  pos _ _ hu := contactBilin_self_pos g₀ hu
  isVonNBounded x := ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos (E := E) _
    fun _ hu ↦ contactBilin_self_pos g₀ hu
  contMDiff := contMDiff_contactBilin hω hZ hU hρ hw hwU g₀

/-- Where `w = 1 / ρ` and `dρ(Z) = ρ ≠ 0`, the bilinear form `contactBilin` pairs `Z` with `v` to
`dρ(v) / ρ` and `X_ρ` with `v` to `-α(v) / ρ`. -/
private theorem contactBilin_apply_of_eq_inv (hω : ω.IsNondegenerate)
    (hZ : RoughForm.interior Z ω.val = α.val)
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) {x : M}
    (hρ0 : ρ x ≠ 0) (hρZ : mvfderiv I ρ x (Z x) = ρ x) (hw : w x = (ρ x)⁻¹)
    (v : TangentSpace I x) :
    contactBilin ω α Z ρ w g₀ x (Z x) v = (ρ x)⁻¹ * mvfderiv I ρ x v ∧
      contactBilin ω α Z ρ w g₀ x (ω.hamiltonianVectorField ρ x) v =
        -((ρ x)⁻¹ * α.val x ![v]) := by
  set X := ω.hamiltonianVectorField ρ x
  -- `α(Z) = 0`, `dρ(X_ρ) = 0` and `α(X_ρ) = -ρ`.
  have hαZ : α.val x ![Z x] = 0 := by
    rw [← hZ, RoughForm.interior_apply, ← SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_self]
  have hdX : mvfderiv I ρ x X = 0 :=
    (hω.isHamiltonianVectorField_hamiltonianVectorField ρ).mvfderiv_apply_self x
  have hαX : α.val x ![X] = -ρ x := by
    rw [hω.apply_hamiltonianVectorField_of_interior_eq (z := Z x)
      (fun v ↦ by rw [← hZ, RoughForm.interior_apply]), hρZ]
  -- The projection kills both `Z` and `X_ρ`.
  have hPZ : contactProjection ω α Z ρ w x (Z x) = 0 := by
    rw [contactProjection_apply, hw, hρZ, hαZ, inv_mul_cancel₀ hρ0]
    simp
  have hPX : contactProjection ω α Z ρ w x X = 0 := by
    rw [contactProjection_apply, hw, hdX, hαX, mul_neg, inv_mul_cancel₀ hρ0]
    simp [X]
  constructor
  · rw [contactBilin_apply, hPZ, hw, hρZ, hαZ, inv_mul_cancel₀ hρ0]
    simp
  · rw [contactBilin_apply, hPX, hw, hdX, hαX, mul_neg, inv_mul_cancel₀ hρ0]
    simp

section Polar

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- If the metric of `M` is `contactBilin` for the metric `g₀ = ω(·, J₀ ·)`, the polar
normalization of `ω` is `J₀` where the weight vanishes. -/
private theorem polarComplexStructure_apply_of_eq_zero
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Compatible J₀)
    (hinner : ∀ x (u v : TangentSpace I x), ⟪u, v⟫ = contactBilin ω α Z ρ w hJ₀.metric x u v)
    {x : M} (hw : w x = 0) (v : TangentSpace I x) :
    hJ₀.isNondegenerate.polarComplexStructure x v = J₀ x v := by
  have hω := hJ₀.isNondegenerate
  have hP (u : TangentSpace I x) : contactProjection ω α Z ρ w x u = u := by
    simp [contactProjection_apply, hw]
  -- There the metric is the compatible metric of `J₀`, whose polar normalization is `J₀`.
  rw [hω.polarComplexStructure_apply,
    (hω.symplecticFormAt x).polarComplexStructure_eq_of_apply_eq_inner
      (J := J₀.almostComplexStructureAt x) fun u v ↦ ?_]
  · exact J₀.almostComplexStructureAt_apply x v
  · rw [hinner, contactBilin_apply, hP, hP, hw]
    simp only [zero_mul, add_zero]
    rw [SmoothTwoForm.Compatible.metric_inner,
      ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact hω.symplecticFormAt_apply x u _

/-- If the metric of `M` is `contactBilin`, the polar normalization `J` of `ω` is of contact type
where `w = 1 / ρ` and `dρ(Z) = ρ > 0`: there `J Z = -X_ρ` and `dρ ∘ J = -α`. -/
private theorem polarComplexStructure_apply_of_eq_inv (hω : ω.IsNondegenerate)
    (hZ : RoughForm.interior Z ω.val = α.val)
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x))
    (hinner : ∀ x (u v : TangentSpace I x), ⟪u, v⟫ = contactBilin ω α Z ρ w g₀ x u v)
    {x : M} (hρ0 : 0 < ρ x) (hρZ : mvfderiv I ρ x (Z x) = ρ x) (hw : w x = (ρ x)⁻¹) :
    hω.polarComplexStructure x (Z x) = -ω.hamiltonianVectorField ρ x ∧
      ∀ v, mvfderiv I ρ x (hω.polarComplexStructure x v) = -α.val x ![v] := by
  have hb := contactBilin_apply_of_eq_inv hω hZ g₀ hρ0.ne' hρZ hw
  -- The operator of `ω_x` for the metric sends `Z` to `-ρ X_ρ` and `X_ρ` to `ρ Z`.
  have hz (v : TangentSpace I x) : hω.symplecticFormAt x (Z x) v =
      -(ρ x * ⟪ω.hamiltonianVectorField ρ x, v⟫) := by
    rw [hinner, (hb v).2, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothBundleForm.eval₂_apply, ← hZ, RoughForm.interior_apply]
    field_simp
  have hX (v : TangentSpace I x) :
      hω.symplecticFormAt x (ω.hamiltonianVectorField ρ x) v = ρ x * ⟪Z x, v⟫ := by
    rw [hinner, (hb v).1, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      hω.eval₂_hamiltonianVectorField]
    field_simp
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [hω.polarComplexStructure_apply]
    exact (hω.symplecticFormAt x).polarComplexStructure_apply_eq_neg hρ0 hz hX
  · -- `dρ(J v) = ρ ⟪Z, J v⟫ = ρ ⟪X_ρ, v⟫ = -α(v)`.
    have h₁ := (hb (hω.polarComplexStructure x v)).1
    rw [← hinner, hω.polarComplexStructure_apply,
      (hω.symplecticFormAt x).inner_polarComplexStructure_apply_eq hρ0 hz hX v, hinner,
      (hb v).2] at h₁
    field_simp at h₁
    rw [hω.polarComplexStructure_apply]
    linarith

end Polar

namespace Compatible

variable {J₀ : SmoothAlmostComplexStructure I M}

/-- **Compatible almost complex structures of contact type for a radial function.** Let `J₀` be a
smooth almost complex structure compatible with `ω`, let `ι_Z ω = α`, and let `ρ` be smooth and
positive on an open set `U`, with `dρ(Z) = ρ` there. For a smooth function `χ` with support in `U`
there is a smooth almost complex structure `J` compatible with `ω` which equals `J₀` where `χ = 0`
and is of contact type where `χ = 1`: there `dρ ∘ J = -α`, and `J` sends `Z` to `-X_ρ`, minus the
Hamiltonian vector field of `ρ`. -/
theorem exists_compatible_eq_and_mvfderiv_apply_eq_neg (hJ₀ : ω.Compatible J₀)
    (hZ : RoughForm.interior Z ω.val = α.val) (hU : IsOpen U)
    (hρ : ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U) (hρ0 : ∀ x ∈ U, 0 < ρ x)
    (hρZ : ∀ x ∈ U, mvfderiv I ρ x (Z x) = ρ x) (hχ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) χ)
    (hχU : tsupport χ ⊆ U) :
    ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧
      (∀ x, χ x = 0 → ∀ v, J x v = J₀ x v) ∧
      (∀ x, χ x = 1 → J x (Z x) = -ω.hamiltonianVectorField ρ x) ∧
      ∀ x, χ x = 1 → ∀ v, mvfderiv I ρ x (J x v) = -α.val x ![v] := by
  have hω := hJ₀.isNondegenerate
  -- The weight `w = χ / ρ` is smooth, with support in `U`.
  set w : M → ℝ := fun x ↦ χ x * (ρ x)⁻¹
  have hwU : tsupport w ⊆ U := (tsupport_mul_subset_left (f := χ) (g := fun x ↦ (ρ x)⁻¹)).trans hχU
  have hw : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) w := contMDiff_of_tsupport fun x hx ↦
    (hχ x).mul ((hρ.contMDiffAt (hU.mem_nhds (hwU hx))).inv₀ (hρ0 x (hwU hx)).ne')
  -- `J` is the polar normalization of `ω` for the metric `contactMetric`.
  let g := contactMetric hω hZ hU hρ hw hwU hJ₀.metric
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hinner (x : M) (u v : TangentSpace I x) :
      ⟪u, v⟫ = contactBilin ω α Z ρ w hJ₀.metric x u v :=
    Bundle.ContMDiffRiemannianMetric.inner_eq g x u v
  have hcontact (x : M) (hx : χ x = 1) := by
    have hxU : x ∈ U := hχU (subset_tsupport χ (by simp [hx]))
    exact polarComplexStructure_apply_of_eq_inv hω hZ _ hinner (hρ0 x hxU) (hρZ x hxU)
      (by simp [w, hx])
  exact ⟨hω.polarComplexStructure, hω.compatible_polarComplexStructure,
    fun x hx v ↦ polarComplexStructure_apply_of_eq_zero hJ₀ hinner (by simp [w, hx]) v,
    fun x hx ↦ (hcontact x hx).1, fun x hx ↦ (hcontact x hx).2⟩

/-- **Compatible almost complex structures of contact type on a band.** Let `J₀` be a smooth almost
complex structure compatible with `ω`, let `ι_Z ω = α`, and let `ρ` be smooth on an open set `U`,
with `dρ(Z) = ρ` there. Let `0 < a < a'` and `b' < b`, and let the band `{x ∈ U | a ≤ ρ x ≤ b}` be
closed in `M`. Then there is a smooth almost complex structure `J` compatible with `ω` which equals
`J₀` off the part `{x ∈ U | a < ρ x < b}` of `U`, and is of contact type on the smaller band
`{x ∈ U | a' ≤ ρ x ≤ b'}`: there `dρ ∘ J = -α` and `J Z = -X_ρ`. -/
theorem exists_compatible_eq_and_mvfderiv_apply_eq_neg_band (hJ₀ : ω.Compatible J₀)
    (hZ : RoughForm.interior Z ω.val = α.val) (hU : IsOpen U)
    (hρ : ContMDiffOn I 𝓘(ℝ) (⊤ : ℕ∞) ρ U) (hρZ : ∀ x ∈ U, mvfderiv I ρ x (Z x) = ρ x)
    {a a' b' b : ℝ} (ha : 0 < a) (haa' : a < a') (hb'b : b' < b)
    (hband : IsClosed {x | x ∈ U ∧ ρ x ∈ Icc a b}) :
    ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧
      (∀ x, (x ∈ U → ρ x ∉ Ioo a b) → ∀ v, J x v = J₀ x v) ∧
      (∀ x ∈ U, ρ x ∈ Icc a' b' → J x (Z x) = -ω.hamiltonianVectorField ρ x) ∧
      ∀ x ∈ U, ρ x ∈ Icc a' b' → ∀ v, mvfderiv I ρ x (J x v) = -α.val x ![v] := by
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ) (n := (⊤ : ℕ∞))
    (isOpen_Ioo (a := a) (b := b)).isClosed_compl (isClosed_Icc (a := a') (b := b'))
    (disjoint_compl_left_iff_subset.2 (Icc_subset_Ioo haa' hb'b))
  -- The cut-off `ψ ∘ ρ` on `U`, extended by `0`, has support in the closed band.
  set χ : M → ℝ := U.indicator (ψ ∘ ρ)
  have hχK : tsupport χ ⊆ {x | x ∈ U ∧ ρ x ∈ Icc a b} := by
    refine closure_minimal (fun x hx ↦ ?_) hband
    have hxU : x ∈ U := mem_of_indicator_ne_zero hx
    refine ⟨hxU, Ioo_subset_Icc_self ?_⟩
    by_contra h
    exact hx (by simpa [χ, hxU] using hψ0 h)
  have hU' : IsOpen {x | x ∈ U ∧ ρ x ∈ Ioi 0} := hρ.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hχ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) χ := contMDiff_of_tsupport fun x hx ↦ by
    have hxU := hU.mem_nhds (hχK hx).1
    exact (ψ.contMDiff.contMDiffAt.comp x (hρ.contMDiffAt hxU)).congr_of_eventuallyEq
      ((eqOn_indicator (s := U) (f := ψ ∘ ρ)).eventuallyEq_of_mem hxU)
  obtain ⟨J, hJ, hJ0, hJZ, hJρ⟩ := hJ₀.exists_compatible_eq_and_mvfderiv_apply_eq_neg hZ hU'
    (hρ.mono fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) (fun x hx ↦ hρZ x hx.1) hχ
    (hχK.trans fun x hx ↦ ⟨hx.1, ha.trans_le hx.2.1⟩)
  have hχ1 (x : M) (hx : x ∈ U) (hxρ : ρ x ∈ Icc a' b') : χ x = 1 := by
    simpa [χ, hx] using hψ1 hxρ
  refine ⟨J, hJ, fun x hx ↦ hJ0 x ?_, fun x hx hxρ ↦ hJZ x (hχ1 x hx hxρ),
    fun x hx hxρ ↦ hJρ x (hχ1 x hx hxρ)⟩
  by_cases hxU : x ∈ U
  · simpa [χ, hxU] using hψ0 (hx hxU)
  · simp [χ, hxU]

end Compatible

end TauCeti.SmoothTwoForm
