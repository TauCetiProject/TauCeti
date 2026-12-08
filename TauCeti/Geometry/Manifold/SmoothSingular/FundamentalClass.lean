/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.AddCircle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import TauCeti.Geometry.Manifold.Degree.Collapse
public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.UnitSphere
public import TauCeti.Geometry.Manifold.SmoothSingular.Torus
import TauCeti.Geometry.Sphere.Connected

/-!
# Periods on the fundamental class of a closed surface are integrals

Let `C` be a compact connected boundaryless smooth surface with an orientation `o`, and let
`μ ∈ H₂(C; ℤ)` be an integral fundamental class of `C` (`TauCeti.IsFundamentalClass`, a notion
that carries no orientation datum). The period `⟨[η], μ⟩` of a closed two-form `η` on `μ`
(`TauCeti.closedFormHomologyPeriod`) is its integral over a smooth cycle representing `μ`. This
file proves that it is the integral of `η` over the oriented surface, up to one sign `s = ±1`
which does not depend on `η` (`TauCeti.exists_closedFormHomologyPeriod_eq_mul_integralTopForm`):

`⟨[η], μ⟩ = s ∫_C η`.

The sign compares `μ` with `o`; replacing `μ` by `-μ` changes it. In particular a closed two-form
has zero period on `μ` exactly when its integral vanishes, and for a smooth map `u : C → X` the
period of a closed two-form `β` of `X` on the image `u_* μ` is `s ∫_C u^* β`
(`TauCeti.exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm`). So a closed
two-form with zero period on a class `u_* μ` integrates to zero over the surface `u`.

The proof has three steps.

* Integration identifies the top de Rham cohomology of `C` with `ℝ`: a closed two-form of integral
  zero is exact (`TauCeti.mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero`), and exact
  forms have zero periods. So the period on `μ` is a fixed multiple of the integral, and it remains
  to compute it for one form of nonzero integral.
* A map `f : C → S²` collapsing the complement of a coordinate disc has a regular value with one
  preimage (`TauCeti.exists_contMDiff_sphere_degreeAtRegularValue_eq_one_or_eq_neg_one`), so it has
  degree `±1`. Hence `f_* μ = ±ν` for a fundamental class `ν` of `S²`
  (`TauCeti.Manifold.Orientation.exists_singularHomologyMap_int_eq_degreeAtRegularValue_smul`), and
  `∫_C f^* ω = ±∫_{S²} ω` for the area form `ω` of the sphere
  (`TauCeti.integralTopForm_mpullback_eq_degree_mul`). This reduces the claim for `C` to the claim
  for `S²`.
* On the torus `ℝ / ℤ × ℝ / ℤ` the period of a closed two-form on the class of the torus is its
  integral (`TauCeti.closedFormHomologyPeriod_addCircleProdFundamentalClass`), and that class is a
  fundamental class (`TauCeti.isFundamentalClass_addCircleProdFundamentalClass`). Applying the
  second step to the torus proves the claim for `S²`.

The surface is two-dimensional because the torus comparison is the computation available as a
base case; given the comparison for one closed oriented manifold of dimension `n`, the same three
steps prove it for all of them.

**The sign for the fundamental class of an orientation.** For the integral fundamental class
`[C]_o` selected by the orientation `o` itself, the class of the homological orientation of `o`,
the sign is `-1` for every surface: `⟨[η], [C]_o⟩ = -∫_C η` for every compact connected
boundaryless oriented surface `C` and every closed two-form `η` on `C`
(`TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_neg_integralTopForm`), and
`⟨[β], u_*[C]_o⟩ = -∫_C u^* β` for every smooth map `u : C → X` and every closed two-form `β` on
`X`
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`).
Indeed the collapse map `f : C → S²` has degree `d = ±1` for `o` and the orientation of the sphere,
and the degree computes both the image of the fundamental class, `f_*[C]_o = d [S²]`
(`Manifold.Orientation.singularHomologyMap_intFundamentalClass_eq_degreeAtRegularValue_smul`), and
the integral of the pulled-back area form, so the sign for `C` is the sign for `S²`. Applied to the
torus `ℝ / ℤ × ℝ / ℤ`, oriented by the product of the positive orientations of the circles, this
computes the sign for `S²`: that orientation has fundamental class minus the class of the parameter
torus (`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod`), on which periods
are integrals. The minus sign is that of the local orientations of `ℝ`, inherited from the
generator `[-1] - [1]` of the reduced homology of its zero-sphere, by which the positive orientation
of a circle already has fundamental class minus its circuit class
(`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`).

## Main results

* `TauCeti.closedFormHomologyPeriod_mul_integralTopForm_comm`: on a compact preconnected oriented
  boundaryless manifold, the periods of top forms on a fixed class are proportional to their
  integrals.
* `TauCeti.exists_closedFormHomologyPeriod_eq_mul_integralTopForm`: the period of a closed
  two-form on a fundamental class of a closed oriented surface is `±` its integral, with one sign
  for all forms.
* `TauCeti.closedFormHomologyPeriod_eq_zero_iff_integralTopForm_eq_zero`: such a period vanishes
  exactly when the integral does.
* `TauCeti.exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm`,
  `TauCeti.closedFormHomologyPeriod_singularHomologyMap_eq_zero_iff`: the same for the image of the
  fundamental class under a smooth map `u : C → X` and the pullbacks `u^* β`.
* `TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_neg_integralTopForm`,
  `TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`:
  on the fundamental class of the homological orientation of a smooth orientation, and on its images
  under smooth maps, periods are minus integrals.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 17 (top de Rham cohomology and the degree) and Chapter 18 (integration
  over smooth chains).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5 (integration and
  the fundamental class).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the degree).
-/

public section

noncomputable section

open Metric Module CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Periods of top forms are proportional to their integrals -/

section Proportional

variable {W H C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [BoundarylessManifold I C]
  [T2Space C] [CompactSpace C] [PreconnectedSpace C] {n : ℕ}

/-- **Periods of top forms are proportional to their integrals.** On a compact preconnected
oriented boundaryless manifold of dimension `n`, the periods of closed `n`-forms on any fixed class
`c ∈ Hₙ(C; ℤ)` are proportional to their integrals: `⟨[η], c⟩ ∫ η₀ = ⟨[η₀], c⟩ ∫ η`. Indeed a
closed top form of integral zero is exact. -/
theorem closedFormHomologyPeriod_mul_integralTopForm_comm
    (o : Manifold.Orientation I C (Fin n)) (c : ((singularChains ℤ).obj (TopCat.of C)).homology n)
    (η₀ η : closedForms I C n) :
    closedFormHomologyPeriod η c * integralTopForm o η₀.val =
      closedFormHomologyPeriod η₀ c * integralTopForm o η.val := by
  set a := integralTopForm o η₀.val
  set b := integralTopForm o η.val
  set θ : closedForms I C n := a • η - b • η₀
  have hcs (φ : SmoothForm I C ℝ n) : φ ∈ compactlySupportedForms I C n := by
    rw [compactlySupportedForms_eq_top]
    trivial
  have hθ : integralTopForm o θ.val.val = 0 := by
    have h₁ : θ.val = a • η.val - b • η₀.val := rfl
    rw [h₁, integralTopForm_sub_of_mem_compactlySupportedForms o (hcs _) (hcs _)]
    simp only [SetLike.val_smul, integralTopForm_smul, a, b]
    ring
  have hex : θ.val ∈ exactForms I C n := by
    rw [← exactCompactlySupportedForms_eq_exactForms]
    exact (mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero o (hcs _)).2 hθ
  have h := DFunLike.congr_fun (closedFormHomologyPeriod_eq_zero_of_mem_exactForms θ hex) c
  simp only [θ, closedFormHomologyPeriod_sub, closedFormHomologyPeriod_smul, AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply, smul_eq_mul, AddMonoidHom.zero_apply] at h
  linarith

end Proportional

/-! ### Closed surfaces -/

section Surface

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- The outward-normal orientation of the unit sphere `S² ⊆ ℝ³`, for the standard orientation of
`ℝ³`. -/
private abbrev sphereOrientation₂ : Manifold.Orientation (𝓡 2) (sphere (0 : ℝ³) 1) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation

/-- The area form of the unit sphere `S² ⊆ ℝ³`, as a closed form. -/
private abbrev sphereAreaForm : closedForms (𝓡 2) (sphere (0 : ℝ³) 1) 2 :=
  ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereVolumeForm,
    mem_closedForms_of_finrank_le (𝓡 2) (by simp) _⟩

/-- The area form of the unit sphere has integral `4π ≠ 0`. -/
private theorem integralTopForm_sphereAreaForm :
    integralTopForm sphereOrientation₂ sphereAreaForm.val.val = 4 * Real.pi :=
  Orientation.integralTopForm_sphereOrientation_sphereVolumeForm _

variable {W H C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C]

/-- A map `f : C → S²` collapsing the complement of a disc of a compact connected oriented surface
`C` has a regular value `y` at which its degree `d` is `±1`, and pulling the area form of `S²` back
along `f` multiplies its integral by `d`. -/
private theorem exists_contMDiff_sphere_integralTopForm_mpullback_sphereAreaForm
    (hW : finrank ℝ W = 2) (o : Manifold.Orientation I C (Fin 2)) :
    ∃ (f : C → sphere (0 : ℝ³) 1) (y : sphere (0 : ℝ³) 1) (hf : ContMDiff I (𝓡 2) ∞ f),
      IsRegularValue I (𝓡 2) f y ∧
      (degreeAtRegularValue o sphereOrientation₂ f y = 1 ∨
        degreeAtRegularValue o sphereOrientation₂ f y = -1) ∧
      integralTopForm o (closedForms.mpullback f hf 2 sphereAreaForm).val.val =
        degreeAtRegularValue o sphereOrientation₂ f y *
          integralTopForm sphereOrientation₂ sphereAreaForm.val.val := by
  have := connectedSpace_sphere (E := ℝ³) 2
  obtain ⟨f, y, hf, hy, hd⟩ :=
    exists_contMDiff_sphere_degreeAtRegularValue_eq_one_or_eq_neg_one hW o sphereOrientation₂
  have hfp : IsProperMap f := hf.continuous.isProperMap
  refine ⟨f, y, hf, hy, hd, ?_⟩
  rw [closedForms.coe_mpullback, SmoothForm.coe_mpullback,
    integralTopForm_mpullback_eq_degree_mul o sphereOrientation₂ hf hfp
      sphereAreaForm.val.isSmoothForm (isClosed_tsupport _).isCompact,
    degree_eq_degreeAtRegularValue o sphereOrientation₂ hf hfp hy]

/-- Pulling the area form of `S²` back along a map collapsing the complement of a disc of a
compact connected oriented surface `C` multiplies its integral by a sign `d`, and its period on a
fundamental class of `C` is `±d` times its period on a fundamental class of `S²`. -/
private theorem exists_closedFormHomologyPeriod_mpullback_sphereAreaForm (hW : finrank ℝ W = 2)
    (o : Manifold.Orientation I C (Fin 2)) {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ)
    {ν : ((singularChains ℤ).obj (TopCat.of (sphere (0 : ℝ³) 1))).homology 2}
    (hν : IsFundamentalClass (M := sphere (0 : ℝ³) 1) (N := ModuleCat.of ℤ ℤ) ν) :
    ∃ (f : C → sphere (0 : ℝ³) 1) (hf : ContMDiff I (𝓡 2) ∞ f) (s d : ℤ),
      (s = 1 ∨ s = -1) ∧ (d = 1 ∨ d = -1) ∧
      closedFormHomologyPeriod (closedForms.mpullback f hf 2 sphereAreaForm) μ =
        s * d * closedFormHomologyPeriod sphereAreaForm ν ∧
      integralTopForm o (closedForms.mpullback f hf 2 sphereAreaForm).val.val =
        d * integralTopForm sphereOrientation₂ sphereAreaForm.val.val := by
  obtain ⟨f, y, hf, hy, hd, hint⟩ :=
    exists_contMDiff_sphere_integralTopForm_mpullback_sphereAreaForm hW o
  obtain ⟨s, hs, hmap⟩ :=
    Manifold.Orientation.exists_singularHomologyMap_int_eq_degreeAtRegularValue_smul (k := 1)
    hW finrank_euclideanSpace_fin o sphereOrientation₂ (f := ⟨f, hf.continuous⟩)
    (hf.of_le (by simp)) hy hμ hν
  -- `hmap` is stated in degree `1 + 1` for the bundled map `⟨f, _⟩ : C(C, S²)`; restate it in
  -- degree `2`, which is the same degree by definition, so that it rewrites the period below.
  have hmap' : ContinuousMap.singularHomologyMap ℤ 2 ⟨f, hf.continuous⟩ μ =
      (s * degreeAtRegularValue o sphereOrientation₂ f y) • ν := hmap
  refine ⟨f, hf, s, degreeAtRegularValue o sphereOrientation₂ f y, hs, hd, ?_, hint⟩
  rw [closedFormHomologyPeriod_mpullback, hmap', map_zsmul, zsmul_eq_mul]
  push_cast
  ring

/-- On `S²` the period of the area form on a fundamental class is `±` its integral. Both are
compared with the torus `ℝ / ℤ × ℝ / ℤ` along a map collapsing the complement of a disc, and on
the torus periods on its class are integrals
(`TauCeti.closedFormHomologyPeriod_addCircleProdFundamentalClass`). -/
private theorem exists_closedFormHomologyPeriod_sphereAreaForm
    {ν : ((singularChains ℤ).obj (TopCat.of (sphere (0 : ℝ³) 1))).homology 2}
    (hν : IsFundamentalClass (M := sphere (0 : ℝ³) 1) (N := ModuleCat.of ℤ ℤ) ν) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ closedFormHomologyPeriod sphereAreaForm ν =
      s * integralTopForm sphereOrientation₂ sphereAreaForm.val.val := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨f, hf, s, d, hs, hd, hper, hint⟩ :=
    exists_closedFormHomologyPeriod_mpullback_sphereAreaForm (I := 𝓘(ℝ).prod 𝓘(ℝ))
      (C := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) (by simp)
      ((AddCircle.orientation 1).prod (AddCircle.orientation 1))
      (isFundamentalClass_addCircleProdFundamentalClass 1 1) hν
  rw [closedFormHomologyPeriod_addCircleProdFundamentalClass, hint] at hper
  refine ⟨s, hs, ?_⟩
  rcases hs with rfl | rfl <;> rcases hd with rfl | rfl <;> push_cast at hper ⊢ <;> linarith

/-- **Periods on the fundamental class of a closed surface are integrals.** Let `C` be a compact
connected boundaryless smooth surface with an orientation `o`, and `μ ∈ H₂(C; ℤ)` an integral
fundamental class of `C`. Then there is a sign `s = ±1` such that for every closed two-form `η`
on `C`, the period of `η` on `μ` is `s` times the integral of `η` over `C`. -/
theorem exists_closedFormHomologyPeriod_eq_mul_integralTopForm (hW : finrank ℝ W = 2)
    (o : Manifold.Orientation I C (Fin 2)) {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ η : closedForms I C 2, closedFormHomologyPeriod η μ = s * integralTopForm o η.val := by
  obtain ⟨ν, hν⟩ := exists_isFundamentalClass_sphere (E := ℝ³) (d := 1) finrank_euclideanSpace_fin ℤ
  obtain ⟨s₀, hs₀, hS⟩ := exists_closedFormHomologyPeriod_sphereAreaForm hν
  obtain ⟨f, hf, s, d, hs, hd, hper, hint⟩ :=
    exists_closedFormHomologyPeriod_mpullback_sphereAreaForm hW o hμ hν
  -- The pulled-back area form `η₀` has nonzero integral and period `s s₀` times its integral.
  set η₀ := closedForms.mpullback f hf 2 sphereAreaForm
  refine ⟨s * s₀, by rcases hs with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> norm_num,
    fun η ↦ ?_⟩
  have hη₀ : integralTopForm o η₀.val.val ≠ 0 := by
    rw [hint, integralTopForm_sphereAreaForm]
    rcases hd with rfl | rfl <;> simp [Real.pi_ne_zero]
  have hP₀ : closedFormHomologyPeriod η₀ μ = (s * s₀ : ℤ) * integralTopForm o η₀.val.val := by
    rw [hper, hS, hint]
    push_cast
    ring
  have key := closedFormHomologyPeriod_mul_integralTopForm_comm o μ η₀ η
  rw [hP₀] at key
  exact mul_right_cancel₀ hη₀ (key.trans (by ring))

/-- **A closed two-form has zero period on the fundamental class of a closed surface exactly when
its integral vanishes.** -/
theorem closedFormHomologyPeriod_eq_zero_iff_integralTopForm_eq_zero (hW : finrank ℝ W = 2)
    (o : Manifold.Orientation I C (Fin 2)) {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) (η : closedForms I C 2) :
    closedFormHomologyPeriod η μ = 0 ↔ integralTopForm o η.val = 0 := by
  obtain ⟨s, hs, h⟩ := exists_closedFormHomologyPeriod_eq_mul_integralTopForm hW o hμ
  rw [h η, mul_eq_zero, or_iff_right]
  rcases hs with rfl | rfl <;> norm_num

/-! ### The sign for the fundamental class of an orientation -/

/-- The integral fundamental class of the outward-normal orientation of the unit sphere `S²`. -/
private abbrev sphereIntFundamentalClass :
    ((singularChains ℤ).obj (TopCat.of (sphere (0 : ℝ³) 1))).homology 2 :=
  (sphereOrientation₂.toHomologicalOrientation (n := 1)
    finrank_euclideanSpace_fin).intFundamentalClass finrank_euclideanSpace_fin

/-- **Comparison of an oriented surface with the sphere.** For a compact connected boundaryless
surface `C` modelled on a plane `W`, with an orientation `o`, and every closed two-form `η` on `C`,
the period of `η` on the integral fundamental class `[C]_o` of `o` and its integral are in the same
ratio as the period of the area form `ω` of `S²` on `[S²]` and its integral:
`⟨[η], [C]_o⟩ ∫_{S²} ω = ⟨[ω], [S²]⟩ ∫_C η`. A map `f : C → S²` of degree `d = ±1` carries
`[C]_o` to `d [S²]` and pulls `ω` back to a form of integral `d ∫_{S²} ω`. -/
private theorem closedFormHomologyPeriod_intFundamentalClass_mul_integralTopForm_sphere
    [ChartedSpace W C] (hW : finrank ℝ W = 1 + 1) (o : Manifold.Orientation I C (Fin 2))
    (η : closedForms I C 2) :
    closedFormHomologyPeriod η ((o.toHomologicalOrientation hW).intFundamentalClass hW) *
        integralTopForm sphereOrientation₂ sphereAreaForm.val.val =
      closedFormHomologyPeriod sphereAreaForm sphereIntFundamentalClass *
        integralTopForm o η.val := by
  have := connectedSpace_sphere (E := ℝ³) 2
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := finrank_euclideanSpace_fin
  obtain ⟨f, y, hf, hy, hd, hη₀⟩ :=
    exists_contMDiff_sphere_integralTopForm_mpullback_sphereAreaForm (by simpa using hW) o
  set d := degreeAtRegularValue o sphereOrientation₂ f y
  set c := (o.toHomologicalOrientation hW).intFundamentalClass hW
  -- The degree formula `f_*[C]_o = d [S²]`, stated in degree `1 + 1`, which is `2` by definition.
  have hmapℤ : ContinuousMap.singularHomologyMap ℤ 2 ⟨f, hf.continuous⟩ c =
      d • sphereIntFundamentalClass :=
    Manifold.Orientation.singularHomologyMap_intFundamentalClass_eq_degreeAtRegularValue_smul hW h2
      o sphereOrientation₂ (f := ⟨f, hf.continuous⟩) hy
  set η₀ := closedForms.mpullback f hf 2 sphereAreaForm
  have hper : closedFormHomologyPeriod η₀ c =
      d * closedFormHomologyPeriod sphereAreaForm sphereIntFundamentalClass := by
    refine (closedFormHomologyPeriod_mpullback hf sphereAreaForm c).trans ?_
    rw [hmapℤ, map_zsmul, zsmul_eq_mul]
  have key := closedFormHomologyPeriod_mul_integralTopForm_comm o c η₀ η
  rw [hη₀, hper] at key
  have hdd : (d : ℝ) * d = 1 := by rcases hd with h | h <;> simp [d, h]
  linear_combination (d : ℝ) * key +
    (closedFormHomologyPeriod sphereAreaForm sphereIntFundamentalClass * integralTopForm o η.val -
      closedFormHomologyPeriod η c *
        integralTopForm sphereOrientation₂ sphereAreaForm.val.val) * hdd

/-- **The sign on the sphere.** The period of the area form `ω` of `S²` on the fundamental class
`[S²]` of the outward-normal orientation is `-∫_{S²} ω`. The sphere is compared with the torus
`ℝ / ℤ × ℝ / ℤ`, oriented by the product of the positive orientations of the two circles. The
fundamental class of that orientation is minus the class `[ℝ / ℤ] × [ℝ / ℤ]` of the parameter
torus (`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod`), on which periods
are integrals (`TauCeti.closedFormHomologyPeriod_addCircleProdFundamentalClass`). -/
private theorem closedFormHomologyPeriod_sphereAreaForm_sphereIntFundamentalClass :
    closedFormHomologyPeriod sphereAreaForm sphereIntFundamentalClass =
      -integralTopForm sphereOrientation₂ sphereAreaForm.val.val := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  -- The homological orientation of the torus is read in the products of the circle charts.
  let := chartedSpaceProd ℝ ℝ (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))
  have hW : finrank ℝ (ℝ × ℝ) = 1 + 1 := by simp
  set o := (AddCircle.orientation (1 : ℝ)).prod (AddCircle.orientation (1 : ℝ))
  -- `[T²]_o = [ℝ / ℤ] × (-[ℝ / ℤ]) = -([ℝ / ℤ] × [ℝ / ℤ])`.
  have hT : (o.toHomologicalOrientation hW).intFundamentalClass hW =
      -addCircleProdFundamentalClass 1 1 := by
    have h := AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod (1 : ℝ)
      (n := 0) (by simp) (AddCircle.orientation 1) hW
    rw [AddCircle.intFundamentalClass_toHomologicalOrientation_orientation, pow_zero, one_smul,
      map_neg] at h
    rw [addCircleProdFundamentalClass_def]
    -- `h` is stated in the degrees `0 + 1` and `0 + 1 + (0 + 1)` of the product lemma, which are
    -- `1` and `2` by evaluation.
    exact h
  -- A closed two-form on the torus of nonzero integral `d ∫_{S²} ω`, pulled back from `S²`.
  obtain ⟨f, y, hf, -, hd, hint⟩ :=
    exists_contMDiff_sphere_integralTopForm_mpullback_sphereAreaForm (I := 𝓘(ℝ).prod 𝓘(ℝ))
      (C := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) (by simp) o
  have key := closedFormHomologyPeriod_intFundamentalClass_mul_integralTopForm_sphere hW o
    (closedForms.mpullback f hf 2 sphereAreaForm)
  rw [hT, map_neg, closedFormHomologyPeriod_addCircleProdFundamentalClass, hint] at key
  set d := degreeAtRegularValue o sphereOrientation₂ f y
  have hdA : (d : ℝ) * integralTopForm sphereOrientation₂ sphereAreaForm.val.val ≠ 0 := by
    rw [integralTopForm_sphereAreaForm]
    rcases hd with h | h <;> simp [h, Real.pi_ne_zero]
  exact mul_right_cancel₀ hdA (by linear_combination -key)

/-- **Periods on the fundamental class of an oriented surface are minus integrals.** For every
compact connected boundaryless surface `C` with an orientation `o`, and every closed two-form `η`
on `C`, the period of `η` on the integral fundamental class `[C]_o` of the homological orientation
of `o` is minus the integral of `η` over `C`:

`⟨[η], [C]_o⟩ = -∫_C η`.

The sign is that of the local orientations of `ℝ`
(`TauCeti.coe_localOrientationOfOrientedChart_refl_eq_neg_pathPairHom`), by which the positive
orientation of a circle has fundamental class minus its circuit class
(`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`). For an arbitrary integral
fundamental class of `C` the sign depends on the class
(`TauCeti.exists_closedFormHomologyPeriod_eq_mul_integralTopForm`). -/
theorem closedFormHomologyPeriod_intFundamentalClass_eq_neg_integralTopForm [ChartedSpace W C]
    (hW : finrank ℝ W = 1 + 1) (o : Manifold.Orientation I C (Fin 2)) (η : closedForms I C 2) :
    closedFormHomologyPeriod η ((o.toHomologicalOrientation hW).intFundamentalClass hW) =
      -integralTopForm o η.val := by
  have hA : integralTopForm sphereOrientation₂ sphereAreaForm.val.val ≠ 0 := by
    rw [integralTopForm_sphereAreaForm]
    positivity
  have key := closedFormHomologyPeriod_intFundamentalClass_mul_integralTopForm_sphere hW o η
  rw [closedFormHomologyPeriod_sphereAreaForm_sphereIntFundamentalClass] at key
  exact mul_right_cancel₀ hA (key.trans (by ring))

variable {W' H' X : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ W' H'} [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- **The period of a closed two-form on the image of the fundamental class of a closed surface is
the integral of its pullback.** For a smooth map `u : C → X` from a compact connected oriented
boundaryless surface and an integral fundamental class `μ` of `C`, there is a sign `s = ±1` such
that for every closed two-form `β` on `X`, the period of `β` on `u_* μ ∈ H₂(X; ℤ)` is `s` times
`∫_C u^* β`. -/
theorem exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm
    (hW : finrank ℝ W = 2) (o : Manifold.Orientation I C (Fin 2))
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) {u : C → X}
    (hu : ContMDiff I J ∞ u) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ β : closedForms J X 2,
      closedFormHomologyPeriod β (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ) =
        s * integralTopForm o (mpullback I J u β.val.val) := by
  obtain ⟨s, hs, h⟩ := exists_closedFormHomologyPeriod_eq_mul_integralTopForm hW o hμ
  refine ⟨s, hs, fun β ↦ ?_⟩
  rw [← closedFormHomologyPeriod_mpullback hu, h, closedForms.coe_mpullback,
    SmoothForm.coe_mpullback]

/-- A closed two-form `β` has zero period on the image `u_* μ` of the fundamental class of a closed
surface exactly when `∫_C u^* β = 0`. -/
theorem closedFormHomologyPeriod_singularHomologyMap_eq_zero_iff (hW : finrank ℝ W = 2)
    (o : Manifold.Orientation I C (Fin 2)) {μ : ((singularChains ℤ).obj (TopCat.of C)).homology 2}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) {u : C → X}
    (hu : ContMDiff I J ∞ u) (β : closedForms J X 2) :
    closedFormHomologyPeriod β (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩ μ) = 0 ↔
      integralTopForm o (mpullback I J u β.val.val) = 0 := by
  rw [← closedFormHomologyPeriod_mpullback hu,
    closedFormHomologyPeriod_eq_zero_iff_integralTopForm_eq_zero hW o hμ, closedForms.coe_mpullback,
    SmoothForm.coe_mpullback]


/-- **Periods on the image of the fundamental class of an oriented surface are minus integrals.**
For a smooth map `u : C → X` from a compact connected boundaryless surface with an orientation `o`,
and every closed two-form `β` on `X`, the period of `β` on the image `u_*[C]_o` of the integral
fundamental class of `o` is minus the integral of `u^* β` over `C`:

`⟨[β], u_*[C]_o⟩ = -∫_C u^* β`. -/
theorem closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm
    [ChartedSpace W C] (hW : finrank ℝ W = 1 + 1) (o : Manifold.Orientation I C (Fin 2))
    {u : C → X} (hu : ContMDiff I J ∞ u) (β : closedForms J X 2) :
    closedFormHomologyPeriod β (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩
        ((o.toHomologicalOrientation hW).intFundamentalClass hW)) =
      -integralTopForm o (mpullback I J u β.val.val) := by
  -- The class `[C]_o` lives in the homology of `singularHomologyFunctor` in degree `1 + 1`, which
  -- is by definition the homology of the singular chains in degree `2` where
  -- `closedFormHomologyPeriod_mpullback` is stated.
  refine (closedFormHomologyPeriod_mpullback hu β _).symm.trans
    ((closedFormHomologyPeriod_intFundamentalClass_eq_neg_integralTopForm hW o _).trans ?_)
  rw [closedForms.coe_mpullback, SmoothForm.coe_mpullback]

end Surface

end TauCeti
