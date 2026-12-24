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
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Torus
import TauCeti.Geometry.Manifold.SmoothSingular.CrossLoop
import TauCeti.Geometry.Sphere.Connected

/-!
# Integration against the fundamental class of a closed oriented manifold

Let `C` be a compact connected boundaryless smooth manifold of dimension `m ≥ 1` with an
orientation `o`. The period `⟨[η], c⟩` of a closed `m`-form `η` on a class `c ∈ Hₘ(C; ℤ)`
(`TauCeti.closedFormHomologyPeriod`) is its integral over a smooth cycle representing `c`. The
orientation selects an integral fundamental class `[C]_o ∈ Hₘ(C; ℤ)`, that of the homological
orientation of `o`. This file proves that integration over `C` is the period on this class, up to a
sign depending only on the dimension:

`⟨[η], [C]_o⟩ = (-1) ^ (m (m + 1) / 2) ∫_C η`

(`TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_neg_one_pow_mul_integralTopForm`). The
sign is `-, -, +, +` in dimensions `1, 2, 3, 4`, and has period four. For a smooth map `u : C → X`
and a closed `m`-form `β` on `X` it follows that
`⟨[β], u_*[C]_o⟩ = (-1) ^ (m (m + 1) / 2) ∫_C u^* β`
(`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass`).

An arbitrary integral fundamental class `μ` of `C` (`TauCeti.IsFundamentalClass`, a notion that
carries no orientation datum) satisfies `⟨[η], μ⟩ = s ∫_C η` with one sign `s = ±1` for all `η`
(`TauCeti.exists_closedFormHomologyPeriod_eq_mul_integralTopForm`). In particular a closed top form
has zero period on `μ` exactly when its integral vanishes.

**The sign.** It is that of the local orientations of `ℝᵐ` which define `[C]_o`. The local
orientation of `ℝ` is inherited from the generator `[-1] - [1]` of the reduced homology of its
zero-sphere, so the positive orientation of a circle has fundamental class minus its circuit class
(`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`); and the fundamental class of
a product orientation is `(-1) ^ (k l)` times the cross product of the fundamental classes of the
factors, of dimensions `k` and `l`
(`TauCeti.Manifold.Orientation.intFundamentalClass_toHomologicalOrientation_prod`). A product of `m`
circles therefore contributes `m` signs from the circles and `m (m - 1) / 2` from the products.

**The proof.**

* Integration identifies the top de Rham cohomology of `C` with `ℝ`: a closed top form of integral
  zero is exact (`TauCeti.mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero`), and exact
  forms have zero periods. So the period on a fixed class is a fixed multiple of the integral, and
  it remains to compute it for one form of nonzero integral.
* A map `f : C → Sᵐ` collapsing the complement of a coordinate disc has degree `d = ±1`
  (`TauCeti.exists_contMDiff_sphere_degreeAtRegularValue_eq_one_or_eq_neg_one`). By
  `Manifold.Orientation.singularHomologyMap_intFundamentalClass_eq_degreeAtRegularValue_smul`
  it carries the fundamental class to `f_*[C]_o = d [Sᵐ]`, and pulling a form back along it
  multiplies the integral by `d` (`TauCeti.integralTopForm_mpullback_eq_degree_mul`). So the formula
  holds for `C` if and only if it holds for `Sᵐ`, and it suffices to prove it for one manifold in
  each dimension.
* In dimension one that manifold is the circle, where the period on the circuit class is the
  integral (`AddCircle.closedFormHomologyPeriod_fundamentalClass`).
* In dimension `m + 1` it is the product of the torus `T` of dimension `m` with a circle. The
  formula for `Sᵐ` gives the one for `T`, and the period of `pr₁^* θ ∧ pr₂^* β` on the cross product
  of a class with the circuit class is the product of the periods
  (`AddCircle.closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_fundamentalClass`).

## Main results

* `TauCeti.closedFormHomologyPeriod_mul_integralTopForm_comm`: on a compact preconnected oriented
  boundaryless manifold, the periods of top forms on a fixed class are proportional to their
  integrals.
* `TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_neg_one_pow_mul_integralTopForm`: the
  period of a closed top form on the fundamental class of an orientation is
  `(-1) ^ (m (m + 1) / 2)` times its integral. The cases of surfaces and of four-manifolds are
  `TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_neg_integralTopForm` and
  `TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm`.
* `TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass`: the same for the image
  of the fundamental class under a smooth map `u : C → X` and the pullbacks `u^* β`, with the case
  of surfaces
  `TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm`.
* `TauCeti.exists_closedFormHomologyPeriod_eq_mul_integralTopForm`,
  `TauCeti.exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm`: on an
  arbitrary integral fundamental class, and on its images, periods are integrals up to one sign for
  all forms.
* `TauCeti.closedFormHomologyPeriod_eq_zero_iff_integralTopForm_eq_zero`,
  `TauCeti.closedFormHomologyPeriod_singularHomologyMap_eq_zero_iff`: such a period vanishes exactly
  when the integral does.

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
  simp only [θ, closedFormHomologyPeriod_sub, closedFormHomologyPeriod_smul, sub_apply,
    AddMonoidHom.smul_apply, smul_eq_mul, zero_apply] at h
  linarith

end Proportional

/-! ### Comparison with the sphere -/

section Sphere

local notation "𝕊[" n "]" => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- The outward-normal orientation of the unit sphere `Sⁿ`, for the standard orientation of
`ℝⁿ⁺¹`. -/
private abbrev stdSphereOrientation (n : ℕ) : Manifold.Orientation (𝓡 n) 𝕊[n] (Fin n) :=
  (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation.sphereOrientation

/-- The integral fundamental class of the outward-normal orientation of the unit sphere
`Sⁿ⁺¹`. -/
private abbrev sphereIntFundamentalClass (n : ℕ) :
    ((singularChains ℤ).obj (TopCat.of 𝕊[n + 1])).homology (n + 1) :=
  ((stdSphereOrientation (n + 1)).toHomologicalOrientation
    finrank_euclideanSpace_fin).intFundamentalClass finrank_euclideanSpace_fin

/-- The unit sphere `Sⁿ⁺¹` carries a closed top form of integral one. -/
private theorem exists_integralTopForm_sphere_eq_one (n : ℕ) :
    ∃ σ : closedForms (𝓡 (n + 1)) 𝕊[n + 1] (n + 1),
      integralTopForm (stdSphereOrientation (n + 1)) σ.val.val = 1 := by
  have := connectedSpace_sphere (E := EuclideanSpace ℝ (Fin (n + 1 + 1))) (n + 1)
  obtain ⟨x⟩ : Nonempty 𝕊[n + 1] := inferInstance
  obtain ⟨σ, -, hσ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one
    (stdSphereOrientation (n + 1)) x Filter.univ_mem
  exact ⟨⟨σ.val, mem_closedForms_of_finrank_le _ (by simp) _⟩, hσ⟩

variable {W H C : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [T2Space C] [CompactSpace C]
  [ConnectedSpace C] {n : ℕ}

/-- A map `f : C → Sⁿ⁺¹` collapsing the complement of a disc of a compact connected oriented
manifold `C` of dimension `n + 1` has a regular value `y` at which its degree `d` is `±1`, and
pulling a top form of the sphere back along `f` multiplies its integral by `d`. -/
private theorem exists_contMDiff_sphere_integralTopForm_mpullback
    (hW : finrank ℝ W = n + 1) (o : Manifold.Orientation I C (Fin (n + 1))) :
    ∃ (f : C → 𝕊[n + 1]) (y : 𝕊[n + 1]) (hf : ContMDiff I (𝓡 (n + 1)) ∞ f),
      IsRegularValue I (𝓡 (n + 1)) f y ∧
      (degreeAtRegularValue o (stdSphereOrientation (n + 1)) f y = 1 ∨
        degreeAtRegularValue o (stdSphereOrientation (n + 1)) f y = -1) ∧
      ∀ σ : closedForms (𝓡 (n + 1)) 𝕊[n + 1] (n + 1),
        integralTopForm o (closedForms.mpullback f hf (n + 1) σ).val.val =
          degreeAtRegularValue o (stdSphereOrientation (n + 1)) f y *
            integralTopForm (stdSphereOrientation (n + 1)) σ.val.val := by
  have := connectedSpace_sphere (E := EuclideanSpace ℝ (Fin (n + 1 + 1))) (n + 1)
  obtain ⟨f, y, hf, hy, hd⟩ :=
    exists_contMDiff_sphere_degreeAtRegularValue_eq_one_or_eq_neg_one hW o
      (stdSphereOrientation (n + 1))
  have hfp : IsProperMap f := hf.continuous.isProperMap
  refine ⟨f, y, hf, hy, hd, fun σ ↦ ?_⟩
  rw [closedForms.coe_mpullback, SmoothForm.coe_mpullback,
    integralTopForm_mpullback_eq_degree_mul o _ hf hfp σ.val.isSmoothForm
      (isClosed_tsupport _).isCompact, degree_eq_degreeAtRegularValue o _ hf hfp hy]

/-- **Comparison with the sphere.** Let `c ∈ Hₙ₊₁(C; ℤ)` be a class carried to `(s d) [Sⁿ⁺¹]` by a
smooth map `f : C → Sⁿ⁺¹` which multiplies integrals of top forms by `d = ±1`. Then for every
closed top form `η` of `C` and every closed top form `σ` of the sphere,
`⟨[η], c⟩ ∫ σ = s ⟨[σ], [Sⁿ⁺¹]⟩ ∫_C η`. -/
private theorem closedFormHomologyPeriod_mul_integralTopForm_sphere
    (o : Manifold.Orientation I C (Fin (n + 1))) {f : C → 𝕊[n + 1]}
    (hf : ContMDiff I (𝓡 (n + 1)) ∞ f) {s d : ℤ} (hd : d = 1 ∨ d = -1)
    {c : ((singularChains ℤ).obj (TopCat.of C)).homology (n + 1)}
    (hc : ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨f, hf.continuous⟩ c =
      (s * d) • sphereIntFundamentalClass n)
    (σ : closedForms (𝓡 (n + 1)) 𝕊[n + 1] (n + 1))
    (hint : integralTopForm o (closedForms.mpullback f hf (n + 1) σ).val.val =
      d * integralTopForm (stdSphereOrientation (n + 1)) σ.val.val)
    (η : closedForms I C (n + 1)) :
    closedFormHomologyPeriod η c * integralTopForm (stdSphereOrientation (n + 1)) σ.val.val =
      s * closedFormHomologyPeriod σ (sphereIntFundamentalClass n) *
        integralTopForm o η.val.val := by
  have hper : closedFormHomologyPeriod (closedForms.mpullback f hf (n + 1) σ) c =
      s * d * closedFormHomologyPeriod σ (sphereIntFundamentalClass n) := by
    rw [closedFormHomologyPeriod_mpullback, hc, map_zsmul, zsmul_eq_mul]
    push_cast
    rfl
  have key := closedFormHomologyPeriod_mul_integralTopForm_comm o c
    (closedForms.mpullback f hf (n + 1) σ) η
  rw [hint, hper] at key
  have hdd : (d : ℝ) * d = 1 := by rcases hd with h | h <;> simp [h]
  linear_combination (d : ℝ) * key +
    (s * closedFormHomologyPeriod σ (sphereIntFundamentalClass n) * integralTopForm o η.val.val -
      closedFormHomologyPeriod η c *
        integralTopForm (stdSphereOrientation (n + 1)) σ.val.val) * hdd

/-- **Comparison of an oriented manifold with the sphere.** For a compact connected oriented
manifold `C` of dimension `n + 1`, the periods of closed top forms on the integral fundamental class
of the orientation are in the same ratio to integrals as on the sphere:
`⟨[η], [C]_o⟩ ∫ σ = ⟨[σ], [Sⁿ⁺¹]⟩ ∫_C η`. -/
private theorem closedFormHomologyPeriod_intFundamentalClass_mul_integralTopForm_sphere
    [ChartedSpace W C] (hW : finrank ℝ W = n + 1) (o : Manifold.Orientation I C (Fin (n + 1)))
    (σ : closedForms (𝓡 (n + 1)) 𝕊[n + 1] (n + 1)) (η : closedForms I C (n + 1)) :
    closedFormHomologyPeriod η ((o.toHomologicalOrientation hW).intFundamentalClass hW) *
        integralTopForm (stdSphereOrientation (n + 1)) σ.val.val =
      closedFormHomologyPeriod σ (sphereIntFundamentalClass n) * integralTopForm o η.val.val := by
  have := connectedSpace_sphere (E := EuclideanSpace ℝ (Fin (n + 1 + 1))) (n + 1)
  obtain ⟨f, y, hf, hy, hd, hint⟩ := exists_contMDiff_sphere_integralTopForm_mpullback hW o
  have hmap :=
    Manifold.Orientation.singularHomologyMap_intFundamentalClass_eq_degreeAtRegularValue_smul hW
      finrank_euclideanSpace_fin o (stdSphereOrientation (n + 1)) (f := ⟨f, hf.continuous⟩) hy
  have key := closedFormHomologyPeriod_mul_integralTopForm_sphere o hf (s := 1) hd
    (hmap.trans (congrArg (· • _) (one_mul _).symm)) σ (hint σ) η
  rwa [Int.cast_one, one_mul] at key

/-! ### Products with a circle -/

omit [ConnectedSpace C] in
/-- **Periods on the fundamental class of a product with a circle.** For a compact oriented manifold
`C` of dimension `n + 1`, closed forms `θ` of top degree on `C` and `β` of degree one on the circle
`ℝ / pℤ`, the period of `pr₁^* θ ∧ pr₂^* β` on the integral fundamental class of the product
orientation of `C × ℝ / pℤ` is `(-1) ^ n ⟨[θ], [C]⟩ ∫ β`. The sign `(-1) ^ (n + 1)` comes from the
fundamental class of a product orientation, and the remaining `-1` from the fundamental class of the
circle, which is minus its circuit class. -/
private theorem closedFormHomologyPeriod_wedge_intFundamentalClass_prod_orientation
    [ChartedSpace W C] (p : ℝ) [Fact (0 < p)] [ChartedSpace (W × ℝ) (C × AddCircle p)]
    (hW : finrank ℝ W = n + 1) (hW' : finrank ℝ (W × ℝ) = n + 1 + 1)
    (o : Manifold.Orientation I C (Fin (n + 1))) (θ : closedForms I C (n + 1))
    (β : closedForms 𝓘(ℝ) (AddCircle p) 1) :
    closedFormHomologyPeriod
        ⟨_, SmoothForm.wedge_mpullback_fst_snd_mem_closedForms
          (SmoothForm.mem_closedForms_iff_isClosed.1 θ.property)
          (SmoothForm.mem_closedForms_iff_isClosed.1 β.property)⟩
        (((o.prod (AddCircle.orientation p)).toHomologicalOrientation hW').intFundamentalClass
          hW') =
      (-1) ^ n * (closedFormHomologyPeriod θ
          ((o.toHomologicalOrientation hW).intFundamentalClass hW) *
        integralTopForm (AddCircle.orientation p) β.val.val) := by
  have h := Manifold.Orientation.intFundamentalClass_toHomologicalOrientation_prod hW
    (by simp : finrank ℝ ℝ = 0 + 1) hW' o (AddCircle.orientation p)
  rw [AddCircle.intFundamentalClass_toHomologicalOrientation_orientation, map_neg] at h
  have h' : ((o.prod (AddCircle.orientation p)).toHomologicalOrientation hW').intFundamentalClass
      hW' = (-1 : ℤ) ^ n • TopCat.singularHomologyCrossBilinear ℤ (TopCat.of C)
        (TopCat.of (AddCircle p)) (n + 1) 1 (n + 1 + 1) rfl
          ((o.toHomologicalOrientation hW).intFundamentalClass hW) (AddCircle.fundamentalClass p) :=
    h.trans ((zsmul_neg _ _).trans ((neg_zsmul _ _).symm.trans (congrArg (· • _) (by
      rw [zero_add, mul_one, pow_succ, mul_neg_one, neg_neg]))))
  refine (congrArg (closedFormHomologyPeriod _) h').trans ((map_zsmul _ _ _).trans ?_)
  refine (congrArg ((-1 : ℤ) ^ n • ·)
    (AddCircle.closedFormHomologyPeriod_wedge_singularHomologyCrossBilinear_fundamentalClass
      p θ β _)).trans ?_
  rw [zsmul_eq_mul]
  push_cast
  rfl

/-- The form `vol ∧ dt` on the product of the torus `∏ ℝ / pᵢℤ`, `i < n`, with the circle
`ℝ / pₙℤ` has integral `∏ pᵢ` for the product orientation. -/
private theorem integralTopForm_wedge_torusVolumeForm_timeForm (p : Fin (n + 1) → ℝ)
    [∀ i, Fact (0 < p i)] :
    integralTopForm ((torusOrientation fun i : Fin n ↦ p i.castSucc).prod
        (AddCircle.orientation (p (Fin.last n))))
      (SmoothForm.wedge
        (SmoothForm.mpullback Prod.fst contMDiff_fst (torusVolumeForm fun i : Fin n ↦ p i.castSucc))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (p (Fin.last n))))).val =
      ∏ i, p i := by
  rw [← mpullback_piSnoc_torusVolumeForm, ← integralTopForm_torusVolumeForm p,
    SmoothForm.coe_mpullback]
  exact (Diffeomorph.piSnoc (fun _ ↦ 𝓘(ℝ))
    (fun i ↦ AddCircle (p i)) ∞).toHomeomorph.isOpenEmbedding
      |>.integralTopForm_mpullback_of_isOrientationPreservingAt
        (isOrientationPreservingAt_piSnoc_torusOrientation p ∞) (by simp)

/-! ### The formula in every positive dimension -/

/-- The sign `(-1) ^ (m (m + 1) / 2)` changes by `(-1) ^ m` from dimension `m - 1` to `m`, with
`m = n + 2`. -/
private theorem neg_one_pow_mul_neg_one_pow (n : ℕ) :
    (-1 : ℝ) ^ n * (-1) ^ ((n + 1) * (n + 2) / 2) = (-1) ^ ((n + 2) * (n + 3) / 2) := by
  have h : (n + 2) * (n + 3) / 2 = n + 2 + (n + 1) * (n + 2) / 2 := by
    rw [show (n + 2) * (n + 3) = (n + 1) * (n + 2) + (n + 2) * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos, add_comm]
  rw [h, pow_add, pow_add]
  norm_num

/-- If a compact connected oriented manifold `C` of dimension `n + 1` has a closed top form `η` of
nonzero integral whose period on `[C]_o` is `t` times its integral, then on the sphere `Sⁿ⁺¹` every
period of a top form on the fundamental class is `t` times the integral. -/
private theorem closedFormHomologyPeriod_sphereIntFundamentalClass_of_ne_zero
    [ChartedSpace W C] (hW : finrank ℝ W = n + 1) (o : Manifold.Orientation I C (Fin (n + 1)))
    {t : ℝ} {η : closedForms I C (n + 1)} (hη : integralTopForm o η.val.val ≠ 0)
    (h : closedFormHomologyPeriod η ((o.toHomologicalOrientation hW).intFundamentalClass hW) =
      t * integralTopForm o η.val.val)
    (σ : closedForms (𝓡 (n + 1)) 𝕊[n + 1] (n + 1)) :
    closedFormHomologyPeriod σ (sphereIntFundamentalClass n) =
      t * integralTopForm (stdSphereOrientation (n + 1)) σ.val.val := by
  have key := closedFormHomologyPeriod_intFundamentalClass_mul_integralTopForm_sphere hW o σ η
  rw [h] at key
  exact mul_right_cancel₀ hη (by linear_combination -key)

/-- **The formula on spheres.** The period of a closed top form `σ` of `Sⁿ⁺¹` on the integral
fundamental class of the outward-normal orientation is `(-1) ^ ((n + 1) (n + 2) / 2) ∫ σ`.

By induction on the dimension: the sphere is compared with the circle in dimension one, and in
dimension `n + 2` with the product of the torus of dimension `n + 1`, for which the formula follows
from the formula on `Sⁿ⁺¹`, with a circle. -/
private theorem closedFormHomologyPeriod_sphereIntFundamentalClass (n : ℕ)
    (σ : closedForms (𝓡 (n + 1)) 𝕊[n + 1] (n + 1)) :
    closedFormHomologyPeriod σ (sphereIntFundamentalClass n) =
      (-1) ^ ((n + 1) * (n + 2) / 2) *
        integralTopForm (stdSphereOrientation (n + 1)) σ.val.val := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let dt : closedForms 𝓘(ℝ) (AddCircle (1 : ℝ)) 1 :=
    ⟨AddCircle.timeForm 1, (AddCircle.isClosed_timeForm 1).mem_closedForms⟩
  have hdt : integralTopForm (AddCircle.orientation 1) dt.val.val = 1 :=
    AddCircle.integralTopForm_timeForm 1
  induction n with
  | zero =>
    refine closedFormHomologyPeriod_sphereIntFundamentalClass_of_ne_zero (by simp)
      (AddCircle.orientation 1) (η := dt) (hdt.trans_ne one_ne_zero) ?_ σ
    refine (congrArg (closedFormHomologyPeriod dt)
      (AddCircle.intFundamentalClass_toHomologicalOrientation_orientation 1)).trans ?_
    refine (map_neg _ _).trans ((congrArg _
      (AddCircle.closedFormHomologyPeriod_fundamentalClass 1 dt)).trans ?_)
    norm_num
  | succ n ih =>
    -- The torus `T` of dimension `n + 1`, its volume form `θ`, and the product `T × ℝ / ℤ`.
    let T := ∀ _ : Fin (n + 1), AddCircle (1 : ℝ)
    let : ChartedSpace (Fin (n + 1) → ℝ) T :=
      piChartedSpace (fun _ ↦ ℝ) (fun _ ↦ AddCircle (1 : ℝ))
    let := chartedSpaceProd (Fin (n + 1) → ℝ) ℝ T (AddCircle (1 : ℝ))
    have hT : finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
    let oT := torusOrientation fun _ : Fin (n + 1) ↦ (1 : ℝ)
    let θ : closedForms _ T (n + 1) :=
      ⟨torusVolumeForm fun _ ↦ 1, mem_closedForms_of_finrank_le _ hT.le _⟩
    have hθ : integralTopForm oT θ.val.val = 1 :=
      (integralTopForm_torusVolumeForm _).trans Finset.prod_const_one
    -- The formula for `T`, from the formula for `Sⁿ⁺¹`.
    have hperT : closedFormHomologyPeriod θ
        ((oT.toHomologicalOrientation hT).intFundamentalClass hT) =
          (-1) ^ ((n + 1) * (n + 2) / 2) := by
      obtain ⟨σ₀, hσ₀⟩ := exists_integralTopForm_sphere_eq_one n
      have key :=
        closedFormHomologyPeriod_intFundamentalClass_mul_integralTopForm_sphere hT oT σ₀ θ
      rwa [ih, hσ₀, hθ, mul_one, mul_one, mul_one] at key
    have hprod := (integralTopForm_wedge_torusVolumeForm_timeForm
      fun _ : Fin (n + 2) ↦ (1 : ℝ)).trans Finset.prod_const_one
    refine closedFormHomologyPeriod_sphereIntFundamentalClass_of_ne_zero (by simp)
      (oT.prod (AddCircle.orientation 1)) (η := ⟨_,
        SmoothForm.wedge_mpullback_fst_snd_mem_closedForms
          (SmoothForm.mem_closedForms_iff_isClosed.1 θ.property)
          (SmoothForm.mem_closedForms_iff_isClosed.1 dt.property)⟩)
      (hprod.trans_ne one_ne_zero) ?_ σ
    refine (closedFormHomologyPeriod_wedge_intFundamentalClass_prod_orientation 1 hT (by simp) oT θ
      dt).trans ?_
    rw [hperT, hdt, mul_one, neg_one_pow_mul_neg_one_pow]
    exact (mul_one _).symm.trans (congrArg _ hprod.symm)

/-- **Integration against the fundamental class of an orientation.** For every compact connected
boundaryless manifold `C` of dimension `m = n + 1` with an orientation `o`, and every closed top
form `η` on `C`, the period of `η` on the integral fundamental class `[C]_o` of the homological
orientation of `o` is the integral of `η` over `C` up to a sign depending only on `m`:

`⟨[η], [C]_o⟩ = (-1) ^ (m (m + 1) / 2) ∫_C η`.

The sign is `-, -, +, +` in dimensions `1, 2, 3, 4` and has period four. It is that of the local
orientations of `ℝᵐ`: in dimension one the positive orientation of a circle has fundamental class
minus its circuit class (`AddCircle.intFundamentalClass_toHomologicalOrientation_orientation`), and
the fundamental class of a product orientation is `(-1) ^ (k l)` times the cross product of the
fundamental classes of the factors, of dimensions `k` and `l`
(`TauCeti.Manifold.Orientation.intFundamentalClass_toHomologicalOrientation_prod`). -/
theorem closedFormHomologyPeriod_intFundamentalClass_eq_neg_one_pow_mul_integralTopForm
    [ChartedSpace W C] (hW : finrank ℝ W = n + 1) (o : Manifold.Orientation I C (Fin (n + 1)))
    (η : closedForms I C (n + 1)) :
    closedFormHomologyPeriod η ((o.toHomologicalOrientation hW).intFundamentalClass hW) =
      (-1) ^ ((n + 1) * (n + 2) / 2) * integralTopForm o η.val.val := by
  obtain ⟨σ, hσ⟩ := exists_integralTopForm_sphere_eq_one n
  have key := closedFormHomologyPeriod_intFundamentalClass_mul_integralTopForm_sphere hW o σ η
  rwa [closedFormHomologyPeriod_sphereIntFundamentalClass, hσ, mul_one, mul_one] at key

/-- **Periods on the fundamental class of a closed oriented surface are minus integrals**, the case
of dimension two of
`TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_neg_one_pow_mul_integralTopForm`:
`⟨[η], [C]_o⟩ = -∫_C η`. -/
theorem closedFormHomologyPeriod_intFundamentalClass_eq_neg_integralTopForm [ChartedSpace W C]
    (hW : finrank ℝ W = 1 + 1) (o : Manifold.Orientation I C (Fin 2)) (η : closedForms I C 2) :
    closedFormHomologyPeriod η ((o.toHomologicalOrientation hW).intFundamentalClass hW) =
      -integralTopForm o η.val := by
  refine (closedFormHomologyPeriod_intFundamentalClass_eq_neg_one_pow_mul_integralTopForm hW o
    η).trans ?_
  norm_num

/-- **Periods on the fundamental class of a closed oriented four-manifold are integrals**, the case
of dimension four of
`TauCeti.closedFormHomologyPeriod_intFundamentalClass_eq_neg_one_pow_mul_integralTopForm`:
`⟨[η], [C]_o⟩ = ∫_C η`. -/
theorem closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm [ChartedSpace W C]
    (hW : finrank ℝ W = 3 + 1) (o : Manifold.Orientation I C (Fin 4)) (η : closedForms I C 4) :
    closedFormHomologyPeriod η ((o.toHomologicalOrientation hW).intFundamentalClass hW) =
      integralTopForm o η.val := by
  refine (closedFormHomologyPeriod_intFundamentalClass_eq_neg_one_pow_mul_integralTopForm hW o
    η).trans ?_
  norm_num

/-- **Periods on a fundamental class are integrals up to sign.** Let `C` be a compact connected
boundaryless smooth manifold of dimension `n + 1` with an orientation `o`, and
`μ ∈ Hₙ₊₁(C; ℤ)` an integral fundamental class of `C`. Then there is a sign `s = ±1` such that for
every closed top form `η` on `C`, the period of `η` on `μ` is `s` times the integral of `η`
over `C`. -/
theorem exists_closedFormHomologyPeriod_eq_mul_integralTopForm (hW : finrank ℝ W = n + 1)
    (o : Manifold.Orientation I C (Fin (n + 1)))
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology (n + 1)}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ η : closedForms I C (n + 1),
        closedFormHomologyPeriod η μ = s * integralTopForm o η.val := by
  have := connectedSpace_sphere (E := EuclideanSpace ℝ (Fin (n + 1 + 1))) (n + 1)
  obtain ⟨σ, hσ⟩ := exists_integralTopForm_sphere_eq_one n
  obtain ⟨f, y, hf, hy, hd, hint⟩ := exists_contMDiff_sphere_integralTopForm_mpullback hW o
  obtain ⟨s, hs, hmap⟩ :=
    Manifold.Orientation.exists_singularHomologyMap_int_eq_degreeAtRegularValue_smul hW
      finrank_euclideanSpace_fin o (stdSphereOrientation (n + 1)) (f := ⟨f, hf.continuous⟩)
      (hf.of_le (by simp)) hy hμ (((stdSphereOrientation (n + 1)).toHomologicalOrientation
        finrank_euclideanSpace_fin).isFundamentalClass_intFundamentalClass
          finrank_euclideanSpace_fin)
  refine ⟨s * (-1) ^ ((n + 1) * (n + 2) / 2), ?_, fun η ↦ ?_⟩
  · rcases hs with rfl | rfl <;>
      rcases neg_one_pow_eq_or ℤ ((n + 1) * (n + 2) / 2) with h | h <;> simp [h]
  have key := closedFormHomologyPeriod_mul_integralTopForm_sphere o hf hd hmap σ (hint σ) η
  rw [closedFormHomologyPeriod_sphereIntFundamentalClass, hσ, mul_one, mul_one] at key
  rw [key]
  push_cast
  rfl

/-- **A closed top form has zero period on a fundamental class exactly when its integral
vanishes.** -/
theorem closedFormHomologyPeriod_eq_zero_iff_integralTopForm_eq_zero (hW : finrank ℝ W = n + 1)
    (o : Manifold.Orientation I C (Fin (n + 1)))
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology (n + 1)}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) (η : closedForms I C (n + 1)) :
    closedFormHomologyPeriod η μ = 0 ↔ integralTopForm o η.val = 0 := by
  obtain ⟨s, hs, h⟩ := exists_closedFormHomologyPeriod_eq_mul_integralTopForm hW o hμ
  rw [h η, mul_eq_zero, or_iff_right]
  rcases hs with rfl | rfl <;> norm_num

/-! ### Images of fundamental classes -/

variable {W' H' : Type*} {X : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [FiniteDimensional ℝ W']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ W' H'} [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- **The period of a closed form on the image of a fundamental class is the integral of its
pullback, up to sign.** For a smooth map `u : C → X` from a compact connected oriented boundaryless
manifold of dimension `n + 1` and an integral fundamental class `μ` of `C`, there is a sign
`s = ±1` such that for every closed `(n + 1)`-form `β` on `X`, the period of `β` on
`u_* μ ∈ Hₙ₊₁(X; ℤ)` is `s` times `∫_C u^* β`. -/
theorem exists_closedFormHomologyPeriod_singularHomologyMap_eq_mul_integralTopForm
    (hW : finrank ℝ W = n + 1) (o : Manifold.Orientation I C (Fin (n + 1)))
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology (n + 1)}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) {u : C → X}
    (hu : ContMDiff I J ∞ u) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ β : closedForms J X (n + 1),
      closedFormHomologyPeriod β
          (ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨u, hu.continuous⟩ μ) =
        s * integralTopForm o (mpullback I J u β.val.val) := by
  obtain ⟨s, hs, h⟩ := exists_closedFormHomologyPeriod_eq_mul_integralTopForm hW o hμ
  refine ⟨s, hs, fun β ↦ ?_⟩
  rw [← closedFormHomologyPeriod_mpullback hu, h, closedForms.coe_mpullback,
    SmoothForm.coe_mpullback]

/-- A closed `(n + 1)`-form `β` has zero period on the image `u_* μ` of a fundamental class of a
compact connected oriented manifold of dimension `n + 1` exactly when `∫_C u^* β = 0`. -/
theorem closedFormHomologyPeriod_singularHomologyMap_eq_zero_iff (hW : finrank ℝ W = n + 1)
    (o : Manifold.Orientation I C (Fin (n + 1)))
    {μ : ((singularChains ℤ).obj (TopCat.of C)).homology (n + 1)}
    (hμ : IsFundamentalClass (M := C) (N := ModuleCat.of ℤ ℤ) μ) {u : C → X}
    (hu : ContMDiff I J ∞ u) (β : closedForms J X (n + 1)) :
    closedFormHomologyPeriod β
        (ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨u, hu.continuous⟩ μ) = 0 ↔
      integralTopForm o (mpullback I J u β.val.val) = 0 := by
  rw [← closedFormHomologyPeriod_mpullback hu,
    closedFormHomologyPeriod_eq_zero_iff_integralTopForm_eq_zero hW o hμ, closedForms.coe_mpullback,
    SmoothForm.coe_mpullback]

/-- **Integration against the image of the fundamental class of an orientation.** For a smooth map
`u : C → X` from a compact connected boundaryless manifold of dimension `m = n + 1` with an
orientation `o`, and every closed `m`-form `β` on `X`, the period of `β` on the image `u_*[C]_o` of
the integral fundamental class of `o` is

`⟨[β], u_*[C]_o⟩ = (-1) ^ (m (m + 1) / 2) ∫_C u^* β`. -/
theorem closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass [ChartedSpace W C]
    (hW : finrank ℝ W = n + 1) (o : Manifold.Orientation I C (Fin (n + 1)))
    {u : C → X} (hu : ContMDiff I J ∞ u) (β : closedForms J X (n + 1)) :
    closedFormHomologyPeriod β
        (ContinuousMap.singularHomologyMap ℤ (n + 1) ⟨u, hu.continuous⟩
          ((o.toHomologicalOrientation hW).intFundamentalClass hW)) =
      (-1) ^ ((n + 1) * (n + 2) / 2) * integralTopForm o (mpullback I J u β.val.val) := by
  -- The class `[C]_o` lives in the homology of `singularHomologyFunctor`, which is by definition
  -- the homology of the singular chains where `closedFormHomologyPeriod_mpullback` is stated.
  refine (closedFormHomologyPeriod_mpullback hu β _).symm.trans
    ((closedFormHomologyPeriod_intFundamentalClass_eq_neg_one_pow_mul_integralTopForm hW o
      _).trans ?_)
  rw [closedForms.coe_mpullback, SmoothForm.coe_mpullback]

/-- **Periods on the image of the fundamental class of an oriented surface are minus integrals**,
the case of dimension two of
`TauCeti.closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass`:
`⟨[β], u_*[C]_o⟩ = -∫_C u^* β`. -/
theorem closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass_eq_neg_integralTopForm
    [ChartedSpace W C] (hW : finrank ℝ W = 1 + 1) (o : Manifold.Orientation I C (Fin 2))
    {u : C → X} (hu : ContMDiff I J ∞ u) (β : closedForms J X 2) :
    closedFormHomologyPeriod β (ContinuousMap.singularHomologyMap ℤ 2 ⟨u, hu.continuous⟩
        ((o.toHomologicalOrientation hW).intFundamentalClass hW)) =
      -integralTopForm o (mpullback I J u β.val.val) := by
  refine (closedFormHomologyPeriod_singularHomologyMap_intFundamentalClass hW o hu β).trans ?_
  norm_num

end Sphere

end TauCeti
