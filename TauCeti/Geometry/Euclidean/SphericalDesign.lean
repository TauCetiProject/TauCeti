/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.MvPolynomial.InnerProductSpace
public import TauCeti.Analysis.MvPolynomial.Sphere
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Spherical designs and the Delsarte–Goethals–Seidel bounds

Let `E` be a real inner product space of dimension `n`. A finite nonempty set `Y` on the sphere
of radius `r` is a spherical `t`-design (`TauCeti.IsSphericalDesign t Y r`) when every polynomial
function of degree at most `t` (`TauCeti.polynomialsOfDegreeLE E t`) has the same average over
`Y` as over the sphere.

When `n ≥ 1` (that is, `E` is nonzero), the restrictions to the unit sphere of the polynomial
functions of degree at most `t ≥ 1` form a space of dimension
`C(n + t - 1, t) + C(n + t - 2, t - 1)`: on the sphere, a polynomial of degree at most `t` agrees
with one whose homogeneous parts have degrees `t` and `t - 1` (multiply the others by powers of
`‖x‖²`), and such a sum vanishing on the sphere has both parts vanishing there (compare the
values at `x` and `-x`), hence zero. This dimension count gives two bounds:

* a spherical `2e`-design with `e ≥ 1` has at least `C(n + e - 1, e) + C(n + e - 2, e - 1)`
  points: a polynomial function `f` of degree at most `e` vanishing on the design has `f²` of
  degree at most `2e` with average `0` on the design, hence on the sphere, so `f = 0` on the
  sphere, and restriction to the design is injective;
* a set of unit vectors whose distinct members have at most `s` inner products has at most
  `multichoose n s + multichoose n (s - 1)` points, with truncated subtraction; this is
  `C(n + s - 1, s) + C(n + s - 2, s - 1)` for `s ≥ 1` and `2` for `s = 0`. For each `y` the
  function `x ↦ ∏ (⟪y, x⟫ - a)`, over the inner products `a ≠ 1`, has degree at most `s`, is
  nonzero at `y` and vanishes at the other points, so these functions are linearly independent on
  the sphere.

## Main definitions

* `TauCeti.IsSphericalDesign t Y r`: `Y` is a spherical `t`-design on the sphere of radius `r`.

## Main results

* `TauCeti.finrank_map_funLeft_polynomialsOfDegreeLE`: the dimension of the polynomial functions
  of degree at most `t ≥ 1` on the unit sphere of a nonzero space.
* `TauCeti.finrank_map_funLeft_polynomialsOfDegreeLE_le`: the upper bound
  `multichoose n t + multichoose n (t - 1)` with truncated subtraction, for every `t`; for `t = 0`
  it is the bound `2`.
* `TauCeti.IsSphericalDesign.mono`: a spherical `t`-design is a spherical `s`-design for `s ≤ t`.
* `TauCeti.multichoose_add_multichoose_le_card`: the Delsarte–Goethals–Seidel lower bound for
  spherical `2e`-designs.
* `TauCeti.card_le_multichoose_add_multichoose`: the absolute bound for few-distance sets on the
  unit sphere.

## References

* P. Delsarte, J. M. Goethals and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), 363–388, §4 (absolute bound) and §5 (lower bound for designs).
* P. Boyvalenkov, P. Dragnev, D. Hardin, E. Saff and M. Stoyanova, *Universal upper and lower
  bounds on energy of spherical designs*, arXiv:1509.07837, §2.2, (6), p. 4.
-/

public section

noncomputable section

open MvPolynomial Module Finset
open scoped InnerProductSpace

namespace TauCeti

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of a polynomial in the coordinates of an orthonormal basis, restricted to the
unit sphere. -/
private def sphereEvalₗ {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    MvPolynomial ι ℝ →ₗ[ℝ] (Metric.sphere (0 : E) 1 → ℝ) :=
  LinearMap.funLeft ℝ ℝ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ₗ
    LinearMap.funLeft ℝ ℝ b.repr ∘ₗ polynomialEvalₗ ι

private theorem sphereEvalₗ_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (p : MvPolynomial ι ℝ) (x : Metric.sphere (0 : E) 1) :
    sphereEvalₗ b p x = eval (fun i ↦ b.repr x i) p := by
  simp [sphereEvalₗ, LinearMap.funLeft_apply]

private theorem map_polynomialsOfDegreeLE_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (t : ℕ) :
    (polynomialsOfDegreeLE E t).map
        (LinearMap.funLeft ℝ ℝ ((↑) : Metric.sphere (0 : E) 1 → E)) =
      (restrictTotalDegree ι ℝ t).map (sphereEvalₗ b) := by
  rw [polynomialsOfDegreeLE_eq_map b, polynomialsDegLE_def, ← Submodule.map_comp,
    ← Submodule.map_comp, sphereEvalₗ, LinearMap.comp_assoc]

/-- Evaluating `sphereEval p` at `b.repr x` gives the basis-dependent restriction. -/
private theorem sphereEval_repr_eq_sphereEvalₗ {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (p : MvPolynomial ι ℝ) (x : Metric.sphere (0 : E) 1)
    (hx : b.repr x ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    sphereEval p ⟨b.repr x, hx⟩ = sphereEvalₗ b p x := by
  rw [sphereEvalₗ_apply, sphereEval_apply]
  rfl

/-- Evaluating `sphereEvalₗ b p` at `b.repr.symm u` gives `sphereEval p` at `u`. -/
private theorem sphereEvalₗ_repr_symm_eq_sphereEval {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (p : MvPolynomial ι ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (hu : b.repr.symm u ∈ Metric.sphere (0 : E) 1) :
    sphereEvalₗ b p ⟨b.repr.symm u, hu⟩ = sphereEval p u := by
  rw [sphereEvalₗ_apply, sphereEval_apply]
  simp

/-- On the unit sphere, a polynomial of total degree at most `t` agrees with a sum of
homogeneous polynomials of degrees `t` and `t - 1`. -/
private theorem map_restrictTotalDegree_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (t : ℕ) : (restrictTotalDegree ι ℝ t).map (sphereEvalₗ b) ≤
      (homogeneousSubmodule ι ℝ t ⊔ homogeneousSubmodule ι ℝ (t - 1)).map (sphereEvalₗ b) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ :=
    map_restrictTotalDegree_sphereEval_le (σ := ι) t (Submodule.mem_map_of_mem hp)
  refine ⟨q, hq, ?_⟩
  ext x
  have hx : b.repr x ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by simp using x.2
  rw [← sphereEval_repr_eq_sphereEvalₗ b q x hx, ← sphereEval_repr_eq_sphereEvalₗ b p x hx]
  exact congrArg (fun f : C(Metric.sphere (0 : EuclideanSpace ℝ ι) 1, ℝ) ↦ f ⟨b.repr x, hx⟩) hpq

/-- Restriction to the unit sphere is injective on the sums of homogeneous polynomials of
degrees `t` and `t - 1`. -/
private theorem eq_zero_of_sphereEvalₗ_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ E) {t : ℕ} {p : MvPolynomial ι ℝ}
    (hp : p ∈ homogeneousSubmodule ι ℝ t ⊔ homogeneousSubmodule ι ℝ (t - 1))
    (h : sphereEvalₗ b p = 0) : p = 0 := by
  refine eq_zero_of_mem_sup_homogeneousSubmodule_of_sphereEval_eq_zero hp
    (ContinuousMap.ext fun u ↦ ?_)
  have hu : b.repr.symm u ∈ Metric.sphere (0 : E) 1 := by simp using u.2
  rw [ContinuousMap.zero_apply, ← sphereEvalₗ_repr_symm_eq_sphereEval b p u hu, h]
  rfl


variable [FiniteDimensional ℝ E]

/-- The restrictions to the unit sphere of the polynomial functions of degree at most `t` on a
real inner product space of dimension `n` span a space of dimension at most
`multichoose n t + multichoose n (t - 1)`, with truncated subtraction. For `t ≥ 1` this is
`C(n + t - 1, t) + C(n + t - 2, t - 1)`; for `t = 0` it is the bound `2`. -/
theorem finrank_map_funLeft_polynomialsOfDegreeLE_le (t : ℕ) :
    finrank ℝ ((polynomialsOfDegreeLE E t).map
        (LinearMap.funLeft ℝ ℝ ((↑) : Metric.sphere (0 : E) 1 → E))) ≤
      (finrank ℝ E).multichoose t + (finrank ℝ E).multichoose (t - 1) := by
  set b := stdOrthonormalBasis ℝ E
  set H₁ := homogeneousSubmodule (Fin (finrank ℝ E)) ℝ t
  set H₂ := homogeneousSubmodule (Fin (finrank ℝ E)) ℝ (t - 1)
  rw [map_polynomialsOfDegreeLE_eq b]
  calc _ ≤ finrank ℝ ↥((H₁ ⊔ H₂).map (sphereEvalₗ b)) :=
        Submodule.finrank_mono (map_restrictTotalDegree_le b t)
    _ ≤ finrank ℝ ↥(H₁ ⊔ H₂) := Submodule.finrank_map_le _ _
    _ ≤ _ := (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by simp [H₁, H₂])

/-- **Dimension of polynomial functions on the sphere.** For `t ≥ 1`, the restrictions to the
unit sphere of the polynomial functions of degree at most `t` on a nonzero real inner product
space of dimension `n` span a space of dimension `C(n + t - 1, t) + C(n + t - 2, t - 1)`. -/
theorem finrank_map_funLeft_polynomialsOfDegreeLE [Nontrivial E] {t : ℕ} (ht : 1 ≤ t) :
    finrank ℝ ((polynomialsOfDegreeLE E t).map
        (LinearMap.funLeft ℝ ℝ ((↑) : Metric.sphere (0 : E) 1 → E))) =
      (finrank ℝ E).multichoose t + (finrank ℝ E).multichoose (t - 1) := by
  refine le_antisymm (finrank_map_funLeft_polynomialsOfDegreeLE_le t) ?_
  set b := stdOrthonormalBasis ℝ E
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, finrank_pos⟩⟩
  set H₁ := homogeneousSubmodule (Fin (finrank ℝ E)) ℝ t
  set H₂ := homogeneousSubmodule (Fin (finrank ℝ E)) ℝ (t - 1)
  have hinf : H₁ ⊓ H₂ = ⊥ := by
    refine eq_bot_iff.2 fun p ⟨h₁, h₂⟩ ↦ (Submodule.mem_bot ℝ).2 ?_
    by_contra hp
    have := IsHomogeneous.inj_right h₁ h₂ hp
    omega
  have hH : finrank ℝ ↥(H₁ ⊔ H₂) =
      (finrank ℝ E).multichoose t + (finrank ℝ E).multichoose (t - 1) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
    rw [hinf, finrank_bot, add_zero] at this
    simpa [H₁, H₂] using this
  have hinj : Function.Injective ((sphereEvalₗ b).domRestrict (H₁ ⊔ H₂)) :=
    (injective_iff_map_eq_zero _).2 fun p hp ↦ Subtype.ext
      (eq_zero_of_sphereEvalₗ_eq_zero b p.property (by simpa using hp))
  rw [map_polynomialsOfDegreeLE_eq b, ← hH, ← LinearMap.finrank_range_of_inj hinj,
    LinearMap.range_domRestrict]
  exact Submodule.finrank_mono (Submodule.map_mono
    (sup_le (homogeneousSubmodule_le_restrictTotalDegree _ ℝ le_rfl)
      (homogeneousSubmodule_le_restrictTotalDegree _ ℝ (by omega))))

/-- **The absolute bound for few-distance sets.** A set of unit vectors in a real inner
product space of dimension `n` whose distinct members have at most `s` inner products has at most
`multichoose n s + multichoose n (s - 1)` points, with truncated subtraction. For `s ≥ 1` this is
`C(n + s - 1, s) + C(n + s - 2, s - 1)`; for `s = 0` it is the bound `2`. -/
theorem card_le_multichoose_add_multichoose {s : ℕ} {Y : Finset E} (hY : ∀ y ∈ Y, ‖y‖ = 1)
    {A : Finset ℝ} (hA : #A ≤ s) (hYA : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ⟪x, y⟫_ℝ ∈ A) :
    #Y ≤ (finrank ℝ E).multichoose s + (finrank ℝ E).multichoose (s - 1) := by
  classical
  refine le_trans ?_ (finrank_map_funLeft_polynomialsOfDegreeLE_le s)
  set V := (polynomialsOfDegreeLE E s).map
    (LinearMap.funLeft ℝ ℝ ((↑) : Metric.sphere (0 : E) 1 → E))
  -- the annihilator polynomial of `y`: it vanishes at the other points of `Y`, not at `y`
  let F : Y → E → ℝ := fun y x ↦ ∏ a ∈ A.erase 1, (⟪(y : E), x⟫_ℝ - a)
  have hF (y : Y) : F y ∈ polynomialsOfDegreeLE E s := by
    have hlin : (fun x ↦ ⟪(y : E), x⟫_ℝ ^ 1) ∈ polynomialsOfDegreeLE E 1 :=
      inner_pow_mem_polynomialsOfDegreeLE le_rfl (y : E)
    refine polynomialsOfDegreeLE_mono ((Finset.card_erase_le (a := 1)).trans hA) ?_
    convert finset_prod_mem_polynomialsOfDegreeLE (d := fun _ ↦ 1) (A.erase 1) fun a _ ↦
      sub_mem hlin (const_mem_polynomialsOfDegreeLE 1 a) using 1
    · simp
    · ext x
      simp [F, Finset.prod_apply]
  let G : Y → V := fun y ↦ ⟨_, Submodule.mem_map_of_mem (hF y)⟩
  have hG : LinearIndependent ℝ G := by
    refine Fintype.linearIndependent_iff.2 fun c hc y₀ ↦ ?_
    have hy₀ : (y₀ : E) ∈ Metric.sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.2 (hY _ y₀.property)
    have h := congrFun (congrArg Subtype.val hc) ⟨y₀, hy₀⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      LinearMap.funLeft_apply, smul_eq_mul, Submodule.coe_zero,
      Pi.zero_apply, G] at h
    rw [Finset.sum_eq_single y₀ (fun y _ hy ↦ ?_) (by simp)] at h
    · refine (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.2 fun a ha ↦ ?_)
      rw [real_inner_self_eq_norm_sq, hY _ y₀.property, one_pow]
      exact sub_ne_zero.2 (Ne.symm (Finset.ne_of_mem_erase ha))
    · have hne : (y : E) ≠ y₀ := Subtype.coe_injective.ne hy
      have hin : ⟪(y : E), y₀⟫_ℝ ∈ A.erase 1 := Finset.mem_erase.2
        ⟨fun h1 ↦ hne ((inner_eq_one_iff_of_norm_eq_one (hY _ y.property)
          (hY _ y₀.property)).1 h1), hYA _ y.property _ y₀.property hne⟩
      simp only [F]
      rw [Finset.prod_eq_zero hin (sub_self _), mul_zero]
  simpa using hG.fintype_card_le_finrank

end Sphere

section Design

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A finite nonempty set on the sphere of radius `r` is a spherical `t`-design when every
polynomial function of degree `≤ t` has the same average over the set and over the sphere, the
latter for the normalized `toSphere` measure transported to radius `r`. -/
def IsSphericalDesign (t : ℕ) (X : Finset E) (r : ℝ) : Prop :=
  X.Nonempty ∧ (∀ x ∈ X, ‖x‖ = r) ∧
    ∀ f ∈ polynomialsOfDegreeLE E t,
      (∑ x ∈ X, f x) / #X =
        (∫ y, f (r • Subtype.val y) ∂((volume : Measure E).toSphere)) /
          ((volume : Measure E).toSphere).real Set.univ

/-- Unfolding `IsSphericalDesign`: nonempty, on the sphere of radius `r`, and with equal averages
over the set and over the sphere for every polynomial function of degree at most `t`. -/
theorem isSphericalDesign_iff {t : ℕ} {X : Finset E} {r : ℝ} :
    IsSphericalDesign t X r ↔ X.Nonempty ∧ (∀ x ∈ X, ‖x‖ = r) ∧
      ∀ f ∈ polynomialsOfDegreeLE E t,
        (∑ x ∈ X, f x) / #X =
          (∫ y, f (r • Subtype.val y) ∂((volume : Measure E).toSphere)) /
            ((volume : Measure E).toSphere).real Set.univ :=
  Iff.rfl

/-- A spherical `t`-design is a spherical `s`-design for every `s ≤ t`. -/
theorem IsSphericalDesign.mono {s t : ℕ} {X : Finset E} {r : ℝ} (h : s ≤ t)
    (hX : IsSphericalDesign t X r) : IsSphericalDesign s X r := by
  obtain ⟨hne, hnorm, havg⟩ := hX
  exact ⟨hne, hnorm, fun f hf ↦ havg f (polynomialsOfDegreeLE_mono h hf)⟩

/-- **The Delsarte–Goethals–Seidel lower bound.** For `e ≥ 1`, a spherical `2e`-design on the
unit sphere of a real inner product space of dimension `n` has at least
`C(n + e - 1, e) + C(n + e - 2, e - 1)` points. -/
theorem multichoose_add_multichoose_le_card {e : ℕ} (he : 1 ≤ e) {Y : Finset E}
    (hY : IsSphericalDesign (2 * e) Y 1) :
    (finrank ℝ E).multichoose e + (finrank ℝ E).multichoose (e - 1) ≤ #Y := by
  obtain ⟨⟨y₀, hy₀⟩, hnorm, hdes⟩ := hY
  have : Nontrivial E := nontrivial_of_ne y₀ 0 (by rintro rfl; simpa using hnorm 0 hy₀)
  set V := (polynomialsOfDegreeLE E e).map
    (LinearMap.funLeft ℝ ℝ ((↑) : Metric.sphere (0 : E) 1 → E))
  rw [← finrank_map_funLeft_polynomialsOfDegreeLE he]
  -- restriction from the sphere to `Y`
  let πY : (Metric.sphere (0 : E) 1 → ℝ) →ₗ[ℝ] (Y → ℝ) := LinearMap.funLeft ℝ ℝ
    fun y : Y ↦ (⟨y, mem_sphere_zero_iff_norm.2 (hnorm y y.property)⟩ : Metric.sphere (0 : E) 1)
  have hμ : ((volume : Measure E).toSphere).real Set.univ ≠ 0 := by
    have : NeZero (volume : Measure E).toSphere := ⟨Measure.toSphere_ne_zero _⟩
    exact measureReal_univ_ne_zero
  have hinj : Function.Injective (πY.domRestrict V) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨g, hg⟩ hg0 ↦ ?_
    obtain ⟨f, hf, rfl⟩ := hg
    have hfY (y : E) (hy : y ∈ Y) : f y = 0 := by
      simpa [πY, LinearMap.funLeft_apply] using congrFun hg0 ⟨y, hy⟩
    -- the design averages `f²`, of degree `≤ 2e`, to its sphere average
    have hsq := hdes (f * f) (two_mul e ▸ mul_mem_polynomialsOfDegreeLE hf hf)
    have hsum : ∑ x ∈ Y, (f * f) x = 0 := Finset.sum_eq_zero fun y hy ↦ by simp [hfY y hy]
    rw [hsum, zero_div, eq_comm, div_eq_zero_iff, or_iff_left hμ] at hsq
    have hcont : Continuous fun y : Metric.sphere (0 : E) 1 ↦ (f * f) ((1 : ℝ) • (y : E)) :=
      ((continuous_of_mem_polynomialsOfDegreeLE hf).mul
        (continuous_of_mem_polynomialsOfDegreeLE hf)).comp (by fun_prop)
    have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_self_nonneg _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hsq
    have heq := (hcont.ae_eq_iff_eq _ continuous_const).1 hae
    refine Subtype.ext (funext fun z ↦ ?_)
    simpa [LinearMap.funLeft_apply] using mul_self_eq_zero.1 (congrFun heq z)
  calc finrank ℝ V = finrank ℝ (LinearMap.range (πY.domRestrict V)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ finrank ℝ (Y → ℝ) := Submodule.finrank_le _
    _ = #Y := by simp

end Design

end TauCeti
