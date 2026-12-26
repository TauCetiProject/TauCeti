/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import TauCeti.Algebra.MvPolynomial.SignSets
public import TauCeti.Geometry.Euclidean.SpherePolynomial
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Normed.Module.Sphere
import TauCeti.RingTheory.MvPolynomial.BezoutPoints
import TauCeti.Topology.Algebra.MvPolynomial.SignSets

/-!
# Circles against the zero set of a polynomial

A circle of the Euclidean plane that is not contained in the zero set of a polynomial `f` in two
variables meets it in at most `2 * deg f` points. It is contained in the zero set exactly when its
equation divides `f`, and the zero set of a nonzero `f` contains at most `deg f / 2` circles. A
circle meets at most `max 1 (2 * ∑ j, deg (f j))` sign classes of a finite family of polynomials
`f j`. These are the counts for circles that correspond to those for lines in
`TauCeti.Geometry.PolynomialPartitioning.Lines`. In the polynomial partitioning method they control
the incidences of points with circles.

## Main results

* `MvPolynomial.encard_sphere_inter_zeroSet_le`: a circle not contained in the zero set of `f`
  meets it in at most `2 * deg f` points.
* `MvPolynomial.sphere_subset_zeroSet_iff`: a circle of positive radius lies in the zero set of `f`
  if and only if its equation divides `f`.
* `MvPolynomial.two_mul_card_spheres_le_totalDegree`: twice the number of circles in the zero set
  of `f ≠ 0` is at most `deg f`.
* `MvPolynomial.encard_setOf_sphere_inter_signClass_nonempty_le`: a circle meets at most
  `max 1 (2 * ∑ j, deg (f j))` sign classes.

## Implementation notes

A polynomial in two variables is evaluated at a point of `EuclideanSpace ℝ (Fin 2)` through the
coordinate function `WithLp.ofLp`. The first three results follow from the Bézout bound
`MvPolynomial.encard_zeroSet_inter_zeroSet_le`, since the equation of a circle is an irreducible
polynomial of degree `2`. For the last one we parametrize the circle by the angle, starting at a
point at which a member of the family vanishes: with `k ≥ 1` such points on the circle, the rest of
it consists of `k` open arcs.

## References

* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517, §2 and §4, for algebraic curves of bounded degree in the place of circles.
-/

public section

open Module Set Metric
open scoped Finset Real

namespace MvPolynomial

private theorem one_lt_rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  simp [← finrank_eq_rank]

/-- The zero set of the equation of a circle of positive radius is infinite. -/
private theorem infinite_zeroSet_spherePolynomial (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) : (zeroSet (spherePolynomial c.ofLp r)).Infinite := by
  refine fun h => infinite_sphere one_lt_rank c hr ?_
  rw [← preimage_zeroSet_spherePolynomial c hr.le]
  exact h.preimage (WithLp.ofLp_injective 2).injOn

/-- The points of a circle on the zero set of `f` are the common zeros of its equation and `f`. -/
private theorem subset_preimage_zeroSet_iff (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (f : MvPolynomial (Fin 2) ℝ) :
    sphere c r ⊆ WithLp.ofLp ⁻¹' zeroSet f ↔ zeroSet (spherePolynomial c.ofLp r) ⊆ zeroSet f := by
  rw [← preimage_zeroSet_spherePolynomial c hr,
    preimage_subset_preimage_iff (by simp [(WithLp.ofLp_surjective 2).range_eq])]

/-- A circle that is not contained in the zero set of a polynomial `f` in two variables meets it in
at most `2 * deg f` points. The radius is arbitrary: a circle of radius `0` is a point. -/
theorem encard_sphere_inter_zeroSet_le {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {f : MvPolynomial (Fin 2) ℝ} (hf : ¬ sphere c r ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    (sphere c r ∩ WithLp.ofLp ⁻¹' zeroSet f).encard ≤ (2 * f.totalDegree : ℕ) := by
  have hr : 0 ≤ r := by
    by_contra! hr
    exact hf (by simp [sphere_eq_empty_of_neg hr])
  have hprime : IsRelPrime (spherePolynomial c.ofLp r) f :=
    (irreducible_spherePolynomial c.ofLp r).isRelPrime_iff_not_dvd.2 fun h =>
      hf ((subset_preimage_zeroSet_iff c hr f).2 (zeroSet_subset_of_dvd h))
  rw [← preimage_zeroSet_spherePolynomial c hr, ← preimage_inter,
    encard_preimage_of_bijective (WithLp.ofLp_bijective 2)]
  simpa using encard_zeroSet_inter_zeroSet_le hprime

/-- A circle of positive radius lies in the zero set of a polynomial `f` in two variables if and
only if its equation divides `f`. -/
theorem sphere_subset_zeroSet_iff (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    {f : MvPolynomial (Fin 2) ℝ} :
    sphere c r ⊆ WithLp.ofLp ⁻¹' zeroSet f ↔ spherePolynomial c.ofLp r ∣ f :=
  (subset_preimage_zeroSet_iff c hr.le f).trans
    ((irreducible_spherePolynomial c.ofLp r).dvd_iff_zeroSet_subset
      (infinite_zeroSet_spherePolynomial c hr)).symm

/-- At most `deg f / 2` circles of positive radius lie in the zero set of a nonzero polynomial `f`
in two variables. -/
theorem two_mul_card_spheres_le_totalDegree {f : MvPolynomial (Fin 2) ℝ} (hf : f ≠ 0)
    {S : Finset (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))}
    (hS : ∀ s ∈ S, 0 < s.radius)
    (hSf : ∀ s ∈ S, (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ WithLp.ofLp ⁻¹' zeroSet f) :
    2 * #S ≤ f.totalDegree := by
  have key := sum_totalDegree_le_of_zeroSet_subset (s := S)
    (P := fun s => spherePolynomial s.center.ofLp s.radius) hf
    (fun s _ => irreducible_spherePolynomial _ _)
    (fun s hs => infinite_zeroSet_spherePolynomial _ (hS s hs)) (fun s hs t ht h => ?_)
    fun s hs => (subset_preimage_zeroSet_iff _ (hS s hs).le f).1 (hSf s hs)
  · simpa [mul_comm] using key
  · have h' := congrArg (WithLp.ofLp (p := 2) ⁻¹' ·) h
    simp only [preimage_zeroSet_spherePolynomial _ (hS s hs).le,
      preimage_zeroSet_spherePolynomial _ (hS t ht).le] at h'
    obtain ⟨hc, hr⟩ := (sphere_eq_sphere_iff (hS s hs)).1 h'
    exact EuclideanGeometry.Sphere.ext hc hr

section SignClass

variable {ι : Type*}

/-- A circle on which no member of a family of polynomials vanishes meets at most one sign class. -/
private theorem encard_setOf_sphere_inter_signClass_nonempty_le_one
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {f : ι → MvPolynomial (Fin 2) ℝ}
    (h : ∀ x ∈ sphere c r, ∀ j, eval x.ofLp (f j) ≠ 0) :
    {ε | (sphere c r ∩ WithLp.ofLp ⁻¹' signClass f ε).Nonempty}.encard ≤ 1 := by
  obtain ⟨δ, hδ⟩ := ((isPreconnected_sphere one_lt_rank c r).image WithLp.ofLp
    (PiLp.continuous_ofLp 2 _).continuousOn).exists_subset_signClass f fun j =>
      Set.disjoint_left.2 <| by
        rintro _ ⟨x, hx, rfl⟩ h0
        exact h x hx j (mem_zeroSet.1 h0)
  have h1 (ε) (hε : (sphere c r ∩ WithLp.ofLp ⁻¹' signClass f ε).Nonempty) : ε = δ := by
    obtain ⟨x, hx, hxε⟩ := hε
    exact (pairwise_disjoint_signClass f).eq
      (not_disjoint_iff.2 ⟨x.ofLp, hxε, hδ (mem_image_of_mem _ hx)⟩)
  exact encard_le_one_iff.2 fun ε ε' hε hε' => (h1 ε hε).trans (h1 ε' hε').symm

/-- A circle with a finite number `k ≥ 1` of points at which some member of a family of polynomials
vanishes meets at most `k` sign classes, one for each arc between two successive such points. -/
private theorem encard_setOf_sphere_inter_signClass_nonempty_le_encard
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) {f : ι → MvPolynomial (Fin 2) ℝ}
    (hne : (sphere c r ∩ ⋃ j, WithLp.ofLp ⁻¹' zeroSet (f j)).Nonempty)
    (hfin : (sphere c r ∩ ⋃ j, WithLp.ofLp ⁻¹' zeroSet (f j)).Finite) :
    {ε | (sphere c r ∩ WithLp.ofLp ⁻¹' signClass f ε).Nonempty}.encard ≤
      (sphere c r ∩ ⋃ j, WithLp.ofLp ⁻¹' zeroSet (f j)).encard := by
  classical
  set W := sphere c r ∩ ⋃ j, WithLp.ofLp ⁻¹' zeroSet (f j)
  -- Parametrize the circle by the angle.
  let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => e (circleMap (e.symm c) r θ)
  have hγ : Continuous γ := e.continuous.comp (continuous_circleMap _ _)
  have hmem (θ : ℝ) : γ θ ∈ sphere c r := by
    have := circleMap_mem_sphere (e.symm c) hr.le θ
    rwa [mem_sphere, ← e.dist_map, e.apply_symm_apply] at this
  have hsurj {x} (hx : x ∈ sphere c r) : ∃ θ, γ θ = x := by
    have hx' : e.symm x ∈ sphere (e.symm c) |r| := by
      rwa [abs_of_pos hr, mem_sphere, e.symm.dist_map]
    obtain ⟨θ, hθ⟩ := (range_circleMap (e.symm c) r).ge hx'
    exact ⟨θ, by simp [γ, hθ]⟩
  have hper : Function.Periodic γ (2 * π) := fun θ => congrArg e (periodic_circleMap _ _ θ)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨θ₀, rfl⟩ := hsurj hx₀.1
  -- The angles in one period, ending at a point of `W`, that belong to points of `W`.
  let Z₀ : Set ℝ := Ioc θ₀ (θ₀ + 2 * π) ∩ γ ⁻¹' W
  have hinj : InjOn γ Z₀ := fun θ hθ θ' hθ' h =>
    eq_of_circleMap_eq hr.ne' (abs_lt.2 ⟨by linarith [hθ.1.1, hθ'.1.2], by
      linarith [hθ.1.2, hθ'.1.1]⟩) (e.injective h)
  have hZ₀ : Z₀.Finite := Finite.of_injOn (f := γ) (fun θ hθ => hθ.2) hinj hfin
  have hend : θ₀ + 2 * π ∈ hZ₀.toFinset := by
    rw [hZ₀.mem_toFinset]
    exact ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, by simpa only [mem_preimage, hper θ₀] using hx₀⟩
  have key := encard_setOf_exists_mem_signClass_le (I := Ioo θ₀ (θ₀ + 2 * π)) ordConnected_Ioo
    (γ := fun θ => (γ θ).ofLp) ((PiLp.continuous_ofLp 2 _).comp hγ).continuousOn f
    (hZ₀.toFinset.erase (θ₀ + 2 * π)) fun θ hθ j h0 =>
      Finset.mem_erase.2 ⟨hθ.2.ne, hZ₀.mem_toFinset.2
        ⟨Ioo_subset_Ioc_self hθ, hmem θ, mem_iUnion.2 ⟨j, mem_zeroSet.2 h0⟩⟩⟩
  rw [Finset.card_erase_add_one hend, ← encard_coe_eq_coe_finsetCard, hZ₀.coe_toFinset] at key
  refine (encard_le_encard ?_).trans
    (key.trans (encard_le_encard_of_injOn (f := γ) (fun θ hθ => hθ.2) hinj))
  -- Every point of the circle off `W` has an angle inside the period.
  rintro ε ⟨x, hx, hxε⟩
  obtain ⟨θ, rfl⟩ := hsurj hx
  obtain ⟨θ', hθ', hθθ'⟩ := hper.exists_mem_Ioc (by positivity) θ θ₀
  rw [hθθ'] at hxε
  refine ⟨θ', ⟨hθ'.1, hθ'.2.lt_of_ne ?_⟩, hxε⟩
  rintro rfl
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx₀.2
  rw [hper θ₀] at hxε
  exact Set.disjoint_left.1 (disjoint_signClass_zeroSet f ε j) hxε hj

/-- A circle meets at most `max 1 (2 * ∑ j, deg (f j))` sign classes of a finite family `f` of
polynomials in two variables. A circle that is contained in the zero set of a member of the family
meets no sign class, and a circle that misses all the zero sets meets one. -/
theorem encard_setOf_sphere_inter_signClass_nonempty_le [Fintype ι]
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (f : ι → MvPolynomial (Fin 2) ℝ) :
    {ε | (sphere c r ∩ WithLp.ofLp ⁻¹' signClass f ε).Nonempty}.encard ≤
      (max 1 (2 * ∑ j, (f j).totalDegree) : ℕ) := by
  by_cases h0 : ∀ x ∈ sphere c r, ∀ j, eval x.ofLp (f j) ≠ 0
  · exact (encard_setOf_sphere_inter_signClass_nonempty_le_one h0).trans (by simp)
  push Not at h0
  obtain ⟨x₀, hx₀, j₀, hj₀⟩ := h0
  by_cases hsub : ∃ j, sphere c r ⊆ WithLp.ofLp ⁻¹' zeroSet (f j)
  · obtain ⟨j, hj⟩ := hsub
    suffices h : {ε | (sphere c r ∩ WithLp.ofLp ⁻¹' signClass f ε).Nonempty} = ∅ by simp [h]
    exact eq_empty_of_forall_notMem fun ε ⟨x, hx, hxε⟩ =>
      Set.disjoint_left.1 (disjoint_signClass_zeroSet f ε j) hxε (hj hx)
  push Not at hsub
  have hr : 0 < r := by
    refine lt_of_le_of_ne (dist_nonneg.trans_eq (mem_sphere.1 hx₀)) ?_
    rintro rfl
    refine hsub j₀ fun x hx => ?_
    rw [sphere_zero, mem_singleton_iff] at hx hx₀
    rw [hx, ← hx₀]
    exact mem_zeroSet.2 hj₀
  have hW : (sphere c r ∩ ⋃ j, WithLp.ofLp ⁻¹' zeroSet (f j)).encard ≤
      (2 * ∑ j, (f j).totalDegree : ℕ) := by
    rw [inter_iUnion, Finset.mul_sum, Nat.cast_sum]
    refine le_trans ?_ (Finset.sum_le_sum fun j _ =>
      encard_sphere_inter_zeroSet_le (hsub j))
    simpa using Finset.set_encard_biUnion_le Finset.univ
      fun j => sphere c r ∩ WithLp.ofLp ⁻¹' zeroSet (f j)
  exact (encard_setOf_sphere_inter_signClass_nonempty_le_encard hr
    ⟨x₀, hx₀, mem_iUnion.2 ⟨j₀, mem_zeroSet.2 hj₀⟩⟩ (finite_of_encard_le_coe hW)).trans
      (hW.trans (Nat.cast_le.2 (le_max_right _ _)))

end SignClass

end MvPolynomial
