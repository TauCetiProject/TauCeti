/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.LineBundle
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyConnected
import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.LineBundle.PointSubtraction
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Nonspecial twists by a finite set of rational points

Let `X` be a smooth proper geometrically connected curve of genus `g` over a field `k`, with `n`
distinct rational points, where `0 < n` and `2 g ≤ n`. Every line bundle on `X` has a twist by a
combination of these points with exactly one independent global section and vanishing first
cohomology (`LineBundleClass.exists_mem_closure_nonspecial`). The field `k` is arbitrary.
If `k` is separably closed, `X` has infinitely many rational points, so `X` has a line bundle with
one independent global section and vanishing first cohomology
(`InvertibleSheaf.exists_nonspecial_finrank_cohomology_zero_eq_one`).

A multiple of one of the points brings the degree to `2 g - 1`, or to `0` if `g = 0`. In this degree
the first cohomology vanishes. As long as there are two independent sections, the degree is at least
`g + 1`, and a nonzero section vanishes at no more than `deg ≤ 2 g - 1 < n` of the points. So one of
the points is not a zero, and subtracting it removes one independent section and creates no first
cohomology.

The point-subtraction induction and
`InvertibleSheaf.exists_nonspecial_finrank_cohomology_zero_eq_one` are adapted from the Jacobian
Challenge of A. Delaval, J. Xu and S. Xu. Choosing the point by counting zeros among finitely many
given points is new here.

## References

* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
* A. Delaval, J. Xu and S. Xu, [Jacobian Challenge][JacobianChallenge].

[JacobianChallenge]: https://github.com/frenzymath/Jacobian-Challenge
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  {ι : Type*} {p : ι → (Spec (.of k) ⟶ X)} (hp : ∀ i, p i ≫ X ↘ Spec (.of k) = 𝟙 _)

/-- The class of `𝒪(pᵢ)`, for the `i`-th rational point `pᵢ`. -/
private abbrev pointClass (i : ι) : LineBundleClass X :=
  mk (sectionDivisorLineBundle (hp i) 1)

omit [GeometricallyConnected (X ↘ Spec (.of k))] in
private theorem pointClass_inv (i : ι) : (pointClass k hp i)⁻¹ =
    mk (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (p i)
      (hp i)).isEffectiveCartier.toInvertibleSheaf := by
  rw [pointClass, mk_sectionDivisorLineBundle_eq_inv_pow, pow_one, inv_inv]

private theorem eulerDegree_pointClass (i : ι) : eulerDegree k (pointClass k hp i) = 1 := by
  have := (p i).isClosedImmersion_of_comp_eq_id (hp i)
  have := Scheme.Hom.isIso_ker_subschemeι_comp (p i) (hp i)
  rw [← inv_inv (pointClass k hp i), pointClass_inv]
  open Scheme.IdealSheafData.IsEffectiveCartier in
  exact eulerDegree_inv_mk_toInvertibleSheaf_eq_one_of_isIso k (p i).ker _

/-- If a line bundle has vanishing first cohomology, at least two independent sections, and degree
less than the number of points, subtracting one of the points removes one independent section and
creates no first cohomology. -/
private theorem exists_mul_pointClass (hinj : Function.Injective fun i ↦ p i default)
    (L : InvertibleSheaf X) (h₁ : Subsingleton (Cohomology L.obj 1)) {m : ℕ}
    (h₀ : finrank k (Cohomology L.obj 0) = m + 1) (hdeg : m + X.genus k < Nat.card ι) :
    ∃ (i : ι) (N : InvertibleSheaf X), mk N = mk L * (pointClass k hp i)⁻¹ ∧
      finrank k (Cohomology N.obj 0) = m ∧ Subsingleton (Cohomology N.obj 1) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_ne_zero_of_finrank_cohomology_zero_pos k L.obj
    (h₀ ▸ m.succ_pos)
  obtain ⟨i, hi⟩ := L.exists_notMem_support_zeroIdealSheaf_of_eulerDegree_lt k hinj hs (by
    rw [L.eulerDegree_eq_of_subsingleton k, h₀]
    push_cast
    omega)
  rw [← L.imageIdealSheaf_sectionFunctional] at hi
  have : FiniteDimensional k (Cohomology L.obj 0) :=
    Module.finite_of_finrank_pos (h₀ ▸ m.succ_pos)
  obtain ⟨hdrop, hvan⟩ := finrank_cohomology_zero_tensor_ker_add_one_and_subsingleton
    k L (p i) (hp i) (L.sectionFunctional s) hi h₁
  have hI := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (p i)
    (hp i)).isEffectiveCartier
  obtain ⟨N, hN⟩ := mk_surjective (mk L * mk hI.toInvertibleSheaf)
  obtain ⟨e₀⟩ := mk_eq_mul_iff.mp hN
  let e : N.obj ≅ L.obj ⊗ (p i).ker.sheaf :=
    e₀.symm ≪≫ whiskerLeftIso L.obj (eqToIso hI.toInvertibleSheaf_obj)
  refine ⟨i, N, by rw [hN, pointClass_inv], ?_, ?_⟩
  · rw [finrank_cohomology_congr k e 0]
    omega
  · exact (cohomologyBaseLinearEquivOfIso k e 1).toEquiv.subsingleton_congr.mpr hvan

/-- A line bundle with vanishing first cohomology, some global section, and few sections compared
with the number of points has a twist by the points with one independent section. -/
private theorem exists_mem_closure_of_subsingleton
    (hinj : Function.Injective fun i ↦ p i default) (m : ℕ) :
    ∀ L : InvertibleSheaf X, Subsingleton (Cohomology L.obj 1) →
      finrank k (Cohomology L.obj 0) = m + 1 → (m = 0 ∨ m + X.genus k < Nat.card ι) →
      ∃ c ∈ Subgroup.closure (Set.range (pointClass k hp)), ∃ N : InvertibleSheaf X,
        mk N = mk L * c ∧ finrank k (Cohomology N.obj 0) = 1 ∧
          Subsingleton (Cohomology N.obj 1) := by
  induction m with
  | zero => exact fun L h₁ h₀ _ ↦ ⟨1, one_mem _, L, (mul_one _).symm, h₀, h₁⟩
  | succ m ih =>
    intro L h₁ h₀ hm
    obtain ⟨i, N, hN, hN₀, hN₁⟩ := exists_mul_pointClass k hp hinj L h₁ h₀ (by omega)
    obtain ⟨c, hc, N', hN', h⟩ := ih N hN₁ hN₀ (.inr (by omega))
    refine ⟨(pointClass k hp i)⁻¹ * c,
      mul_mem (inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)) hc, N', ?_, h⟩
    rw [hN', hN, mul_assoc]

/-- **Nonspecial twists by rational points.** Let `X` be a smooth proper geometrically connected
curve of genus `g` over a field, with a nonempty finite family of at least `2 g` distinct rational
points `pᵢ`. Every line-bundle class on `X` has a product with a combination of the classes of the
line bundles `𝒪(pᵢ)` which is the class of a line bundle with one independent global section and
vanishing first cohomology. -/
theorem exists_mem_closure_nonspecial [Nonempty ι] (hinj : Function.Injective fun i ↦ p i default)
    (hcard : 2 * X.genus k ≤ Nat.card ι) (a : LineBundleClass X) :
    ∃ c ∈ Subgroup.closure (Set.range fun i ↦ mk (sectionDivisorLineBundle (hp i) 1)),
      ∃ N : InvertibleSheaf X, mk N = a * c ∧ finrank k (Cohomology N.obj 0) = 1 ∧
        Subsingleton (Cohomology N.obj 1) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have i₀ : ι := Classical.arbitrary ι
  -- Bring the degree to `2 g - 1`, or to `0` if `g = 0`.
  let e : ℕ := 2 * X.genus k - 1
  let c₀ := pointClass k hp i₀ ^ (e - eulerDegree k a)
  obtain ⟨L, hL⟩ := mk_surjective (a * c₀)
  have hdeg : L.eulerDegree k = e := by
    rw [← eulerDegree_mk, hL, eulerDegree_mul_of_smooth, eulerDegree_zpow_of_isIntegral,
      eulerDegree_pointClass]
    ring
  have hlarge : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      L.eulerDegree k := by
    rw [hdeg, ← Scheme.genus_def]
    omega
  open InvertibleSheaf in
  have h₁ := subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree L hlarge
  have hRR := L.eulerDegree_eq_of_subsingleton k
  rw [hdeg] at hRR
  obtain ⟨c, hc, N, hN, h⟩ := exists_mem_closure_of_subsingleton k hp hinj (e - X.genus k) L h₁
    (by omega) (by omega)
  have hi₀ : pointClass k hp i₀ ∈ Subgroup.closure (Set.range (pointClass k hp)) :=
    Subgroup.subset_closure ⟨i₀, rfl⟩
  refine ⟨c₀ * c, mul_mem (zpow_mem hi₀ _) hc, N, ?_, h⟩
  rw [hN, hL, mul_assoc]

end

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]

/-- A smooth proper geometrically connected curve over a separably closed field has a line
bundle with one independent global section and vanishing first cohomology. -/
theorem exists_nonspecial_finrank_cohomology_zero_eq_one :
    ∃ L : InvertibleSheaf X,
      finrank k (Cohomology L.obj 0) = 1 ∧ Subsingleton (Cohomology L.obj 1) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 1)
  obtain ⟨p, hp, hinj⟩ := (X ↘ Spec (.of k)).exists_injective_rationalSections
    (hdim ▸ by norm_num) (2 * X.genus k + 1)
  obtain ⟨-, -, L, -, h⟩ := LineBundleClass.exists_mem_closure_nonspecial k hp hinj (by simp) 1
  exact ⟨L, h⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
