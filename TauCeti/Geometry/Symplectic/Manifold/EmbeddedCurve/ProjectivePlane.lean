/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.ProjectiveLine
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Orientation
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic

/-!
# Embedded curves of `CP²` in the class of a line

Taubes's count `Gr_J(A)` of embedded pseudoholomorphic curves of a closed symplectic four-manifold
sums, over the configurations of disjoint embedded curves in the class `A` passing through
`d(A) / 2` generic points (`TauCeti.pointConfigurations`), the products of the weights of their
components (`TauCeti.pointConfigurationCount`). On `CP²` with its complex structure, the class `L`
of a line has `d(L) = L · L - κ · L = 1 + 3 = 4`, and the configurations through two distinct
points `p` and `q` are the line through `p` and `q`, with multiplicity one
(`TauCeti.ComplexProjectiveSpace.pointConfigurations_homologyClass_lineCurve`). This file
describes the configurations in the class `L` without points, and evaluates the weighted count.

* **The class of a line generates `H₂(CP²; ℤ)`.** The group `H₂(CP²; ℤ)` is cyclic
  (`TauCeti.ComplexProjectiveSpace.singularHomologyIso`), and the line class `L`
  (`TauCeti.ComplexProjectiveSpace.lineHomologyClass`) has self-intersection `±1`
  (`TauCeti.ComplexProjectiveSpace.`
  `intersectionForm_homologyClass_lineCurve_self_eq_one_or_eq_neg_one`), so it generates it, and
  every class is a multiple of `L`
  (`TauCeti.ComplexProjectiveSpace.exists_eq_zsmul_lineHomologyClass`).
  The Fubini–Study form tames the complex structure, so the classes of embedded curves have
  positive area, and the class of every embedded curve is a positive multiple `d • L`
  (`TauCeti.ComplexProjectiveSpace.exists_pos_embeddedCurveClass_eq_nsmul`).
* **Configurations in the class of a line.** Hence a configuration in the class `L` is a single
  embedded curve of class `L`, with multiplicity one
  (`TauCeti.ComplexProjectiveSpace.mem_embeddedCurveConfigurations_lineHomologyClass_iff`).
* **The weighted count.** The weighted count through points of a line, two of them distinct, is
  the weight of the line, whatever the weights
  (`TauCeti.ComplexProjectiveSpace.pointConfigurationCount_homologyClass_lineCurve`,
  `TauCeti.ComplexProjectiveSpace.exists_pointConfigurationCount_lineHomologyClass_eq`).

This file does not define Taubes's count itself. Taubes weights an ordinary curve by its incidence
sign through the points, and for a line of `CP²` through two distinct points that sign is `1`
(`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one`). So once the weight of
the line is its incidence sign, the weighted count above is `1`, not divided by the `2!` orderings
of the points.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Example 1.3.4 (the lines of projective space).
-/

public section

noncomputable section

open Function Set Module TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

/-- The complex structure of `CP²`. -/
local notation "J₂" => ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)

variable {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ}

/-- **The line class generates `H₂(CP²; ℤ)`.** Every class of `H₂(CP²; ℤ)` is an integral
multiple of the line class: the group is cyclic, and the line class has self-intersection `±1`, so
it is a generator. -/
theorem exists_eq_zsmul_lineHomologyClass (x : secondHomology (ComplexProjectiveSpace 2)) :
    ∃ k : ℤ, x = k • lineHomologyClass 1 := by
  obtain ⟨o⟩ := nonempty_homologicalOrientation 2
  have hE : finrank ℝ (Fin 2 → ℂ) = 4 := by
    rw [finrank_real_of_complex, Module.finrank_fin_fun]
  let e : secondHomology (ComplexProjectiveSpace 2) ≃ₗ[ℤ] ℤ :=
    (singularHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := 2) (i := 1)
      (by norm_num)).toLinearEquiv.trans ULift.moduleEquiv
  -- Every class is a multiple of the generator `e⁻¹ 1`.
  have hgen (y : secondHomology (ComplexProjectiveSpace 2)) : y = e y • e.symm 1 :=
    e.injective <| by
      rw [map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, Int.cast_id, mul_one]
  obtain ⟨k, hL⟩ : ∃ k : ℤ, lineHomologyClass 1 = k • e.symm 1 := ⟨_, hgen _⟩
  -- The self-intersection `k² (g · g)` of the line class is a unit, so `k = ±1`.
  have hunit : IsUnit (k * (k * o.intersectionForm hE rfl (e.symm 1) (e.symm 1))) := by
    obtain ⟨A, hA, -⟩ := exists_eq_map_coordinateLine (n := 1)
    have h := intersectionForm_homologyClass_lineCurve_self_eq_one_or_eq_neg_one o hE hA
    rw [homologyClass_lineCurve_eq_lineHomologyClass] at h
    simp only [hL, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id] at h
    rcases h with h | h <;> rw [h] <;> simp
  have hk : k * k = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left hunit) with h | h <;> rw [h] <;> norm_num
  refine ⟨e x * k, ?_⟩
  conv_lhs => rw [hgen x]
  rw [hL, smul_smul, mul_assoc, hk, mul_one]

/-- An additive area on `H₂(CP²; ℤ)` positive on the classes of all embedded curves, and so on
the line class. -/
private theorem exists_area :
    ∃ area : secondHomology (ComplexProjectiveSpace 2) →+ ℝ,
      (∀ S : Set (ComplexProjectiveSpace 2), IsEmbeddedPseudoholomorphicImage J₂ S →
        0 < area (embeddedCurveClass J₂ S)) ∧ 0 < area (lineHomologyClass 1) := by
  obtain ⟨area, -, h⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass
    (σ := fubiniStudyClosedForm 2)
    (by rw [coe_fubiniStudyClosedForm]; exact compatible_fubiniStudyForm.tames)
  obtain ⟨A, hA, -⟩ := exists_eq_map_coordinateLine (n := 1)
  refine ⟨area, h, ?_⟩
  have hL := h _ (isEmbeddedPseudoholomorphicImage_range_line hA)
  rwa [embeddedCurveClass_range_line hA hA, homologyClass_lineCurve_eq_lineHomologyClass] at hL

/-- **Embedded curves of `CP²` have positive degree.** The class of every embedded
pseudoholomorphic image of `CP²` is a positive multiple `d • L` of the line class. -/
theorem exists_pos_embeddedCurveClass_eq_nsmul {S : Set (ComplexProjectiveSpace 2)}
    (hS : IsEmbeddedPseudoholomorphicImage J₂ S) :
    ∃ d : ℕ, 0 < d ∧ embeddedCurveClass J₂ S = d • lineHomologyClass 1 := by
  obtain ⟨area, harea, hL⟩ := exists_area
  obtain ⟨k, hk⟩ := exists_eq_zsmul_lineHomologyClass (embeddedCurveClass J₂ S)
  have hS' := harea S hS
  rw [hk, map_zsmul, zsmul_eq_mul] at hS'
  have hk0 : 0 < k := by exact_mod_cast pos_of_mul_pos_left hS' hL.le
  refine ⟨k.toNat, by omega, ?_⟩
  rw [hk, ← natCast_zsmul, Int.toNat_of_nonneg hk0.le]

/-- A natural multiple `m • L` of the line class equals `L` only for `m = 1`. -/
private theorem eq_one_of_nsmul_lineHomologyClass {m : ℕ}
    (h : m • lineHomologyClass 1 = lineHomologyClass 1) : m = 1 := by
  obtain ⟨area, -, hL⟩ := exists_area
  have h' := congrArg area h
  rw [map_nsmul, nsmul_eq_mul] at h'
  exact_mod_cast (mul_eq_right₀ hL.ne').1 h'

/-- **The configurations of `CP²` in the line class.** A configuration of embedded
pseudoholomorphic curves of `CP²` in the line class is a single embedded image in that class,
with multiplicity one. -/
theorem mem_embeddedCurveConfigurations_lineHomologyClass_iff
    {l : Set (ComplexProjectiveSpace 2) →₀ ℕ} :
    l ∈ embeddedCurveConfigurations J₂ (lineHomologyClass 1) ↔
      ∃ S, IsEmbeddedPseudoholomorphicImage J₂ S ∧
        embeddedCurveClass J₂ S = lineHomologyClass 1 ∧ l = Finsupp.single S 1 := by
  refine ⟨fun hl ↦ ?_, ?_⟩
  · rw [mem_embeddedCurveConfigurations] at hl
    obtain ⟨himg, -, hsum⟩ := hl
    -- Each component is a positive multiple `d S • L` of the line class `L`.
    have hex (S : Set (ComplexProjectiveSpace 2)) : ∃ d : ℕ, S ∈ l.support →
        0 < d ∧ embeddedCurveClass J₂ S = d • lineHomologyClass 1 := by
      by_cases hS : S ∈ l.support
      · obtain ⟨d, hd⟩ := exists_pos_embeddedCurveClass_eq_nsmul (himg S hS)
        exact ⟨d, fun _ ↦ hd⟩
      · exact ⟨0, fun h ↦ absurd h hS⟩
    choose d hd using hex
    have hm : (∑ S ∈ l.support, l S * d S) • lineHomologyClass 1 = lineHomologyClass 1 := by
      conv_rhs => rw [← hsum]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun S hS ↦ by rw [(hd S hS).2, mul_smul]
    have hone := eq_one_of_nsmul_lineHomologyClass hm
    -- A sum of positive integers over the support is `1`, so the support is a singleton.
    have hcard : l.support.card ≤ 1 := by
      have := Finset.card_nsmul_le_sum l.support (fun S ↦ l S * d S) (1 : ℕ)
        fun S hS ↦ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Finsupp.mem_support_iff.1 hS)
          (hd S hS).1.ne')
      simpa [hone] using this
    obtain ⟨S, hS⟩ : ∃ S, l.support = {S} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h | h
      · rw [Finset.card_eq_zero.1 h, Finset.sum_empty] at hone
        exact absurd hone zero_ne_one
      · exact Finset.card_eq_one.1 h
    have hS₀ : S ∈ l.support := by simp [hS]
    have hlS : l S * d S = 1 := by simpa [hS] using hone
    refine ⟨S, himg S hS₀, ?_, ?_⟩
    · rw [(hd S hS₀).2, Nat.eq_one_of_mul_eq_one_left hlS, one_smul]
    · rw [(Finsupp.support_eq_singleton.1 hS).2, Nat.eq_one_of_mul_eq_one_right hlS]
  · rintro ⟨S, hS, hcls, rfl⟩
    exact (single_mem_embeddedCurveConfigurations_iff one_ne_zero).2 ⟨hS, by rw [one_smul, hcls]⟩

section Points

variable {P : Type*} {x : P → ComplexProjectiveSpace 2}
  {pts : Set (ComplexProjectiveSpace 2) → Finset P}

/-- **The weighted count of `CP²` in the line class through two points.** Let the points `x i` of
`CP²` lie on the line of `A`, at least two of them distinct, and let `pts S` be the set of points
on `S`. The weighted count through the points in the line class is the weight of the line of `A`
with multiplicity one, whatever the weights: that line is the only configuration
(`TauCeti.ComplexProjectiveSpace.pointConfigurations_homologyClass_lineCurve`). -/
theorem pointConfigurationCount_homologyClass_lineCurve {R : Type*} [CommSemiring R]
    (w : Set (ComplexProjectiveSpace 2) → ℕ → R) (hA : Injective A)
    (hpts : ∀ S i, i ∈ pts S ↔ x i ∈ S) (hx : ∃ i j, x i ≠ x j)
    (hxA : ∀ i, x i ∈ range (line A hA)) :
    pointConfigurationCount Disjoint (embeddedCurveClass J₂) pts w
        {S | IsEmbeddedPseudoholomorphicImage J₂ S} (lineCurve A hA).homologyClass =
      w (range (line A hA)) 1 := by
  rw [pointConfigurationCount_def, pointConfigurations_homologyClass_lineCurve hA hpts hx hxA,
    finsum_mem_singleton]
  simp [Finsupp.prod]

/-- **The weighted count of `CP²` in the line class through two distinct points.** Through two
distinct points `y 0 ≠ y 1` of `CP²` there is a line, and the weighted count through the two points
in the line class is the weight of that line with multiplicity one, whatever the weights. If the
weight of the line is its incidence sign, which
`TauCeti.ComplexProjectiveSpace.normalIncidenceSign_lineEmbedding_eq_one` shows is `1`, then the
count is `1`; this theorem does not itself choose those weights. -/
theorem exists_pointConfigurationCount_lineHomologyClass_eq {R : Type*} [CommSemiring R]
    (w : Set (ComplexProjectiveSpace 2) → ℕ → R)
    {y : Fin 2 → ComplexProjectiveSpace 2} {pts : Set (ComplexProjectiveSpace 2) → Finset (Fin 2)}
    (hpts : ∀ S i, i ∈ pts S ↔ y i ∈ S) (hy : y 0 ≠ y 1) :
    ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ) (hA : Injective A),
      y 0 ∈ range (line A hA) ∧ y 1 ∈ range (line A hA) ∧
        pointConfigurationCount Disjoint (embeddedCurveClass J₂) pts w
            {S | IsEmbeddedPseudoholomorphicImage J₂ S} (lineHomologyClass 1) =
          w (range (line A hA)) 1 := by
  obtain ⟨A, hA, h0, h1⟩ := exists_mem_range_line hy
  refine ⟨A, hA, h0, h1, ?_⟩
  rw [← homologyClass_lineCurve_eq_lineHomologyClass hA]
  exact pointConfigurationCount_homologyClass_lineCurve w hA hpts ⟨0, 1, hy⟩
    (Fin.forall_fin_two.2 ⟨h0, h1⟩)

end Points

end TauCeti.ComplexProjectiveSpace
