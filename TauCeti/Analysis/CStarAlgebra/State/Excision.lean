/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Cutdown
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.GNS.Irreducible
import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Density
import TauCeti.Analysis.CStarAlgebra.Representation.VectorFunctional
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Excision of pure states

Let `φ` be a pure state of a unital C⋆-algebra `A`. There is a net of elements `0 ≤ g ≤ 1` of `A`
with `φ g → 1` and `g * a * g - φ a • (g * g) → 0` in norm for every `a : A`: the net *excises* `φ`
(`TauCeti.exists_tendsto_excision_of_mem_extremePoints_stateSpace`). In the finite form
(`TauCeti.exists_excision_of_mem_extremePoints_stateSpace`), one element `g` serves finitely many
`a` up to a given error. The same holds for the vector states of an irreducible representation
(`NonUnitalStarAlgHom.IsIrreducible.exists_excision`), from which the case of pure states follows
through the GNS representation.

Let `π` be an irreducible representation with a unit vector `ξ`, and let `a` be an element with
`⟪ξ, π a ξ⟫ = 0`. By density of `π` there is a self-adjoint `c` for which `π c ξ` is small and
`π c` nearly fixes `π a ξ`. In `a = (1 - c) * a + c * a` the element `x = (1 - c) * a` nearly
vanishes at `ξ`, and so does the adjoint `y` of `c * a`. So `b = star x * x + star y * y` is a
nonnegative element of small mass, and the excising element is `g = f b` for the function
`f t = max 0 (1 - t / δ)`: the mass of `1 - g ≤ δ⁻¹ • b` is small, while `‖x g‖ ^ 2` and `‖y g‖ ^ 2`
are at most `‖g * b * g‖ ≤ δ`.

## References

* C. A. Akemann, J. Anderson, G. K. Pedersen, *Excising states of C⋆-algebras*, Canad. J. Math. 38
  (1986), 1239–1260, for the notion of excision and the theorem for pure states.
* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*, II.6.1.12 and
  II.6.4.8, for the density of irreducible representations and the irreducibility of the GNS
  representation of a pure state.
-/

public section

open Filter WeakDual
open scoped ComplexOrder InnerProductSpace NNReal Topology

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace NonUnitalStarAlgHom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}

/-- The core of the excision of a vector state: for elements `x i` for which every `π (x i) ξ` is
small, an element `0 ≤ g ≤ 1` of mass close to `1` at `ξ` for which every `x i * g` is small. -/
private theorem exists_forall_norm_mul_le (h₁ : π 1 = 1) {ξ : H} (hξ : ‖ξ‖ = 1) {ι : Type*}
    (s : Finset ι) (x : ι → A) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ g : A, 0 ≤ g ∧ ‖g‖ ≤ 1 ∧ 1 - (δ : ℝ)⁻¹ * ∑ i ∈ s, ‖π (x i) ξ‖ ^ 2 ≤ (⟪ξ, π g ξ⟫_ℂ).re ∧
      ∀ i ∈ s, ‖x i * g‖ ^ 2 ≤ δ := by
  set b := ∑ i ∈ s, star (x i) * x i with hb
  have hb₀ : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ star_mul_self_nonneg (x i)
  obtain ⟨g, hg₀, hg₁, hle, hgb⟩ := TauCeti.exists_one_le_add_inv_smul_and_norm_mul_mul_le hb₀ hδ
  refine ⟨g, hg₀, hg₁, ?_, fun i hi ↦ ?_⟩
  · have h : 0 ≤ (⟪ξ, π (g + δ⁻¹ • b - 1) ξ⟫_ℂ).re := by
      rw [← π.vectorPositiveFunctional_apply]
      exact (Complex.le_def.mp (map_nonneg _ (sub_nonneg.mpr hle))).1
    have hbξ : (⟪ξ, π b ξ⟫_ℂ).re = ∑ i ∈ s, ‖π (x i) ξ‖ ^ 2 := by
      simp only [hb, map_sum, sum_apply, inner_sum, Complex.re_sum,
        TauCeti.norm_sq_apply_eq_re_inner_star_mul (𝕜 := ℂ), RCLike.re_to_complex]
    have hsmul : δ⁻¹ • b = ((δ⁻¹ : ℝ) : ℂ) • b := by
      rw [Complex.coe_smul, NNReal.smul_def, NNReal.coe_inv]
    rw [hsmul, map_sub, map_add, map_smul, h₁, sub_apply, add_apply, smul_apply,
      one_apply_eq_self, inner_sub_right, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hξ, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
      hbξ] at h
    simp only [RCLike.ofReal_one, one_pow, Complex.one_re] at h
    linarith
  · have hg : star g = g := (IsSelfAdjoint.of_nonneg hg₀).star_eq
    rw [sq, ← CStarRing.norm_star_mul_self]
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_ (star_mul_self_nonneg _)).trans hgb
    have hi' : star (x i) * x i ≤ b :=
      Finset.single_le_sum (f := fun i ↦ star (x i) * x i)
        (fun i _ ↦ star_mul_self_nonneg (x i)) hi
    simpa [hg, mul_assoc] using star_left_conjugate_le_conjugate hi' g

omit [PartialOrder A] [StarOrderedRing A] in
/-- For finitely many elements `d` with `⟪ξ, π d ξ⟫ = 0`, there is a self-adjoint `c` for which
`π c` nearly kills `ξ` and nearly fixes the vectors `π d ξ`. -/
private theorem IsIrreducible.exists_isSelfAdjoint_norm_apply_le (hπ : π.IsIrreducible) (ξ : H)
    {ι : Type*} (F : Finset ι) (d : ι → A) (hd : ∀ i, ⟪ξ, π (d i) ξ⟫_ℂ = 0) {η : ℝ}
    (hη : 0 < η) :
    ∃ c : A, IsSelfAdjoint c ∧ ‖π c ξ‖ ≤ η ∧ ∀ i ∈ F, ‖π ((1 - c) * d i) ξ‖ ≤ η := by
  let p : H →L[ℂ] H := (ℂ ∙ ξ)ᗮ.starProjection
  have hpξ : p ξ = 0 := Submodule.starProjection_orthogonal_apply_eq_zero
    (Submodule.mem_span_singleton_self ξ)
  have hpd (i : ι) : p (π (d i) ξ) = π (d i) ξ :=
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hd i))
  obtain ⟨c, hc, hcv⟩ := hπ.exists_isSelfAdjoint_forall_norm_sub_apply_lt (x := p)
    isStarProjection_starProjection.isSelfAdjoint
    (fun i : Option F ↦ i.elim ξ fun i ↦ π (d i) ξ) hη
  refine ⟨c, hc, by simpa [hpξ] using (hcv none).le, fun i hi ↦ ?_⟩
  have h := (hcv (some ⟨i, hi⟩)).le
  simp only [Option.elim_some, hpd] at h
  rwa [sub_mul, one_mul, map_sub, map_mul, sub_apply, mul_apply_eq_comp]

omit [PartialOrder A] [StarOrderedRing A] in
/-- A compression `g * d * g` is estimated along `d = (1 - c) * d + c * d`. -/
private theorem norm_mul_mul_le_of_norm_le {c d g : A} (hc : IsSelfAdjoint c)
    (hg : IsSelfAdjoint g) (hg₁ : ‖g‖ ≤ 1) {r : ℝ} (h₁ : ‖(1 - c) * d * g‖ ≤ r)
    (h₂ : ‖star d * c * g‖ ≤ r) : ‖g * d * g‖ ≤ r + r := by
  have key : g * d * g = g * ((1 - c) * d * g) + star (star d * c * g) * g := by
    rw [star_mul, star_mul, star_star, hg.star_eq, hc.star_eq]
    noncomm_ring
  rw [key]
  refine (norm_add_le_of_le (norm_mul_le_of_le hg₁ h₁)
    (norm_mul_le_of_le ((norm_star _).trans_le h₂) hg₁)).trans_eq ?_
  rw [one_mul, mul_one]

/-- **Excision of the vector states of an irreducible representation.** Let `π` be an irreducible
representation of a unital C⋆-algebra `A` and `ξ` a unit vector. For finitely many elements `a` of
`A` and `0 < ε` there is an element `0 ≤ g ≤ 1` of mass at least `1 - ε` at `ξ` with
`‖g * a * g - ⟪ξ, π a ξ⟫ • (g * g)‖ ≤ ε` for these `a`. -/
theorem IsIrreducible.exists_excision (hπ : π.IsIrreducible) {ξ : H} (hξ : ‖ξ‖ = 1)
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : A, 0 ≤ g ∧ ‖g‖ ≤ 1 ∧ 1 - ε ≤ (⟪ξ, π g ξ⟫_ℂ).re ∧
      ∀ a ∈ F, ‖g * a * g - ⟪ξ, π a ξ⟫_ℂ • (g * g)‖ ≤ ε := by
  classical
  -- subtract the values at `ξ`
  let d : A → A := fun a ↦ a - ⟪ξ, π a ξ⟫_ℂ • 1
  have hd (a : A) : ⟪ξ, π (d a) ξ⟫_ℂ = 0 := by
    simp [d, hπ.map_one, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = (ε / 2) ^ 2 := NNReal.canLift.prf _ (by positivity)
  have hδ : (0 : ℝ) < δ := by rw [hδ_eq]; positivity
  let K : ℝ := ∑ a ∈ F, (1 + ‖d a‖ ^ 2)
  let η : ℝ := √(ε * δ / (K + 1))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη₂ : η ^ 2 * K ≤ δ * ε := by
    rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hε hδ]
  obtain ⟨c, hc, hcξ, hcd⟩ := hπ.exists_isSelfAdjoint_norm_apply_le ξ F d hd hη
  have hcd' (a : A) : ‖π (star (d a) * c) ξ‖ ≤ ‖d a‖ * η := by
    rw [map_mul, mul_apply_eq_comp]
    refine ((π _).le_opNorm _).trans ?_
    gcongr
    exact (NonUnitalStarAlgHom.norm_apply_le π _).trans_eq (norm_star _)
  -- the elements to be cut off, `(1 - c) * d a` and `star (d a) * c`
  let x : A × Bool → A := fun i ↦ if i.2 then (1 - c) * d i.1 else star (d i.1) * c
  obtain ⟨g, hg₀, hg₁, hgξ, hgx⟩ :=
    exists_forall_norm_mul_le hπ.map_one hξ (F ×ˢ Finset.univ) x (NNReal.coe_pos.mp hδ)
  have hmass : ∑ i ∈ F ×ˢ Finset.univ, ‖π (x i) ξ‖ ^ 2 ≤ η ^ 2 * K := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    simp only [Fintype.sum_bool, x, ite_true, Bool.false_eq_true, ite_false]
    calc ‖π ((1 - c) * d a) ξ‖ ^ 2 + ‖π (star (d a) * c) ξ‖ ^ 2
        ≤ η ^ 2 + (‖d a‖ * η) ^ 2 := by gcongr <;> [exact hcd a ha; exact hcd' a]
      _ = η ^ 2 * (1 + ‖d a‖ ^ 2) := by ring
  refine ⟨g, hg₀, hg₁, le_trans ?_ hgξ, fun a ha ↦ ?_⟩
  · have h : (δ : ℝ)⁻¹ * ∑ i ∈ F ×ˢ Finset.univ, ‖π (x i) ξ‖ ^ 2 ≤ ε := by
      rw [inv_mul_le_iff₀ hδ]
      exact hmass.trans hη₂
    linarith
  · have hle (i : A × Bool) (hi : i.1 ∈ F) : ‖x i * g‖ ≤ ε / 2 :=
      le_of_sq_le_sq ((hgx i (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)).trans_eq hδ_eq)
        (by positivity)
    have h := norm_mul_mul_le_of_norm_le (d := d a) hc (.of_nonneg hg₀) hg₁
      (by simpa [x] using hle (a, true) ha) (by simpa [x] using hle (a, false) ha)
    rw [add_halves] at h
    simpa only [d, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one] using h

end NonUnitalStarAlgHom

namespace TauCeti

/-- **Excision of pure states**, finite form. Let `φ` be a pure state of a unital C⋆-algebra
`A`. For finitely many elements `a` of `A` and `0 < ε` there is an element `0 ≤ g ≤ 1` with
`1 - ε ≤ φ g` and `‖g * a * g - φ a • (g * g)‖ ≤ ε` for these `a`. -/
theorem exists_excision_of_mem_extremePoints_stateSpace {φ : WeakDual ℂ A}
    (hφ : φ ∈ (stateSpace A).extremePoints ℝ) (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : A, 0 ≤ g ∧ ‖g‖ ≤ 1 ∧ 1 - ε ≤ (φ g).re ∧ ∀ a ∈ F, ‖g * a * g - φ a • (g * g)‖ ≤ ε := by
  let f := StateSpace.toPositiveLinearMap ⟨φ, hφ.1⟩
  have hf (a : A) : ⟪f.gnsVector, f.gnsNonUnitalStarAlgHom a f.gnsVector⟫_ℂ = φ a := by
    rw [f.gnsNonUnitalStarAlgHom_apply_gnsVector, f.inner_gnsVector_coe,
      StateSpace.toPositiveLinearMap_apply]
  have hπ : f.gnsNonUnitalStarAlgHom.IsIrreducible :=
    isIrreducible_gnsNonUnitalStarAlgHom_of_mem_extremePoints_stateSpace (φ := ⟨φ, hφ.1⟩) hφ
  have hξ : ‖f.gnsVector‖ = 1 := f.norm_gnsVector (by
    rw [StateSpace.toPositiveLinearMap_apply]
    exact map_one_of_mem_stateSpace hφ.1)
  simpa only [hf] using hπ.exists_excision hξ F hε

/-- **Excision of pure states**. For a pure state `φ` of a unital
C⋆-algebra `A` there is a net of elements `0 ≤ g ≤ 1` of `A` with `φ g → 1` and
`g * a * g - φ a • (g * g) → 0` for every `a : A`. -/
theorem exists_tendsto_excision_of_mem_extremePoints_stateSpace {φ : WeakDual ℂ A}
    (hφ : φ ∈ (stateSpace A).extremePoints ℝ) :
    ∃ g : Finset A × ℕ → A, (∀ i, 0 ≤ g i) ∧ (∀ i, ‖g i‖ ≤ 1) ∧
      Tendsto (fun i ↦ φ (g i)) atTop (𝓝 1) ∧
        ∀ a, Tendsto (fun i ↦ g i * a * g i - φ a • (g i * g i)) atTop (𝓝 0) := by
  choose g hg₀ hg₁ hφg hg using fun i : Finset A × ℕ ↦
    exists_excision_of_mem_extremePoints_stateSpace hφ i.1
      (Nat.one_div_pos_of_nat (α := ℝ) (n := i.2))
  have hlim : Tendsto (fun i : Finset A × ℕ ↦ 1 / ((i.2 : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_snd.mono_left prod_atTop_atTop_eq.ge)
  refine ⟨g, hg₀, hg₁, ?_, fun a ↦ ?_⟩
  · have hreal (i : Finset A × ℕ) : φ (g i) = (((φ (g i)).re : ℝ) : ℂ) :=
      Complex.eq_re_of_ofReal_le (r := 0) (by simpa using map_nonneg_of_mem_stateSpace hφ.1 (hg₀ i))
    have h : Tendsto (fun i ↦ (φ (g i)).re) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.const_sub 1)
        tendsto_const_nhds hφg fun i ↦ ?_
      exact (Complex.re_le_norm _).trans
        ((norm_apply_le_of_mem_stateSpace hφ.1 _).trans (hg₁ i))
    rw [← Complex.ofReal_one]
    exact ((Complex.continuous_ofReal.tendsto 1).comp h).congr fun i ↦ (hreal i).symm
  · refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop ({a}, 0)] with i hi
    exact hg i a (hi.1 (Finset.mem_singleton_self a))

end TauCeti
