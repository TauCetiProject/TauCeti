/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField
public import TauCeti.Topology.Algebra.Ring.Analytic

import TauCeti.Analysis.Normed.Algebra.GelfandRadius

/-!
# Analytic seminormed rings and the Berkovich spectrum

A seminormed commutative ring `A` is analytic (`TauCeti.IsAnalyticRing`) when its topologically
nilpotent elements generate the unit ideal. This file characterizes analyticity on the Berkovich
spectrum `M(A)`: `A` is analytic exactly when no point of `M(A)` is *trivial*, that is, takes only
the values `0` and `1` (`TauCeti.Spectrum.isAnalyticRing_iff_forall_exists_apply_ne`), exactly when
every point takes a value strictly between `0` and `1`
(`TauCeti.Spectrum.isAnalyticRing_iff_forall_exists_apply_lt_one`), and exactly when no completed
residue field `ℋ(x)`, `x ∈ M(A)`, is discrete
(`TauCeti.Spectrum.isAnalyticRing_iff_forall_exists_one_lt_norm_residueField`). The last form is
Scholze's definition of an analytic Banach ring.

If `a₁, …, aₙ` are topologically nilpotent and generate the unit ideal, then at every point `x`
each `x(aᵢ)` is less than `1`, and not all of them vanish. Conversely, if the topologically
nilpotent elements lie in a maximal ideal `m`, then so does every element of norm less than `1`,
and the seminorm that is `0` on `m` and `1` off `m` is a point of `M(A)` with only the values `0`
and `1`. Neither completeness nor the normalization `‖1‖ ≤ 1` is needed.

For a normed field `K`, the spectrum is the single point `‖·‖`, so `K` is analytic exactly when its
norm is nontrivial (`NormedField.isAnalyticRing_iff`). A nontrivially normed field is analytic, and
a field with the trivial norm is not.

## References

* P. Scholze, *Berkovich motives*, preprint, 2024, Definition 2.17,
  <https://people.mpim-bonn.mpg.de/scholze/BerkovichMotives.pdf>.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, Astérisque 371, 2015,
  Remark 2.3.9.
-/

public section

namespace TauCeti

namespace Spectrum

/-- A point of the Berkovich spectrum is less than `1` at every topologically nilpotent element. -/
theorem apply_lt_one_of_isTopologicallyNilpotent {A : Type*} [SeminormedRing A] (x : Spectrum A)
    {a : A} (ha : IsTopologicallyNilpotent a) : x a < 1 :=
  (x.apply_le_gelfandRadius a).trans_lt (isTopologicallyNilpotent_iff_gelfandRadius_lt_one.1 ha)

variable {A : Type*} [SeminormedCommRing A]

/-- In an analytic seminormed ring, every point of the Berkovich spectrum is nonzero at some
topologically nilpotent element. -/
theorem exists_isTopologicallyNilpotent_apply_pos [IsAnalyticRing A] (x : Spectrum A) :
    ∃ a, IsTopologicallyNilpotent a ∧ 0 < x a := by
  have hker : x.toMulRingSeminorm.ker ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, MulRingSeminorm.mem_ker, coe_toMulRingSeminorm, map_one]
    exact one_ne_zero
  obtain ⟨a, ha, hax⟩ := IsAnalyticRing.exists_isTopologicallyNilpotent_notMem hker
  rw [MulRingSeminorm.mem_ker, coe_toMulRingSeminorm] at hax
  exact ⟨a, ha, (apply_nonneg x a).lt_of_ne' hax⟩

/-- **Analyticity on the Berkovich spectrum.** A seminormed commutative ring is analytic exactly
when no point of its Berkovich spectrum takes only the values `0` and `1`. -/
theorem isAnalyticRing_iff_forall_exists_apply_ne :
    IsAnalyticRing A ↔ ∀ x : Spectrum A, ∃ a, x a ≠ 0 ∧ x a ≠ 1 := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ isAnalyticRing_iff_forall_isMaximal.2 fun m hm ↦ ?_⟩
  · obtain ⟨a, ha, hax⟩ := exists_isTopologicallyNilpotent_apply_pos x
    exact ⟨a, hax.ne', (x.apply_lt_one_of_isTopologicallyNilpotent ha).ne⟩
  by_contra! hsub
  classical
  have := hm.isPrime
  -- The seminorm that is `0` on `m` and `1` off `m`.
  let p : MulRingSeminorm A := (1 : MulRingSeminorm (A ⧸ m)).comp (Ideal.Quotient.mk m)
  have hp (a : A) : p a = if a ∈ m then 0 else 1 := by
    simp [p, Ideal.Quotient.eq_zero_iff_mem]
  -- Elements of norm less than `1` are topologically nilpotent, so they lie in `m`.
  have hle (a : A) : p a ≤ ‖a‖ := by
    rw [hp]
    split_ifs with ham
    · exact norm_nonneg a
    · exact not_lt.1 fun ha ↦ ham (hsub a (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha))
  obtain ⟨a, h0, h1⟩ := h ⟨p, hle⟩
  rw [coe_mk, hp] at h0 h1
  split_ifs at h0 h1 <;> simp_all

/-- A seminormed commutative ring is analytic exactly when every point of its Berkovich spectrum
takes a value strictly between `0` and `1`. -/
theorem isAnalyticRing_iff_forall_exists_apply_lt_one :
    IsAnalyticRing A ↔ ∀ x : Spectrum A, ∃ a, 0 < x a ∧ x a < 1 := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ isAnalyticRing_iff_forall_exists_apply_ne.2 fun x ↦ ?_⟩
  · obtain ⟨a, ha, hax⟩ := exists_isTopologicallyNilpotent_apply_pos x
    exact ⟨a, hax, x.apply_lt_one_of_isTopologicallyNilpotent ha⟩
  · obtain ⟨a, h0, h1⟩ := h x
    exact ⟨a, h0.ne', h1.ne⟩

/-- If a point `x` of the Berkovich spectrum takes only the values `0` and `1`, so does the norm
of its completed residue field `ℋ(x)`: the quotients of values of `x` are dense in `ℋ(x)`. -/
private theorem norm_residueField_eq_zero_or_eq_one (x : Spectrum A)
    (hx : ∀ a, x a = 0 ∨ x a = 1) (z : x.toMulRingSeminorm.ResidueField) :
    ‖z‖ = 0 ∨ ‖z‖ = 1 := by
  have hclosed : IsClosed {z : x.toMulRingSeminorm.ResidueField | ‖z‖ = 0 ∨ ‖z‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).union
      (isClosed_eq continuous_norm continuous_const)
  refine x.toMulRingSeminorm.denseRange_residueMap_div.induction_on z hclosed fun c ↦ ?_
  simp only [norm_div, MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm]
  rcases hx c.2 with h | h <;> rcases hx c.1 with h' | h' <;> simp [h, h']

/-- **Analytic rings have nondiscrete residue fields.** A seminormed commutative ring is analytic
exactly when the completed residue field `ℋ(x)` at every point `x` of its Berkovich spectrum is
nondiscrete, that is, contains an element of norm greater than `1`. -/
theorem isAnalyticRing_iff_forall_exists_one_lt_norm_residueField :
    IsAnalyticRing A ↔ ∀ x : Spectrum A, ∃ z : x.toMulRingSeminorm.ResidueField, 1 < ‖z‖ := by
  refine ⟨fun h x ↦ ?_, fun h ↦ isAnalyticRing_iff_forall_exists_apply_ne.2 fun x ↦ ?_⟩
  · obtain ⟨a, h0, h1⟩ := isAnalyticRing_iff_forall_exists_apply_lt_one.1 h x
    refine ⟨(x.toMulRingSeminorm.residueMap a)⁻¹, ?_⟩
    rw [norm_inv, MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm]
    exact (one_lt_inv₀ h0).2 h1
  · by_contra! hx
    obtain ⟨z, hz⟩ := h x
    rcases norm_residueField_eq_zero_or_eq_one x (fun a ↦ or_iff_not_imp_left.2 (hx a)) z with
      h | h <;> linarith

end Spectrum

end TauCeti

open TauCeti

/-- A normed field is analytic exactly when its norm is nontrivial, that is, takes a value other
than `0` and `1`. -/
theorem NormedField.isAnalyticRing_iff {K : Type*} [NormedField K] :
    IsAnalyticRing K ↔ ∃ a : K, ‖a‖ ≠ 0 ∧ ‖a‖ ≠ 1 := by
  rw [Spectrum.isAnalyticRing_iff_forall_exists_apply_ne]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · simpa using h Spectrum.normPoint
  · simpa [Spectrum.eq_normPoint x] using h

/-- A nontrivially normed field is analytic. -/
instance NontriviallyNormedField.isAnalyticRing {K : Type*} [NontriviallyNormedField K] :
    IsAnalyticRing K :=
  NormedField.isAnalyticRing_iff.2 <|
    let ⟨a, h0, h1⟩ := NormedField.exists_norm_lt_one K
    ⟨a, h0.ne', h1.ne⟩
