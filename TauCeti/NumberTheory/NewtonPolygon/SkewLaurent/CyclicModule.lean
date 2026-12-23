/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Factorization
import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Splitting
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Quotient
import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.NearbyFace

/-!
# Newton slopes of cyclic difference modules

A difference module with a cyclic vector is a cyclic left module `D ⧸ D P` over the skew Laurent
operator ring `D = L[Φ, Φ⁻¹; σ]`. This file shows that the Newton slope multiplicities of `P`
depend only on the module and not on the chosen presentation: if `D ⧸ D P` and `D ⧸ D Q` are
isomorphic left `D`-modules, then `P` and `Q` have the same multiplicity at every geometric
slope. Here `L` is a division ring with a sequentially complete valuation preserved by the action
of `ℤ`, as for formal Laurent series with the `q`-rescaling. The slopes of a difference module
can therefore be read off from any cyclic presentation.

If either operator is zero, the common width is zero and both slope multisets are empty.
For nonzero operators, the proof compares the presentations at a geometric slope `γ` outside
both slope multisets. There the threshold factorization `P = A * R` separates the slopes of `P`
above `γ`, carried by `A`, from those below `γ`, carried by `R`. The submodule `D R ⧸ D P ≅ D ⧸ D A`
is preserved by every isomorphism, because no nonzero element of `D ⧸ D R'` is killed by `A` when
the slopes of `A` lie above `γ` and those of `R'` lie below it. So `D ⧸ D R ≅ D ⧸ D R'`, and the
support widths of `R` and `R'` agree. This width counts the slopes of `P` below `γ` with
multiplicity. Taking `γ` just above and just below a given slope recovers its multiplicity.

## Main results

* `SkewMonoidAlgebra.mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace` gives
  `U ∈ D R` from `A * U ∈ D R` when the action preserves the valuation, `A` has lower support
  bound `0` and Newton face `{0}` at `γ`, and `R` has upper support bound `d` and Newton face
  `{d}` at `γ`.
* `SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_of_linearEquiv`: isomorphic cyclic modules
  `D ⧸ D P ≅ D ⧸ D Q` give `P` and `Q` the same Newton slope multiplicities.

The specialization to formal Laurent series `k⸨X⸩` with the `q`-rescaling is
`SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_of_linearEquiv_laurentSeries`, in
`TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.LaurentSeries`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2.1–2.2.2.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public section

open Filter Multiplicative TauCeti Topology

namespace SkewMonoidAlgebra

section DivisionRing

variable {L : Type*} [DivisionRing L] [MulSemiringAction (Multiplicative ℤ) L]
  {v : AddValuation L (WithTop ℝ)}

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

/-- **No solutions across a slope threshold.** Let every slope of `A` lie above the geometric
slope `γ` and every slope of `R` below it, in the normalized form produced by threshold
factorization: `A` has no terms below `0` and Newton face `{0}` at `γ`, and `R` has no terms
above `d` and Newton face `{d}` at `γ`. If `A * U` lies in the left ideal `D R`, so does `U`.
Equivalently, `A` kills no nonzero element of `D ⧸ D R`. No completeness of the valuation is
needed. -/
theorem mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {A R U : D} {γ : ℝ} {d : ℤ}
    (hAs : ∀ i : ℤ, i < 0 → A.coeff (ofAdd i) = 0) (hAf : A.newtonFace v γ = {0})
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRf : R.newtonFace v γ = {d})
    (h : A * U ∈ Ideal.span {R}) : U ∈ Ideal.span {R} := by
  have hd : Disjoint (A.newtonSlopes v) (R.newtonSlopes v) := by
    refine Multiset.disjoint_left.mpr fun {σ} hA hR ↦ ?_
    rcases le_total σ γ with hσ | hσ
    · exact (mem_newtonSlopes_iff.mp hA).ne'
        (newtonSlopeMultiplicity_eq_zero_of_le hAs hAf hσ)
    · exact (mem_newtonSlopes_iff.mp hR).ne'
        (newtonSlopeMultiplicity_eq_zero_of_ge hRs hRf hσ)
  have := subsingleton_linearMap_quotient_span_of_disjoint_newtonSlopes hv
    (ne_zero_of_newtonFace_eq_singleton hAf) hd
  let e := Submodule.quotSpanSingletonLinearMapEquivKer ℕ (D ⧸ Ideal.span {R}) A
  have hk : DistribSMul.toLinearMap ℕ (D ⧸ Ideal.span {R}) A (Submodule.Quotient.mk U) = 0 := by
    rw [DistribSMul.toLinearMap_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      Submodule.Quotient.mk_eq_zero]
    exact h
  have he := e.surjective.subsingleton
  apply (Submodule.Quotient.mk_eq_zero _).mp
  simpa only [ZeroMemClass.coe_zero] using
    congrArg Subtype.val (he.elim ⟨_, LinearMap.mem_ker.mpr hk⟩ 0)

/-- For a threshold factorization `A * R = P` with `A` of constant coefficient nonzero and no
negative terms, and `R` with top coefficient at `d`, the support width of `R` is `d` minus the
least exponent of `P`. -/
private theorem natCast_degWidth_eq_sub_laurentInfDegree {A R P : D} {d : ℤ} (hAR : A * R = P)
    (hAs : ∀ i : ℤ, i < 0 → A.coeff (ofAdd i) = 0) (hA₀ : A.coeff (ofAdd 0) ≠ 0)
    (hRs : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0) (hRd : R.coeff (ofAdd d) = 1) :
    (R.degWidth : ℤ) = d - P.laurentInfDegree := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA₀
  have hR0 : R ≠ 0 := by rintro rfl; simp at hRd
  have hsup : R.laurentSupDegree = d := (laurentSupDegree_eq_iff hR0).mpr ⟨by simp [hRd], hRs⟩
  have hinf : A.laurentInfDegree = 0 := (laurentInfDegree_eq_iff hA0).mpr ⟨hA₀, hAs⟩
  rw [← hAR, laurentInfDegree_mul hA0 hR0, hinf, zero_add, degWidth_eq_toNat_sub, hsup,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hsup ▸ R.laurentInfDegree_le_laurentSupDegree))]

/-- At a geometric slope `γ` that is not a slope of `P` or `Q`, isomorphic cyclic modules
`D ⧸ D P ≅ D ⧸ D Q` have the same number of slopes below `γ`, counted with multiplicity: the
contact index at `γ` minus the least exponent. -/
private theorem sub_laurentInfDegree_eq_of_linearEquiv (hcomplete : v.IsSeqComplete)
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) {γ : ℝ} {d d' : ℤ}
    (hP : P.newtonFace v γ = {d}) (hQ : Q.newtonFace v γ = {d'}) :
    d - P.laurentInfDegree = d' - Q.laurentInfDegree := by
  obtain ⟨⟨A, R⟩, ⟨hAR, hAs, hAf, hRs, hRd, hRf⟩, -⟩ :=
    existsUnique_mul_of_newtonFace_eq_singleton hcomplete hv P γ d hP
  obtain ⟨⟨A', R'⟩, ⟨hAR', hA's, hA'f, hR's, hR'd, hR'f⟩, -⟩ :=
    existsUnique_mul_of_newtonFace_eq_singleton hcomplete hv Q γ d' hQ
  dsimp only at hAR hAs hAf hRs hRd hRf hAR' hA's hA'f hR's hR'd hR'f
  obtain ⟨U, U', hU, hU', hUU', hU'U⟩ := Submodule.nonempty_quotSpanSingleton_linearEquiv_iff.mp ⟨e⟩
  have hPR : Ideal.span {P} ≤ Ideal.span {R} := hAR ▸ Submodule.span_singleton_mul_le A R
  have hQR' : Ideal.span {Q} ≤ Ideal.span {R'} := hAR' ▸ Submodule.span_singleton_mul_le A' R'
  -- The submodule `D R ⧸ D P` is carried into `D R' ⧸ D Q`, and conversely.
  have hRU : R * U ∈ Ideal.span {R'} :=
    mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace hv hAs hAf hR's hR'f
      (by rw [← mul_assoc, hAR]; exact hQR' hU)
  have hR'U' : R' * U' ∈ Ideal.span {R} :=
    mem_span_singleton_of_mul_mem_span_singleton_of_newtonFace hv hA's hA'f hRs hRf
      (by rw [← mul_assoc, hAR']; exact hPR hU')
  have hw := degWidth_eq_of_linearEquiv
    (Submodule.quotSpanSingletonEquivOfMulMem hRU hR'U' (hPR hUU') (hQR' hU'U))
  rw [← natCast_degWidth_eq_sub_laurentInfDegree hAR hAs
      (coeff_ne_zero_of_newtonFace_eq_singleton hAf) hRs hRd,
    ← natCast_degWidth_eq_sub_laurentInfDegree hAR' hA's
      (coeff_ne_zero_of_newtonFace_eq_singleton hA'f) hR's hR'd, hw]

/-- **Slopes of a cyclic module do not depend on its presentation.** Over a division ring with a
sequentially complete valuation preserved by the action of `ℤ`, if the cyclic left modules
`D ⧸ D P` and `D ⧸ D Q` over the skew Laurent operator ring are isomorphic, then `P` and `Q` have
the same multiplicity at every geometric slope. -/
theorem newtonSlopeMultiplicity_eq_of_linearEquiv (hcomplete : v.IsSeqComplete)
    (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x) {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  have hw := degWidth_eq_of_linearEquiv e
  by_cases h0 : P = 0 ∨ Q = 0
  · have hPw : P.degWidth = 0 := by
      rcases h0 with rfl | rfl
      exacts [degWidth_zero, hw.trans degWidth_zero]
    rw [newtonSlopeMultiplicity_eq_zero_of_degWidth_eq_zero hPw,
      newtonSlopeMultiplicity_eq_zero_of_degWidth_eq_zero (hw ▸ hPw)]
  push Not at h0
  obtain ⟨hP, hQ⟩ := h0
  have hP' := exists_valuation_coeff_ne_top hP v
  have hQ' := exists_valuation_coeff_ne_top hQ v
  obtain ⟨γ₂, hP₂, hQ₂⟩ := ((eventually_nhdsGT_newtonFace_eq_singleton_csSup hP' σ).and
    (eventually_nhdsGT_newtonFace_eq_singleton_csSup hQ' σ)).exists
  obtain ⟨γ₁, hP₁, hQ₁⟩ := ((eventually_nhdsLT_newtonFace_eq_singleton_csInf hP' σ).and
    (eventually_nhdsLT_newtonFace_eq_singleton_csInf hQ' σ)).exists
  have h₂ := sub_laurentInfDegree_eq_of_linearEquiv hcomplete hv e hP₂ hQ₂
  have h₁ := sub_laurentInfDegree_eq_of_linearEquiv hcomplete hv e hP₁ hQ₁
  rw [newtonSlopeMultiplicity_def, newtonSlopeMultiplicity_def]
  congr 1
  omega

end DivisionRing

end SkewMonoidAlgebra
