/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Basic
public import TauCeti.RepresentationTheory.Semisimple.SemiprimeSpan
public import TauCeti.RepresentationTheory.Semisimple.TraceForm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# Conjugate self-duality as an isomorphism with the twisted contragredient

Let `G` be a group with an automorphism `c`, `K` a field of characteristic zero, `χ : G →* K` a
character and `R : G →* Matrix ι ι K` a matrix representation. The standard notion of conjugate
self-duality with twist `t` asks that `R` be continuous and semisimple and that `g ↦ R(c g)` be
isomorphic to the twisted contragredient `g ↦ χ(g)^(t - 1) • ᵀR(g⁻¹)`, that is
`R(c g) P = P (χ(g)^(t - 1) • ᵀR(g⁻¹))` for some `P ∈ GL_ι(K)` and all `g`. This file proves that
this is equivalent to `TauCeti.ConjSelfDual.IsConjSelfDual c χ t R`, the form of the notion on
traces: continuity, nondegeneracy of the trace form on the span of `R(G)`, and
`tr R(c g) = χ(g)^(t - 1) * tr R(g⁻¹)`.

The span of the twisted contragredient is the transpose of the span of `R`, on which the trace
form is again nondegenerate, so that span is semiprime; `g ↦ R(c g)` has the same span as `R`, so
it is semisimple; and a semisimple representation with the traces of a representation with
semiprime span is conjugate to it
(`MonoidHom.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero`).

## Main results

* `TauCeti.ConjSelfDual.IsConjSelfDual.isSemisimpleRepresentation`: over any field, a conjugate
  self-dual representation is semisimple.
* `TauCeti.ConjSelfDual.IsConjSelfDual.exists_mul_eq_mul`: in characteristic zero, `R ∘ c` is
  conjugate to the twisted contragredient of a conjugate self-dual `R`.
* `TauCeti.ConjSelfDual.IsConjSelfDual.of_mul_eq_mul`: in characteristic zero, a continuous
  semisimple `R` with `R ∘ c` conjugate to its twisted contragredient is conjugate self-dual.
* `TauCeti.ConjSelfDual.isConjSelfDual_iff`: the equivalence of the two forms of the notion in
  characteristic zero.
* `TauCeti.ConjSelfDual.IsConjSelfDual.exists_apply_inv_eq_innerAut`: in characteristic zero,
  one `P` conjugates `R(c s⁻¹)` to the transpose of `χ(s⁻¹)^(t - 1) • R(s)` for every `s`; so the
  two have the same characteristic polynomial
  (`TauCeti.ConjSelfDual.IsConjSelfDual.charpoly_apply_inv`) and are killed by the same
  polynomials (`TauCeti.ConjSelfDual.IsConjSelfDual.aeval_apply_inv_eq_zero_iff`). When
  `χ(s)^(t - 1) = 1`, `R(c s⁻¹)` and `R(s)` have the same characteristic polynomial
  (`TauCeti.ConjSelfDual.IsConjSelfDual.charpoly_apply_inv_of_pow_eq_one`), so
  `det (R(c s⁻¹) - 1) = det (R(s) - 1)`
  (`TauCeti.ConjSelfDual.IsConjSelfDual.det_apply_inv_sub_one_of_pow_eq_one`), and are killed by
  the same polynomials
  (`TauCeti.ConjSelfDual.IsConjSelfDual.aeval_apply_inv_eq_zero_iff_of_pow_eq_one`).

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: `New.Selmer.IsConjSelfDual`, the form on traces.
* `TauCeti.ConjSelfDual.IsConjSelfDual.exists_apply_inv_eq_innerAut` and its corollaries are
  adapted from the step of `New.Selmer.isFiniteTypeAt_and_hasJumpsAt_of_conjPlace` for polynomials
  killing inertia elements away from `ℓ`
  (`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean`) of
  https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), stated here for matrix representations of any group.
-/

public section

namespace TauCeti.ConjSelfDual

open Matrix

variable {G K ι : Type*} [Group G] [Field K] [TopologicalSpace G] [TopologicalSpace K]
  [Fintype ι] [DecidableEq ι] {c : G ≃* G} {χ : G →* K} {t : ℕ} {R : G →* Matrix ι ι K}

/-- Over any field, a conjugate self-dual representation is semisimple: the trace form is
nondegenerate on the span of its image. -/
theorem IsConjSelfDual.isSemisimpleRepresentation (h : IsConjSelfDual c χ t R) :
    Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R) :=
  isSemisimpleRepresentation_of_nondegenerate R
    ((traceBilinForm_restrict_span_range_nondegenerate_iff R).mp h.nondegenerate)

/-- Over a field of characteristic zero, if `R` is conjugate self-dual with twist `t`, then
`g ↦ R(c g)` is conjugate to the twisted contragredient `g ↦ χ(g)^(t - 1) • ᵀR(g⁻¹)`: some
`P ∈ GL_ι(K)` has `R(c g) P = P (χ(g)^(t - 1) • ᵀR(g⁻¹))` for all `g`. -/
theorem IsConjSelfDual.exists_mul_eq_mul [CharZero K] (h : IsConjSelfDual c χ t R) :
    ∃ P : GL ι K, ∀ g, R (c g) * P = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ) := by
  have hR := (traceBilinForm_restrict_span_range_nondegenerate_iff R).mp h.nondegenerate
  -- `g ↦ R(c g)` has the same span as `R`, so its trace pairing is nondegenerate too
  have hRc : ∀ M ∈ Submodule.span K (Set.range (R.comp c.toMonoidHom)),
      (∀ g, (M * R.comp c.toMonoidHom g).trace = 0) → M = 0 := by
    intro M hM hMtr
    rw [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, c.surjective.range_comp] at hM
    exact hR M hM fun g ↦ by simpa using hMtr (c.symm g)
  have : (Representation.ofGL (R.comp c.toMonoidHom).toHomUnits).IsSemisimpleRepresentation := by
    rw [Representation.ofGL_toHomUnits]
    exact isSemisimpleRepresentation_of_nondegenerate _ hRc
  -- the twisted contragredient, as a homomorphism; its span is semiprime
  let ρ : G →* Matrix ι ι K :=
    { toFun g := χ g ^ (t - 1) • (R g⁻¹)ᵀ
      map_one' := by simp
      map_mul' g h := by
        simp only [_root_.mul_inv_rev, map_mul, transpose_mul, mul_pow, smul_mul_smul_comm] }
  have hρ := forall_eq_zero_of_forall_trace_mul_eq_zero_smul_transpose χ (t - 1) R hR
  exact MonoidHom.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero
    (R.comp c.toMonoidHom).toHomUnits ρ
    (fun _ hx ↦ eq_zero_of_mem_span_of_forall_mul_mul_eq_zero (v := ρ) hρ hx) (AlgHom.id K _)
    fun g ↦ by simp [ρ, h.trace_conj g]

/-- Over a field of characteristic zero, a continuous semisimple representation `R` such that
`g ↦ R(c g)` is conjugate by some `P ∈ GL_ι(K)` to the twisted contragredient
`g ↦ χ(g)^(t - 1) • ᵀR(g⁻¹)` is conjugate self-dual with twist `t`. -/
theorem IsConjSelfDual.of_mul_eq_mul [CharZero K] (hcont : Continuous R)
    [Representation.IsSemisimpleRepresentation
      ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R)]
    (P : GL ι K) (hP : ∀ g, R (c g) * P = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ)) :
    IsConjSelfDual c χ t R where
  continuous := hcont
  nondegenerate := (traceBilinForm_restrict_span_range_nondegenerate_iff R).mpr
    fun _ hM ↦ eq_zero_of_mem_span_of_forall_trace_mul_eq_zero R hM
  trace_conj g := by
    have hconj : R (c g) = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ) * ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
      rw [← hP g, mul_assoc, Units.mul_inv, mul_one]
    rw [hconj, trace_units_conj]
    simp

/-- **Conjugate self-duality on traces is the standard notion.** Over a field of characteristic
zero, `R` is conjugate self-dual with twist `t` (continuous, with nondegenerate trace form on the
span of its image and `tr R(c g) = χ(g)^(t - 1) * tr R(g⁻¹)`) exactly when it is continuous,
semisimple, and `g ↦ R(c g)` is conjugate to the twisted contragredient
`g ↦ χ(g)^(t - 1) • ᵀR(g⁻¹)`. -/
theorem isConjSelfDual_iff [CharZero K] :
    IsConjSelfDual c χ t R ↔ Continuous R ∧
      Representation.IsSemisimpleRepresentation
        ((toLinAlgEquiv' (R := K) (n := ι)).toMonoidHom.comp R) ∧
      ∃ P : GL ι K, ∀ g, R (c g) * P = P * (χ g ^ (t - 1) • (R g⁻¹)ᵀ) :=
  ⟨fun h ↦ ⟨h.continuous, h.isSemisimpleRepresentation, h.exists_mul_eq_mul⟩,
    fun ⟨hcont, _, P, hP⟩ ↦ IsConjSelfDual.of_mul_eq_mul hcont P hP⟩

/-- Over a field of characteristic zero, if `R` is conjugate self-dual with twist `t`, then one
`P ∈ GL_ι(K)` conjugates `R(c s⁻¹)` to the transpose of `χ(s⁻¹)^(t - 1) • R(s)` for every `s`. -/
theorem IsConjSelfDual.exists_apply_inv_eq_innerAut [CharZero K] (h : IsConjSelfDual c χ t R) :
    ∃ P : GL ι K, ∀ s, R (c s⁻¹) = GeneralLinearGroup.innerAut P (χ s⁻¹ ^ (t - 1) • R s)ᵀ := by
  obtain ⟨P, hP⟩ := h.exists_mul_eq_mul
  refine ⟨P, fun s ↦ ?_⟩
  have hPs := hP s⁻¹
  rw [inv_inv] at hPs
  rw [GeneralLinearGroup.innerAut_apply, transpose_smul, ← hPs, mul_assoc, Units.mul_inv, mul_one]

/-- Over a field of characteristic zero, if `R` is conjugate self-dual with twist `t`, then
`R(c s⁻¹)` and `χ(s⁻¹)^(t - 1) • R(s)` have the same characteristic polynomial. -/
theorem IsConjSelfDual.charpoly_apply_inv [CharZero K] (h : IsConjSelfDual c χ t R) (s : G) :
    (R (c s⁻¹)).charpoly = (χ s⁻¹ ^ (t - 1) • R s).charpoly := by
  obtain ⟨P, hP⟩ := h.exists_apply_inv_eq_innerAut
  rw [hP s, GeneralLinearGroup.innerAut_apply, coe_units_inv, charpoly_units_conj,
    charpoly_transpose]

/-- Over a field of characteristic zero, if `R` is conjugate self-dual with twist `t` and
`χ(s)^(t - 1) = 1`, then `R(c s⁻¹)` and `R(s)` have the same characteristic polynomial. -/
theorem IsConjSelfDual.charpoly_apply_inv_of_pow_eq_one [CharZero K]
    (h : IsConjSelfDual c χ t R) {s : G} (hs : χ s ^ (t - 1) = 1) :
    (R (c s⁻¹)).charpoly = (R s).charpoly := by
  rw [h.charpoly_apply_inv, map_inv, inv_pow, hs, inv_one, one_smul]

/-- Over a field of characteristic zero, if `R` is conjugate self-dual with twist `t` and
`χ(s)^(t - 1) = 1`, then `det (R(c s⁻¹) - 1) = det (R(s) - 1)`. -/
theorem IsConjSelfDual.det_apply_inv_sub_one_of_pow_eq_one [CharZero K]
    (h : IsConjSelfDual c χ t R) {s : G} (hs : χ s ^ (t - 1) = 1) :
    (R (c s⁻¹) - 1).det = (R s - 1).det := by
  -- evaluate the characteristic polynomials at `1`
  have h1 := congrArg (Polynomial.eval 1) (h.charpoly_apply_inv_of_pow_eq_one hs)
  rw [eval_charpoly, eval_charpoly, map_one] at h1
  rw [← neg_sub, det_neg, h1, ← det_neg, neg_sub]

open Polynomial in
/-- Over a field of characteristic zero, if `R` is conjugate self-dual with twist `t`, a polynomial
kills `R(c s⁻¹)` exactly when it kills `χ(s⁻¹)^(t - 1) • R(s)`. -/
theorem IsConjSelfDual.aeval_apply_inv_eq_zero_iff [CharZero K] (h : IsConjSelfDual c χ t R)
    (s : G) (Q : K[X]) : aeval (R (c s⁻¹)) Q = 0 ↔ aeval (χ s⁻¹ ^ (t - 1) • R s) Q = 0 := by
  obtain ⟨P, hP⟩ := h.exists_apply_inv_eq_innerAut
  rw [hP s, aeval_algEquiv, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    EmbeddingLike.map_eq_zero_iff, aeval_transpose, transpose_eq_zero]

open Polynomial in
/-- Over a field of characteristic zero, if `R` is conjugate self-dual with twist `t` and
`χ(s)^(t - 1) = 1` (for instance, `s` inertia at a place prime to `ℓ` and `χ` the inverse
cyclotomic character), a polynomial kills `R(c s⁻¹)` exactly when it kills `R(s)`. -/
theorem IsConjSelfDual.aeval_apply_inv_eq_zero_iff_of_pow_eq_one [CharZero K]
    (h : IsConjSelfDual c χ t R) {s : G} (hs : χ s ^ (t - 1) = 1) (Q : K[X]) :
    aeval (R (c s⁻¹)) Q = 0 ↔ aeval (R s) Q = 0 := by
  rw [h.aeval_apply_inv_eq_zero_iff, map_inv, inv_pow, hs, inv_one, one_smul]

end TauCeti.ConjSelfDual
