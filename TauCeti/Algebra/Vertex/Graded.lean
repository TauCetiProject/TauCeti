/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Axioms
public import TauCeti.Algebra.Vertex.FieldDegree
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Graded formal vertex algebras

A graded formal vertex algebra (`TauCeti.GradedFormalVertexAxioms`) is a formal vertex algebra
`V` together with a decomposition `V = ⨁_{p : ℕ} V_p` into weight spaces such that

* the weight-zero space is spanned by the vacuum, `V_0 = R |0⟩`;
* modes shift weights: if `a ∈ V_p` and `b ∈ V_q`, then `a₍ₙ₎ b ∈ V_{p+q-n-1}` when
  `p + q - n - 1 ≥ 0`, and `a₍ₙ₎ b = 0` otherwise.

Over a `ℚ`-algebra, these are the `ℤ₊`-graded vertex algebras whose weight-zero space is spanned by
the vacuum (vertex algebras of CFT type), the setting in which the weight-one space `V_1` carries a
Lie algebra structure given by the zero product `a₍₀₎ b` (`TauCeti.Algebra.Vertex.WeightOne`). The
basic examples are the affine and Heisenberg vertex algebras, in which a creation mode `x₋ₙ` raises
the weight by `n`; their gradings are not constructed in this file. As explained in
`TauCeti.Algebra.Vertex.Axioms`, the axioms are meant for `ℚ`-algebras; over other rings the
standard notion uses divided powers of `T`.

## Main definitions

* `TauCeti.GradedFormalVertexAxioms`: a formal vertex algebra with an `ℕ`-grading of the above
  kind.

## Main results

* `TauCeti.GradedFormalVertexAxioms.ext`: a graded formal vertex algebra is determined by its
  underlying formal vertex algebra and its weight spaces.
* `TauCeti.GradedFormalVertexAxioms.vacuum_mem_grading_zero`: `|0⟩ ∈ V_0`.
* `TauCeti.GradedFormalVertexAxioms.translation_apply_mem_grading`: the translation operator
  raises weights by one, `T V_p ⊆ V_{p+1}`.
* `TauCeti.GradedFormalVertexAxioms.translation_apply_eq_zero_of_mem_grading_zero`: `T` kills
  `V_0`.
* `TauCeti.GradedFormalVertexAxioms.coe_decompose_ncoeff_field_apply`: a mode of a homogeneous state
  commutes with taking weight components, up to its shift of the weights.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §1.3
  (`ℤ`-graded vertex algebras).
-/

public section

open scoped VertexOperator

namespace TauCeti

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- A graded formal vertex algebra: a formal vertex algebra on `V` together with weight spaces
`grading p` (`p : ℕ`) forming an internal direct sum decomposition of `V`, such that the
weight-zero space is spanned by the vacuum and, for `a` of weight `p` and `b` of weight `q`, the
product `a₍ₙ₎ b` has weight `p + q - n - 1` when this is nonnegative and vanishes otherwise. -/
structure GradedFormalVertexAxioms extends FormalVertexAxioms R V where
  /-- The weight spaces `V_p`. -/
  grading : ℕ → Submodule R V
  /-- `V` is the internal direct sum of its weight spaces. -/
  isInternal_grading : DirectSum.IsInternal grading
  /-- The weight-zero space is spanned by the vacuum. -/
  grading_zero : grading 0 = R ∙ vacuum
  /-- The mode `a₍ₙ₎` maps `V_q` into `V_{p+q-n-1}` for `a ∈ V_p`. -/
  ncoeff_field_apply_mem_grading : ∀ {p q r : ℕ} {n : ℤ} {a b : V}, a ∈ grading p →
    b ∈ grading q → (r : ℤ) = p + q - n - 1 → ((field a)[[n]]) b ∈ grading r
  /-- The mode `a₍ₙ₎` kills `V_q` for `a ∈ V_p` when `p + q - n - 1 < 0`. -/
  ncoeff_field_apply_eq_zero : ∀ {p q : ℕ} {n : ℤ} {a b : V}, a ∈ grading p →
    b ∈ grading q → (p + q : ℤ) ≤ n → ((field a)[[n]]) b = 0

namespace GradedFormalVertexAxioms

variable {R V}

/-- Restrict an internal integer grading with no negative pieces to its natural pieces.
Only the all-state field weights are used; no conformal state or finiteness is required. -/
def ofIntGrading (A : FormalVertexAxioms R V) (G : ℤ → Submodule R V)
    (hG : DirectSum.IsInternal G) (hzero : G 0 = R ∙ A.vacuum)
    (hneg : ∀ d : ℤ, d < 0 → G d = ⊥)
    (hweight : ∀ {d : ℤ} {v : V}, v ∈ G d →
      VertexOperator.HasWeight G d (A.field v)) : GradedFormalVertexAxioms R V where
  toFormalVertexAxioms := A
  grading n := G (n : ℤ)
  isInternal_grading := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact hG.submodule_iSupIndep.comp Nat.cast_injective
    · apply top_unique
      rw [← hG.submodule_iSup_eq_top]
      refine iSup_le fun d ↦ ?_
      by_cases hd : 0 ≤ d
      · simpa only [Int.toNat_of_nonneg hd] using
          (le_iSup (fun n : ℕ ↦ G (n : ℤ)) d.toNat)
      · rw [hneg d (by omega)]
        exact bot_le
  grading_zero := by simpa only [Nat.cast_zero] using hzero
  ncoeff_field_apply_mem_grading := by
    intro p q r n v w hv hw hr
    have h := (hweight hv).map_mem n hw
    have heq : (q : ℤ) + p - n - 1 = (r : ℤ) := by omega
    rw [heq] at h
    exact h
  ncoeff_field_apply_eq_zero := by
    intro p q n v w hv hw hn
    have h := (hweight hv).map_mem n hw
    rw [hneg _ (by omega), Submodule.mem_bot] at h
    exact h

/-- Integer-to-natural transport retains its original formal vertex algebra. -/
@[simp]
theorem ofIntGrading_toFormalVertexAxioms (A : FormalVertexAxioms R V)
    (G : ℤ → Submodule R V) (hG : DirectSum.IsInternal G)
    (hzero : G 0 = R ∙ A.vacuum) (hneg : ∀ d : ℤ, d < 0 → G d = ⊥)
    (hweight : ∀ {d : ℤ} {v : V}, v ∈ G d →
      VertexOperator.HasWeight G d (A.field v)) :
    (ofIntGrading A G hG hzero hneg hweight).toFormalVertexAxioms = A := by rfl

/-- Integer-to-natural transport restricts the original grading. -/
@[simp]
theorem ofIntGrading_grading (A : FormalVertexAxioms R V)
    (G : ℤ → Submodule R V) (hG : DirectSum.IsInternal G)
    (hzero : G 0 = R ∙ A.vacuum) (hneg : ∀ d : ℤ, d < 0 → G d = ⊥)
    (hweight : ∀ {d : ℤ} {v : V}, v ∈ G d →
      VertexOperator.HasWeight G d (A.field v)) (n : ℕ) :
    (ofIntGrading A G hG hzero hneg hweight).grading n = G (n : ℤ) := by rfl

variable (A : GradedFormalVertexAxioms R V)

/-- A natural grading determines field weights for any integer extension whose negative pieces
vanish. This is the common mode-shift argument used by characteristic-zero VOA constructors. -/
theorem hasWeight_field_of_naturalPieces (G : ℤ → Submodule R V)
    (hG : ∀ n : ℕ, A.grading n = G (n : ℤ))
    (hneg : ∀ d : ℤ, d < 0 → G d = ⊥) {d : ℤ} {v : V} (hv : v ∈ G d) :
    VertexOperator.HasWeight G d (A.field v) := by
  rw [VertexOperator.hasWeight_def]
  intro q n w hw
  by_cases hd : 0 ≤ d
  · by_cases hq : 0 ≤ q
    · have hv' : v ∈ A.grading d.toNat := by
        simpa only [hG, Int.toNat_of_nonneg hd] using hv
      have hw' : w ∈ A.grading q.toNat := by
        simpa only [hG, Int.toNat_of_nonneg hq] using hw
      by_cases ht : 0 ≤ q + d - n - 1
      · have hout := A.ncoeff_field_apply_mem_grading hv' hw'
            (r := (q + d - n - 1).toNat) (n := n) (by omega)
        simpa only [hG, Int.toNat_of_nonneg ht] using hout
      · have hout := A.ncoeff_field_apply_eq_zero hv' hw' (n := n) (by omega)
        rw [hout]
        exact Submodule.zero_mem _
    · rw [hneg q (lt_of_not_ge hq), Submodule.mem_bot] at hw
      subst w
      simp only [map_zero]
      exact Submodule.zero_mem _
  · rw [hneg d (lt_of_not_ge hd), Submodule.mem_bot] at hv
    subst v
    simp only [map_zero]
    exact Submodule.zero_mem _

/-- A graded formal vertex algebra is determined by its underlying formal vertex algebra and its
weight spaces. -/
@[ext]
theorem ext {A B : GradedFormalVertexAxioms R V}
    (h : A.toFormalVertexAxioms = B.toFormalVertexAxioms) (hg : A.grading = B.grading) : A = B := by
  cases A
  cases B
  simp_all

/-- The weight components of the states of a graded formal vertex algebra. -/
noncomputable instance : DirectSum.Decomposition A.grading :=
  A.isInternal_grading.chooseDecomposition

/-- **Modes of homogeneous states and weight components.** For `a` of weight `p`, the component of
`a₍ₙ₎ v` of weight `p + q - n - 1` is `a₍ₙ₎ v_q`, where `v_q` is the component of `v` of
weight `q`. -/
theorem coe_decompose_ncoeff_field_apply {p q r : ℕ} {n : ℤ} {a : V} (ha : a ∈ A.grading p)
    (hr : (r : ℤ) = p + q - n - 1) (v : V) :
    (DirectSum.decompose A.grading (((A.field a)[[n]]) v) r : V) =
      ((A.field a)[[n]]) (DirectSum.decompose A.grading v q) := by
  induction v using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | @homogeneous q' v =>
    obtain rfl | hq := eq_or_ne q' q
    · rw [DirectSum.decompose_of_mem_same _ (A.ncoeff_field_apply_mem_grading ha v.property hr),
        DirectSum.decompose_of_mem_same _ v.property]
    rw [DirectSum.decompose_of_mem_ne _ v.property hq, map_zero]
    obtain hneg | hpos := le_or_gt (p + q' : ℤ) n
    · simp [A.ncoeff_field_apply_eq_zero ha v.property hneg]
    · exact DirectSum.decompose_of_mem_ne _ (A.ncoeff_field_apply_mem_grading
        (r := (p + q' - n - 1).toNat) ha v.property (by omega)) (by omega)

/-- The vacuum has weight zero. -/
@[simp]
theorem vacuum_mem_grading_zero : A.vacuum ∈ A.grading 0 := by
  rw [A.grading_zero]
  exact Submodule.mem_span_singleton_self _

/-- The translation operator kills the weight-zero space. -/
theorem translation_apply_eq_zero_of_mem_grading_zero {a : V} (ha : a ∈ A.grading 0) :
    A.translation a = 0 := by
  rw [A.grading_zero] at ha
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [map_smul, A.translation_vacuum, smul_zero]

/-- The translation operator raises weights by one: `T V_p ⊆ V_{p+1}`. -/
theorem translation_apply_mem_grading {p : ℕ} {a : V} (ha : a ∈ A.grading p) :
    A.translation a ∈ A.grading (p + 1) := by
  rw [A.translation_apply]
  exact A.ncoeff_field_apply_mem_grading ha A.vacuum_mem_grading_zero (by push_cast; ring)

/-- If the first conformal mode acts by natural degree, its zero mode equals translation. -/
theorem ncoeff_zero_field_eq_translation_of_ncoeff_one_field_apply
    (B : GradedFormalVertexAxioms R V) (ω : V)
    (hzero : ∀ {d : ℕ} {v : V}, v ∈ B.grading d → ((B.field ω)[[1]]) v = (d : R) • v) :
    (B.field ω)[[0]] = B.translation := by
  ext v
  have hv : v ∈ ⨆ d, B.grading d := by
    rw [B.isInternal_grading.submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction B.grading
    (motive := fun v ↦ ((B.field ω)[[0]]) v = B.translation v)
    hv (fun d v hv ↦ ?_) (by simp) (fun x y hx hy ↦ ?_)
  · have h := LinearMap.congr_fun (B.lie_translation_ncoeff ω 1) v
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      VertexOperator.ncoeff_derivative, sub_self, neg_smul, one_smul] at h
    rw [hzero hv, hzero (B.translation_apply_mem_grading hv), map_smul] at h
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul,
      sub_add_eq_sub_sub, sub_self, zero_sub] at h
    exact neg_injective h.symm
  · simpa only [map_add] using congrArg₂ (· + ·) hx hy


end GradedFormalVertexAxioms

end TauCeti
