/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.FirstIntegral.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Perfect
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Rational first integrals on projective space

Let `P` and `Q` be homogeneous polynomials of the same degree over a field `K`. Their quotient is
a function on the part `U_Q = {[v] : Q(v) ≠ 0}` of the projective space of lines in `σ → K`
(`TauCeti.projectiveRatio P Q`, `TauCeti.projectiveNonvanishing Q`), because
`P(c v) / Q(c v) = P(v) / Q(v)` for `c ≠ 0` (`TauCeti.projectiveRatio_mk`).

Let `𝓛` be a partition into leaves of a subset `W` of projective space, for instance an open set
with the leaves of a foliation, or an open region on one side of a closed curve together with that
curve, partitioned into closed curves. A *rational first integral* of `𝓛` on `W` is such a quotient
which is constant on the trace on `W ∩ U_Q` of every leaf and is not constant on `W ∩ U_Q`
(`TauCeti.IsRationalFirstIntegral`).

## Main results

* `TauCeti.forall_projectiveRatio_eq_iff`: over a field with a nondiscrete topology, and for a set
  `W` with interior points, `P / Q` takes the constant value `c` on `W ∩ U_Q` exactly when
  `P = c Q`.
* `TauCeti.isRationalFirstIntegral_iff`: for such a set `W`, a first integral `P / Q` is a rational
  first integral exactly when `P` is not a constant multiple of `Q`.
-/

public section

noncomputable section

open Function MvPolynomial Set Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {K σ : Type*} [Field K] {P Q : MvPolynomial σ K} {d : ℕ} {W : Set (ℙ K (σ → K))}
  {𝓛 : Set (Set (ℙ K (σ → K)))}

/-- The points of projective space at which a homogeneous polynomial `Q` does not vanish. For a
homogeneous `Q` the condition does not depend on the chosen representative
(`TauCeti.mk_mem_projectiveNonvanishing_iff`). -/
def projectiveNonvanishing (Q : MvPolynomial σ K) : Set (ℙ K (σ → K)) :=
  {x | eval x.rep Q ≠ 0}

/-- The function `[v] ↦ P(v) / Q(v)` on projective space. For homogeneous `P` and `Q` of the same
degree it does not depend on the chosen representative (`TauCeti.projectiveRatio_mk`). Where `Q`
vanishes the value is `0`, by the convention for division by zero. -/
def projectiveRatio (P Q : MvPolynomial σ K) (x : ℙ K (σ → K)) : K :=
  eval x.rep P / eval x.rep Q

theorem mem_projectiveNonvanishing_iff {x : ℙ K (σ → K)} :
    x ∈ projectiveNonvanishing Q ↔ eval x.rep Q ≠ 0 :=
  Iff.rfl

theorem projectiveRatio_def (P Q : MvPolynomial σ K) (x : ℙ K (σ → K)) :
    projectiveRatio P Q x = eval x.rep P / eval x.rep Q := by
  rw [projectiveRatio]

/-- A homogeneous polynomial vanishes at the class of `v` exactly when it vanishes at `v`. -/
theorem mk_mem_projectiveNonvanishing_iff (hQ : Q.IsHomogeneous d) {v : σ → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ projectiveNonvanishing Q ↔ eval v Q ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [mem_projectiveNonvanishing_iff, ← ha, Units.smul_def, hQ.eval_smul]
  simp [a.ne_zero]

/-- **The quotient of two homogeneous polynomials of the same degree** is a well defined function on
projective space: its value at the class of `v` is `P(v) / Q(v)`. -/
theorem projectiveRatio_mk (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) {v : σ → K}
    (hv : v ≠ 0) : projectiveRatio P Q (Projectivization.mk K v hv) = eval v P / eval v Q := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [projectiveRatio_def, ← ha, Units.smul_def, hP.eval_smul, hQ.eval_smul,
    mul_div_mul_left _ _ (pow_ne_zero d a.ne_zero)]

/-- A **rational first integral** of a set `𝓛` of leaves on a subset `W` of projective space: the
quotient `P / Q` of two homogeneous polynomials of the same degree, with `Q ≠ 0`, which is a first
integral of `𝓛` on the part of `W` where `Q ≠ 0` and is not constant there. -/
structure IsRationalFirstIntegral (𝓛 : Set (Set (ℙ K (σ → K)))) (W : Set (ℙ K (σ → K)))
    (P Q : MvPolynomial σ K) : Prop where
  /-- `P` and `Q` are homogeneous of the same degree. -/
  exists_isHomogeneous : ∃ d, P.IsHomogeneous d ∧ Q.IsHomogeneous d
  /-- The denominator is not the zero polynomial. -/
  ne_zero : Q ≠ 0
  /-- `P / Q` is constant on the trace of every leaf. -/
  isFirstIntegral : IsFirstIntegral (leafRel 𝓛) (W ∩ projectiveNonvanishing Q) (projectiveRatio P Q)
  /-- `P / Q` is not constant. -/
  not_forall_eq : ¬ ∃ c, ∀ x ∈ W ∩ projectiveNonvanishing Q, projectiveRatio P Q x = c

section Topology

variable [TopologicalSpace K] [T1Space K] [PerfectSpace K]

/-- Let `W` be a subset of projective space with interior points. For homogeneous polynomials `P`
and `Q ≠ 0` of the same degree, `P / Q` takes the constant value `c` on the part of `W` where
`Q ≠ 0` exactly when `P = c Q`. -/
theorem forall_projectiveRatio_eq_iff (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hQ0 : Q ≠ 0) (hW : (interior W).Nonempty) {c : K} :
    (∀ x ∈ W ∩ projectiveNonvanishing Q, projectiveRatio P Q x = c) ↔ P = C c * Q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hW
    induction x using Projectivization.ind with | h v hv =>
    -- The polynomial `(P - c Q) Q` vanishes near `v`.
    have hnear : ∀ᶠ w in 𝓝 v, ∃ hw : w ≠ 0, Projectivization.mk K w hw ∈ W := by
      have h1 := (Projectivization.continuous_mk' (K := K) (V := σ → K)).continuousAt
        (x := ⟨v, hv⟩) (isOpen_interior.mem_nhds hx)
      rw [Filter.mem_map, nhds_subtype_eq_comap, Filter.mem_comap] at h1
      obtain ⟨t, ht, hts⟩ := h1
      filter_upwards [ht, isOpen_ne.mem_nhds hv] with w hw hw0
      exact ⟨hw0, interior_subset (hts (show (⟨w, hw0⟩ : {v : σ → K // v ≠ 0}) ∈ _ from hw))⟩
    have hzero : (P - C c * Q) * Q = 0 := by
      rw [← C_0]
      refine eq_C_of_eventually_eval_eq (a := v) ?_
      filter_upwards [hnear] with w ⟨hw0, hwW⟩
      by_cases hQw : eval w Q = 0
      · simp [hQw]
      · have h2 := h _ ⟨hwW, (mk_mem_projectiveNonvanishing_iff hQ hw0).2 hQw⟩
        rw [projectiveRatio_mk hP hQ, div_eq_iff hQw] at h2
        simp [h2]
    exact sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_right hQ0)
  · rintro rfl x ⟨-, hx⟩
    rw [projectiveRatio_def, eval_mul, eval_C,
      mul_div_cancel_right₀ _ (mem_projectiveNonvanishing_iff.1 hx)]

/-- **Non-constancy of a rational first integral.** If `W` has interior points, a first integral
`P / Q` of a set of leaves on `W` is a rational first integral exactly when `P` is not a constant
multiple of `Q`. -/
theorem isRationalFirstIntegral_iff (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hQ0 : Q ≠ 0) (hW : (interior W).Nonempty) :
    IsRationalFirstIntegral 𝓛 W P Q ↔
      IsFirstIntegral (leafRel 𝓛) (W ∩ projectiveNonvanishing Q) (projectiveRatio P Q) ∧
        ∀ c, P ≠ C c * Q := by
  have h := fun c ↦ forall_projectiveRatio_eq_iff hP hQ hQ0 hW (c := c)
  refine ⟨fun H ↦ ⟨H.isFirstIntegral, fun c hc ↦ H.not_forall_eq ⟨c, (h c).2 hc⟩⟩,
    fun H ↦ ⟨⟨d, hP, hQ⟩, hQ0, H.1, ?_⟩⟩
  rintro ⟨c, hc⟩
  exact H.2 c ((h c).1 hc)

end Topology

end TauCeti
