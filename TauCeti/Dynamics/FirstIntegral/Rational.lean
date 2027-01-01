/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.FirstIntegral.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.ProjectiveRatio

/-!
# Rational first integrals on projective space

Let `P` and `Q` be homogeneous polynomials of the same degree over a field `K`. Their quotient is
a function on the part `U_Q = {[v] : Q(v) ≠ 0}` of the projective space of lines in `σ → K`
(`MvPolynomial.projectiveRatio P Q`, `MvPolynomial.projectiveNonvanishing Q`), because
`P(c v) / Q(c v) = P(v) / Q(v)` for `c ≠ 0` (`MvPolynomial.projectiveRatio_mk`).

Let `𝓛` be a partition into leaves of a subset `W` of projective space, for instance an open set
with the leaves of a foliation, or an open region on one side of a closed curve together with that
curve, partitioned into closed curves. A *rational first integral* of `𝓛` on `W` is such a quotient
which is constant on the trace on `W ∩ U_Q` of every leaf and is not constant on `W ∩ U_Q`
(`TauCeti.IsRationalFirstIntegral`).

## Main results

* `TauCeti.isRationalFirstIntegral_iff`: over a field with a T1 topology without isolated points,
  for a set `W` with interior points and `Q ≠ 0`, a first integral `P / Q` is a rational first
  integral exactly when `P` is not a constant multiple of `Q`. This follows from
  `TauCeti.forall_projectiveRatio_eq_iff`.
-/

public section

noncomputable section

open MvPolynomial Set
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {K σ : Type*} [Field K] {P Q : MvPolynomial σ K} {d : ℕ} {W : Set (ℙ K (σ → K))}
  {𝓛 : Set (Set (ℙ K (σ → K)))}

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
  isFirstIntegral : IsFirstIntegral (leafRel 𝓛) (W ∩ Q.projectiveNonvanishing) (P.projectiveRatio Q)
  /-- `P / Q` is not constant. -/
  not_exists_forall_eq : ¬ ∃ c, ∀ x ∈ W ∩ Q.projectiveNonvanishing, P.projectiveRatio Q x = c

section Topology

variable [TopologicalSpace K] [T1Space K] [PerfectSpace K]

/-- **Non-constancy of a rational first integral.** Over a field with a T1 topology without isolated
points, let `P` and `Q ≠ 0` be homogeneous of the same degree and let `W` have interior points. Then
a first integral `P / Q` of a set of leaves on `W` is a rational first integral exactly when `P` is
not a constant multiple of `Q`. -/
theorem isRationalFirstIntegral_iff (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hQ0 : Q ≠ 0) (hW : (interior W).Nonempty) :
    IsRationalFirstIntegral 𝓛 W P Q ↔
      IsFirstIntegral (leafRel 𝓛) (W ∩ Q.projectiveNonvanishing) (P.projectiveRatio Q) ∧
        ∀ c, P ≠ C c * Q := by
  have h := fun c ↦ forall_projectiveRatio_eq_iff hP hQ hQ0 hW (c := c)
  refine ⟨fun H ↦ ⟨H.isFirstIntegral, fun c hc ↦ H.not_exists_forall_eq ⟨c, (h c).2 hc⟩⟩,
    fun H ↦ ⟨⟨d, hP, hQ⟩, hQ0, H.1, ?_⟩⟩
  rintro ⟨c, hc⟩
  exact H.2 c ((h c).1 hc)

end Topology

end TauCeti
