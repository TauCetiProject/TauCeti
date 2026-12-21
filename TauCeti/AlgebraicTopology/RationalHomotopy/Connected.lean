/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Connected
public import TauCeti.AlgebraicTopology.RationalHomotopy.Polynomial.Interval
public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative

/-!
# Connectedness of free models and the polynomial interval

Two different mechanisms give `H⁰ = R` in rational homotopy theory (Morgan, *The algebraic
topology of smooth algebraic varieties*, §5). For a free graded-commutative algebra on
positive-degree generators, including a Sullivan algebra, the only cochains of degree zero
are scalars. For the polynomial interval there are nonconstant degree-zero cochains, but
none are closed in characteristic zero. In positive characteristic `p`, the function `tᵖ`
provides a nonconstant class already in `H⁰`.
-/

public section

namespace TauCeti

/-- A DG algebra free graded-commutative on generators of strictly positive degrees is
cohomologically connected. No triangularity condition on the differential is needed. -/
theorem IsFreeGradedCommutative.isCohomologicallyConnected {R A ι : Type*} [CommRing R]
    [Ring A] [Algebra R A] [LinearOrder ι] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {d : A →ₗ[R] A} {x : ι → A} {deg : ι → ℕ} (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hdeg : ∀ i, 0 < deg i) (h : IsDGAlgebra 𝒜 d) : h.IsCohomologicallyConnected := by
  have hneg : 𝒜 (-1) = ⊥ := hx.eq_bot_of_neg (by decide)
  rw [h.isCohomologicallyConnected_iff_of_le_ker (hneg.trans_le bot_le)]
  intro a ha _
  rw [hx.eq_span_one_of_pos hdeg, Submodule.mem_span_singleton] at ha
  obtain ⟨r, rfl⟩ := ha
  have hinj := hx.linearIndependent.smul_left_injective ⟨0, fun _ _ ↦ zero_le_one⟩
  simp only [standardMonomial_zero] at hinj
  simp only [Algebra.algebraMap_eq_smul_one]
  exact ⟨r, rfl, fun s hs ↦ hinj hs⟩

open Polynomial TrivSqZeroExt in
/-- The polynomial interval is cohomologically connected exactly in characteristic zero. -/
@[simp]
theorem PolynomialInterval.isCohomologicallyConnected_iff (K : Type*) [Field K] :
    (isDGAlgebra K).IsCohomologicallyConnected ↔ CharZero K := by
  constructor
  · intro hc
    refine charZero_of_inj_zero fun n hn ↦ ?_
    have hneg : trivSqZeroExtGrading K K[X] K[X] (-1) = ⊥ :=
      trivSqZeroExtGrading_eq_bot_of_neg (by decide)
    have h := ((isDGAlgebra K).isCohomologicallyConnected_iff_of_le_ker
      (hneg.trans_le bot_le)).mp hc
    have hn' : (n : K[X]) = 0 := by rw [← C_eq_natCast, hn, map_zero]
    obtain ⟨r, hr, -⟩ := h _ (inl_mem_trivSqZeroExtGrading_zero (X ^ n)) (by simp [hn'])
    simpa [algebraMap_eq_inl', Polynomial.algebraMap_eq] using
      congrArg (fun x : PolynomialInterval K ↦ x.fst.natDegree) hr.symm
  · intro hK
    exact ((isDGAlgebra K).unitHom.isCohomologicallyConnected_iff_of_bijective_cohomologyMap
      unitHom_cohomologyMap_bijective).mp (IsDGAlgebra.isCohomologicallyConnected_trivialGrading K)

end TauCeti
