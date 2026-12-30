/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Center
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.SpecialLinear
public import TauCeti.Algebra.Lie.Current.Vacuum.Grading
public import TauCeti.Algebra.Lie.Current.Vacuum.Symbol
public import TauCeti.Algebra.Lie.SpecialLinear.GenericMatrix
public import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.Algebra.Lie.Current.Sugawara.Symbol
import TauCeti.Algebra.Lie.Current.Vacuum.GradedVertexAlgebra
import TauCeti.Algebra.Lie.Killing.ArcCasimir
import TauCeti.Algebra.Lie.SpecialLinear.ArcInvariants
import TauCeti.Algebra.Vertex.Graded.Center

/-!
# The center of the affine vertex algebra at the critical level

Let `L` be a Lie algebra with nondegenerate Killing form `κ_L` over a field `K` of characteristic
zero, and let `V` be the affine vertex algebra of an invariant symmetric form `Φ` at the central
value `a` (`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms`). Its center `𝔷` is a commutative
algebra for the product `u₍₋₁₎ v`, with the translation as a derivation. The theorem of Feigin and
Frenkel says that for simple `L` at the critical level `2 a Φ = κ_L` the differential algebra `𝔷` is
free on `ℓ` generators, for the rank `ℓ` of `L`. This file treats the quadratic generator, which
suffices for `sl₂`, and proves the theorem for `sl n`. The reduction of the general case to the
construction of central states with given symbols is in
`TauCeti.Algebra.Lie.Current.Vacuum.FeiginFrenkel`.

The state `S₋₂|0⟩` has as symbol the quadratic Casimir element of `S(L)`, at every level
(`TauCeti.CurrentAlgebra.hasVacuumSymbol_sugawaraVacuum`). At the critical level it is central. For
nontrivial `L`, it and its translates `Tᵏ S₋₂|0⟩` satisfy no polynomial relation
(`TauCeti.CurrentAlgebra.lift_sugawaraVacuum_injective`). For `L` isomorphic to `sl₂` they generate
the center, so that `𝔷` is the free commutative differential algebra on `S₋₂|0⟩`
(`TauCeti.CurrentAlgebra.lift_sugawaraVacuum_bijective_of_lieEquiv_slTwo`).

For `L = sl n`, the higher Segal--Sugawara states `Sₖ = tr ((T + E₋₁) ^ k) |0⟩`
(`TauCeti.CurrentAlgebra.traceSugawaraVacuum`) are central at the critical level. The symbol of `Sₖ`
is the trace of the `k`-th power of the generic trace-zero matrix
(`TauCeti.CurrentAlgebra.hasVacuumSymbol_traceSugawaraVacuum_slProjection`). By Newton's identities
the traces for `k = 2, …, n` are coordinates on the slice of companion matrices, so their jet
coordinates freely generate the invariants of the formal currents on arcs
(`TauCeti.currentInvariants_sl_eq_adjoin_trace_pow`). Hence `𝔷` is the free commutative differential
algebra on `S₂, …, Sₙ`
(`TauCeti.CurrentAlgebra.lift_traceSugawaraVacuum_slProjection_bijective`). As `Sₖ` has conformal
weight `k`, the character of `𝔷` is `∏_(k = 2, …, n) ∏_(j ≥ 0) (1 - q ^ (k + j))⁻¹`
(`TauCeti.CurrentAlgebra.hasProd_finrank_center_inf_vacuumDegreePiece_sl`).

The counterpart of the results on the quadratic state for the center of the completed enveloping
algebra is in `TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel`.

## Main results

* `TauCeti.CurrentAlgebra.hasVacuumSymbol_sugawaraVacuum`: the symbol of `S₋₂|0⟩`.
* `TauCeti.CurrentAlgebra.lift_sugawaraVacuum_injective`: at the critical level `S₋₂|0⟩` generates
  a free commutative differential algebra.
* `TauCeti.CurrentAlgebra.lift_sugawaraVacuum_bijective_of_lieEquiv_slTwo`: for `sl₂` this is the
  whole center.
* `TauCeti.CurrentAlgebra.lift_traceSugawaraVacuum_slProjection_bijective`: for `sl n`, the center
  at the critical level is the free commutative differential algebra on `S₂, …, Sₙ`.
* `TauCeti.CurrentAlgebra.finrank_center_inf_vacuumDegreePiece_sl`,
  `TauCeti.CurrentAlgebra.hasProd_finrank_center_inf_vacuumDegreePiece_sl`: its weight spaces and
  its character.

## References

* B. Feigin and E. Frenkel, *Affine Kac--Moody algebras at the critical level and Gelfand--Dikii
  algebras*, Infinite Analysis, Adv. Ser. Math. Phys. 16 (1992), 197--215.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.3 and
  §3.4 for the center of the affine vertex algebra, its symbols, and the case of `sl₂`, and §4.3 for
  its character.
* A. Chervov, A. Molev, *On higher-order Sugawara operators*, Int. Math. Res. Not. IMRN 2009,
  1612–1635, and A. Molev, *Sugawara Operators for Classical Lie Algebras*, Mathematical Surveys and
  Monographs 229, American Mathematical Society, 2018, for the generators `S₂, …, Sₙ` in type `A`.
-/

public section

noncomputable section

open LieAlgebra

namespace TauCeti.CurrentAlgebra

-- Nondegeneracy already supplies finiteness; keep this instance local to this file.
attribute [local instance] TauCeti.finite_of_isKilling

open HasseSchmidtAlgebra

/-! ### The quadratic state -/

section Quadratic

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

variable (Φ hΦ hΦs a) in
/-- **The symbol of the quadratic Segal--Sugawara state** `S₋₂|0⟩` in degree two is the quadratic
Casimir element of `S(L)`, evaluated at the origin of the arcs of `L*`, at every level and central
value. -/
theorem hasVacuumSymbol_sugawaraVacuum :
    HasVacuumSymbol Φ hΦ hΦs a 2 (sugawaraVacuum Φ hΦ hΦs a)
      (jetCoord K ⊤ (symmetricCasimir K L) 0) := by
  -- the element of `U(ĝ)` representing the mode `S₋₂` modulo `I₀` sends the vacuum to `S₋₂|0⟩`
  obtain ⟨w, hw, hs⟩ :=
    exists_symbol_sugawaraMode_eq_jetCoord Φ hΦ hΦs a (n := -2) (N := 0) (by norm_num)
  rw [mem_completedOrderLeftIdeal, map_sub, sub_eq_zero, limπ_toCompletedEnveloping] at hw
  refine hasVacuumSymbol_iff.2 ⟨w, ?_, by simpa using hs⟩
  rw [sugawaraVacuum_def, ModuleTower.limSmul_eq_smul _ _ (fun _ hu ↦
    smul_vacuum_eq_zero_of_mem_orderLeftIdeal (Nat.cast_nonneg 0) hu) hw.symm]

variable [CharZero K] (h : (2 * a) • Φ = killingForm K L)

/-- **The quadratic Segal--Sugawara state is differentially free.** At the critical level
`2 a Φ = κ_L`, for nontrivial `L`, the states `Tᵏ S₋₂|0⟩`, `k ≥ 0`, are algebraically independent in
the center of the affine vertex algebra. -/
theorem lift_sugawaraVacuum_injective [Nontrivial L] :
    Function.Injective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        fun _ : Unit ↦ ⟨sugawaraVacuum Φ hΦ hΦs a, sugawaraVacuum_mem_center Φ hΦ hΦs a h⟩) :=
  lift_centerDerivation_injective_of_jetCoord (d := fun _ ↦ 2) (P := fun _ ↦ symmetricCasimir K L)
    (fun _ ↦ hasVacuumSymbol_sugawaraVacuum Φ hΦ hΦs a)
    ((algebraicIndependent_jetCoord_symmetricCasimir K L).comp (fun p : Unit × ℕ ↦ p.2)
      fun _ _ hpq ↦ Prod.ext rfl hpq)

/-- **Generation of the critical center by the quadratic state.** At the critical level, if every
function on the arcs of `L*` invariant under the formal currents is a polynomial in the jet
coordinates of the quadratic Casimir element, then the states `Tᵏ S₋₂|0⟩` generate the center. -/
theorem lift_sugawaraVacuum_surjective_of_currentInvariants_le
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range (jetCoord K ⊤ (symmetricCasimir K L)))) :
    Function.Surjective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        fun _ : Unit ↦ ⟨sugawaraVacuum Φ hΦ hΦs a, sugawaraVacuum_mem_center Φ hΦ hΦs a h⟩) :=
  lift_centerDerivation_surjective_of_jetCoord (d := fun _ ↦ 2) (P := fun _ ↦ symmetricCasimir K L)
    (fun _ ↦ hasVacuumSymbol_sugawaraVacuum Φ hΦ hΦs a)
    (hL.trans (Algebra.adjoin_mono (Set.range_subset_iff.2 fun k ↦ ⟨((), k), rfl⟩)))

/-- **The center of the affine vertex algebra of `sl₂` at the critical level** is the free
commutative differential algebra on the quadratic Segal--Sugawara state: the homomorphism from the
polynomial ring `K[y⁽⁰⁾, y⁽¹⁾, …]` with `y⁽ᵏ⁾ ↦ Tᵏ S₋₂|0⟩` is bijective. -/
theorem lift_sugawaraVacuum_bijective_of_lieEquiv_slTwo
    (e : L ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    Function.Bijective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        fun _ : Unit ↦ ⟨sugawaraVacuum Φ hΦ hΦs a, sugawaraVacuum_mem_center Φ hΦ hΦs a h⟩) :=
  have := e.toLinearEquiv.toEquiv.nontrivial
  ⟨lift_sugawaraVacuum_injective h, lift_sugawaraVacuum_surjective_of_currentInvariants_le h <|
    e.currentInvariants_le_adjoin_jetCoord_symmetricCasimir
      (currentInvariants_sl_two_eq_adjoin K).le⟩

end Quadratic

/-! ### The case of `sl n` -/

section SpecialLinear

open LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section Symbol

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : K)]

/-- **The symbols of the higher Segal--Sugawara states of `sl n`**: the state `Sₖ` has as symbol in
degree `k` the trace of the `k`-th power of the generic trace-zero matrix, evaluated at the origin
of the arcs of the dual of `sl n`, at every level. -/
theorem hasVacuumSymbol_traceSugawaraVacuum_slProjection (Φ : LinearMap.BilinForm K (sl n K))
    (hΦ : Φ.lieInvariant (sl n K)) (hΦs : Φ.IsSymm) (a : K) (k : ℕ) :
    HasVacuumSymbol Φ hΦ hΦs a k (traceSugawaraVacuum Φ hΦ hΦs a (slProjection K n) k)
      (jetCoord K ⊤ (genericSlMatrix K n ^ k).trace 0) := by
  convert hasVacuumSymbol_traceSugawaraVacuum (slProjection K n) k using 2
  -- The two matrices are transposes of each other.
  rw [← trace_transpose, transpose_pow]
  congr 2
  ext i j : 1
  rw [transpose_apply, genericSlMatrix_apply, of_apply]

end Symbol

variable {K : Type*} [Field K] [CharZero K] {m : ℕ} [Invertible (Fintype.card (Fin (m + 1)) : K)]
  {Φ : LinearMap.BilinForm K (sl (Fin (m + 1)) K)} {hΦ : Φ.lieInvariant (sl (Fin (m + 1)) K)}
  {hΦs : Φ.IsSymm} {a : K} (h : (2 * a) • Φ = killingForm K (sl (Fin (m + 1)) K))

/-- **The Feigin--Frenkel theorem for `sl n`, in its form for the vacuum module.** Let `n = m + 1`.
The center of the affine vertex algebra of `sl n` at the critical level is the free commutative
differential algebra on the higher Segal--Sugawara states `S₂, …, Sₙ`: the homomorphism from the
polynomial ring in the variables `yᵢ⁽ᵏ⁾`, for `i < m` and `k ≥ 0`, with `yᵢ⁽ᵏ⁾ ↦ Tᵏ Sᵢ₊₂`, is
bijective. -/
theorem lift_traceSugawaraVacuum_slProjection_bijective :
    Function.Bijective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation fun i : Fin m ↦
        ⟨traceSugawaraVacuum Φ hΦ hΦs a (slProjection K _) (i + 2),
          traceSugawaraVacuum_slProjection_mem_center h (i + 2)⟩) := by
  have hK : IsUnit ((m + 1).factorial : K) := .natCast_factorial_of_algebra ℚ _
  have hz (i : Fin m) : HasVacuumSymbol Φ hΦ hΦs a (i + 2 : ℕ)
      (traceSugawaraVacuum Φ hΦ hΦs a (slProjection K _) (i + 2 : ℕ))
      (jetCoord K ⊤ (genericSlMatrix K _ ^ (i + 2 : ℕ)).trace 0) :=
    hasVacuumSymbol_traceSugawaraVacuum_slProjection Φ hΦ hΦs a (i + 2)
  -- Elaborated on their own, since unification against the expected type is slow.
  have hi := ArcAlgebra.algebraicIndependent_jetCoord
    (bijective_slCompanionSlice_comp_aeval_trace_pow K m hK)
  have hs := (currentInvariants_sl_eq_adjoin_trace_pow K m hK).le
  exact ⟨lift_centerDerivation_injective_of_jetCoord hz hi,
    lift_centerDerivation_surjective_of_jetCoord hz hs⟩

include h

omit [Invertible (Fintype.card (Fin (m + 1)) : K)] in
/-- The freeness theorem for the center of the graded affine vertex algebra, whose underlying vertex
algebra is the affine vertex algebra. -/
private theorem exists_lift_bijective_vacuumGradedFormalVertexAxioms :
    ∃ z : Fin m → (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).center,
      (∀ i : Fin m, z i ∈ (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).centerGrading (i + 2 : ℕ)) ∧
        Function.Bijective (DifferentialPolynomial.lift
          (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z) := by
  let _ : Invertible (Fintype.card (Fin (m + 1)) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have key (B : FormalVertexAxioms K (VacuumModule Φ hΦ hΦs a))
      (hB : vacuumFormalVertexAxioms Φ hΦ hΦs a = B) :
      ∃ z : Fin m → B.center,
        (∀ i : Fin m, (z i : VacuumModule Φ hΦ hΦs a) =
          traceSugawaraVacuum Φ hΦ hΦs a (slProjection K _) (i + 2)) ∧
          Function.Bijective (DifferentialPolynomial.lift B.centerDerivation z) := by
    subst hB
    exact ⟨_, fun _ ↦ rfl, lift_traceSugawaraVacuum_slProjection_bijective h⟩
  obtain ⟨z, hz, hbij⟩ := key _ (vacuumGradedFormalVertexAxioms_toFormalVertexAxioms ..).symm
  refine ⟨z, fun i ↦ ?_, hbij⟩
  rw [GradedFormalVertexAxioms.mem_centerGrading_iff, hz, vacuumGradedFormalVertexAxioms_grading,
    vacuumDegreePiece_eq_eigenspace]
  exact traceSugawaraVacuum_mem_eigenspace_vacuumDegreeOperator _ _

omit [Invertible (Fintype.card (Fin (m + 1)) : K)] in
/-- **The dimensions of the critical center of `sl n`**, for `n = m + 1`. The central states of
conformal weight `N` form a space whose dimension is the number of monomials of weight `N` in
variables `yᵢ⁽ᵏ⁾` of weight `i + 2 + k`, for `i < m` and `k ≥ 0`. -/
theorem finrank_center_inf_vacuumDegreePiece_sl (N : ℕ) :
    Module.finrank K
        ↥((vacuumFormalVertexAxioms Φ hΦ hΦs a).center ⊓ vacuumDegreePiece Φ hΦ hΦs a N) =
      Nat.card {e : Fin m × ℕ →₀ ℕ //
        Finsupp.weight (fun p : Fin m × ℕ ↦ p.1 + 2 + p.2) e = N} := by
  obtain ⟨z, hz, hbij⟩ :=
    exists_lift_bijective_vacuumGradedFormalVertexAxioms (hΦ := hΦ) (hΦs := hΦs) h
  rw [← GradedFormalVertexAxioms.finrank_centerGrading_of_bijective_lift _ hz hbij,
    GradedFormalVertexAxioms.finrank_centerGrading, vacuumGradedFormalVertexAxioms_grading,
    vacuumGradedFormalVertexAxioms_toFormalVertexAxioms]

omit [Invertible (Fintype.card (Fin (m + 1)) : K)] in
open scoped PowerSeries.WithPiTopology in
/-- **The character of the critical center of `sl n`**, for `n = m + 1`. The generating series of
the dimensions of the spaces of central states of given conformal weight is the convergent product
`∏_(i < m) ∏_(k ≥ 0) (1 - q ^ (i + 2 + k))⁻¹`, with coefficients cast into any commutative
topological ring `S`. The exponents of `sl n` are `dᵢ = i + 1`, so the factors are
`(1 - q ^ (dᵢ + 1 + k))⁻¹`. -/
theorem hasProd_finrank_center_inf_vacuumDegreePiece_sl (S : Type*) [CommRing S]
    [TopologicalSpace S] :
    HasProd (fun p : Fin m × ℕ ↦
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ (p.1 + 2 + p.2 : ℕ) : PowerSeries S) 1)
      (PowerSeries.mk fun N ↦ (Module.finrank K ↥((vacuumFormalVertexAxioms Φ hΦ hΦs a).center ⊓
        vacuumDegreePiece Φ hΦ hΦs a N) : S)) := by
  obtain ⟨z, hz, hbij⟩ :=
    exists_lift_bijective_vacuumGradedFormalVertexAxioms (hΦ := hΦ) (hΦs := hΦs) h
  simpa only [finrank_center_inf_vacuumDegreePiece_sl h,
    GradedFormalVertexAxioms.finrank_centerGrading_of_bijective_lift _ hz hbij] using
    GradedFormalVertexAxioms.hasProd_finrank_centerGrading_of_bijective_lift _ hz hbij
      (fun _ ↦ Set.toFinite _) S

end SpecialLinear

end TauCeti.CurrentAlgebra
