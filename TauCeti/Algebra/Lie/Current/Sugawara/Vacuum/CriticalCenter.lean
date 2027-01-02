/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.OrderQuotient.Arc
public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Center
public import TauCeti.Algebra.Lie.Sl2.Killing
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symbol
public import TauCeti.RingTheory.DifferentialPolynomial.Basic
import TauCeti.Algebra.Lie.Current.OrderQuotient.Symbol
import TauCeti.Algebra.Lie.Current.Sugawara.OuterDerivation
import TauCeti.Algebra.Lie.Current.Sugawara.Symbol
import TauCeti.Algebra.Lie.Current.Vacuum.GradedVertexAlgebra
import TauCeti.Algebra.Lie.Killing.ArcCasimir
import TauCeti.Algebra.Lie.SpecialLinear.ArcInvariants
import TauCeti.RingTheory.Derivation.TwistedLeibniz

/-!
# The center of the affine vertex algebra at the critical level

Let `V` be the affine vertex algebra (`TauCeti.CurrentAlgebra.vacuumFormalVertexAxioms`) of a Lie
algebra `L` with nondegenerate Killing form `κ_L` over a field `K` of characteristic zero, at the
critical level `2 a Φ = κ_L`. Its center `𝔷(V)` (`TauCeti.FormalVertexAxioms.center`) is a
commutative algebra for the product `u₍₋₁₎ v`, with the translation operator `T` as a derivation.
It contains the quadratic Segal--Sugawara state `S = S₋₂|0⟩`, hence the states

`S₋ₖ₋₂|0⟩ = Tᵏ S / k!`,  `k ≥ 0`

(`TauCeti.CurrentAlgebra.sugawaraCenterState`), which define a homomorphism of algebras

`K[x₀, x₁, …] → 𝔷(V)`,  `xₖ ↦ S₋ₖ₋₂|0⟩`

(`TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom`). It intertwines the derivation
`xₖ ↦ (k + 1) xₖ₊₁` of the polynomial ring with the translation operator
(`TauCeti.CurrentAlgebra.centerDerivation_sugawaraVacuumCenterHom`). For nontrivial `L` it is
injective (`TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom_injective`): the state `S` and its
derivatives are algebraically independent. For `L = 𝔰𝔩₂` it is an isomorphism
(`TauCeti.CurrentAlgebra.slTwoVacuumCenterEquiv`): the center of the affine vertex algebra of `𝔰𝔩₂`
at the critical level is freely generated, as a commutative differential algebra, by the
Segal--Sugawara state `S`: substituting `S` in the differential polynomials in one indeterminate is
bijective (`TauCeti.CurrentAlgebra.lift_sugawaraCenterState_zero_bijective_of_lieEquiv_slTwo`).
This is the theorem of Feigin and Frenkel for `𝔰𝔩₂`, in its form for the vacuum module; its form
for the completed enveloping algebra is `TauCeti.CurrentAlgebra.slTwoFeiginFrenkelEquiv`. For split
simple `L` of rank greater than one
the homomorphism is not surjective, since the center has generators of higher degree.

**Method.** The vacuum module is induced from a character of `L[[t]] ⊕ K`, so its associated
graded for the Poincaré--Birkhoff--Witt filtration is the symmetric algebra of `L((t)) / L[[t]]`,
which is the arc algebra of `S(L)`. The symbol of `S₋ₖ₋₂|0⟩` is the jet coordinate `Ω⁽ᵏ⁾` of the
quadratic Casimir element `Ω` of `S(L)`
(`TauCeti.CurrentAlgebra.exists_symbol_sugawaraCenterState_eq_jetCoord`); for nontrivial `L` these
jet coordinates are algebraically independent, which gives injectivity. The symbol of a central
state is invariant under the formal
currents `L⟦u⟧`. If every such invariant is a polynomial in the `Ω⁽ᵏ⁾`, as is the case for `𝔰𝔩₂`
(`TauCeti.currentInvariants_sl_two_eq_adjoin`), then by induction on the degree every central state
is a polynomial in the states `S₋ₖ₋₂|0⟩`
(`TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom_surjective_of_currentInvariants_le`).

Both steps are instances of the general statements on symbols of central elements in
`TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Symbol` and
`TauCeti.Algebra.Lie.Current.OrderQuotient.Symbol`, applied to the algebra of the endomorphisms of
`V` that commute with the action of `𝔷(V)`, and to its left ideal of the endomorphisms that kill the
vacuum. This algebra contains the action of `U(ĝ)` (`TauCeti.CurrentAlgebra.centerEndAction`), and
its center contains the action of `𝔷(V)` (`TauCeti.FormalVertexAxioms.centerEndHom`). The same
statements, applied to the completed enveloping algebra in
`TauCeti.Algebra.Lie.Current.JetSymbol.Basic`, give the center of that algebra in
`TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel`.

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraCenterState`: the central states `S₋ₖ₋₂|0⟩`.
* `TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom`: the homomorphism `xₖ ↦ S₋ₖ₋₂|0⟩` from the
  polynomial ring to the center.
* `TauCeti.CurrentAlgebra.slTwoVacuumCenterEquiv`: for `𝔰𝔩₂` it is an isomorphism.

## Main results

* `TauCeti.CurrentAlgebra.centerDerivation_sugawaraCenterState`: translation sends `S₋ₖ₋₂|0⟩` to
  `(k + 1) S₋ₖ₋₃|0⟩`, so that `Tᵏ S = k! S₋ₖ₋₂|0⟩`
  (`TauCeti.CurrentAlgebra.iterate_centerDerivation_sugawaraCenterState_zero`).
* `TauCeti.CurrentAlgebra.coe_sugawaraCenterState_mem_vacuumDegreePiece`: the state `S₋ₖ₋₂|0⟩` has
  weight `k + 2`.
* `TauCeti.CurrentAlgebra.exists_symbol_sugawaraCenterState_eq_jetCoord`: the state `S₋ₖ₋₂|0⟩` is
  `w|0⟩` for an element `w` of `U(ĝ)` of filtration degree two with symbol `Ω⁽ᵏ⁾`.
* `TauCeti.CurrentAlgebra.centerDerivation_sugawaraVacuumCenterHom`: the homomorphism intertwines
  the derivation `xₖ ↦ (k + 1) xₖ₊₁` with translation.
* `TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom_injective`: for nontrivial `L` the states
  `S₋ₖ₋₂|0⟩` are algebraically independent.
* `TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom_surjective_of_currentInvariants_le`: they
  generate the center if the jet coordinates of the Casimir element generate the invariants on
  arcs.
* `TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom_bijective_of_lieEquiv_slTwo`: the homomorphism is
  bijective for every Lie algebra isomorphic to `𝔰𝔩₂`.
* `TauCeti.CurrentAlgebra.lift_sugawaraCenterState_zero`: substitution of the Segal--Sugawara
  state in differential polynomials is the homomorphism after the change of coordinates
  `y⁽ᵏ⁾ ↦ k! xₖ`.
* `TauCeti.CurrentAlgebra.lift_sugawaraCenterState_zero_bijective_of_lieEquiv_slTwo`: for every
  Lie algebra isomorphic to `𝔰𝔩₂` the center is the free differential algebra on the
  Segal--Sugawara state.

## References

* B. Feigin and E. Frenkel, *Affine Kac--Moody algebras at the critical level and Gelfand--Dikii
  algebras*, Infinite Analysis, Adv. Ser. Math. Phys. 16 (1992), 197--215.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.3
  for the center of the vertex algebra and its symbols, §3.4 for invariants on jets, §3.5 for
  the center in the case of `𝔰𝔩₂`, and §4.3 for the center at the critical level in general.
-/

public section

noncomputable section

open scoped VertexOperator
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra MvPolynomial VertexOperator
open LieAlgebra.ofTwoCocycle (centralElement)

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

-- Nondegeneracy already supplies finiteness; keep this instance local to this file.
attribute [local instance] TauCeti.finite_of_isKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "E" => LieAlgebra.ofTwoCocycle c
local notation "B" => orderExtensionLieSubalgebra Φ hΦ hΦs
local notation "V" => VacuumModule Φ hΦ hΦs a
local notation "hV" => smoothModules_natCast_vacuumModule Φ hΦ hΦs a
local notation "𝔷" => FormalVertexAxioms.center (vacuumFormalVertexAxioms Φ hΦ hΦs a)
-- the left ideal of the endomorphisms of the vacuum module over its center that kill the vacuum
local notation "𝔞" => Ideal.torsionOf (Module.End 𝔷 V) V (vacuum Φ hΦ hΦs a)

/-! ### The central states -/

section States

variable [LieAlgebra.IsKilling K L]

variable (h : (2 * a) • Φ = killingForm K L)

/-- **The central states `S₋ₖ₋₂|0⟩`** of the affine vertex algebra at the critical level
`2 a Φ = κ_L`, for the Segal--Sugawara modes `Sₙ`. The state of index `0` is the quadratic
Segal--Sugawara state, and the state of index `k` is its `k`-th divided derivative `Tᵏ S / k!`. -/
def sugawaraCenterState (k : ℕ) : 𝔷 :=
  ⟨centerToModuleEnd hV (criticalSugawaraMode hΦ hΦs h (-(k : ℤ) - 2)) (vacuum Φ hΦ hΦs a),
    centerToModuleEnd_vacuum_mem_center Φ hΦ hΦs a _⟩

/-- The underlying state of `sugawaraCenterState h k` is `S₋ₖ₋₂|0⟩`. -/
theorem coe_sugawaraCenterState (k : ℕ) :
    (sugawaraCenterState (hΦ := hΦ) (hΦs := hΦs) h k : V) =
      ModuleTower.limSmul hV (sugawaraMode Φ hΦ hΦs a (-(k : ℤ) - 2)) (vacuum Φ hΦ hΦs a) := by
  rw [sugawaraCenterState, Subtype.coe_mk, centerToModuleEnd_apply, coe_criticalSugawaraMode]

/-- The central state of index `0` is the quadratic Segal--Sugawara state `S₋₂|0⟩`. -/
@[simp]
theorem coe_sugawaraCenterState_zero :
    (sugawaraCenterState (hΦ := hΦ) (hΦs := hΦs) h 0 : V) = sugawaraVacuum Φ hΦ hΦs a := by
  rw [coe_sugawaraCenterState, sugawaraVacuum_def]
  simp

/-- The central states are the coefficients of the field of the quadratic Segal--Sugawara state
applied to the vacuum: `S₋ₖ₋₂|0⟩ = S₍₋ₖ₋₁₎|0⟩`. -/
theorem coe_sugawaraCenterState_eq_ncoeff (k : ℕ) :
    (sugawaraCenterState (hΦ := hΦ) (hΦs := hΦs) h k : V) =
      (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field (sugawaraVacuum Φ hΦ hΦs a))[[-(k : ℤ) - 1]])
        (vacuumFormalVertexAxioms Φ hΦ hΦs a).vacuum := by
  rw [coe_sugawaraCenterState, vacuumFormalVertexAxioms_vacuum,
    ← ncoeff_vacuumFormalVertexAxioms_field_sugawaraVacuum_apply_eq_limSmul,
    show (-(k : ℤ) - 2 + 1) = -k - 1 by ring]

/-- **The central state `S₋ₖ₋₂|0⟩` has weight `k + 2`** for the grading of the vacuum module by
creation degree (`TauCeti.CurrentAlgebra.vacuumDegreePiece`), in which `x₋ₙ` raises the degree by
`n`. -/
theorem coe_sugawaraCenterState_mem_vacuumDegreePiece (k : ℕ) :
    (sugawaraCenterState (hΦ := hΦ) (hΦs := hΦs) h k : V) ∈
      vacuumDegreePiece Φ hΦ hΦs a (k + 2) := by
  have hS : sugawaraVacuum Φ hΦ hΦs a ∈ vacuumDegreePiece Φ hΦ hΦs a 2 := by
    rw [vacuumDegreePiece_eq_eigenspace, Nat.cast_ofNat]
    exact sugawaraVacuum_mem_eigenspace_vacuumDegreeOperator
  rw [← vacuumGradedFormalVertexAxioms_grading] at hS ⊢
  rw [coe_sugawaraCenterState_eq_ncoeff, ← vacuumGradedFormalVertexAxioms_toFormalVertexAxioms]
  exact (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).ncoeff_field_apply_mem_grading hS
    (vacuumGradedFormalVertexAxioms Φ hΦ hΦs a).vacuum_mem_grading_zero (by push_cast; ring)

/-- **The central states are the divided derivatives of the Segal--Sugawara state**:
translation sends `S₋ₖ₋₂|0⟩` to `(k + 1) S₋ₖ₋₃|0⟩`. -/
@[simp]
theorem centerDerivation_sugawaraCenterState (k : ℕ) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        (sugawaraCenterState (hΦ := hΦ) (hΦs := hΦs) h k) =
      (k + 1) • sugawaraCenterState h (k + 1) := by
  refine Subtype.ext ?_
  rw [FormalVertexAxioms.coe_centerDerivation_apply, coe_sugawaraCenterState_eq_ncoeff,
    FormalVertexAxioms.translation_ncoeff_apply_vacuum, AddSubmonoidClass.coe_nsmul,
    coe_sugawaraCenterState_eq_ncoeff, ← natCast_zsmul,
    show -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    show -(k : ℤ) - 1 - 1 = -((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring]

/-- The iterated translates of the quadratic Segal--Sugawara state: `Tᵏ S₋₂|0⟩ = k! S₋ₖ₋₂|0⟩`. -/
@[simp]
theorem iterate_centerDerivation_sugawaraCenterState_zero (k : ℕ) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation^[k]
        (sugawaraCenterState (hΦ := hΦ) (hΦs := hΦs) h 0) =
      k.factorial • sugawaraCenterState h k := by
  refine Subtype.ext ?_
  have hsemi : Function.Semiconj (Subtype.val : 𝔷 → V)
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).translation :=
    FormalVertexAxioms.coe_centerDerivation_apply _
  rw [(hsemi.iterate_right k).eq, coe_sugawaraCenterState_zero, AddSubmonoidClass.coe_nsmul,
    coe_sugawaraCenterState_eq_ncoeff, FormalVertexAxioms.factorial_smul_ncoeff_field_apply_vacuum,
    pow_apply_eq_iterate]

end States

/-! ### The symbols of the central states -/

section Symbols

variable [LieAlgebra.IsKilling K L] (h : (2 * a) • Φ = killingForm K L)

/-- **The symbols of the central states.** The state `S₋ₖ₋₂|0⟩` is `w|0⟩` for an element `w` of
`U(ĝ)` of filtration degree two whose symbol, read in the arc algebra of `S(L)`, is the jet
coordinate `Ω⁽ᵏ⁾` of the quadratic Casimir element `Ω`. -/
theorem exists_symbol_sugawaraCenterState_eq_jetCoord (k : ℕ) :
    ∃ w : pbwFiltration K E 2,
      CentralQuotient.mk (centralElement c) a (w : UniversalEnvelopingAlgebra K E) •
          vacuum Φ hΦ hΦs a = sugawaraCenterState h k ∧
        orderExtensionArcEquiv Φ hΦ hΦs 0
            (SymmetricAlgebra.map K (B 0).toSubmodule.mkQ (pbwSymbol K E 2 w)) =
          jetCoord K ⊤ (symmetricCasimir K L) k := by
  obtain ⟨w, hw, hsymb⟩ := exists_symbol_sugawaraMode_eq_jetCoord Φ hΦ hΦs a
    (n := -(k : ℤ) - 2) (N := 0) (by simp)
  refine ⟨w, ?_, hsymb.trans (congrArg _ (by omega))⟩
  rw [mem_completedOrderLeftIdeal, map_sub, limπ_toCompletedEnveloping, sub_eq_zero] at hw
  rw [coe_sugawaraCenterState]
  exact (ModuleTower.limSmul_eq_smul hV _
    (fun _ hu ↦ smul_vacuum_eq_zero_of_mem_orderLeftIdeal (Nat.cast_nonneg 0) hu) hw.symm).symm

/-- The symbols of the central states, for the endomorphisms of the vacuum module over its center:
the action of `S₋ₖ₋₂|0⟩` and the action of the element `w` of `U(ĝ)` differ by an endomorphism
that kills the vacuum. -/
private theorem exists_symbol_centerEndHom_sugawaraCenterState_eq_jetCoord (k : ℕ) :
    ∃ w : pbwFiltration K E 2,
      ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerEndHom (sugawaraCenterState h k) :
          Module.End 𝔷 V) - centerEndAction Φ hΦ hΦs a w ∈ 𝔞 ∧
        orderExtensionArcEquiv Φ hΦ hΦs 0
            (SymmetricAlgebra.map K (B 0).toSubmodule.mkQ (pbwSymbol K E 2 w)) =
          jetCoord K ⊤ (symmetricCasimir K L) k := by
  obtain ⟨w, hw, hsymb⟩ :=
    exists_symbol_sugawaraCenterState_eq_jetCoord (hΦ := hΦ) (hΦs := hΦs) h k
  exact ⟨w, (centerEndHom_vacuumFormalVertexAxioms_sub_mem_torsionOf_vacuum_iff Φ hΦ hΦs a).2
    ((centerEndAction_apply Φ hΦ hΦs a _ _).trans hw), hsymb⟩

end Symbols

/-! ### Free generation -/

section Generation

variable [LieAlgebra.IsKilling K L]

variable (h : (2 * a) • Φ = killingForm K L)

/-- **The homomorphism to the center of the affine vertex algebra defined by the Segal--Sugawara
state.** At the critical level `2 a Φ = κ_L`, the homomorphism from the polynomial ring
`K[x₀, x₁, …]` to the center of the affine vertex algebra, with its product `u₍₋₁₎ v`, sending the
variable `xₖ` to the state `S₋ₖ₋₂|0⟩`, the `k`-th divided derivative of the quadratic
Segal--Sugawara state. -/
def sugawaraVacuumCenterHom : MvPolynomial ℕ K →ₐ[K] 𝔷 :=
  aeval (sugawaraCenterState h)

/-- The defining formula of `sugawaraVacuumCenterHom`. -/
theorem sugawaraVacuumCenterHom_def :
    sugawaraVacuumCenterHom (hΦ := hΦ) (hΦs := hΦs) h = aeval (sugawaraCenterState h) :=
  (rfl)

/-- The variable `xₖ` goes to the central state `S₋ₖ₋₂|0⟩`. -/
@[simp]
theorem sugawaraVacuumCenterHom_X (k : ℕ) :
    sugawaraVacuumCenterHom (hΦ := hΦ) (hΦs := hΦs) h (X k) = sugawaraCenterState h k := by
  rw [sugawaraVacuumCenterHom_def, aeval_X]

/-- **The homomorphism is one of differential algebras**: it intertwines the derivation
`xₖ ↦ (k + 1) xₖ₊₁` of the polynomial ring with the translation operator on the center. -/
theorem centerDerivation_sugawaraVacuumCenterHom (p : MvPolynomial ℕ K) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation (sugawaraVacuumCenterHom h p) =
      sugawaraVacuumCenterHom h
        (mkDerivation K (fun k : ℕ ↦ (k + 1) • (X (k + 1) : MvPolynomial ℕ K)) p) := by
  have key : (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation.toLinearMap ∘ₗ
        (sugawaraVacuumCenterHom h).toLinearMap =
      (sugawaraVacuumCenterHom h).toLinearMap ∘ₗ
        (mkDerivation K fun k : ℕ ↦ (k + 1) • (X (k + 1) : MvPolynomial ℕ K)).toLinearMap := by
    refine eq_of_twistedLeibniz_of_adjoin_eq_top (sugawaraVacuumCenterHom h)
      (sugawaraVacuumCenterHom h) (fun p q ↦ ?_) (fun p q ↦ ?_) adjoin_range_X
      (Set.forall_mem_range.2 fun k ↦ ?_)
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe, map_mul,
        Derivation.leibniz, smul_eq_mul]
      rw [mul_comm (sugawaraVacuumCenterHom h q)]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe, map_mul,
        Derivation.leibniz, smul_eq_mul, map_add]
      rw [mul_comm (sugawaraVacuumCenterHom h q)]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
        sugawaraVacuumCenterHom_X, centerDerivation_sugawaraCenterState, mkDerivation_X, map_nsmul]
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe] using
    LinearMap.congr_fun key p

/-- **Substitution of the Segal--Sugawara state in differential polynomials.** Substituting the
Segal--Sugawara state `S = S₋₂|0⟩` for the indeterminate `y` of the differential polynomials, with
the translation operator as the derivation of the center, is the homomorphism `xₖ ↦ S₋ₖ₋₂|0⟩` after
the change of coordinates `y⁽ᵏ⁾ ↦ k! xₖ`. This change of coordinates is the substitution of `x₀` in
the polynomial ring with the derivation `xₖ ↦ (k + 1) xₖ₊₁`, and it is bijective by
`TauCeti.DifferentialPolynomial.lift_bijective_of_forall_eq_succ_nsmul_X`. -/
theorem lift_sugawaraCenterState_zero :
    DifferentialPolynomial.lift (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        (fun _ : Unit ↦ sugawaraCenterState h 0) =
      (sugawaraVacuumCenterHom h).comp (DifferentialPolynomial.lift
        (mkDerivation K fun k : ℕ ↦ (k + 1) • (X (k + 1) : MvPolynomial ℕ K)) fun _ ↦ X 0) :=
  (DifferentialPolynomial.eq_lift
    (fun P ↦ by simp [centerDerivation_sugawaraVacuumCenterHom]) (fun _ ↦ by simp)).symm

/-- A polynomial in the central states acts on the vacuum module as its value in the center. -/
private theorem aeval_centerEndHom_sugawaraCenterState (p : MvPolynomial ℕ K) :
    aeval (fun k ↦ (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerEndHom (sugawaraCenterState h k)) p =
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerEndHom (sugawaraVacuumCenterHom h p) := by
  rw [sugawaraVacuumCenterHom_def, ← comp_aeval_apply]

/-- **The Segal--Sugawara state and its derivatives are algebraically independent.** At the
critical level, for nontrivial `L`, the homomorphism `xₖ ↦ S₋ₖ₋₂|0⟩` from the polynomial ring to
the center of the affine vertex algebra is injective. -/
theorem sugawaraVacuumCenterHom_injective [Nontrivial L] :
    Function.Injective (sugawaraVacuumCenterHom (hΦ := hΦ) (hΦs := hΦs) h) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
  choose w hw hsymb using
    exists_symbol_centerEndHom_sugawaraCenterState_eq_jetCoord (hΦ := hΦ) (hΦs := hΦs) h
  refine (LieCharacter.aeval_mem_iff_eq_zero_of_algebraicIndependent (orderCharacter Φ hΦ hΦs a 0)
    (f := centerEndAction Φ hΦ hΦs a) (I := 𝔞)
    (fun _ ↦ (centerEndAction_mem_torsionOf_vacuum_iff Φ hΦ hΦs a).1) _ (fun _ ↦ 2) w hw
    (.of_comp (orderExtensionArcEquiv Φ hΦ hΦs 0).toAlgHom ?_)).1 ?_
  · convert algebraicIndependent_jetCoord_symmetricCasimir K L using 1
    exact funext hsymb
  · rwa [aeval_centerEndHom_sugawaraCenterState,
      centerEndHom_vacuumFormalVertexAxioms_mem_torsionOf_vacuum_iff]

/-- **Generation of the center from invariants on arcs.** At the critical level, if every function
on the arcs of `L*` invariant under the formal currents is a polynomial in the jet coordinates of
the quadratic Casimir element, then the Segal--Sugawara state and its derivatives generate the
center of the affine vertex algebra. -/
theorem sugawaraVacuumCenterHom_surjective_of_currentInvariants_le
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range (jetCoord K ⊤ (symmetricCasimir K L)))) :
    Function.Surjective (sugawaraVacuumCenterHom (hΦ := hΦ) (hΦs := hΦs) h) := by
  intro z
  choose w hw hsymb using
    exists_symbol_centerEndHom_sugawaraCenterState_eq_jetCoord (hΦ := hΦ) (hΦs := hΦs) h
  obtain ⟨b, hb⟩ := exists_smul_vacuum_eq (z : V)
  obtain ⟨u, rfl⟩ := CentralQuotient.mk_surjective (centralElement c) a b
  -- the symbols `Ω⁽ᵏ⁾` of the central states generate the invariants on arcs
  obtain ⟨p, hp⟩ := exists_sub_aeval_mem_of_currentInvariants_le
    (f := centerEndAction Φ hΦ hΦs a) (I := 𝔞)
    (fun _ ↦ centerEndAction_mem_torsionOf_vacuum_iff Φ hΦ hΦs a)
    (fun m x φ _ ↦ mul_centerEndAction_mem_torsionOf_vacuum Φ hΦ hΦs a
      (single_tmul_mem_orderSubmodule K L (Int.natCast_nonneg m) 1 x) φ)
    (fun k ↦ (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerEndHom (sugawaraCenterState h k))
    (fun _ ↦ 2) w hw
    (hL.trans_eq (congrArg (fun s ↦ Algebra.adjoin K (Set.range s))
      (funext fun k ↦ (hsymb k).symm)))
    ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerEndHom z) (u := u)
    ((centerEndHom_vacuumFormalVertexAxioms_sub_mem_torsionOf_vacuum_iff Φ hΦ hΦs a).2
      ((centerEndAction_apply Φ hΦ hΦs a _ _).trans hb))
  refine ⟨p, (sub_eq_zero.1 ?_).symm⟩
  rwa [aeval_centerEndHom_sugawaraCenterState, ← map_sub,
    centerEndHom_vacuumFormalVertexAxioms_mem_torsionOf_vacuum_iff] at hp

/-- **The center of the affine vertex algebra of `𝔰𝔩₂` at the critical level.** For every Lie
algebra isomorphic to `𝔰𝔩₂`, in characteristic zero, the homomorphism `xₖ ↦ S₋ₖ₋₂|0⟩` from the
polynomial ring to the center of the affine vertex algebra at the critical level is bijective. -/
theorem sugawaraVacuumCenterHom_bijective_of_lieEquiv_slTwo
    (e : L ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    Function.Bijective (sugawaraVacuumCenterHom (hΦ := hΦ) (hΦs := hΦs) h) :=
  have : Nontrivial L := e.symm.injective.nontrivial
  ⟨sugawaraVacuumCenterHom_injective h,
    sugawaraVacuumCenterHom_surjective_of_currentInvariants_le h <|
      e.currentInvariants_le_adjoin_jetCoord_symmetricCasimir
        (currentInvariants_sl_two_eq_adjoin K).le⟩

/-- **The center of the affine vertex algebra of `𝔰𝔩₂` at the critical level is the free
differential algebra on the Segal--Sugawara state.** For every Lie algebra isomorphic to `𝔰𝔩₂`, in
characteristic zero, substituting the Segal--Sugawara state `S₋₂|0⟩` for the indeterminate of the
differential polynomials, with the translation operator as the derivation of the center, is
bijective. So for every commutative algebra `B` with a derivation `D` and every `b : B` there is
exactly one homomorphism from the center to `B` that intertwines the translation operator with `D`
and sends `S₋₂|0⟩` to `b`: the composite of the inverse with
`TauCeti.DifferentialPolynomial.lift D fun _ ↦ b`. -/
theorem lift_sugawaraCenterState_zero_bijective_of_lieEquiv_slTwo
    (e : L ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    Function.Bijective (DifferentialPolynomial.lift
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
      fun _ : Unit ↦ sugawaraCenterState h 0) := by
  -- the indeterminate `xₖ` is the divided derivative of order `k` of `x₀`
  have hdiv := DifferentialPolynomial.lift_bijective_of_forall_eq_succ_nsmul_X
    (IsUnit.natCast_factorial_of_algebra ℚ)
    (δ := mkDerivation K fun k : ℕ ↦ (k + 1) • (X (k + 1) : MvPolynomial ℕ K))
    (Equiv.punitProd ℕ) fun p ↦ by
      rw [Equiv.punitProd_apply, Equiv.punitProd_apply, mkDerivation_X]
  simp only [Equiv.punitProd_apply] at hdiv
  rw [lift_sugawaraCenterState_zero, AlgHom.coe_comp]
  exact (sugawaraVacuumCenterHom_bijective_of_lieEquiv_slTwo h e).comp hdiv

end Generation

/-! ### The case of `sl₂` -/

section SlTwo

open LieAlgebra.SpecialLinear (sl)

variable {K : Type*} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K (sl (Fin 2) K)}
  {hΦ : Φ.lieInvariant (sl (Fin 2) K)} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K (sl (Fin 2) K))

/-- **The Feigin--Frenkel theorem for the vacuum module of `𝔰𝔩₂`**: at the critical level the
center of the affine vertex algebra of `𝔰𝔩₂` is the polynomial ring on the Segal--Sugawara state
`S₋₂|0⟩` and its divided derivatives `S₋ₖ₋₂|0⟩ = Tᵏ S₋₂|0⟩ / k!`. In other words it is freely
generated by the Segal--Sugawara state as a commutative differential algebra: the isomorphism
intertwines the derivation `xₖ ↦ (k + 1) xₖ₊₁` with the translation operator
(`TauCeti.CurrentAlgebra.centerDerivation_slTwoVacuumCenterEquiv`). The universal property, in terms
of `TauCeti.DifferentialPolynomial.lift`, is
`TauCeti.CurrentAlgebra.lift_sugawaraCenterState_zero_bijective_of_lieEquiv_slTwo`.
-/
def slTwoVacuumCenterEquiv :
    MvPolynomial ℕ K ≃ₐ[K] (vacuumFormalVertexAxioms Φ hΦ hΦs a).center :=
  AlgEquiv.ofBijective (sugawaraVacuumCenterHom h)
    (sugawaraVacuumCenterHom_bijective_of_lieEquiv_slTwo h .refl)

/-- The isomorphism is `TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom`. -/
theorem slTwoVacuumCenterEquiv_apply (p : MvPolynomial ℕ K) :
    slTwoVacuumCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h p = sugawaraVacuumCenterHom h p := by
  rw [slTwoVacuumCenterEquiv, AlgEquiv.ofBijective_apply]

/-- **The generator law**: the isomorphism sends the variable `xₖ` to the state `S₋ₖ₋₂|0⟩`. -/
@[simp]
theorem slTwoVacuumCenterEquiv_X (k : ℕ) :
    slTwoVacuumCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h (X k) = sugawaraCenterState h k := by
  rw [slTwoVacuumCenterEquiv_apply, sugawaraVacuumCenterHom_X]

/-- The inverse isomorphism sends the state `S₋ₖ₋₂|0⟩` to the variable `xₖ`. -/
@[simp]
theorem slTwoVacuumCenterEquiv_symm_sugawaraCenterState (k : ℕ) :
    (slTwoVacuumCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h).symm (sugawaraCenterState h k) = X k := by
  rw [AlgEquiv.symm_apply_eq, slTwoVacuumCenterEquiv_X]

/-- The inverse isomorphism undoes `TauCeti.CurrentAlgebra.sugawaraVacuumCenterHom`. -/
@[simp]
theorem slTwoVacuumCenterEquiv_symm_sugawaraVacuumCenterHom (p : MvPolynomial ℕ K) :
    (slTwoVacuumCenterEquiv (hΦ := hΦ) (hΦs := hΦs) h).symm (sugawaraVacuumCenterHom h p) = p := by
  rw [← slTwoVacuumCenterEquiv_apply, AlgEquiv.symm_apply_apply]

/-- **The isomorphism is one of differential algebras**: it intertwines the derivation
`xₖ ↦ (k + 1) xₖ₊₁` of the polynomial ring with the translation operator on the center. -/
theorem centerDerivation_slTwoVacuumCenterEquiv (p : MvPolynomial ℕ K) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation (slTwoVacuumCenterEquiv h p) =
      slTwoVacuumCenterEquiv h
        (mkDerivation K (fun k : ℕ ↦ (k + 1) • (X (k + 1) : MvPolynomial ℕ K)) p) := by
  rw [slTwoVacuumCenterEquiv_apply, slTwoVacuumCenterEquiv_apply,
    centerDerivation_sugawaraVacuumCenterHom]

end SlTwo

end TauCeti.CurrentAlgebra
