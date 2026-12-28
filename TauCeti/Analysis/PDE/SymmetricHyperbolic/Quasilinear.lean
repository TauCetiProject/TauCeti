/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.PDE.SymmetricHyperbolic.Symbol
import TauCeti.Data.Set.Function

/-!
# Quasilinear symmetric hyperbolic systems

Here the coefficients depend smoothly on the state. The principal part
`A⁰(u) T(1, 0) + Σᵢ Aⁱ(u) T(0, eᵢ)` of a state `u` and a spacetime derivative `T` is the left side
of the system, and it is smooth in `(u, T)` over the admissible states. A classical solution takes
values in the admissible open region and its principal part equals the source, with derivatives
within its spacetime domain. The principal symbol pairs the time and spatial coefficient matrices
with a covector. A round cone dominates at a state when every covector in its dual cone gives a
positive semidefinite symbol. Domination is monotone under cone enlargement and closed in the
admissible state space for fixed cone parameters. Cone domination bounds the propagation speeds of
the system, which the domain of dependence and energy estimates of the local theory rely on.

See Friedrichs, *Symmetric hyperbolic linear differential equations* (1954), and
Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space Variables*,
Chapter 2, §2.1.
-/

public section

open Set Matrix ContinuousLinearMap
open scoped ContDiff Matrix.Norms.Elementwise

namespace TauCeti

/-- A first-order quasilinear system with smooth symmetric coefficients and a positive definite
time coefficient on its open state region. The coefficients and source vanish off that region,
so a system is determined by its values there. -/
structure QuasilinearSystem (n N : ℕ) where
  /-- Admissible states. -/
  domain : Set (EuclideanSpace ℝ (Fin N))
  /-- The admissible states form an open set. -/
  isOpen_domain : IsOpen domain
  /-- Coefficient of the time derivative. -/
  timeCoefficient : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ
  /-- Coefficients of the spatial derivatives in the Euclidean basis. -/
  spaceCoefficient : Fin n → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ
  /-- Lower-order source at a state. -/
  source : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- The time coefficient is smooth on the state domain. -/
  contDiffOn_timeCoefficient : ContDiffOn ℝ ∞ timeCoefficient domain
  /-- Each spatial coefficient is smooth on the state domain. -/
  contDiffOn_spaceCoefficient : ∀ i, ContDiffOn ℝ ∞ (spaceCoefficient i) domain
  /-- The source is smooth on the state domain. -/
  contDiffOn_source : ContDiffOn ℝ ∞ source domain
  /-- The time coefficient is positive definite at each admissible state. -/
  posDef_timeCoefficient : ∀ u ∈ domain, (timeCoefficient u).PosDef
  /-- Each spatial coefficient is symmetric at each admissible state. -/
  isHermitian_spaceCoefficient : ∀ i u, u ∈ domain → (spaceCoefficient i u).IsHermitian
  /-- The time coefficient vanishes at inadmissible states. -/
  timeCoefficient_of_notMem : ∀ u ∉ domain, timeCoefficient u = 0
  /-- Each spatial coefficient vanishes at inadmissible states. -/
  spaceCoefficient_of_notMem : ∀ i, ∀ u ∉ domain, spaceCoefficient i u = 0
  /-- The source vanishes at inadmissible states. -/
  source_of_notMem : ∀ u ∉ domain, source u = 0

namespace QuasilinearSystem

variable {n N : ℕ} (Q : QuasilinearSystem n N)

/-- Two systems are equal when they have the same admissible states and their coefficients and
sources agree on those states. -/
@[ext (iff := false)]
theorem ext {Q Q' : QuasilinearSystem n N} (hdomain : Q.domain = Q'.domain)
    (htime : EqOn Q.timeCoefficient Q'.timeCoefficient Q.domain)
    (hspace : ∀ i, EqOn (Q.spaceCoefficient i) (Q'.spaceCoefficient i) Q.domain)
    (hsource : EqOn Q.source Q'.source Q.domain) : Q = Q' := by
  have hA : Q.timeCoefficient = Q'.timeCoefficient :=
    htime.eq_of_notMem Q.timeCoefficient_of_notMem
      fun u hu ↦ Q'.timeCoefficient_of_notMem u (hdomain ▸ hu)
  have hB : Q.spaceCoefficient = Q'.spaceCoefficient := funext fun i ↦
    (hspace i).eq_of_notMem (Q.spaceCoefficient_of_notMem i)
      fun u hu ↦ Q'.spaceCoefficient_of_notMem i u (hdomain ▸ hu)
  have hF : Q.source = Q'.source :=
    hsource.eq_of_notMem Q.source_of_notMem
      fun u hu ↦ Q'.source_of_notMem u (hdomain ▸ hu)
  cases Q
  cases Q'
  subst hdomain hA hB hF
  rfl

/-- The left side `A⁰(u) T(1, 0) + Σᵢ Aⁱ(u) T(0, eᵢ)` of the system at a state `u`, for a
spacetime derivative `T`. -/
noncomputable def principalPart (u : EuclideanSpace ℝ (Fin N))
    (T : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Q.timeCoefficient u *ᵥ (T (1, 0)).ofLp +
    ∑ i, Q.spaceCoefficient i u *ᵥ (T (0, EuclideanSpace.single i 1)).ofLp)

/-- The components of the principal part of the system. -/
theorem ofLp_principalPart (u : EuclideanSpace ℝ (Fin N))
    (T : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    (Q.principalPart u T).ofLp = Q.timeCoefficient u *ᵥ (T (1, 0)).ofLp +
      ∑ i, Q.spaceCoefficient i u *ᵥ (T (0, EuclideanSpace.single i 1)).ofLp := (rfl)

/-- The principal part of the zero spacetime derivative vanishes. -/
@[simp]
theorem principalPart_zero (u : EuclideanSpace ℝ (Fin N)) :
    Q.principalPart u 0 = 0 := by
  refine WithLp.ofLp_injective 2 ?_
  simp [ofLp_principalPart]

/-- The principal part of a sum of spacetime derivatives. -/
@[simp]
theorem principalPart_add (u : EuclideanSpace ℝ (Fin N))
    (T T' : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Q.principalPart u (T + T') = Q.principalPart u T + Q.principalPart u T' := by
  refine WithLp.ofLp_injective 2 ?_
  simp only [ofLp_principalPart, WithLp.ofLp_add, add_apply, mulVec_add,
    Finset.sum_add_distrib]
  abel

/-- The principal part commutes with scalar multiplication of spacetime derivatives. -/
@[simp]
theorem principalPart_smul (u : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (T : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Q.principalPart u (r • T) = r • Q.principalPart u T := by
  refine WithLp.ofLp_injective 2 ?_
  simp only [ofLp_principalPart, WithLp.ofLp_smul, smul_apply, mulVec_smul, Finset.smul_sum,
    smul_add]

/-- The principal part of a negated spacetime derivative. -/
@[simp]
theorem principalPart_neg (u : EuclideanSpace ℝ (Fin N))
    (T : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Q.principalPart u (-T) = -Q.principalPart u T := by
  refine WithLp.ofLp_injective 2 ?_
  simp only [ofLp_principalPart, WithLp.ofLp_neg, neg_apply, mulVec_neg, Finset.sum_neg_distrib,
    neg_add]

/-- The principal part of a difference of spacetime derivatives. -/
@[simp]
theorem principalPart_sub (u : EuclideanSpace ℝ (Fin N))
    (T T' : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Q.principalPart u (T - T') = Q.principalPart u T - Q.principalPart u T' := by
  refine WithLp.ofLp_injective 2 ?_
  simp only [ofLp_principalPart, WithLp.ofLp_sub, sub_apply, mulVec_sub,
    Finset.sum_sub_distrib]
  abel

/-- A continuously differentiable field satisfies the first-order system on its region.
All derivatives are taken within that region. At each of its points the tangent cone of the
region spans the ambient spacetime, so these derivatives are determined by the field. -/
structure IsClassicalSolution (D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) : Prop where
  /-- At each point of the spacetime region its tangent cone spans the ambient spacetime, so
  derivatives within the region are unique. -/
  uniqueDiffOn : UniqueDiffOn ℝ D
  /-- The state field is continuously differentiable on the spacetime region. -/
  contDiffOn_state : ContDiffOn ℝ 1 U D
  /-- The state field takes admissible values. -/
  mapsTo_state : MapsTo U D Q.domain
  /-- Time and spatial derivatives satisfy the quasilinear first-order system at each point. -/
  equation : ∀ z ∈ D, Q.principalPart (U z) (fderivWithin ℝ U D z) = Q.source (U z)

variable {Q} in
/-- A classical solution on `D` is a classical solution on every uniquely differentiable subset of
`D`: derivatives within the subset are those within `D`. -/
theorem IsClassicalSolution.mono {D D' : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} (hU : Q.IsClassicalSolution D U)
    (hD' : D' ⊆ D) (hu : UniqueDiffOn ℝ D') : Q.IsClassicalSolution D' U where
  uniqueDiffOn := hu
  contDiffOn_state := hU.contDiffOn_state.mono hD'
  mapsTo_state := hU.mapsTo_state.mono_left hD'
  equation z hz := by
    rw [fderivWithin_subset hD' (hu z hz)
      (hU.contDiffOn_state.differentiableOn one_ne_zero z (hD' hz))]
    exact hU.equation z (hD' hz)

/-- The time coefficient is continuous on the admissible states. -/
theorem continuousOn_timeCoefficient : ContinuousOn Q.timeCoefficient Q.domain :=
  Q.contDiffOn_timeCoefficient.continuousOn

/-- Each spatial coefficient is continuous on the admissible states. -/
theorem continuousOn_spaceCoefficient (i : Fin n) :
    ContinuousOn (Q.spaceCoefficient i) Q.domain :=
  (Q.contDiffOn_spaceCoefficient i).continuousOn

/-- The principal part is smooth in the state and the spacetime derivative. -/
theorem contDiffOn_principalPart :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin N) ×
      ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        Q.principalPart p.1 p.2) (Q.domain ×ˢ univ) := by
  have hT (y : ℝ × EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin N) ×
        ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦ (p.2 y).ofLp) :=
    (PiLp.contDiff_ofLp (p := 2)).comp (contDiff_snd.clm_apply contDiff_const)
  refine (PiLp.contDiff_toLp (p := 2)).comp_contDiffOn (ContDiffOn.add ?_
    (ContDiffOn.sum fun i _ ↦ ?_))
  · exact (Q.contDiffOn_timeCoefficient.comp contDiffOn_fst fun _ h ↦
      (mem_prod.1 h).1).matrix_mulVec (hT _).contDiffOn
  · exact ((Q.contDiffOn_spaceCoefficient i).comp contDiffOn_fst fun _ h ↦
      (mem_prod.1 h).1).matrix_mulVec (hT _).contDiffOn

/-- The principal symbol evaluated at a continuous spacetime covector. -/
noncomputable def symbol (U : EuclideanSpace ℝ (Fin N))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  firstOrderSymbol (Q.timeCoefficient U) (fun i ↦ Q.spaceCoefficient i U) ζ

/-- Evaluate the principal symbol using the time and spatial components of its covector. -/
theorem symbol_apply (U : EuclideanSpace ℝ (Fin N))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    Q.symbol U ζ =
      ζ (1, 0) • Q.timeCoefficient U +
        ∑ i, ζ (0, EuclideanSpace.single i 1) • Q.spaceCoefficient i U :=
  firstOrderSymbol_def _ _ ζ

/-- The symbol of the time covector is the time coefficient. -/
@[simp]
theorem symbol_fst (U : EuclideanSpace ℝ (Fin N)) :
    Q.symbol U (fst ℝ ℝ (EuclideanSpace ℝ (Fin n))) = Q.timeCoefficient U := by
  simp [symbol_apply]

/-- At an admissible state the time symbol is positive definite. -/
theorem posDef_symbol_fst {U : EuclideanSpace ℝ (Fin N)} (hU : U ∈ Q.domain) :
    (Q.symbol U (fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))).PosDef := by
  rw [symbol_fst]
  exact Q.posDef_timeCoefficient U hU

/-- The symbol is additive in the covector. -/
@[simp]
theorem symbol_add (U : EuclideanSpace ℝ (Fin N))
    (ζ η : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    Q.symbol U (ζ + η) = Q.symbol U ζ + Q.symbol U η :=
  firstOrderSymbol_add _ _ ζ η

/-- The symbol commutes with scalar multiplication of covectors. -/
@[simp]
theorem symbol_smul (U : EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    Q.symbol U (r • ζ) = r • Q.symbol U ζ :=
  firstOrderSymbol_smul _ _ r ζ

/-- The symbol of a negated covector is the negated symbol. -/
@[simp]
theorem symbol_neg (U : EuclideanSpace ℝ (Fin N))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    Q.symbol U (-ζ) = -Q.symbol U ζ :=
  firstOrderSymbol_neg _ _ ζ

/-- The symbol is symmetric at every state: the coefficients are symmetric at admissible states
and vanish elsewhere. -/
theorem isHermitian_symbol (U : EuclideanSpace ℝ (Fin N))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) : (Q.symbol U ζ).IsHermitian := by
  by_cases hU : U ∈ Q.domain
  · have hi (i : Fin n) :
        (ζ (0, EuclideanSpace.single i 1) • Q.spaceCoefficient i U).IsHermitian :=
      (Q.isHermitian_spaceCoefficient i U hU).smul (IsSelfAdjoint.all _)
    rw [symbol_apply]
    exact ((Q.posDef_timeCoefficient U hU).isHermitian.smul (IsSelfAdjoint.all _)).add
      (isSelfAdjoint_sum Finset.univ fun i _ ↦ hi i)
  · simp [symbol_apply, Q.timeCoefficient_of_notMem U hU, Q.spaceCoefficient_of_notMem _ U hU]

/-- The quadratic form of the symbol pairs the covector with the quadratic forms of the
coefficients. -/
theorem dotProduct_symbol_mulVec (U : EuclideanSpace ℝ (Fin N))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (x : Fin N → ℝ) :
    x ⬝ᵥ Q.symbol U ζ *ᵥ x = ζ (1, 0) * (x ⬝ᵥ Q.timeCoefficient U *ᵥ x) +
      ∑ i, ζ (0, EuclideanSpace.single i 1) * (x ⬝ᵥ Q.spaceCoefficient i U *ᵥ x) :=
  dotProduct_firstOrderSymbol_mulVec _ _ ζ x

/-- The symbol is continuous in the state within the constitutive domain. -/
theorem continuousOn_symbol (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ContinuousOn (fun U ↦ Q.symbol U ζ) Q.domain := by
  simp only [symbol_apply]
  exact (Q.continuousOn_timeCoefficient.const_smul (ζ (1, 0))).add
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      (Q.continuousOn_spaceCoefficient i).const_smul (ζ (0, EuclideanSpace.single i 1)))

/-- A positive-radius round cone centered on velocity `w` dominates at state `U` if its dual
cone contains only covectors whose principal symbol is positive semidefinite. -/
def Dominates (U : EuclideanSpace ℝ (Fin N)) (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < c ∧ ∀ ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ,
    c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ ζ (1, w) → (Q.symbol U ζ).PosSemidef

/-- Domination tests positive semidefiniteness on the covectors in the dual round cone. -/
theorem dominates_iff (U : EuclideanSpace ℝ (Fin N)) (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    Q.Dominates U c w ↔
      0 < c ∧ ∀ ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ,
        c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ ζ (1, w) →
          (Q.symbol U ζ).PosSemidef := Iff.rfl

/-- Increasing the cone speed by at least the displacement of its center preserves domination. -/
theorem Dominates.mono {U : EuclideanSpace ℝ (Fin N)} {c c' : ℝ}
    {w w' : EuclideanSpace ℝ (Fin n)} (h : Q.Dominates U c w)
    (hcc' : c + ‖w' - w‖ ≤ c') : Q.Dominates U c' w' := by
  refine ⟨lt_of_lt_of_le h.1 ((le_add_of_nonneg_right (norm_nonneg _)).trans hcc'), ?_⟩
  intro ζ hζ
  let ψ := ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hshift : ζ (1, w') = ζ (1, w) + ψ (w' - w) := by
    dsimp only [ψ]
    rw [ContinuousLinearMap.comp_apply, inr_apply, ← map_add]
    congr 1
    simp [add_comm]
  have hbound : ψ (w' - w) ≤ ‖ψ‖ * ‖w' - w‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using ψ.le_opNorm (w' - w))
  have hmul := mul_le_mul_of_nonneg_right hcc' (norm_nonneg ψ)
  apply h.2 ζ
  unfold ψ at hmul hbound hshift
  linarith

/-- At fixed speed and center, the dominating states form a closed subset of the
constitutive domain. -/
theorem isClosed_setOf_dominates (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    IsClosed {U : Q.domain | Q.Dominates U.val c w} := by
  by_cases hc : 0 < c
  · let S := {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ |
      c * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ ≤ ζ (1, w)}
    have he : {U : Q.domain | Q.Dominates U.val c w} =
        ⋂ ζ : S, {U : Q.domain | (Q.symbol U.val ζ.val).PosSemidef} := by
      ext U
      simp only [mem_ofPred_eq, Dominates, hc, true_and, mem_iInter, Subtype.forall, S]
    rw [he]
    exact isClosed_iInter fun ζ ↦ isClosed_setOfPred_posSemidef.preimage
      (continuousOn_iff_continuous_domRestrict.mp (Q.continuousOn_symbol ζ.val))
  · have he : {U : Q.domain | Q.Dominates U.val c w} = ∅ := by
      ext U
      simp [Dominates, hc]
    rw [he]
    exact isClosed_empty

/-- Every positive-speed round cone dominates a system with no state components. -/
theorem dominates_of_zero_size (Q₀ : QuasilinearSystem n 0) (U : EuclideanSpace ℝ (Fin 0))
    {c : ℝ} (hc : 0 < c) (w : EuclideanSpace ℝ (Fin n)) : Q₀.Dominates U c w := by
  refine ⟨hc, fun ζ _ ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩⟩
  · ext i
    exact Fin.elim0 i
  · intro x
    simp [dotProduct]

end QuasilinearSystem

end TauCeti
