/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Topology.Algebra.Module.LinearPMap.CommutatorDomain
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm

/-!
# The commutator derivation of a self-adjoint operator

For a self-adjoint, possibly unbounded, operator `A` on a Hilbert space, the commutator
derivation `δ_A = [A, ·]` of `LinearPMap.commutator` is a closed derivation satisfying
`δ_A(T*) = -δ_A(T)*` (so `i δ_A` is a `*`-derivation), whose domain is closed under inversion.
These are the rules used for the derivation `δ = [|D|, ·]` of a spectral triple.

* **Adjoints.** Taking adjoints turns a domain-aware Sylvester equation `A X - X B = C` between
  densely defined operators into `B† X† - X† A† = -C†`
  (`LinearPMap.SylvesterEquation.adjoint`). For self-adjoint `A` this gives
  `δ_A(T*) = -δ_A(T)*` for every bounded `T` (`LinearPMap.commutator_star`), and
  `δ_A^k(T*) = (-1)^k δ_A^k(T)*` for the iterates (`LinearPMap.iterate_commutator_star`), so the
  domains of the iterates and the smooth domain are closed under adjoints.
* **Inverses.** If an invertible bounded operator `u` lies in the domain of `δ_A`, so does `u⁻¹`
  (`LinearPMap.units_inv_mem_commutatorDomain`), with `δ_A(u⁻¹) = -u⁻¹ δ_A(u) u⁻¹`
  (`LinearPMap.commutator_units_inv_of_isSelfAdjoint`). The proof
  writes `u⁻¹ = (c u* u)⁻¹ c u*` with `c = ‖u‖⁻²`, where `‖1 - c u* u‖ < 1`
  (`ContinuousLinearMap.norm_one_sub_smul_star_mul_self_lt_one`), and sums the Neumann series of
  `(c u* u)⁻¹` in the closed derivation domain. By induction the domains of the iterates of
  `δ_A`, and the smooth domain, are also closed under inversion.

## References

* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*,
  Springer (1987), Proposition 3.2.29.
* A. Connes, H. Moscovici, *The local index formula in noncommutative geometry*, Geom. Funct.
  Anal. 5 (1995), 174–243, §1.
-/

public section

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

namespace LinearPMap

/-! ### Adjoints of Sylvester equations -/

/-- **Adjoint of a Sylvester equation.** For densely defined `A` and `B`, if `A X - X B = C` on the
domain of `B`, then `B† X† - X† A† = -C†` on the domain of `A†`. -/
theorem SylvesterEquation.adjoint {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F} {X C : F →L[𝕜] E}
    (hA : Dense (A.domain : Set E)) (hB : Dense (B.domain : Set F))
    (h : SylvesterEquation A B X C) :
    SylvesterEquation B.adjoint A.adjoint (ContinuousLinearMap.adjoint X)
      (-ContinuousLinearMap.adjoint C) := by
  have key (y : A.adjoint.domain) (z : B.domain) :
      ⟪ContinuousLinearMap.adjoint X (A.adjoint y) - ContinuousLinearMap.adjoint C y, (z : F)⟫_𝕜 =
        ⟪ContinuousLinearMap.adjoint X y, B z⟫_𝕜 := by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      adjoint_isFormalAdjoint hA y ⟨X z, h.mapsTo_domain z⟩, ← inner_sub_right, ← h.equation z,
      sub_sub_cancel]
  refine ⟨fun y ↦ mem_adjoint_domain_of_exists _ ⟨_, key y⟩, fun y ↦ ?_⟩
  rw [adjoint_apply_eq hB _ (key y), sub_sub_cancel_left]
  simp

/-! ### The commutator derivation of a self-adjoint operator -/

variable {A : E →ₗ.[𝕜] E}

/-- For self-adjoint `A`, `A T - T A = C` implies `A T* - T* A = -C*`. -/
theorem SylvesterEquation.star (hA : IsSelfAdjoint A) {T C : E →L[𝕜] E}
    (h : SylvesterEquation A A T C) : SylvesterEquation A A (star T) (-star C) := by
  have h' := h.adjoint hA.dense_domain hA.dense_domain
  rwa [isSelfAdjoint_def.1 hA, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint] at h'

/-- For self-adjoint `A`, the operators of a star-closed subalgebra `S` whose commutator with `A`
extends to an operator in `S` form a star-closed set: `A.commutatorSubalgebra S` is closed under
adjoints provided `S` is (hypothesis `hS`). -/
theorem star_mem_commutatorSubalgebra (hA : IsSelfAdjoint A) {S : Subalgebra 𝕜 (E →L[𝕜] E)}
    (hS : ∀ T ∈ S, star T ∈ S) {T : E →L[𝕜] E} (hT : T ∈ A.commutatorSubalgebra S) :
    star T ∈ A.commutatorSubalgebra S := by
  obtain ⟨hTS, C, hC, h⟩ := mem_commutatorSubalgebra_iff.1 hT
  exact mem_commutatorSubalgebra_iff.2 ⟨hS T hTS, -star C, neg_mem (hS C hC), h.star hA⟩

/-- For self-adjoint `A`, the domain of the iterate `δ_A^k` is closed under adjoints. -/
theorem star_mem_iterCommutatorDomain (hA : IsSelfAdjoint A) {k : ℕ} {T : E →L[𝕜] E}
    (hT : T ∈ A.iterCommutatorDomain k) : star T ∈ A.iterCommutatorDomain k := by
  induction k generalizing T with
  | zero => simp
  | succ k ih =>
    rw [iterCommutatorDomain_succ] at hT ⊢
    exact star_mem_commutatorSubalgebra hA (fun _ ↦ ih) hT

/-- For self-adjoint `A`, the domain of the commutator derivation `δ_A` is closed under
adjoints. -/
theorem star_mem_commutatorDomain (hA : IsSelfAdjoint A) {T : E →L[𝕜] E}
    (hT : T ∈ A.commutatorDomain) : star T ∈ A.commutatorDomain :=
  let ⟨_, h⟩ := mem_commutatorDomain_iff.1 hT
  (h.star hA).mem_commutatorDomain

/-- For self-adjoint `A`, `T*` lies in the domain of `δ_A^k` exactly when `T` does. -/
@[simp]
theorem star_mem_iterCommutatorDomain_iff (hA : IsSelfAdjoint A) {k : ℕ} {T : E →L[𝕜] E} :
    star T ∈ A.iterCommutatorDomain k ↔ T ∈ A.iterCommutatorDomain k :=
  ⟨fun h ↦ star_star T ▸ star_mem_iterCommutatorDomain hA h, star_mem_iterCommutatorDomain hA⟩

/-- For self-adjoint `A`, `T*` lies in the domain of `δ_A` exactly when `T` does. -/
theorem star_mem_commutatorDomain_iff (hA : IsSelfAdjoint A) {T : E →L[𝕜] E} :
    star T ∈ A.commutatorDomain ↔ T ∈ A.commutatorDomain :=
  ⟨fun h ↦ star_star T ▸ star_mem_commutatorDomain hA h, star_mem_commutatorDomain hA⟩

/-- For self-adjoint `A`, the smooth domain of `δ_A` is closed under adjoints. -/
theorem star_mem_smoothCommutatorDomain (hA : IsSelfAdjoint A) {T : E →L[𝕜] E}
    (hT : T ∈ A.smoothCommutatorDomain) : star T ∈ A.smoothCommutatorDomain :=
  mem_smoothCommutatorDomain_iff.2 fun _ ↦
    star_mem_iterCommutatorDomain hA (mem_smoothCommutatorDomain_iff.1 hT _)

/-- For self-adjoint `A`, `T*` lies in the smooth domain of `δ_A` exactly when `T` does. -/
theorem star_mem_smoothCommutatorDomain_iff (hA : IsSelfAdjoint A) {T : E →L[𝕜] E} :
    star T ∈ A.smoothCommutatorDomain ↔ T ∈ A.smoothCommutatorDomain :=
  ⟨fun h ↦ star_star T ▸ star_mem_smoothCommutatorDomain hA h, star_mem_smoothCommutatorDomain hA⟩

/-- For self-adjoint `A`, `δ_A(T*) = -δ_A(T)*`; both sides vanish when `T` is outside the domain
of `δ_A`. -/
@[simp]
theorem commutator_star (hA : IsSelfAdjoint A) (T : E →L[𝕜] E) :
    A.commutator (star T) = -star (A.commutator T) := by
  by_cases hT : T ∈ A.commutatorDomain
  · exact ((sylvesterEquation_commutator hT).star hA).commutator_eq hA.dense_domain
  · rw [commutator_of_notMem hT,
      commutator_of_notMem ((star_mem_commutatorDomain_iff hA).not.2 hT), star_zero, neg_zero]

/-- For self-adjoint `A`, `δ_A^k(T*) = (-1)^k δ_A^k(T)*`. -/
theorem iterate_commutator_star (hA : IsSelfAdjoint A) (k : ℕ) (T : E →L[𝕜] E) :
    A.commutator^[k] (star T) = (-1 : 𝕜) ^ k • star (A.commutator^[k] T) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rcases neg_one_pow_eq_or 𝕜 k with h | h <;>
      simp [h, pow_succ, commutator_star hA, commutator_neg hA.dense_domain]

/-! ### Inverse-closedness -/

/-- **Inverse-closedness.** For self-adjoint `A`, if an invertible bounded operator `u` lies in the
domain of `δ_A`, so does `u⁻¹`. -/
theorem units_inv_mem_commutatorDomain (hA : IsSelfAdjoint A) (u : (E →L[𝕜] E)ˣ)
    (hu : (u : E →L[𝕜] E) ∈ A.commutatorDomain) :
    ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ∈ A.commutatorDomain := by
  set c : 𝕜 := (((‖(u : E →L[𝕜] E)‖ ^ 2)⁻¹ : ℝ) : 𝕜)
  set X : E →L[𝕜] E := 1 - c • (star (u : E →L[𝕜] E) * u)
  have hstar := star_mem_commutatorDomain hA hu
  have hXmem : X ∈ A.commutatorDomain :=
    sub_mem (one_mem _) (Subalgebra.smul_mem _ (mul_mem hstar hu) c)
  have hX := ContinuousLinearMap.norm_one_sub_smul_star_mul_self_lt_one u
  -- `u⁻¹ = c (∑ Xⁿ) u*`, since `∑ Xⁿ` inverts `1 - X = c u* u`.
  have hinv : ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) = c • (∑' n, X ^ n) * star ↑u := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    calc c • (∑' n, X ^ n) * star ↑u * ↑u = (∑' n, X ^ n) * (1 - X) := by
          rw [sub_sub_cancel, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_smul_comm]
      _ = 1 := geom_series_mul_neg X hX
  rw [hinv]
  exact mul_mem (Subalgebra.smul_mem _
    (tsum_pow_mem_commutatorDomain hA.isClosed hA.dense_domain hXmem hX) c) hstar

/-- For self-adjoint `A` and an invertible `u` in the domain of `δ_A`,
`δ_A(u⁻¹) = -u⁻¹ δ_A(u) u⁻¹`. -/
theorem commutator_units_inv_of_isSelfAdjoint (hA : IsSelfAdjoint A) (u : (E →L[𝕜] E)ˣ)
    (hu : (u : E →L[𝕜] E) ∈ A.commutatorDomain) :
    A.commutator ↑u⁻¹ = -(↑u⁻¹ * A.commutator ↑u * ↑u⁻¹) :=
  commutator_units_inv hA.dense_domain u hu (units_inv_mem_commutatorDomain hA u hu)

/-- **Inverse-closedness of the iterated domains.** For self-adjoint `A`, if an invertible bounded
operator `u` lies in the domain of `δ_A^k`, so does `u⁻¹`. -/
theorem units_inv_mem_iterCommutatorDomain (hA : IsSelfAdjoint A) {k : ℕ} (u : (E →L[𝕜] E)ˣ)
    (hu : (u : E →L[𝕜] E) ∈ A.iterCommutatorDomain k) :
    ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ∈ A.iterCommutatorDomain k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := hA.dense_domain
    obtain ⟨huk, hu₁, hδ⟩ := (mem_iterCommutatorDomain_succ_iff hd).1 hu
    have hinv := ih huk
    refine (mem_iterCommutatorDomain_succ_iff hd).2
      ⟨hinv, units_inv_mem_commutatorDomain hA u hu₁, ?_⟩
    rw [commutator_units_inv_of_isSelfAdjoint hA u hu₁]
    exact neg_mem (mul_mem (mul_mem hinv hδ) hinv)

/-- **Inverse-closedness of the smooth domain.** For self-adjoint `A`, if an invertible bounded
operator `u` lies in the smooth domain of `δ_A`, so does `u⁻¹`. -/
theorem units_inv_mem_smoothCommutatorDomain (hA : IsSelfAdjoint A) (u : (E →L[𝕜] E)ˣ)
    (hu : (u : E →L[𝕜] E) ∈ A.smoothCommutatorDomain) :
    ((u⁻¹ : (E →L[𝕜] E)ˣ) : E →L[𝕜] E) ∈ A.smoothCommutatorDomain :=
  mem_smoothCommutatorDomain_iff.2 fun _ ↦
    units_inv_mem_iterCommutatorDomain hA u (mem_smoothCommutatorDomain_iff.1 hu _)

end LinearPMap
