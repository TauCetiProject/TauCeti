/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Complex

/-!
# Twisting cocycles on two generators

Let `m` be a twisting cocycle on two generators `p` and `q` with `ind q < ind p`, such as the
Barraud–Cornea cocycle of a Morse function with exactly two critical points. By one-sidedness its
only possibly nonzero entry is `x = m p q`, which is then a cycle
(`TauCeti.TwistingCocycle.d_m_eq_zero_of_forall_eq_or_eq`). The twisted differential on
`ℳ ⊗ ⟨p, q⟩` is

`D(α ⊗ p) = dα ⊗ p + (-1)^{|α|} α x ⊗ q`,  `D(β ⊗ q) = dβ ⊗ q`

(`TauCeti.TwistingCocycle.twistedDifferential_apply_left_of_forall_eq_or_eq` and
`TauCeti.TwistingCocycle.twistedDifferential_apply_right_of_forall_eq_or_eq`, on the functions
from the generators to the coefficients): the complex of one cell `p` attached along `x` to `q`.

Its cycles and boundaries are read off from the cohomology of `ℳ` and the right action of `x` on
it, as in the Wang sequence of a fibration over a sphere. A cycle `u` of total degree `n` is a
boundary as soon as its coefficient of `p` is a boundary and every cycle of `ℳ` of degree
`n + ind q` is, up to a boundary, a right multiple of `x` by a cycle
(`TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_map_eq_apply_left`). The coefficient
of `p` of a cycle `u` is a cycle `α` whose right multiple `α x` is a boundary, up to the Koszul
sign. So if right multiplication by `x` is injective on the cohomology of `ℳ` in degree `n + ind p`
and onto in degree `n + ind q`, every cycle of total degree `n` is a boundary
(`TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_forall_eq_or_eq`).

## Main results

* `TauCeti.TwistingCocycle.d_m_eq_zero_of_forall_eq_or_eq`: the entry `m p q` is a cycle.
* `TauCeti.TwistingCocycle.twistedDifferential_apply_left_of_forall_eq_or_eq`,
  `TauCeti.TwistingCocycle.twistedDifferential_apply_right_of_forall_eq_or_eq`: the two
  coefficients of the twisted differential.
* `TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_map_eq_apply_left`: a cycle whose
  coefficient of `p` is a boundary is a boundary, when right multiplication by `x` is onto in
  cohomology in the degree of the coefficient of `q`.
* `TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_forall_eq_or_eq`: every cycle of total
  degree `n` is a boundary, when right multiplication by `x` is moreover injective in cohomology in
  the degree of the coefficient of `p`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 1.4.
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38.
-/

public section

open MulOpposite

namespace TauCeti

namespace TwistingCocycle

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  {d : A →ₗ[R] A} {P : Type*} [Fintype P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind)
  {p q : P} (hP : ∀ z, z = p ∨ z = q)
include hP

/-- **On two generators, the entry of a twisting cocycle is a cycle.** The diagonal entries
vanish, so the twisting equation for `m p q` has no nonzero term. -/
theorem d_m_eq_zero_of_forall_eq_or_eq : d (m.m p q) = 0 := by
  rw [m.twisting]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rcases hP z with rfl | rfl <;> simp

variable [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)

/-- **The twisted differential on two generators, at the lower generator.** The coefficient of
`q` in `D f` is `dM (f q) + κ (f p) · m p q`, where `κ` is the Koszul sign of the degree. -/
theorem twistedDifferential_apply_right_of_forall_eq_or_eq (f : P → M) :
    twistedDifferential m.m ℳ dM f q =
      dM (f q) + op (m.m p q) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f p) := by
  rw [twistedDifferential_apply, Fintype.sum_eq_single p fun z hz ↦ ?_]
  rw [(hP z).resolve_left hz, m.m_self, op_zero, zero_smul]

variable (hind : ind q < ind p)
include hind

/-- **The twisted differential on two generators, at the upper generator.** The coefficient of
`p` in `D f` is `dM (f p)`: no entry of the cocycle ends at `p`. -/
theorem twistedDifferential_apply_left_of_forall_eq_or_eq (f : P → M) :
    twistedDifferential m.m ℳ dM f p = dM (f p) := by
  rw [twistedDifferential_apply, Finset.sum_eq_zero fun z _ ↦ ?_, add_zero]
  rw [m.one_sided z p (by rcases hP z with rfl | rfl <;> omega), op_zero, zero_smul]

end TwistingCocycle

/-! ### Cycles and boundaries -/

namespace TwistingCocycle

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} {P : Type*} [Fintype P] {ind : P → ℤ}
  (m : TwistingCocycle 𝒜 d P ind) {p q : P} (hP : ∀ z, z = p ∨ z = q) (hind : ind q < ind p)
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)
include hP hind hM

omit hP hind [SMulCommClass R Aᵐᵒᵖ M] in
/-- The Koszul twist of a cycle is a cycle. -/
private theorem map_koszulTwist_eq_zero {α : M} (hα : dM α = 0) :
    dM ((InternalGrading.ofDecomposition ℳ).koszulTwist 1 α) = 0 := by
  have := hM.koszulTwist_map 1 α
  rw [hα, map_zero, eq_comm, Units.smul_def, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_smul, one_smul, neg_eq_zero] at this
  exact this

/-- **A cycle of a twisted complex on two generators whose upper coefficient is a boundary is a
boundary**, when right multiplication by the entry `x = m p q` is onto in cohomology in the degree
of the lower coefficient. Let `u` be a cycle of total degree `n` whose coefficient of `p` is the
boundary `dM γ`, and suppose that every cycle of `ℳ` of degree `n + ind q` is `α x + dM w` for a
cycle `α`. Subtracting the boundary of `γ ⊗ p` leaves a cycle `β ⊗ q`, and if `β = α x + dM w`,
then `β ⊗ q` is the boundary of `w ⊗ q + κ(α) ⊗ p`, with `κ` the Koszul twist. -/
theorem exists_twistedDifferential_eq_of_map_eq_apply_left {n : ℤ}
    (hsurj : ∀ β ∈ ℳ (n + ind q), dM β = 0 →
      ∃ α w, dM α = 0 ∧ MulOpposite.op (m.m p q) • α + dM w = β)
    {u : P → M} (hu : u ∈ twistedTotalGrading ℳ ind n)
    (hDu : twistedDifferential m.m ℳ dM u = 0) {γ : M} (hγ : dM γ = u p) :
    ∃ v, twistedDifferential m.m ℳ dM v = u := by
  classical
  set κ := (InternalGrading.ofDecomposition ℳ).koszulTwist 1 with hκ
  have hpq : p ≠ q := ne_of_apply_ne ind hind.ne'
  have hDp (f : P → M) : twistedDifferential m.m ℳ dM f p = dM (f p) :=
    m.twistedDifferential_apply_left_of_forall_eq_or_eq hP dM hind f
  have hDq (f : P → M) : twistedDifferential m.m ℳ dM f q =
      dM (f q) + MulOpposite.op (m.m p q) • κ (f p) :=
    m.twistedDifferential_apply_right_of_forall_eq_or_eq hP dM f
  have hu' := mem_twistedTotalGrading_iff.1 hu
  -- The component `γ'` of `γ` of degree `n + ind p - 1` is homogeneous with the same boundary.
  set γ' : M := (DirectSum.decompose ℳ γ (n + ind p - 1) : M) with hγ'
  have hdγ' : dM γ' = u p := by
    rw [hγ', hM.map_decompose, sub_add_cancel, hγ, DirectSum.decompose_of_mem_same _ (hu' p)]
  -- Subtracting the boundary of `γ' ⊗ p` leaves a cycle `w` supported on `q`.
  set w := u - twistedDifferential m.m ℳ dM (Pi.single p γ') with hw
  have hwp : w p = 0 := by
    rw [hw, Pi.sub_apply, hDp, Pi.single_eq_same, hdγ', sub_self]
  have hwq : w q = u q - MulOpposite.op (m.m p q) • κ γ' := by
    rw [hw, Pi.sub_apply, hDq, Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm, map_zero, zero_add]
  have hdw : dM (w q) = 0 := by
    have hDw : twistedDifferential m.m ℳ dM w = 0 := by
      rw [hw, map_sub, hDu, m.twistedDifferential_sq_zero dM hM, sub_zero]
    have := congrFun hDw q
    rwa [hDq, hwp, map_zero, smul_zero, add_zero] at this
  have hwq_mem : w q ∈ ℳ (n + ind q) := by
    rw [hwq]
    refine sub_mem (hu' q) ?_
    have hκγ : κ γ' ∈ ℳ (n + ind p - 1) := by
      rw [hκ, koszulTwist_one_eq_negOnePow_smul (R := R) (SetLike.coe_mem _)]
      exact Submodule.smul_of_tower_mem _ _ (SetLike.coe_mem _)
    have := op_smul_mem_of_mem_graded (m.mem_graded p q) hκγ
    rwa [show n + ind p - 1 + (ind q - ind p + 1) = n + ind q by ring] at this
  -- The cycle `w q ⊗ q` is the boundary of `w' ⊗ q + κ(α) ⊗ p` for `w q = α x + dM w'`.
  obtain ⟨α, w', hα, hαw'⟩ := hsurj _ hwq_mem hdw
  refine ⟨Pi.single q w' + Pi.single p (κ α) + Pi.single p γ', funext fun y ↦ ?_⟩
  have hu_eq : u = w + twistedDifferential m.m ℳ dM (Pi.single p γ') := by
    rw [hw, sub_add_cancel]
  rw [map_add, hu_eq, Pi.add_apply, Pi.add_apply]
  congr 1
  rcases hP y with rfl | rfl
  · rw [hDp, hwp, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq,
      zero_add, map_koszulTwist_eq_zero hM hα]
  · simp only [hDq, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm,
      Pi.single_eq_of_ne hpq, add_zero, zero_add]
    rw [hκ, InternalGrading.koszulTwist_koszulTwist, add_comm, hαw']

/-- **A twisted complex on two generators is acyclic in total degree `n`** when right
multiplication by the entry `x = m p q` is injective in cohomology in degree `n + ind p` and onto
in degree `n + ind q`: a cycle `α` of degree `n + ind p` whose product `α x` is a boundary is a
boundary, and every cycle of degree `n + ind q` is `α x + dM w` for a cycle `α`. Then every cycle
of total degree `n` is a boundary. This is the part of the Wang sequence
`H^{n + ind p}(ℳ) → H^{n + ind q + 1}(ℳ) → Hⁿ⁺¹(ℳ ⊗ ⟨p, q⟩) → ⋯` that sees a vanishing group. -/
theorem exists_twistedDifferential_eq_of_forall_eq_or_eq {n : ℤ}
    (hinj : ∀ α ∈ ℳ (n + ind p), dM α = 0 → ∀ w, dM w = MulOpposite.op (m.m p q) • α →
      ∃ γ, dM γ = α)
    (hsurj : ∀ β ∈ ℳ (n + ind q), dM β = 0 →
      ∃ α w, dM α = 0 ∧ MulOpposite.op (m.m p q) • α + dM w = β)
    {u : P → M} (hu : u ∈ twistedTotalGrading ℳ ind n)
    (hDu : twistedDifferential m.m ℳ dM u = 0) :
    ∃ v, twistedDifferential m.m ℳ dM v = u := by
  set κ := (InternalGrading.ofDecomposition ℳ).koszulTwist 1 with hκ
  have hDup := congrFun hDu p
  have hDuq := congrFun hDu q
  rw [m.twistedDifferential_apply_left_of_forall_eq_or_eq hP dM hind, Pi.zero_apply] at hDup
  rw [m.twistedDifferential_apply_right_of_forall_eq_or_eq hP dM, Pi.zero_apply] at hDuq
  -- The coefficient `u p` is a cycle with `κ(u p) x = dM (-u q)`, so `κ(u p) = dM γ`.
  have hκu : κ (u p) ∈ ℳ (n + ind p) := by
    rw [hκ, koszulTwist_one_eq_negOnePow_smul (R := R) (mem_twistedTotalGrading_iff.1 hu p)]
    exact Submodule.smul_of_tower_mem _ _ (mem_twistedTotalGrading_iff.1 hu p)
  obtain ⟨γ, hγ⟩ := hinj _ hκu (map_koszulTwist_eq_zero hM hDup) (-u q)
    (by rw [map_neg]; exact neg_eq_of_add_eq_zero_right hDuq)
  -- So `u p = dM (-κ γ)`.
  refine m.exists_twistedDifferential_eq_of_map_eq_apply_left hP hind hM hsurj hu hDu
    (γ := -κ γ) ?_
  have := hM.koszulTwist_map 1 γ
  rw [hγ, hκ, InternalGrading.koszulTwist_koszulTwist, Units.smul_def, Int.negOnePow_one,
    Units.val_neg, Units.val_one, neg_smul, one_smul] at this
  rw [map_neg, this]

end TwistingCocycle

end TauCeti
