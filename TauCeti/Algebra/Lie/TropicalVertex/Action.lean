/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Action
public import TauCeti.Algebra.Lie.TropicalVertex.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading

/-!
# The tropical vertex action on monoid algebras

The coefficient monoid is an additive submonoid `Q` of `Γ` containing `d.monoid`.
A homogeneous logarithmic field acts on `R[Q]` by evaluating its character on the spatial
direction of an exponent, given by restricting `ρ` to `Q`.
In particular the action on the positive monoid algebra can have a kernel. The action is a Lie
homomorphism and a field of degree `n` shifts each coefficient by `n`.

Use `open scoped TauCeti.TropicalVertex` with `[Fact (d.monoid ≤ Q)]` to select the
Lie module action on `R[Q]`.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Coefficient.lean` at commit `b8e87a259d4a511370e5f8365cc9bc604614d979`
(Apache 2.0). Original notice: Copyright (c) 2026 Mei contributors. All rights reserved.
Authors: Codex. The shifted coefficient observation also follows
`Mei/Algebra/Lie/Logarithmic/Detection.lean` at the same revision.
-/

public section

noncomputable section

open AddMonoidAlgebra
open scoped DirectSum

namespace TauCeti.TropicalVertex

variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (Q : AddSubmonoid Γ)

private def characterDerivation (n : Γ) : characters d ρ R n →ₗ[R] Derivation R R[Q] R[Q] := by
  classical
  let pull : characters d ρ R n →ₗ[R] (Q →+ R) :=
    { toFun := fun m ↦ m.val.comp (ρ.comp Q.subtype)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  exact if hn : n ∈ Q then
    (monomialDerivation (⟨n, hn⟩ : Q)).comp pull else 0

private def actionLinear : tropicalVertexLieAlgebra R d ρ →ₗ[R] Derivation R R[Q] R[Q] := by
  classical
  exact (DirectSum.toModule R Γ _ (characterDerivation d ρ Q)).comp
    (directSumEquiv d ρ).symm.toLinearMap

private theorem actionLinear_single_of_mem {n : Γ} (hn : n ∈ Q) (m : characters d ρ R n) :
    actionLinear d ρ Q (single d ρ n m) =
      monomialDerivation (⟨n, hn⟩ : Q) (m.val.comp (ρ.comp Q.subtype)) := by
  classical
  rw [actionLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, directSumEquiv_symm_single,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  simp [characterDerivation, hn]

private theorem actionLinear_lie_single (hQ : d.monoid ≤ Q) (n n' : Γ)
    (m : characters d ρ R n) (m' : characters d ρ R n') :
    actionLinear d ρ Q ⁅single d ρ n m, single d ρ n' m'⁆ =
      ⁅actionLinear d ρ Q (single d ρ n m), actionLinear d ρ Q (single d ρ n' m')⁆ := by
  by_cases hn : n ∈ Q
  swap
  · have hm := character_eq_zero_of_notMem_or_degree_eq_zero d ρ (Or.inl (fun h ↦ hn (hQ h))) m
    simp only [hm, map_zero, zero_lie]
    exact (zero_lie _).symm
  by_cases hn' : n' ∈ Q
  swap
  · have hm' := character_eq_zero_of_notMem_or_degree_eq_zero d ρ (Or.inl (fun h ↦ hn' (hQ h))) m'
    simp only [hm', map_zero, lie_zero]
    exact (lie_zero (M := Derivation R R[Q] R[Q])
      (actionLinear d ρ Q (single d ρ n m))).symm
  rw [lie_single_single, actionLinear_single_of_mem d ρ Q (Q.add_mem hn hn'),
    actionLinear_single_of_mem d ρ Q hn, actionLinear_single_of_mem d ρ Q hn',
    lie_monomialDerivation]
  rw [bracketCharacter_comp (AddMonoidHom.id Q) ρ (ρ.comp Q.subtype) (p := n) (p' := n') rfl rfl,
    AddSubmonoid.mk_add_mk, Subtype.coe_mk]

/-- The tropical vertex action on `R[Q]`, where `Q` is an additive submonoid of `Γ`
containing `d.monoid` and its spatial map is the restriction of `ρ`. -/
def action (hQ : d.monoid ≤ Q) :
    tropicalVertexLieAlgebra R d ρ →ₗ⁅R⁆ Derivation R R[Q] R[Q] where
  __ := actionLinear d ρ Q
  map_lie' := by
    classical
    intro x y
    simp only [LinearMap.toFun_eq_coe]
    induction x using DirectSum.Decomposition.inductionOn (grading (R := R) d ρ) with
    | zero => simp
    | add x x' h h' => simp [add_lie, h, h']
    | @homogeneous n x =>
      obtain ⟨m, hm⟩ := (mem_grading_iff d ρ).mp x.property
      rw [← hm]
      induction y using DirectSum.Decomposition.inductionOn (grading (R := R) d ρ) with
      | zero => simp
      | add y y' h h' => simp [lie_add, h, h']
      | @homogeneous n' y =>
        obtain ⟨m', hm'⟩ := (mem_grading_iff d ρ).mp y.property
        rw [← hm']
        exact actionLinear_lie_single d ρ Q hQ n n' m m'

section LieAction

variable [Fact (d.monoid ≤ Q)]

/-- The Lie action of logarithmic fields on the coefficient algebra. -/
scoped instance : LieRingModule (tropicalVertexLieAlgebra R d ρ) R[Q] :=
  LieRingModule.compLieHom _ (action d ρ Q Fact.out)

/-- The logarithmic action is linear over the coefficient ring. -/
scoped instance : LieModule R (tropicalVertexLieAlgebra R d ρ) R[Q] :=
  LieModule.compLieHom _ (action d ρ Q Fact.out)

/-- The Lie bracket with a coefficient evaluates the corresponding logarithmic derivation. -/
@[simp]
theorem lie_eq_action (x : tropicalVertexLieAlgebra R d ρ) (a : R[Q]) :
    ⁅x, a⁆ = action d ρ Q Fact.out x a := (rfl)

/-- Logarithmic fields satisfy the Leibniz rule on the coefficient algebra. -/
scoped instance : IsDerivationAction (tropicalVertexLieAlgebra R d ρ) R[Q] where
  lie_mul x a b := by simp [Derivation.leibniz, mul_comm]

end LieAction

/-- A homogeneous field acts as the monomial derivation of its character pulled back to `Q`. -/
theorem action_single_of_mem (hQ : d.monoid ≤ Q) {n : Γ} (hn : n ∈ Q)
    (m : characters d ρ R n) :
    action d ρ Q hQ (single d ρ n m) =
      monomialDerivation (⟨n, hn⟩ : Q) (m.val.comp (ρ.comp Q.subtype)) :=
  actionLinear_single_of_mem d ρ Q hn m

/-- On a monomial the homogeneous action evaluates the character on the spatial exponent and
shifts the degree by that of the acting field. -/
@[simp]
theorem action_single_apply (hQ : d.monoid ≤ Q) {n : Γ} (hn : n ∈ Q)
    (m : characters d ρ R n) (p : Q) (r : R) :
    action d ρ Q hQ (single d ρ n m) (AddMonoidAlgebra.single p r) =
      AddMonoidAlgebra.single (⟨n, hn⟩ + p : Q) (m.val (ρ p.val) * r) := by
  rw [action_single_of_mem d ρ Q hQ hn]
  exact monomialDerivation_single _ _ _ _

/-- On a coefficient of degree `p`, the field `single n m` acts by multiplication by the
monomial of degree `n` scaled by `m.val (ρ p)`. -/
theorem action_single_apply_of_mem_gradeBy (hQ : d.monoid ≤ Q) {n : Γ} (hn : n ∈ Q)
    (m : characters d ρ R n) {p : Γ} {a : R[Q]} (ha : a ∈ gradeBy R Q.subtype p) :
    action d ρ Q hQ (single d ρ n m) a =
      m.val (ρ p) • (AddMonoidAlgebra.single (⟨n, hn⟩ : Q) 1 * a) := by
  rw [← sum_coeff_single a, Finsupp.sum, map_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hqp : (q : Γ) = p :=
    (AddMonoidAlgebra.mem_gradeBy_iff R Q.subtype p a).mp ha hq
  rw [action_single_apply d ρ Q hQ hn, hqp]
  simp [single_mul_single, smul_single]

/-- The action of a homogeneous field on a homogeneous coefficient adds their degrees. -/
theorem action_mem_grade (hQ : d.monoid ≤ Q) {n : Γ} (hn : n ∈ Q)
    {x : tropicalVertexLieAlgebra R d ρ} (hx : x ∈ grading d ρ n)
    {p : Q} {a : R[Q]} (ha : a ∈ AddMonoidAlgebra.grade R p) :
    action d ρ Q hQ x a ∈ AddMonoidAlgebra.grade R (⟨n, hn⟩ + p : Q) := by
  obtain ⟨m, rfl⟩ := (mem_grading_iff d ρ).mp hx
  obtain ⟨r, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' R p a).mp ha
  rw [lsingle_apply, action_single_apply d ρ Q hQ hn]
  exact single_mem_grade _ _

/-- The coefficient of `z^(n + p)` in the action on `z^p` evaluates the degree-`n`
character on the spatial exponent of `p`. -/
theorem coeff_action_apply_single {Γ : Type*} [AddCancelCommMonoid Γ]
    (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (Q : AddSubmonoid Γ) (hQ : d.monoid ≤ Q)
    (x : tropicalVertexLieAlgebra R d ρ) (n p : Q) :
    (action d ρ Q hQ x (AddMonoidAlgebra.single p 1)).coeff (n + p) =
      (((directSumEquiv d ρ).symm x) n.val).val (ρ p.val) := by
  classical
  induction x using DirectSum.Decomposition.inductionOn (grading (R := R) d ρ) with
  | zero => simp
  | add x y hx hy => simp [add_apply, hx, hy]
  | @homogeneous j x =>
    obtain ⟨m, hm⟩ := (mem_grading_iff d ρ).mp x.property
    rw [← hm, directSumEquiv_symm_single]
    by_cases hjQ : j ∈ Q
    · rw [action_single_apply d ρ Q hQ hjQ, mul_one, AddMonoidAlgebra.coeff_single]
      by_cases hj : j = n.val
      · subst j
        simp
      · have hne : (⟨j, hjQ⟩ : Q) + p ≠ n + p := by
          intro h
          exact hj (congrArg Subtype.val (add_right_cancel h))
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)]
        simp [Finsupp.single_eq_of_ne hne.symm]
    · have hzero := character_eq_zero_of_notMem_or_degree_eq_zero d ρ
          (Or.inl fun h => hjQ (hQ h)) m
      simp [hzero]

section GradedAction

open scoped TauCeti.TropicalVertex

variable [Fact (d.monoid ≤ Q)]

/-- Homogeneous tropical vertex fields shift the ambient `Γ`-degree of coefficients in `R[Q]`
additively. -/
scoped instance instGradedBracketCoefficient :
    SetLike.GradedBracket (grading (R := R) d ρ) (gradeBy R Q.subtype) where
  bracket_mem {n p x a} hx ha := by
    by_cases hn : n ∈ d.monoid
    · obtain ⟨m, rfl⟩ := (mem_grading_iff d ρ).mp hx
      rw [lie_eq_action, action_single_apply_of_mem_gradeBy d ρ Q Fact.out
        ((Fact.out : d.monoid ≤ Q) hn) m ha]
      exact Submodule.smul_mem _ _ (SetLike.mul_mem_graded
        (single_mem_gradeBy (R := R) Q.subtype ⟨n, (Fact.out : d.monoid ≤ Q) hn⟩ 1) ha)
    · have hx0 : x = 0 := by
        simpa only [IsPositiveGrading.eq_bot (d := d) (ℒ := grading (R := R) d ρ) n (Or.inl hn),
          Submodule.mem_bot] using hx
      simp [hx0]

end GradedAction

end TauCeti.TropicalVertex
