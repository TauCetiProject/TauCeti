/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtered.BCH
public import TauCeti.Algebra.Lie.TropicalVertex.Action
public import TauCeti.Algebra.MonoidAlgebra.Filtration
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Completed tropical vertex actions

The monomial filtration of the coefficient algebra is measured by increments in the positive
degree monoid. The tropical vertex Lie action raises this filtration and integrates to an
action of the completed BCH group by algebra automorphisms. For coefficients in the positive
monoid itself, rationally spanning spatial exponents detect every Lie character, so the
completed action is faithful. A monomial witnessing a character can have degree higher
than the cutoff at which the character first appears.

Use `open scoped TauCeti.TropicalVertex` to select the Lie module and rational Lie algebra
instances.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0), in
`Mei/Algebra/Lie/Logarithmic/Coefficient.lean`, `Detection.lean` and `Faithful.lean`.
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
See T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
Example 2.1(i).
-/

public noncomputable section

open AddMonoidAlgebra
open scoped TensorProduct

namespace TauCeti.TropicalVertex

section Construction

variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (Q : AddSubmonoid Γ)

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

/-- Lie filtration orders and coefficient filtration orders add under the logarithmic action. -/
scoped instance : IsFiltrationRaising d (grading (R := R) d ρ)
    ((d.coefficientFiltration Q R).toSubmodule R) where
  lie_mem {a b x f} hx hf := by
    simp only [lie_eq_action, AlgFiltration.toSubmodule_apply, Submodule.restrictScalars_mem]
      at hf ⊢
    rw [d.coefficientFiltration_def] at hf
    rw [d.degreeSubmodule_def] at hx
    refine Submodule.iSup_induction _ (motive := fun x => action d ρ Q Fact.out x f ∈
      (d.coefficientFiltration Q R).ideal (a + b + 1)) hx ?_ (by simp) ?_
    · intro n x hx
      obtain ⟨m, rfl⟩ := (mem_grading_iff d ρ).mp hx
      by_cases hn : (n : Γ) ∈ d.monoid
      · have hQ : d.monoid ≤ Q := Fact.out
        rw [action_single_of_mem d ρ Q hQ (hQ hn)]
        have hδ : ((a + 1 : ℕ) : ℤ) ≤ d.degree n := by omega
        simpa only [PositiveDegrees.coefficientFiltration_def, Nat.add_right_comm a 1 b] using
          (d.monoid.comap Q.subtype).monomialDerivation_mem_monomialFiltration_ideal
            (d.degree.comp Q.subtype) (n := ⟨n.val, hQ hn⟩) hn
            (m.val.comp (ρ.comp Q.subtype)) hδ hf
      · rw [character_eq_zero_of_notMem_or_degree_eq_zero d ρ (Or.inl hn) m]
        simp
    · intro x y hx hy
      simpa only [map_add, add_apply] using Submodule.add_mem _ hx hy

end LieAction

variable [Algebra ℚ R] in
/-- The rational Lie algebra uses the restricted scalar action of the coefficient algebra. -/
scoped instance instRatLieAlgebra : LieAlgebra ℚ (tropicalVertexLieAlgebra R d ρ) where
  lie_smul r x y := by
    rw [← smul_one_smul R r y, lie_smul, smul_one_smul]

section BCH

variable [DecidableEq Γ] [Algebra ℚ R]

local notation "ℒ" => grading (R := R) d ρ

/-- The tropical vertex group is the completed BCH group of the logarithmic Lie algebra. -/
abbrev _root_.TauCeti.tropicalVertexGroup := d.completedBCHGroup (R := ℚ)
  (fun n : Γ => (grading (R := R) d ρ n).restrictScalars ℚ)

/-- The order-`k` BCH group acts on the matching coefficient quotient by algebra
automorphisms. -/
def truncatedAction (hQ : d.monoid ≤ Q) (k : ℕ) :
    BCHGroup (d.truncatedLie (R := ℚ) (fun n => (grading (R := R) d ρ n).restrictScalars ℚ) k) →*
      ((R[Q] ⧸ (d.coefficientFiltration Q R).ideal (k + 1)) ≃ₐ[R]
        (R[Q] ⧸ (d.coefficientFiltration Q R).ideal (k + 1))) :=
  letI : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  (d.coefficientFiltration Q R).truncatedBCHAction d ℒ k

/-- The exponential of a field acts at order `k` by exponentiating its induced derivation
on the coefficient quotient. -/
theorem truncatedAction_exp_mk (hQ : d.monoid ≤ Q) (k : ℕ) (x : tropicalVertexLieAlgebra R d ρ) :
    let _ : Fact (d.monoid ≤ Q) := ⟨hQ⟩
    truncatedAction d ρ Q hQ k (BCHGroup.exp (LieSubmodule.Quotient.mk x)) =
      (d.coefficientFiltration Q R).quotientExpLieAction d ℒ k x := by
  let : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  apply AlgEquiv.ext
  intro f
  simp [truncatedAction]

/-- The finite tropical vertex actions commute with truncation of both the wall label
and the coefficient. -/
theorem factor_truncatedAction (hQ : d.monoid ≤ Q) {k l : ℕ} (h : k ≤ l)
    (g : BCHGroup (d.truncatedLie (R := ℚ) (fun n => (ℒ n).restrictScalars ℚ) l))
    (f : R[Q] ⧸ (d.coefficientFiltration Q R).ideal (l + 1)) :
    Ideal.Quotient.factor ((d.coefficientFiltration Q R).antitone (Nat.add_le_add_right h 1))
        (truncatedAction d ρ Q hQ l g f) =
      truncatedAction d ρ Q hQ k
        (BCHGroup.truncationMap d (fun n => (ℒ n).restrictScalars ℚ) h g)
        (Ideal.Quotient.factor ((d.coefficientFiltration Q R).antitone
          (Nat.add_le_add_right h 1)) f) := by
  let : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  exact (d.coefficientFiltration Q R).factor_truncatedBCHAction d ℒ h g f

/-- Integration of the tropical vertex Lie action on the completion of the coefficient algebra. -/
def completedAction (hQ : d.monoid ≤ Q) :
    tropicalVertexGroup (R := R) d ρ →*
      ((d.coefficientFiltration Q R).completion ≃ₐ[R] (d.coefficientFiltration Q R).completion) :=
  letI : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  (d.coefficientFiltration Q R).completedBCHAction d ℒ

/-- At each cutoff the tropical vertex action is the finite BCH action on the coefficient
quotient. -/
@[simp]
theorem projection_completedAction (hQ : d.monoid ≤ Q) (g : tropicalVertexGroup (R := R) d ρ)
    (f : (d.coefficientFiltration Q R).completion) (k : ℕ) :
    (d.coefficientFiltration Q R).projection k (completedAction d ρ Q hQ g f) =
      truncatedAction d ρ Q hQ k (CompletedGroup.projection k g)
        ((d.coefficientFiltration Q R).projection k f) := by
  let : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  exact (d.coefficientFiltration Q R).projection_completedBCHAction d ℒ g f k

end BCH
end Construction

section Faithfulness

variable {R Γ Λ : Type*} [CommRing R] [Algebra ℚ R] [AddCancelCommMonoid Γ] [AddCommGroup Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)

local notation "ℒ" => grading (R := R) d ρ

local instance : Fact (d.monoid ≤ d.monoid) := ⟨le_rfl⟩

private theorem exists_character_apply_ne_zero {n : Γ} {m : characters d ρ R n} (hm : m ≠ 0)
    (hspan : Submodule.span ℚ ((fun p : Γ => (1 : ℚ) ⊗ₜ[ℤ] ρ p) '' d.monoid) = ⊤) :
    ∃ p : d.monoid, m.val (ρ p.val) ≠ 0 := by
  by_contra! h
  let f := m.val.toIntLinearMap.liftBaseChange ℚ
  have hf : f = 0 := LinearMap.ext_on hspan (by
    rintro _ ⟨p, hp, rfl⟩
    simpa [f] using h ⟨p, hp⟩)
  apply hm
  ext v
  simpa [f] using DFunLike.congr_fun hf ((1 : ℚ) ⊗ₜ[ℤ] v)

/-- Positive coefficients detect each Lie cutoff when the spatial images of the positive
monoid span the rational tangent space. -/
theorem isFiltrationDetected
    (hspan : Submodule.span ℚ ((fun p : Γ => (1 : ℚ) ⊗ₜ[ℤ] ρ p) '' d.monoid) = ⊤) :
    IsFiltrationDetected d ℒ ((d.coefficientFiltration d.monoid R).toSubmodule R) where
  exists_lie_not_mem {k x} hx := by
    classical
    rw [d.mem_degreeSubmodule_iff] at hx
    push Not at hx
    obtain ⟨n, hn, hne⟩ := hx
    rw [coe_decompose_apply] at hne
    let m := (directSumEquiv d ρ).symm x n
    have hm : m ≠ 0 := fun h => hne (by simp only [m, h, map_zero])
    have hnP : n ∈ d.monoid := by
      by_contra hnP
      exact hm (character_eq_zero_of_notMem_or_degree_eq_zero d ρ (Or.inl hnP) m)
    obtain ⟨p, hp⟩ := exists_character_apply_ne_zero d ρ hm hspan
    let b := (d.degree p.val).toNat
    have hb : (b : ℤ) = d.degree p.val := Int.toNat_of_nonneg (d.degree_nonneg p.property)
    let nP : d.monoid := ⟨n, hnP⟩
    have hcoeff : (action d ρ d.monoid le_rfl x (AddMonoidAlgebra.single p 1)).coeff
        (nP + p) ≠ 0 := by
      rw [coeff_action_apply_single]
      exact hp
    refine ⟨b, AddMonoidAlgebra.single p 1, ?_, ?_⟩
    · simp only [AlgFiltration.toSubmodule_apply, Submodule.restrictScalars_mem,
        d.mem_coefficientFiltration_ideal_self_iff]
      intro q hq
      obtain rfl := (Finsupp.mem_support_single _ _ _).mp hq |>.1
      exact hb.le
    · intro h
      simp only [lie_eq_action, AlgFiltration.toSubmodule_apply, Submodule.restrictScalars_mem,
        d.mem_coefficientFiltration_ideal_self_iff] at h
      have hnp := h (nP + p) (Finsupp.mem_support_iff.mpr hcoeff)
      rw [AddSubmonoid.coe_add, map_add] at hnp
      have hnP' : d.degree nP.val = d.degree n := rfl
      omega

/-- The completed tropical vertex group acts faithfully on the completed positive monoid algebra
if the positive spatial exponents span the rational tangent space. -/
theorem completedAction_injective [DecidableEq Γ]
    (hspan : Submodule.span ℚ ((fun p : Γ => (1 : ℚ) ⊗ₜ[ℤ] ρ p) '' d.monoid) = ⊤) :
    Function.Injective (completedAction (R := R) d ρ d.monoid le_rfl) := by
  let := isFiltrationDetected (R := R) d ρ hspan
  exact (d.coefficientFiltration d.monoid R).completedBCHAction_injective d ℒ

end Faithfulness

end TauCeti.TropicalVertex
