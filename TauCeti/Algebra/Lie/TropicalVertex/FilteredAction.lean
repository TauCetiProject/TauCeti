/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtered.Action
public import TauCeti.Algebra.Lie.TropicalVertex.Action
public import TauCeti.Algebra.PositiveDegrees.Filtration
import TauCeti.Algebra.MonoidAlgebra.Filtration.Derivation

/-!
# The filtered tropical vertex Lie action

The tropical vertex Lie action raises the monomial filtration of the coefficient algebra.
In the positive monoid algebra, a monomial can detect a Lie character whenever the positive
spatial exponents span the rational tangent space. The detecting monomial can have degree
higher than the cutoff at which the character first appears.

Use `open scoped TauCeti.TropicalVertex` to select the scoped Lie action and
filtration-raising instance.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei) at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0), in
`Mei/Algebra/Lie/Logarithmic/Coefficient.lean` and `Detection.lean`.
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
See T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
Example 2.1(i).
-/

public noncomputable section

open AddMonoidAlgebra
open scoped TensorProduct

namespace TauCeti.TropicalVertex

section Raising

variable {R Γ Λ : Type*} [CommRing R] [AddCommMonoid Γ] [AddCommMonoid Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (Q : AddSubmonoid Γ)

variable [Fact (d.monoid ≤ Q)] in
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

end Raising

section Detection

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

end Detection

end TauCeti.TropicalVertex
