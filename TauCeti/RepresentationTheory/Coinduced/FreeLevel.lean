/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Evaluation of coinduced forms at a free character level

Values prescribed on representatives of `φ(H) \ G / K` extend uniquely to coinduced
functions of right character `χ` precisely when the two coefficient actions agree on
class stabilizers. At a free level this gives one unrestricted coefficient per class.

This is the evaluation description of algebraic modular forms of Gross, *Algebraic
modular forms*, §§4–6. Compare `New.freeLevelEquiv` in `HeckeEigenforms.lean` under
`grh/src/Lib/Adelic/AutomorphicForms/` of [grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

namespace Representation

open TauCeti

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)
  (c : DoubleCoset.Quotient (φ.range : Set G) K → G)

/-- Values at the representatives extend to a coinduced function of character level if and
only if they obey the left and right covariance laws on each class stabilizer. -/
theorem mem_range_weightSpaceCoindEval_iff (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    {v : DoubleCoset.Quotient (φ.range : Set G) K → V} :
    v ∈ LinearMap.range (weightSpaceCoindEval ρ φ χ c) ↔
      ∀ q (h : H) (k : K), φ h * c q = c q * k → ρ h (v q) = χ k • v q := by
  constructor
  · rintro ⟨f, rfl⟩ q h k he
    simp only [weightSpaceCoindEval_apply]
    rw [← f.val.property h (c q), he, mem_weightSpace_coind_comp_subtype_iff.mp f.property]
  · intro hv
    have hfac (g : G) : ∃ p : H × K, g = φ p.1 * c (DoubleCoset.mk φ.range K g) * p.2 := by
      obtain ⟨_, ⟨h, rfl⟩, k, hk, hg⟩ := DoubleCoset.eq.mp (hc (DoubleCoset.mk φ.range K g))
      exact ⟨(h, ⟨k, hk⟩), hg⟩
    classical
    let f (g : G) : V := ρ (hfac g).choose.1 (χ (hfac g).choose.2 • v (DoubleCoset.mk φ.range K g))
    have heval {g : G} {q : DoubleCoset.Quotient (φ.range : Set G) K}
        (h : H) (k : K) (hg : g = φ h * c q * k) : f g = ρ h (χ k • v q) := by
      have hq : DoubleCoset.mk φ.range K g = q :=
        (DoubleCoset.eq.mpr ⟨φ h, MonoidHom.mem_range.mpr ⟨h, rfl⟩, k, k.property, hg⟩).symm.trans
          (hc q)
      -- Compare two factorizations by moving their discrepancy into the class stabilizer.
      let p := (hfac g).choose
      have hp : g = φ p.1 * c q * p.2 := hq ▸ (hfac g).choose_spec
      have hstab : φ (h⁻¹ * p.1) * c q = c q * (k * p.2⁻¹ : K) := by
        have he := congrArg (fun t ↦ (φ h)⁻¹ * t * (p.2 : G)⁻¹) (hp.symm.trans hg)
        simpa [mul_assoc] using he
      have he := congrArg (fun z : V ↦ χ p.2 • ρ h z) (hv q _ _ hstab)
      have hχ : χ p.2 * (χ k * χ p.2⁻¹) = χ k := by
        rw [mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]
      have hρ : ρ h (ρ (h⁻¹ * p.1) (v q)) = ρ p.1 (v q) := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      rw [map_mul χ, map_smul, ← mul_smul, hχ, hρ] at he
      simpa only [f, p, hq, map_smul] using he
    let F : coindV φ ρ := ⟨f, by
      rw [mem_coindV]
      intro h g
      obtain ⟨⟨a, k⟩, hg⟩ := hfac g
      have hprod : φ h * g = φ (h * a) * c (DoubleCoset.mk φ.range K g) * k := by
        simpa only [map_mul, mul_assoc] using congrArg (φ h * ·) hg
      rw [heval a k hg, heval (h * a) k hprod, map_mul, mul_apply_eq_comp]⟩
    have hF : F ∈ weightSpace ((coind φ ρ).comp K.subtype) χ := by
      rw [mem_weightSpace_coind_comp_subtype_iff]
      intro k g
      obtain ⟨⟨a, l⟩, hg⟩ := hfac g
      -- `F` has underlying function `f`; use the covariance calculation on that function.
      change f (g * k) = χ k • f g
      have hprod : g * k = φ a * c (DoubleCoset.mk φ.range K g) * (l * k : K) := by
        simpa only [Subgroup.coe_mul, mul_assoc] using congrArg (· * (k : G)) hg
      rw [heval a l hg, heval a (l * k) hprod, map_mul, mul_comm, mul_smul, map_smul]
    refine ⟨⟨F, hF⟩, funext fun q ↦ ?_⟩
    rw [weightSpaceCoindEval_apply]
    simpa using heval (q := q) (1 : H) (1 : K) (by simp)

/-- At a free level for an injectively embedded subgroup, all tuples of values on the class
representatives occur, including for nontrivial right characters. -/
theorem weightSpaceCoindEval_surjective (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥) :
    Function.Surjective (weightSpaceCoindEval ρ φ χ c) := by
  intro v
  apply (mem_range_weightSpaceCoindEval_iff ρ φ χ c hc).mpr
  intro q h k he
  have hm : φ h ∈ mackeySubgroup (c q) K φ.range := by
    refine mem_mackeySubgroup_iff.mpr ⟨⟨h, rfl⟩, ?_⟩
    simpa only [mul_assoc, he, ← mul_assoc (c q)⁻¹ (c q), inv_mul_cancel, one_mul] using k.property
  rw [hfree q, Subgroup.mem_bot] at hm
  have hh : h = 1 := hφ (hm.trans (map_one φ).symm)
  have hk : k = 1 := by
    apply Subtype.ext
    simpa [hh] using he.symm
  simp [hh, hk]

/-- At a free level, evaluation on the class representatives is a linear equivalence. -/
noncomputable def weightSpaceCoindEvalEquiv (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥) :
    weightSpace ((coind φ ρ).comp K.subtype) χ ≃ₗ[R]
      (DoubleCoset.Quotient (φ.range : Set G) K → V) :=
  LinearEquiv.ofBijective (weightSpaceCoindEval ρ φ χ c)
    ⟨weightSpaceCoindEval_injective ρ φ χ c hc, weightSpaceCoindEval_surjective ρ φ χ c hφ hc hfree⟩

/-- The linear equivalence evaluates at the selected double coset representatives. -/
@[simp↓] theorem weightSpaceCoindEvalEquiv_apply (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥)
    (f : weightSpace ((coind φ ρ).comp K.subtype) χ)
    (q : DoubleCoset.Quotient (φ.range : Set G) K) :
    weightSpaceCoindEvalEquiv ρ φ χ c hφ hc hfree f q = f.val.val (c q) :=
  weightSpaceCoindEval_apply ρ φ χ c f q

end Representation
