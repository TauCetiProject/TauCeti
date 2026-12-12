/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.GroupTheory.DoubleCoset.Mass
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# Coinduced character levels with trivial stabilizers

Prescribed values on double coset representatives extend to a coinduced character level exactly
when the left and right covariance laws agree on the stabilizers. When the inducing
homomorphism is injective and the class stabilizers are trivial, each class
representative can be assigned an arbitrary coefficient vector, even when the set of classes
is infinite. This is the evaluation description used for free levels of algebraic modular forms
(Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6).
-/

public section

open TauCeti

namespace Representation

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)
  (c : DoubleCoset.Quotient (φ.range : Set G) K → G)

/-- Compatibility at a representative makes the evaluation formula independent of the
left and right factors used to reach a point in its double coset. -/
private theorem coindEval_eq_of_mul_eq (x : G) (v : V)
    (hv : ∀ (h : H) (k : K), φ h * x = x * k → ρ h v = χ k • v)
    {a h : H} {b k : K} (he : φ a * x * b = φ h * x * k) :
    ρ a (χ b • v) = ρ h (χ k • v) := by
  have hstab : φ (h⁻¹ * a) * x = x * (k * b⁻¹ : K) := by
    -- Cancel the left factor from the second factorization and the right factor from the first.
    have hcanc := congrArg (fun g : G ↦ (φ h)⁻¹ * g * (b : G)⁻¹) he
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    group at hcanc ⊢
    exact hcanc
  have hb : χ b * χ b⁻¹ = 1 := by
    simpa only [mul_inv_cancel, map_one] using (χ.map_mul b b⁻¹).symm
  have hχ : χ b * (χ k * χ b⁻¹) = χ k := by
    simpa only [hb, mul_one] using mul_left_comm (χ b) (χ k) (χ b⁻¹)
  have hρ : ρ h (ρ (h⁻¹ * a) v) = ρ a v := by
    simpa only [map_mul, mul_apply_eq_comp] using
      congrArg (fun t : H ↦ ρ t v) (mul_inv_cancel_left h a)
  have heval := congrArg (fun z : V ↦ χ b • ρ h z) (hv _ _ hstab)
  simpa only [map_mul χ, map_smul, ← mul_smul, hχ, hρ] using heval

/-- Choose an extension of compatible class values. It obeys the evaluation formula for
any double-coset factorization, not just the chosen one. -/
private theorem exists_coindEval_extension (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    {v : DoubleCoset.Quotient (φ.range : Set G) K → V}
    (hv : ∀ q (h : H) (k : K), φ h * c q = c q * k → ρ h (v q) = χ k • v q) :
    ∃ f : G → V, ∀ q (h : H) (k : K), f (φ h * c q * k) = ρ h (χ k • v q) := by
  -- Mathlib's double-coset equality gives the factors; choose a preimage of the left one.
  have hfac (g : G) : ∃ p : H × K, g = φ p.1 * c (DoubleCoset.mk φ.range K g) * p.2 := by
    obtain ⟨a, ha, k, hk, hg⟩ := DoubleCoset.eq.mp (hc (DoubleCoset.mk φ.range K g))
    obtain ⟨h, rfl⟩ := MonoidHom.mem_range.mp ha
    exact ⟨(h, ⟨k, hk⟩), hg⟩
  refine ⟨fun g ↦ ρ (hfac g).choose.1 (χ (hfac g).choose.2 • v (DoubleCoset.mk φ.range K g)),
    fun q h k ↦ ?_⟩
  generalize hg : φ h * c q * k = g
  have hq : DoubleCoset.mk φ.range K g = q :=
    (DoubleCoset.eq.mpr ⟨φ h, MonoidHom.mem_range.mpr ⟨h, rfl⟩, k, k.property, hg.symm⟩).symm.trans
      (hc q)
  have hp : g = φ (hfac g).choose.1 * c q * (hfac g).choose.2 :=
    hq ▸ (hfac g).choose_spec
  simpa only [hq] using coindEval_eq_of_mul_eq ρ φ χ (c q) (v q) (hv q) (hp.symm.trans hg.symm)

/-- Values at the representatives extend to a coinduced function of character level if and
only if they obey the left and right covariance laws on each class stabilizer. -/
theorem mem_range_weightSpaceCoindEval_iff (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    {v : DoubleCoset.Quotient (φ.range : Set G) K → V} :
    v ∈ LinearMap.range (weightSpaceCoindEval ρ φ χ c) ↔
      ∀ q (h : H) (k : K), φ h * c q = c q * k → ρ h (v q) = χ k • v q := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f, rfl⟩ q h k he
    simp only [weightSpaceCoindEval_apply]
    rw [← mem_coindV.mp f.val.property h (c q), he,
      mem_weightSpace_coind_comp_subtype_iff.mp f.property]
  · intro hv
    obtain ⟨f, heval⟩ := exists_coindEval_extension ρ φ χ c hc hv
    -- Keep the factorization witnesses in `G` until the left factor is lifted to `H`.
    have hfac (g : G) := DoubleCoset.eq.mp (hc (DoubleCoset.mk φ.range K g))
    let F : coindV φ ρ := ⟨f, by
      rw [mem_coindV]
      intro h g
      obtain ⟨a, ha, k, hk, hg⟩ := hfac g
      obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp ha
      have hl := heval (DoubleCoset.mk φ.range K g) (h * a) ⟨k, hk⟩
      rw [hg, heval _ a ⟨k, hk⟩]
      simpa only [map_mul, mul_assoc, mul_apply_eq_comp] using hl⟩
    have hF : F ∈ weightSpace ((coind φ ρ).comp K.subtype) χ := by
      rw [mem_weightSpace_coind_comp_subtype_iff]
      intro k g
      obtain ⟨a, ha, l, hl, hg⟩ := hfac g
      obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp ha
      have hr := heval (DoubleCoset.mk φ.range K g) a (⟨l, hl⟩ * k)
      simp only [F]
      rw [hg, heval _ a ⟨l, hl⟩]
      simpa only [Subgroup.coe_mul, ← mul_assoc, map_mul, mul_comm (χ ⟨l, hl⟩) (χ k),
        mul_smul, map_smul] using hr
    refine ⟨⟨F, hF⟩, funext fun q ↦ ?_⟩
    rw [weightSpaceCoindEval_apply]
    simpa only [map_one, one_mul, Subgroup.coe_one, mul_one, one_apply_eq_self, one_smul] using
      heval q 1 1

/-- If the inducing homomorphism is injective and the class stabilizers are trivial, then every
assignment of values to the double coset representatives extends to a coinduced character-level
function. No finiteness assumption on the class set is needed. -/
theorem weightSpaceCoindEval_surjective (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥) :
    Function.Surjective (weightSpaceCoindEval ρ φ χ c) := by
  intro v
  apply LinearMap.mem_range.mp ((mem_range_weightSpaceCoindEval_iff ρ φ χ c hc).mpr ?_)
  intro q h k he
  have hconj : (c q)⁻¹ * φ h * c q = k := by
    rw [mul_assoc, he, inv_mul_cancel_left]
  have hh : φ h = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← hfree q, mem_mackeySubgroup_iff, hconj]
    exact ⟨MonoidHom.mem_range.mpr ⟨h, rfl⟩, k.property⟩
  have hk : k = 1 := by
    apply Subtype.ext
    simpa only [hh, mul_one, inv_mul_cancel, Subgroup.coe_one] using hconj.symm
  have hh' : h = 1 := hφ (hh.trans φ.map_one.symm)
  simp only [hh', hk, map_one, one_apply_eq_self, one_smul]

/-- If the inducing homomorphism is injective and the class stabilizers are trivial, evaluation
on representatives identifies the coinduced character level with one copy of the coefficient
module per double coset, taken as a product. -/
noncomputable def weightSpaceCoindEvalEquiv (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥) :
    weightSpace ((coind φ ρ).comp K.subtype) χ ≃ₗ[R]
      (DoubleCoset.Quotient (φ.range : Set G) K → V) :=
  LinearEquiv.ofBijective (weightSpaceCoindEval ρ φ χ c)
    ⟨weightSpaceCoindEval_injective ρ φ χ c hc, weightSpaceCoindEval_surjective ρ φ χ c hφ hc hfree⟩

/-- The equivalence evaluates the underlying function at the chosen representative. -/
-- Evaluate before `MonoidHom.coe_range` normalizes the dependent index type.
@[simp↓]
theorem weightSpaceCoindEvalEquiv_apply (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥)
    (f : weightSpace ((coind φ ρ).comp K.subtype) χ)
    (q : DoubleCoset.Quotient (φ.range : Set G) K) :
    weightSpaceCoindEvalEquiv ρ φ χ c hφ hc hfree f q = f.val.val (c q) :=
  weightSpaceCoindEval_apply ρ φ χ c f q

section Finrank

variable [StrongRankCondition R] [Module.Free R V]

/-- At a free character level, the natural-valued rank equals the class count times the
coefficient rank, including the zero convention for an infinite class set. -/
theorem finrank_weightSpace_coind_of_free (hφ : Function.Injective φ)
    (hfree : ∀ g, mackeySubgroup g K φ.range = ⊥) :
    Module.finrank R (weightSpace ((coind φ ρ).comp K.subtype) χ) =
      Nat.card (DoubleCoset.Quotient (φ.range : Set G) K) * Module.finrank R V := by
  classical
  let Q := DoubleCoset.Quotient (φ.range : Set G) K
  let e := weightSpaceCoindEvalEquiv ρ φ χ (fun q : Q ↦ q.out) hφ DoubleCoset.out_eq'
    (fun q ↦ hfree q.out)
  exact e.finrank_eq.trans (Module.finrank_fun_eq_nat_card_mul R Q V)

/-- At nested free character levels of finite relative index, restricting the character multiplies
the natural-valued rank by the relative index. -/
theorem relIndex_mul_finrank_weightSpace_coind {J : Subgroup G} (hle : J ≤ K)
    [J.IsFiniteRelIndex K] (hφ : Function.Injective φ)
    (hfree : ∀ g, mackeySubgroup g K φ.range = ⊥) :
    J.relIndex K * Module.finrank R (weightSpace ((coind φ ρ).comp K.subtype) χ) =
      Module.finrank R (weightSpace ((coind φ ρ).comp J.subtype)
        (χ.comp (Subgroup.inclusion hle))) := by
  have hfreeJ (g : G) : mackeySubgroup g J φ.range = ⊥ :=
    eq_bot_mono (mackeySubgroup_mono_left hle) (hfree g)
  rw [finrank_weightSpace_coind_of_free ρ φ χ hφ hfree,
    finrank_weightSpace_coind_of_free ρ φ _ hφ hfreeJ, ← mul_assoc]
  congr 1
  have hmass := orbitMass_eq_relIndex_mul_of_le (α := G ⧸ φ.range) hle
  rw [orbitMass_eq_natCard_of_mackeySubgroup_eq_bot hfreeJ,
    orbitMass_eq_natCard_of_mackeySubgroup_eq_bot hfree] at hmass
  exact_mod_cast hmass.symm

end Finrank

end Representation
