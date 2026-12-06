/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Level
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.GroupTheory.DoubleCoset.DeltaForm
import TauCeti.GroupTheory.DoubleCoset.Mass
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Coinduced character levels with trivial stabilizers

Prescribed values on double coset representatives extend to a coinduced character level exactly
when the left and right covariance laws agree on the stabilizers. When the inducing
homomorphism is injective and the class stabilizers are trivial, each class
representative can be assigned an arbitrary coefficient vector. The delta form on that class
extends the assignment equivariantly, even when the set of classes is infinite. This is the
evaluation description used for free levels of algebraic modular forms (Gross, *Algebraic modular
forms*, Israel J. Math. 113 (1999), §§4–6).
-/

public section

open TauCeti

namespace Representation

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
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

/-- If the inducing homomorphism is injective and the class stabilizers are trivial, then every
assignment of values to the double coset representatives extends to a coinduced character-level
function. No finiteness assumption on the class set is needed. -/
theorem weightSpaceCoindEval_surjective (hφ : Function.Injective φ)
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) K φ.range = ⊥) :
    Function.Surjective (weightSpaceCoindEval ρ φ χ c) := by
  let ρ' := ρ.comp (MonoidHom.ofInjective hφ).symm.toMonoidHom
  let : DistribMulAction φ.range V := .compHom V ρ'
  have hsmul (a : φ.range) (w : V) : a • w = ρ' a w := by
    rw [MulAction.compHom_smul_def ρ', Module.End.smul_def]
  let : SMulCommClass R φ.range V := ⟨fun r a w ↦ by
    simp only [hsmul, LinearMap.map_smul]⟩
  intro v
  let f (g : G) :=
    deltaForm φ.range χ (c (DoubleCoset.mk φ.range K g)) (v (DoubleCoset.mk φ.range K g)) g
  have hleft (h : H) (g : G) : f (φ h * g) = ρ h (f g) := by
    let a := MonoidHom.ofInjective hφ h
    have ha : (a : G) = φ h := MonoidHom.ofInjective_apply hφ
    have hact : a • f g = ρ h (f g) := by
      simp only [hsmul, ρ', a, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
    rw [← ha]
    simpa only [f, DoubleCoset.mk_mem_mul a g, deltaForm_mul_left] using hact
  have hright (u : K) (g : G) : f (g * u) = χ u • f g := by
    dsimp only [f]
    rw [DoubleCoset.mk_mul_mem u g, deltaForm_mul_right (hk := fun _ ↦ Commute.all _ _)]
  let F : coindV φ ρ := ⟨f, mem_coindV.2 hleft⟩
  refine ⟨⟨F, mem_weightSpace_coind_comp_subtype_iff.mpr hright⟩, ?_⟩
  funext q
  have hval : f (c q) = v q := by
    dsimp only [f]
    rw [hc q, deltaForm_self_of_eq_bot χ _ (hfree q)]
  rw [weightSpaceCoindEval_apply]
  exact hval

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
  rw [e.finrank_eq]
  cases finite_or_infinite Q with
  | inl hfin =>
    let : Fintype Q := Fintype.ofFinite Q
    rw [Module.finrank, rank_fun_eq_lift_mul]
    simp only [Cardinal.toNat_mul, Cardinal.toNat_natCast, Cardinal.toNat_lift, Module.finrank,
      Nat.card_eq_fintype_card]
  | inr hinf =>
    rw [Nat.card_eq_zero_of_infinite, zero_mul]
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact Module.finrank_zero_of_subsingleton
    let b := Module.Free.chooseBasis R V
    obtain ⟨i⟩ := b.index_nonempty
    have hi := Pi.linearIndependent_single (fun _ : Q ↦ b) (fun _ ↦ b.linearIndependent)
    have hrank := (hi.comp (fun q : Q ↦ ⟨q, i⟩) (fun _ _ he ↦ congrArg Sigma.fst he)).aleph0_le_rank
    exact Cardinal.toNat_apply_of_aleph0_le hrank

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
