/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TwistedKernel
public import TauCeti.Topology.Algebra.Module.Submodule
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Complex.QuasiPeriodic.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.PhaseFrame

/-!
# Twisted kernels in a quasi-periodic holomorphic frame

Let `∂bar v + ν v = 0` be a complex-linear Cauchy–Riemann equation on `ℂ`, and let `a` be a nowhere
vanishing solution which is quasi-periodic for a lattice `Λ ⊆ ℂ` with a unitary multiplier
`ψ : Λ → S¹`, that is, `a (z + γ) = ψ(γ) a(z)`. If `ν` is `Λ`-periodic, the equation is that of a
holomorphic line bundle on the torus `ℂ ⧸ Λ`, and `a` identifies this line bundle with the flat line
of holonomy `ψ⁻¹`.

Real sign characters `χ : Λ → ℤ/2` twist the equation: one looks for solutions with
`v (z + γ) = (-1) ^ χ(γ) v(z)` (`TauCeti.signTwisted`). Dividing by `a` turns such a solution into
an entire function with the unitary multiplier `(-1) ^ χ / ψ`, which is bounded, hence constant by
Liouville's theorem, and vanishes unless the multiplier is trivial. So:

* the equation twisted by `χ` has a nonzero solution exactly when `ψ = (-1) ^ χ`
  (`TauCeti.signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic`);
* the equation has no nonzero solution on any finite cover `ℂ ⧸ Λ'`, for any sign character of
  `Λ'`, exactly when `ψ` has infinite order
  (`TauCeti.forall_signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic`).

The second condition is the nondegeneracy which Taubes requires of a pseudoholomorphic torus of
square zero in a symplectic four-manifold, so that all its multiple covers can be counted.

## Main results

* `TauCeti.signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic`
* `TauCeti.forall_signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic`

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the twisted normal operators of a torus and of its covers).
-/

public section

open Complex ComplexConjugate

namespace TauCeti

variable {Λ : AddSubgroup ℂ} {ν a : ℂ → ℂ} {ψ : AddChar Λ Circle}

/-- **Twisted solutions in a quasi-periodic frame.** Let `a` be a nowhere vanishing `C¹` solution of
`∂bar a + ν a = 0` on `ℂ` with unitary multiplier `ψ` for a full lattice `Λ`. For a sign character
`χ` of `Λ`, the equation `∂bar v + ν v = 0` has no nonzero `C¹` solution twisted by `χ` if and only
if `ψ` is not the character `(-1) ^ χ`. -/
theorem signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic
    [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
    (ha : ContDiff ℝ 1 a) (ha₀ : ∀ z, a z ≠ 0)
    (haν : ∀ z, conjWirtingerDeriv a z 1 + ν z * a z = 0)
    (haψ : ∀ (γ : Λ) z, a (z + γ) = ψ γ * a z) (χ : Λ →+ ZMod 2) :
    signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν 0 = ⊥ ↔
      ψ ≠ ZMod.toCircle.compAddMonoidHom χ := by
  refine ⟨fun h hψ ↦ ha₀ 0 (congrFun ((Submodule.eq_bot_iff _).1 h a ⟨?_, ?_⟩) 0), fun hψ ↦ ?_⟩
  · refine mem_signTwisted.2 fun γ z ↦ ?_
    rw [ZMod.neg_one_uzpow_smul_eq_toCircle_mul, AddSubgroup.coe_subtype, haψ, hψ,
      AddChar.compAddMonoidHom_apply]
  · exact mem_contDiffCauchyRiemannKernel.2 ⟨mem_cauchyRiemannKernel.2
      ⟨ha.differentiable one_ne_zero, fun z ↦ by simpa using haν z⟩, ha⟩
  refine (Submodule.eq_bot_iff _).2 fun v ⟨hvχ, hv⟩ ↦ ?_
  -- The quotient `v / a` is entire, with multiplier `(-1) ^ χ / ψ`.
  have hw : (a⁻¹ * fun z ↦ v (0 + 1 * z)) ∈ contDiffCauchyRiemannKernel 0 0 :=
    inv_mul_comp_affine_mem_contDiffCauchyRiemannKernel ha ha₀
      (fun z ↦ by
        -- The frame equation `ν + ∂bar a / a = 0`.
        have h : ν z + conjWirtingerDeriv a z 1 / a z = 0 := by
          rw [add_div' _ _ _ (ha₀ z), div_eq_zero_iff]
          exact .inl (by linear_combination haν z)
        simpa only [Pi.zero_apply, map_one, one_mul, zero_add] using h.symm)
      (fun z ↦ by simp) hv
  simp only [zero_add, one_mul] at hw
  obtain ⟨hwd, hwe⟩ := mem_cauchyRiemannKernel.1 (mem_contDiffCauchyRiemannKernel.1 hw).1
  have hwC : Differentiable ℂ (a⁻¹ * v) := fun z ↦
    (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero (hwd z)).2 (by simpa using hwe z)
  have hwψ (γ : Λ) (z : ℂ) : (a⁻¹ * v) (z + γ) =
      ((ZMod.toCircle.compAddMonoidHom χ * ψ⁻¹) γ : Circle) • (a⁻¹ * v) z := by
    have h := mem_signTwisted.1 hvχ γ z
    rw [ZMod.neg_one_uzpow_smul_eq_toCircle_mul, AddSubgroup.coe_subtype] at h
    simp only [mul_apply, AddChar.inv_apply', AddChar.compAddMonoidHom_apply, Circle.smul_def,
      smul_eq_mul, Circle.coe_mul, Circle.coe_inv, Pi.mul_apply, Pi.inv_apply]
    rw [h, haψ]
    ring
  have hw0 : a⁻¹ * v = 0 :=
    hwC.eq_zero_of_add_eq_smul (L := Λ.toIntSubmodule)
      (ψ := ZMod.toCircle.compAddMonoidHom χ * ψ⁻¹) (fun h ↦ hψ (mul_inv_eq_one.1 h).symm)
      fun z γ ↦ hwψ γ z
  funext z
  simpa [ha₀ z] using congrFun hw0 z

/-- The kernel of a circle-valued character of finite order has finite index. -/
private theorem index_ker_ne_zero_of_isOfFinOrder {A : Type*} [AddGroup A] {ψ : AddChar A Circle}
    (hψ : IsOfFinOrder ψ) : ψ.toAddMonoidHom.ker.index ≠ 0 := by
  obtain ⟨n, hn, hψn⟩ := isOfFinOrder_iff_pow_eq_one.1 hψ
  -- The values of `ψ` are `n`-th roots of unity, of which there are finitely many.
  have hr : (ψ.toAddMonoidHom.range : Set (Additive Circle)).Finite := by
    refine ((Circle.finite_setOf_pow_eq_one hn.ne').preimage
      Additive.toMul.injective.injOn).subset ?_
    rintro _ ⟨γ, rfl⟩
    rw [Set.mem_preimage, Set.mem_ofPred_eq, AddChar.toAddMonoidHom_apply, toMul_ofMul,
      ← pow_apply, hψn, one_apply]
  have : Finite ψ.toAddMonoidHom.range := hr.to_subtype
  rw [AddSubgroup.index_ker]
  exact Nat.card_pos.ne'

/-- **Twisted solutions on finite covers in a quasi-periodic frame.** Let `a` be a nowhere vanishing
`C¹` solution of `∂bar a + ν a = 0` on `ℂ` with unitary multiplier `ψ` for a full lattice `Λ`. The
equation `∂bar v + ν v = 0` has no nonzero `C¹` solution twisted by a sign character of a subgroup
of finite index in `Λ` if and only if no positive power of `ψ` is trivial. -/
theorem forall_signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic
    [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
    (ha : ContDiff ℝ 1 a) (ha₀ : ∀ z, a z ≠ 0)
    (haν : ∀ z, conjWirtingerDeriv a z 1 + ν z * a z = 0)
    (haψ : ∀ (γ : Λ) z, a (z + γ) = ψ γ * a z) :
    (∀ Λ' ≤ Λ, Λ'.relIndex Λ ≠ 0 → ∀ χ : Λ' →+ ZMod 2,
      signTwisted ℝ Λ'.subtype χ ⊓ contDiffCauchyRiemannKernel ν 0 = ⊥) ↔ ¬IsOfFinOrder ψ := by
  -- On a subgroup of finite index `a` is quasi-periodic for the restriction of `ψ`.
  have key (Λ' : AddSubgroup ℂ) (h : Λ' ≤ Λ) (h₀ : Λ'.relIndex Λ ≠ 0) (χ : Λ' →+ ZMod 2) :
      signTwisted ℝ Λ'.subtype χ ⊓ contDiffCauchyRiemannKernel ν 0 = ⊥ ↔
        ψ.compAddMonoidHom (AddSubgroup.inclusion h) ≠ ZMod.toCircle.compAddMonoidHom χ := by
    have : DiscreteTopology Λ' := .of_subset ‹DiscreteTopology Λ› h
    have : IsZLattice ℝ Λ'.toIntSubmodule :=
      IsZLattice.of_relIndex_ne_zero (L₂ := Λ.toIntSubmodule) (by simpa)
    exact signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic
      (ψ := ψ.compAddMonoidHom (AddSubgroup.inclusion h)) ha ha₀ haν
      (fun γ z ↦ haψ (AddSubgroup.inclusion h γ) z) χ
  refine ⟨fun hN hψ ↦ ?_, fun hψ Λ' h h₀ χ ↦ (key Λ' h h₀ χ).2 fun hχ ↦ hψ ?_⟩
  · -- The kernel of `ψ`, which has finite index, has no twisted solutions.
    let K : AddSubgroup ℂ := ψ.toAddMonoidHom.ker.map Λ.subtype
    have hK : K ≤ Λ := AddSubgroup.map_subtype_le _
    have hK₀ : K.relIndex Λ ≠ 0 := by
      have h := AddSubgroup.relIndex_map_map_of_injective ψ.toAddMonoidHom.ker ⊤
        Λ.subtype_injective
      rw [← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype,
        AddSubgroup.relIndex_top_right] at h
      exact h ▸ index_ker_ne_zero_of_isOfFinOrder hψ
    refine (key K hK hK₀ 0).1 (hN K hK hK₀ 0) ?_
    refine DFunLike.ext _ _ ?_
    rintro ⟨_, γ, hγ, rfl⟩
    have hγ' : ψ γ = 1 := by
      simpa only [SetLike.mem_coe, AddMonoidHom.mem_ker, AddChar.toAddMonoidHom_apply,
        ofMul_eq_zero] using hγ
    simp only [AddChar.compAddMonoidHom_apply, zero_apply, AddChar.map_zero_eq_one]
    refine (congrArg ψ (Subtype.ext ?_)).trans hγ'
    simp
  · refine isOfFinOrder_iff_pow_eq_one.2 ⟨Λ'.relIndex Λ * 2, by positivity, ?_⟩
    ext γ
    have hγ : Λ'.relIndex Λ • γ ∈ Λ'.addSubgroupOf Λ := AddSubgroup.nsmul_index_mem _ γ
    have h2 : ψ (Λ'.relIndex Λ • γ) = ZMod.toCircle (χ ⟨_, AddSubgroup.mem_addSubgroupOf.1 hγ⟩) :=
      DFunLike.congr_fun hχ ⟨_, AddSubgroup.mem_addSubgroupOf.1 hγ⟩
    rw [pow_apply, pow_mul, ← AddChar.map_nsmul_eq_pow, h2, ← AddChar.map_nsmul_eq_pow,
      CharTwo.two_nsmul, AddChar.map_zero_eq_one, one_apply]

end TauCeti
