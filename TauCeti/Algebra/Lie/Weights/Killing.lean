/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.Algebra.Lie.Weights.Basic
-- Proof-only: a Killing Lie algebra is finite over the base ring.
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Subalgebra.Cartan.Basic

/-!
# Killing pairings of root spaces

This file records consequences of the non-degeneracy of the Killing form for the root spaces of a
splitting Cartan subalgebra, and for the ideals meeting a Cartan subalgebra trivially.

## Main results

* `TauCeti.killingForm_ne_zero_of_mem_rootSpace`: nonzero vectors in opposite root spaces have
  nonzero Killing pairing.
* `TauCeti.root_add_zsmul_mem_range_iff`: `β + n • α` is a root of `rootSystem H` exactly when
  the weight space of `n • α + β` is non-trivial.
* `RootPairing.Base.mem_rootSpace_iff_forall_lie_coroot`: membership in a root space can be
  checked on the simple coroots of a base.
* `TauCeti.killingForm_eq_sum_root`: on the Cartan subalgebra, `κ(h, h') = ∑_γ γ(h) γ(h')`, and
  `TauCeti.eq_zero_of_forall_root_apply_eq_zero`: the roots separate its points.
* `TauCeti.rootSpace_neg_eq_bot_iff`: the roots are closed under negation, so a functional on the
  Cartan subalgebra is a root exactly when its negative is.
* `TauCeti.subsingleton_of_isEmpty_root`: without roots, `L` is trivial.
* `TauCeti.lie_coroot_eq_smul_of_mem_rootSpace_neg`: a coroot `β^∨` acts on the root space of `-α`
  as the scalar `-⟨α, β^∨⟩`.
* `LieIdeal.eq_bot_of_disjoint_cartan`: an ideal that meets a Cartan subalgebra trivially is zero.
-/

public section

/-- An ideal of a Lie algebra over a field with nondegenerate Killing form that meets a Cartan
subalgebra trivially is zero. -/
theorem LieIdeal.eq_bot_of_disjoint_cartan {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] {J : LieIdeal K L}
    (hJ : Disjoint J.toSubmodule H.toSubmodule) : J = ⊥ :=
  have : FiniteDimensional K L := TauCeti.finite_of_isKilling
  eq_bot_of_isCompl_of_disjoint_cartan J.isCompl_killingCompl hJ

namespace TauCeti

open LieAlgebra LieModule LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- A root of the form `β + n • α` exists in the root system of a Killing Lie algebra exactly when
the Lie weight space of `n • α + β` is nontrivial, for linearly independent roots `α, β`. -/
theorem root_add_zsmul_mem_range_iff {α β : H.root}
    (hlin : LinearIndependent K ![(rootSystem H).root α, (rootSystem H).root β]) (n : ℤ) :
    (rootSystem H).root β + n • (rootSystem H).root α ∈ Set.range (rootSystem H).root ↔
      rootSpace H (n • (α : Weight K H L) + (β : Weight K H L)) ≠ ⊥ := by
  have hab : LinearIndependent K
      ![((α : Weight K H L) : Module.Dual K H), ((β : Weight K H L) : Module.Dual K H)] := by
    simpa only [rootSystem_root_apply] using hlin
  constructor
  · rintro ⟨c, hc⟩
    have hc' : (c.val : H → K) = n • ((α : Weight K H L) : H → K) + (β : Weight K H L) := by
      ext z
      simpa only [rootSystem_root_apply, Weight.toLinear_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_comm] using DFunLike.congr_fun hc z
    simpa only [hc'] using c.val.genWeightSpace_ne_bot
  · intro h
    let c : Weight K H L :=
      ⟨n • ((α : Weight K H L) : H → K) + (β : Weight K H L), h⟩
    have hc : c.IsNonZero := by
      intro hc₀
      -- Definitional equality: `c.IsNonZero` is `(c : H → K) ≠ 0`, so `hc₀` means `c.1 = 0`.
      change n • ((α : Weight K H L) : H → K) + (β : Weight K H L) = 0 at hc₀
      have hrel : (n : K) • ((α : Weight K H L) : Module.Dual K H) +
          (1 : K) • ((β : Weight K H L) : Module.Dual K H) = 0 := by
        ext z
        simpa [Weight.toLinear_apply] using congrFun hc₀ z
      exact one_ne_zero (hab.eq_zero_of_pair hrel).2
    refine ⟨⟨c, by simpa [LieSubalgebra.root] using hc⟩, ?_⟩
    ext z
    simp [c, Weight.toLinear_apply, add_comm]

/-- Nonzero vectors in opposite root spaces have nonzero Killing pairing. -/
theorem killingForm_ne_zero_of_mem_rootSpace {α : Weight K H L} (hα : α.IsNonZero) {e f : L}
    (he : e ∈ rootSpace H α) (he₀ : e ≠ 0) (hf : f ∈ rootSpace H (-α)) (hf₀ : f ≠ 0) :
    killingForm K L e f ≠ 0 := by
  intro hef
  refine he₀ ?_
  rw [← Submodule.mem_bot K, ← ker_killingForm_eq_bot K L]
  refine mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H he fun y hy ↦ ?_
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp <|
    (toSubmodule_rootSpace_eq_span (-α) hα.neg f hf₀ hf).le hy
  simp [hef]

/-- **The Killing form on the Cartan subalgebra is the sum over the roots**:
`κ(h, h') = ∑_γ γ(h) γ(h')`. -/
theorem killingForm_eq_sum_root (h h' : H) :
    killingForm K L h h' = ∑ γ ∈ H.root, γ h * γ h' := by
  have := LinearMap.congr_fun₂ (restrict_killingForm_eq_sum (K := K) (L := L) (H := H)) h h'
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul] at this
  exact this.trans <| Finset.sum_congr rfl fun γ _ ↦
    congrArg₂ (· * ·) (Weight.toLinear_apply K H L γ h) (Weight.toLinear_apply K H L γ h')

omit [CharZero K] in
/-- **The roots separate the points of the Cartan subalgebra**: a point on which every root
vanishes is zero. -/
theorem eq_zero_of_forall_root_apply_eq_zero {h : H} (hh : ∀ γ ∈ H.root, γ h = 0) : h = 0 := by
  -- `h` lies in the kernel of every weight: the zero weight vanishes, and the others are roots.
  have hmem : h ∈ ⨅ α : Weight K H L, α.ker := by
    refine Submodule.mem_iInf _ |>.mpr fun α ↦ ?_
    rw [LinearMap.mem_ker, Weight.toLinear_apply]
    by_cases hα : α.IsZero
    · exact congr_fun hα h
    · exact hh α (by simpa [LieSubalgebra.root] using hα)
  rwa [iInf_ker_weight_eq_bot, Submodule.mem_bot] at hmem

omit [CharZero K] [FiniteDimensional K L] in
/-- The roots of a Lie algebra with non-degenerate Killing form are closed under negation, so a
functional on the Cartan subalgebra is a root exactly when its negative is. -/
@[simp]
theorem rootSpace_neg_eq_bot_iff (χ : H → K) :
    rootSpace H (-χ) = ⊥ ↔ rootSpace H χ = ⊥ := by
  have : FiniteDimensional K L := finite_of_isKilling (R := K) (L := L)
  have key (ψ : H → K) (hψ : rootSpace H ψ ≠ ⊥) : rootSpace H (-ψ) ≠ ⊥ :=
    (-(⟨ψ, hψ⟩ : Weight K H L)).genWeightSpace_ne_bot
  exact not_iff_not.mp ⟨fun h ↦ neg_neg χ ▸ key (-χ) h, key χ⟩

omit [CharZero K] in
/-- **Without roots a Lie algebra with non-degenerate Killing form is trivial.** If there are no
roots, `L` is its Cartan subalgebra, which is abelian, and an abelian Killing Lie algebra is
zero. -/
theorem subsingleton_of_isEmpty_root [IsEmpty H.root] : Subsingleton L := by
  have hnz (α : Weight K H L) : ¬α.IsNonZero := fun hα ↦
    IsEmpty.false (⟨α, by simpa [LieSubalgebra.root] using hα⟩ : H.root)
  have htop : H.toLieSubmodule = ⊤ := by
    simpa [hnz] using cartan_sup_iSup_rootSpace_eq_top (H := H)
  have hH : H = ⊤ := H.toSubmodule_eq_top.mp <| by
    rw [← LieSubalgebra.coe_toLieSubmodule, htop, LieSubmodule.top_toSubmodule]
  have : IsLieAbelian L :=
    (H.incl.range_eq_top.mp (H.incl_range.trans hH)).isLieAbelian inferInstance
  exact subsingleton_of_isKilling_of_isLieAbelian K L

/-- **A coroot acts on the root space of `-α` through the Cartan integer**: `β^∨` acts on
`L₍₋α₎` as the scalar `-⟨α, β^∨⟩`. -/
theorem lie_coroot_eq_smul_of_mem_rootSpace_neg {α : H.root} (β : H.root) {x : L}
    (hx : x ∈ rootSpace H ((-(α : Weight K H L) : Weight K H L) : H → K)) :
    ⁅((rootSystem H).coroot β : L), x⁆ = (-(rootSystem H).pairing α β) • x := by
  rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hx,
    rootSystem_pairing_apply]
  simp

end TauCeti

namespace RootPairing.Base

open LieAlgebra LieModule LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

/-- **Membership in a root space can be checked on the simple coroots**, because they form a basis
of the Cartan subalgebra. -/
theorem mem_rootSpace_iff_forall_lie_coroot (b : (rootSystem H).Base) (χ : Module.Dual K H)
    {x : L} : x ∈ rootSpace H (χ : H → K) ↔
      ∀ k : b.support, ⁅(((rootSystem H).coroot k : H) : L), x⁆ = χ ((rootSystem H).coroot k) • x :=
  ⟨fun hx _ ↦ lie_eq_smul_of_mem_rootSpace hx _, fun hx ↦ weightSpace_le_genWeightSpace L _
    ((b.toCoweightBasis.mem_weightSpace_iff_forall_basis χ x).2 fun k ↦ by simpa using hx k)⟩

end RootPairing.Base
