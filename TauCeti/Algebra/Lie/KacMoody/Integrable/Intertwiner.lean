/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.HighestWeight
public import TauCeti.Algebra.Lie.KacMoody.Reflection
import TauCeti.Algebra.Lie.InnerAutomorphism.LocallyNilpotent
import TauCeti.Algebra.Lie.Sl2.Weyl.ExtremeVector

/-!
# Simple Weyl intertwiners on Kac–Moody modules

When the two Chevalley generators at a node act locally nilpotently, the product
`exp(eᵢ) exp(-fᵢ) exp(eᵢ)` defines a linear automorphism of the module. It implements
the simple Weyl automorphism of the algebra and maps each weight space onto its
reflected weight space. When all Chevalley generators act locally nilpotently, conjugation
by these operators shows that every real root vector acts locally nilpotently.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §3.8.
-/

public section

open LieAlgebra LieModule Module Module.End

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]

local notation "ρ" => toEnd K (PresentedLieAlgebra R) M

/-- Restrict scalars to `ℚ` to exponentiate the adjoint action of the simple generators. -/
noncomputable local instance : LieAlgebra ℚ (PresentedLieAlgebra R) := ratLieAlgebra K _

section Simple

variable {i : I}
  (he : ∀ m : M, ∃ n : ℕ,
    (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ n) m = 0)
  (hf : ∀ m : M, ∃ n : ℕ,
    (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) m = 0)

/-- The simple Weyl intertwiner is the linear equivalence
`exp(eᵢ) exp(-fᵢ) exp(eᵢ)` on a module where the two generators act locally nilpotently. -/
noncomputable def simpleWeylIntertwiner : M ≃ₗ[K] M :=
  let : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  let E := locallyNilpotentExp (ρ (positiveGenerator R i)) he
  let F := locallyNilpotentExp (ρ (negativeGenerator R i)) hf
  E.trans (F.symm.trans E)

/-- Evaluation of the simple Weyl intertwiner as three successive exponentials. -/
theorem simpleWeylIntertwiner_apply (m : M) :
    simpleWeylIntertwiner he hf m =
      let : Module ℚ M := Module.compHom M (algebraMap ℚ K)
      locallyNilpotentExp (ρ (positiveGenerator R i)) he
        ((locallyNilpotentExp (ρ (negativeGenerator R i)) hf).symm
          (locallyNilpotentExp (ρ (positiveGenerator R i)) he m)) := by
  simp only [simpleWeylIntertwiner, LinearEquiv.trans_apply]

/-- The simple Weyl intertwiner implements the simple Weyl automorphism of the algebra. -/
theorem simpleWeylIntertwiner_apply_lie (x : PresentedLieAlgebra R) (m : M) :
    simpleWeylIntertwiner he hf ⁅x, m⁆ =
      ⁅weylAut R i x, simpleWeylIntertwiner he hf m⁆ := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  have hf' : ∀ m : M, ∃ n : ℕ, (ρ (-negativeGenerator R i) ^ n) m = 0 := by
    simpa only [map_neg, neg_pow_apply_eq_zero_iff] using hf
  have hF := (locallyNilpotentExp_symm _ hf).trans
    (locallyNilpotentExp_congr _ _ hf' (map_neg ρ _).symm)
  simp only [simpleWeylIntertwiner_apply, hF, weylAut_apply]
  rw [locallyNilpotentExp_toEnd_apply_lie (locallyNilpotent_positiveGenerator R i) he,
    locallyNilpotentExp_toEnd_apply_lie _ hf',
    locallyNilpotentExp_toEnd_apply_lie (locallyNilpotent_positiveGenerator R i) he]

/-- On a highest vector of the simple `sl₂` action, of coroot weight `n`, the Weyl intertwiner
acts by the signed divided power `(-1)ⁿ fᵢⁿ / n!`. -/
theorem simpleWeylIntertwiner_apply_of_highest (hii : A i i = 2) {m : M} {n : ℕ}
    (hh : ⁅cartanElement R (R.coroot i), m⁆ = n • m)
    (hm : ⁅positiveGenerator R i, m⁆ = 0) :
    simpleWeylIntertwiner he hf m =
      ((-1 : K) ^ n * (n.factorial : K)⁻¹) • (ρ (negativeGenerator R i) ^ n) m := by
  let : Module ℚ M := Module.compHom M (algebraMap ℚ K)
  by_cases hi : cartanElement R (R.coroot i) = 0
  · let : HasUniqueDiv (PresentedLieAlgebra R) := HasUniqueDiv.of_module_rat _
    have t := isSl2TripleOrZero_generators (R := R) hii
    have hE := t.e_eq_zero_iff.mpr hi
    have hF := t.f_eq_zero_iff.mpr hi
    rw [simpleWeylIntertwiner_apply]
    simp only [hE, hF, map_zero, locallyNilpotentExp_zero, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply]
    rw [hi, zero_lie, ← Nat.cast_smul_eq_nsmul K, eq_comm, smul_eq_zero,
      Nat.cast_eq_zero] at hh
    rcases hh with rfl | rfl <;> simp
  · have t := isSl2Triple_generators hii hi
    have hf' : ∀ m : M, ∃ n : ℕ, (ρ (-negativeGenerator R i) ^ n) m = 0 := by
      simpa only [map_neg, neg_pow_apply_eq_zero_iff] using hf
    have h := t.locallyNilpotentExp_e_neg_f_e_apply_of_highest he hf' hh hm
    simp only [simpleWeylIntertwiner_apply, locallyNilpotentExp_symm]
    simpa only [map_neg, ← algebraMap_smul K, map_mul, map_pow, map_neg, map_one, map_inv₀,
      map_natCast] using h

variable (hdiag : ∀ i, A i i = 2)

/-- The simple Weyl intertwiner maps the weight space of `μ` onto that of `sᵢ μ`. -/
theorem map_simpleWeylIntertwiner_weightSpace (μ : Dual K H) :
    (weightSpace R M μ).map (simpleWeylIntertwiner he hf).toLinearMap =
      weightSpace R M (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i μ) := by
  ext m
  rw [Submodule.mem_map_equiv, mem_weightSpace_iff, mem_weightSpace_iff]
  let S := simpleWeylIntertwiner he hf
  constructor
  · intro hm x
    have h := congrArg S
      (hm (R.simpleCoreflection (CartanRealization.diag_map_intCast hdiag) i x))
    simpa only [S, simpleWeylIntertwiner_apply_lie, weylAut_cartanElement R hdiag,
      R.simpleCoreflection_simpleCoreflection, LinearEquiv.apply_symm_apply, map_smul,
      R.simpleReflection_apply_apply] using h
  · intro hm x
    apply S.injective
    simpa only [S, simpleWeylIntertwiner_apply_lie, weylAut_cartanElement R hdiag,
      LinearEquiv.apply_symm_apply, map_smul, R.simpleReflection_apply_apply,
      R.simpleCoreflection_simpleCoreflection] using
      hm (R.simpleCoreflection (CartanRealization.diag_map_intCast hdiag) i x)

/-- A vector has weight `μ` exactly when its Weyl transform has weight `sᵢ μ`. -/
@[simp]
theorem simpleWeylIntertwiner_apply_mem_weightSpace_iff (μ : Dual K H) (m : M) :
    simpleWeylIntertwiner he hf m ∈
      weightSpace R M (R.simpleReflection (CartanRealization.diag_map_intCast hdiag) i μ) ↔
        m ∈ weightSpace R M μ := by
  rw [← map_simpleWeylIntertwiner_weightSpace he hf hdiag, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

end Simple

section RealRoots

variable (he : ∀ (i : I) (m : M), ∃ n : ℕ,
    (toEnd K (PresentedLieAlgebra R) M (positiveGenerator R i) ^ n) m = 0)
  (hf : ∀ (i : I) (m : M), ∃ n : ℕ,
    (toEnd K (PresentedLieAlgebra R) M (negativeGenerator R i) ^ n) m = 0)
  (hdiag : ∀ i, A i i = 2)

include he hf in
private theorem exists_pow_toEnd_weylAut_apply_eq_zero (i : I) {x : PresentedLieAlgebra R}
    (hx : ∀ m : M, ∃ n : ℕ, (ρ x ^ n) m = 0) (m : M) : ∃ n : ℕ, (ρ (weylAut R i x) ^ n) m = 0 := by
  let S := simpleWeylIntertwiner (he i) (hf i)
  obtain ⟨v, rfl⟩ := S.surjective m
  obtain ⟨n, hn⟩ := hx v
  have hS : Function.Semiconj S (ρ x) (ρ (weylAut R i x)) :=
    simpleWeylIntertwiner_apply_lie (he i) (hf i) x
  refine ⟨n, ?_⟩
  rw [pow_apply_eq_iterate] at hn ⊢
  rw [← hS.iterate_right n v, hn, map_zero]

include he hf in
private theorem locallyNilpotent_toEnd_of_mem_weyl_smul_rootSpace
    (w : R.weylGroup (CartanRealization.diag_map_intCast hdiag)) :
    ∀ (α : Dual K H) (x : PresentedLieAlgebra R), x ∈ rootSpace R (w • α) →
      (∀ y ∈ rootSpace R α, ∀ m : M, ∃ n : ℕ, (ρ y ^ n) m = 0) →
      ∀ m : M, ∃ n : ℕ, (ρ x ^ n) m = 0 := by
  induction w using R.weylGroup_induction (CartanRealization.diag_map_intCast hdiag) with
  | one =>
    intro α x hx hα
    exact hα x (by simpa only [one_smul] using hx)
  | simple i =>
    intro α x hx hα m
    rw [R.weylSimple_smul, ← R.simpleReflection_apply (CartanRealization.diag_map_intCast hdiag),
      ← map_weylAut_rootSpace R hdiag] at hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact exists_pow_toEnd_weylAut_apply_eq_zero he hf i (hα y hy) m
  | mul u v hu hv =>
    intro α x hx hα
    rw [mul_smul] at hx
    exact hu _ x hx (fun y hy => hv α y hy hα)

include he hf in
/-- Every vector in a real root space acts locally nilpotently when all simple raising and
lowering generators do. This applies to arbitrary modules with these local nilpotence properties. -/
theorem locallyNilpotent_toEnd_of_mem_realRootSpace {α : Dual K H}
    (hα : α ∈ R.realRoots (CartanRealization.diag_map_intCast hdiag))
    {x : PresentedLieAlgebra R} (hx : x ∈ rootSpace R α) (m : M) :
    ∃ n : ℕ, (ρ x ^ n) m = 0 := by
  obtain ⟨w, i, rfl⟩ := (R.mem_realRoots_iff).mp hα
  refine locallyNilpotent_toEnd_of_mem_weyl_smul_rootSpace he hf hdiag w _ x hx ?_ m
  intro y hy v
  rw [rootSpace_root_eq_span_singleton, Submodule.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  simpa only [map_smul] using exists_pow_smul_apply_eq_zero (he i) c v

end RealRoots

end TauCeti.KacMoody
