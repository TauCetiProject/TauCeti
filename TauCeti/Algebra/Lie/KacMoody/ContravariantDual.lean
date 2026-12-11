/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.HighestWeight
public import TauCeti.Algebra.Lie.KacMoody.Triangular
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Contravariant duals of Kac–Moody modules

The contravariant action on a functional is `⁅x, f⁆ m = -f ⁅ω x, m⁆`, where `ω` is the
Chevalley involution. Thus Cartan elements act by transpose, and raising and lowering generators
are transposes of each other. Unlike the ordinary contragredient action, this action preserves
weights. It is the action used to interpret contravariant forms as module homomorphisms.

`ContravariantDual` is the full algebraic dual with this action. Its weight submodule
`contravariantRestrictedDual` is the sum of its weight spaces, rather than the whole dual.
For a weight module, restriction identifies the `μ`-weight space with `(M_μ)*`. In particular,
a functional of weight `μ` vanishes on every weight space other than `μ`.
The restricted dual is stable under the action, and module homomorphisms act on it by transpose.
The equivalence `contravariantRestrictedDualEquivDirectSum` identifies its carrier with
`⨁ μ, (M_μ)*`; it is itself a weight module. No finite-dimensionality of the original module
is required.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.4.
-/

public section

open scoped DirectSum

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]

/-- The full algebraic dual, with its action twisted by the Chevalley involution.
The restricted dual is the weight submodule of this module. -/
-- Expose the type synonym so the transported additive and scalar structures compute.
@[expose]
def ContravariantDual (_R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
    (M : Type*) [AddCommGroup M] [Module K M] := Module.Dual K M

namespace ContravariantDual

instance : AddCommGroup (ContravariantDual R M) :=
  inferInstanceAs (AddCommGroup (Module.Dual K M))

instance : Module K (ContravariantDual R M) :=
  inferInstanceAs (Module K (Module.Dual K M))

/-- The underlying linear equivalence with the full algebraic dual; it does not preserve the
ordinary contragredient action. -/
def toDual : ContravariantDual R M ≃ₗ[K] Module.Dual K M := LinearEquiv.refl K _

noncomputable instance : LieRingModule (PresentedLieAlgebra R) (ContravariantDual R M) :=
  LieRingModule.compLieHom (Module.Dual K M) (chevalleyInvolution R).toLieHom

noncomputable instance : LieModule K (PresentedLieAlgebra R) (ContravariantDual R M) :=
  LieModule.compLieHom (Module.Dual K M) (chevalleyInvolution R).toLieHom

/-- Evaluation of the twisted dual action. -/
@[simp]
theorem toDual_lie (x : PresentedLieAlgebra R) (f : ContravariantDual R M) (m : M) :
    toDual R M ⁅x, f⁆ m = -toDual R M f ⁅chevalleyInvolution R x, m⁆ := (rfl)

/-- A dual weight vector is a functional intertwining all Cartan actions with its weight. -/
theorem mem_weightSpace_iff (μ : Module.Dual K H) (f : ContravariantDual R M) :
    f ∈ weightSpace R (ContravariantDual R M) μ ↔
      ∀ h m, toDual R M f ⁅cartanElement R h, m⁆ = μ h * toDual R M f m := by
  rw [KacMoody.mem_weightSpace_iff]
  constructor
  · intro hf h m
    have := congrArg (fun g => toDual R M g m) (hf h)
    simpa using this
  · intro hf h
    apply (toDual R M).injective
    ext m
    simpa using hf h m

variable {R M}

/-- A dual weight vector pairs trivially with vectors of a different weight. -/
theorem apply_eq_zero_of_ne {μ ν : Module.Dual K H} {f : ContravariantDual R M}
    (hf : f ∈ weightSpace R (ContravariantDual R M) μ) {m : M}
    (hm : m ∈ weightSpace R M ν) (hne : μ ≠ ν) : toDual R M f m = 0 := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp hne
  have heq := (mem_weightSpace_iff R M μ f).mp hf h m
  rw [KacMoody.mem_weightSpace_iff.mp hm h, map_smul, smul_eq_mul] at heq
  exact (mul_eq_mul_right_iff.mp heq).resolve_left hh.symm

variable (R M)

/-- On a weight module, dual weight vectors are exactly the functionals supported at one weight.
This characterizes the summands of the restricted dual inside the full dual. -/
theorem mem_weightSpace_iff_forall_apply_eq_zero
    (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H) (f : ContravariantDual R M) :
    f ∈ weightSpace R (ContravariantDual R M) μ ↔
      ∀ ν, ν ≠ μ → ∀ m ∈ weightSpace R M ν, toDual R M f m = 0 := by
  constructor
  · intro hf ν hν m hm
    exact apply_eq_zero_of_ne hf hm (Ne.symm hν)
  · intro hf
    rw [mem_weightSpace_iff]
    intro h m
    have hm : m ∈ ⨆ ν, weightSpace R M ν := by rw [hM]; exact Submodule.mem_top
    induction hm using Submodule.iSup_induction' with
    | mem ν m hm =>
      rw [KacMoody.mem_weightSpace_iff.mp hm h, map_smul, smul_eq_mul]
      by_cases hν : ν = μ
      · rw [hν]
      · rw [hf ν hν m hm]; simp
    | zero => simp
    | add m n _ _ hm hn => simp [lie_add, hm, hn, mul_add]

/-- Restriction of a dual weight vector to the corresponding weight space. -/
noncomputable def weightSpaceToDual (μ : Module.Dual K H) :
    weightSpace R (ContravariantDual R M) μ →ₗ[K] Module.Dual K (weightSpace R M μ) :=
  (weightSpace R M μ).dualRestrict.comp
    ((toDual R M).toLinearMap.comp (weightSpace R (ContravariantDual R M) μ).subtype)

@[simp]
theorem weightSpaceToDual_apply (μ : Module.Dual K H)
    (f : weightSpace R (ContravariantDual R M) μ) (m : weightSpace R M μ) :
    weightSpaceToDual R M μ f m = toDual R M f m := (rfl)

/-- Restricting a dual weight vector to its weight space loses no information on a weight module. -/
theorem weightSpaceToDual_injective (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H) :
    Function.Injective (weightSpaceToDual R M μ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  apply (toDual R M).injective
  ext m
  have hm : m ∈ ⨆ ν, weightSpace R M ν := by rw [hM]; exact Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem ν m hm =>
    by_cases hν : ν = μ
    · subst ν
      exact congrArg (fun g => g ⟨m, hm⟩) hf
    · exact apply_eq_zero_of_ne f.property hm (Ne.symm hν)
  | zero => simp
  | add m n _ _ hm hn => simp only [map_add, hm, hn]

/-- Every functional on a weight space extends to a dual weight vector. -/
theorem weightSpaceToDual_surjective (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H) :
    Function.Surjective (weightSpaceToDual R M μ) := by
  classical
  have hint : DirectSum.IsInternal (weightSpace R M) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_weightSpace R M, hM⟩
  let := hint.chooseDecomposition
  let d := DirectSum.decomposeLinearEquiv (R := K) (weightSpace R M)
  intro f
  let F : Module.Dual K M := f.comp ((DirectSum.component K _ _ μ).comp d.toLinearMap)
  have hF : (toDual R M).symm F ∈ weightSpace R (ContravariantDual R M) μ := by
    rw [mem_weightSpace_iff_forall_apply_eq_zero R M hM]
    intro ν hν m hm
    simp only [LinearEquiv.apply_symm_apply, F, LinearMap.comp_apply,
      ← DirectSum.apply_eq_component, LinearEquiv.coe_toLinearMap, d,
    DirectSum.decomposeLinearEquiv_apply]
    rw [DirectSum.decompose_of_mem _ hm,
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hν), map_zero]
  refine ⟨⟨(toDual R M).symm F, hF⟩, ?_⟩
  ext m
  simp only [weightSpaceToDual_apply, LinearEquiv.apply_symm_apply, F, LinearMap.comp_apply,
    ← DirectSum.apply_eq_component, LinearEquiv.coe_toLinearMap, d,
    DirectSum.decomposeLinearEquiv_apply]
  simp [DirectSum.decompose_coe]

/-- The weight space of the contravariant dual is the dual of the original weight space,
without any finite-dimensionality assumption. -/
noncomputable def weightSpaceEquiv (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H) :
    weightSpace R (ContravariantDual R M) μ ≃ₗ[K] Module.Dual K (weightSpace R M μ) :=
  LinearEquiv.ofBijective (weightSpaceToDual R M μ)
    ⟨weightSpaceToDual_injective R M hM μ, weightSpaceToDual_surjective R M hM μ⟩

@[simp]
theorem weightSpaceEquiv_apply (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H)
    (f : weightSpace R (ContravariantDual R M) μ) (m : weightSpace R M μ) :
    weightSpaceEquiv R M hM μ f m = toDual R M f m := (rfl)

variable {N : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]

/-- Transposition of a module homomorphism for the contravariant actions. -/
noncomputable def map (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) :
    ContravariantDual R N →ₗ⁅K,PresentedLieAlgebra R⁆ ContravariantDual R M where
  toLinearMap := g.toLinearMap.dualMap
  map_lie' {x f} := by
    -- Both transported actions are evaluated in the underlying algebraic dual.
    apply (toDual R M).injective
    ext m
    exact congrArg (fun n => -toDual R N f n) (g.map_lie (chevalleyInvolution R x) m).symm

@[simp]
theorem toDual_map (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) (f : ContravariantDual R N) (m : M) :
    toDual R M (map R M g f) m = toDual R N f (g m) := (rfl)

@[simp]
theorem map_id : map R M LieModuleHom.id = LieModuleHom.id := (rfl)

variable {P : Type*} [AddCommGroup P] [Module K P]
  [LieRingModule (PresentedLieAlgebra R) P] [LieModule K (PresentedLieAlgebra R) P]

@[simp]
theorem map_comp (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) (g' : N →ₗ⁅K,PresentedLieAlgebra R⁆ P) :
    map R M (g'.comp g) = (map R M g).comp (map R N g') := (rfl)

end ContravariantDual

/-- The contravariant restricted dual: the weight submodule of the full twisted algebraic dual.
In a weight module its elements have support in finitely many weights. -/
noncomputable def contravariantRestrictedDual :
    LieSubmodule K (PresentedLieAlgebra R) (ContravariantDual R M) where
  toSubmodule := ⨆ μ, weightSpace R (ContravariantDual R M) μ
  lie_mem := fun {_ _} hm => lie_mem_iSup_weightSpace _ hm

/-- Membership in the restricted dual means membership in the sum of dual weight spaces. -/
theorem mem_contravariantRestrictedDual_iff (f : ContravariantDual R M) :
    f ∈ contravariantRestrictedDual R M ↔
      f ∈ ⨆ μ, weightSpace R (ContravariantDual R M) μ := (Iff.rfl)

/-- The restricted dual is the direct sum of the weight spaces of the full contravariant dual. -/
noncomputable def contravariantRestrictedDualEquiv :
    (⨁ μ, weightSpace R (ContravariantDual R M) μ) ≃ₗ[K] contravariantRestrictedDual R M := by
  classical
  exact (LinearEquiv.ofInjective
    (DirectSum.coeLinearMap (weightSpace R (ContravariantDual R M)))
    (iSupIndep_weightSpace R (ContravariantDual R M)).dfinsupp_lsum_injective).trans
      (LinearEquiv.ofEq _ _ (DirectSum.range_coeLinearMap))

open scoped Classical in
/-- The direct-sum equivalence is induced by summing the included weight vectors. -/
@[simp]
theorem coe_contravariantRestrictedDualEquiv
    (f : ⨁ μ, weightSpace R (ContravariantDual R M) μ) :
    (contravariantRestrictedDualEquiv R M f : ContravariantDual R M) =
      DirectSum.coeLinearMap (weightSpace R (ContravariantDual R M)) f := (rfl)

/-- The inclusion of the restricted dual preserves and reflects membership in each weight space. -/
@[simp]
theorem mem_weightSpace_contravariantRestrictedDual_iff (μ : Module.Dual K H)
    (f : contravariantRestrictedDual R M) :
    f ∈ weightSpace R (contravariantRestrictedDual R M) μ ↔
      (f : ContravariantDual R M) ∈ weightSpace R (ContravariantDual R M) μ := by
  constructor
  · exact (contravariantRestrictedDual R M).incl.apply_mem_kacMoodyWeightSpace
  · intro hf
    rw [mem_weightSpace_iff] at hf ⊢
    intro h
    exact Subtype.ext (hf h)

/-- The restricted dual is a weight module, even if the original module is not. -/
theorem iSup_weightSpace_contravariantRestrictedDual_eq_top :
    ⨆ μ, weightSpace R (contravariantRestrictedDual R M) μ = ⊤ := by
  classical
  apply top_unique
  intro f hf
  clear hf
  obtain ⟨d, rfl⟩ := (contravariantRestrictedDualEquiv R M).surjective f
  induction d using DirectSum.induction_on with
  | zero => simp
  | add d d' hd hd' => simpa only [map_add] using add_mem hd hd'
  | of μ f =>
    apply Submodule.mem_iSup_of_mem μ
    rw [mem_weightSpace_contravariantRestrictedDual_iff,
      coe_contravariantRestrictedDualEquiv, DirectSum.coeLinearMap_of]
    exact f.property

/-- For a weight module the restricted dual has precisely the direct-sum carrier
`⨁ μ, (M_μ)*`, with no finiteness condition on the weight spaces. -/
noncomputable def contravariantRestrictedDualEquivDirectSum
    (hM : ⨆ ν, weightSpace R M ν = ⊤) :
    contravariantRestrictedDual R M ≃ₗ[K] ⨁ μ, Module.Dual K (weightSpace R M μ) :=
  (contravariantRestrictedDualEquiv R M).symm.trans
    (DFinsupp.mapRange.linearEquiv (fun μ => ContravariantDual.weightSpaceEquiv R M hM μ))

open scoped Classical in
/-- The direct-sum description restricts a homogeneous functional to its own weight space. -/
@[simp]
theorem contravariantRestrictedDualEquivDirectSum_apply_of
    (hM : ⨆ ν, weightSpace R M ν = ⊤) (μ : Module.Dual K H)
    (f : weightSpace R (ContravariantDual R M) μ) :
    contravariantRestrictedDualEquivDirectSum R M hM
        (contravariantRestrictedDualEquiv R M (DirectSum.of _ μ f)) =
      DirectSum.of (fun ν => Module.Dual K (weightSpace R M ν)) μ
        (ContravariantDual.weightSpaceEquiv R M hM μ f) := by
  classical
  rw [contravariantRestrictedDualEquivDirectSum, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact DFinsupp.mapRange_single (hf := fun μ => map_zero _)

variable {N : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]

/-- Transposition maps restricted duals to restricted duals because it preserves weights. -/
theorem map_mem_contravariantRestrictedDual (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    {f : ContravariantDual R N} (hf : f ∈ contravariantRestrictedDual R N) :
    ContravariantDual.map R M g f ∈ contravariantRestrictedDual R M := by
  rw [mem_contravariantRestrictedDual_iff] at hf ⊢
  induction hf using Submodule.iSup_induction' with
  | mem μ f hf =>
    exact Submodule.mem_iSup_of_mem μ
      ((ContravariantDual.map R M g).apply_mem_kacMoodyWeightSpace hf)
  | zero => simp
  | add f f' _ _ hf hf' => simpa only [map_add] using add_mem hf hf'

/-- The transpose homomorphism on the contravariant restricted duals. -/
noncomputable def contravariantRestrictedDualMap (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N) :
    contravariantRestrictedDual R N →ₗ⁅K,PresentedLieAlgebra R⁆ contravariantRestrictedDual R M :=
  ((ContravariantDual.map R M g).comp (contravariantRestrictedDual R N).incl).codRestrict
    (contravariantRestrictedDual R M)
    (fun f => map_mem_contravariantRestrictedDual R M g f.property)

@[simp]
theorem coe_contravariantRestrictedDualMap (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (f : contravariantRestrictedDual R N) :
    (contravariantRestrictedDualMap R M g f : ContravariantDual R M) =
      ContravariantDual.map R M g f := (rfl)

@[simp]
theorem contravariantRestrictedDualMap_id :
    contravariantRestrictedDualMap R M LieModuleHom.id = LieModuleHom.id := by
  ext f
  simp

variable {P : Type*} [AddCommGroup P] [Module K P]
  [LieRingModule (PresentedLieAlgebra R) P] [LieModule K (PresentedLieAlgebra R) P]

@[simp]
theorem contravariantRestrictedDualMap_comp (g : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (g' : N →ₗ⁅K,PresentedLieAlgebra R⁆ P) :
    contravariantRestrictedDualMap R M (g'.comp g) =
      (contravariantRestrictedDualMap R M g).comp (contravariantRestrictedDualMap R N g') := by
  ext f
  simp

end TauCeti.KacMoody
