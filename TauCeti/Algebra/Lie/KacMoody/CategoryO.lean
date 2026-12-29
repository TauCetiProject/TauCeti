/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Integrable

/-!
# Kac's category O

A module belongs to Kac's category `O` when it is a sum of weight spaces, each weight space
is finite-dimensional, and its weights lie in finitely many downward cones for the positive
root order. We use weights on the full Cartan realization, retaining both central and affine
degree coordinates. No finite generation condition is imposed on the module.

Submodules and quotients inherit these properties, as does the integrable part of `O`.
Surjective module homomorphisms are surjective on weight spaces, so quotients introduce no new
weights and preserve finite weight multiplicities.
Over a field of characteristic zero, every module generated
by a highest-weight vector belongs to `O`; this applies to Verma modules and their canonical
quotients. For a generalized Cartan matrix the latter are simple, and belong to the integrable
part of `O` exactly when their highest weights are dominant integral.

These predicates provide the module conditions for characters and complete reducibility.
They differ from the finitely generated BGG category `TauCeti.IsCategoryO` for a
finite-dimensional Lie algebra.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§9.1–9.2 and §10.1.
-/

public section

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]

/-- Kac's category `O`: weight modules with finite-dimensional weight spaces and weights in
finitely many cones `λ - Q₊`. Finite generation of the whole module is not required. -/
structure IsCategoryO (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
    [LieModule K (PresentedLieAlgebra R) M] : Prop where
  iSup_weightSpace_eq_top : (⨆ μ, weightSpace R M μ) = ⊤
  finiteDimensional_weightSpace : ∀ μ, FiniteDimensional K (weightSpace R M μ)
  exists_finite_forall_rootLE : ∃ S : Set (Module.Dual K H), S.Finite ∧
    ∀ μ, weightSpace R M μ ≠ ⊥ → ∃ lam ∈ S, R.RootLE μ lam

/-- The three defining conditions of Kac's category `O`. -/
theorem isCategoryO_iff : IsCategoryO R M ↔
    (⨆ μ, weightSpace R M μ) = ⊤ ∧
    (∀ μ, FiniteDimensional K (weightSpace R M μ)) ∧
    ∃ S : Set (Module.Dual K H), S.Finite ∧
      ∀ μ, weightSpace R M μ ≠ ⊥ → ∃ lam ∈ S, R.RootLE μ lam :=
  ⟨fun h => ⟨h.iSup_weightSpace_eq_top, h.finiteDimensional_weightSpace,
    h.exists_finite_forall_rootLE⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable {N : Type*} [AddCommGroup N] [Module K N]
  [LieRingModule (PresentedLieAlgebra R) N] [LieModule K (PresentedLieAlgebra R) N]

namespace IsCategoryO

/-- Membership in `O` pulls back along injective module homomorphisms. -/
theorem of_injective (hM : IsCategoryO R M)
    {f : N →ₗ⁅K,PresentedLieAlgebra R⁆ M} (hf : Function.Injective f) :
    IsCategoryO R N := by
  refine ⟨f.iSup_kacMoodyWeightSpace_eq_top_of_injective hf hM.iSup_weightSpace_eq_top,
    ?_, ?_⟩
  · intro μ
    let := hM.finiteDimensional_weightSpace μ
    have : FiniteDimensional K ((weightSpace R N μ).map (f : N →ₗ[K] M)) := by
      rw [f.map_kacMoodyWeightSpace_of_injective hf]
      exact Submodule.finiteDimensional_inf_right _ _
    exact (Submodule.equivMapOfInjective (f : N →ₗ[K] M) hf
      (weightSpace R N μ)).symm.finiteDimensional
  · obtain ⟨S, hS, hbound⟩ := hM.exists_finite_forall_rootLE
    refine ⟨S, hS, fun μ hμ => hbound μ ?_⟩
    intro hbot
    apply hμ
    apply Submodule.map_injective_of_injective hf
    simp [f.map_kacMoodyWeightSpace_of_injective hf, hbot]

/-- Submodules of an object of `O` belong to `O`. -/
theorem lieSubmodule (hM : IsCategoryO R M) (N : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsCategoryO R N :=
  hM.of_injective N.injective_incl

/-- Surjective images of objects of `O` belong to `O`. In particular the same finite family
of upper bounds for the weights works in the image. -/
theorem of_surjective (hM : IsCategoryO R M)
    {f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N} (hf : Function.Surjective f) :
    IsCategoryO R N := by
  have hmap := f.map_kacMoodyWeightSpace_of_surjective hf hM.iSup_weightSpace_eq_top
  refine ⟨f.iSup_kacMoodyWeightSpace_eq_top_of_surjective hf hM.iSup_weightSpace_eq_top,
    ?_, ?_⟩
  · intro μ
    let := hM.finiteDimensional_weightSpace μ
    rw [← hmap μ]
    infer_instance
  · obtain ⟨S, hS, hbound⟩ := hM.exists_finite_forall_rootLE
    refine ⟨S, hS, fun μ hμ => hbound μ ?_⟩
    intro hbot
    apply hμ
    rw [← hmap μ, hbot, Submodule.map_bot]

/-- Quotients of objects of `O` by arbitrary Lie submodules belong to `O`. -/
theorem quotient (hM : IsCategoryO R M) (N : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsCategoryO R (M ⧸ N) :=
  hM.of_surjective (LieSubmodule.Quotient.surjective_mk' N)

end IsCategoryO

/-- Membership in `O` is invariant under module equivalence. -/
theorem _root_.LieModuleEquiv.isCategoryO_iff
    (e : M ≃ₗ⁅K,PresentedLieAlgebra R⁆ N) : IsCategoryO R M ↔ IsCategoryO R N :=
  ⟨fun h => h.of_injective e.symm.injective, fun h => h.of_injective e.injective⟩

/-- Every cyclic highest-weight module belongs to `O` in characteristic zero. The generator
may be zero, so the zero module is included. -/
theorem isCategoryO_of_highestWeight [CharZero K] {lam : Module.Dual K H} {v : M}
    (hv : v ∈ weightSpace R M lam) (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0)
    (hgen : LieSubmodule.lieSpan K (PresentedLieAlgebra R) {v} = ⊤) :
    IsCategoryO R M where
  iSup_weightSpace_eq_top := iSup_weightSpace_eq_top hv hgen
  finiteDimensional_weightSpace := finiteDimensional_weightSpace hv hpos hgen
  exists_finite_forall_rootLE := ⟨{lam}, Set.finite_singleton lam, fun _ hμ =>
    ⟨lam, Set.mem_singleton lam, rootLE_of_weightSpace_ne_bot hv hpos hgen hμ⟩⟩

variable (R) in
/-- Every Verma module belongs to Kac's category `O` in characteristic zero. -/
theorem isCategoryO_vermaModule [CharZero K] (lam : Module.Dual K H) :
    IsCategoryO R (VermaModule R lam) :=
  isCategoryO_of_highestWeight (vermaGenerator_mem_weightSpace R lam)
    (lie_positiveGenerator_vermaGenerator R lam)
    (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top _)

variable (R) in
/-- The canonical quotient `L(λ)` belongs to `O`. For generalized Cartan matrices this
is the simple highest-weight module; membership in `O` does not require simplicity. -/
theorem isCategoryO_irreducibleModule [CharZero K] (lam : Module.Dual K H) :
    IsCategoryO R (IrreducibleModule R lam) :=
  isCategoryO_of_highestWeight (irreducibleGenerator_mem_weightSpace R lam)
    (lie_positiveGenerator_irreducibleGenerator R lam) (lieSpan_irreducibleGenerator_eq_top R lam)

/-- The integrable part of Kac's category `O`. -/
structure IsIntegrableO (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
    [LieModule K (PresentedLieAlgebra R) M] : Prop extends IsCategoryO R M where
  isIntegrable : IsIntegrable R M

/-- An object lies in integrable `O` precisely when it lies in `O` and is integrable. -/
theorem isIntegrableO_iff : IsIntegrableO R M ↔ IsCategoryO R M ∧ IsIntegrable R M :=
  ⟨fun h => ⟨h.toIsCategoryO, h.isIntegrable⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Membership in integrable `O` pulls back along injective module homomorphisms. -/
theorem IsIntegrableO.of_injective (hM : IsIntegrableO R M)
    {f : N →ₗ⁅K,PresentedLieAlgebra R⁆ M} (hf : Function.Injective f) :
    IsIntegrableO R N :=
  ⟨hM.toIsCategoryO.of_injective hf, hM.isIntegrable.of_injective hf⟩

/-- Membership in integrable `O` is invariant under module equivalence. -/
theorem _root_.LieModuleEquiv.isIntegrableO_iff
    (e : M ≃ₗ⁅K,PresentedLieAlgebra R⁆ N) : IsIntegrableO R M ↔ IsIntegrableO R N :=
  ⟨fun h => h.of_injective e.symm.injective, fun h => h.of_injective e.injective⟩

/-- Submodules of integrable objects of `O` remain integrable objects of `O`. -/
theorem IsIntegrableO.lieSubmodule (hM : IsIntegrableO R M)
    (N : LieSubmodule K (PresentedLieAlgebra R) M) : IsIntegrableO R N :=
  hM.of_injective N.injective_incl

/-- Surjective images of integrable objects of `O` remain in integrable `O`. -/
theorem IsIntegrableO.of_surjective (hM : IsIntegrableO R M)
    {f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N} (hf : Function.Surjective f) :
    IsIntegrableO R N :=
  ⟨hM.toIsCategoryO.of_surjective hf, hM.isIntegrable.of_surjective hf⟩

/-- Quotients of integrable objects of `O` remain in integrable `O`. -/
theorem IsIntegrableO.quotient (hM : IsIntegrableO R M)
    (N : LieSubmodule K (PresentedLieAlgebra R) M) : IsIntegrableO R (M ⧸ N) :=
  hM.of_surjective (LieSubmodule.Quotient.surjective_mk' N)

/-- An irreducible highest-weight module lies in integrable `O` exactly when its highest
weight takes nonnegative integral values on every simple coroot. -/
theorem isIntegrableO_iff_of_isIrreducible [CharZero K]
    [LieModule.IsIrreducible K (PresentedLieAlgebra R) M]
    (hdiag : ∀ i, A i i = 2) {lam : Module.Dual K H} {v : M}
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace R M lam)
    (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0) :
    IsIntegrableO R M ↔ ∀ i, ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  have hO := isCategoryO_of_highestWeight hv hpos
    (lieSpan_singleton_eq_top_of_ne_zero (R := K) (L := PresentedLieAlgebra R) hv0)
  rw [isIntegrableO_iff, and_iff_right hO]
  exact isIntegrable_iff_of_isIrreducible hdiag hv0 hv hpos

/-- For a generalized Cartan matrix, `L(λ)` belongs to integrable `O` exactly when
`λ` takes nonnegative integral values on every simple coroot. -/
theorem isIntegrableO_irreducibleModule_iff [CharZero K] (lam : Module.Dual K H)
    (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 → A j i = 0) :
    IsIntegrableO R (IrreducibleModule R lam) ↔ ∀ i, ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  let := isIrreducible_irreducibleModule (R := R) lam hdiag hneg hzero
  exact isIntegrableO_iff_of_isIrreducible hdiag
    (irreducibleGenerator_ne_zero lam hdiag hneg hzero)
    (irreducibleGenerator_mem_weightSpace R lam) (lie_positiveGenerator_irreducibleGenerator R lam)

end TauCeti.KacMoody
