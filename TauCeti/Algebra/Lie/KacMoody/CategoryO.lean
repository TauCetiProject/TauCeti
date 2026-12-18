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

Submodules inherit these properties. Over a field of characteristic zero, every module generated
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
  exists_finite_upperBounds : ∃ S : Set (Module.Dual K H), S.Finite ∧
    ∀ μ, weightSpace R M μ ≠ ⊥ → ∃ lam ∈ S, R.RootLE μ lam

/-- The three defining conditions of Kac's category `O`. -/
theorem isCategoryO_iff : IsCategoryO R M ↔
    (⨆ μ, weightSpace R M μ) = ⊤ ∧
    (∀ μ, FiniteDimensional K (weightSpace R M μ)) ∧
    ∃ S : Set (Module.Dual K H), S.Finite ∧
      ∀ μ, weightSpace R M μ ≠ ⊥ → ∃ lam ∈ S, R.RootLE μ lam :=
  ⟨fun h => ⟨h.iSup_weightSpace_eq_top, h.finiteDimensional_weightSpace,
    h.exists_finite_upperBounds⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsCategoryO

/-- Submodules of an object of `O` belong to `O`. -/
theorem lieSubmodule (hM : IsCategoryO R M) (N : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsCategoryO R N := by
  have htrace (μ : Module.Dual K H) :
      (weightSpace R N μ).map N.toSubmodule.subtype =
        N.toSubmodule ⊓ weightSpace R M μ := by
    ext m
    simp only [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n.property, (N.coe_mem_kacMoodyWeightSpace_iff).2 hn⟩
    · rintro ⟨hn, hm⟩
      exact ⟨⟨m, hn⟩, (N.coe_mem_kacMoodyWeightSpace_iff).1 hm, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · apply Submodule.map_injective_of_injective N.toSubmodule.injective_subtype
    rw [Submodule.map_iSup]
    simp_rw [htrace]
    rw [← N.inf_iSup_kacMoodyWeightSpace, hM.iSup_weightSpace_eq_top, inf_top_eq,
      Submodule.map_top, Submodule.range_subtype]
  · intro μ
    let f : weightSpace R N μ →ₗ[K] weightSpace R M μ :=
      (N.toSubmodule.subtype.comp (weightSpace R N μ).subtype).codRestrict _
        (fun n => (N.coe_mem_kacMoodyWeightSpace_iff).2 n.property)
    let := hM.finiteDimensional_weightSpace μ
    exact FiniteDimensional.of_injective f fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun n : weightSpace R M μ => (n : M)) h))
  · obtain ⟨S, hS, hbound⟩ := hM.exists_finite_upperBounds
    refine ⟨S, hS, fun μ hμ => hbound μ ?_⟩
    intro hbot
    apply hμ
    apply Submodule.map_injective_of_injective N.toSubmodule.injective_subtype
    simp [htrace, hbot]

end IsCategoryO

/-- Every cyclic highest-weight module belongs to `O` in characteristic zero. The generator
may be zero, so the zero module is included. -/
theorem isCategoryO_of_highestWeight [CharZero K] {lam : Module.Dual K H} {v : M}
    (hv : v ∈ weightSpace R M lam) (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0)
    (hgen : LieSubmodule.lieSpan K (PresentedLieAlgebra R) {v} = ⊤) :
    IsCategoryO R M where
  iSup_weightSpace_eq_top := iSup_weightSpace_eq_top hv hgen
  finiteDimensional_weightSpace := finiteDimensional_weightSpace hv hpos hgen
  exists_finite_upperBounds := ⟨{lam}, Set.finite_singleton lam, fun _ hμ =>
    ⟨lam, Set.mem_singleton lam, rootLE_of_weightSpace_ne_bot hv hpos hgen hμ⟩⟩

/-- Every Verma module belongs to Kac's category `O` in characteristic zero. -/
theorem isCategoryO_vermaModule [CharZero K] (lam : Module.Dual K H) :
    IsCategoryO R (VermaModule R lam) :=
  isCategoryO_of_highestWeight (vermaGenerator_mem_weightSpace R lam)
    (lie_positiveGenerator_vermaGenerator R lam)
    (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top _)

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

/-- Submodules of integrable objects of `O` remain integrable objects of `O`. -/
theorem IsIntegrableO.lieSubmodule (hM : IsIntegrableO R M)
    (N : LieSubmodule K (PresentedLieAlgebra R) M) : IsIntegrableO R N := by
  have hO := hM.toIsCategoryO.lieSubmodule N
  refine ⟨hO, ?_⟩
  rw [isIntegrable_iff]
  refine ⟨hO.iSup_weightSpace_eq_top, ?_, ?_⟩
  · intro i m
    obtain ⟨n, hn⟩ := (isIntegrable_iff.mp hM.isIntegrable).2.1 i (m : M)
    exact ⟨n, Subtype.ext (by rw [LieSubmodule.coe_toEnd_pow]; exact hn)⟩
  · intro i m
    obtain ⟨n, hn⟩ := (isIntegrable_iff.mp hM.isIntegrable).2.2 i (m : M)
    exact ⟨n, Subtype.ext (by rw [LieSubmodule.coe_toEnd_pow]; exact hn)⟩

/-- For a generalized Cartan matrix, `L(λ)` belongs to integrable `O` exactly when
`λ` takes nonnegative integral values on every simple coroot. -/
theorem isIntegrableO_irreducibleModule_iff [CharZero K] (lam : Module.Dual K H)
    (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 → A j i = 0) :
    IsIntegrableO R (IrreducibleModule R lam) ↔ ∀ i, ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  rw [isIntegrableO_iff, and_iff_right (isCategoryO_irreducibleModule lam)]
  exact isIntegrable_irreducibleModule_iff lam hdiag hneg hzero

end TauCeti.KacMoody
