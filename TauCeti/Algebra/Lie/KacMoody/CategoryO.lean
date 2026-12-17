/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.DirectSum
public import TauCeti.Algebra.Lie.KacMoody.Integrable

/-!
# Category O for Kac–Moody algebras

Kac's category `O` consists of weight modules with finite-dimensional weight spaces whose
weights lie in finitely many downward cones for the positive root lattice. The upper bounds
are arbitrary functionals on the full Cartan realization. In particular, affine degree and
central coordinates are retained, and modules need not be finitely generated.

We prove closure under submodules, quotients and finite direct sums over any field. In
characteristic zero, every highest-weight module, including the Verma module and its canonical
quotient `L(λ)`, belongs to `O`. Under the generalized Cartan matrix hypotheses, this quotient
is simple. The integrable part is
specified by combining these conditions with local nilpotence of the simple generators.

This definition differs from the finitely generated BGG category in
`TauCeti.Algebra.Lie.CategoryO.Basic`, which is formulated for finite-dimensional Lie algebras.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§9.1–9.2 and §10.1.
-/

public section

open LieAlgebra LieModule
open scoped DirectSum

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
  [LieModule K (PresentedLieAlgebra R) M]
  {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule (PresentedLieAlgebra R) N]
  [LieModule K (PresentedLieAlgebra R) N]

/-- Kac's category `O`: a weight decomposition, finite-dimensional weight spaces, and support
in finitely many downward root cones. Finite generation is not required. -/
structure IsCategoryO (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
    [LieModule K (PresentedLieAlgebra R) M] : Prop where
  /-- The Cartan weight spaces span the module. -/
  iSup_weightSpace_eq_top : (⨆ μ, weightSpace R M μ) = ⊤
  /-- Every Cartan weight space is finite-dimensional. -/
  finiteDimensional_weightSpace : ∀ μ, FiniteDimensional K (weightSpace R M μ)
  /-- A finite family of weights bounds the support from above. -/
  exists_finset_upper : ∃ s : Finset (Module.Dual K H),
    ∀ μ, weightSpace R M μ ≠ ⊥ → ∃ lam ∈ s, R.RootLE μ lam

/-- Membership in category `O` is equivalent to its three defining conditions. -/
theorem isCategoryO_iff : IsCategoryO R M ↔
    (⨆ μ, weightSpace R M μ) = ⊤ ∧
      (∀ μ, FiniteDimensional K (weightSpace R M μ)) ∧
      ∃ s : Finset (Module.Dual K H),
        ∀ μ, weightSpace R M μ ≠ ⊥ → ∃ lam ∈ s, R.RootLE μ lam :=
  ⟨fun h => ⟨h.iSup_weightSpace_eq_top, h.finiteDimensional_weightSpace,
    h.exists_finset_upper⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsCategoryO

/-- In characteristic zero, a highest-weight module belongs to `O`.
See `rootLE_of_weightSpace_ne_bot` for the explicit highest-weight bound. -/
theorem of_highestWeight [CharZero K] {lam : Module.Dual K H} {v : M}
    (hv : v ∈ weightSpace R M lam) (hpos : ∀ i, ⁅positiveGenerator R i, v⁆ = 0)
    (hgen : LieSubmodule.lieSpan K (PresentedLieAlgebra R) {v} = ⊤) : IsCategoryO R M where
  iSup_weightSpace_eq_top := KacMoody.iSup_weightSpace_eq_top hv hgen
  finiteDimensional_weightSpace := KacMoody.finiteDimensional_weightSpace hv hpos hgen
  exists_finset_upper := by
    classical
    exact ⟨{lam}, fun μ hμ => ⟨lam, Finset.mem_singleton_self _,
      rootLE_of_weightSpace_ne_bot hv hpos hgen hμ⟩⟩

/-- Category `O` is closed under Lie submodules. -/
theorem lieSubmodule (hM : IsCategoryO R M) (P : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsCategoryO R P where
  iSup_weightSpace_eq_top := P.iSup_kacMoodyWeightSpace_eq_top hM.iSup_weightSpace_eq_top
  finiteDimensional_weightSpace := fun μ => by
    let := hM.finiteDimensional_weightSpace μ
    rw [P.kacMoodyWeightSpace_eq_comap]
    let : FiniteDimensional K (LinearMap.ker P.toSubmodule.subtype) := by
      rw [Submodule.ker_subtype]
      infer_instance
    infer_instance
  exists_finset_upper := by
    obtain ⟨s, hs⟩ := hM.exists_finset_upper
    refine ⟨s, fun μ hμ => hs μ ?_⟩
    intro hzero
    apply hμ
    rw [P.kacMoodyWeightSpace_eq_comap, hzero, Submodule.comap_bot,
      Submodule.ker_subtype]

/-- A module spanned by images of finitely many objects of `O` belongs to `O`. -/
theorem of_iSup_range_eq_top {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, LieRingModule (PresentedLieAlgebra R) (V i)]
    [∀ i, LieModule K (PresentedLieAlgebra R) (V i)]
    (h : ∀ i, IsCategoryO R (V i)) (f : ∀ i, V i →ₗ⁅K,PresentedLieAlgebra R⁆ M)
    (hf : (⨆ i, LinearMap.range (f i : V i →ₗ[K] M)) = ⊤) : IsCategoryO R M := by
  classical
  let W (μ : Module.Dual K H) := ⨆ i, (weightSpace R (V i) μ).map (f i : V i →ₗ[K] M)
  have hweight (μ) : W μ = weightSpace R M μ :=
    iSup_map_weightSpace_eq_of_iSup_range_eq_top f
      (fun i => (h i).iSup_weightSpace_eq_top) hf μ
  refine ⟨?_, fun μ => ?_, ?_⟩
  · exact iSup_weightSpace_eq_top_of_iSup_range_eq_top f
      (fun i => (h i).iSup_weightSpace_eq_top) hf
  · let := fun i => (h i).finiteDimensional_weightSpace μ
    rw [← hweight]
    exact Submodule.finiteDimensional_iSup _
  · let _ := Fintype.ofFinite ι
    choose s hs using fun i => (h i).exists_finset_upper
    refine ⟨Finset.univ.biUnion s, fun μ hμ => ?_⟩
    have hW : W μ ≠ ⊥ := by rwa [hweight]
    obtain ⟨i, hi⟩ : ∃ i, (weightSpace R (V i) μ).map (f i : V i →ₗ[K] M) ≠ ⊥ := by
      simpa only [W, ne_eq, iSup_eq_bot, not_forall] using hW
    have hμi : weightSpace R (V i) μ ≠ ⊥ := fun hz => hi (by rw [hz, Submodule.map_bot])
    obtain ⟨lam, hlam, hle⟩ := hs i μ hμi
    exact ⟨lam, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hlam⟩, hle⟩

/-- Category `O` is closed under finite direct sums. -/
theorem directSum {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, LieRingModule (PresentedLieAlgebra R) (V i)]
    [∀ i, LieModule K (PresentedLieAlgebra R) (V i)] (h : ∀ i, IsCategoryO R (V i)) :
    IsCategoryO R (⨁ i, V i) := by
  classical
  refine of_iSup_range_eq_top h (DirectSum.lieModuleOf K ι (PresentedLieAlgebra R) V) ?_
  exact DirectSum.iSup_range_lieModuleOf_eq_top K ι (PresentedLieAlgebra R) V

/-- A surjective homomorphism from a module in `O` has target in `O`. -/
theorem of_surjective (hM : IsCategoryO R M) (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (hf : Function.Surjective f) : IsCategoryO R N :=
  of_iSup_range_eq_top (ι := Unit) (fun _ => hM) (fun _ => f)
    (by simpa using LinearMap.range_eq_top.mpr hf)

/-- Category `O` is closed under quotients by Lie submodules. -/
theorem quotient (hM : IsCategoryO R M) (P : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsCategoryO R (M ⧸ P) :=
  hM.of_surjective (LieSubmodule.Quotient.mk' P) (LieSubmodule.Quotient.surjective_mk' P)

/-- Membership in category `O` is invariant under module isomorphisms. -/
theorem of_equiv (hM : IsCategoryO R M) (e : M ≃ₗ⁅K,PresentedLieAlgebra R⁆ N) :
    IsCategoryO R N :=
  hM.of_surjective e.toLieModuleHom e.surjective

end IsCategoryO

/-- In characteristic zero, every Verma module is an object of Kac's category `O`. -/
@[simp]
theorem isCategoryO_vermaModule [CharZero K] (lam : Module.Dual K H) :
    IsCategoryO R (VermaModule R lam) :=
  IsCategoryO.of_highestWeight (vermaGenerator_mem_weightSpace R lam)
    (lie_positiveGenerator_vermaGenerator R lam)
    (UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top _)

/-- In characteristic zero, the canonical highest-weight quotient `L(λ)` belongs to category `O`. -/
@[simp]
theorem isCategoryO_irreducibleModule [CharZero K] (lam : Module.Dual K H) :
    IsCategoryO R (IrreducibleModule R lam) :=
  IsCategoryO.of_highestWeight (irreducibleGenerator_mem_weightSpace R lam)
    (lie_positiveGenerator_irreducibleGenerator R lam) (lieSpan_irreducibleGenerator_eq_top R lam)

/-- The integrable part of Kac's category `O`, with no finite-dimensionality condition on the
whole module. -/
structure IsIntegrableO (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule (PresentedLieAlgebra R) M]
    [LieModule K (PresentedLieAlgebra R) M] : Prop extends IsCategoryO R M where
  /-- The simple raising and lowering generators act locally nilpotently. -/
  isIntegrable : IsIntegrable R M

/-- Integrable category `O` combines category membership and integrability. -/
theorem isIntegrableO_iff : IsIntegrableO R M ↔ IsCategoryO R M ∧ IsIntegrable R M :=
  ⟨fun h => ⟨h.toIsCategoryO, h.isIntegrable⟩, fun h => ⟨h.1, h.2⟩⟩

namespace IsIntegrableO

/-- Integrable category `O` is closed under Lie submodules. -/
theorem lieSubmodule (hM : IsIntegrableO R M) (P : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsIntegrableO R P :=
  ⟨hM.toIsCategoryO.lieSubmodule P, hM.isIntegrable.lieSubmodule P⟩

/-- A surjective image of an integrable object of `O` is an integrable object of `O`. -/
theorem of_surjective (hM : IsIntegrableO R M) (f : M →ₗ⁅K,PresentedLieAlgebra R⁆ N)
    (hf : Function.Surjective f) : IsIntegrableO R N :=
  ⟨hM.toIsCategoryO.of_surjective f hf, hM.isIntegrable.of_surjective f hf⟩

/-- Integrable category `O` is closed under quotients by Lie submodules. -/
theorem quotient (hM : IsIntegrableO R M) (P : LieSubmodule K (PresentedLieAlgebra R) M) :
    IsIntegrableO R (M ⧸ P) :=
  hM.of_surjective (LieSubmodule.Quotient.mk' P) (LieSubmodule.Quotient.surjective_mk' P)

/-- Membership in integrable category `O` is invariant under Lie module isomorphisms. -/
theorem of_equiv (hM : IsIntegrableO R M) (e : M ≃ₗ⁅K,PresentedLieAlgebra R⁆ N) :
    IsIntegrableO R N :=
  hM.of_surjective e.toLieModuleHom e.surjective

/-- Integrable category `O` is closed under finite direct sums. -/
theorem directSum {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, LieRingModule (PresentedLieAlgebra R) (V i)]
    [∀ i, LieModule K (PresentedLieAlgebra R) (V i)] (h : ∀ i, IsIntegrableO R (V i)) :
    IsIntegrableO R (⨁ i, V i) :=
  ⟨IsCategoryO.directSum (fun i => (h i).toIsCategoryO),
    IsIntegrable.directSum (fun i => (h i).isIntegrable)⟩

end IsIntegrableO

/-- For a generalized Cartan matrix in characteristic zero, the simple highest-weight module
belongs to integrable `O` exactly when its highest weight is dominant integral. -/
theorem isIntegrableO_irreducibleModule_iff [CharZero K] (lam : Module.Dual K H)
    (hdiag : ∀ i, A i i = 2) (hneg : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 → A j i = 0) :
    IsIntegrableO R (IrreducibleModule R lam) ↔ ∀ i, ∃ n : ℕ, lam (R.coroot i) = (n : K) := by
  refine ⟨fun h => (isIntegrable_irreducibleModule_iff lam hdiag hneg hzero).mp
    h.isIntegrable, fun h => ?_⟩
  exact ⟨isCategoryO_irreducibleModule lam,
    (isIntegrable_irreducibleModule_iff lam hdiag hneg hzero).mpr h⟩

end TauCeti.KacMoody
