/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.RationalFiltration
public import TauCeti.LinearAlgebra.TensorProduct.Filtration.Lattice
import TauCeti.Algebra.Module.Lattice.GaloisStable.Basic

/-!
# Galois-stable lattices are determined by their filtrations

Let `A` be a discrete valuation ring with fraction field `B`, both algebras over a field `L`, and
let `t ∈ B` be the image of a uniformizer of `A`. An `A`-submodule `Λ` of `B ⊗[L] D` induces the
filtration `F^i = {d ∈ D | t ^ (-i) ⊗ d ∈ Λ}` of `D` (`TauCeti.rationalFiltration`). Let `Γ` be a
group acting compatibly on `A` and `B` and trivially on the image of `L` in `B`, and suppose that
`Γ`-invariant classes of `B` modulo `A`-submodules come from `L`. Then a `Γ`-stable `Λ` is recovered
from its filtration: it is the lattice `Fil⁰ (B ⊗ D) = ∑ᵢ t ^ (-i) A ⊗ F^i`
(`TauCeti.filtrationLattice`), which is stable for every filtration. Inclusions of stable
submodules are therefore the same as inclusions of their filtrations.

For `A = B_dR⁺`, this is the reason why a Galois-stable lattice in `B_dR ⊗ D` is determined by a
filtration of `D`. For the inertia group of a finite extension of `ℚ_p`,
`TauCeti.PadicComplexInt.exists_sub_algebraMap_mem_of_fixedPoints_subset_range` supplies the
assumption on invariant classes. For open subgroups of the absolute Galois group of `ℚ_p` and
discrete valuation rings with the formal properties of `B_dR⁺`, this is
`TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_fixedField_subset_range`.

## Main results

* `TauCeti.smul_mem_filtrationLattice`: the lattice of a filtration is stable.
* `TauCeti.filtrationLattice_rationalFiltration`: a stable submodule is recovered from its
  filtration.
* `TauCeti.forall_smul_mem_iff_filtrationLattice_rationalFiltration_eq`: only the stable submodules
  are.
* `TauCeti.rationalFiltration_le_rationalFiltration_iff`, `TauCeti.rationalFiltration_inj`: on
  stable submodules, the filtration reflects inclusions and is injective.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  §3.6, <https://arxiv.org/abs/2208.07195>.
-/

public section

open TensorProduct

namespace TauCeti

variable {L A B D Γ : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field B] [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [IsFractionRing A B]
  [AddCommGroup D] [Module L D] {ϖ : A} {Λ Λ' : Submodule A (B ⊗[L] D)}
  [Group Γ] [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B]
  [SMulCommClass L Γ B]

omit [Algebra L A] [IsScalarTower L A B] in
/-- The lattice `Fil⁰ (B ⊗ D)` of a filtration of `D` is stable under every group acting compatibly
on `A` and `B` and trivially on `L`. -/
theorem smul_mem_filtrationLattice {F : ℤ → Submodule L D} (g : Γ) {v : B ⊗[L] D}
    (hv : v ∈ filtrationLattice B ϖ F) : g • v ∈ filtrationLattice B ϖ F := by
  rw [filtrationLattice_def] at hv ⊢
  refine smul_mem_span_of_forall_mem_exists_tmul_eq (fun w hw ↦ ?_) g hv
  obtain ⟨i, d, -, rfl⟩ := Set.mem_iUnion.mp hw
  exact ⟨_, d, rfl⟩

variable (hinv : ∀ (S : Submodule A B) (x : B), (∀ g : Γ, g • x - x ∈ S) →
  ∃ a : L, x - algebraMap L B a ∈ S)

include hinv

/-- **Recovering a stable submodule from its filtration.** If `Γ`-invariant classes of `B` modulo
`A`-submodules come from `L`, then a `Γ`-stable `A`-submodule `Λ` of `B ⊗[L] D` is the lattice
`Fil⁰ (B ⊗ D)` of the filtration `F` it induces on `D`: the `A`-span of the vectors `t⁻ⁱ ⊗ d` with
`d ∈ Fⁱ`. -/
theorem filtrationLattice_rationalFiltration (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) :
    filtrationLattice B ϖ (rationalFiltration ϖ Λ) = Λ := by
  refine le_antisymm (filtrationLattice_le_iff.mpr fun _ _ ↦ mem_rationalFiltration.mp) ?_
  conv_lhs => rw [← span_tmul_eq_of_forall_smul_mem hinv hΛ]
  rw [Submodule.span_le]
  rintro _ ⟨hv, x, d, rfl⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  -- Write `x = u tⁿ`; then `d` lies in the step of index `-n`.
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hx
  rw [Units.smul_def, ← smul_tmul'] at hv ⊢
  have hd : d ∈ rationalFiltration ϖ Λ (-n) := by
    rw [mem_rationalFiltration, neg_neg]
    exact (Λ.smul_mem_iff_of_isUnit u.isUnit).mp hv
  simpa only [neg_neg, SetLike.mem_coe] using
    Submodule.smul_mem _ (u : A) (zpow_neg_tmul_mem_filtrationLattice (B := B) hd)

/-- If `Γ`-invariant classes of `B` modulo `A`-submodules come from `L`, then an `A`-submodule of
`B ⊗[L] D` is `Γ`-stable exactly when it is recovered from its filtration. -/
theorem forall_smul_mem_iff_filtrationLattice_rationalFiltration_eq (hϖ : Irreducible ϖ) :
    (∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) ↔ filtrationLattice B ϖ (rationalFiltration ϖ Λ) = Λ := by
  refine ⟨filtrationLattice_rationalFiltration hinv hϖ, fun h g v hv ↦ ?_⟩
  rw [← h] at hv ⊢
  exact smul_mem_filtrationLattice g hv

/-- Suppose that `Γ`-invariant classes of `B` modulo `A`-submodules come from `L`. If `Λ` is
`Γ`-stable, then `Λ` is contained in `Λ'` exactly when the filtration induced by `Λ` is contained in
the one induced by `Λ'`. -/
theorem rationalFiltration_le_rationalFiltration_iff (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) :
    rationalFiltration ϖ Λ ≤ rationalFiltration ϖ Λ' ↔ Λ ≤ Λ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ rationalFiltration_mono h⟩
  rw [← filtrationLattice_rationalFiltration hinv hϖ hΛ, filtrationLattice_le_iff]
  exact fun i d hd ↦ mem_rationalFiltration.mp (h i hd)

/-- If `Γ`-invariant classes of `B` modulo `A`-submodules come from `L`, then a `Γ`-stable submodule
is determined by its filtration. -/
theorem rationalFiltration_inj (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) (hΛ' : ∀ (g : Γ), ∀ v ∈ Λ', g • v ∈ Λ') :
    rationalFiltration ϖ Λ = rationalFiltration ϖ Λ' ↔ Λ = Λ' := by
  simp only [le_antisymm_iff, rationalFiltration_le_rationalFiltration_iff hinv hϖ hΛ,
    rationalFiltration_le_rationalFiltration_iff hinv hϖ hΛ']

end TauCeti
