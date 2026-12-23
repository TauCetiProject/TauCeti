/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.GaloisStable.Basic
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# The filtration induced by a lattice in a scalar extension

Let `A` be a commutative ring and `B` a field that is an `A`-algebra, both algebras over a ring `L`,
and let `t ∈ B` be the image of `ϖ ∈ A`, assumed nonzero. An `A`-submodule `Λ` of `B ⊗[L] D` induces
a decreasing filtration of the `L`-module `D`,

```text
F^i = {d ∈ D | t ^ (-i) ⊗ d ∈ Λ} = {d ∈ D | 1 ⊗ d ∈ t ^ i Λ}.
```

When `A` is a discrete valuation ring with fraction field `B` and `ϖ` is a uniformizer, the
filtration does not depend on `ϖ`. In general it forgets a large part of `Λ`. Suppose however that
`L` is a field, that a group `Γ` acts compatibly on `A` and `B`, and that `Γ`-invariant classes of
`B` modulo `A`-submodules come from `L`. Then a `Γ`-stable `Λ` is recovered from its filtration: it
is the `A`-span `∑ᵢ t ^ (-i) A ⊗ F^i`. Inclusions of stable submodules are therefore the same as
inclusions of their filtrations. For `A = B_dR⁺`, this is the reason why a Galois-stable lattice in
`B_dR ⊗ D` is determined by a filtration of `D`.

## Main definitions

* `TauCeti.rationalFiltration`: the filtration of `D` induced by an `A`-submodule of `B ⊗[L] D`.

## Main results

* `TauCeti.rationalFiltration_antitone`: the filtration is decreasing.
* `TauCeti.rationalFiltration_eq_of_irreducible`: it does not depend on the uniformizer.
* `TauCeti.rationalFiltration_zpow_smul`: replacing `Λ` by `t ^ n Λ` shifts the index by `n`.
* `TauCeti.span_iUnion_rationalFiltration`: a stable submodule is recovered from its filtration.
* `TauCeti.forall_smul_mem_iff_span_iUnion_rationalFiltration_eq`: only the stable submodules are.
* `TauCeti.rationalFiltration_le_rationalFiltration_iff`, `TauCeti.rationalFiltration_inj`: on
  stable submodules, the filtration reflects inclusions and is injective.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  §3.6, <https://arxiv.org/abs/2208.07195>.
-/

public section

open IsLocalRing Module TensorProduct
open scoped Pointwise

namespace TauCeti

section Definition

variable {L A B D : Type*} [CommRing L] [CommRing A] [Field B] [Algebra L A] [Algebra L B]
  [Algebra A B] [IsScalarTower L A B] [AddCommGroup D] [Module L D]

/-- The filtration of `D` induced by an `A`-submodule `Λ` of `B ⊗[L] D`: its `i`-th step consists
of the `d` with `t⁻ⁱ ⊗ d ∈ Λ`, where `t` is the image of `ϖ` in `B`. It is formed by the vectors of
`tⁱ Λ` that are rational over `L`, in contrast to filtrations of the reduction of a lattice modulo
`t` such as `Submodule.traceFiltration`. -/
def rationalFiltration (ϖ : A) (Λ : Submodule A (B ⊗[L] D)) (i : ℤ) : Submodule L D :=
  (Λ.restrictScalars L).comap (TensorProduct.mk L B D (algebraMap A B ϖ ^ (-i)))

variable {ϖ : A} {Λ Λ' : Submodule A (B ⊗[L] D)}

/-- A vector `d` lies in the `i`-th step of the filtration induced by `Λ` exactly when
`t⁻ⁱ ⊗ d ∈ Λ`. -/
@[simp]
theorem mem_rationalFiltration {i : ℤ} {d : D} :
    d ∈ rationalFiltration ϖ Λ i ↔ (algebraMap A B ϖ ^ (-i)) ⊗ₜ[L] d ∈ Λ :=
  Iff.rfl

/-- A larger submodule induces a larger filtration. -/
@[gcongr]
theorem rationalFiltration_mono (h : Λ ≤ Λ') : rationalFiltration ϖ Λ ≤ rationalFiltration ϖ Λ' :=
  fun _ _ hd ↦ mem_rationalFiltration.mpr (h (mem_rationalFiltration.mp hd))

/-- A vector `v` lies in `tⁱ Λ` exactly when `t⁻ⁱ v` lies in `Λ`, where the unit `t` of `B` is the
image of `ϖ`. -/
theorem mem_zpow_smul_iff_zpow_neg_smul_mem {π : Bˣ} (hπ : (π : B) = algebraMap A B ϖ) {i : ℤ}
    {v : B ⊗[L] D} : v ∈ π ^ i • Λ ↔ (algebraMap A B ϖ ^ (-i)) • v ∈ Λ := by
  -- The units of `B` act on `B ⊗[L] D` both through the left factor and through the `B`-module
  -- structure. The two agree only after unfolding, so the general lemma is not used by `rw`.
  refine Submodule.mem_pointwise_smul_iff_inv_smul_mem.trans ?_
  rw [← zpow_neg, Units.smul_def, Units.val_zpow_eq_zpow_val, hπ]

/-- A vector `d` lies in the `i`-th step of the filtration induced by `Λ` exactly when
`1 ⊗ d ∈ tⁱ Λ`. -/
theorem mem_rationalFiltration_iff_one_tmul_mem {π : Bˣ} (hπ : (π : B) = algebraMap A B ϖ) {i : ℤ}
    {d : D} : d ∈ rationalFiltration ϖ Λ i ↔ (1 : B) ⊗ₜ[L] d ∈ π ^ i • Λ := by
  rw [mem_rationalFiltration, mem_zpow_smul_iff_zpow_neg_smul_mem hπ, smul_tmul', smul_eq_mul,
    mul_one]

/-- Replacing `Λ` by `tⁿ Λ` shifts the filtration by `n`. -/
theorem rationalFiltration_zpow_smul {π : Bˣ} (hπ : (π : B) = algebraMap A B ϖ) (n i : ℤ) :
    rationalFiltration ϖ (π ^ n • Λ) i = rationalFiltration ϖ Λ (i + n) := by
  ext d
  rw [mem_rationalFiltration_iff_one_tmul_mem hπ, mem_rationalFiltration_iff_one_tmul_mem hπ,
    smul_smul, ← zpow_add]

/-- The filtration induced by a submodule is decreasing. -/
theorem rationalFiltration_antitone (hϖ : algebraMap A B ϖ ≠ 0) :
    Antitone (rationalFiltration ϖ Λ) := by
  intro i j hij d hd
  have hπ : (Units.mk0 _ hϖ : B) = algebraMap A B ϖ := Units.val_mk0 hϖ
  rw [mem_rationalFiltration_iff_one_tmul_mem hπ] at hd ⊢
  exact Submodule.zpow_smul_le_zpow_smul hπ hij Λ hd

end Definition

section DiscreteValuationRing

variable {L A B D : Type*} [CommRing L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field B] [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [IsFractionRing A B]
  [AddCommGroup D] [Module L D] {ϖ : A} {Λ : Submodule A (B ⊗[L] D)}

/-- Over a discrete valuation ring, the filtration does not depend on the uniformizer. -/
theorem rationalFiltration_eq_of_irreducible {ϖ' : A} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    rationalFiltration ϖ Λ = rationalFiltration ϖ' Λ := by
  have hπ := IsLocalization.map_units B ⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩
  have hπ' := IsLocalization.map_units B ⟨ϖ', mem_nonZeroDivisors_of_ne_zero hϖ'.ne_zero⟩
  ext i d
  rw [mem_rationalFiltration_iff_one_tmul_mem (π := hπ.unit) hπ.unit_spec,
    mem_rationalFiltration_iff_one_tmul_mem (π := hπ'.unit) hπ'.unit_spec,
    Submodule.zpow_smul_eq_zpow_smul_of_irreducible hϖ hϖ' hπ.unit_spec hπ'.unit_spec]

end DiscreteValuationRing

section Stable

variable {L A B D Γ : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field B] [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [IsFractionRing A B]
  [AddCommGroup D] [Module L D] {ϖ : A} {Λ Λ' : Submodule A (B ⊗[L] D)}
  [Group Γ] [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B]
  [SMulCommClass L Γ B]

variable (hinv : ∀ (S : Submodule A B) (x : B), (∀ g : Γ, g • x - x ∈ S) →
  ∃ a : L, x - algebraMap L B a ∈ S)

include hinv

/-- **Recovering a stable submodule from its filtration.** If `Γ`-invariant classes of `B` modulo
`A`-submodules come from `L`, then a `Γ`-stable `A`-submodule `Λ` of `B ⊗[L] D` with induced
filtration `F` is the `A`-span of the vectors `t⁻ⁱ ⊗ d` with `d ∈ Fⁱ`. -/
theorem span_iUnion_rationalFiltration (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) :
    Submodule.span A (⋃ i, (fun d ↦ (algebraMap A B ϖ ^ (-i)) ⊗ₜ[L] d) ''
      (rationalFiltration ϖ Λ i : Set D)) = Λ := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.iUnion_subset_iff]
    rintro i _ ⟨d, hd, rfl⟩
    exact mem_rationalFiltration.mp hd
  · conv_lhs => rw [← span_tmul_eq_of_forall_smul_mem hinv hΛ]
    rw [Submodule.span_le]
    rintro _ ⟨hv, x, d, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    -- Write `x = u tⁿ`; then `d` lies in the step of index `-n`.
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hx
    rw [Units.smul_def, ← smul_tmul'] at hv ⊢
    refine Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_iUnion.mpr ⟨-n, d, ?_, ?_⟩))
    · rw [SetLike.mem_coe, mem_rationalFiltration, neg_neg]
      exact (Λ.smul_mem_iff_of_isUnit u.isUnit).mp hv
    · simp only [neg_neg]

/-- A submodule is `Γ`-stable exactly when it is recovered from its filtration. -/
theorem forall_smul_mem_iff_span_iUnion_rationalFiltration_eq (hϖ : Irreducible ϖ) :
    (∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) ↔
      Submodule.span A (⋃ i, (fun d ↦ (algebraMap A B ϖ ^ (-i)) ⊗ₜ[L] d) ''
        (rationalFiltration ϖ Λ i : Set D)) = Λ := by
  refine ⟨span_iUnion_rationalFiltration hinv hϖ, fun h g v hv ↦ ?_⟩
  rw [← h] at hv ⊢
  refine smul_mem_span_of_forall_mem_exists_tmul_eq (fun w hw ↦ ?_) g hv
  obtain ⟨i, d, -, rfl⟩ := Set.mem_iUnion.mp hw
  exact ⟨_, d, rfl⟩

/-- If `Λ` is `Γ`-stable, then `Λ` is contained in `Λ'` exactly when the filtration induced by `Λ`
is contained in the one induced by `Λ'`. -/
theorem rationalFiltration_le_rationalFiltration_iff (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) :
    rationalFiltration ϖ Λ ≤ rationalFiltration ϖ Λ' ↔ Λ ≤ Λ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ rationalFiltration_mono h⟩
  rw [← span_iUnion_rationalFiltration hinv hϖ hΛ, Submodule.span_le, Set.iUnion_subset_iff]
  rintro i _ ⟨d, hd, rfl⟩
  exact mem_rationalFiltration.mp (h i hd)

/-- A `Γ`-stable submodule is determined by its filtration. -/
theorem rationalFiltration_inj (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) (hΛ' : ∀ (g : Γ), ∀ v ∈ Λ', g • v ∈ Λ') :
    rationalFiltration ϖ Λ = rationalFiltration ϖ Λ' ↔ Λ = Λ' := by
  simp only [le_antisymm_iff, rationalFiltration_le_rationalFiltration_iff hinv hϖ hΛ,
    rationalFiltration_le_rationalFiltration_iff hinv hϖ hΛ']

end Stable

end TauCeti
