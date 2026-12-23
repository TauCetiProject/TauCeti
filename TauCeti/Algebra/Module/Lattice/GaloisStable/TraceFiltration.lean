/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.GaloisStable.Filtration
public import TauCeti.Algebra.Module.Lattice.StandardLattice
public import TauCeti.Algebra.Module.Lattice.TraceFiltration
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Data.Multiset.CountLE
import TauCeti.LinearAlgebra.TensorProduct.SMulDistribClass

/-!
# The trace filtration of a Galois-stable lattice

Let `A` be a discrete valuation ring with fraction field `B`, uniformizer `t` and maximal ideal `𝔪`,
let `L ⊆ A` be a field, and let `D` be a vector space over `L`. The *standard lattice* of
`B ⊗[L] D` is `Λ₀ = A ⊗ D` (`TauCeti.standardLattice`). A second lattice `Λ` induces two
filtrations:

* the trace filtration `trFil^i = image (tⁱ Λ ∩ Λ₀ → Λ₀ / 𝔪 Λ₀)` of the residue space
  `Λ₀ / 𝔪 Λ₀`, a vector space over the residue field of `A` (`Submodule.traceFiltration`);
* the filtration `F^i = {d | 1 ⊗ d ∈ tⁱ Λ}` of `D` itself (`TauCeti.rationalFiltration`).

The class of `1 ⊗ d` lies in `trFil^i` whenever `d ∈ F^i`, but in general not conversely. Suppose
that a group `Γ` acts compatibly on `A` and `B`, trivially on `L`, and that `Γ`-invariant classes of
`B` modulo `A`-submodules come from `L`. This file shows that for `Γ`-stable `Λ` the filtration
`F` is an `L`-form of the trace filtration: `d ∈ F^i` exactly when the class of `1 ⊗ d` lies in
`trFil^i`, and these classes span `trFil^i`. It follows that `dim F^i` is the number of elementary
divisors of `Λ` relative to `Λ₀` that are at most `-i`: the jumps of `F` are the negatives of the
elementary divisors. For every full lattice `Λ`, stable or not, `F` is exhaustive and separated.

Together with `TauCeti.rationalFiltration_inj`, this says that `Λ ↦ F` is an injection from the
`Γ`-stable lattices with elementary divisors `μ` to the filtrations of `D` of type `-μ`, through
which the trace filtration factors. For `A = B_dR⁺` the trace filtration is the Białynicki-Birula
map from lattices to filtrations. Without a group action, the trace filtration can be the same
for different lattices; see `TauCeti.traceFiltration_shearedLattice_eq` in
`TauCeti.Examples.Algebra.Module.Lattice.TraceFiltration`.

## Main results

* `TauCeti.mk_toStandardLattice_mem_traceFiltration_iff`: for stable `Λ`, the class of `1 ⊗ d`
  lies in `trFil^i` exactly when `d ∈ F^i`.
* `TauCeti.traceFiltration_standardLattice_eq_span`: for stable `Λ`, these classes span `trFil^i`.
* `TauCeti.finrank_rationalFiltration`: the dimension of `F^i` in terms of elementary divisors.
* `TauCeti.iSup_rationalFiltration`, `TauCeti.iInf_rationalFiltration`: `F` is exhaustive and
  separated.
* `TauCeti.latticeElementaryDivisors_standardLattice_eq_iff`: two stable lattices have the same
  elementary divisors relative to `Λ₀` exactly when their filtrations have the same dimensions.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  §3.6, <https://arxiv.org/abs/2208.07195>.
* S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures I: transcendence of the
  de Rham lattice*, §3.2, <https://arxiv.org/abs/2308.11065>.
-/

public section

open IsLocalRing Module TensorProduct
open scoped Pointwise

namespace TauCeti

section Action

variable {L A B D Γ : Type*} [Monoid Γ] [CommRing L] [CommRing A] [CommRing B]
  [Algebra L B] [Algebra A B] [AddCommGroup D] [Module L D] [MulSemiringAction Γ A]
  [MulSemiringAction Γ B] [SMulDistribClass Γ A B] [SMulCommClass L Γ B]

/-- The standard lattice is stable under `Γ`. -/
theorem smul_mem_standardLattice (g : Γ) {v : B ⊗[L] D} (hv : v ∈ standardLattice L A B D) :
    g • v ∈ standardLattice L A B D := by
  rw [standardLattice_eq_span] at hv ⊢
  have := MulSemiringAction.smulDistribClass_of_isScalarTower A B Γ (B ⊗[L] D)
  refine DistribMulAction.smul_mem_span_of_forall_smul_mem (fun g v hv ↦ ?_) g hv
  obtain ⟨d, rfl⟩ := hv
  rw [smul_tmul', smul_one]
  exact Submodule.subset_span ⟨d, rfl⟩

end Action

section TraceFiltration

section CommRing

variable {L A B D : Type*} [CommRing L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field B] [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [IsFractionRing A B]
  [AddCommGroup D] [Module L D]

omit [Algebra L A] [IsScalarTower L A B] in
/-- A vector of the standard lattice lies in `𝔪` times the standard lattice exactly when `ϖ⁻¹` times
it lies in the standard lattice. -/
private theorem mem_maximalIdeal_smul_top_iff {ϖ : A} (hϖ : Irreducible ϖ)
    {v : standardLattice L A B D} :
    v ∈ maximalIdeal A • (⊤ : Submodule A (standardLattice L A B D)) ↔
      (algebraMap A B ϖ)⁻¹ • (v : B ⊗[L] D) ∈ standardLattice L A B D := by
  have h0 : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr hϖ.ne_zero
  have hπ : (Units.mk0 _ h0 : B) = algebraMap A B ϖ := Units.val_mk0 h0
  rw [Submodule.mem_smul_top_iff, Submodule.maximalIdeal_smul_eq_units_smul hϖ hπ]
  -- As in `mem_rationalFiltration_iff_one_tmul_mem`, the two actions of the units of `B` agree only
  -- after unfolding, so the general lemma is not used by `rw`.
  refine Submodule.mem_pointwise_smul_iff_inv_smul_mem.trans ?_
  rw [Units.smul_def, Units.val_inv_eq_inv_val, hπ]

omit [IsFractionRing A B] in
/-- If `tⁱ Λ` contains `a ⊗ d` with `a ∈ A`, then the class of `a ⊗ d` in the residue space is
spanned by classes of vectors `1 ⊗ d'` with `d'` in the `i`-th step of the filtration induced by
`Λ`: either `a ∈ 𝔪`, and the class is zero, or `a` is a unit, and `d` itself lies in that step. -/
private theorem mk_smul_toStandardLattice_mem_span {ϖ : A} {Λ : Submodule A (B ⊗[L] D)} {i : ℤ}
    {a : A} {d : D} (hd : (algebraMap A B ϖ ^ (-i)) • (algebraMap A B a ⊗ₜ[L] d) ∈ Λ) :
    Submodule.Quotient.mk (p := maximalIdeal A • (⊤ : Submodule A (standardLattice L A B D)))
      (a • toStandardLattice L A B d) ∈ Submodule.span (A ⧸ maximalIdeal A)
        ((fun d ↦ Submodule.Quotient.mk
          (p := maximalIdeal A • (⊤ : Submodule A (standardLattice L A B D)))
          (toStandardLattice L A B d)) '' (rationalFiltration ϖ Λ i : Set D)) := by
  by_cases ha : a ∈ maximalIdeal A
  · have h : a • toStandardLattice L A B d ∈
        maximalIdeal A • (⊤ : Submodule A (standardLattice L A B D)) :=
      Submodule.smul_mem_smul ha Submodule.mem_top
    rw [(Submodule.Quotient.mk_eq_zero _).mpr h]
    exact zero_mem _
  · -- Here `a` is a unit, so `d` lies in the `i`-th step of the filtration.
    rw [Submodule.Quotient.mk_smul]
    refine Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ ?_))
    rw [smul_tmul', smul_eq_mul, mul_comm, ← Algebra.smul_def, ← smul_tmul'] at hd
    exact mem_rationalFiltration.mpr ((Λ.smul_mem_iff_of_isUnit (by simpa using ha)).mp hd)

/-- If `d` lies in the `i`-th step of the filtration induced by `Λ`, then the class of `1 ⊗ d` lies
in the `i`-th step of the trace filtration of `Λ`. -/
theorem mk_toStandardLattice_mem_traceFiltration {ϖ : A} (hϖ : Irreducible ϖ)
    {Λ : Submodule A (B ⊗[L] D)} {i : ℤ} {d : D} (hd : d ∈ rationalFiltration ϖ Λ i) :
    Submodule.Quotient.mk (toStandardLattice L A B d) ∈
      (standardLattice L A B D).traceFiltration B Λ i := by
  have h0 : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr hϖ.ne_zero
  have hπ : (Units.mk0 _ h0 : B) = algebraMap A B ϖ := Units.val_mk0 h0
  exact (Submodule.mem_traceFiltration_iff hϖ hπ).mpr
    ⟨_, by rwa [coe_toStandardLattice, ← mem_rationalFiltration_iff_one_tmul_mem hπ], rfl⟩

/-- The filtration induced by a full lattice is everything at the indices `i` for which every
elementary divisor is at most `-i`. -/
theorem rationalFiltration_eq_top_of_forall_le [Module.Finite L D] {ϖ : A}
    {Λ : Submodule A (B ⊗[L] D)} [Λ.IsFullLattice B] (hϖ : Irreducible ϖ) {i : ℤ}
    (h : ∀ a ∈ (standardLattice L A B D).latticeElementaryDivisors B Λ, a ≤ -i) :
    rationalFiltration ϖ Λ i = ⊤ := by
  have h0 : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr hϖ.ne_zero
  have hπ : (Units.mk0 _ h0 : B) = algebraMap A B ϖ := Units.val_mk0 h0
  exact eq_top_iff.mpr fun d _ ↦ (mem_rationalFiltration_iff_one_tmul_mem hπ).mpr
    (Submodule.le_zpow_smul_of_forall_le hϖ hπ h (one_tmul_mem_standardLattice L A B d))

end CommRing

variable {L A B D : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field B] [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [IsFractionRing A B]
  [AddCommGroup D] [Module L D]

section Full

variable {ϖ : A} {Λ : Submodule A (B ⊗[L] D)} [Λ.IsFullLattice B]

/-- The filtration induced by a full lattice vanishes at the indices `i` for which every
elementary divisor is greater than `-i`. -/
theorem rationalFiltration_eq_bot_of_forall_lt [FiniteDimensional L D] (hϖ : Irreducible ϖ) {i : ℤ}
    (h : ∀ a ∈ (standardLattice L A B D).latticeElementaryDivisors B Λ, -i < a) :
    rationalFiltration ϖ Λ i = ⊥ := by
  refine eq_bot_iff.mpr fun d hd ↦ ?_
  have hd := mk_toStandardLattice_mem_traceFiltration hϖ hd
  rwa [Submodule.traceFiltration_eq_bot_of_forall_lt h, Submodule.mem_bot,
    Submodule.Quotient.mk_eq_zero, toStandardLattice_mem_smul_top_iff] at hd

/-- The filtration induced by a full lattice is exhaustive. -/
theorem iSup_rationalFiltration (hϖ : Irreducible ϖ) : ⨆ i, rationalFiltration ϖ Λ i = ⊤ := by
  have : Module.Finite B (B ⊗[L] D) := .of_isFullLattice Λ
  have : FiniteDimensional L D := .of_finite_tensorProduct_of_faithfullyFlat B
  obtain ⟨m, hm⟩ := ((standardLattice L A B D).latticeElementaryDivisors B Λ).toFinset.bddAbove
  refine eq_top_iff.mpr (le_iSup_of_le (-m)
    (rationalFiltration_eq_top_of_forall_le hϖ fun a ha ↦ ?_).ge)
  rw [neg_neg]
  exact hm (Multiset.mem_toFinset.mpr ha)

/-- The filtration induced by a full lattice is separated. -/
theorem iInf_rationalFiltration (hϖ : Irreducible ϖ) : ⨅ i, rationalFiltration ϖ Λ i = ⊥ := by
  have : Module.Finite B (B ⊗[L] D) := .of_isFullLattice Λ
  have : FiniteDimensional L D := .of_finite_tensorProduct_of_faithfullyFlat B
  obtain ⟨m, hm⟩ := ((standardLattice L A B D).latticeElementaryDivisors B Λ).toFinset.bddBelow
  refine eq_bot_iff.mpr (iInf_le_of_le (1 - m)
    (rationalFiltration_eq_bot_of_forall_lt hϖ fun a ha ↦ ?_).le)
  have := hm (Multiset.mem_toFinset.mpr ha)
  omega

end Full

section Stable

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ A] [MulSemiringAction Γ B]
  [SMulDistribClass Γ A B] [SMulCommClass L Γ B] {ϖ : A} {Λ Λ' : Submodule A (B ⊗[L] D)}

variable (hinv : ∀ (S : Submodule A B) (x : B), (∀ g : Γ, g • x - x ∈ S) →
  ∃ a : L, x - algebraMap L B a ∈ S)

include hinv

/-- **The trace filtration of a stable lattice, on vectors of `D`.** Suppose that `Γ`-invariant
classes of `B` modulo `A`-submodules come from `L`, and let `Λ` be `Γ`-stable. Then the class of
`1 ⊗ d` lies in the `i`-th step of the trace filtration of `Λ` exactly when `1 ⊗ d` itself lies in
`tⁱ Λ`, that is, when `d` lies in the `i`-th step of the filtration induced by `Λ`. -/
theorem mk_toStandardLattice_mem_traceFiltration_iff (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) {i : ℤ} {d : D} :
    Submodule.Quotient.mk (toStandardLattice L A B d) ∈
      (standardLattice L A B D).traceFiltration B Λ i ↔ d ∈ rationalFiltration ϖ Λ i := by
  refine ⟨fun hd ↦ ?_, mk_toStandardLattice_mem_traceFiltration hϖ⟩
  have h0 : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr hϖ.ne_zero
  have hπ : (Units.mk0 _ h0 : B) = algebraMap A B ϖ := Units.val_mk0 h0
  obtain ⟨v, hv, hvd⟩ := (Submodule.mem_traceFiltration_iff hϖ hπ).mp hd
  -- `v` represents the class of `1 ⊗ d`, and lies in `tⁱ Λ`.
  replace hv := Submodule.mem_zpow_smul_iff_zpow_neg_smul_mem.mp hv
  rw [hπ] at hv
  replace hvd : (algebraMap A B ϖ)⁻¹ • ((v : B ⊗[L] D) - 1 ⊗ₜ[L] d) ∈ standardLattice L A B D := by
    rwa [Submodule.Quotient.eq, mem_maximalIdeal_smul_top_iff hϖ, Submodule.coe_sub,
      coe_toStandardLattice] at hvd
  -- Modulo the submodule `N = t Λ₀ ∩ tⁱ Λ`, the vector `v` is invariant.
  let N : Submodule A (B ⊗[L] D) :=
    (standardLattice L A B D).comap
      ((LinearMap.lsmul B (B ⊗[L] D) (algebraMap A B ϖ)⁻¹).restrictScalars A) ⊓
    Λ.comap ((LinearMap.lsmul B (B ⊗[L] D) (algebraMap A B ϖ ^ (-i))).restrictScalars A)
  have hN (w : B ⊗[L] D) : w ∈ N ↔ (algebraMap A B ϖ)⁻¹ • w ∈ standardLattice L A B D ∧
    (algebraMap A B ϖ ^ (-i)) • w ∈ Λ := by simp [N]
  have hst := fun (g : Γ) (w : B ⊗[L] D) ↦ smul_mem_standardLattice (A := A) g (v := w)
  obtain ⟨d', hd'⟩ := exists_sub_one_tmul_mem_of_forall_smul_sub_mem hinv (N := N)
    (z := v) fun g ↦ by
      refine (hN _).mpr ⟨?_, ?_⟩
      · have h : g • (v : B ⊗[L] D) - (v : B ⊗[L] D) =
            g • ((v : B ⊗[L] D) - 1 ⊗ₜ d) - ((v : B ⊗[L] D) - 1 ⊗ₜ d) := by
          rw [smul_sub g, smul_tmul', smul_one, sub_sub_sub_cancel_right]
        rw [h, smul_sub]
        exact sub_mem (smul_smul_mem hst g _ hvd) hvd
      · rw [smul_sub]
        exact sub_mem (smul_smul_mem hΛ g _ hv) hv
  rw [hN] at hd'
  -- The resulting vector `d'` has the same class as `d`, hence is equal to it.
  obtain rfl : d = d' := by
    rw [← sub_eq_zero, ← toStandardLattice_mem_smul_top_iff (L := L) (B := B) (J := maximalIdeal A),
      mem_maximalIdeal_smul_top_iff hϖ, coe_toStandardLattice, tmul_sub,
      ← sub_sub_sub_cancel_left _ _ (v : B ⊗[L] D), smul_sub]
    exact sub_mem hd'.1 hvd
  have h : (algebraMap A B ϖ ^ (-i)) ⊗ₜ[L] d = (algebraMap A B ϖ ^ (-i)) • (v : B ⊗[L] D) -
      (algebraMap A B ϖ ^ (-i)) • ((v : B ⊗[L] D) - 1 ⊗ₜ d) := by
    rw [smul_sub _ (v : B ⊗[L] D), sub_sub_cancel, smul_tmul', smul_eq_mul, mul_one]
  rw [mem_rationalFiltration, h]
  exact sub_mem hv hd'.2

/-- **The trace filtration of a stable lattice is defined over `L`.** Suppose that `Γ`-invariant
classes of `B` modulo `A`-submodules come from `L`, and let `Λ` be `Γ`-stable. Then the `i`-th step
of the trace filtration of `Λ` is spanned by the classes of `1 ⊗ d`, for `d` in the `i`-th step of
the filtration of `D` induced by `Λ`. -/
theorem traceFiltration_standardLattice_eq_span (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) (i : ℤ) :
    (standardLattice L A B D).traceFiltration B Λ i = Submodule.span (A ⧸ maximalIdeal A)
      ((fun d ↦ Submodule.Quotient.mk (toStandardLattice L A B d)) ''
        (rationalFiltration ϖ Λ i : Set D)) := by
  have h0 : algebraMap A B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr hϖ.ne_zero
  have hπ : (Units.mk0 _ h0 : B) = algebraMap A B ϖ := Units.val_mk0 h0
  have hmem {d : D} := mk_toStandardLattice_mem_traceFiltration_iff hinv hϖ hΛ (i := i) (d := d)
  apply le_antisymm
  swap
  · rw [Submodule.span_le]
    rintro _ ⟨d, hd, rfl⟩
    exact hmem.mpr hd
  set T := Submodule.span (A ⧸ maximalIdeal A)
    ((fun d ↦ Submodule.Quotient.mk
      (p := maximalIdeal A • (⊤ : Submodule A (standardLattice L A B D)))
      (toStandardLattice L A B d)) '' (rationalFiltration ϖ Λ i : Set D))
  -- The stable submodule `N = Λ₀ ∩ tⁱ Λ` is spanned by pure tensors, so reduce only those.
  let N : Submodule A (B ⊗[L] D) := standardLattice L A B D ⊓
    Λ.comap ((LinearMap.lsmul B (B ⊗[L] D) (algebraMap A B ϖ ^ (-i))).restrictScalars A)
  have hN (w : B ⊗[L] D) : w ∈ N ↔ w ∈ standardLattice L A B D ∧
    (algebraMap A B ϖ ^ (-i)) • w ∈ Λ := by simp [N]
  have hle : N ≤ ((T.restrictScalars A).comap (Submodule.mkQ _)).map
      (standardLattice L A B D).subtype := by
    rw [← span_tmul_eq_of_forall_smul_mem hinv (N := N) fun g w hw ↦
      (hN _).mpr ⟨smul_mem_standardLattice g ((hN w).mp hw).1,
        smul_smul_mem hΛ g _ ((hN w).mp hw).2⟩, Submodule.span_le]
    rintro _ ⟨hx, x, d, rfl⟩
    rw [hN] at hx
    rcases eq_or_ne d 0 with rfl | hd
    · rw [tmul_zero]
      exact zero_mem _
    obtain ⟨a, rfl⟩ := (tmul_mem_standardLattice_iff hd).mp hx.1
    refine ⟨a • toStandardLattice L A B d, ?_,
      by simp [Algebra.algebraMap_eq_smul_one, smul_tmul']⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mkQ_apply]
    exact mk_smul_toStandardLattice_mem_span hx.2
  intro x hx
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_traceFiltration_iff hϖ hπ).mp hx
  replace hv : (v : B ⊗[L] D) ∈ N :=
    (hN _).mpr ⟨v.property, hπ ▸ Submodule.mem_zpow_smul_iff_zpow_neg_smul_mem.mp hv⟩
  obtain ⟨w, hw, hwv⟩ := hle hv
  rwa [Subtype.ext hwv, SetLike.mem_coe, Submodule.mem_comap, Submodule.mkQ_apply,
    Submodule.restrictScalars_mem] at hw

variable [FiniteDimensional L D] [Λ.IsFullLattice B]

/-- **Type of the filtration induced by a stable lattice.** The dimension of its `i`-th step is the
number of elementary divisors of `Λ`, relative to the standard lattice, that are at most `-i`. -/
theorem finrank_rationalFiltration (hϖ : Irreducible ϖ)
    (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ) (i : ℤ) :
    finrank L (rationalFiltration ϖ Λ i) =
      (((standardLattice L A B D).latticeElementaryDivisors B Λ).filter (· ≤ -i)).card := by
  rw [← Submodule.finrank_traceFiltration, traceFiltration_standardLattice_eq_span hinv hϖ hΛ,
    finrank_span_mk_toStandardLattice]

/-- Two stable lattices have the same position relative to the standard lattice exactly when the
filtrations they induce have the same dimensions. -/
theorem latticeElementaryDivisors_standardLattice_eq_iff [Λ'.IsFullLattice B]
    (hϖ : Irreducible ϖ) (hΛ : ∀ (g : Γ), ∀ v ∈ Λ, g • v ∈ Λ)
    (hΛ' : ∀ (g : Γ), ∀ v ∈ Λ', g • v ∈ Λ') :
    (standardLattice L A B D).latticeElementaryDivisors B Λ =
        (standardLattice L A B D).latticeElementaryDivisors B Λ' ↔
      ∀ i, finrank L (rationalFiltration ϖ Λ i) = finrank L (rationalFiltration ϖ Λ' i) := by
  simp only [finrank_rationalFiltration hinv hϖ hΛ, finrank_rationalFiltration hinv hϖ hΛ',
    ← Multiset.countP_eq_card_filter]
  refine ⟨fun h i ↦ by rw [h], fun h ↦ ?_⟩
  exact Multiset.eq_of_forall_mem_countP_le_eq fun a _ ↦ by simpa using h (-a)

end Stable

end TraceFiltration

end TauCeti
