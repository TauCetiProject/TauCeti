/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.HodgeNumber
public import TauCeti.Algebra.Module.Lattice.RationalFiltration
public import TauCeti.LinearAlgebra.TensorProduct.Filtration.Lattice
import TauCeti.Algebra.Module.Lattice.GaloisStable.Basic
import TauCeti.Algebra.Module.Lattice.GaloisStable.Filtration
import TauCeti.Algebra.Module.Lattice.GaloisStable.TraceFiltration
import TauCeti.Data.Multiset.CountLE

/-!
# Galois-stable lattices correspond to filtrations

Let `A` be a discrete valuation ring with fraction field `B`, both algebras over a field `L`, let
`t` be a uniformizer of `A` and `D` a finite-dimensional vector space over `L`. Let `Γ` be a group
acting compatibly on `A` and `B` and trivially on `L`, such that `Γ`-invariant classes of `B` modulo
`A`-submodules come from `L`. Then the `Γ`-stable `A`-lattices in `B ⊗[L] D` correspond bijectively
to the decreasing, exhaustive and separated filtrations of `D`. The lattice `Λ` goes to the
filtration `Fⁱ = {d | t⁻ⁱ ⊗ d ∈ Λ}`, and `F` to the lattice `Fil⁰ (B ⊗ D) = ∑ᵢ t⁻ⁱ A ⊗ Fⁱ`. The
filtration `F` has type `w` exactly when the elementary divisors of `Λ` relative to the standard
lattice `A ⊗ D` are the integers `-wⱼ`. Every such filtration has a type
(`TauCeti.exists_antitone_hasFiltrationType_iff`).

For `A = B_dR⁺` and `B = B_dR` this is the description of the classical points of a Schubert cell in
the `B_dR⁺`-affine Grassmannian of `GLₙ` by the points of a flag variety. The assumption on
invariant classes is proved for `B_dR⁺` in
`TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Unramified`.

## Main definitions

* `TauCeti.stableLatticeOfTypeEquiv`: the bijection between stable lattices with elementary divisors
  `-wⱼ` and filtrations of type `w`.

## Main results

* `TauCeti.filtrationLattice_rationalFiltration`, `TauCeti.rationalFiltration_filtrationLattice`:
  the two constructions are mutually inverse.
* `TauCeti.smul_mem_filtrationLattice`: the lattice of a filtration is stable.
* `TauCeti.hasFiltrationType_rationalFiltration_iff`: the types on both sides correspond.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  §3.6, <https://arxiv.org/abs/2208.07195>.
-/

public section

open Module TensorProduct

namespace TauCeti

/-- If `ϖ` is a nonzero nonunit of `A ⊆ B`, then the filtration induced by the lattice
`Fil⁰ (B ⊗ D)` of a decreasing filtration `F` of `D` is `F` itself. -/
theorem rationalFiltration_filtrationLattice {L A B D : Type*} [Field L] [CommRing A] [Field B]
    [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [FaithfulSMul A B]
    [AddCommGroup D] [Module L D] {ϖ : A} (hϖ : ϖ ≠ 0) (hϖu : ¬IsUnit ϖ) {F : ℤ → Submodule L D}
    (hF : Antitone F) : rationalFiltration ϖ (filtrationLattice B ϖ F) = F := by
  ext i d
  rw [mem_rationalFiltration, zpow_neg_tmul_mem_filtrationLattice_iff hϖ hϖu hF]

variable {L A B D Γ : Type*} [Field L] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field B] [Algebra L A] [Algebra L B] [Algebra A B] [IsScalarTower L A B] [IsFractionRing A B]
  [AddCommGroup D] [Module L D] {ϖ : A}

variable [Group Γ] [MulSemiringAction Γ A] [MulSemiringAction Γ B] [SMulDistribClass Γ A B]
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

/-- If `Γ`-invariant classes of `B` modulo `A`-submodules come from `L`, then a `Γ`-stable submodule
`Λ` of `B ⊗[L] D` is the lattice `Fil⁰ (B ⊗ D)` of the filtration it induces on `D`. -/
theorem filtrationLattice_rationalFiltration
    (hinv : ∀ (S : Submodule A B) (x : B), (∀ g : Γ, g • x - x ∈ S) →
      ∃ a : L, x - algebraMap L B a ∈ S)
    (hϖ : Irreducible ϖ) {Λ : Submodule A (B ⊗[L] D)} (hΛ : ∀ g : Γ, ∀ v ∈ Λ, g • v ∈ Λ) :
    filtrationLattice B ϖ (rationalFiltration ϖ Λ) = Λ := by
  rw [filtrationLattice_def, span_iUnion_rationalFiltration hinv hϖ hΛ]

variable [FiniteDimensional L D]

include hinv in
/-- **The correspondence of types.** Suppose that `Γ`-invariant classes of `B` modulo `A`-submodules
come from `L`. The filtration of `D` induced by a `Γ`-stable full lattice `Λ` has type `w` exactly
when the elementary divisors of `Λ` relative to the standard lattice are the integers `-wⱼ`. -/
theorem hasFiltrationType_rationalFiltration_iff (hϖ : Irreducible ϖ)
    {Λ : Submodule A (B ⊗[L] D)} [Λ.IsFullLattice B] (hΛ : ∀ g : Γ, ∀ v ∈ Λ, g • v ∈ Λ)
    {ι : Type*} [Fintype ι] {w : ι → ℤ} :
    HasFiltrationType (rationalFiltration ϖ Λ) w ↔
      (standardLattice L A B D).latticeElementaryDivisors B Λ =
        Finset.univ.val.map fun j ↦ -w j := by
  have hcount (i : ℤ) : (Finset.univ.val.map fun j ↦ -w j).countP (· ≤ -i) =
      (Finset.univ.filter fun j ↦ i ≤ w j).card := by
    simp [Multiset.countP_map, Finset.card, Finset.filter]
  have hfin (i : ℤ) := finrank_rationalFiltration hinv hϖ hΛ i
  simp only [← Multiset.countP_eq_card_filter] at hfin
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨rationalFiltration_antitone <|
    (map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr hϖ.ne_zero, ?_, fun i ↦ ?_⟩⟩
  · -- In the opposite order on `ℤ`, the numbers of elements at most `-i` are upper counts.
    refine Multiset.eq_of_forall_mem_countP_ge_eq (α := ℤᵒᵈ) fun a _ ↦ ?_
    have := (hfin (-OrderDual.ofDual a)).symm.trans ((h.finrank_eq _).trans (hcount _).symm)
    rwa [neg_neg] at this
  · rw [← finrank_baseChange (R := B),
      ← Submodule.card_latticeElementaryDivisors (standardLattice L A B D) Λ, h]
    simp
  · rw [hfin, h, hcount]

/-- **Stable lattices and filtrations of a given type.** Suppose that `Γ`-invariant classes of `B`
modulo `A`-submodules come from `L`. Then `Λ ↦ Fⁱ = {d | t⁻ⁱ ⊗ d ∈ Λ}` is a bijection from the
`Γ`-stable full `A`-lattices in `B ⊗[L] D` with elementary divisors `-wⱼ` relative to the standard
lattice to the filtrations of `D` of type `w`. The inverse sends `F` to `∑ᵢ t⁻ⁱ A ⊗ Fⁱ`. -/
noncomputable def stableLatticeOfTypeEquiv (hϖ : Irreducible ϖ) {ι : Type*} [Fintype ι]
    (w : ι → ℤ) :
    {Λ : Submodule A (B ⊗[L] D) // (∀ g : Γ, ∀ v ∈ Λ, g • v ∈ Λ) ∧ ∃ _ : Λ.IsFullLattice B,
      (standardLattice L A B D).latticeElementaryDivisors B Λ =
        Finset.univ.val.map fun j ↦ -w j} ≃
      {F : ℤ → Submodule L D // HasFiltrationType F w} where
  toFun Λ := ⟨rationalFiltration ϖ Λ.val,
    have := Λ.property.right.choose
    (hasFiltrationType_rationalFiltration_iff hinv hϖ Λ.property.left).mpr
      Λ.property.right.choose_spec⟩
  invFun F :=
    have hF := F.property
    have hstable (g : Γ) := fun v (hv : v ∈ filtrationLattice B ϖ F.val) ↦
      smul_mem_filtrationLattice g hv
    have hfull := isFullLattice_filtrationLattice (B := B) hϖ.ne_zero hF.antitone hF.iSup_eq_top
      hF.iInf_eq_bot
    ⟨filtrationLattice B ϖ F.val, hstable, hfull,
      (hasFiltrationType_rationalFiltration_iff hinv hϖ hstable).mp <| by
        rwa [rationalFiltration_filtrationLattice hϖ.ne_zero hϖ.not_isUnit hF.antitone]⟩
  left_inv Λ := Subtype.ext (filtrationLattice_rationalFiltration hinv hϖ Λ.property.left)
  right_inv F := Subtype.ext
    (rationalFiltration_filtrationLattice hϖ.ne_zero hϖ.not_isUnit F.property.antitone)

/-- `stableLatticeOfTypeEquiv` sends `Λ` to the filtration `Fⁱ = {d | t⁻ⁱ ⊗ d ∈ Λ}`. -/
@[simp]
theorem coe_stableLatticeOfTypeEquiv_apply (hϖ : Irreducible ϖ) {ι : Type*} [Fintype ι]
    (w : ι → ℤ) (Λ : {Λ : Submodule A (B ⊗[L] D) // (∀ g : Γ, ∀ v ∈ Λ, g • v ∈ Λ) ∧
      ∃ _ : Λ.IsFullLattice B, (standardLattice L A B D).latticeElementaryDivisors B Λ =
        Finset.univ.val.map fun j ↦ -w j}) :
    (stableLatticeOfTypeEquiv hinv hϖ w Λ : ℤ → Submodule L D) = rationalFiltration ϖ Λ.val :=
  (rfl)

/-- The inverse of `stableLatticeOfTypeEquiv` sends `F` to `∑ᵢ t⁻ⁱ A ⊗ Fⁱ`. -/
@[simp]
theorem coe_stableLatticeOfTypeEquiv_symm_apply (hϖ : Irreducible ϖ) {ι : Type*} [Fintype ι]
    (w : ι → ℤ) (F : {F : ℤ → Submodule L D // HasFiltrationType F w}) :
    ((stableLatticeOfTypeEquiv hinv hϖ w).symm F : Submodule A (B ⊗[L] D)) =
      filtrationLattice B ϖ F.val :=
  (rfl)

end TauCeti
