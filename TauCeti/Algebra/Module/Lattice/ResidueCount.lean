/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.RingTheory.LocalRing.CovBy
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Free
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Vandermonde

/-!
# Counting lattices of a given type compatible with a linear map

Let `R` be a discrete valuation ring with maximal ideal `𝔪`, fraction field `K` and residue field
`κ` with `q` elements. Let `A` and `B` be full lattices in the `K`-vector spaces `V` and `W`, and
let `x : V → W` be a `K`-linear map with `x A ⊆ B`. A lattice `B₁` with `𝔪 B ⊆ B₁ ⊆ B` has *type*
`i` in `B` when `B ⧸ B₁` has length `i`.

The lattices between `𝔪 B` and `B` are the subspaces of `κ ⊗ B`, and the type is the codimension.
Those that contain `x A` are the subspaces that contain the range of the reduction of `x`. In the
same way the lattices `A₁ ⊇ A` with `𝔪 A₁ ⊆ A` and `x A₁ ⊆ B` are the subspaces of the kernel of
the reduction. Both numbers are Gaussian binomial coefficients, and the `q`-Vandermonde identity
gives, for `dim W = dim V + g`,

```text
#{B₁ ⊆ B of type i : x A ⊆ B₁} =
  ∑ l ≤ i, q ^ ((i - l) (g - l)) [g, l]_q #{A₁ ⊇ A of type i - l : x A₁ ⊆ B}.
```

This is the lattice count behind the relation between the Hecke operators of two general linear
groups and the kernel of a theta lift.

## Main results

* `Submodule.natCard_range_le_length_quotient_eq`: over a local ring, the number of submodules of
  type `i` in `L` that contain the image of a linear map.
* `Submodule.natCard_forall_mem_length_quotient_eq`: over a local ring, the number of submodules
  `N` between `𝔪 L` and `L` with `N ⧸ 𝔪 L` of length `i` that a linear map sends into `𝔪 Q`.
* `Submodule.natCard_superlattice_map_le_eq`: over a discrete valuation ring, the number of
  lattices `A₁ ⊇ A` of type `i` with `x A₁ ⊆ B`.
* `Submodule.natCard_sublattice_eq_sum_natCard_superlattice`: the identity displayed above.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter II, for counts of
  submodules over a discrete valuation ring.
* `TauCeti.gaussianBinomial_add_eq_sum` is the `q`-Vandermonde identity.
-/

public section

open IsLocalRing Module Submodule TauCeti
open scoped Pointwise TensorProduct

namespace Submodule

section LocalRing

variable {R M V : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

variable [Finite (ResidueField R)]

/-- For a finitely generated module `L` over a local ring with residue field of `q` elements, the
submodules `N` between `𝔪 L` and `L` with `L ⧸ N` of length `i` that contain the image of a linear
map `f` to `L` are counted by `[dim (κ ⊗ L) - r, i]_q`, where `r` is the rank of the reduction of
`f`. -/
theorem natCard_range_le_length_quotient_eq {L : Submodule R V} (hL : L.FG) (f : M →ₗ[R] L)
    (i : ℕ) :
    Nat.card {N : Submodule R V // N ∈ Set.Icc (maximalIdeal R • L) L ∧
        LinearMap.range (L.subtype ∘ₗ f) ≤ N ∧
        Module.length R (L ⧸ N.comap L.subtype) = i} =
      gaussianBinomial (Nat.card (ResidueField R))
        (finrank (ResidueField R) (ResidueField R ⊗[R] L) -
          finrank (ResidueField R) (LinearMap.range (f.baseChange (ResidueField R)))) i := by
  have := Module.Finite.of_fg hL
  rw [← card_submodule_le_finrank_quotient_eq_gaussianBinomial]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((iccOrderIsoResidueSubmodule L).toEquiv.subtypeEquiv fun N ↦ ?_))
  rw [length_quotient_eq_length_residue_quotient N, Module.length_eq_finrank, Nat.cast_inj]
  exact and_congr_left fun _ ↦ (range_baseChange_le_iccOrderIsoResidueSubmodule_iff f N).symm

/-- For a finitely generated module `L` over a local ring with residue field of `q` elements, the
submodules `N` between `𝔪 L` and `L` with `N ⧸ 𝔪 L` of length `i` that a linear map `f : L → Q`
sends into `𝔪 Q` are counted by `[d, i]_q`, where `d` is the dimension of the kernel of the
reduction of `f`. -/
theorem natCard_forall_mem_length_quotient_eq {L : Submodule R V} (hL : L.FG)
    {P : Type*} [AddCommGroup P] [Module R P] {Q : Submodule R P} (f : L →ₗ[R] Q) (i : ℕ) :
    Nat.card {N : Submodule R V // N ∈ Set.Icc (maximalIdeal R • L) L ∧
        (∀ x : L, (x : V) ∈ N → (f x : P) ∈ maximalIdeal R • Q) ∧
        Module.length R (N ⧸ (maximalIdeal R • L).comap N.subtype) = i} =
      gaussianBinomial (Nat.card (ResidueField R))
        (finrank (ResidueField R) (LinearMap.ker (f.baseChange (ResidueField R)))) i := by
  have := Module.Finite.of_fg hL
  have h₀ := card_submodule_Icc_finrank_eq_gaussianBinomial
    (bot_le : ⊥ ≤ LinearMap.ker (f.baseChange (ResidueField R))) (k := i) (by simp)
  rw [finrank_bot, Nat.sub_zero, Nat.sub_zero] at h₀
  rw [← h₀]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((iccOrderIsoResidueSubmodule L).toEquiv.subtypeEquiv fun N ↦ ?_))
  rw [length_quotient_maximalIdeal_smul_eq_finrank hL N, Nat.cast_inj]
  simp only [bot_le, true_and]
  refine and_congr_left fun _ ↦ ?_
  have key (x : L) :
      (1 : ResidueField R) ⊗ₜ[R] x ∈ LinearMap.ker (f.baseChange (ResidueField R)) ↔
        (f x : P) ∈ maximalIdeal R • Q := by
    have h𝔪 : maximalIdeal R • Q ∈ Set.Icc (maximalIdeal R • Q) Q := ⟨le_rfl, smul_le_right⟩
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul,
      ← one_tmul_mem_iccOrderIsoResidueSubmodule_iff ⟨_, h𝔪⟩ (f x),
      iccOrderIsoResidueSubmodule_left, mem_bot]
  constructor
  · intro h z hz
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R L (ResidueField R) residue_surjective z
    exact (key x).2 (h x ((one_tmul_mem_iccOrderIsoResidueSubmodule_iff N x).1 hz))
  · exact fun h x hx ↦ (key x).1 (h ((one_tmul_mem_iccOrderIsoResidueSubmodule_iff N x).2 hx))

end LocalRing

end Submodule

namespace Submodule

section Lattice

variable {R K V W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V] [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
  [Finite (ResidueField R)]

/-- Over a discrete valuation ring with residue field of `q` elements, the lattices `A₁ ⊇ A` with
`𝔪 A₁ ⊆ A`, `A₁ ⧸ A` of length `i` and `x A₁ ⊆ B` are counted by `[d, i]_q`, where `d` is the
dimension of the kernel of the reduction of `x : A → B`. -/
theorem natCard_superlattice_map_le_eq {A : Submodule R V} (hA : A.FG) {B : Submodule R W}
    (x : V →ₗ[K] W) (hx : ∀ a ∈ A, x.restrictScalars R a ∈ B) (i : ℕ) :
    Nat.card {A₁ : Submodule R V // A ≤ A₁ ∧ maximalIdeal R • A₁ ≤ A ∧
        A₁.map (x.restrictScalars R) ≤ B ∧ Module.length R (A₁ ⧸ A.comap A₁.subtype) = i} =
      gaussianBinomial (Nat.card (ResidueField R)) (finrank (ResidueField R)
        (LinearMap.ker (((x.restrictScalars R).restrict hx).baseChange (ResidueField R)))) i := by
  obtain ⟨ϖ, π, hϖ, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  have h𝔪W (C : Submodule R W) : maximalIdeal R • C = π • C := by
    ext w
    rw [hϖ.maximalIdeal_eq, ideal_span_singleton_smul]
    refine (mem_smul_pointwise_iff_exists w ϖ C).trans
      (Iff.trans ?_ (mem_smul_pointwise_iff_exists w π C).symm)
    simp only [Units.smul_def, hπ, algebraMap_smul]
  rw [← natCard_forall_mem_length_quotient_eq hA]
  refine Nat.card_congr ((MulAction.toPerm π).subtypeEquiv fun A₁ ↦ ?_)
  have hlen : Module.length R (↥(π • A₁) ⧸ (π • A).comap (π • A₁).subtype) =
      Module.length R (A₁ ⧸ A.comap A₁.subtype) :=
    length_quotient_comap_subtype_map (f := DistribSMul.toLinearMap R V π)
      (MulAction.injective π) A₁ A
  have hle : π • A ≤ π • A₁ ↔ A ≤ A₁ := pointwise_smul_le_pointwise_smul_iff
  rw [MulAction.toPerm_apply, h𝔪, h𝔪, h𝔪W, hlen]
  rw [Set.mem_Icc, hle, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun h ↦ and_congr_left fun _ ↦ ?_
  rw [map_le_iff_le_comap]
  constructor
  · rintro hB ⟨a, ha⟩ ha₁
    obtain ⟨b, hb, rfl⟩ := mem_smul_pointwise_iff_exists _ _ _ |>.1 ha₁
    refine mem_smul_pointwise_iff_exists _ _ _ |>.2 ⟨x b, hB hb, ?_⟩
    simp [Units.smul_def]
  · intro hB b hb
    have hb' : π • b ∈ π • A₁ := smul_mem_pointwise_smul b π A₁ hb
    have := hB ⟨π • b, h hb'⟩ hb'
    obtain ⟨c, hc, hcb⟩ := (mem_smul_pointwise_iff_exists _ π B).1 this
    have hxb : π • c = π • x b := hcb.trans (by simp [Units.smul_def])
    rwa [mem_comap, LinearMap.restrictScalars_apply, ← MulAction.injective π hxb]

/-- **The lattice count for a linear map.** Let `x : V → W` send the full lattice `A` into the full
lattice `B`, and let `dim W = dim V + g`. The number of lattices `B₁` of type `i` in `B` that
contain `x A` is the sum over `l ≤ i` of `q ^ ((i - l) (g - l)) [g, l]_q` times the number of
lattices `A₁` in which `A` has type `i - l` and with `x A₁ ⊆ B`. -/
theorem natCard_sublattice_eq_sum_natCard_superlattice (A : Submodule R V) (B : Submodule R W)
    [A.IsFullLattice K] [B.IsFullLattice K] (x : V →ₗ[K] W)
    (hx : A.map (x.restrictScalars R) ≤ B) {g : ℕ} (hg : finrank K W = finrank K V + g) (i : ℕ) :
    Nat.card {B₁ : Submodule R W // B₁ ≤ B ∧ maximalIdeal R • B ≤ B₁ ∧
        A.map (x.restrictScalars R) ≤ B₁ ∧ Module.length R (B ⧸ B₁.comap B.subtype) = i} =
      ∑ l ∈ Finset.range (i + 1),
        Nat.card (ResidueField R) ^ ((i - l) * (g - l)) *
          gaussianBinomial (Nat.card (ResidueField R)) g l *
          Nat.card {A₁ : Submodule R V // A ≤ A₁ ∧ maximalIdeal R • A₁ ≤ A ∧
            A₁.map (x.restrictScalars R) ≤ B ∧
            Module.length R (A₁ ⧸ A.comap A₁.subtype) = (i - l : ℕ)} := by
  have hA := IsLattice.fg K A
  have hB := IsLattice.fg K B
  have := Module.Finite.of_fg hA
  have := Module.Finite.of_fg hB
  have hx' : ∀ a ∈ A, x.restrictScalars R a ∈ B := fun a ha ↦ hx (mem_map_of_mem ha)
  simp only [natCard_superlattice_map_le_eq hA x hx']
  rw [← gaussianBinomial_add_eq_sum]
  set f := (x.restrictScalars R).restrict hx'
  have hr : LinearMap.range (B.subtype ∘ₗ f) = A.map (x.restrictScalars R) := by
    rw [LinearMap.subtype_comp_restrict, LinearMap.range_domRestrict]
  have hn := (f.baseChange (ResidueField R)).finrank_range_add_finrank_ker
  rw [IsFullLattice.finrank_residueField_tensorProduct K A] at hn
  have hc := natCard_range_le_length_quotient_eq hB f i
  have hsub : finrank K V + g -
      finrank (ResidueField R) (LinearMap.range (f.baseChange (ResidueField R))) =
        g + finrank (ResidueField R) (LinearMap.ker (f.baseChange (ResidueField R))) := by
    omega
  rw [hr, IsFullLattice.finrank_residueField_tensorProduct K B, hg, hsub] at hc
  rw [← hc]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun N ↦ ?_)
  rw [Set.mem_Icc]
  tauto

end Lattice

end Submodule
