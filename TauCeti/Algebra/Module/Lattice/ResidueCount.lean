/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.RingTheory.LocalRing.CovBy
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Vandermonde

/-!
# Counting lattices of a given type compatible with a linear map

Let `R` be a discrete valuation ring with maximal ideal `𝔪`, fraction field `K` and residue field
`κ` with `q` elements. Let `A` and `B` be full lattices in the `K`-vector spaces `V` and `W`, and
let `x : V → W` be a `K`-linear map with `x A ⊆ B`.

* A lattice `B₁ ⊆ B` has *type* `i` in `B` when `𝔪 B ⊆ B₁` and `B ⧸ B₁` has length `i`.
* A lattice `A₁ ⊇ A` has *type* `i` over `A` when `𝔪 A₁ ⊆ A` and `A₁ ⧸ A` has length `i`.

The lattices between `𝔪 B` and `B` are the subspaces of `κ ⊗ B`, and the type is the codimension.
Those that contain `x A` are the subspaces that contain the range of the reduction of `x`. In the
same way the lattices `A₁ ⊇ A` with `𝔪 A₁ ⊆ A` and `x A₁ ⊆ B` are the subspaces of the kernel of
the reduction, and the type is the dimension. Both numbers are Gaussian binomial coefficients, and
the `q`-Vandermonde identity gives, for `dim W = dim V + g`,

```text
#{B₁ ⊆ B of type i in B : x A ⊆ B₁} =
  ∑ l ≤ i, q ^ ((i - l) (g - l)) [g, l]_q #{A₁ ⊇ A of type i - l over A : x A₁ ⊆ B}.
```

This is the lattice count behind the relation between the Hecke operators of two general linear
groups and the kernel of a theta lift.

## Main results

* `Submodule.natCard_range_le_length_quotient_eq`: over a local ring, the number of submodules of
  type `i` in `L` that contain the image of a linear map.
* `Submodule.natCard_forall_mem_length_quotient_eq`: over a local ring, the number of submodules
  `N` between `𝔪 L` and `L` with `N ⧸ 𝔪 L` of length `i` that a linear map sends into `𝔪 Q`.
* `Submodule.natCard_superlattice_map_le_eq`: over a discrete valuation ring, the number of
  submodules `A₁ ⊇ A` of type `i` over `A` with `x A₁ ⊆ B`.
* `Submodule.natCard_sublattice_eq_sum_natCard_superlattice`: the identity displayed above.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter II, for counts of
  submodules over a discrete valuation ring.
* Levent Alpöge, [`Formalism.MainNotions.FormalGroupSystem.Pf.countLoc`](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SmulPsiGUp.lean#L276),
  an earlier formal proof of the identity for lattices in `Kᴺ` and `Kᴺ⁺ᵍ`, over a discrete
  valuation ring in which a prime number is a uniformizer. The proof here has the same outline:
  reduction to subspaces of the residue spaces, then the `q`-Vandermonde identity.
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

/-- Let `L` be a module over a local ring with residue field `κ` of `q` elements, and let `κ ⊗ L` be
finite-dimensional. The submodules `N` between `𝔪 L` and `L` with `L ⧸ N` of length `i` that
contain the image of a linear map `f` to `L` are counted by
`[dim (κ ⊗ L) - r, i]_q`, where `r` is the rank of the reduction of `f`. -/
theorem natCard_range_le_length_quotient_eq {L : Submodule R V}
    [FiniteDimensional (ResidueField R) (ResidueField R ⊗[R] L)] (f : M →ₗ[R] L) (i : ℕ) :
    Nat.card {N : Submodule R V // N ∈ Set.Icc (maximalIdeal R • L) L ∧
        LinearMap.range (L.subtype ∘ₗ f) ≤ N ∧
        Module.length R (L ⧸ N.comap L.subtype) = i} =
      gaussianBinomial (Nat.card (ResidueField R))
        (finrank (ResidueField R) (ResidueField R ⊗[R] L) -
          finrank (ResidueField R) (LinearMap.range (f.baseChange (ResidueField R)))) i := by
  rw [← card_submodule_le_finrank_quotient_eq_gaussianBinomial]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((iccOrderIsoResidueSubmodule L).toEquiv.subtypeEquiv fun N ↦ ?_))
  rw [length_quotient_eq_length_residue_quotient N, Module.length_eq_finrank, Nat.cast_inj]
  exact and_congr_left fun _ ↦ (range_baseChange_le_iccOrderIsoResidueSubmodule_iff f N).symm

/-- Let `L` be a module over a local ring with residue field `κ` of `q` elements, and let `κ ⊗ L` be
finite-dimensional. The submodules `N` between `𝔪 L` and `L` with `N ⧸ 𝔪 L` of length `i` that a
linear map `f : L → Q` sends into `𝔪 Q` are counted by `[d, i]_q`, where `d` is the dimension of the
kernel of the reduction of `f`. -/
theorem natCard_forall_mem_length_quotient_eq {L : Submodule R V}
    [FiniteDimensional (ResidueField R) (ResidueField R ⊗[R] L)]
    {P : Type*} [AddCommGroup P] [Module R P] {Q : Submodule R P} (f : L →ₗ[R] Q) (i : ℕ) :
    Nat.card {N : Submodule R V // N ∈ Set.Icc (maximalIdeal R • L) L ∧
        (∀ x : L, (x : V) ∈ N → (f x : P) ∈ maximalIdeal R • Q) ∧
        Module.length R (N ⧸ (maximalIdeal R • L).comap N.subtype) = i} =
      gaussianBinomial (Nat.card (ResidueField R))
        (finrank (ResidueField R) (LinearMap.ker (f.baseChange (ResidueField R)))) i := by
  have h₀ := card_submodule_Icc_finrank_eq_gaussianBinomial
    (bot_le : ⊥ ≤ LinearMap.ker (f.baseChange (ResidueField R))) (k := i) (by simp)
  rw [finrank_bot, Nat.sub_zero, Nat.sub_zero] at h₀
  rw [← h₀]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((iccOrderIsoResidueSubmodule L).toEquiv.subtypeEquiv fun N ↦ ?_))
  rw [length_quotient_maximalIdeal_smul_eq_length_residue N, Module.length_eq_finrank,
    Nat.cast_inj]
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
  [Algebra R K] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V] [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
  [Finite (ResidueField R)]

/-- Let `R` be a discrete valuation ring with residue field `κ` of `q` elements, let `K` be a field
that is a faithful `R`-algebra, and let `κ ⊗ A` be finite-dimensional. The submodules `A₁ ⊇ A` with
`𝔪 A₁ ⊆ A`, `A₁ ⧸ A` of length `i` and `x A₁ ⊆ B` are counted by `[d, i]_q`, where `d` is the
dimension of the kernel of the reduction of `x : A → B`. -/
theorem natCard_superlattice_map_le_eq [FaithfulSMul R K] {A : Submodule R V}
    [FiniteDimensional (ResidueField R) (ResidueField R ⊗[R] A)] {B : Submodule R W}
    (x : V →ₗ[K] W) (hx : ∀ a ∈ A, x.restrictScalars R a ∈ B) (i : ℕ) :
    Nat.card {A₁ : Submodule R V // A ≤ A₁ ∧ maximalIdeal R • A₁ ≤ A ∧
        A₁.map (x.restrictScalars R) ≤ B ∧ Module.length R (A₁ ⧸ A.comap A₁.subtype) = i} =
      gaussianBinomial (Nat.card (ResidueField R)) (finrank (ResidueField R)
        (LinearMap.ker (((x.restrictScalars R).restrict hx).baseChange (ResidueField R)))) i := by
  obtain ⟨ϖ, π, hϖ, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  rw [← natCard_forall_mem_length_quotient_eq]
  refine Nat.card_congr ((MulAction.toPerm π).subtypeEquiv fun A₁ ↦ ?_)
  have hlen : Module.length R (↥(π • A₁) ⧸ (π • A).comap (π • A₁).subtype) =
      Module.length R (A₁ ⧸ A.comap A₁.subtype) := by
    rw [Units.smul_def, Units.smul_def, pointwise_smul_def, pointwise_smul_def]
    exact length_quotient_comap_subtype_map (smul_right_injective V π.ne_zero) A₁ A
  have hle (S T : Submodule R V) : π • S ≤ π • T ↔ S ≤ T := pointwise_smul_le_pointwise_smul_iff
  rw [MulAction.toPerm_apply, h𝔪, h𝔪, maximalIdeal_smul_eq_units_smul hϖ hπ B, hlen]
  rw [Set.mem_Icc, hle, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun h ↦ and_congr_left fun _ ↦ ?_
  rw [map_le_iff_le_comap, ← hle, ← comap_restrictScalars_units_smul,
    ← submoduleOf_le_submoduleOf_iff h]
  simp [IsMemLE.le_iff_mem_imp_mem, mem_submoduleOf]

/-- **The lattice count for a linear map.** Let `x : V → W` send the full lattice `A` into the full
lattice `B`, and let `dim W = dim V + g`. The number of lattices `B₁ ⊆ B` of type `i` in
`B` (`𝔪 B ⊆ B₁` and `B ⧸ B₁` has length `i`) that contain `x A` is the sum over `l ≤ i` of
`q ^ ((i - l) (g - l)) [g, l]_q` times the number of lattices `A₁ ⊇ A` of type `i - l` over `A`
(`𝔪 A₁ ⊆ A` and `A₁ ⧸ A` has length `i - l`) with `x A₁ ⊆ B`. -/
theorem natCard_sublattice_eq_sum_natCard_superlattice [IsFractionRing R K]
    (A : Submodule R V) (B : Submodule R W) [A.IsFullLattice K] [B.IsFullLattice K] (x : V →ₗ[K] W)
    (hx : A.map (x.restrictScalars R) ≤ B) {g : ℕ} (hg : finrank K W = finrank K V + g) (i : ℕ) :
    Nat.card {B₁ : Submodule R W // B₁ ≤ B ∧ maximalIdeal R • B ≤ B₁ ∧
        A.map (x.restrictScalars R) ≤ B₁ ∧ Module.length R (B ⧸ B₁.comap B.subtype) = i} =
      ∑ l ∈ Finset.range (i + 1),
        Nat.card (ResidueField R) ^ ((i - l) * (g - l)) *
          gaussianBinomial (Nat.card (ResidueField R)) g l *
          Nat.card {A₁ : Submodule R V // A ≤ A₁ ∧ maximalIdeal R • A₁ ≤ A ∧
            A₁.map (x.restrictScalars R) ≤ B ∧
            Module.length R (A₁ ⧸ A.comap A₁.subtype) = (i - l : ℕ)} := by
  have := IsLattice.finite K A
  have := IsLattice.finite K B
  have hx' : ∀ a ∈ A, x.restrictScalars R a ∈ B := fun a ha ↦ hx (mem_map_of_mem ha)
  simp only [natCard_superlattice_map_le_eq x hx']
  rw [← gaussianBinomial_add_eq_sum]
  set f := (x.restrictScalars R).restrict hx'
  have hr : LinearMap.range (B.subtype ∘ₗ f) = A.map (x.restrictScalars R) := by
    rw [LinearMap.subtype_comp_restrict, LinearMap.range_domRestrict]
  have hn := (f.baseChange (ResidueField R)).finrank_range_add_finrank_ker
  rw [IsFullLattice.finrank_residueField_tensorProduct K A] at hn
  have hc := natCard_range_le_length_quotient_eq f i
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
