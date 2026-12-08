/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Homology
public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.TopColumn

/-!
# The component at a generator of top index under a continuation map through a bimodule

Let `ν` be a continuation cocycle through a DG `(𝒜, ℬ)`-bimodule `N`
(`TauCeti.BimoduleContinuationCocycle`) from a twisting cocycle `mP` over `𝒜` to a twisting
cocycle `mQ` over `ℬ`, whose generators all have index at most `q + 1`. For a DG right module `ℳ`
over `𝒜`, its continuation map goes from the twisted complex `ℳ ⊗ ⟨P⟩` to the twisted complex
`(ℳ ⊗_𝒜 N) ⊗ ⟨Q⟩`, so the coefficients change. This file computes the component at a generator of
top index (`TauCeti.TwistingCocycle.topComponentCohomology`) of the image of a class.

Suppose that `ν` has no entries strictly increasing the index, as every continuation cocycle
through a bimodule concentrated in cohomological degrees `≤ 0` does
(`TauCeti.BimoduleContinuationCocycle.ν_eq_zero_of_lt_of_nonpos`). Then the entries of `ν` between
generators of equal index are cycles of `N`
(`TauCeti.BimoduleContinuationCocycle.differential_ν_eq_zero_of_eq`), so that tensoring with such
an entry, `m ↦ m ⊗ ν x y`, induces a map `H(ℳ) → H(ℳ ⊗_𝒜 N)` on cohomology, read on the homology
of the differentials (`TauCeti.DGRightModuleCat.mk_flip_comp_differential`,
`LinearMap.homologyMap`). The component at a generator `y` of top index of the image of a class is
the sum, over the generators `x` of top index, of its component at `x` tensored with `ν x y`
(`cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom`, in the namespace
`TauCeti.BimoduleContinuationCocycle`): the entries from generators of lower index raise the index
and vanish. When a single generator `x` has a nonzero entry into `y`, the component at `y` is the
component at `x` tensored with `ν x y`
(`cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne`, in
the namespace `TauCeti.BimoduleContinuationCocycle`). For the chain bimodule of Moore paths and the
point chain `[δ]` of a Moore path `δ`, the map induced by `m ↦ m ⊗ [δ]` is the change of basepoint
isomorphism `TauCeti.tensorPathChainPointCohomologyEquiv`.

## Main results

* `TauCeti.DGRightModuleCat.mk_flip_comp_differential`: tensoring with a cycle commutes with the
  differentials.
* `TauCeti.BimoduleContinuationCocycle.differential_ν_eq_zero_of_eq`: the entries of a
  continuation cocycle through `N` between generators of equal index are cycles.

In the namespace `TauCeti.BimoduleContinuationCocycle`:

* `cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom`: under a
  continuation map through `N`, the components at the generators of top index transform by
  tensoring with the entries between them.
* `cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne`: the
  component at `y` when a single generator has a nonzero entry into `y`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Propositions 2.5 and 2.6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (continuation maps).
-/

public section

open CategoryTheory HomologicalComplex MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}

/-! ### Tensoring with a cycle -/

section Tmul

variable {M : DGRightModuleCat.{uR, uA, uM} hA} {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}

/-- **Tensoring with a cycle commutes with the differentials**: for a cycle `n` of `N`, the map
`m ↦ m ⊗ n` from `ℳ` to `ℳ ⊗_𝒜 N` commutes with the differentials, the Koszul term
`± m ⊗ d n` vanishing. -/
theorem DGRightModuleCat.mk_flip_comp_differential {n : N} (hn : N.differential n = 0) :
    (BalancedTensorProduct.mk R A).flip n ∘ₗ M.differential =
      (tensorBimoduleObj M N).differential ∘ₗ (BalancedTensorProduct.mk R A).flip n := by
  refine LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
    mk_apply, mk_apply, BalancedTensorProduct.differential_tmul, hn, tmul_zero, add_zero]

end Tmul

/-! ### The component at a generator of top index -/

namespace BimoduleContinuationCocycle

variable {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB} {ν : BimoduleContinuationCocycle mP mQ N}

/-- **The entries of a continuation cocycle through `N` between generators of equal index are
cycles**, when `ν` has no entries strictly increasing the index: in the continuation equation, an
entry `mP x z` is nonzero only for `ind z < ind x`, where `ν z y` vanishes, and an entry `mQ z y`
only for `indQ z > indQ y`, where `ν x z` vanishes. -/
theorem differential_ν_eq_zero_of_eq (ν : BimoduleContinuationCocycle mP mQ N)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) {x : P} {y : Q} (hxy : ind x = indQ y) :
    N.differential (ν.ν x y) = 0 := by
  rw [ν.continuation]
  have h₁ : ∑ z, mP.m x z • ν.ν z y = 0 := Finset.sum_eq_zero fun z _ ↦ by
    rcases lt_or_ge (ind z) (ind x) with hz | hz
    · rw [hν z y (hz.trans_eq hxy), smul_zero]
    · rw [mP.one_sided x z hz, zero_smul]
  have h₂ : ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ.m z y) • ν.ν x z) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by
      rcases le_or_gt (indQ z) (indQ y) with hz | hz
      · rw [mQ.one_sided z y hz, op_zero, zero_smul, smul_zero]
      · rw [hν x z (hxy.trans_lt hz), smul_zero, smul_zero]
  rw [h₁, h₂, add_zero]

variable {q : ℤ} (hq : ∀ x, ind x ≤ q + 1)
  (hqQ : ∀ y, indQ y ≤ q + 1) (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0)
  (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

include hq hν in
/-- **The component at a generator of top index under a continuation map through `N`.** Let `ν`
be a continuation cocycle through `N` with no entries strictly increasing the index, between
twisting cocycles whose generators have index at most `q + 1`. Then the component at a generator
`y` of top index of the image of a class under the continuation map, in `H(ℳ ⊗_𝒜 N)`, is the sum,
over the generators `x` of top index, of its component at `x` tensored with the cycle `ν x y`.
Both sides are read in the homology of the differentials
(`TauCeti.IsDGRightModule.cohomologyEquivHomology`), since `m ↦ m ⊗ ν x y` is only linear over
the ground ring. -/
theorem cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom
    (y : {y // indQ y = q + 1}) {k : ℤ}
    (α : (mP.twistedCochainComplex M.differential M.isDGRightModule).homology k) :
    (tensorBimoduleObj M N).isDGRightModule.cohomologyEquivHomology
        (mQ.topComponentCohomology (tensorBimoduleObj M N).differential
          (tensorBimoduleObj M N).isDGRightModule hqQ y k
          ((homologyMap (ν.continuationHom M) k).hom α)) =
      ∑ x : {x // ind x = q + 1},
        LinearMap.homologyMap ((BalancedTensorProduct.mk R A).flip (ν.ν x y))
          M.isDGRightModule.comp_self_eq_zero
          (tensorBimoduleObj M N).isDGRightModule.comp_self_eq_zero
          (mk_flip_comp_differential
            (ν.differential_ν_eq_zero_of_eq hν (x.property.trans y.property.symm)))
          (M.isDGRightModule.cohomologyEquivHomology
            (mP.topComponentCohomology M.differential M.isDGRightModule hq x k α)) := by
  obtain ⟨g, hg, rfl⟩ := (mP.twistedCochainComplex M.differential
    M.isDGRightModule).exists_homologyπ_moduleCatCyclesMk_eq (k + 1) (by simp) α
  rw [homologyMap_homologyπ_moduleCatCyclesMk, TwistingCocycle.topComponentCohomology_homologyπ,
    IsDGRightModule.cohomologyEquivHomology_mk]
  simp only [TwistingCocycle.topComponentCohomology_homologyπ,
    IsDGRightModule.cohomologyEquivHomology_mk, LinearMap.homologyMap_mk]
  simp only [← Submodule.mkQ_apply, ← map_sum]
  congr 1
  refine Subtype.ext ?_
  rw [Submodule.coe_sum]
  simp only [LinearMap.flip_apply, mk_apply]
  rw [congrFun (continuationHom_f_apply M ν k g) y, bimoduleContinuationMap_apply]
  -- Only the generators of top index contribute: below it, `ν x y` raises the index.
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x ↦ ind x = q + 1), add_eq_left]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [hν x.val y.val ((lt_of_le_of_ne (hq x.val) x.property).trans_eq y.property.symm),
    tmul_zero]

include hq hν in
/-- **The component at a generator of top index under a continuation map through `N`, from a
single generator.** If `x` is the only generator of top index of `mP` with a nonzero entry
`ν x y`, the component at `y` of the image of a class under the continuation map is its component
at `x` tensored with the cycle `ν x y`, read in the homology of the differentials. -/
theorem cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom_of_forall_ne
    (x : {x // ind x = q + 1}) (y : {y // indQ y = q + 1})
    (hx : ∀ x' : {x // ind x = q + 1}, x' ≠ x → ν.ν x' y = 0) {k : ℤ}
    (α : (mP.twistedCochainComplex M.differential M.isDGRightModule).homology k) :
    (tensorBimoduleObj M N).isDGRightModule.cohomologyEquivHomology
        (mQ.topComponentCohomology (tensorBimoduleObj M N).differential
          (tensorBimoduleObj M N).isDGRightModule hqQ y k
          ((homologyMap (ν.continuationHom M) k).hom α)) =
      LinearMap.homologyMap ((BalancedTensorProduct.mk R A).flip (ν.ν x y))
        M.isDGRightModule.comp_self_eq_zero
        (tensorBimoduleObj M N).isDGRightModule.comp_self_eq_zero
        (mk_flip_comp_differential
          (ν.differential_ν_eq_zero_of_eq hν (x.property.trans y.property.symm)))
        (M.isDGRightModule.cohomologyEquivHomology
          (mP.topComponentCohomology M.differential M.isDGRightModule hq x k α)) := by
  rw [cohomologyEquivHomology_topComponentCohomology_homologyMap_continuationHom hq hqQ hν,
    Finset.sum_eq_single x _ (by simp)]
  intro x' _ hne
  -- Tensoring with the zero entry induces zero.
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (M.isDGRightModule.cohomologyEquivHomology
      (mP.topComponentCohomology M.differential M.isDGRightModule hq x' k α))
  rw [← hz, LinearMap.homologyMap_mk, ← Submodule.Quotient.mk_zero]
  congr 1
  refine Subtype.ext ?_
  simp [hx x' hne]

end BimoduleContinuationCocycle

end TauCeti
