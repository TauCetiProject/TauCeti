/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.LatticeTopology
public import TauCeti.RepresentationTheory.Continuous.IntegralModel.Basic
import TauCeti.Algebra.Module.LocalizedModule.Kernel

/-!
# The integral model of a rationalization

Let `ρ` be a jointly continuous representation of a compact monoid `G` on a finite module `M` over
a commutative ring `R`, and let `K` be a localization of `R` at a submonoid `S`. The motivating
case is `R = ℤ_ℓ`, `S` the powers of `ℓ` and `K = ℚ_ℓ`, with `M` a finitely generated `ℓ`-adic
cohomology group. The representation extends to the rationalization `K ⊗[R] M`, with the lattice
topology `TauCeti.latticeTopology`, by `TauCeti.ContinuousRep.latticeBaseChange`. This file shows
that the image of `M` is an integral model of the extended representation, and that with its
restricted action it is the quotient of `M` by its `S`-torsion `M[S^∞]`.

The image of `M` is a full `R`-lattice in `K ⊗[R] M` (`IsLocalizedModule.isFullLattice_range`),
stable under the action because the extended operators are the base changes of the original ones.
The map `M ⧸ M[S^∞] → K ⊗[R] M` is injective onto this lattice, since the kernel of the
localization map is the `S`-torsion (`IsLocalizedModule.ker_eq_torsion'`), equivariant and
continuous. If `M` is compact and `K ⊗[R] M` is Hausdorff, it is a homeomorphism onto the lattice,
as a continuous bijection from a compact space to a Hausdorff space.

For a finitely generated `ℤ_ℓ`-module `M` with its `ℓ`-adic topology, `M` is compact
(`Module.Finite.compactSpace`), and the lattice topology on `ℚ_ℓ ⊗[ℤ_ℓ] M` is Hausdorff
(`TauCeti.t2Space_latticeTopology`) and is the module topology of this finite-dimensional
`ℚ_ℓ`-vector space (`TauCeti.isModuleTopology_latticeTopology`). So the rational representation
is a continuous representation on a finite-dimensional vector space with its module topology; it
has the integral model given by the image of `M`, which is free over `ℤ_ℓ`
(`Submodule.IsLattice.free`), and the restricted action on it is the action on
`M ⧸ M_tors`.

Compactness cannot be dropped from the second statement. For `M = ℤ_ℓ` with the discrete
topology, every nonzero `ℤ_ℓ`-submodule of `ℚ_ℓ` is an open lattice, so the lattice topology on
`ℚ_ℓ` is the `ℓ`-adic one, Hausdorff, and the image `ℤ_ℓ` of `M` is not discrete, while
`M[ℓ^∞] = 0`.

## Main definitions

* `TauCeti.ContinuousRep.latticeBaseChangeIntegralModel`: the image of `M`, an integral model of
  `TauCeti.ContinuousRep.latticeBaseChange`.
* `TauCeti.ContinuousRep.latticeBaseChangeIntegralModelIso`: for compact `M` and Hausdorff
  `K ⊗[R] M`, the isomorphism of continuous representations from `M ⧸ M[S^∞]` to this integral
  model; `TauCeti.ContinuousRep.coe_latticeBaseChangeIntegralModelIso_mk` and
  `TauCeti.ContinuousRep.latticeBaseChangeIntegralModelIso_symm_one_tmul` compute it and its
  inverse.
-/

public section

open TensorProduct

namespace TauCeti.ContinuousRep

variable {G R M : Type*} [Monoid G] [TopologicalSpace G] [CompactSpace G] [CommRing R]
  (S : Submonoid R) [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [Module.Finite R M] (K : Type*) [CommRing K] [Algebra R K] [IsLocalization S K]

/-- **The integral model of a rationalization.** For a jointly continuous representation `ρ` of a
compact monoid on a finite `R`-module `M` and a localization `K` of `R` at `S`, the image of `M`
in `K ⊗[R] M` is an integral model over `R` of the extended representation
`TauCeti.ContinuousRep.latticeBaseChange S K ρ`: a full `R`-lattice stable under the action. -/
noncomputable def latticeBaseChangeIntegralModel (ρ : ContinuousRep G R M) :
    letI := latticeTopology S (TensorProduct.mk R K M 1)
    GaloisLattice.IntegralModel R (latticeBaseChange S K ρ) :=
  letI := latticeTopology S (TensorProduct.mk R K M 1)
  { lattice := LinearMap.range (TensorProduct.mk R K M 1)
    isFullLattice := IsLocalizedModule.isFullLattice_range S _
    stable g _ := by
      rintro ⟨m, rfl⟩
      exact ⟨ρ g m, by simp⟩ }

/-- The lattice of `latticeBaseChangeIntegralModel` is the image of `M`. -/
@[simp]
theorem lattice_latticeBaseChangeIntegralModel (ρ : ContinuousRep G R M) :
    letI := latticeTopology S (TensorProduct.mk R K M 1)
    (latticeBaseChangeIntegralModel S K ρ).lattice = LinearMap.range (TensorProduct.mk R K M 1) :=
  (rfl)

variable {S K}

/-- **The integral model of a rationalization is the torsion-free quotient.** For a jointly
continuous representation `ρ` of a compact monoid on a compact finite `R`-module `M`, a
localization `K` of `R` at `S`, and `K ⊗[R] M` Hausdorff for the lattice topology, the map
`m ↦ 1 ⊗ m` induces an isomorphism of continuous representations from the quotient of `M` by
its `S`-torsion onto the integral model `latticeBaseChangeIntegralModel S K ρ`, with its
restricted action. -/
noncomputable def latticeBaseChangeIntegralModelIso [CompactSpace M] (ρ : ContinuousRep G R M)
    (hV : @T2Space (K ⊗[R] M) (latticeTopology S (TensorProduct.mk R K M 1))) :
    letI := latticeTopology S (TensorProduct.mk R K M 1)
    Iso (ρ.quotient (Submodule.torsion' R M S) fun g _ hx ↦ (ρ g).le_comap_torsion' S hx)
      (latticeBaseChangeIntegralModel S K ρ).toContinuousRep :=
  letI := latticeTopology S (TensorProduct.mk R K M 1)
  -- the kernel of `m ↦ 1 ⊗ m` is the `S`-torsion
  let e : (M ⧸ Submodule.torsion' R M S) ≃ₗ[R] (latticeBaseChangeIntegralModel S K ρ).lattice :=
    (Submodule.quotEquivOfEq _ _ (IsLocalizedModule.ker_eq_torsion' S _).symm).trans
      (LinearMap.quotKerEquivRange _)
  -- `rfl` rather than `LinearMap.quotKerEquivRange_apply_mk`: the codomain of `e` is the
  -- lattice of the integral model, which is the range only up to unfolding its definition
  have hmk (m : M) : (e (Submodule.Quotient.mk m) : K ⊗[R] M) = 1 ⊗ₜ m := rfl
  have he : Continuous e :=
    (Submodule.isOpenQuotientMap_mkQ _).isQuotientMap.continuous_iff.2
      ((continuous_latticeTopology S (TensorProduct.mk R K M 1)).subtype_mk _)
  -- a continuous bijection from a compact space to a Hausdorff space is a homeomorphism
  have : CompactSpace (M ⧸ Submodule.torsion' R M S) :=
    (Submodule.mkQ_surjective _).compactSpace (Submodule.continuous_mkQ _)
  { toRepresentationEquiv := .mk e fun g ↦ by
      ext x
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
      simp [hmk]
    continuous_toFun := he
    continuous_invFun := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

/-- `latticeBaseChangeIntegralModelIso` sends the class of `m` to `1 ⊗ m`. -/
@[simp]
theorem coe_latticeBaseChangeIntegralModelIso_mk [CompactSpace M] (ρ : ContinuousRep G R M)
    (hV : @T2Space (K ⊗[R] M) (latticeTopology S (TensorProduct.mk R K M 1))) (m : M) :
    letI := latticeTopology S (TensorProduct.mk R K M 1)
    (latticeBaseChangeIntegralModelIso ρ hV (Submodule.Quotient.mk m) : K ⊗[R] M) = 1 ⊗ₜ m :=
  (rfl)

/-- The inverse of `latticeBaseChangeIntegralModelIso` sends `1 ⊗ m` to the class of `m`. -/
@[simp]
theorem latticeBaseChangeIntegralModelIso_symm_one_tmul [CompactSpace M] (ρ : ContinuousRep G R M)
    (hV : @T2Space (K ⊗[R] M) (latticeTopology S (TensorProduct.mk R K M 1))) (m : M) :
    letI := latticeTopology S (TensorProduct.mk R K M 1)
    (latticeBaseChangeIntegralModelIso ρ hV).symm
        ⟨1 ⊗ₜ m, lattice_latticeBaseChangeIntegralModel S K ρ ▸ LinearMap.mem_range_self _ m⟩ =
      Submodule.Quotient.mk m := by
  let _ := latticeTopology S (TensorProduct.mk R K M 1)
  rw [← Iso.symm_apply_apply (latticeBaseChangeIntegralModelIso ρ hV) (Submodule.Quotient.mk m)]
  exact congrArg _ (Subtype.ext (coe_latticeBaseChangeIntegralModelIso_mk ρ hV m).symm)

end TauCeti.ContinuousRep
