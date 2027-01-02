/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density

/-!
# Dimension of representations attached to split Hecke eigenforms

Let `E` be a CM field, `r` a representation of `U(1_n)(𝔸_f)` over a commutative ring `A`, and `v`
a split Hecke eigenform for a system `P : HeightOneSpectrum (𝓞 E) → A[X]` with `a ↦ a • v`
injective. For any ring homomorphism `ι : A →+* K` into a `T1` topological field `K`, any
finite-dimensional continuous representation `ρ` of a topological monoid `H` on a `K`-vector space
`M` attached to `ι ∘ P` along a map `j : H → G_E` automatically has `Module.finrank K M = n`
(`TauCeti.ContinuousRep.IsAttached.finrank_eq_of_isSplitHeckeEigenform`), without assuming the
module topology on `M`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.finrank_eq_of_isSplitHeckeEigenform`: attachment to the image
  under `ι : A →+* K` of the split Hecke polynomials of a rank-`n` split Hecke eigenform forces
  `Module.finrank K M = n`.
-/

public section

open IsDedekindDomain NumberField Polynomial Representation
open TauCeti.finiteAdelicUnitaryGroup TauCeti.GaloisRep
open scoped Polynomial

namespace TauCeti.ContinuousRep

/-- Attachment to the image under `ι : A →+* K` of the split Hecke polynomials of a rank-`n` split
Hecke eigenform `v` (with `a ↦ a • v` injective) forces the representation space `M` to have
dimension `n` over `K`, for any `T1` topological field `K` (without assuming the module topology
on `M`). -/
theorem IsAttached.finrank_eq_of_isSplitHeckeEigenform
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    {A W : Type*} [CommRing A] [AddCommMonoid W] [Module A W]
    {r : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}
    (hv : Function.Injective (fun a : A ↦ a • v))
    {P : HeightOneSpectrum (𝓞 E) → A[X]} (hP : r.IsSplitHeckeEigenform v P)
    {H K M : Type*} [Monoid H] [TopologicalSpace H] [Field K] [TopologicalSpace K] [T1Space K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
    (ι : A →+* K) {ρ : ContinuousRep H K M} {j : H → Field.absoluteGaloisGroup E}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) :
    Module.finrank K M = n := by
  have : Nontrivial A := ι.domain_nontrivial
  refine hρ.finrank_eq (x := 1) (mostFrobeniiAt_le_mostFrobenii (j 1) ?_)
  filter_upwards [eventually_mostFrobenii hP.eventually] with y hy
  obtain ⟨_, hQ⟩ := hy y.prime_natCard
  have hmon := hQ.monic hv
  exact ⟨hmon.map ι, (hmon.natDegree_map ι).trans (hQ.natDegree_eq hv)⟩

end TauCeti.ContinuousRep
