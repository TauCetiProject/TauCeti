/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Projective
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.AffineOpen
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Vector bundles on Noetherian schemes of dimension at most one

Let `X` be a Noetherian scheme of dimension at most one, for instance a proper scheme of dimension
at most one over a field, possibly reducible or nonreduced, and `E` a vector bundle of constant
rank `r` on `X`. Then `E` is trivial away from finitely many points: some affine open `D` with
finite complement carries a frame of `E`, a basis of `Γ(E, D)` over `Γ(X, D)` indexed by `Fin r`
(`FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_finite_compl_basis`). Take an affine open
`U` with finite complement (`Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints`); the
module `Γ(E, U)` is finitely generated projective of constant rank `r`, so it is free after
inverting a non-zero-divisor `a` of `Γ(X, U)`
(`TauCeti.exists_mem_nonZeroDivisors_basis_of_isLocalizedModule`), and `D` is the basic open
`X.basicOpen a`. It misses only finitely many points of `U`
(`AlgebraicGeometry.IsAffineOpen.finite_compl_basicOpen`).

Consequently `E` and the trivial bundle `𝒪_X^r` are linked by a roof of coherent sheaves
`E ⟵ G ⟶ 𝒪_X^r` bijective on stalks at all but finitely many points
(`Scheme.Modules.exists_roof_free_of_basis`). Invariants of coherent sheaves that are unchanged by
morphisms with finitely supported kernel and cokernel therefore take the same value on `E` as on
`𝒪_X^r`, which gives the degree of a tensor product of vector bundles on every proper scheme of
dimension at most one over a field (`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor`).

When `X` is moreover integral and normal, its affine coordinate rings are Dedekind domains
(`IsNormalScheme.isDedekindDomain_of_isAffineOpen`), so every torsion-free coherent sheaf on `X` is
a vector bundle (`Scheme.Modules.isFiniteLocallyFree_of_isTorsionFree`).

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ),
  Lemma 0AYX.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {r : ℕ} [IsNoetherian X]

/-- **Vector bundles on curves are trivial away from finitely many points.** On a Noetherian
scheme of dimension at most one, a vector bundle `E` of constant rank `r` has a frame over some
affine open `D` with finite complement: the sections `Γ(E, D)` have a basis over `Γ(X, D)` indexed
by `Fin r`. -/
theorem exists_isAffineOpen_finite_compl_basis (hX : topologicalKrullDim X ≤ 1)
    (E : FixedRank X r) :
    ∃ D : X.Opens, IsAffineOpen D ∧ (D : Set X)ᶜ.Finite ∧
      Nonempty (Module.Basis (Fin r) Γ(X, D) Γ(E.obj.obj, D)) := by
  obtain ⟨U, hU, -, hfin, -⟩ := Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints hX
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨_, _⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen E.obj.obj).mp
    E.obj.property U hU
  obtain ⟨a, ha, hb⟩ := exists_mem_nonZeroDivisors_basis_of_isLocalizedModule
    Γ(E.obj.obj, U) (r := r) fun p ↦ (E.obj.rankAtStalk_sections hU p).trans (rank_apply E _)
  let D := X.basicOpen a
  have : IsLocalization.Away a Γ(X, D) := hU.isLocalization_basicOpen a
  have := E.obj.obj.isLocalizedModule_basicOpenRestrict hU a
  exact ⟨D, hU.basicOpen a, hU.finite_compl_basicOpen hX hfin
    fun _ hp h ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h hp ha,
    hb Γ(X, D) Γ(E.obj.obj, D) (E.obj.obj.basicOpenRestrict a)⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

/-- **Torsion-free coherent sheaves on a normal curve are vector bundles.** On an integral, locally
Noetherian, normal scheme of dimension at most one, a quasi-coherent sheaf whose sections over every
affine open form a finite torsion-free module is finite locally free. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_isTorsionFree
    (hX : topologicalKrullDim X ≤ 1) (M : X.Modules) [M.IsQuasicoherent]
    (hfin : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (htf : ∀ U : X.affineOpens, Module.IsTorsionFree Γ(X, U) Γ(M, U)) :
    Scheme.Modules.isFiniteLocallyFree X M := by
  refine M.isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U hU ↦ ⟨hfin ⟨U, hU⟩, ?_⟩
  have := hfin ⟨U, hU⟩
  have := htf ⟨U, hU⟩
  rcases isEmpty_or_nonempty U with hE | hE
  · infer_instance
  have := IsNormalScheme.isDedekindDomain_of_isAffineOpen hX hU
  exact TauCeti.projective_of_isPruferDomain

end TauCeti.AlgebraicGeometry
