/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Scheme.DenseAffineCover
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.AffineOpen
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.NoetherianSpace.ClosedPoints
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.KrullDimension.ZeroLocus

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
`X.basicOpen a`. It misses only finitely many points of `U`, which correspond to the primes of
the Noetherian ring `Γ(X, U)` of dimension at most one containing `a`
(`TauCeti.finite_zeroLocus_singleton_of_forall_notMem_minimalPrimes`), so `D` has finite
complement for every non-zero-divisor `a` (`AlgebraicGeometry.IsAffineOpen.finite_compl_basicOpen`).
On an integral such scheme the same argument applies to every coherent sheaf `M`: the finitely
presented module `Γ(M, U)` is free over the fraction field of the domain `Γ(X, U)`, hence free
after inverting one nonzero element, and `M` has a frame over an affine open with finite
complement containing the generic point
(`AlgebraicGeometry.Scheme.Modules.exists_isAffineOpen_finite_compl_basis`).

A quasi-coherent sheaf `M` with a frame of size `m` over an affine open `D`, on any quasi-compact
quasi-separated scheme, is linked to the trivial bundle `𝒪_X^m` by a roof of coherent sheaves: there
are a coherent sheaf `G` and morphisms `M ⟵ G ⟶ 𝒪_X^m` bijective on stalks at every point of `D`
(`AlgebraicGeometry.Scheme.Modules.exists_roof_free_of_basis`). It is obtained by extending the
trivialisation of `M` over `D` to coherent sheaves on `X`
(`Scheme.Modules.exists_isFinitePresentation_restrictFunctor_map_eq_pair`). When `M` is coherent and
`D` has finite complement, invariants of coherent sheaves that are unchanged by morphisms with
finitely supported kernel and cokernel, such as `χ(V ⊗ M) - s · χ(M)` for a vector bundle `V` of
rank `s` (`Scheme.Modules.eulerCharBelow_tensor_sub_mul_eq_of_finite`), therefore take the same
value on `M` as on `𝒪_X^m`. This gives the degree of a tensor product of vector bundles on every
proper scheme of dimension at most one over a field
(`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor`) and, on an integral such scheme, the
Euler characteristic of a coherent sheaf twisted by a vector bundle
(`FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_tensor_eq_finrank_mul_vectorBundleDegree_add`).

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ),
  Lemmas 0AYV and 0AYX.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open scoped TensorProduct

variable {X : Scheme.{u}}

/-- **Inverting a non-zero-divisor removes finitely many points.** On a Noetherian scheme of
dimension at most one, let `U` be an affine open with finite complement and `a` a non-zero-divisor
of `Γ(X, U)`. Then the basic open `X.basicOpen a` also has finite complement: it misses only the
points outside `U` and the finitely many primes of `Γ(X, U)` containing `a`. -/
theorem IsAffineOpen.finite_compl_basicOpen [IsNoetherian X] {U : X.Opens}
    (hU : IsAffineOpen U) (hX : topologicalKrullDim X ≤ 1) (hfin : (U : Set X)ᶜ.Finite)
    {a : Γ(X, U)} (ha : a ∈ nonZeroDivisors Γ(X, U)) :
    ((X.basicOpen a : X.Opens) : Set X)ᶜ.Finite := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hdim : ringKrullDim Γ(X, U) ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
    exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hX
  -- A point outside `X.basicOpen a` lies outside `U` or is the image of a prime containing `a`.
  have hZ := (TauCeti.finite_zeroLocus_singleton_of_forall_notMem_minimalPrimes hdim fun p hp hap ↦
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hap ha).image
    hU.fromSpec
  rw [hU.fromSpec_image_zeroLocus, X.zeroLocus_singleton] at hZ
  exact (hfin.union hZ).subset fun x hx ↦ (em (x ∈ U)).symm.imp id fun hxU ↦ ⟨hx, hxU⟩

namespace Scheme.Modules

/-- **A roof between a quasi-coherent sheaf and a trivial bundle.** On a quasi-compact
quasi-separated scheme, let `M` be a quasi-coherent sheaf whose sections over an affine open `D`
have a basis over `Γ(X, D)` indexed by `Fin m`. Then `M` and the trivial bundle `𝒪_X^m` receive
morphisms `ψ₁ : G ⟶ M` and `ψ₂ : G ⟶ 𝒪_X^m` from a coherent sheaf `G`, both bijective on stalks
at every point of `D`. The basis trivialises `M` on the chart `Spec Γ(X, D) ≅ D`, and this
trivialisation extends to coherent sheaves on `X`
(`Scheme.Modules.exists_isFinitePresentation_restrictFunctor_map_eq_pair`). -/
theorem exists_roof_free_of_basis [CompactSpace X] [QuasiSeparatedSpace X] (M : X.Modules)
    [M.IsQuasicoherent] {D : X.Opens} (hD : IsAffineOpen D) {m : ℕ}
    (b : Module.Basis (Fin m) Γ(X, D) Γ(M, D)) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (ψ₁ : G ⟶ M)
      (ψ₂ : G ⟶ (FixedRank.free X m).obj.obj),
      ∀ x ∈ D, Function.Bijective (Hom.stalkₗ ψ₁ x) ∧ Function.Bijective (Hom.stalkₗ ψ₂ x) := by
  let j := hD.fromSpec
  have : IsOpenImmersion j := hD.isOpenImmersion_fromSpec
  -- On the chart `Spec Γ(X, D) ≅ D`, the basis `b` trivialises the restriction of `M`.
  let b' : Module.Basis (ULift.{u} (Fin m)) Γ(X, D) (moduleSpecΓFunctor.obj (M.restrict j)) :=
    (b.map (M.fromSpecSectionsEquiv hD)).reindex Equiv.ulift.symm
  have hfree : SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m)) =
      (FixedRank.free X m).obj.obj := by
    rw [FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]
  let e : M.restrict j ≅ (FixedRank.free X m).obj.obj.restrict j :=
    (asIso (M.restrict j).fromTildeΓ).symm ≪≫ (tilde.functor _).mapIso b'.repr.toModuleIso ≪≫
      tildeFinsupp _ ≪≫ (restrictFreeIso j _).symm ≪≫
      eqToIso (congrArg (restrict · j) hfree)
  obtain ⟨G, _, ψ₁, ψ₂, _, h₁, h₂⟩ :=
    exists_isFinitePresentation_restrictFunctor_map_eq_pair j e.inv
      (𝟙 ((FixedRank.free X m).obj.obj.restrict j))
  -- Both morphisms restrict to isomorphisms over `D`, the image of the chart.
  refine ⟨G, inferInstance, ψ₁, ψ₂, fun x hx ↦ ?_⟩
  have hx' : x ∈ j.opensRange := by rwa [hD.opensRange_fromSpec]
  have : IsIso ((restrictFunctor j).map ψ₁) := by rw [h₁]; infer_instance
  have : IsIso ((restrictFunctor j).map ψ₂) := by rw [h₂]; infer_instance
  exact ⟨Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map j _ hx',
    Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map j _ hx'⟩

/-- **Coherent sheaves on integral curves are free away from finitely many points.** On a
Noetherian integral scheme of dimension at most one, a coherent sheaf `M` has a frame over some
affine open `D` containing the generic point and with finite complement: the sections `Γ(M, D)`
have a basis over `Γ(X, D)` indexed by some `Fin m`. Over an affine open `U` with finite
complement, the finitely presented module `Γ(M, U)` is free over the fraction field of the domain
`Γ(X, U)`, hence free after inverting one nonzero element `a`
(`TauCeti.exists_mem_nonZeroDivisors_basis_of_isLocalizedModule_of_basis`), and `D` is the basic
open `X.basicOpen a`. -/
theorem exists_isAffineOpen_finite_compl_basis [IsIntegral X] [IsNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) (M : X.Modules) [M.IsFinitePresentation] :
    ∃ (D : X.Opens) (m : ℕ), IsAffineOpen D ∧ genericPoint X ∈ D ∧ (D : Set X)ᶜ.Finite ∧
      Nonempty (Module.Basis (Fin m) Γ(X, D) Γ(M, D)) := by
  -- An affine open containing the generic point has finite complement.
  obtain ⟨U, hU, hηU, hgen⟩ := X.exists_isAffineOpen_mem_and_genericPoints_subset
    NoetherianSpace.finite_irreducibleComponents (genericPoint X)
  have hcl : (U : Set X)ᶜ ⊆ closedPoints X := fun x hx ↦
    TauCeti.isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints hX
      fun hgx ↦ hx (hgen hgx)
  have hfin := U.isOpen.isClosed_compl.finite_of_subset_closedPoints hcl
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have := M.finitePresentation_sections_of_isAffineOpen U hU
  let Q := FractionRing Γ(X, U)
  obtain ⟨a, ha, hb⟩ := TauCeti.exists_mem_nonZeroDivisors_basis_of_isLocalizedModule_of_basis
    Γ(M, U) (Module.finBasis Q (Q ⊗[Γ(X, U)] Γ(M, U)))
  let D := X.basicOpen a
  have : IsLocalization.Away a Γ(X, D) := hU.isLocalization_basicOpen a
  have := M.isLocalizedModule_basicOpenRestrict hU a
  refine ⟨D, _, hU.basicOpen a, ?_, hU.finite_compl_basicOpen hX hfin ha,
    hb Γ(X, D) Γ(M, D) (M.basicOpenRestrict a)⟩
  -- The nonzero function `a` is a unit in the function field.
  rw [X.mem_basicOpen a _ hηU]
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (germ_injective_of_isIntegral X _ hηU)).mpr
    (nonZeroDivisors.ne_zero ha))

end Scheme.Modules

end AlgebraicGeometry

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
  obtain ⟨U, hU, hfin, -⟩ := Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints hX
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨_, _⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen E.obj.obj).mp
    E.obj.property U hU
  obtain ⟨a, ha, hb⟩ := exists_mem_nonZeroDivisors_basis_of_isLocalizedModule
    Γ(E.obj.obj, U) (r := r) fun p ↦ (E.obj.rankAtStalk_sections hU p).trans (rank_apply E _)
  let D := X.basicOpen a
  have : IsLocalization.Away a Γ(X, D) := hU.isLocalization_basicOpen a
  have := E.obj.obj.isLocalizedModule_basicOpenRestrict hU a
  exact ⟨D, hU.basicOpen a, hU.finite_compl_basicOpen hX hfin ha,
    hb Γ(X, D) Γ(E.obj.obj, D) (E.obj.obj.basicOpenRestrict a)⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
