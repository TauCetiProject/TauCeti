/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.Algebra.Module.Projective.ConstantRank
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.AffineOpen
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.KrullDimension.NonZeroDivisor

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
the one-dimensional Noetherian ring `Γ(X, U)` containing `a`
(`TauCeti.finite_zeroLocus_singleton_of_mem_nonZeroDivisors`).

Consequently `E` and the trivial bundle `𝒪_X^r` are linked by a roof of coherent sheaves: there
are a coherent sheaf `G` and morphisms `E ⟵ G ⟶ 𝒪_X^r` bijective on stalks at all but finitely
many points (`FiniteLocallyFreeSheaf.FixedRank.exists_roof_free`). It is obtained by extending
the trivialisation of `E` over `D` to coherent sheaves on `X`
(`Scheme.Modules.exists_isFinitePresentation_restrictFunctor_map_eq_pair`). Invariants of
coherent sheaves that are unchanged by morphisms with finitely supported kernel and cokernel,
such as `χ(V ⊗ M) - s · χ(M)` for a vector bundle `V` of rank `s`
(`Scheme.Modules.eulerCharBelow_tensor_sub_mul_eq_of_finite`), therefore take the same value on `E`
as on `𝒪_X^r`. This gives the degree of a tensor product of vector bundles on every proper
scheme of dimension at most one over a field
(`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_tensor`).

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
  obtain ⟨U, hU, hfin, -⟩ := Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints hX
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨_, _⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen E.obj.obj).mp
    E.obj.property U hU
  obtain ⟨a, ha, hb⟩ := exists_mem_nonZeroDivisors_basis_of_isLocalizedModule
    Γ(E.obj.obj, U) (r := r) fun p ↦ (E.obj.rankAtStalk_sections hU p).trans (rank_apply E _)
  let D := X.basicOpen a
  have : IsLocalization.Away a Γ(X, D) := hU.isLocalization_basicOpen a
  have := E.obj.obj.isLocalizedModule_basicOpenRestrict hU a
  refine ⟨D, hU.basicOpen a, ?_, hb Γ(X, D) Γ(E.obj.obj, D) (E.obj.obj.basicOpenRestrict a)⟩
  have hdim : ringKrullDim Γ(X, U) ≤ 1 := by
    refine le_trans ?_ hX
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
    -- The underlying space of `Spec Γ(X, U)` is `PrimeSpectrum Γ(X, U)` by definition.
    change topologicalKrullDim (Spec Γ(X, U)) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
    exact topologicalKrullDim_subspace_le X U
  -- A point outside `D` lies outside `U` or is the image of a prime of `Γ(X, U)` containing `a`.
  refine (hfin.union ((finite_zeroLocus_singleton_of_mem_nonZeroDivisors hdim ha).image
    hU.fromSpec)).subset fun x hx ↦ ?_
  by_cases hxU : x ∈ U
  · rw [← SetLike.mem_coe, ← hU.range_fromSpec] at hxU
    obtain ⟨p, rfl⟩ := hxU
    refine Or.inr ⟨p, ?_, rfl⟩
    -- `p` does not lie in the basic open of `a`, which is the preimage of `D`.
    have hp : p ∉ (hU.fromSpec ⁻¹ᵁ X.basicOpen a : Set (Spec Γ(X, U))) := hx
    rw [hU.fromSpec_preimage_basicOpen] at hp
    exact Set.singleton_subset_iff.mpr (not_not.mp ((PrimeSpectrum.mem_basicOpen _ _).not.mp hp))
  · exact Or.inl hxU

/-- **A roof between a vector bundle and the trivial bundle.** On a Noetherian scheme of dimension
at most one, a vector bundle `E` of constant rank `r` and the trivial bundle `𝒪_X^r` receive
morphisms `ψ₁ : G ⟶ E` and `ψ₂ : G ⟶ 𝒪_X^r` from a coherent sheaf `G`, both bijective on stalks
at all but finitely many points. -/
theorem exists_roof_free (hX : topologicalKrullDim X ≤ 1) (E : FixedRank X r) :
    ∃ (G : X.Modules) (_ : G.IsFinitePresentation) (ψ₁ : G ⟶ E.obj.obj)
      (ψ₂ : G ⟶ (free X r).obj.obj),
      {x : X | ¬ Function.Bijective (Scheme.Modules.Hom.stalkₗ ψ₁ x)}.Finite ∧
        {x : X | ¬ Function.Bijective (Scheme.Modules.Hom.stalkₗ ψ₂ x)}.Finite := by
  obtain ⟨D, hD, hfin, ⟨b⟩⟩ := exists_isAffineOpen_finite_compl_basis hX E
  let j := hD.fromSpec
  have : IsOpenImmersion j := hD.isOpenImmersion_fromSpec
  -- On the chart `Spec Γ(X, D) ≅ D`, the frame `b` trivialises the pullback of `E`.
  let e₀ : ((FiniteLocallyFreeSheaf.pullback j).obj E.obj).obj ≅ E.obj.obj.restrict j :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j E.obj) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback j).app E.obj.obj).symm
  let b' := (b.map ((E.obj.obj.fromSpecSectionsEquiv hD).trans
    (moduleSpecΓFunctor.mapIso e₀.symm).toLinearEquiv)).reindex Equiv.ulift.symm
  have hfree : SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin r)) =
      (free X r).obj.obj := by
    rw [free_obj, FiniteLocallyFreeSheaf.free_obj]
  let e₂ : ((FiniteLocallyFreeSheaf.pullback j).obj E.obj).obj ≅ (free X r).obj.obj.restrict j :=
    (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
      (isoFreeOfBasis ((FiniteLocallyFreeSheaf.pullback j).obj E.obj) b') ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj _ _) ≪≫ (Scheme.Modules.restrictFreeIso j _).symm ≪≫
      eqToIso (congrArg (Scheme.Modules.restrict · j) hfree)
  obtain ⟨G, _, ψ₁, ψ₂, e, h₁, h₂⟩ :=
    Scheme.Modules.exists_isFinitePresentation_restrictFunctor_map_eq_pair j e₀.hom e₂.hom
  -- Both morphisms restrict to isomorphisms over `D`, the image of the chart.
  have hD' (x : X) (hxD : x ∈ D) : x ∈ j.opensRange := by rwa [hD.opensRange_fromSpec]
  refine ⟨G, inferInstance, ψ₁, ψ₂, hfin.subset fun x hx hxD ↦ hx ?_,
    hfin.subset fun x hx hxD ↦ hx ?_⟩
  · have : IsIso ((Scheme.Modules.restrictFunctor j).map ψ₁) := by rw [h₁]; infer_instance
    exact Scheme.Modules.Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map j _ (hD' x hxD)
  · have : IsIso ((Scheme.Modules.restrictFunctor j).map ψ₂) := by rw [h₂]; infer_instance
    exact Scheme.Modules.Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map j _ (hD' x hxD)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
