/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Cover
import TauCeti.Algebra.Lie.Chevalley.Existence
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.AdmissibleLattice
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Hom
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.ChevalleyPullback
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootLattice

/-!
# Toral extensions for every irreducible root datum

A toral extension of a Chevalley datum `D` is a larger split torus that acts on the representation
of `D` (`ChevalleyDatum.ToralExtension`). This file shows that toral extensions realize every
reduced root datum with irreducible root system: every isogeny type, and every rank of the central
torus.

Let `P` be a root datum with character lattice `X`, and let `f` be a morphism from `P` to the
pinned simply connected root datum of a Dynkin type `t`. If `P` is reduced with irreducible root
system, there is such a morphism, whose map on weights sends `x` to its values on the simple coroots
(`RootPairing.Base.simplyConnectedCoverUniqueHom`).

Choose finitely many dominant characters of `P` that generate `X`, and let `V` be the direct sum of
the irreducible modules with these highest weights over the rational Chevalley Lie algebra `L` of
`P`. The orbit of the highest weight vectors under the Kostant form is a lattice in `V` with a basis
of weight vectors, whose weights `μ j` generate `X`. By the Serre presentation, the simple root
vectors of `L` and the simple coroots define a homomorphism from the pinned semisimple Lie algebra
of type `t` to `L`. Pulled back along it, `V` is a representation of the pinned Lie algebra in which
the basis vectors have the weights `f.weightMap (μ j)`. These generate a lattice that contains the
roots, so the representation is faithful, and this is the Chevalley datum `D`. The torus with
characters `X` acts on the basis vectors through the characters `μ j`, which gives the toral
extension.

If `X` is a sublattice of the weight lattice of `t` that contains the roots, there is no central
torus, and the result is that every such lattice is the weight lattice of a Chevalley datum
(`ChevalleyDatum.exists_weightLattice_eq_iff`).

## Main results

* `RootPairing.Hom.exists_toralExtension`: a root datum with a morphism to the simply connected root
  datum of a Dynkin type is realized by a toral extension.
* `RootPairing.Base.exists_toralExtension_of_connected`: a based root datum with irreducible root
  system is realized by a toral extension.
* `ChevalleyDatum.exists_weightLattice_eq_iff`: the weight lattices of the Chevalley data of type
  `t` are the sublattices of the weight lattice that contain the roots.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 2 and 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 1.
* M. Demazure, A. Grothendieck (eds.), *Schémas en groupes III* (SGA 3), Exposé XXV.
-/

open Module Set TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

public section

namespace RootPairing

/-- The toral extension defined by a representation `ρ` of the rational Chevalley Lie algebra of
`P`, a lattice `M` stable under the Kostant form, and a basis of `M` by weight vectors whose
weights `μ j` generate `X`. -/
private theorem Hom.exists_toralExtension_of_weightBasis {t : DynkinType} {ht : t.Valid}
    {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (f : P.Hom (t.simplyConnectedRootDatum ht))
    (c : P.ChevalleyConstants) {J : Type*} (bY : Basis J ℤ Y)
    {κ : Type} [Finite κ] (bX : Basis κ ℤ X)
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ]
      Module.End ℚ V) (M : AddSubgroup V)
    (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
      (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
      (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY j)), ∀ v ∈ M, ρ u v ∈ M)
    (hspan : Submodule.span ℚ (M : Set V) = ⊤) {n : ℕ} (B : Basis (Fin n) ℤ M) (μ : Fin n → X)
    (hB : ∀ j, IsCartanWeightVector (fun y : Y ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y) ρ
      (P.toLinearMap (μ j)) (B j : V))
    (hμ : Submodule.span ℤ (range μ) = ⊤) :
    ∃ (D : ChevalleyDatum t ht) (E : D.ToralExtension κ),
      (∀ i, E.root (f.indexEquiv i) = bX.equivFun (P.root i)) ∧
      ∀ x, D.weightLatticeEmbedding (E.restrict (bX.equivFun x)) = f.weightMap x := by
  have hσ := f.isSerreSystem_tmul_root c ℚ
  have hwt (j) : IsCartanWeightVector (t.lieBasis ht).h (chevalleyPullback ht hσ ρ)
      (f.weightMap (μ j)) (B j : V) := by
    convert isCartanWeightVector_chevalleyPullback ht hσ ρ (hB j) using 1
    ext k
    exact f.weightMap_apply_eq_coroot' _ k
  have hrange : Submodule.span ℤ (range fun j ↦ f.weightMap (μ j)) =
      LinearMap.range f.weightMap := by
    rw [range_comp' f.weightMap μ, ← Submodule.map_span, hμ, Submodule.map_top]
  have hroot : (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤
      Submodule.span ℤ (range fun j ↦ f.weightMap (μ j)) :=
    hrange ▸ f.rootSpan_le_range_weightMap
  let D : ChevalleyDatum t ht :=
    { carrier := V
      representation := chevalleyPullback ht hσ ρ
      injective_representation_ι := representation_ι_injective_of_rootSpan_le ht _ hwt
        (fun j ↦ by simpa using B.ne_zero j) hroot
      lattice := M
      representation_mem_lattice := chevalleyPullback_kostantForm_mem ht hσ ρ bY M hM
      span_lattice_eq_top := hspan
      dim := n
      basis := B
      weight := fun j ↦ f.weightMap (μ j)
      isCartanWeightVector_basis := hwt
      weightLatticeBasis := finBasisOfFinrankEq ℤ _ (finrank_eq_rank_of_rootSpan_le hroot) }
  let r : X →ₗ[ℤ] D.weightLattice := f.weightMap.codRestrict _ fun x ↦
    hrange.ge (LinearMap.mem_range_self _ x)
  let g : (κ → ℤ) →ₗ[ℤ] Fin t.rank → ℤ :=
    D.weightLatticeBasis.equivFun.toLinearMap ∘ₗ r ∘ₗ bX.equivFun.symm.toLinearMap
  have hg (x : X) : D.weightLatticeEmbedding (g (bX.equivFun x)) = f.weightMap x := by
    simp only [g, r, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, D.weightLatticeBasis.equivFun_apply,
      D.weightLatticeEmbedding_repr, LinearMap.codRestrict_apply]
  let E : D.ToralExtension κ :=
    { weight := fun j ↦ bX.equivFun (μ j)
      simpleRoot := fun i ↦ bX.equivFun (P.root (f.indexEquiv.symm (t.simpleIndex ht i)))
      weight_eq_add_of_repr_ne_zero := fun i j k h ↦ by
        rw [weight_eq_add_of_repr_kostantRootOperator_chevalleyPullback_ne_zero ht hσ ρ M _ B μ hB
          i j k h, map_add]
        cases i <;> simp
      restrict := g
      restrict_weight := fun j ↦ D.weightLatticeEmbedding_injective <|
        (hg (μ j)).trans (D.weightLatticeEmbedding_coordinateWeight j).symm
      span_range_weight_eq_top := by
        rw [range_comp' bX.equivFun μ, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, hμ,
          Submodule.map_top, LinearEquiv.range] }
  refine ⟨D, E, fun i ↦ ?_, hg⟩
  rw [E.root_def, f.root_eq_sum_simpleRootCoefficients i, map_sum]
  simp only [map_zsmul, E]

/-- **Existence of toral extensions.** Let `P` be a root datum with finitely many roots and `f` a
morphism from `P` to the simply connected root datum of a Dynkin type `t`, and let `bX` be a basis
of the character lattice `X` of `P`. Then there are a Chevalley datum `D` of type `t` and a toral
extension `E` of `D` such that, in the coordinates of `bX`, the torus of `E` has the characters `X`,
the roots of `E` are the roots of `P`, and the restriction of characters to the torus of `D`, viewed
by `D.weightLatticeEmbedding` in the weight lattice of type `t`, is the map `f.weightMap`. The last
condition determines the coroots of `P`, because the coordinates of `f.weightMap x` are the values
of `x` on the simple coroots. -/
theorem Hom.exists_toralExtension {t : DynkinType} {ht : t.Valid} {ι X Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
    (f : P.Hom (t.simplyConnectedRootDatum ht))
    {κ : Type} [Finite κ] (bX : Basis κ ℤ X) :
    ∃ (D : ChevalleyDatum t ht) (E : D.ToralExtension κ),
      (∀ i, E.root (f.indexEquiv i) = bX.equivFun (P.root i)) ∧
      ∀ x, D.weightLatticeEmbedding (E.restrict (bX.equivFun x)) = f.weightMap x := by
  have : Finite ι := .of_equiv _ f.indexEquiv.symm
  -- The carrier of a Chevalley datum lives in `Type`, so first replace `P` by an equivalent root
  -- datum on `κ → ℤ` and its dual.
  let e := P.equivMapDual f.indexEquiv bX.equivFun
  let f' := f.comp e.symm.toHom
  have := t.isReduced_simplyConnectedRootDatum ht
  have := f'.isReduced_source
  obtain ⟨b⟩ := (P.mapDual f.indexEquiv bX.equivFun).nonempty_base_int
  let c := b.chevalleyConstants
  let bY := Free.chooseBasis ℤ (Dual ℤ (κ → ℤ))
  -- The characters `μ` of this weight basis generate the character lattice.
  obtain ⟨s, -, -, n, B, μ, hB, hμ⟩ := b.exists_highestWeightLattice_span_weights_eq_top c bY
  obtain ⟨D, E, h1, h2⟩ := f'.exists_toralExtension_of_weightBasis c bY (Pi.basisFun ℤ κ) _
    (b.highestWeightLattice c bY s).toAddSubgroup
    (fun u hu v hv ↦ b.representation_mem_highestWeightLattice c bY s hu hv)
    (b.span_highestWeightLattice_eq_top c bY s) B μ hB hμ
  refine ⟨D, E, fun i ↦ ?_, fun x ↦ ?_⟩
  · simpa [f', e] using h1 (f.indexEquiv i)
  · have h := h2 (bX.equivFun x)
    have he : e.symm.weightMap (bX.equivFun x) = x := by
      simpa [e] using e.weightEquiv_symm_weightMap x
    rwa [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Hom.comp_weightMap_apply, he] at h

/-- **Every irreducible based root datum is realized by a toral extension.** Let `P` be a root datum
with finitely many roots, a base `b`, and connected non-orthogonality graph, which says that the
root system is irreducible, and let `bX` be a basis of its character lattice `X`. Then there are a
Dynkin type `t`, a Chevalley datum `D` of type `t`, and a toral extension `E` of `D` whose torus
has the characters `X` in the coordinates of `bX`, such that

* the numbering `e` of the simple roots matches the Cartan matrices,
* the numbering `g` of the roots extends `e`, and the roots of `E` are the roots of `P`, and
* the restriction of a character `x` to the torus of `D`, viewed in the weight lattice of type `t`
  by `D.weightLatticeEmbedding`, has as coordinates the values of `x` on the simple coroots of `P`.

There is no hypothesis on the centre: the coroots need not span the cocharacters, nor the roots the
characters. -/
theorem Base.exists_toralExtension_of_connected {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (b : P.Base) (h : P.nonorthogonalGraph.Connected)
    {κ : Type} [Finite κ] (bX : Basis κ ℤ X) :
    ∃ (t : DynkinType) (ht : t.Valid) (e : Fin t.rank ≃ b.support) (g : ι ≃ Fin t.numRoots)
      (D : ChevalleyDatum t ht) (E : D.ToralExtension κ),
      (∀ k l, b.cartanMatrix (e k) (e l) = t.cartanMatrix k l) ∧
      (∀ k, g (e k) = t.simpleIndex ht k) ∧
      (∀ i, E.root (g i) = bX.equivFun (P.root i)) ∧
      ∀ x, D.weightLatticeEmbedding (E.restrict (bX.equivFun x)) =
        fun k ↦ P.coroot' (e k) x := by
  have := b.isReduced
  have : Module.Finite ℤ X := .of_basis bX
  have : Module.Finite ℤ Y := .equiv P.flip.toLinearMap.toPerfPair.symm
  have := h.preconnected.subsingleton_connectedComponent
  let _ : Unique P.Component := uniqueOfSubsingleton (P.componentOf h.nonempty.some)
  let f := b.simplyConnectedCoverUniqueHom
  obtain ⟨D, E, h1, h2⟩ := f.exists_toralExtension bX
  refine ⟨_, _, (b.componentSupportEquiv default).symm.trans
    (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _), f.indexEquiv, D, E, fun k l ↦ ?_,
    fun k ↦ ?_, h1, fun x ↦ (h2 x).trans ?_⟩
  · simpa using (b.cartanMatrix_componentSupportEquiv default
      ((b.componentSupportEquiv default).symm k) ((b.componentSupportEquiv default).symm l)).symm
  · exact b.simplyConnectedCoverUniqueHom_indexEquiv_componentSupportEquiv_symm k
  · exact funext fun k ↦ b.simplyConnectedCoverUniqueHom_weightMap_apply x k

end RootPairing

namespace TauCeti.DynkinType.ChevalleyDatum

/-- **Every isogeny type is realized**: a sublattice of the weight lattice of type `t` is the weight
lattice of a Chevalley datum of type `t` if and only if it contains the roots. -/
theorem exists_weightLattice_eq_iff {t : DynkinType} {ht : t.Valid}
    {Λ : Submodule ℤ (Fin t.rank → ℤ)} :
    (∃ D : ChevalleyDatum t ht, D.weightLattice = Λ) ↔
      (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤ Λ := by
  refine ⟨fun ⟨_, hD⟩ ↦ hD ▸ rootSpan_le_weightLattice _, fun h ↦ ?_⟩
  have : HasUniqueDiv Λ := Function.Injective.hasUniqueDiv Λ.subtype.toAddMonoidHom
    Λ.injective_subtype
  let f := (t.simplyConnectedRootDatum ht).comapWeightHom Λ.subtype Λ.injective_subtype
    (fun i ↦ ⟨_, h (Submodule.subset_span (mem_range_self i))⟩) fun _ ↦ rfl
  let bX : Basis (Fin t.rank) ℤ Λ := finBasisOfFinrankEq ℤ _ (finrank_eq_rank_of_rootSpan_le h)
  obtain ⟨D, E, -, hE⟩ := f.exists_toralExtension bX
  -- The inclusion of `Λ` is the embedding of the weight lattice of `D` after surjective maps.
  have hg : D.weightLatticeEmbedding ∘ₗ E.restrict ∘ₗ bX.equivFun.toLinearMap = Λ.subtype :=
    (LinearMap.ext hE).trans (RootPairing.comapWeightHom_weightMap ..)
  refine ⟨D, ?_⟩
  have hsurj : LinearMap.range (E.restrict ∘ₗ bX.equivFun.toLinearMap) = ⊤ := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearMap.range_eq_top.mpr E.restrict_surjective]
  rw [← D.range_weightLatticeEmbedding, ← LinearMap.range_comp_of_range_eq_top _ hsurj, hg,
    Λ.range_subtype]

end TauCeti.DynkinType.ChevalleyDatum
