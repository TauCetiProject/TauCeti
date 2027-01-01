/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.ToralExtension.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Cover
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Chevalley.Pullback
import TauCeti.Algebra.Lie.Chevalley.Existence
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Chevalley.AdmissibleLattice
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Hom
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

## Main definitions

* `RootPairing.Hom.chevalleyDatum`: the Chevalley datum defined by a representation of the Chevalley
  Lie algebra of `P`, a lattice stable under the Kostant form, and a weight basis of it.
* `RootPairing.Hom.toralExtension`: its toral extension by the torus with characters `X`, if the
  weights generate `X`.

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

namespace Hom

section WeightBasis

variable {t : DynkinType} {ht : t.Valid} {ι X Y : Type*} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (f : P.Hom (t.simplyConnectedRootDatum ht))
  {c : P.ChevalleyConstants} {J : Type*} {bY : Basis J ℤ Y}
  {V : Type} [AddCommGroup V] [Module ℚ V]
  {ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ] Module.End ℚ V}
  {M : AddSubgroup V}
  (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
    (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
    (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c (bY j)), ∀ v ∈ M, ρ u v ∈ M)
  (hspan : Submodule.span ℚ (M : Set V) = ⊤) {n : ℕ} {B : Basis (Fin n) ℤ M} {μ : Fin n → X}
  (hB : ∀ j, IsCartanWeightVector (fun y : Y ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y) ρ
    (P.toLinearMap (μ j)) (B j : V))

include hB in
private theorem isCartanWeightVector_weightMap (j : Fin n) :
    IsCartanWeightVector (t.lieBasis ht).h
      (chevalleyPullback ht (f.isSerreSystem_tmul_root_simpleIndex c ℚ) ρ)
      (f.weightMap (μ j)) (B j : V) := by
  convert isCartanWeightVector_chevalleyPullback ht
    (f.isSerreSystem_tmul_root_simpleIndex c ℚ) ρ (hB j) using 1
  ext k
  exact f.weightMap_apply_eq_coroot' _ k

omit [Finite ι] in
private theorem rootSpan_le_span_weightMap (hμ : P.rootSpan ℤ ≤ Submodule.span ℤ (range μ)) :
    (t.simplyConnectedRootDatum ht).rootSpan ℤ ≤
      Submodule.span ℤ (range fun j ↦ f.weightMap (μ j)) := by
  rw [range_comp' f.weightMap μ, ← Submodule.map_span, ← f.map_rootSpan]
  exact Submodule.map_mono hμ

/-- **The Chevalley datum of an admissible lattice.** Let `V` be a representation of the rational
Chevalley Lie algebra of `P`, with a lattice `M` stable under the Kostant form and a basis of `M` by
weight vectors, whose weights `μ j` generate a lattice containing the roots of `P`. A morphism `f`
from `P` to the pinned simply connected root datum of type `t` makes `V` a representation of the
pinned Lie algebra, and the same lattice and basis form a Chevalley datum of type `t`, with weights
`f.weightMap (μ j)`. The basis of its weight lattice is an arbitrary choice. -/
-- The carrier, dimension and lattice must compute in the types of the projection equations.
@[expose] noncomputable def chevalleyDatum
    (hμ : P.rootSpan ℤ ≤ Submodule.span ℤ (range μ)) : ChevalleyDatum t ht where
  carrier := V
  representation := chevalleyPullback ht (f.isSerreSystem_tmul_root_simpleIndex c ℚ) ρ
  injective_representation_ι := by
    exact representation_ι_injective_of_rootSpan_le ht _ (f.isCartanWeightVector_weightMap hB)
      (fun j ↦ by simpa using B.ne_zero j) (f.rootSpan_le_span_weightMap hμ)
  lattice := M
  representation_mem_lattice := chevalleyPullback_kostantForm_mem ht _ ρ bY M hM
  span_lattice_eq_top := hspan
  dim := n
  basis := B
  weight j := f.weightMap (μ j)
  isCartanWeightVector_basis := by exact f.isCartanWeightVector_weightMap hB
  weightLatticeBasis := finBasisOfFinrankEq ℤ _
    (by exact finrank_eq_rank_of_rootSpan_le (f.rootSpan_le_span_weightMap hμ))

section ChevalleyDatum

variable (hμ : P.rootSpan ℤ ≤ Submodule.span ℤ (range μ))

/-- The dimension of the datum is the number of vectors in the given weight basis. -/
theorem chevalleyDatum_dim : (f.chevalleyDatum hM hspan hB hμ).dim = n :=
  (rfl)

/-- The representation of the datum is the pullback of the given one to the pinned Lie algebra. -/
@[simp]
theorem chevalleyDatum_representation : (f.chevalleyDatum hM hspan hB hμ).representation =
    chevalleyPullback ht (f.isSerreSystem_tmul_root_simpleIndex c ℚ) ρ :=
  (rfl)

/-- The lattice of the datum is the given one. -/
@[simp]
theorem chevalleyDatum_lattice : (f.chevalleyDatum hM hspan hB hμ).lattice = M :=
  (rfl)

/-- The weight basis of the datum is the given one. -/
@[simp]
theorem chevalleyDatum_basis : (f.chevalleyDatum hM hspan hB hμ).basis = B :=
  (rfl)

/-- The weights of the datum are the images of the given weights under `f`. -/
@[simp]
theorem chevalleyDatum_weight :
    (f.chevalleyDatum hM hspan hB hμ).weight = fun j ↦ f.weightMap (μ j) :=
  (rfl)

/-- The weight lattice of the datum is the image under `f` of the lattice generated by the given
weights. -/
@[simp]
theorem chevalleyDatum_weightLattice : (f.chevalleyDatum hM hspan hB hμ).weightLattice =
    (Submodule.span ℤ (range μ)).map f.weightMap := by
  rw [Submodule.map_span, ← range_comp]
  -- The weights of the datum are `f.weightMap ∘ μ` by `chevalleyDatum_weight`. This is used up to
  -- unfolding because it changes the index type `Fin dim` to `Fin n`.
  exact ChevalleyDatum.weightLattice_def _

end ChevalleyDatum

section ToralExtension

variable {κ : Type} [Finite κ] (bX : Basis κ ℤ X) (hμ : Submodule.span ℤ (range μ) = ⊤)

/-- **The toral extension of an admissible lattice.** If the weights `μ j` of the given basis of `M`
generate the character lattice `X` of `P`, then the torus with characters `X` acts on the basis
vectors through them, and this is a toral extension of `RootPairing.Hom.chevalleyDatum`. Its
characters are written in the coordinates of a basis `bX` of `X`. -/
noncomputable def toralExtension :
    (f.chevalleyDatum hM hspan hB (le_top.trans_eq hμ.symm)).ToralExtension κ where
  weight j := bX.equivFun (μ j)
  simpleRoot i := bX.equivFun (P.root (f.indexEquiv.symm (t.simpleIndex ht i)))
  weight_eq_add_of_repr_ne_zero i j k h := by
    rw [weight_eq_add_of_repr_kostantRootOperator_chevalleyPullback_ne_zero ht
      (f.isSerreSystem_tmul_root_simpleIndex c ℚ) ρ M _ B μ hB i j k h, map_add]
    cases i <;> simp
  restrict := LinearMap.codRestrictOfInjective (f.weightMap ∘ₗ bX.equivFun.symm.toLinearMap)
    (f.chevalleyDatum hM hspan hB (le_top.trans_eq hμ.symm)).weightLatticeEmbedding
    (ChevalleyDatum.weightLatticeEmbedding_injective _) fun x ↦ by
      rw [ChevalleyDatum.range_weightLatticeEmbedding, chevalleyDatum_weightLattice, hμ,
        Submodule.map_top]
      exact LinearMap.mem_range_self _ _
  restrict_weight j := ChevalleyDatum.weightLatticeEmbedding_injective _ <| by
    rw [LinearMap.codRestrictOfInjective_comp_apply,
      ChevalleyDatum.weightLatticeEmbedding_coordinateWeight, chevalleyDatum_weight,
      LinearMap.comp_apply]
    exact congrArg f.weightMap (bX.equivFun.symm_apply_apply (μ j))
  span_range_weight_eq_top := by
    have h : Submodule.span ℤ (range fun j ↦ bX.equivFun (μ j)) = ⊤ := by
      rw [range_comp' bX.equivFun μ, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, hμ,
        Submodule.map_top, LinearEquiv.range]
    -- The index type of the goal is `Fin dim`, which unfolds to `Fin n`.
    exact h

/-- The weights of the extension are the given weights, in the coordinates of `bX`. -/
@[simp]
theorem toralExtension_weight :
    (f.toralExtension hM hspan hB bX hμ).weight = fun j ↦ bX.equivFun (μ j) :=
  (rfl)

/-- The simple roots of the extension are the roots of `P` that correspond to the simple roots of
type `t`, in the coordinates of `bX`. -/
@[simp]
theorem toralExtension_simpleRoot : (f.toralExtension hM hspan hB bX hμ).simpleRoot =
    fun i ↦ bX.equivFun (P.root (f.indexEquiv.symm (t.simpleIndex ht i))) :=
  (rfl)

/-- The roots of the extension are the roots of `P`, in the coordinates of `bX`. -/
@[simp]
theorem toralExtension_root (i : Fin t.numRoots) : (f.toralExtension hM hspan hB bX hμ).root i =
    bX.equivFun (P.root (f.indexEquiv.symm i)) := by
  rw [ChevalleyDatum.ToralExtension.root_def, f.root_eq_sum_simpleRootCoefficients, map_sum]
  simp only [map_zsmul, toralExtension_simpleRoot, Equiv.apply_symm_apply]

/-- Restriction of characters to the torus of the datum, viewed in the weight lattice of type `t`,
is the map of `f` on weights. -/
@[simp]
theorem weightLatticeEmbedding_toralExtension_restrict (x : κ → ℤ) :
    (f.chevalleyDatum hM hspan hB (le_top.trans_eq hμ.symm)).weightLatticeEmbedding
      ((f.toralExtension hM hspan hB bX hμ).restrict x) = f.weightMap (bX.equivFun.symm x) :=
  LinearMap.codRestrictOfInjective_comp_apply (f.weightMap ∘ₗ bX.equivFun.symm.toLinearMap)
    (f.chevalleyDatum hM hspan hB (le_top.trans_eq hμ.symm)).weightLatticeEmbedding _ _ x

end ToralExtension

end WeightBasis

/-- **Existence of toral extensions.** Let `P` be a root datum with finitely many roots and `f` a
morphism from `P` to the simply connected root datum of a Dynkin type `t`, and let `bX` be a basis
of the character lattice `X` of `P`. Then there are a Chevalley datum `D` of type `t` and a toral
extension `E` of `D` such that, in the coordinates of `bX`, the torus of `E` has the characters `X`,
the roots of `E` are the roots of `P`, and the restriction of characters to the torus of `D`, viewed
by `D.weightLatticeEmbedding` in the weight lattice of type `t`, is the map `f.weightMap`. The last
condition determines the coroots of `P`, because the coordinates of `f.weightMap x` are the values
of `x` on the simple coroots. -/
theorem exists_toralExtension {t : DynkinType} {ht : t.Valid} {ι X Y : Type*}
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
  let E := f'.toralExtension (bY := bY) (M := (b.highestWeightLattice c bY s).toAddSubgroup)
    (fun u hu v hv ↦ b.representation_mem_highestWeightLattice c bY s hu hv)
    (b.span_highestWeightLattice_eq_top c bY s) hB (Pi.basisFun ℤ κ) hμ
  refine ⟨_, E, fun i ↦ ?_, fun x ↦ ?_⟩
  · simp [E, f', e]
  · have he : e.weightEquiv.symm (bX.repr x) = x := by
      simpa [e] using e.weightEquiv_symm_weightMap x
    simp [E, f', he, Pi.basisFun_equivFun]

end Hom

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
  let e := (b.componentSupportEquiv default).symm.trans
    (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _)
  have he (k) : (e k : ι) = (b.componentSupportEquiv default).symm k := by
    rw [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
  refine ⟨_, _, e, f.indexEquiv, D, E, fun k l ↦ ?_, fun k ↦ ?_, h1, fun x ↦ (h2 x).trans ?_⟩
  · simpa [e] using (b.cartanMatrix_componentSupportEquiv default
      ((b.componentSupportEquiv default).symm k) ((b.componentSupportEquiv default).symm l)).symm
  · rw [he, b.simplyConnectedCoverUniqueHom_indexEquiv_componentSupportEquiv_symm]
  · ext k
    rw [he, b.simplyConnectedCoverUniqueHom_weightMap_apply]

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
