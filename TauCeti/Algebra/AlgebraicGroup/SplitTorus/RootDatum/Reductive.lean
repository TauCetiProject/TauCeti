/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.HasRootDatum
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer.Reductive
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.LinearAlgebra.RootSystem.FiniteReflectionGroup
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# The root datum of a split reductive group

Let `G` be a reductive group over a field `k` of characteristic zero, with a split maximal torus
`T` of rank `r`. This file constructs the root datum of `(G, T)`. The character lattice is
`ℤ^r = X^*(T)`, the cocharacter lattice is its dual, paired by `TauCeti.SplitTorus.dotPairing`, and
the roots are the nontrivial weights of `T` on the Lie algebra of `G`.

The coroot of a root `α` is read off from the Weyl group. Over an algebraic closure `K` of `k`, some
point of `G` normalizing `T` acts on the characters by a reflection `χ ↦ χ - ⟨χ, α^∨⟩ • α`
(`TauCeti.SplitMaximalTorus.exists_reflection_mem_centralizerKerWeylGroup`). The Weyl group is
finite, and a finite group contains at most one reflection in a given vector, so this determines
`α^∨`, also when the roots do not span the characters. The axioms of a root datum follow
from the finiteness of the Weyl group and its action on the roots
(`RootPairing.ofFiniteReflectionGroup`). The root datum is reduced, because the Lie algebra of a
reductive group has no root `2α` when `α` is a root.

Conversely, the Weyl group of the root datum is the whole Weyl group `N_G(T)(K) / T(K)` of `T`, over
every algebraically closed extension `K` of `k`. Over `k` itself, the points of `G` normalizing `T`
act through elements of the Weyl group of the root datum. That every element is induced by a point
over `k` is proved here only for algebraically closed `k`.

## Main definitions

* `TauCeti.SplitMaximalTorus.rootDatum`: the root datum of a reductive group with a split maximal
  torus.

## Main results

* `TauCeti.SplitMaximalTorus.range_ofAdd_rootDatum_root`: the roots are the nontrivial adjoint
  weights.
* `TauCeti.SplitMaximalTorus.isReduced_rootDatum`: the root datum is reduced.
* `TauCeti.SplitMaximalTorus.toMulAut_reflection_rootDatum_mem_weylGroup_baseChange`: over every
  algebraically closed extension of `k`, the reflections are induced by points normalizing the
  torus.
* `TauCeti.SplitMaximalTorus.coroot_rootDatum_eq_of_mem_weylGroup_baseChange`: a reflection in a
  root which is induced by a point normalizing the torus, over some extension of `k`, determines the
  coroot.
* `TauCeti.SplitMaximalTorus.hasRootDatum_rootDatum`: the torus has this root datum, in the sense of
  `TauCeti.SplitMaximalTorus.HasRootDatum`.
* `TauCeti.SplitMaximalTorus.weylGroup_baseChange_eq_map_weylGroup_rootDatum` and
  `TauCeti.SplitMaximalTorus.weylGroup_eq_map_weylGroup_rootDatum`: the Weyl group of the torus over
  an algebraically closed extension of `k`, or over `k` if `k` is algebraically closed, is that of
  the root datum.
* `TauCeti.SplitMaximalTorus.weylGroup_le_map_weylGroup_rootDatum`: the Weyl group of the torus over
  `k` is contained in that of the root datum.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.4.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus

universe u

noncomputable section

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}

/-- The Weyl group over the algebraic closure, acting linearly on the character lattice. -/
private def geometricWeylGroup (T : SplitMaximalTorus k H r) :
    Subgroup ((ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) :=
  (BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
    (T.baseChange (AlgebraicClosure k)).surjective).comap
      (mulAutMultiplicativeEquivIntLinearEquiv (ULift.{u} (Fin r) →₀ ℤ)).symm.toMonoidHom

private theorem mem_geometricWeylGroup (T : SplitMaximalTorus k H r)
    {g : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)} :
    g ∈ T.geometricWeylGroup ↔
      (mulAutMultiplicativeEquivIntLinearEquiv (ULift.{u} (Fin r) →₀ ℤ)).symm g ∈
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective :=
  Iff.rfl

private instance finite_geometricWeylGroup (T : SplitMaximalTorus k H r) :
    Finite T.geometricWeylGroup :=
  Finite.of_injective (fun g ↦ (⟨_, T.mem_geometricWeylGroup.mp g.property⟩ :
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective)) fun _ _ h ↦
    Subtype.ext ((mulAutMultiplicativeEquivIntLinearEquiv _).symm.injective
      (congrArg Subtype.val h))

/-- An automorphism of the character group given by the reflection formula is the reflection. -/
private theorem symm_reflection_eq {α : ULift.{u} (Fin r) →₀ ℤ}
    {y : ULift.{u} (Fin r) → ℤ}
    (h : SplitTorus.dotPairing.flip y α = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd = χ - SplitTorus.dotPairing χ y • α) :
    (mulAutMultiplicativeEquivIntLinearEquiv _).symm (Module.reflection h) = w :=
  MulEquiv.ext fun χ ↦ Multiplicative.toAdd.injective <| by
    rw [mulAutMultiplicativeEquivIntLinearEquiv_symm_apply_apply, toAdd_ofAdd,
      Module.reflection_apply, ← ofAdd_toAdd χ, hw, toAdd_ofAdd, LinearMap.flip_apply]

/-- The roots, as elements of the character lattice written additively. -/
private def rootEmbedding (T : SplitMaximalTorus k H r) :
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↪ (ULift.{u} (Fin r) →₀ ℤ) :=
  ⟨fun α ↦ Multiplicative.toAdd α.val, Multiplicative.toAdd.injective.comp Subtype.val_injective⟩

private theorem rootEmbedding_apply (T : SplitMaximalTorus k H r)
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    T.rootEmbedding α = Multiplicative.toAdd α.val :=
  rfl

/-- A root written multiplicatively is the corresponding weight. This is `ofAdd_toAdd`, for the
weight as an element of the bundled group `SplitTorus.characterGroup`. -/
private theorem ofAdd_rootEmbedding (T : SplitMaximalTorus k H r)
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Multiplicative.ofAdd (T.rootEmbedding α) = α.val := by
  rw [rootEmbedding_apply]
  exact ofAdd_toAdd _

/-- The Weyl group over the algebraic closure permutes the roots. -/
private theorem apply_rootEmbedding_mem_range (T : SplitMaximalTorus k H r) :
    ∀ g ∈ T.geometricWeylGroup, ∀ α, g (T.rootEmbedding α) ∈ Set.range T.rootEmbedding := by
  intro g hg α
  have hK := T.nontrivialAdjointWeights_baseChange (AlgebraicClosure k)
  have hα : (mulAutMultiplicativeEquivIntLinearEquiv _).symm g α.val =
      Multiplicative.ofAdd (g (T.rootEmbedding α)) :=
    (mulAutMultiplicativeEquivIntLinearEquiv_symm_apply_apply g α.val).trans
      (congrArg (fun x ↦ Multiplicative.ofAdd (g x)) (T.rootEmbedding_apply α).symm)
  exact ⟨⟨_, hK.le <| (BialgHom.mem_nontrivialAdjointWeights_apply_iff_of_mem_weylGroup _ _
    (T.mem_geometricWeylGroup.mp hg) _).mpr (hK.ge α.property)⟩,
      Multiplicative.ofAdd.injective ((T.ofAdd_rootEmbedding _).trans hα)⟩

variable [CharZero k]

/-- The reflection of a root, over an algebraically closed field, in the coordinates of the
cocharacter lattice. -/
private theorem exists_reflection_mem_weylGroup [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ y, ∃ h : SplitTorus.dotPairing.flip y α = 2,
      (mulAutMultiplicativeEquivIntLinearEquiv _).symm (Module.reflection h) ∈
        BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  obtain ⟨c, hcα, w, hw, hc⟩ := T.exists_reflection_mem_centralizerKerWeylGroup hH hα
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right
    (SplitTorus.dotPairing (σ := ULift.{u} (Fin r)))).surjective c.toIntLinearMap
  have hyc (χ) : SplitTorus.dotPairing.flip y χ = c χ := LinearMap.congr_fun hy χ
  refine ⟨y, (hyc α).trans hcα, ?_⟩
  rw [symm_reflection_eq _ fun χ ↦ by rw [hc, ← hyc, LinearMap.flip_apply]]
  exact T.centralizerKerWeylGroup_le_weylGroup α hw

private theorem exists_reflection_mem_geometricWeylGroup
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ y, ∃ h : SplitTorus.dotPairing.flip y (T.rootEmbedding α) = 2,
      Module.reflection h ∈ T.geometricWeylGroup := by
  have hα := (T.nontrivialAdjointWeights_baseChange (AlgebraicClosure k)).ge α.property
  rw [← ofAdd_rootEmbedding] at hα
  simp only [mem_geometricWeylGroup]
  exact (T.baseChange (AlgebraicClosure k)).exists_reflection_mem_weylGroup
    (hH.baseChange (K := AlgebraicClosure k)) hα

/-- The coroot of a root: the linear form of the reflection in this root in the Weyl group. -/
private def corootVector (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ULift.{u} (Fin r) → ℤ :=
  (T.exists_reflection_mem_geometricWeylGroup hH α).choose

private theorem dotPairing_corootVector
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    SplitTorus.dotPairing.flip (T.corootVector hH α) (T.rootEmbedding α) = 2 :=
  (T.exists_reflection_mem_geometricWeylGroup hH α).choose_spec.choose

private theorem reflection_corootVector_mem
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Module.reflection (T.dotPairing_corootVector hH α) ∈ T.geometricWeylGroup :=
  (T.exists_reflection_mem_geometricWeylGroup hH α).choose_spec.choose_spec

/-- **The root datum of a reductive group with a split maximal torus** over a field of
characteristic zero. The lattices are the characters and cocharacters of the torus in coordinates,
the roots are the nontrivial weights of the torus on the Lie algebra, and the coroot of `α` is the
cocharacter `y` with `⟨α, y⟩ = 2` for which the reflection `χ ↦ χ - ⟨χ, y⟩ • α` is induced by a
point normalizing the torus over the algebraic closure. -/
def rootDatum (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) :
    RootDatum (Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
      (ULift.{u} (Fin r) →₀ ℤ) (ULift.{u} (Fin r) → ℤ) :=
  .ofFiniteReflectionGroup SplitTorus.dotPairing T.rootEmbedding (T.corootVector hH)
    (T.dotPairing_corootVector hH)
    T.geometricWeylGroup (T.reflection_corootVector_mem hH)
    (fun α ↦ T.apply_rootEmbedding_mem_range _ (T.reflection_corootVector_mem hH α))

variable (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
  (T : SplitMaximalTorus k H r)

/-- The pairing of the root datum is the pairing of characters and cocharacters of the torus. -/
@[simp]
theorem rootDatum_toLinearMap : (T.rootDatum hH).toLinearMap = SplitTorus.dotPairing := by
  rw [rootDatum, RootPairing.ofFiniteReflectionGroup_toLinearMap]

/-- The roots are the nontrivial weights of the torus on the Lie algebra. -/
@[simp]
theorem rootDatum_root (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    (T.rootDatum hH).root α = Multiplicative.toAdd α.val := by
  rw [rootDatum, RootPairing.ofFiniteReflectionGroup_root, rootEmbedding_apply]

/-- The set of roots is the set of nontrivial weights of the torus on the Lie algebra. -/
theorem range_ofAdd_rootDatum_root :
    Set.range (fun α ↦ Multiplicative.ofAdd ((T.rootDatum hH).root α)) =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  have h (α) : Multiplicative.ofAdd ((T.rootDatum hH).root α) = α.val :=
    (congrArg Multiplicative.ofAdd ((T.rootDatum_root hH α).trans
      (T.rootEmbedding_apply α).symm)).trans (T.ofAdd_rootEmbedding α)
  exact (congrArg Set.range (funext h)).trans Subtype.range_coe

private theorem reflection_rootDatum_mem_geometricWeylGroup
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    (T.rootDatum hH).reflection α ∈ T.geometricWeylGroup := by
  rw [rootDatum, RootPairing.ofFiniteReflectionGroup_reflection]
  exact T.reflection_corootVector_mem hH α

/-- Twice a root is not a root, so the root datum is reduced. -/
instance isReduced_rootDatum : (T.rootDatum hH).IsReduced := by
  have := (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).to_subtype
  refine (T.rootDatum hH).isReduced_of_forall_isIndivisible fun α ↦
    RootPairing.isIndivisible_iff.mpr fun β h ↦
      T.sq_notMem_nontrivialAdjointWeights hH β.property ?_
  convert α.property using 1
  refine Multiplicative.toAdd.injective ?_
  rw [rootDatum_root, rootDatum_root] at h
  exact ((toAdd_pow _ _).trans (ofNat_smul_eq_nsmul ℤ 2 _).symm).trans h.symm

/-- **The torus has the root datum `T.rootDatum hH`**, in the sense of the predicate
`TauCeti.SplitMaximalTorus.HasRootDatum`. So the root datum is compatible with base change and with
isomorphisms of groups, and it is the only one up to relabelling the roots. -/
theorem hasRootDatum_rootDatum : T.HasRootDatum (T.rootDatum hH) where
  adjointWeightSpace_one_le x hx := by
    obtain ⟨c, rfl⟩ := (T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hx
    exact ⟨BialgHom.tangentVector (.id k _) c, by
      rw [BialgHom.dualCotangentMap_tangentVector, BialgHom.id_comp]⟩
  nontrivialAdjointWeights_subset_range_root := (T.range_ofAdd_rootDatum_root hH).ge
  nonempty_linearEquiv_adjointWeightSpace_root α :=
    nonempty_linearEquiv_of_finrank_eq_one
      (T.finrank_adjointWeightSpace_eq_one hH ((T.range_ofAdd_rootDatum_root hH).le ⟨α, rfl⟩))
  exists_conjugatesBy_reflection' K _ _ _ α := by
    have hα := T.mem_geometricWeylGroup.mp (T.reflection_rootDatum_mem_geometricWeylGroup hH α)
    rw [RootPairing.Equiv.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection] at hα
    obtain ⟨n, hn⟩ := (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ _).mp hα
    obtain ⟨m, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (K := AlgebraicClosure k)).surjective n
    have hm := (BialgHom.conjugatesBy_baseChangePointsMulEquiv_iff
      (T.baseChange_coordinateMap_hom_one_tmul (AlgebraicClosure k))).mp hn
    exact ⟨_, hm.mapValue (IsAlgClosed.lift : AlgebraicClosure k →ₐ[k] K)⟩

/-- **The reflections of the root datum are induced by points normalizing the torus**, over every
algebraically closed extension of the base field. -/
theorem toMulAut_reflection_rootDatum_mem_weylGroup_baseChange
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    MulDistribMulAction.toMulAut (T.rootDatum hH).Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection (T.rootDatum hH) α) ∈
      BialgHom.weylGroup (T.baseChange K).coordinateMap.hom (T.baseChange K).surjective :=
  ((T.hasRootDatum_rootDatum hH).baseChange K).reflection_mem_weylGroup α

/-- **The Weyl group over an algebraically closed extension of the base field is the Weyl group of
the root datum.** -/
theorem weylGroup_baseChange_eq_map_weylGroup_rootDatum
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] :
    BialgHom.weylGroup (T.baseChange K).coordinateMap.hom (T.baseChange K).surjective =
      (T.rootDatum hH).weylGroup.map (MulDistribMulAction.toMulAut (T.rootDatum hH).Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have hK := hH.baseChange (K := K)
  have := hK.smooth
  have := hK.geometricallyConnected.connectedSpace
  exact ((T.hasRootDatum_rootDatum hH).baseChange K).weylGroup_eq_map_weylGroup

/-- A linear form `f` with `f α = 2` whose reflection in `α` lies in the Weyl group over the
algebraic closure is the coroot of `α`, as a linear form on the characters. -/
private theorem coroot'_rootDatum_eq_of_mem_geometricWeylGroup
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {f : Dual ℤ (ULift.{u} (Fin r) →₀ ℤ)} (hf : f ((T.rootDatum hH).root α) = 2)
    (h : Module.reflection hf ∈ T.geometricWeylGroup) : (T.rootDatum hH).coroot' α = f :=
  Dual.eq_of_reflection_mem T.geometricWeylGroup ((T.rootDatum hH).coroot_root_two α) hf
    (T.reflection_rootDatum_mem_geometricWeylGroup hH α) h

/-- **The reflections determine the coroots.** If `⟨α, y⟩ = 2` and the reflection
`χ ↦ χ - ⟨χ, y⟩ • α` is induced by a point normalizing the torus over some extension of the
base field, then `y` is the coroot of `α`. -/
theorem coroot_rootDatum_eq_of_mem_weylGroup_baseChange
    {K : Type u} [Field K] [Algebra k K]
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {y : ULift.{u} (Fin r) → ℤ}
    (hy : SplitTorus.dotPairing ((T.rootDatum hH).root α) y = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup (T.baseChange K).coordinateMap.hom (T.baseChange K).surjective)
    (h : ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd =
      χ - SplitTorus.dotPairing χ y • (T.rootDatum hH).root α) :
    (T.rootDatum hH).coroot α = y := by
  -- The Weyl groups over the algebraic closures of `K` and `k` are both that of the root datum.
  have hK := (hH.baseChange (K := K)).baseChange (K := AlgebraicClosure K)
  have := hK.smooth
  have := hK.geometricallyConnected.connectedSpace
  replace hw := (T.baseChange K).weylGroup_le_weylGroup_baseChange (AlgebraicClosure K) hw
  rw [(((T.hasRootDatum_rootDatum hH).baseChange K).baseChange _).weylGroup_eq_map_weylGroup,
    ← T.weylGroup_baseChange_eq_map_weylGroup_rootDatum hH (AlgebraicClosure k)] at hw
  have hy' : SplitTorus.dotPairing.flip y ((T.rootDatum hH).root α) = 2 :=
    (LinearMap.flip_apply ..).trans hy
  refine (LinearMap.IsPerfPair.bijective_right
    (SplitTorus.dotPairing (σ := ULift.{u} (Fin r)))).injective ?_
  rw [← T.coroot'_rootDatum_eq_of_mem_geometricWeylGroup hH α hy' (by
    rwa [mem_geometricWeylGroup, symm_reflection_eq hy' h]),
    ← rootDatum_toLinearMap hH T]

/-- **The points normalizing the torus act through the Weyl group of the root datum**, over any
field of characteristic zero. -/
theorem weylGroup_le_map_weylGroup_rootDatum :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
      (T.rootDatum hH).weylGroup.map (MulDistribMulAction.toMulAut (T.rootDatum hH).Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
  (T.weylGroup_le_weylGroup_baseChange (AlgebraicClosure k)).trans
    (T.weylGroup_baseChange_eq_map_weylGroup_rootDatum hH (AlgebraicClosure k)).le

/-- **The Weyl group of a maximal torus is the Weyl group of the root datum**, over an algebraically
closed field of characteristic zero. -/
theorem weylGroup_eq_map_weylGroup_rootDatum [IsAlgClosed k] :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective =
      (T.rootDatum hH).weylGroup.map (MulDistribMulAction.toMulAut (T.rootDatum hH).Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  exact (T.hasRootDatum_rootDatum hH).weylGroup_eq_map_weylGroup

end

end TauCeti.SplitMaximalTorus
