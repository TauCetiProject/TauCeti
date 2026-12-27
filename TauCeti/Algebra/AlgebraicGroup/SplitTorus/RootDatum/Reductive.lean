/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer.Reductive
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.FiniteReflectionGroup
import TauCeti.LinearAlgebra.RootSystem.Indivisible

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

Conversely, the Weyl group of the root datum is the whole Weyl group `N_G(T)(K) / T(K)` of `T`.
Over `k` itself, the points of `G` normalizing `T` act through elements of the Weyl group of the
root datum. That every element is induced by a point over `k` is proved here only for algebraically
closed `k`.

## Main definitions

* `TauCeti.SplitMaximalTorus.rootDatum`: the root datum of a reductive group with a split maximal
  torus.

## Main results

* `TauCeti.SplitMaximalTorus.range_ofAdd_rootDatum_root`: the roots are the nontrivial adjoint
  weights.
* `TauCeti.SplitMaximalTorus.isReduced_rootDatum`: the root datum is reduced.
* `TauCeti.SplitMaximalTorus.toMulAut_reflection_rootDatum_mem_weylGroup_baseChange` and
  `TauCeti.SplitMaximalTorus.coroot_rootDatum_eq_of_mem_weylGroup_baseChange`: the reflections are
  induced by points normalizing the torus, and this determines the coroots.
* `TauCeti.SplitMaximalTorus.weylGroup_baseChange_eq_map_weylGroup_rootDatum` and
  `TauCeti.SplitMaximalTorus.weylGroup_eq_map_weylGroup_rootDatum`: the Weyl group of the torus over
  an algebraic closure, or over `k` if `k` is algebraically closed, is that of the root datum.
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

/-- Linear automorphisms of the character lattice, as automorphisms of the character group. -/
private abbrev toCharacterAut (r : ℕ) :
    ((ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) →*
      MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
  MulDistribMulAction.toMulAut _ _

private theorem toAdd_toCharacterAut_apply
    (g : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ))
    (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    (toCharacterAut r g χ).toAdd = g χ.toAdd :=
  rfl

private theorem toCharacterAut_injective : Function.Injective (toCharacterAut.{u} r) :=
  fun _ _ h ↦ LinearEquiv.ext fun m ↦
    Multiplicative.ofAdd.injective (DFunLike.congr_fun h (Multiplicative.ofAdd m))

/-- The Weyl group over the algebraic closure, acting linearly on the character lattice. -/
private def geometricWeylGroup (T : SplitMaximalTorus k H r) :
    Subgroup ((ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) :=
  (BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
    (T.baseChange (AlgebraicClosure k)).surjective).comap (toCharacterAut r)

private theorem mem_geometricWeylGroup (T : SplitMaximalTorus k H r)
    {g : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)} :
    g ∈ T.geometricWeylGroup ↔ toCharacterAut r g ∈
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective :=
  Iff.rfl

private instance finite_geometricWeylGroup (T : SplitMaximalTorus k H r) :
    Finite T.geometricWeylGroup :=
  Finite.of_injective (fun g ↦ (⟨_, g.property⟩ :
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective)) fun _ _ h ↦
    Subtype.ext (toCharacterAut_injective (congrArg Subtype.val h))

/-- A Weyl group element acting by the reflection formula is the reflection. -/
private theorem toCharacterAut_reflection_eq {α : ULift.{u} (Fin r) →₀ ℤ}
    {y : ULift.{u} (Fin r) → ℤ}
    (h : SplitTorus.dotPairing.flip y α = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd = χ - SplitTorus.dotPairing χ y • α) :
    toCharacterAut r (Module.reflection h) = w :=
  MulEquiv.ext fun χ ↦ Multiplicative.toAdd.injective <| by
    rw [toAdd_toCharacterAut_apply, Module.reflection_apply, ← ofAdd_toAdd χ, hw, toAdd_ofAdd,
      LinearMap.flip_apply]

/-- The roots, as elements of the character lattice written additively. -/
private def rootEmbedding (T : SplitMaximalTorus k H r) :
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom ↪ (ULift.{u} (Fin r) →₀ ℤ) :=
  ⟨fun α ↦ Multiplicative.toAdd α.val, Multiplicative.toAdd.injective.comp Subtype.val_injective⟩

private theorem rootEmbedding_apply (T : SplitMaximalTorus k H r)
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    T.rootEmbedding α = Multiplicative.toAdd α.val :=
  rfl

/-- The Weyl group over the algebraic closure permutes the roots. -/
private theorem apply_rootEmbedding_mem_range (T : SplitMaximalTorus k H r) :
    ∀ g ∈ T.geometricWeylGroup, ∀ α, g (T.rootEmbedding α) ∈ Set.range T.rootEmbedding := by
  intro g hg α
  have hK := T.nontrivialAdjointWeights_baseChange (AlgebraicClosure k)
  exact ⟨⟨toCharacterAut r g α.val, hK.le <|
    (BialgHom.mem_nontrivialAdjointWeights_apply_iff_of_mem_weylGroup _ _ hg _).mpr
      (hK.ge α.property)⟩, rfl⟩

private instance finite_nontrivialAdjointWeights (T : SplitMaximalTorus k H r) :
    Finite (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :=
  (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).to_subtype

variable [CharZero k]

/-- The reflection of a root, over an algebraically closed field, in the coordinates of the
cocharacter lattice. -/
private theorem exists_reflection_mem_weylGroup [IsAlgClosed k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ y, ∃ h : SplitTorus.dotPairing.flip y α = 2,
      toCharacterAut r (Module.reflection h) ∈
        BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  obtain ⟨c, hcα, w, hw, hc⟩ := T.exists_reflection_mem_centralizerKerWeylGroup hH hα
  obtain ⟨y, hy⟩ := (LinearMap.IsPerfPair.bijective_right
    (SplitTorus.dotPairing (σ := ULift.{u} (Fin r)))).surjective c.toIntLinearMap
  have hyc (χ) : SplitTorus.dotPairing.flip y χ = c χ := LinearMap.congr_fun hy χ
  refine ⟨y, (hyc α).trans hcα, ?_⟩
  rw [toCharacterAut_reflection_eq _ fun χ ↦ by rw [hc, ← hyc, LinearMap.flip_apply]]
  exact T.centralizerKerWeylGroup_le_weylGroup α hw

private theorem exists_reflection_mem_geometricWeylGroup
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ y, ∃ h : SplitTorus.dotPairing.flip y (T.rootEmbedding α) = 2,
      Module.reflection h ∈ T.geometricWeylGroup :=
  (T.baseChange (AlgebraicClosure k)).exists_reflection_mem_weylGroup
    (hH.baseChange (K := AlgebraicClosure k))
    ((T.nontrivialAdjointWeights_baseChange (AlgebraicClosure k)).ge α.property)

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
    (fun α ↦ T.apply_rootEmbedding_mem_range _ (T.reflection_corootVector_mem hH α))
    T.geometricWeylGroup (T.reflection_corootVector_mem hH)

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
  simp only [rootDatum_root]
  exact Subtype.range_coe

private theorem reflection_rootDatum_mem_geometricWeylGroup
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    (T.rootDatum hH).reflection α ∈ T.geometricWeylGroup := by
  rw [rootDatum, RootPairing.ofFiniteReflectionGroup_reflection]
  exact T.reflection_corootVector_mem hH α

/-- Twice a root is not a root, so the root datum is reduced. -/
instance isReduced_rootDatum : (T.rootDatum hH).IsReduced := by
  refine (T.rootDatum hH).isReduced_of_forall_isIndivisible fun α ↦
    RootPairing.isIndivisible_iff.mpr fun β h ↦
      T.sq_notMem_nontrivialAdjointWeights hH β.property ?_
  convert α.property using 1
  refine Multiplicative.toAdd.injective ?_
  rw [rootDatum_root, rootDatum_root] at h
  exact ((toAdd_pow _ _).trans (ofNat_smul_eq_nsmul ℤ 2 _).symm).trans h.symm

private theorem toMulAut_reflection_rootDatum
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    MulDistribMulAction.toMulAut (T.rootDatum hH).Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection (T.rootDatum hH) α) =
      toCharacterAut r ((T.rootDatum hH).reflection α) := by
  rw [← RootPairing.Equiv.reflection_weightEquiv, ← RootPairing.Equiv.weightHom_apply]
  exact MulEquiv.ext fun χ ↦ congrArg Multiplicative.ofAdd
    (RootPairing.Equiv.weightHom_apply_eq_smul (T.rootDatum hH) _ χ.toAdd).symm

/-- **The reflections of the root datum are induced by points normalizing the torus**, over the
algebraic closure. -/
theorem toMulAut_reflection_rootDatum_mem_weylGroup_baseChange
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    MulDistribMulAction.toMulAut (T.rootDatum hH).Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        (RootPairing.Equiv.reflection (T.rootDatum hH) α) ∈
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective := by
  rw [toMulAut_reflection_rootDatum]
  exact T.reflection_rootDatum_mem_geometricWeylGroup hH α

/-- A finite group contains at most one reflection in a given root. -/
private theorem coroot'_rootDatum_eq_of_mem_geometricWeylGroup
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    {f : Dual ℤ (ULift.{u} (Fin r) →₀ ℤ)} (hf : f ((T.rootDatum hH).root α) = 2)
    (h : Module.reflection hf ∈ T.geometricWeylGroup) : (T.rootDatum hH).coroot' α = f :=
  Dual.eq_of_reflection_mem T.geometricWeylGroup ((T.rootDatum hH).coroot_root_two α) hf
    (T.reflection_rootDatum_mem_geometricWeylGroup hH α) h

/-- **The reflections determine the coroots.** If `⟨α, y⟩ = 2` and the reflection
`χ ↦ χ - ⟨χ, y⟩ • α` is induced by a point normalizing the torus over the algebraic closure, then
`y` is the coroot of `α`. -/
theorem coroot_rootDatum_eq_of_mem_weylGroup_baseChange
    (α : Derivation.nontrivialAdjointWeights T.coordinateMap.hom) {y : ULift.{u} (Fin r) → ℤ}
    (hy : SplitTorus.dotPairing ((T.rootDatum hH).root α) y = 2)
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
      (T.baseChange (AlgebraicClosure k)).surjective)
    (h : ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd =
      χ - SplitTorus.dotPairing χ y • (T.rootDatum hH).root α) :
    (T.rootDatum hH).coroot α = y := by
  have hy' : SplitTorus.dotPairing.flip y ((T.rootDatum hH).root α) = 2 :=
    (LinearMap.flip_apply ..).trans hy
  refine (LinearMap.IsPerfPair.bijective_right
    (SplitTorus.dotPairing (σ := ULift.{u} (Fin r)))).injective ?_
  rw [← T.coroot'_rootDatum_eq_of_mem_geometricWeylGroup hH α hy' (by
    rwa [mem_geometricWeylGroup, toCharacterAut_reflection_eq hy' h]), ← rootDatum_toLinearMap hH T]

/-- **The Weyl group over the algebraic closure is the Weyl group of the root datum.** -/
theorem weylGroup_baseChange_eq_map_weylGroup_rootDatum :
    BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective =
      (T.rootDatum hH).weylGroup.map (MulDistribMulAction.toMulAut (T.rootDatum hH).Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have hK := hH.baseChange (K := AlgebraicClosure k)
  have := hK.smooth
  have := hK.geometricallyConnected.connectedSpace
  obtain ⟨b⟩ := (T.rootDatum hH).nonempty_base_int
  exact BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) b
    ((T.nontrivialAdjointWeights_baseChange _).trans (T.range_ofAdd_rootDatum_root hH).symm)
    (T.toMulAut_reflection_rootDatum_mem_weylGroup_baseChange hH)

omit [CharZero k] in
private theorem weylGroup_le_weylGroup_baseChange :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
      BialgHom.weylGroup (T.baseChange (AlgebraicClosure k)).coordinateMap.hom
        (T.baseChange (AlgebraicClosure k)).surjective :=
  BialgHom.weylGroup_le_weylGroup_of_baseChange _ _ _
    (baseChange_coordinateMap_hom_one_tmul (AlgebraicClosure k) T)

/-- **The points normalizing the torus act through the Weyl group of the root datum**, over any
field of characteristic zero. -/
theorem weylGroup_le_map_weylGroup_rootDatum :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
      (T.rootDatum hH).weylGroup.map (MulDistribMulAction.toMulAut (T.rootDatum hH).Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
  T.weylGroup_le_weylGroup_baseChange.trans
    (T.weylGroup_baseChange_eq_map_weylGroup_rootDatum hH).le

/-- **The Weyl group of a maximal torus is the Weyl group of the root datum**, over an algebraically
closed field of characteristic zero. -/
theorem weylGroup_eq_map_weylGroup_rootDatum [IsAlgClosed k] :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective =
      (T.rootDatum hH).weylGroup.map (MulDistribMulAction.toMulAut (T.rootDatum hH).Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨b⟩ := (T.rootDatum hH).nonempty_base_int
  refine BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) b
    (T.range_ofAdd_rootDatum_root hH).symm fun α ↦ ?_
  -- The reflection found over `k` stays a reflection over the algebraic closure, so by uniqueness
  -- it is the reflection of the root datum.
  obtain ⟨y, hy, hw⟩ : ∃ y, ∃ hy : SplitTorus.dotPairing.flip y ((T.rootDatum hH).root α) = 2,
      toCharacterAut r (Module.reflection hy) ∈
        BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
    rw [rootDatum_root]
    exact T.exists_reflection_mem_weylGroup hH α.property
  have h := T.coroot'_rootDatum_eq_of_mem_geometricWeylGroup hH α hy
    (T.weylGroup_le_weylGroup_baseChange hw)
  rw [toMulAut_reflection_rootDatum]
  convert hw using 2
  ext1 χ
  rw [RootPairing.reflection_apply, Module.reflection_apply, h]

end

end TauCeti.SplitMaximalTorus
