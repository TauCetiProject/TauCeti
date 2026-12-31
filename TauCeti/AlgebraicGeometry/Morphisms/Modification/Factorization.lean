/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sober

/-!
# Modifications separating the contracted curves factor through

Let `p : W ⟶ X` be a modification, a proper birational morphism, from an integral scheme `W` of
dimension at most two whose local rings in codimension one are valuation rings, for instance a
normal, locally Noetherian one, and `q : Z ⟶ X` a modification from a normal, locally Noetherian,
integral scheme. The non-closed points `η` of `W` of codimension one over the centre of `p` are the
generic points of the curves that `p` contracts. If for each such `η` the canonical morphism
`Spec 𝒪_{W,η} ⟶ X` lifts to `Z` with a centre which is not a closed point, then `q` factors
through `p` (`AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_forall_lift_not_isClosed`).

## Implementation notes

Over the open `U = q⁻¹(iso locus of p)` the inverse of `p` gives a morphism `U ⟶ W` over `X`, and
the projection `fst : Γ ⟶ Z` of its graph closure `Γ ⊆ Z ×_X W` is a modification. It remains to
show that `fst` is an isomorphism, for then `fst⁻¹` followed by the projection to `W` is the
required morphism. Otherwise its centre contains a closed point `z`, whose fibre is infinite by
Zariski's main theorem, as `Z` is normal, so it contains a point `γ` which is not closed
(`AlgebraicGeometry.Scheme.Hom.exists_not_isClosed_of_mem_centre`). Let `w` be its image in `W`.

* If `w` is closed, the closed points `z` and `w` have residue fields finite over that of their
  common image in `X`, so the points of `Z ×_X W` over both form a discrete set
  (`AlgebraicGeometry.Scheme.Pullback.eq_of_specializes_of_fst_eq_of_snd_eq`). This contradicts
  the proper specialization from `γ` to a closed point of its closure.
* If `w` is not closed, it is one of the points `η` above, and the projection `snd : Γ ⟶ W`, also
  a modification, is an isomorphism near `w` since `𝒪_{W,w}` is a valuation ring. So
  `Spec 𝒪_{W,w} ⟶ W` lifts to `Γ` with closed point `γ`, and composing with `fst` gives a lift of
  `Spec 𝒪_{W,w} ⟶ X` to `Z` with centre the closed point `z`. Lifts along the modification `q` are
  unique, which contradicts the hypothesis.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_of_forall_lift_not_isClosed`: a modification of
  `X` which separates the curves contracted by a modification `p : W ⟶ X`, with `W` of dimension at
  most two and valuation rings as local rings in codimension one, factors through `p`.

## References

* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem V.5.5 (elimination of
  indeterminacy).
* [The Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R), factoring a
  modification of regular surfaces by point blowups.
-/

public section

noncomputable section

open CategoryTheory Limits IsLocalRing Order TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- In a graph closure over a closed point `z`, a proper specialization `γ ⤳ γ'` over `z` maps to
a point of `P` which is not closed: two points of `X ×_S P` over `z` and over the same closed
point of `P` do not specialize to one another. -/
private theorem not_isClosed_graphClosureSnd {X S P : Scheme.{u}} {f : X ⟶ S} {q : P ⟶ S}
    [LocallyOfFiniteType f] {U : X.Opens} {g : U.toScheme ⟶ P} {hg : g ≫ q = U.ι ≫ f}
    {γ γ' : graphClosure f q U g hg} (hsp : γ ⤳ γ') (hne : γ ≠ γ')
    (hz : IsClosed {graphClosureFst f q U g hg γ})
    (hγ' : graphClosureFst f q U g hg γ' = graphClosureFst f q U g hg γ) :
    ¬ IsClosed {graphClosureSnd f q U g hg γ} := fun hw ↦ by
  have hγ'w := (hsp.map (graphClosureSnd f q U g hg).continuous).mem_closed hw rfl
  refine hne ((opensGraph f q U g hg).imageι.isEmbedding.injective ?_)
  refine Scheme.Pullback.eq_of_specializes_of_fst_eq_of_snd_eq f q hz
    (hsp.map (Scheme.Hom.continuous _)) ?_ ?_ ?_
  · rw [← Scheme.Hom.comp_apply, ← graphClosureFst_def]
  · rw [← Scheme.Hom.comp_apply, ← graphClosureFst_def]; exact hγ'
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← graphClosureSnd_def]
    exact (Set.mem_singleton_iff.mp hγ'w).symm

attribute [local instance] specializationOrder

/-- Let `fst : Γ ⟶ Z` and `snd : Γ ⟶ W` satisfy `fst ≫ q = snd ≫ p`, where `snd` and `q` are
modifications and `W` is integral. If the local ring of `W` at the image `w` of a point `γ` is a
valuation ring, every lift `t` of `Spec 𝒪_{W,w} ⟶ X` along `q` has centre `fst γ`: since `snd` is an
isomorphism near `w`, the canonical morphism `Spec 𝒪_{W,w} ⟶ W` lifts to `Γ` with closed point `γ`,
and lifts along the modification `q` are unique. -/
private theorem apply_closedPoint_eq_of_comp_eq {X W Z Γ : Scheme.{u}} [IsReduced Γ]
    [IsIntegral W] {fst : Γ ⟶ Z} {snd : Γ ⟶ W} {p : W ⟶ X} {q : Z ⟶ X}
    [IsDominant p] [IsModification snd] [IsModification q]
    (hcomm : fst ≫ q = snd ≫ p) {γ : Γ} [ValuationRing (W.presheaf.stalk (snd γ))]
    {t : Spec (W.presheaf.stalk (snd γ)) ⟶ Z} (ht : t ≫ q = W.fromSpecStalk (snd γ) ≫ p) :
    t (closedPoint (W.presheaf.stalk (snd γ))) = fst γ := by
  let ℓ := snd.liftOfRangeSubsetIsoLocus (W.fromSpecStalk (snd γ)) (by
    rw [Scheme.range_fromSpecStalk]
    exact fun _ h ↦ h.mem_open snd.isoLocus.isOpen (snd.mem_isoLocus_of_valuationRing _))
  have hℓ : ℓ ≫ snd = W.fromSpecStalk (snd γ) := snd.liftOfRangeSubsetIsoLocus_comp _ _
  have hℓγ : ℓ (closedPoint _) = γ :=
    snd.liftOfRangeSubsetIsoLocus_apply_eq _ Scheme.fromSpecStalk_closedPoint.symm
  have : IsDominant ((ℓ ≫ fst) ≫ q) := by
    rw [Category.assoc, hcomm, reassoc_of% hℓ]; infer_instance
  have htℓ : ℓ ≫ fst = t :=
    IsModification.hom_ext q (by rw [Category.assoc, hcomm, reassoc_of% hℓ, ht])
  rw [← htℓ]
  exact (Scheme.Hom.comp_apply ℓ fst _).trans (congrArg fst hℓγ)

/-- **A modification separating the contracted curves factors through.** Let `p : W ⟶ X` be a
modification from an integral scheme of dimension at most two whose local rings in codimension one
are valuation rings, for instance a normal, locally Noetherian one, and `q : Z ⟶ X` a modification
from a normal locally Noetherian scheme, which is then integral as well. Suppose that for every
non-closed point `η` of codimension one in the exceptional locus of `p`, the morphism
`Spec 𝒪_{W,η} ⟶ X` lifts to `Z` with a centre which is not closed. Then `q` factors through `p`. -/
theorem Scheme.Hom.exists_comp_eq_of_forall_lift_not_isClosed {X W Z : Scheme.{u}}
    [IsIntegral W] [∀ w : CodimensionOnePoint W, ValuationRing (W.presheaf.stalk (w : W))]
    (hW : topologicalKrullDim W ≤ 2) (p : W ⟶ X) [IsModification p]
    [IsLocallyNoetherian Z] [IsNormalScheme Z] (q : Z ⟶ X) [IsModification q]
    (hq : ∀ η : W, η ∈ p.exceptionalLocus → coheight η = 1 → ¬ IsClosed ({η} : Set W) →
      ∃ t : Spec (W.presheaf.stalk η) ⟶ Z, t ≫ q = W.fromSpecStalk η ≫ p ∧
        ¬ IsClosed {t (closedPoint (W.presheaf.stalk η))}) :
    ∃ g : Z ⟶ W, g ≫ p = q := by
  -- `X` is irreducible as the image of `W`, and `Z` is integral: it is reduced, being normal, and
  -- birational to `X`.
  have : IrreducibleSpace X := p.surjective.irreducibleSpace p.continuous
  have := (IsModification.birational q).irreducibleSpace
  have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  -- The inverse of `p` over its iso locus, pulled back to `Z`, and its graph closure `Γ`.
  let U : Z.Opens := q ⁻¹ᵁ p.isoLocus
  let g : U.toScheme ⟶ W := p.liftOfRangeSubsetIsoLocus (U.ι ≫ q) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply, SetLike.mem_coe, ← Scheme.Hom.mem_preimage, ← SetLike.mem_coe,
      ← Scheme.Opens.range_ι]
    exact Set.mem_range_self x)
  have hg : g ≫ p = U.ι ≫ q := p.liftOfRangeSubsetIsoLocus_comp _ _
  have := isModification_graphClosureFst (f := q) (q := p) (hg := hg)
    (IsModification.dense_preimage inferInstance (IsModification.dense_isoLocus p))
  set fst := graphClosureFst q p U g hg
  set snd := graphClosureSnd q p U g hg
  have hcomm : fst ≫ q = snd ≫ p := graphClosureFst_comp q p U g hg
  suffices IsIso fst from ⟨inv fst ≫ snd, by rw [Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]⟩
  have : IsLocallyNoetherian (graphClosure q p U g hg) :=
    LocallyOfFiniteType.isLocallyNoetherian fst
  rw [← Scheme.Hom.centre_eq_empty_iff]
  by_contra hne
  -- Over a closed point `z` of the centre of `fst` lies a point `γ` which is not closed; it
  -- specializes properly to a closed point `γ'`, also over `z`.
  obtain ⟨z₀, hz₀⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨z, hz₀z, hzcl⟩ := Scheme.exists_specializes_closedPoint z₀
  have hz : z ∈ fst.centre := hz₀z.mem_closed fst.isClosed_centre hz₀
  obtain ⟨γ, rfl, hγ⟩ := fst.exists_not_isClosed_of_mem_centre hz
  obtain ⟨γ', hsp, hγ'cl⟩ := Scheme.exists_specializes_closedPoint γ
  -- The image `w` of `γ` in `W` is not closed and lies over the centre of `p`.
  have hw := not_isClosed_graphClosureSnd hsp (fun h ↦ hγ (h ▸ hγ'cl)) hzcl
    ((hsp.map fst.continuous).mem_closed hzcl rfl)
  have hwc : snd γ ∈ p.exceptionalLocus := by
    refine p.mem_exceptionalLocus_iff_mem_centre.mpr (by_contra fun h ↦ ?_)
    have hU : fst γ ∈ U := q.mem_preimage.mpr (by
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
      exact p.mem_isoLocus_iff_notMem_centre.mpr h)
    exact fst.mem_isoLocus_iff_notMem_centre.mp ((fst.le_isoLocus_iff.mpr inferInstance) hU) hz
  -- So `w` has codimension one: it is neither the generic point nor of codimension two.
  have hgen : genericPoints W ⊆ p ⁻¹ᵁ p.isoLocus := fun ξ hξ ↦
    Scheme.eq_genericPoint_of_isMax (isMax_iff_mem_genericPoints.mpr hξ) ▸
      p.map_genericPoint_mem_isoLocus p
  have hcoh1 : coheight (snd γ) = 1 :=
    le_antisymm (Order.le_of_lt_add_one (lt_of_not_ge fun h ↦
      hw (isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight (n := 2) hW
        (by exact_mod_cast h))))
      (p.one_le_coheight_of_mem_exceptionalLocus_of_genericPoints_subset hgen hwc)
  obtain ⟨t, ht, htcl⟩ := hq _ hwc hcoh1 hw
  have : IsModification (snd ≫ p) := by rw [← hcomm]; infer_instance
  have := IsModification.of_comp snd p
  let w : CodimensionOnePoint W := ⟨snd γ, hcoh1⟩
  have : ValuationRing (W.presheaf.stalk (snd γ)) :=
    inferInstanceAs (ValuationRing (W.presheaf.stalk (w : W)))
  exact htcl ((apply_closedPoint_eq_of_comp_eq hcomm ht).symm ▸ hzcl)

end AlgebraicGeometry
