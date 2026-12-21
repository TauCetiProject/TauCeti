/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Tower.Valuation
import TauCeti.AlgebraicGeometry.Fibers.MorphismProperties
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.GraphClosure
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Finite

/-!
# Modifications of regular surfaces are dominated by point blowups

Let `X` be a regular Noetherian integral scheme of dimension at most two and `p : W ⟶ X` a
modification, a proper birational morphism, from a normal scheme `W` of dimension at most two.
Then a finite sequence of blowups of `X` in closed points, each regular of dimension two, maps to
`W` over `X`: there are a regular point tower `T` over `X` and a morphism `g` from its top to `W`
with `g ≫ p = T.toBase`
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`). This is the
elimination of the indeterminacy of the inverse rational map from `X` to `W` by quadratic
transformations (Zariski). Applied to the projection to `X` of a normal model dominating two
regular proper models of a curve over a discrete valuation ring, it gives their common resolution
(`TauCeti.Model.exists_isProper_isRegular_nonempty_hom`).

## Implementation notes

The modification `p` is an isomorphism away from finitely many closed points of `X`, its centre.
The points `η` of `W` of codimension one over the centre are the generic points of the curves that
`p` contracts. They are finitely many, since each is the generic point of an irreducible component
of the closed set `p⁻¹(centre)`, and each has a discrete valuation ring as local ring because `W` is
normal. One regular point tower `T : Z ⟶ X` separates all of them: the canonical morphism
`Spec 𝒪_{W,η} ⟶ X` lifts to `Z` with a centre which is not a closed point
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_forall_lift_not_isClosed_of_specializes`,
with finiteness from `IsClosed.finite_setOf_coheight_eq_one`).

Over the open `U = T⁻¹(iso locus of p)` the inverse of `p` gives a morphism `U ⟶ W` over `X`, and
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
  a modification, is an isomorphism near `w` since `W` is normal. So `Spec 𝒪_{W,w} ⟶ W` lifts to
  `Γ` with closed point `γ`, and composing with `fst` gives a lift of `Spec 𝒪_{W,w} ⟶ X` to `Z`
  with centre the closed point `z`. Lifts along the modification `T` are unique, which contradicts
  the choice of `T`.

## Main results

* `AlgebraicGeometry.Scheme.Pullback.eq_of_specializes_of_fst_eq_of_snd_eq`: over a closed point
  `z` of `Z`, with `Z` locally of finite type over `X`, two points of `Z ×_X W` with the same image
  in `W` are equal as soon as one specializes to the other.
* `AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`: a modification of a
  regular Noetherian surface by a normal scheme of dimension at most two is dominated by a regular
  point tower.

## References

* O. Zariski, *The reduction of the singularities of an algebraic surface*, Ann. of Math. (2) 40
  (1939), 639–689.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem V.5.5 (elimination of
  indeterminacy) and Corollary V.5.4.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Chapter 9
  (birational morphisms of regular fibred surfaces and their factorization).
* [The Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R), factoring a
  modification of regular surfaces by point blowups.
-/

public section

noncomputable section

open CategoryTheory Limits IsLocalRing Order TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- **Points of a fibre product over two closed points do not specialize to one another.** Let
`a : Z ⟶ X` be locally of finite type and `z` a closed point of `Z`. Two points of `Z ×_X W` over
`z` with the same image in `W` are equal as soon as one specializes to the other: the fibre of
`Z ×_X W` over `z` is locally quasi-finite over `W`
(`AlgebraicGeometry.Scheme.Hom.locallyQuasiFinite_fiberι_comp_pullbackSnd`), so its fibres over
the points of `W` are discrete. -/
theorem Scheme.Pullback.eq_of_specializes_of_fst_eq_of_snd_eq {X Z W : Scheme.{u}} (a : Z ⟶ X)
    (b : W ⟶ X) [LocallyOfFiniteType a] {z : Z} (hz : IsClosed ({z} : Set Z))
    {u v : ↥(pullback a b)} (huv : u ⤳ v) (hu : pullback.fst a b u = z)
    (hv : pullback.fst a b v = z) (hs : pullback.snd a b u = pullback.snd a b v) : u = v := by
  have := a.locallyQuasiFinite_fiberι_comp_pullbackSnd b hz
  -- Lift `u` and `v` to the fibre over `z`, where the specialization persists, as the fibre
  -- embeds; there they lie in a discrete fibre of the locally quasi-finite map to `W`.
  obtain ⟨u', rfl⟩ : u ∈ Set.range ((pullback.fst a b).fiberι z) := by
    rw [Scheme.Hom.range_fiberι]; exact hu
  obtain ⟨v', rfl⟩ : v ∈ Set.range ((pullback.fst a b).fiberι z) := by
    rw [Scheme.Hom.range_fiberι]; exact hv
  let φ := (pullback.fst a b).fiberι z ≫ pullback.snd a b
  exact congrArg _ ((φ.isDiscrete_preimage_singleton (φ v')).eq_of_specializes
    (((pullback.fst a b).fiberι z).isEmbedding.toIsInducing.specializes_iff.mp huv)
    (by simpa [φ] using hs) rfl)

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
modifications and `W` is normal. At a point `γ` whose image `w` in `W` has codimension one, every
lift `t` of `Spec 𝒪_{W,w} ⟶ X` along `q` has centre `fst γ`: since `snd` is an isomorphism near
`w`, the canonical morphism `Spec 𝒪_{W,w} ⟶ W` lifts to `Γ` with closed point `γ`, and lifts
along the modification `q` are unique. -/
private theorem apply_closedPoint_eq_of_comp_eq {X W Z Γ : Scheme.{u}} [IsReduced Γ]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W] {fst : Γ ⟶ Z} {snd : Γ ⟶ W}
    {p : W ⟶ X} {q : Z ⟶ X} [IsDominant p] [IsModification snd] [IsModification q]
    (hcomm : fst ≫ q = snd ≫ p) {γ : Γ} (hγ : coheight (snd γ) = 1)
    {t : Spec (W.presheaf.stalk (snd γ)) ⟶ Z} (ht : t ≫ q = W.fromSpecStalk (snd γ) ≫ p) :
    t (closedPoint (W.presheaf.stalk (snd γ))) = fst γ := by
  obtain ⟨ℓ, hℓ, hℓγ⟩ :=
    snd.exists_comp_eq_fromSpecStalk_of_mem_isoLocus (snd.mem_isoLocus_of_coheight_eq_one hγ)
  have : IsDominant ((ℓ ≫ fst) ≫ q) := by
    rw [Category.assoc, hcomm, reassoc_of% hℓ]; infer_instance
  have htℓ : ℓ ≫ fst = t :=
    IsModification.hom_ext q (by rw [Category.assoc, hcomm, reassoc_of% hℓ, ht])
  rw [← htℓ]
  exact (Scheme.Hom.comp_apply ℓ fst _).trans (congrArg fst hℓγ)

/-- **A modification separating the contracted curves factors through.** Let `p : W ⟶ X` be a
modification from a normal scheme of dimension at most two and `q : Z ⟶ X` a modification from a
normal Noetherian integral scheme. Suppose that for every non-closed point `η` of codimension one
of `W` over the centre of `p`, the morphism `Spec 𝒪_{W,η} ⟶ X` lifts to `Z` with a centre which
is not closed. Then `q` factors through `p`. -/
private theorem exists_comp_eq_of_forall_lift_not_isClosed {X W Z : Scheme.{u}} [IsIntegral X]
    [IsIntegral W] [IsNoetherian W] [IsNormalScheme W] (hW : topologicalKrullDim W ≤ 2)
    (p : W ⟶ X) [IsModification p] [IsIntegral Z] [IsNoetherian Z] [IsNormalScheme Z]
    (q : Z ⟶ X) [IsModification q]
    (hq : ∀ η : W, p η ∈ p.centre → coheight η = 1 → ¬ IsClosed ({η} : Set W) →
      ∃ t : Spec (W.presheaf.stalk η) ⟶ Z, t ≫ q = W.fromSpecStalk η ≫ p ∧
        ¬ IsClosed {t (closedPoint (W.presheaf.stalk η))}) :
    ∃ g : Z ⟶ W, g ≫ p = q := by
  -- The inverse of `p` over its iso locus, pulled back to `Z`, and its graph closure `Γ`.
  let U : Z.Opens := q ⁻¹ᵁ p.isoLocus
  let g : U.toScheme ⟶ W := q ∣_ p.isoLocus ≫ inv (p ∣_ p.isoLocus) ≫ (p ⁻¹ᵁ p.isoLocus).ι
  have hg : g ≫ p = U.ι ≫ q := by
    simp only [g, Category.assoc]
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  have := isModification_graphClosureFst (f := q) (q := p) (hg := hg)
    (IsModification.dense_preimage inferInstance (IsModification.dense_isoLocus p))
  set fst := graphClosureFst q p U g hg
  set snd := graphClosureSnd q p U g hg
  have hcomm : fst ≫ q = snd ≫ p := graphClosureFst_comp q p U g hg
  suffices IsIso fst from ⟨inv fst ≫ snd, by rw [Category.assoc, ← hcomm, IsIso.inv_hom_id_assoc]⟩
  have : IsNoetherian (graphClosure q p U g hg) := isNoetherian_of_finiteType fst
  rw [← Scheme.Hom.centre_eq_empty_iff]
  by_contra hne
  -- Over a closed point `z` of the centre of `fst` lies a point `γ` which is not closed; it
  -- specializes properly to a closed point `γ'`, also over `z`.
  obtain ⟨z, hz, hzcl⟩ :=
    fst.isClosed_centre.exists_closed_singleton (Set.ne_empty_iff_nonempty.mp hne)
  obtain ⟨γ, rfl, hγ⟩ := fst.exists_not_isClosed_of_mem_centre hz
  obtain ⟨γ', hγ'γ, hγ'cl⟩ := isClosed_closure.exists_closed_singleton
    ⟨γ, subset_closure (Set.mem_singleton γ)⟩
  have hsp : γ ⤳ γ' := specializes_iff_mem_closure.mpr hγ'γ
  -- The image `w` of `γ` in `W` is not closed and lies over the centre of `p`.
  have hw := not_isClosed_graphClosureSnd hsp (fun h ↦ hγ (h ▸ hγ'cl)) hzcl
    ((hsp.map fst.continuous).mem_closed hzcl rfl)
  have hwc : p (snd γ) ∈ p.centre := by
    by_contra h
    -- Membership in `U` is by definition membership of the image in the iso locus of `p`.
    have hU : fst γ ∈ U := show q (fst γ) ∈ p.isoLocus by
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
      exact p.mem_isoLocus_iff_notMem_centre.mpr h
    exact fst.mem_isoLocus_iff_notMem_centre.mp ((fst.le_isoLocus_iff.mpr inferInstance) hU) hz
  -- So `w` has codimension one: it is neither the generic point nor of codimension two.
  have hcoh1 : coheight (snd γ) = 1 := by
    have : Nonempty p.isoLocus := (IsModification.dense_isoLocus p).nonempty.to_subtype
    have hgen : snd γ ≠ genericPoint W := fun h ↦ p.mem_isoLocus_iff_notMem_centre.mp
      (by rw [h, p.genericPoint_eq_of_isDominant]; exact Scheme.genericPoint_mem p.isoLocus) hwc
    refine le_antisymm (Order.le_of_lt_add_one (lt_of_not_ge fun h ↦
      hw (isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight (n := 2) hW
        (by exact_mod_cast h)))) ?_
    exact Order.one_le_iff_pos.mpr (coheight_pos.mpr (not_isMax_iff.mpr
      ⟨_, lt_of_le_of_ne (genericPoint_specializes _) hgen⟩))
  obtain ⟨t, ht, htcl⟩ := hq _ hwc hcoh1 hw
  have : IsModification (snd ≫ p) := by rw [← hcomm]; infer_instance
  have := IsModification.of_comp snd p
  exact htcl ((apply_closedPoint_eq_of_comp_eq hcomm hcoh1 ht).symm ▸ hzcl)

/-- **Modifications of regular surfaces are dominated by point blowups** (Zariski). Let `X` be a
regular Noetherian integral scheme of dimension at most two and `p : W ⟶ X` a modification from a
normal scheme of dimension at most two. Then there are a tower `T` of blowups of `X` at closed
points at which the current scheme is regular of dimension two, and a morphism `g` from the top of
`T` to `W` with `g ≫ p = T.toBase`. -/
theorem Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase {X W : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] [IsRegular X] (hX : topologicalKrullDim X ≤ 2) [IsNormalScheme W]
    (hW : topologicalKrullDim W ≤ 2) (p : W ⟶ X) [IsModification p] :
    ∃ (n : ℕ) (Z : Scheme.{u}) (T : BlowupTower X n Z) (g : Z ⟶ W),
      BlowupTower.IsRegularPointTower X T ∧ g ≫ p = T.toBase := by
  have := (IsModification.birational p).irreducibleSpace
  have : IsIntegral W := isIntegral_of_irreducibleSpace_of_isReduced W
  have : IsNoetherian W := isNoetherian_of_finiteType p
  -- The curves contracted by `p`: the points of codimension one over the centre of `p`, finitely
  -- many as the generic point of `W` lies over the iso locus.
  have hSfin : {η ∈ p ⁻¹' p.centre | coheight η = 1}.Finite := by
    have : Nonempty p.isoLocus := (IsModification.dense_isoLocus p).nonempty.to_subtype
    refine (p.isClosed_centre.preimage p.continuous).finite_setOf_coheight_eq_one
      (p.mem_isoLocus_iff_notMem_centre.mp ?_)
    rw [p.genericPoint_eq_of_isDominant]
    exact Scheme.genericPoint_mem p.isoLocus
  -- One regular point tower `T` separates the non-closed ones.
  obtain ⟨n, Z, T, hT, hlift⟩ :=
    p.exists_isRegularPointTower_forall_lift_not_isClosed_of_specializes
      (S := {η ∈ p ⁻¹' p.centre | coheight η = 1 ∧ ¬ IsClosed ({η} : Set W)})
      (hSfin.subset fun η hη ↦ ⟨hη.1, hη.2.1⟩)
      (fun η hη ↦ IsNormalScheme.isDiscreteValuationRing_stalk η hη.2.1)
      (fun η hη ↦ by
        obtain ⟨y, hy, hycl⟩ := isClosed_closure.exists_closed_singleton
          ⟨η, subset_closure (Set.mem_singleton η)⟩
        refine ⟨y, specializes_iff_mem_closure.mpr hy, fun h ↦ hη.2.2 (h ▸ hycl), ?_⟩
        exact ((specializes_iff_mem_closure.mpr hy).map p.continuous).mem_closed
          (p.centre_subset_closedPoints hX hη.1) rfl)
      (fun _ _ ↦ inferInstance) (fun η hη ↦ p.ringKrullDim_stalk_eq_two_of_mem_centre hX hη.1)
  have := hT.isIntegral
  have := hT.isRegular
  have := hT.isModification_toBase
  have : IsNoetherian Z := isNoetherian_of_finiteType T.toBase
  obtain ⟨g, hg⟩ := exists_comp_eq_of_forall_lift_not_isClosed hW p T.toBase
    fun η hη h1 hcl ↦ hlift η ⟨hη, h1, hcl⟩
  exact ⟨n, Z, T, g, hT, hg⟩

end AlgebraicGeometry
