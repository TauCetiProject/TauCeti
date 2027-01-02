/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Hom
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Acceptable

/-!
# Bounded straight classes along a morphism of root data

Let `f : P.Hom Q` be a morphism of root data which carries the simple roots of a base `b` to those
of a base `c`. For example, `Q` is the root datum of `G'` and `P` that of `G`, for a central
extension `G' → G` of unramified reductive groups. Let a compact group `Γ` act smoothly on `P` and
`Q` through the powers of an element `φ`, which preserves the bases, and let the coweight map be
equivariant. Then the map `N₂ ⋊ W(Q) → N ⋊ W(P)` of Iwahori–Weyl groups is compatible with the
conjugations `τ` and `σ` by `φ`.

Let `y` be a cocharacter of `Q`, with image `f(y)` in `P`. The main result says that the straight
classes bounded by `y` (`RootPairing.Base.acceptableStraightClasses`) correspond bijectively to
those bounded by `f(y)`. So every straight class bounded by `f(y)` has exactly one lift which is
bounded by `y`, although the coweight map need be neither injective nor surjective.

The injectivity follows from the bijection of the acceptable Newton points, because a bounded
straight class is determined by its Newton point. For the surjectivity, a straight element `g`
bounded by `f(y)` is conjugated by an element `u` of length zero. Since `φ` preserves the base, `σ`
preserves lengths. So the `σ`-conjugate `u g σ(u)⁻¹` is at most as long as `g` and is again
straight, and for a suitable `u` it comes from `N₂ ⋊ W(Q)`.

## Main results

* `RootPairing.Hom.exists_isStraight_mk_extendedAffineWeylGroupMap_eq`: if `σ` does not increase
  lengths, a straight class whose Kottwitz class is that of `f(y)` lifts to the class of a straight
  element with translation part `y` modulo the coroot lattice.
* `RootPairing.Hom.bijOn_acceptableStraightClasses`: **the straight classes bounded by `y` and by
  `f(y)` correspond bijectively.**

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  Lemma 3.16 (lifting bounded classes along a z-extension).
* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5 (the
  bijection of `B(G, μ)` with the corresponding set for the adjoint group).
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §3 (straight conjugacy classes).
-/

public section

open Function MonoidHom Representation Set TauCeti

namespace RootPairing.Hom

variable {ι ι₂ M N M₂ N₂ Γ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂} [Finite ι] (f : P.Hom Q)
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {τ : Q.extendedAffineWeylGroup →* Q.extendedAffineWeylGroup}
  [Finite ι₂] [DecidableEq ι] [DecidableEq ι₂] [P.IsReduced] [Q.IsReduced]
  [Module.Free ℤ N] [Module.Finite ℤ N] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]
  [Fintype P.rationalRootSystem.Component] [Fintype Q.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] [DecidableEq Q.rationalRootSystem.Component]
  {b : P.Base} {c : Q.Base}

/-- **Lifting a straight class.** Let `g` be a straight element of `N ⋊ W(P)` whose Kottwitz class
is that of the image of a cocharacter `y` of `Q`. Then there is a straight element `w` of
`N₂ ⋊ W(Q)` with translation part `y` modulo the coroot lattice whose image is `σ`-conjugate to `g`.
In particular, `w` and `y` have the same Kottwitz class. Here `f` carries simple roots to simple
roots, `Γ` acts on `P` through the powers of `φ`, the endomorphism `σ` acts on translation parts
modulo the coroot lattice as `φ` and does not increase lengths, and the map of Iwahori–Weyl groups
intertwines `τ` and `σ`. -/
theorem exists_isStraight_mk_extendedAffineWeylGroupMap_eq [Monoid Γ] {μ : Γ →* P.Aut}
    {φ : Γ} (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hσ : ∀ g, (σ g).val 0 - (μ φ).coweightEquiv.symm (g.val 0) ∈ P.corootSpan ℤ)
    (hlσ : ∀ g, b.iwahoriWeylLength (σ g) ≤ b.iwahoriWeylLength g)
    (hστ : ∀ w, f.extendedAffineWeylGroupMap (τ w) = σ (f.extendedAffineWeylGroupMap w))
    {g : P.extendedAffineWeylGroup} {y : N₂} (hs : σ.IsStraight b.iwahoriWeylLength g)
    (hg : P.hodgeSharp μ (g.val 0) = P.hodgeSharp μ (f.coweightMap y)) :
    ∃ w, τ.IsStraight c.iwahoriWeylLength w ∧ w.val 0 - y ∈ Q.corootSpan ℤ ∧
      TwistedConjClasses.mk σ (f.extendedAffineWeylGroupMap w) = TwistedConjClasses.mk σ g := by
  obtain ⟨z, hz⟩ := f.exists_forall_exists_extendedAffineWeylGroupMap_eq hφ hσ hg
  -- Conjugate by the element `u` of length zero with the class of `z`.
  obtain ⟨u, hu, huz⟩ := (P.bijOn_quotientMk_apply_zero_componentAlcoveStabilizer b).surjOn
    (mem_univ (Submodule.Quotient.mk z))
  obtain ⟨w, hw, hwy⟩ := hz u ((Submodule.Quotient.eq _).mp huz)
  have hu0 := (b.iwahoriWeylLength_eq_zero_iff u).mpr hu
  have hσu : b.iwahoriWeylLength (σ u)⁻¹ = 0 := by
    rw [b.iwahoriWeylLength_inv]
    exact Nat.eq_zero_of_le_zero (hu0 ▸ hlσ u)
  refine ⟨w, ?_, hwy, by rw [hw, TwistedConjClasses.mk_mul_mul_inv]⟩
  rw [← f.isStraight_extendedAffineWeylGroupMap_iff hbase hστ, hw]
  refine hs.of_length_le b.iwahoriWeylLength_mul_le hlσ ?_
  rw [b.iwahoriWeylLength_mul_of_right_eq_zero _ hσu, b.iwahoriWeylLength_mul_of_left_eq_zero hu0]

variable [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  {μ : Γ →* P.Aut} {μ' : Γ →* Q.Aut} {φ : Γ} [IsSmooth (P.dualGaloisRepresentation μ)]
  [IsSmooth (Q.dualGaloisRepresentation μ')] [P.flip.IsReduced] [Q.flip.IsReduced]
  [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M₂] [Module.Finite ℤ M₂]

/-- **Bounded straight classes correspond bijectively along a morphism of root data.** For a
cocharacter `y` of `Q`, the map of Iwahori–Weyl groups induces a bijection from the straight classes
bounded by `y` to those bounded by its image in `P`. Here `f` carries simple roots to simple roots,
and the coweight map is equivariant for the actions of `Γ`. The group `Γ` acts on `P` and `Q`
through the powers of `φ`, which preserves the base of `Q`, and `σ` and `τ` are the actions of `φ`.
-/
theorem bijOn_acceptableStraightClasses
    (hf : ∀ γ, f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
      P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap)
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hφ' : ∀ γ, μ' γ ∈ Subgroup.zpowers (μ' φ))
    (hb' : μ' φ ∈ c.basedAut) (hσ : ∀ g, σ g = P.conjExtendedAffineWeylGroup (μ φ) g)
    (hτ : ∀ w, τ w = Q.conjExtendedAffineWeylGroup (μ' φ) w) (y : N₂) :
    BijOn (TwistedConjClasses.map _ (f.extendedAffineWeylGroupMap_comp_eq
        (f.coweightMap_comp_dualGaloisRepresentation_eq_iff.mp (hf φ)) hσ hτ))
      (c.acceptableStraightClasses μ' τ y) (b.acceptableStraightClasses μ σ (f.coweightMap y)) := by
  have hfφ := f.coweightMap_comp_dualGaloisRepresentation_eq_iff.mp (hf φ)
  have hcomp := f.extendedAffineWeylGroupMap_comp_eq hfφ hσ hτ
  have hστ (w) : f.extendedAffineWeylGroupMap (τ w) = σ (f.extendedAffineWeylGroupMap w) :=
    DFunLike.congr_fun hcomp w
  have hb := (f.mem_basedAut_iff hfφ hbase).mpr hb'
  have h := IsInnerFrobenius.of_eq_conjExtendedAffineWeylGroup
    (P.isOfFinOrder_of_isSmooth μ φ) hσ
  have h' := IsInnerFrobenius.of_eq_conjExtendedAffineWeylGroup
    (Q.isOfFinOrder_of_isSmooth μ' φ) hτ
  have hτ₀ := h'.map_apply_zero_sub_mem_corootSpan
  have hle {w : Q.extendedAffineWeylGroup} (hw : Q.hodgeSharp μ' (w.val 0) = Q.hodgeSharp μ' y) :=
    f.rootConeLE_dominantNewtonPoint_extendedAffineWeylGroupMap_iff hf hbase hφ' hτ₀ hστ
      (h'.exists_isNormTranslation w) hw
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨w, ⟨hs, hw, hν⟩, rfl⟩ := Base.mem_acceptableStraightClasses.mp hC
    rw [TwistedConjClasses.map_mk, Base.mk_mem_acceptableStraightClasses_iff h.mem_periodicPts
      h.extendedAffineWeylGroupToCoinvariants_map
      ((f.isStraight_extendedAffineWeylGroupMap_iff hbase hστ).mpr hs),
      extendedAffineWeylGroupMap_apply_zero]
    exact ⟨f.hodgeSharp_coweightMap_eq_of_hodgeSharp_eq hf hw, (hle hw).mpr hν⟩
  · -- The Newton points of the two classes have the same image, so they agree.
    have hinj := (f.bijOn_acceptableNewtonPoints hf hbase hφ' hτ₀ hστ hφ
      h.map_apply_zero_sub_mem_corootSpan h.mem_periodicPts h'.mem_periodicPts y).injOn.comp
      (Base.injOn_twistedConjClassesNewtonPoint_acceptableStraightClasses hb' hφ' hτ)
      (Base.mapsTo_twistedConjClassesNewtonPoint_acceptableStraightClasses h'.mem_periodicPts)
    have hν := f.baseChange_coweightMap_twistedConjClassesNewtonPoint hbase hcomp h.mem_periodicPts
      h'.mem_periodicPts
    exact fun C hC D hD hCD ↦ hinj hC hD <|
      (hν C).trans <| (congrArg _ hCD).trans (hν D).symm
  · intro C hC
    obtain ⟨g, ⟨hs, hg, hν⟩, rfl⟩ := Base.mem_acceptableStraightClasses.mp hC
    obtain ⟨w, hws, hwy, hwg⟩ := f.exists_isStraight_mk_extendedAffineWeylGroupMap_eq
      hbase hφ h.map_apply_zero_sub_mem_corootSpan
      (fun g ↦ by rw [hσ, b.iwahoriWeylLength_conjExtendedAffineWeylGroup hb]) hστ hs hg
    have hκ := Q.hodgeSharp_eq_of_sub_mem_corootSpan μ' hwy
    have hwν := congrArg (b.twistedConjClassesNewtonPoint h.mem_periodicPts) hwg
    rw [Base.twistedConjClassesNewtonPoint_mk, Base.twistedConjClassesNewtonPoint_mk] at hwν
    exact ⟨.mk τ w, (Base.mk_mem_acceptableStraightClasses_iff h'.mem_periodicPts
      h'.extendedAffineWeylGroupToCoinvariants_map hws).mpr
      ⟨hκ, (hle hκ).mp (hwν ▸ hν)⟩, (TwistedConjClasses.map_mk ..).trans hwg⟩

end RootPairing.Hom
