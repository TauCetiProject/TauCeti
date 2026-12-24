/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.RationalLocalization
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.FiniteEtale
import TauCeti.RingTheory.Huber.ModuleTopology.EtaleCancellation

/-!
# Cancellation for finite étale morphisms of adic spaces

If `h ≫ q` and `q` are finite étale morphisms of adic spaces, then so is `h`
(`TauCeti.AdicSpace.IsFiniteEtale.of_comp`). In particular every morphism over `X` between finite
étale adic spaces over `X` is finite étale. No sheafiness is assumed beyond that the three spaces
are adic spaces.

Around every point of `X` there is an affinoid open over which both `q` and `h ≫ q` are `Spa` of
finite étale morphisms of Huber pairs: a chart of `q` contained in a chart of `h ≫ q`, cut down to
a rational subset of the latter, which is then a rational subset of both. Over it `h` is `Spa` of a
morphism of Huber pairs, and cancellation holds for those
(`TauCeti.Huber.Pair.Hom.IsFiniteEtale.of_comp`).

## Main results

* `TauCeti.AdicSpace.IsFiniteEtale.of_comp`: cancellation for finite étale morphisms.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 7, Proposition 7.5.2(3).
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

universe u

variable {X Y Z : AdicSpace.{u}}

/-- Let `k : Spa(A₁, A₁⁺) ⟶ Spa(A₂, A₂⁺)` be an open immersion of affinoids with `A₂` a Tate ring.
Every point `y` of the source lies in the image of an open immersion `g` from an affinoid whose
image is a rational subset of `Spa(A₁, A₁⁺)` and also, after composition with `k`, one of
`Spa(A₂, A₂⁺)`. -/
private theorem exists_range_eq_and_range_comp_eq {A₁ A₂ : Type u} [CommRing A₁] [UniformSpace A₁]
    [IsUniformAddGroup A₁] [IsTopologicalRing A₁] [IsHuberRing A₁] [CompleteSpace A₁] [T2Space A₁]
    [CommRing A₂] [UniformSpace A₂] [IsUniformAddGroup A₂] [IsTopologicalRing A₂] [IsTateRing A₂]
    [CompleteSpace A₂] [T2Space A₂] {S₁ : Pair A₁} {S₂ : Pair A₂}
    (h₁ : IsSheafyForEveryPresentation S₁.plus) (h₂ : IsSheafyForEveryPresentation S₂.plus)
    (k : ofPair S₁ h₁ ⟶ ofPair S₂ h₂) [hk : PreAdicSpace.IsOpenImmersion k.hom]
    (y : (ofPair S₁ h₁).obj) :
    ∃ (R : Type u) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsHuberRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (U : Pair R) (hU : IsSheafyForEveryPresentation U.plus) (g : ofPair U hU ⟶ ofPair S₁ h₁)
      (F₁ : Finset A₁) (s₁ : A₁) (F₂ : Finset A₂) (s₂ : A₂),
      PreAdicSpace.IsOpenImmersion g.hom ∧ y ∈ Set.range g.hom.base ∧
        IsOpen (Ideal.span (F₁ : Set A₁) : Set A₁) ∧ Set.range g.hom.base =
          ofPairHomeomorph S₁ h₁ ⁻¹' (spaBasicOpen S₁.plus F₁ s₁ : Set (spa S₁.plus)) ∧
        IsOpen (Ideal.span (F₂ : Set A₂) : Set A₂) ∧ Set.range (g ≫ k).hom.base =
          ofPairHomeomorph S₂ h₂ ⁻¹' (spaBasicOpen S₂.plus F₂ s₂ : Set (spa S₂.plus)) := by
  classical
  -- a rational subset `R(F/s)` of the target inside the image of `k`, and its preimage under `k`
  obtain ⟨F, s, hF, hyF, hFk⟩ := exists_mem_spaBasicOpen_subset_opens h₂
    (O := ⟨_, hk.base_open.isOpen_range⟩) (x := k.hom.base y) ⟨y, rfl⟩
  let ψ := ofPairHomEquiv h₂ h₁ k
  have hF' : IsOpen (Ideal.span ((F.image ψ.toRingHom : Finset A₁) : Set A₁) : Set A₁) := by
    rw [Finset.coe_image, ← Ideal.map_span]
    exact IsTateRing.isOpen_map_of_isOpen ψ.toRingHom hF
  have hpre : ofPairHomeomorph S₁ h₁ ⁻¹'
      (spaBasicOpen S₁.plus (F.image ψ.toRingHom) (ψ.toRingHom s) : Set _) =
      k.hom.base ⁻¹' (ofPairHomeomorph S₂ h₂ ⁻¹' (spaBasicOpen S₂.plus F s : Set _)) := by
    ext w
    rw [← comapOfPair_ofPairHomEquiv h₂ h₁ k, Set.mem_preimage, Set.mem_preimage, Set.mem_preimage,
      ofPairHomeomorph_comapOfPair_apply, SetLike.mem_coe, SetLike.mem_coe, mem_spaBasicOpen,
      mem_spaBasicOpen]
    exact (Set.ext_iff.mp (Pair.Hom.spaComap_preimage_rationalSubset ψ F s) _).symm
  obtain ⟨R, _, _, _, _, _, _, _, U, hU, g, hg, hrange⟩ :=
    exists_ofPair_isOpenImmersion_range_eq h₁ hF'
  refine ⟨R, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, U, hU, g, _, _, F, s, hg, ?_, hF', hrange, hF, ?_⟩
  · rw [hrange, hpre]
    exact hyF
  · rw [comp_hom_base, Set.range_comp, hrange, hpre, Set.image_preimage_eq_of_subset hFk]

/-- **Two finite étale morphisms with the same target have common affinoid charts.** Around every
point `x` of `X` there is an affinoid open `l` over which `q : Z ⟶ X` and `p : Y ⟶ X` are both `Spa`
of finite étale morphisms of Huber pairs. -/
private theorem IsFiniteEtale.exists_common_chart {q : Z ⟶ X} {p : Y ⟶ X} (hq : IsFiniteEtale q)
    (hp : IsFiniteEtale p) (x : X.obj) :
    ∃ (d : IsFiniteEtale.OfPairData.{u}) (a : ofPair d.sourcePair d.isSheafySource ⟶ Z)
      (l : ofPair d.targetPair d.isSheafyTarget ⟶ X) (E : Type u) (_ : CommRing E)
      (_ : UniformSpace E) (_ : IsUniformAddGroup E) (_ : IsTopologicalRing E)
      (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E) (W : Pair E)
      (hW : IsSheafyForEveryPresentation W.plus) (j : Pair.Hom d.targetPair W)
      (b : ofPair W hW ⟶ Y), PreAdicSpace.IsOpenImmersion l.hom ∧ x ∈ Set.range l.hom.base ∧
        IsPullback a (comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom) q l ∧
        j.IsFiniteEtale ∧ IsPullback b (comapOfPair d.isSheafyTarget hW j) p l := by
  -- a chart `l₁` of `q` contained in a chart `l₂` of `p`
  obtain ⟨d₂, a₂, l₂, hl₂, hx₂, -, h₂⟩ :=
    hp.exists_isPullback_comapOfPair_of_mem_opens (O := ⊤) (s := x) trivial
  obtain ⟨d₁, a₁, l₁, hl₁, ⟨y, rfl⟩, hl, h₁⟩ :=
    hq.exists_isPullback_comapOfPair_of_mem_opens (O := ⟨_, hl₂.base_open.isOpen_range⟩) hx₂
  let k := liftOfIsOpenImmersion l₂ l₁ hl
  have hk : k ≫ l₂ = l₁ := liftOfIsOpenImmersion_fac _ _ _
  -- an affinoid `R` around `y` which is a rational subset both of `l₁` and of `l₂`
  obtain ⟨R, _, _, _, _, _, _, _, U, hU, g, F₁, s₁, F₂, s₂, hg, ⟨w, rfl⟩, hF₁, hr₁, hF₂, hr₂⟩ :=
    exists_range_eq_and_range_comp_eq d₁.isSheafyTarget d₂.isSheafyTarget k y
  obtain ⟨E₁, _, _, _, _, _, _, _, W₁, hW₁, φ₁, b₁, hφ₁, hb₁⟩ :=
    exists_isPullback_comapOfPair_of_isFiniteEtale_of_range_eq d₁.isSheafyTarget d₁.isSheafySource
      hU d₁.isFiniteEtale g hF₁ hr₁
  obtain ⟨E₂, _, _, _, _, _, _, _, W₂, hW₂, φ₂, b₂, hφ₂, hb₂⟩ :=
    exists_isPullback_comapOfPair_of_isFiniteEtale_of_range_eq d₂.isSheafyTarget d₂.isSheafySource
      hU d₂.isFiniteEtale (g ≫ k) hF₂ hr₂
  have : IsTateRing R := .of_continuous (φ := (ofPairHomEquiv d₁.isSheafyTarget hU g).toRingHom)
    (ofPairHomEquiv d₁.isSheafyTarget hU g).continuous_toRingHom
  have : IsTateRing E₁ := .of_continuous (φ := φ₁.toRingHom) φ₁.continuous_toRingHom
  refine ⟨⟨R, U, hU, E₁, W₁, hW₁, φ₁, hφ₁⟩, b₁ ≫ a₁, g ≫ l₁, E₂, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, W₂,
    hW₂, φ₂, b₂ ≫ a₂, inferInstance, ?_, hb₁.paste_horiz h₁, hφ₂, ?_⟩
  · exact ⟨w, comp_hom_base_apply g l₁ w⟩
  · rw [← hk, ← Category.assoc]
    exact hb₂.paste_horiz h₂

/-- **Cancellation for finite étale morphisms** (*Berkeley lectures*, Proposition 7.5.2(3)). If
`q : Z ⟶ X` and `h ≫ q : Y ⟶ X` are finite étale, then `h : Y ⟶ Z` is finite étale. -/
theorem IsFiniteEtale.of_comp {h : Y ⟶ Z} {q : Z ⟶ X} (hhq : IsFiniteEtale (h ≫ q))
    (hq : IsFiniteEtale q) : IsFiniteEtale h := by
  refine .of_forall_exists_isPullback fun z ↦ ?_
  obtain ⟨d, a, l, E, _, _, _, _, _, _, _, W, hW, j, b, hl, ⟨x, hx⟩, ha, hj, hb⟩ :=
    hq.exists_common_chart hhq (q.hom.base z)
  -- over the chart, `h` is `Spa` of a morphism `ψ` of Huber pairs
  let h₀ := ha.lift (b ≫ h) (comapOfPair d.isSheafyTarget hW j) (by simpa using hb.w)
  have hh₀ : h₀ ≫ a = b ≫ h := ha.lift_fst _ _ _
  have hh₀' : h₀ ≫ comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom =
      comapOfPair d.isSheafyTarget hW j := ha.lift_snd _ _ _
  let ψ := ofPairHomEquiv d.isSheafySource hW h₀
  have hψ : ψ.comp d.pairHom = j := by
    simpa [ψ] using congrArg (ofPairHomEquiv d.isSheafyTarget hW) hh₀'
  have hψe : ψ.IsFiniteEtale := .of_comp d.isFiniteEtale.etale (hψ ▸ hj)
  have hao : PreAdicSpace.IsOpenImmersion a.hom := isOpenImmersion_fst_of_isPullback ha
  have hz : z ∈ Set.range a.hom.base := by
    rw [← ha.isoPullback_hom_fst, comp_hom_base,
      (isHomeomorph_hom_base_of_isIso ha.isoPullback.hom).surjective.range_comp,
      range_pullback_fst_of_isOpenImmersion_right]
    exact ⟨x, hx⟩
  rw [← hh₀'] at hb
  refine ⟨_, _, b, h₀, a, hao, hz, (IsPullback.of_right hb.flip hh₀ ha.flip).flip, ?_⟩
  rw [← comapOfPair_ofPairHomEquiv d.isSheafySource hW h₀]
  exact isFiniteEtale_comapOfPair _ _ _ hψe

end TauCeti.AdicSpace
