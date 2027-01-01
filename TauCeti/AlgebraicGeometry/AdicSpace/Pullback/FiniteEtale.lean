/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.RationalLocalization
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy
import TauCeti.RingTheory.Huber.ModuleTopology.EtaleCancellation
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteEtale

/-!
# Base change of finite étale morphisms of adic spaces

Let `f : X ⟶ S` be a finite étale morphism of adic spaces and `g : Y ⟶ S` any morphism with `Y`
locally stably sheafy. The fibre product `X ×_S Y` exists, and its projection to `Y` is finite
étale. No adicness of `g` is assumed: `S` is analytic, so `g` is adic automatically.

On affinoids the fibre product is given by an uncompleted tensor product. If `f` is `Spa` of a
finite `A`-algebra `B` and `Y = Spa(C, C⁺)`, then `X ×_S Y = Spa(C ⊗[A] B, (C ⊗[A] B)⁺)`, where
`C ⊗[A] B` carries its natural topology over `C` and the plus ring is the integral closure of the
image of `C⁺`. This formula holds when `A` and `C` are complete and Hausdorff, `B` and `C ⊗[A] B`
are Hausdorff for their natural topologies, and the Huber pairs that occur are sheafy
(`TauCeti.AdicSpace.isPullback_comapOfPair_finiteAlgebra`). Pasting it
with a chart square of `f` (`CategoryTheory.IsPullback.paste_horiz`, then
`CategoryTheory.IsPullback.of_right'`) identifies the preimage of an affinoid open of `Y` lying
over the chart.

The global statement is deduced from charts on the target: around `y : Y` one picks a finite étale
chart of `f` at `g y` and a stably sheafy affinoid open neighbourhood of `y` lying over it.

Base change along an open immersion `g` needs no hypothesis on `Y`: locally `Y` is then a rational
subset `R(T/s)` of a chart `Spa(A, A⁺)` of `S`, and `C ⊗[A] B` with `C = A⟨T/s⟩` is sheafy as a
rational localization of the sheafy ring `B`
(`TauCeti.Huber.IsCompletedPushout.isSheafyForEveryPresentation_of_rationalLocalizationPair`).

## Main results

* `TauCeti.AdicSpace.exists_isFiniteEtale_isPullback_comapOfPair`: the base change of a finite étale
  morphism of affinoids over a complete Hausdorff Tate ring along a stably sheafy affinoid is `Spa`
  of a finite étale morphism.
* `TauCeti.AdicSpace.exists_isPullback_comapOfPair_of_isFiniteEtale`: the base change of a finite
  étale morphism of affinoids along a stably sheafy affinoid is finite étale.
* `TauCeti.AdicSpace.IsLocallyStablySheafy.exists_isPullback_comapOfPair_of_isFiniteEtale`: if `Y`
  is locally stably sheafy, every point of `Y` over the base `Spa(A, A⁺)` of a finite étale chart
  lies in the image of an open immersion `V ⟶ Y` such that the base change of the chart along `V` is
  finite étale.
* `TauCeti.AdicSpace.exists_isPullback_comapOfPair_of_isFiniteEtale_of_range_eq`: the base change
  of a finite étale morphism of affinoids to a rational subset of the target is again `Spa` of a
  finite étale morphism of Huber pairs.
* `TauCeti.AdicSpace.IsFiniteEtale.exists_isPullback_comapOfPair_of_mem_opens`: finite étale
  morphisms have arbitrarily small affinoid charts.
* `TauCeti.AdicSpace.IsFiniteEtale.hasPullback`: existence of the fibre product.
* `TauCeti.AdicSpace.IsFiniteEtale.of_isPullback`: finite étale morphisms are stable under base
  change to a locally stably sheafy adic space.
* `TauCeti.AdicSpace.IsFiniteEtale.of_isPullback_of_isOpenImmersion`,
  `TauCeti.AdicSpace.IsFiniteEtale.restrictPreimage`: finite étale morphisms are stable under base
  change along open immersions, and restrict to opens of the target.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Definition 8.2.16 and the following base-extension assertion.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §7, Lemma 7.3.
-/

public section

open CategoryTheory Limits TopologicalSpace
open scoped TensorProduct

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum

universe u

/-! ### Affinoid fibre products -/

section Affinoid

variable {A B C : Type u}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T2Space A]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [IsHuberRing C]
  [CompleteSpace C] [T2Space C]
  [CommRing B]

/-- Affinoid base change of a finite étale morphism `φ` along `ψ`, when the completed pushout of `φ`
and `ψ` is known to be sheafy. The hypothesis `hsheafy` may use that the base change of `φ` is again
finite étale. -/
private theorem exists_isPullback_comapOfPair_of_isFiniteEtale_of_isSheafy [IsTateRing A]
    [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B}
    {R : Pair C} (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus) (hR : IsSheafyForEveryPresentation R.plus)
    {φ : Pair.Hom S T} (hφ : φ.IsFiniteEtale) (ψ : Pair.Hom S R)
    (hsheafy : ∀ {E : Type u} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
      [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T2Space E] {W : Pair E}
      {i : Pair.Hom T W} {j : Pair.Hom R W}, IsCompletedPushout φ ψ i j → j.IsFiniteEtale →
        IsSheafyForEveryPresentation W.plus) :
    ∃ (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (W : Pair E) (hW : IsSheafyForEveryPresentation W.plus) (j : Pair.Hom R W)
      (a : ofPair W hW ⟶ ofPair T hT), j.IsFiniteEtale ∧
        IsPullback a (comapOfPair hR hW j) (comapOfPair hS hT φ) (comapOfPair hS hR ψ) := by
  have : IsTateRing C := IsTateRing.of_continuous (φ := ψ.toRingHom) ψ.continuous_toRingHom
  -- `φ` and `ψ` are the structure maps of algebras, and `(T, φ)` is the Huber pair of `B`
  obtain ⟨_, hφA⟩ : ∃ _ : Algebra A B, φ.toRingHom = algebraMap A B :=
    ⟨φ.toRingHom.toAlgebra, (RingHom.algebraMap_toAlgebra _).symm⟩
  obtain ⟨_, hψA⟩ : ∃ _ : Algebra A C, ψ.toRingHom = algebraMap A C :=
    ⟨ψ.toRingHom.toAlgebra, (RingHom.algebraMap_toAlgebra _).symm⟩
  have : T2Space B := hφ.completeSpace_and_t2Space.2
  obtain ⟨_, _, _, rfl⟩ := (Pair.Hom.isFiniteEtale_iff_exists_eq_finiteAlgebra hφA).mp hφ
  obtain rfl : φ = Pair.finiteAlgebra.algebraHom S B :=
    Pair.Hom.ext (hφA.trans (Pair.finiteAlgebra.algebraHom_toRingHom S B).symm)
  -- the finite étale `C`-algebra `C ⊗[A] B` with its natural topology
  let : TopologicalSpace (C ⊗[A] B) := moduleTopology C (C ⊗[A] B)
  have : IsModuleTopology C (C ⊗[A] B) := ⟨rfl⟩
  have : IsTopologicalRing (C ⊗[A] B) := IsModuleTopology.isTopologicalRing C _
  have : IsHuberRing (C ⊗[A] B) := IsHuberRing.of_isModuleTopology (A := C)
  have hj := Pair.finiteAlgebra.isFiniteEtale_algebraHom R (C ⊗[A] B)
  let : UniformSpace (C ⊗[A] B) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (C ⊗[A] B) := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := hj.completeSpace_and_t2Space
  have hpush := Pair.finiteAlgebra.isCompletedPushout (B := B) ψ hψA
  have hV := hsheafy hpush hj
  exact ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, _, hV, _, _, hj,
    isPullback_comapOfPair_finiteAlgebra ψ hψA hS hR hT hV⟩

/-- **Affinoid base change of finite étale morphisms along a stably sheafy affinoid.** Over a
complete Hausdorff Tate ring `A`, let `φ : (A, A⁺) → (B, B⁺)` be a finite étale morphism of sheafy
pairs and `ψ : (A, A⁺) → (C, C⁺)` a morphism to a sheafy pair with `C` complete, Hausdorff and
stably sheafy. Then the base change of `Spa(φ)` along `Spa(ψ)` is `Spa` of a finite étale morphism
out of `(C, C⁺)`. -/
theorem exists_isFiniteEtale_isPullback_comapOfPair [IsTateRing A] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B} {R : Pair C}
    (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus) (hR : IsSheafyForEveryPresentation R.plus)
    (hC : IsStablySheafyRing.{u, u} C) {φ : Pair.Hom S T} (hφ : φ.IsFiniteEtale)
    (ψ : Pair.Hom S R) :
    ∃ (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (W : Pair E) (hW : IsSheafyForEveryPresentation W.plus) (j : Pair.Hom R W)
      (a : ofPair W hW ⟶ ofPair T hT), j.IsFiniteEtale ∧
        IsPullback a (comapOfPair hR hW j) (comapOfPair hS hT φ) (comapOfPair hS hR ψ) := by
  have : IsTateRing C := IsTateRing.of_continuous (φ := ψ.toRingHom) ψ.continuous_toRingHom
  exact exists_isPullback_comapOfPair_of_isFiniteEtale_of_isSheafy hS hT hR hφ ψ
    fun {_ _ _ _ _ _ _ _ W _ _} _ hj ↦
      (hC.of_isTopologicallyFiniteType
        hj.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom
        ).isSheafyRing.isSheafyForEveryPresentation W.isRingOfIntegralElements

/-- The base change of `Spa(φ)`, for `φ` a finite étale morphism of sheafy pairs over a complete
Hausdorff Tate ring, along a morphism from `Spa(C, C⁺)`, for `C` complete, Hausdorff and stably
sheafy, exists, and its projection to `Spa(C, C⁺)` is finite étale. See
`exists_isFiniteEtale_isPullback_comapOfPair` for its description as an affinoid. -/
theorem exists_isPullback_comapOfPair_of_isFiniteEtale [IsTateRing A] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B} {R : Pair C}
    (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus) (hR : IsSheafyForEveryPresentation R.plus)
    (hC : IsStablySheafyRing.{u, u} C) {φ : Pair.Hom S T} (hφ : φ.IsFiniteEtale)
    (ψ : Pair.Hom S R) :
    ∃ (E : AdicSpace.{u}) (a : E ⟶ ofPair T hT) (b : E ⟶ ofPair R hR),
      IsPullback a b (comapOfPair hS hT φ) (comapOfPair hS hR ψ) ∧ IsFiniteEtale b := by
  have : IsTateRing C := IsTateRing.of_continuous (φ := ψ.toRingHom) ψ.continuous_toRingHom
  obtain ⟨_, _, _, _, _, _, _, _, W, hW, j, a, hj, ha⟩ :=
    exists_isFiniteEtale_isPullback_comapOfPair hS hT hR hC hφ ψ
  exact ⟨_, a, _, ha, isFiniteEtale_comapOfPair hR hW j hj⟩

/-- **Finite étale morphisms of affinoids restrict to rational subsets of the target.** Over a
complete Hausdorff Tate ring `A`, let `φ : (A, A⁺) → (B, B⁺)` be a finite étale morphism of sheafy
Huber pairs, and let `g : Spa(R, R⁺) ⟶ Spa(A, A⁺)` be an open immersion of affinoids whose image is
a rational subset. Then the base change of `Spa(φ)` along `g` is `Spa` of a finite étale morphism
out of `(R, R⁺)`. No stable sheafiness is assumed. -/
theorem exists_isPullback_comapOfPair_of_isFiniteEtale_of_range_eq [IsTateRing A]
    [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B}
    {R : Pair C} (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus) (hR : IsSheafyForEveryPresentation R.plus)
    {φ : Pair.Hom S T} (hφ : φ.IsFiniteEtale) (g : ofPair R hR ⟶ ofPair S hS)
    [PreAdicSpace.IsOpenImmersion g.hom] {F : Finset A} {s : A}
    (hF : IsOpen (Ideal.span (F : Set A) : Set A))
    (hg : Set.range g.hom.base =
      ofPairHomeomorph S hS ⁻¹' (spaBasicOpen S.plus F s : Set (spa S.plus))) :
    ∃ (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (W : Pair E) (hW : IsSheafyForEveryPresentation W.plus) (j : Pair.Hom R W)
      (a : ofPair W hW ⟶ ofPair T hT), j.IsFiniteEtale ∧
        IsPullback a (comapOfPair hR hW j) (comapOfPair hS hT φ) g := by
  classical
  obtain ⟨P, hP, -⟩ := hS.exists_compatible_isSheaf
  let L := Localization.Away s
  have hden := P.hasDenominatorPower_of_isOpen_span F s L hF
  let := P.locUniformSpace F s L hden
  have := P.isUniformAddGroup_locUniformSpace F s L hden
  have := P.isTopologicalRing_locUniformSpace F s L hden
  have := P.isHuberRing_completion_locTopology F s L hden
  have hloc := isSheafyForEveryPresentation_rationalLocalizationPair P S hP F s L hden hF hS
  let g₀ := comapOfPair hS hloc (P.toCompletionLocHom S hP F s L hden)
  have hg₀ : PreAdicSpace.IsOpenImmersion g₀.hom :=
    isOpenImmersion_comapOfPair_toCompletionLocHom P S hP F s L hden hF hS hloc
  have hrange : Set.range g₀.hom.base = Set.range g.hom.base :=
    (range_comapOfPair_toCompletionLocHom P S hP F s L hden hS hloc).trans hg.symm
  have hFB : IsOpen (Ideal.span ((F.image φ.toRingHom : Finset B) : Set B) : Set B) := by
    rw [Finset.coe_image, ← Ideal.map_span]
    exact IsTateRing.isOpen_map_of_isOpen φ.toRingHom hF
  obtain ⟨E, _, _, _, _, _, _, _, W, hW, j, a, hj, ha⟩ :=
    exists_isPullback_comapOfPair_of_isFiniteEtale_of_isSheafy
      hS hT hloc hφ (P.toCompletionLocHom S hP F s L hden) fun h _ ↦
        h.isSheafyForEveryPresentation_of_rationalLocalizationPair hT φ P hP F s L hden hFB
  -- `g` and the rational localization `g₀` differ by an isomorphism of affinoids `e`
  let e : ofPair _ hloc ≅ ofPair R hR :=
    ObjectProperty.isoMk PreAdicSpace.isAdic
      (PreAdicSpace.IsOpenImmersion.isoOfRangeEq g₀.hom g.hom hrange)
  have he : e.hom ≫ g = g₀ :=
    ObjectProperty.hom_ext _ (PreAdicSpace.IsOpenImmersion.isoOfRangeEq_hom_comp _ _ hrange)
  let σ := ofPairHomEquiv hR hloc e.hom
  have hσ : σ.IsFiniteEtale := Pair.Hom.isFiniteEtale_of_comp_eq_id_of_comp_eq_id
    (ψ := ofPairHomEquiv hloc hR e.inv)
    (by rw [← ofPairHomEquiv_comp, e.inv_hom_id, ofPairHomEquiv_id])
    (by rw [← ofPairHomEquiv_comp, e.hom_inv_id, ofPairHomEquiv_id])
  refine ⟨E, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, W, hW, j.comp σ, a, hj.comp hσ, ?_⟩
  refine ha.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) ?_ (by simp) ?_
  · rw [comapOfPair_comp hR hloc hW, comapOfPair_ofPairHomEquiv, Iso.refl_hom, Category.id_comp]
  · exact (Category.comp_id _).trans he.symm

end Affinoid

variable {X Y Z S : AdicSpace.{u}}

/-! ### Charts -/

/-- **Base change of a finite étale chart along a locally stably sheafy adic space.** Let
`i : Spa(A, A⁺) ⟶ S` be an open immersion from a complete Hausdorff Tate affinoid, `φ` a finite
étale morphism out of `(A, A⁺)`, and `g : Y ⟶ S` a morphism with `Y` locally stably sheafy. Every
`y : Y` with `g y` in the image of `i` lies in the image of an open immersion `k : V ⟶ Y` with
`k ≫ g = l ≫ i` for some `l`, such that the base change of `Spa(φ)` along `l` exists and its
projection to `V` is finite étale. -/
theorem IsLocallyStablySheafy.exists_isPullback_comapOfPair_of_isFiniteEtale
    {A B : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] {P : Pair A} {Q : Pair B}
    (hP : IsSheafyForEveryPresentation P.plus) (hQ : IsSheafyForEveryPresentation Q.plus)
    {φ : Pair.Hom P Q} (hφ : φ.IsFiniteEtale) {i : ofPair P hP ⟶ S}
    [PreAdicSpace.IsOpenImmersion i.hom] {g : Y ⟶ S} (hY : Y.IsLocallyStablySheafy) {y : Y.obj}
    (hy : g.hom.base y ∈ Set.range i.hom.base) :
    ∃ (V : AdicSpace.{u}) (k : V ⟶ Y) (l : V ⟶ ofPair P hP), PreAdicSpace.IsOpenImmersion k.hom ∧
      y ∈ Set.range k.hom.base ∧ l ≫ i = k ≫ g ∧
      ∃ (E : AdicSpace.{u}) (a : E ⟶ ofPair Q hQ) (b : E ⟶ V),
        IsPullback a b (comapOfPair hP hQ φ) l ∧ IsFiniteEtale b := by
  obtain ⟨C, _, _, _, _, _, _, _, hC, R, hR, k, hk, hyk, hkU⟩ :=
    hY.exists_ofPair_isOpenImmersion (y := y)
      (U := (Opens.map g.hom.base).obj
        ⟨_, ‹PreAdicSpace.IsOpenImmersion i.hom›.base_open.isOpen_range⟩) hy
  have hrange : Set.range (k ≫ g).hom.base ⊆ Set.range i.hom.base := by
    rintro _ ⟨v, rfl⟩
    rw [comp_hom_base_apply]
    exact hkU ⟨v, rfl⟩
  obtain ⟨E, a, b, hE, hb⟩ :=
    AdicSpace.exists_isPullback_comapOfPair_of_isFiniteEtale hP hQ hR hC hφ
      (ofPairHomEquiv hP hR (liftOfIsOpenImmersion i (k ≫ g) hrange))
  rw [comapOfPair_ofPairHomEquiv] at hE
  exact ⟨_, k, _, hk, hyk, liftOfIsOpenImmersion_fac _ _ _, E, a, b, hE, hb⟩

/-! ### Global base change -/

variable {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- **Existence of the base change of a finite étale morphism.** If `f : X ⟶ S` is finite étale and
`Y` is locally stably sheafy, then `X ×_S Y` exists for every `g : Y ⟶ S`. -/
theorem IsFiniteEtale.hasPullback (hf : IsFiniteEtale f) (g : Y ⟶ S)
    (hY : Y.IsLocallyStablySheafy) : HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left_of_isAnalytic g
    hf.isFinite.locallyOfFiniteType.locallyOfWeaklyFiniteType hf.isAnalytic_target hY

/-- **Finite étale morphisms are stable under base change** (Kedlaya–Liu, after Definition 8.2.16)
to a locally stably sheafy adic space `Y`. -/
theorem IsFiniteEtale.of_isPullback (hs : IsPullback p q f g) (hf : IsFiniteEtale f)
    (hY : Y.IsLocallyStablySheafy) : IsFiniteEtale q := by
  refine .of_forall_exists_isPullback fun y ↦ ?_
  obtain ⟨c⟩ := hf.exists_ofPair_chart (g.hom.base y)
  obtain ⟨j, i, hi, hyi, hc⟩ := c.exists_isPullback
  obtain ⟨V, k, l, hk, hyk, hl, E, a, b, hE, hb⟩ :=
    hY.exists_isPullback_comapOfPair_of_isFiniteEtale c.data.isSheafyTarget
      c.data.isSheafySource c.data.isFiniteEtale hyi
  -- `E` is the base change of `f` along `l ≫ i = k ≫ g`, hence that of `q` along `k`
  have hbig : IsPullback (a ≫ j) b f (k ≫ g) := hl ▸ hE.paste_horiz hc
  exact ⟨V, E, _, b, k, hk, hyk, .of_right' hbig hs, hb⟩

/-- Finite étale morphisms are stable under base change on the left leg of a pullback square. -/
theorem IsFiniteEtale.of_isPullback_flip (hs : IsPullback p q f g) (hg : IsFiniteEtale g)
    (hX : X.IsLocallyStablySheafy) : IsFiniteEtale p :=
  .of_isPullback hs.flip hg hX

/-- The second projection of `X ×_S Y` is finite étale when `X ⟶ S` is and `Y` is locally stably
sheafy. -/
theorem IsFiniteEtale.pullback_snd [HasPullback f g] (hf : IsFiniteEtale f)
    (hY : Y.IsLocallyStablySheafy) : IsFiniteEtale (pullback.snd f g) :=
  .of_isPullback (.of_hasPullback f g) hf hY

/-- The first projection of `X ×_S Y` is finite étale when `Y ⟶ S` is and `X` is locally stably
sheafy. -/
theorem IsFiniteEtale.pullback_fst [HasPullback f g] (hg : IsFiniteEtale g)
    (hX : X.IsLocallyStablySheafy) : IsFiniteEtale (pullback.fst f g) :=
  .of_isPullback_flip (.of_hasPullback f g) hg hX

/-! ### Base change along open immersions -/

/-- **Finite étale morphisms have arbitrarily small affinoid charts.** If `f : X ⟶ S` is finite
étale, every neighbourhood `O` of a point `s` of `S` contains the image of an open immersion `l`
from an affinoid along which the base change of `f` is `Spa` of a finite étale morphism of Huber
pairs. -/
theorem IsFiniteEtale.exists_isPullback_comapOfPair_of_mem_opens (hf : IsFiniteEtale f)
    {O : Opens S.obj} {s : S.obj} (hs : s ∈ O) :
    ∃ (d : IsFiniteEtale.OfPairData.{u}) (a : ofPair d.sourcePair d.isSheafySource ⟶ X)
      (l : ofPair d.targetPair d.isSheafyTarget ⟶ S), PreAdicSpace.IsOpenImmersion l.hom ∧
        s ∈ Set.range l.hom.base ∧ Set.range l.hom.base ⊆ O ∧
        IsPullback a (comapOfPair d.isSheafyTarget d.isSheafySource d.pairHom) f l := by
  obtain ⟨c⟩ := hf.exists_ofPair_chart s
  obtain ⟨j, i, hi, ⟨x, hx⟩, hc⟩ := c.exists_isPullback
  obtain ⟨F, t, hF, hxF, hFO⟩ := exists_mem_spaBasicOpen_subset_opens c.data.isSheafyTarget
    (O := (Opens.map i.hom.base).obj O) (x := x)
    (Opens.mem_map.mpr (by rwa [hx]))
  obtain ⟨R, _, _, _, _, _, _, _, U, hU, g, hg, hrange⟩ :=
    exists_ofPair_isOpenImmersion_range_eq c.data.isSheafyTarget hF
  obtain ⟨E, _, _, _, _, _, _, _, W, hW, φ, a, hφ, ha⟩ :=
    exists_isPullback_comapOfPair_of_isFiniteEtale_of_range_eq c.data.isSheafyTarget
      c.data.isSheafySource hU c.data.isFiniteEtale g hF hrange
  have : IsTateRing R :=
    .of_continuous (φ := (ofPairHomEquiv c.data.isSheafyTarget hU g).toRingHom)
      (ofPairHomEquiv c.data.isSheafyTarget hU g).continuous_toRingHom
  have : IsTateRing E := .of_continuous (φ := φ.toRingHom) φ.continuous_toRingHom
  refine ⟨⟨R, U, hU, E, W, hW, φ, hφ⟩, a ≫ j, g ≫ i, inferInstance, ?_, ?_, ha.paste_horiz hc⟩
  · obtain ⟨y, rfl⟩ : x ∈ Set.range g.hom.base := hrange ▸ hxF
    exact ⟨y, (comp_hom_base_apply g i y).trans hx⟩
  · rintro _ ⟨y, rfl⟩
    rw [comp_hom_base_apply]
    exact hFO (hrange ▸ ⟨y, rfl⟩)

/-- **Finite étale morphisms are stable under base change along open immersions.** Unlike
`IsFiniteEtale.of_isPullback`, this assumes no stable sheafiness. -/
theorem IsFiniteEtale.of_isPullback_of_isOpenImmersion (hs : IsPullback p q f g)
    (hf : IsFiniteEtale f) [PreAdicSpace.IsOpenImmersion g.hom] : IsFiniteEtale q := by
  refine .of_forall_exists_isPullback fun y ↦ ?_
  obtain ⟨d, a, l, hl, ⟨v, hv⟩, hlg, hd⟩ := hf.exists_isPullback_comapOfPair_of_mem_opens
    (O := ⟨_, ‹PreAdicSpace.IsOpenImmersion g.hom›.base_open.isOpen_range⟩)
    (s := g.hom.base y) ⟨y, rfl⟩
  -- the chart `l` of `S` is contained in `Y`, so it is also a chart of `Y`
  let k := liftOfIsOpenImmersion g l hlg
  have hk : k ≫ g = l := liftOfIsOpenImmersion_fac _ _ _
  have hky : k.hom.base v = y :=
    ‹PreAdicSpace.IsOpenImmersion g.hom›.base_open.injective <| by
      rw [← comp_hom_base_apply, hk, hv]
  rw [← hk] at hd
  exact ⟨_, _, _, _, k, inferInstance, ⟨v, hky⟩, .of_right' hd hs,
    isFiniteEtale_comapOfPair _ _ _ d.isFiniteEtale⟩

/-- **Finite étale morphisms restrict to opens of the target.** -/
theorem IsFiniteEtale.restrictPreimage (hf : IsFiniteEtale f) (V : Opens S.obj) :
    IsFiniteEtale (AdicSpace.restrictPreimage f V) :=
  hf.of_isPullback_of_isOpenImmersion (isPullback_restrictPreimage f V).flip

end TauCeti.AdicSpace

