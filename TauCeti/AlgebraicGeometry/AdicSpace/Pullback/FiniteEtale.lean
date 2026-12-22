/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
public import TauCeti.RingTheory.Huber.TensorProduct.Finite.Pushout
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points
import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete

/-!
# Base change of finite étale morphisms of adic spaces

Let `f : X ⟶ S` be a finite étale morphism of adic spaces and `g : Y ⟶ S` any morphism with `Y`
locally stably sheafy. The fibre product `X ×_S Y` exists, and its projection to `Y` is finite
étale. No adicness of `g` is assumed: `S` is analytic, so `g` is adic automatically.

On affinoids the fibre product is given by an uncompleted tensor product. If `f` is `Spa` of a
finite `A`-algebra `B` and `Y = Spa(C, C⁺)`, then `X ×_S Y = Spa(C ⊗[A] B, (C ⊗[A] B)⁺)`, where
`C ⊗[A] B` carries its natural topology over `C` and the plus ring is the integral closure of the
image of `C⁺`. This formula needs only the sheafiness of the rings that occur in it.

The global statement is deduced from charts on the target: around `y : Y` one picks a finite étale
chart of `f` at `g y` and a stably sheafy affinoid open neighbourhood of `y` lying over it.

## Main results

* `TauCeti.AdicSpace.isPullback_comapOfPair_finiteAlgebra`: the affinoid formula.
* `TauCeti.AdicSpace.exists_isPullback_comapOfPair_finiteAlgebra`: the affinoid formula over charts
  of a fibre product square.
* `TauCeti.AdicSpace.IsFiniteEtale.hasPullback`: existence of the fibre product.
* `TauCeti.AdicSpace.IsFiniteEtale.of_isPullback`: finite étale morphisms are stable under base
  change to a locally stably sheafy adic space.
* `TauCeti.AdicSpace.IsFiniteEtale.of_forall_exists_isPullback`: being finite étale can be tested
  after base change to open immersions covering the target.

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

/-- **The affinoid formula for the base change of a finite morphism.** Let `B` be a finite
`A`-algebra and `f : (A, A⁺) → (C, C⁺)` a morphism of Huber pairs, where `A` and `C` are complete
and Hausdorff, and `B` and `C ⊗[A] B` are Hausdorff, hence complete, for their natural topologies
over `A` and `C`.
If the Huber pairs that occur are sheafy, then `Spa(C ⊗[A] B, (C ⊗[A] B)⁺)` is the fibre product of
`Spa(B, B⁺)` and `Spa(C, C⁺)` over `Spa(A, A⁺)`. The tensor product is not completed. -/
theorem isPullback_comapOfPair_finiteAlgebra [IsHuberRing A] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] [T2Space B] [Algebra A B] [Algebra A C]
    [Module.Finite A B] [IsModuleTopology A B] [TopologicalSpace (C ⊗[A] B)]
    [IsTopologicalRing (C ⊗[A] B)] [IsHuberRing (C ⊗[A] B)] [T2Space (C ⊗[A] B)]
    [IsModuleTopology C (C ⊗[A] B)] {S : Pair A} {T : Pair C}
    (f : Pair.Hom S T) (hf : f.toRingHom = algebraMap A C)
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (hB : IsSheafyForEveryPresentation (S.finiteAlgebra B).plus)
    (hE : IsSheafyForEveryPresentation (T.finiteAlgebra (C ⊗[A] B)).plus) :
    IsPullback (comapOfPair hB hE (Pair.finiteAlgebra.includeRight f hf))
      (comapOfPair hT hE (Pair.finiteAlgebra.algebraHom T (C ⊗[A] B)))
      (comapOfPair hS hB (Pair.finiteAlgebra.algebraHom S B)) (comapOfPair hS hT f) := by
  let : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  let : UniformSpace (C ⊗[A] B) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (C ⊗[A] B) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace B := (isNaturallyComplete_iff.mp <| isNaturallyComplete_iff_t2Space.mpr <|
    eq_moduleTopology A B ▸ ‹T2Space B›).1
  have : CompleteSpace (C ⊗[A] B) :=
    (isNaturallyComplete_iff.mp <| isNaturallyComplete_iff_t2Space.mpr <|
      eq_moduleTopology C (C ⊗[A] B) ▸ ‹T2Space (C ⊗[A] B)›).1
  exact isPullback_ofPair_of_isCompletedPushout hS hB hT hE
    (Pair.finiteAlgebra.isCompletedPushout f hf)

/-- **The affinoid formula over charts of a fibre product.** Let `IsPullback p q f g` be a fibre
product square in which `f` is modelled over `i : Spa(A, A⁺) ⟶ S` by the finite `A`-algebra `B`, and
let `k : Spa(C, C⁺) ⟶ Y` lie over `i` through a morphism of Huber pairs `φ : (A, A⁺) → (C, C⁺)`.
Then the base change of `q` along `k` is `Spa(C ⊗[A] B, (C ⊗[A] B)⁺) ⟶ Spa(C, C⁺)`. When `k` is an
open immersion this identifies the preimage under `q` of its image. -/
theorem exists_isPullback_comapOfPair_finiteAlgebra [IsHuberRing A] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] [T2Space B] [Algebra A B] [Algebra A C]
    [Module.Finite A B] [IsModuleTopology A B] [TopologicalSpace (C ⊗[A] B)]
    [IsTopologicalRing (C ⊗[A] B)] [IsHuberRing (C ⊗[A] B)] [T2Space (C ⊗[A] B)]
    [IsModuleTopology C (C ⊗[A] B)]
    {X Y Z X₀ : AdicSpace.{u}} {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ X₀} {g : Y ⟶ X₀}
    (hs : IsPullback p q f g) {S : Pair A} {T : Pair C}
    (φ : Pair.Hom S T) (hφ : φ.toRingHom = algebraMap A C)
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (hB : IsSheafyForEveryPresentation (S.finiteAlgebra B).plus)
    (hE : IsSheafyForEveryPresentation (T.finiteAlgebra (C ⊗[A] B)).plus)
    {j : ofPair (S.finiteAlgebra B) hB ⟶ X} {i : ofPair S hS ⟶ X₀}
    (hc : IsPullback j (comapOfPair hS hB (Pair.finiteAlgebra.algebraHom S B)) f i)
    {k : ofPair T hT ⟶ Y} (hk : comapOfPair hS hT φ ≫ i = k ≫ g) :
    ∃ m : ofPair (T.finiteAlgebra (C ⊗[A] B)) hE ⟶ Z,
      IsPullback m (comapOfPair hT hE (Pair.finiteAlgebra.algebraHom T (C ⊗[A] B))) q k :=
  have h := (isPullback_comapOfPair_finiteAlgebra φ hφ hS hT hB hE).paste_horiz hc
  ⟨_, .of_right' (hk ▸ h) hs⟩

/-- **Affinoid base change of finite étale morphisms along a stably sheafy affinoid.** Over a Tate
ring `A`, the base change of `Spa(φ)`, for `φ : (A, A⁺) → (B, B⁺)` finite étale, along any
`Spa(ψ) : Spa(C, C⁺) ⟶ Spa(A, A⁺)` with `C` stably sheafy is `Spa` of a finite étale morphism of
Huber pairs. The square is a fibre product, and compatible points of `Spa(B, B⁺)` and `Spa(C, C⁺)`
lift to it. -/
theorem exists_isPullback_comapOfPair_of_isFiniteEtale [IsTateRing A] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B} {R : Pair C}
    (hS : IsSheafyForEveryPresentation S.plus)
    (hT : IsSheafyForEveryPresentation T.plus) (hR : IsSheafyForEveryPresentation R.plus)
    (hC : IsStablySheafyRing.{u, u} C) {φ : Pair.Hom S T} (hφ : φ.IsFiniteEtale)
    (ψ : Pair.Hom S R) :
    ∃ (E : AdicSpace.{u}) (a : E ⟶ ofPair T hT) (b : E ⟶ ofPair R hR),
      IsPullback a b (comapOfPair hS hT φ) (comapOfPair hS hR ψ) ∧ IsFiniteEtale b ∧
        ∀ (x : (ofPair T hT).obj) (y : (ofPair R hR).obj),
          (comapOfPair hS hT φ).hom.base x = (comapOfPair hS hR ψ).hom.base y →
            ∃ z : E.obj, a.hom.base z = x ∧ b.hom.base z = y := by
  -- `B` is finite projective over `A`, hence complete and Hausdorff
  let : Algebra A B := φ.toRingHom.toAlgebra
  have : Module.Finite A B := hφ.finite
  have : Algebra.Etale A B := hφ.etale
  have : IsModuleTopology A B := hφ.isModuleTopology
  have : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  let : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := isNaturallyComplete_iff.mp (IsNaturallyComplete.of_projective (A := A) (M := B))
  have : IsTateRing C := IsTateRing.of_continuous (φ := ψ.toRingHom) ψ.continuous_toRingHom
  obtain ⟨E, _, _, _, _, _, _, _, V, i, j, hpush, hj⟩ := hφ.exists_isCompletedPushout ψ
  have hE : IsStablySheafyRing.{u, u} E :=
    .of_isTopologicallyFiniteType
      hj.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom hC
  have hV : IsSheafyForEveryPresentation V.plus :=
    hE.isSheafyRing.isSheafyForEveryPresentation V.isRingOfIntegralElements
  refine ⟨ofPair V hV, comapOfPair hT hV i, comapOfPair hR hV j,
    isPullback_ofPair_of_isCompletedPushout hS hT hR hV hpush,
    isFiniteEtale_comapOfPair hR hV j hj, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hzx, hzy⟩ := exists_spaPoint_of_isCompletedPushout hpush
    (ofPairHomeomorph T hT x) (ofPairHomeomorph R hR y) (by
      rw [← ofPairHomeomorph_comapOfPair_apply hS hT, ← ofPairHomeomorph_comapOfPair_apply hS hR,
        hxy])
  refine ⟨(ofPairHomeomorph V hV).symm z, (ofPairHomeomorph T hT).injective ?_,
    (ofPairHomeomorph R hR).injective ?_⟩
  · rw [ofPairHomeomorph_comapOfPair_apply, Homeomorph.apply_symm_apply, hzx]
  · rw [ofPairHomeomorph_comapOfPair_apply, Homeomorph.apply_symm_apply, hzy]

end Affinoid

variable {X Y Z S : AdicSpace.{u}}

/-! ### Charts -/

/-- **Stably sheafy affinoid neighbourhoods as open immersions.** Every neighbourhood `U` of a point
`y` of a locally stably sheafy adic space contains the image of an open immersion from `Spa(C, C⁺)`
through `y`, for a complete Hausdorff Huber pair `(C, C⁺)` with `C` stably sheafy. -/
theorem IsLocallyStablySheafy.exists_ofPair_isOpenImmersion (hY : Y.IsLocallyStablySheafy)
    {y : Y.obj} {U : Opens Y.obj} (hy : y ∈ U) :
    ∃ (C : Type u) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : CompleteSpace C) (_ : T2Space C) (_ : IsHuberRing C)
      (_ : IsStablySheafyRing.{u, u} C) (R : Pair C) (hR : IsSheafyForEveryPresentation R.plus)
      (i : ofPair R hR ⟶ Y), PreAdicSpace.IsOpenImmersion i.hom ∧
        y ∈ Set.range i.hom.base ∧ Set.range i.hom.base ⊆ U := by
  obtain ⟨W, hW, hyW, hWU⟩ := Opens.isBasis_iff_nbhd.mp hY.isBasis_stablySheafyAffinoidOpens hy
  obtain ⟨C, _, _, _, _, _, _, _, hC, R, P, hP, ⟨e₀⟩⟩ :=
    (isStablySheafyAffinoid_iff _).mp ((mem_propOpens_iff _).mp hW)
  have hR := hC.isSheafyRing.isSheafyForEveryPresentation R.isRingOfIntegralElements
  let e : ofPair R hR ≅ Y.restrict W :=
    ofPairIsoOfPresentation R hR P hP ≪≫ (ObjectProperty.isoMk PreAdicSpace.isAdic e₀).symm
  have hrange : Set.range (e.hom ≫ Y.ofRestrict W).hom.base = W := by
    rw [comp_hom_base, (isHomeomorph_hom_base_of_isIso e.hom).surjective.range_comp,
      range_ofRestrict]
  exact ⟨C, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hC, R, hR, e.hom ≫ Y.ofRestrict W, inferInstance,
    hrange.symm.subset hyW, hrange.trans_subset hWU⟩

/-- **A finite étale chart is a base-change square**: the morphism `Spa(φ)` modelling `f` over the
neighbourhood `c.V` is the base change of `f` along an open immersion through the given point. -/
theorem IsFiniteEtale.OfPairChart.exists_isPullback {f : X ⟶ Y} {y : Y.obj}
    (c : IsFiniteEtale.OfPairChart f y) :
    ∃ (j : ofPair c.data.sourcePair c.data.isSheafySource ⟶ X)
      (i : ofPair c.data.targetPair c.data.isSheafyTarget ⟶ Y),
      PreAdicSpace.IsOpenImmersion i.hom ∧ y ∈ Set.range i.hom.base ∧
        IsPullback j (comapOfPair c.data.isSheafyTarget c.data.isSheafySource c.data.pairHom)
          f i := by
  let eS : ofPair c.data.sourcePair c.data.isSheafySource ≅
      X.restrict ((Opens.map f.hom.base).obj c.V) :=
    (ObjectProperty.isoMk PreAdicSpace.isAdic c.sourceIso).symm
  let eT : ofPair c.data.targetPair c.data.isSheafyTarget ≅ Y.restrict c.V :=
    (ObjectProperty.isoMk PreAdicSpace.isAdic c.targetIso).symm
  have hrange : Set.range (eT.hom ≫ Y.ofRestrict c.V).hom.base = c.V := by
    rw [comp_hom_base, (isHomeomorph_hom_base_of_isIso eT.hom).surjective.range_comp,
      range_ofRestrict]
  have hrange' : Set.range (eS.hom ≫ X.ofRestrict _).hom.base = f.hom.base ⁻¹' c.V := by
    rw [comp_hom_base, (isHomeomorph_hom_base_of_isIso eS.hom).surjective.range_comp,
      range_ofRestrict, Opens.map_coe]
  refine ⟨eS.hom ≫ X.ofRestrict _, eT.hom ≫ Y.ofRestrict c.V, inferInstance,
    hrange.symm ▸ c.mem, (isPullback_of_isOpenImmersion _ _ _ _ ?_ ?_).flip⟩
  · ext1
    simp only [ObjectProperty.FullSubcategory.comp_hom, ofRestrict_hom, Category.assoc, eS, eT]
    simp [c.fac]
  · rw [hrange, hrange']

/-! ### Locality on the target -/

/-- **Being finite étale can be tested after base change to an open cover of the target.** If every
point of `Y` lies in the image of an open immersion along which the base change of `q : Z ⟶ Y` is
finite étale, then `q` is finite étale. -/
theorem IsFiniteEtale.of_forall_exists_isPullback {q : Z ⟶ Y}
    (h : ∀ y : Y.obj, ∃ (V W : AdicSpace.{u}) (j : W ⟶ Z) (q₀ : W ⟶ V) (i : V ⟶ Y),
      PreAdicSpace.IsOpenImmersion i.hom ∧ y ∈ Set.range i.hom.base ∧ IsPullback j q₀ q i ∧
        IsFiniteEtale q₀) : IsFiniteEtale q := by
  choose V W j q₀ i hi hy hpb hq₀ using h
  let O (y : Y.obj) : Opens Y.obj := ⟨Set.range (i y).hom.base, (hi y).base_open.isOpen_range⟩
  refine .of_iSup_eq_top O (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hy y⟩) fun y ↦ ?_
  let i' : (⟨_, isAdic_restrict (O y).isOpenEmbedding Y.property⟩ : AdicSpace.{u}) ⟶ Y :=
    ObjectProperty.homMk (Y.obj.ofRestrict (O y).isOpenEmbedding)
  let j' : (⟨_, isAdic_restrict ((Opens.map q.hom.base).obj (O y)).isOpenEmbedding
      Z.property⟩ : AdicSpace.{u}) ⟶ Z :=
    ObjectProperty.homMk (Z.obj.ofRestrict ((Opens.map q.hom.base).obj (O y)).isOpenEmbedding)
  let e : V y ≅ ⟨_, isAdic_restrict (O y).isOpenEmbedding Y.property⟩ :=
    ObjectProperty.isoMk PreAdicSpace.isAdic
      (IsOpenImmersion.isoRestrictOfRangeEq (i y).hom (O := O y) rfl)
  have he : e.hom ≫ i' = i y := by
    ext1
    exact IsOpenImmersion.isoRestrictOfRangeEq_hom_ofRestrict (i y).hom (O := O y) rfl
  -- the restriction of `q` over the image of `i y` is the base change of `q` along `i'`
  have hres : IsPullback j' (ObjectProperty.homMk (q.hom.restrictPreimage (O y))) q i' := by
    refine (isPullback_of_isOpenImmersion _ _ _ _ ?_ ?_).flip
    · ext1
      exact Hom.restrictPreimage_ofRestrict q.hom (O y)
    · rw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom, PreAdicSpace.ofRestrict_base,
        PreAdicSpace.ofRestrict_base]
      exact (congrArg _ (Opens.set_range_inclusion' (O y))).trans_subset
        (Opens.set_range_inclusion' ((Opens.map q.hom.base).obj (O y))).ge
  have hpb' : IsPullback (j y) (q₀ y ≫ e.hom) q i' :=
    (hpb y).of_iso (.refl _) (.refl _) e (.refl _) (by simp) (by simp) (by simp) (by simp [he])
  rw [← hres.isoIsPullback_hom_snd _ _ hpb']
  exact MorphismProperty.RespectsIso.precomp @IsFiniteEtale.{u} _ _
    (MorphismProperty.RespectsIso.postcomp @IsFiniteEtale.{u} _ _ (hq₀ y))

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
  obtain ⟨C, _, _, _, _, _, _, _, hC, R, hR, k, hk, hyk, hkU⟩ :=
    hY.exists_ofPair_isOpenImmersion (y := y)
      (U := (Opens.map g.hom.base).obj ⟨_, hi.base_open.isOpen_range⟩) hyi
  have hrange : Set.range (k ≫ g).hom.base ⊆ Set.range i.hom.base := by
    rintro _ ⟨v, rfl⟩
    rw [comp_hom_base_apply]
    exact hkU ⟨v, rfl⟩
  let l := liftOfIsOpenImmersion i (k ≫ g) hrange
  have hl : l ≫ i = k ≫ g := liftOfIsOpenImmersion_fac _ _ _
  obtain ⟨E, a, b, hE, hb, -⟩ := exists_isPullback_comapOfPair_of_isFiniteEtale
    c.data.isSheafyTarget c.data.isSheafySource hR hC c.data.isFiniteEtale
    (ofPairHomEquiv c.data.isSheafyTarget hR l)
  rw [comapOfPair_ofPairHomEquiv] at hE
  -- `E` is the base change of `f` along `l ≫ i = k ≫ g`, hence that of `q` along `k`
  have hbig : IsPullback (a ≫ j) b f (k ≫ g) := hl ▸ hE.paste_horiz hc
  exact ⟨_, E, _, b, k, hk, hyk, .of_right' hbig hs, hb⟩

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

end TauCeti.AdicSpace

