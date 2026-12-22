/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
public import TauCeti.RingTheory.Huber.TensorProduct.Finite.Pushout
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
image of `C⁺`. This formula holds when `A` and `C` are complete and Hausdorff, `B` and `C ⊗[A] B`
are Hausdorff for their natural topologies, and the Huber pairs that occur are sheafy. Pasting it
with a chart square of `f` (`CategoryTheory.IsPullback.paste_horiz`, then
`CategoryTheory.IsPullback.of_right'`) identifies the preimage of an affinoid open of `Y` lying
over the chart.

The global statement is deduced from charts on the target: around `y : Y` one picks a finite étale
chart of `f` at `g y` and a stably sheafy affinoid open neighbourhood of `y` lying over it.

## Main results

* `TauCeti.AdicSpace.isPullback_comapOfPair_finiteAlgebra`: the affinoid formula.
* `TauCeti.AdicSpace.exists_isPullback_comapOfPair_of_isFiniteEtale`: the base change of a finite
  étale morphism of affinoids along a stably sheafy affinoid is finite étale, and compatible points
  lift to it.
* `TauCeti.AdicSpace.IsLocallyStablySheafy.exists_isPullback_comapOfPair_of_isFiniteEtale`: the
  same along stably sheafy affinoid open neighbourhoods lying over a finite étale chart.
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

/-- **Affinoid base change of finite étale morphisms along a stably sheafy affinoid.** Over a Tate
ring `A`, let `φ : (A, A⁺) → (B, B⁺)` be finite étale and `ψ : (A, A⁺) → (C, C⁺)` a morphism with
`C` stably sheafy. Then the base change of `Spa(φ)` along `Spa(ψ)` exists, its projection to
`Spa(C, C⁺)` is finite étale, and compatible points of `Spa(B, B⁺)` and `Spa(C, C⁺)` lift to it.
The proof takes the base change to be `Spa(C ⊗[A] B, (C ⊗[A] B)⁺)`, by
`isPullback_comapOfPair_finiteAlgebra`. -/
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
  have : IsTateRing C := IsTateRing.of_continuous (φ := ψ.toRingHom) ψ.continuous_toRingHom
  -- `φ` and `ψ` are the structure maps of algebras, and `(T, φ)` is the Huber pair of `B`
  obtain ⟨_, hφA⟩ : ∃ _ : Algebra A B, φ.toRingHom = algebraMap A B :=
    ⟨φ.toRingHom.toAlgebra, (RingHom.algebraMap_toAlgebra _).symm⟩
  obtain ⟨_, hψA⟩ : ∃ _ : Algebra A C, ψ.toRingHom = algebraMap A C :=
    ⟨ψ.toRingHom.toAlgebra, (RingHom.algebraMap_toAlgebra _).symm⟩
  have : Module.Finite A B := RingHom.finite_algebraMap.mp (hφA ▸ hφ.finite)
  have : Algebra.Etale A B := RingHom.etale_algebraMap.mp (hφA ▸ hφ.etale)
  have : IsModuleTopology A B := by
    have h := hφ.isModuleTopology
    rwa [hφA, _root_.toAlgebra_algebraMap] at h
  have : T2Space B := hφ.completeSpace_and_t2Space.2
  obtain rfl : T = S.finiteAlgebra B :=
    Pair.ext (by rw [Pair.finiteAlgebra_plus, hφ.plus_eq, hφA])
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
  have hE : IsStablySheafyRing.{u, u} (C ⊗[A] B) :=
    .of_isTopologicallyFiniteType
      hj.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom hC
  have hV : IsSheafyForEveryPresentation (R.finiteAlgebra (C ⊗[A] B)).plus :=
    hE.isSheafyRing.isSheafyForEveryPresentation (R.finiteAlgebra _).isRingOfIntegralElements
  refine ⟨ofPair _ hV, _, _, isPullback_comapOfPair_finiteAlgebra ψ hψA hS hR hT hV,
    isFiniteEtale_comapOfPair hR hV _ hj, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hzx, hzy⟩ := exists_spaPoint_of_isCompletedPushout
    (Pair.finiteAlgebra.isCompletedPushout ψ hψA) (ofPairHomeomorph _ hT x)
    (ofPairHomeomorph R hR y) (by
      rw [← ofPairHomeomorph_comapOfPair_apply hS hT, ← ofPairHomeomorph_comapOfPair_apply hS hR,
        hxy])
  refine ⟨(ofPairHomeomorph _ hV).symm z, (ofPairHomeomorph _ hT).injective ?_,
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

/-- **Base change of a finite étale chart along a locally stably sheafy adic space.** Let
`i : Spa(A, A⁺) ⟶ S` be an open immersion from a complete Hausdorff Tate affinoid, `φ` a finite
étale morphism out of `(A, A⁺)`, and `g : Y ⟶ S` a morphism with `Y` locally stably sheafy. Every
`y : Y` with `g y` in the image of `i` lies in the image of an open immersion `k : V ⟶ Y` with
`k ≫ g = l ≫ i` for some `l`, such that the base change of `Spa(φ)` along `l` exists, its projection
to `V` is finite étale, and compatible points lift to it. -/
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
        IsPullback a b (comapOfPair hP hQ φ) l ∧ IsFiniteEtale b ∧
          ∀ (x : (ofPair Q hQ).obj) (v : V.obj),
            (comapOfPair hP hQ φ).hom.base x = l.hom.base v →
              ∃ z : E.obj, a.hom.base z = x ∧ b.hom.base z = v := by
  obtain ⟨C, _, _, _, _, _, _, _, hC, R, hR, k, hk, hyk, hkU⟩ :=
    hY.exists_ofPair_isOpenImmersion (y := y)
      (U := (Opens.map g.hom.base).obj
        ⟨_, ‹PreAdicSpace.IsOpenImmersion i.hom›.base_open.isOpen_range⟩) hy
  have hrange : Set.range (k ≫ g).hom.base ⊆ Set.range i.hom.base := by
    rintro _ ⟨v, rfl⟩
    rw [comp_hom_base_apply]
    exact hkU ⟨v, rfl⟩
  obtain ⟨E, a, b, hE, hb, hpt⟩ :=
    AdicSpace.exists_isPullback_comapOfPair_of_isFiniteEtale hP hQ hR hC hφ
      (ofPairHomEquiv hP hR (liftOfIsOpenImmersion i (k ≫ g) hrange))
  rw [comapOfPair_ofPairHomEquiv] at hE hpt
  exact ⟨_, k, _, hk, hyk, liftOfIsOpenImmersion_fac _ _ _, E, a, b, hE, hb, hpt⟩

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
  let e : V y ≅ Y.restrict (O y) :=
    ObjectProperty.isoMk PreAdicSpace.isAdic
      (IsOpenImmersion.isoRestrictOfRangeEq (i y).hom (O := O y) rfl)
  have he : e.hom ≫ Y.ofRestrict (O y) = i y := by
    ext1
    rw [ObjectProperty.FullSubcategory.comp_hom, ofRestrict_hom]
    exact IsOpenImmersion.isoRestrictOfRangeEq_hom_ofRestrict (i y).hom (O := O y) rfl
  have hpb' : IsPullback (j y) (q₀ y ≫ e.hom) q (Y.ofRestrict (O y)) :=
    (hpb y).of_iso (.refl _) (.refl _) e (.refl _) (by simp) (by simp) (by simp) (by simp [he])
  -- the restriction of `q` over the image of `i y` is the base change of `q` along `i y`
  have hq : ObjectProperty.homMk (q.hom.restrictPreimage (O y)) = restrictPreimage q (O y) := by
    ext1
    rw [ObjectProperty.homMk_hom, restrictPreimage_hom]
  rw [hq, ← (isPullback_restrictPreimage q (O y)).flip.isoIsPullback_hom_snd _ _ hpb']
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
  obtain ⟨V, k, l, hk, hyk, hl, E, a, b, hE, hb, -⟩ :=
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

end TauCeti.AdicSpace

