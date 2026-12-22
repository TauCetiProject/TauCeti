/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StablySheafy
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points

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

## Main results

* `TauCeti.AdicSpace.exists_isPullback_comapOfPair_of_isFiniteEtale`: the base change of a finite
  étale morphism of affinoids along a stably sheafy affinoid is finite étale, and compatible points
  lift to it.
* `TauCeti.AdicSpace.IsLocallyStablySheafy.exists_isPullback_comapOfPair_of_isFiniteEtale`: the
  same along stably sheafy affinoid open neighbourhoods lying over a finite étale chart.
* `TauCeti.AdicSpace.IsFiniteEtale.hasPullback`: existence of the fibre product.
* `TauCeti.AdicSpace.IsFiniteEtale.of_isPullback`: finite étale morphisms are stable under base
  change to a locally stably sheafy adic space.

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

/-- **Affinoid base change of finite étale morphisms along a stably sheafy affinoid.** Over a
complete Hausdorff Tate ring `A`, let `φ : (A, A⁺) → (B, B⁺)` be finite étale and
`ψ : (A, A⁺) → (C, C⁺)` a morphism with `C` complete, Hausdorff and stably sheafy. Then the base
change of `Spa(φ)` along `Spa(ψ)` exists, its projection to `Spa(C, C⁺)` is finite étale, and
compatible points of `Spa(B, B⁺)` and `Spa(C, C⁺)` lift to it. -/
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

