/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Projective.Regularity.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ProjectionMorphism
import TauCeti.Algebra.Category.ModuleCat.Sheaf.KoszulComplex.Exact
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.GlobalGeneration
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.VectorBundle.KoszulComplex
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.CategoryTheory.Monoidal.Braided.TensoringLeft

/-!
# Relative generation of regular sheaves on a projective bundle

Let `E` be a vector bundle on a scheme `S`, `π : P(E) ⟶ S` its projective bundle and `F` a sheaf of
modules on `P(E)` which is `0`-regular in the sense of Mumford. We prove that

* the multiplication map `E ⊗ π_* F ⟶ π_*(𝒪(1) ⊗ F)`, given by the universal quotient
  `π^* E ⟶ 𝒪(1)`, is an epimorphism;
* if `F` is quasi-coherent, then `F` is generated relative to `S`: the counit `π^* π_* F ⟶ F` is an
  epimorphism.

Since `F ⊗ 𝒪(k)` is `0`-regular if `F` is `m`-regular and `m ≤ k`, both statements hold for these
twists of an `m`-regular sheaf. The scheme `S` is arbitrary, and the rank of `E` may vary and may be
unbounded.

For the first statement, let `Z₁` be the first cycles of the Koszul complex of
`π^* E ⊗ 𝒪(-1) ⟶ 𝒪`. The sequence `0 ⟶ F(1) ⊗ Z₁ ⟶ F(1) ⊗ π^* E ⊗ 𝒪(-1) ⟶ F(1) ⟶ 0` is exact, and
`R¹ π_*(F(1) ⊗ Z₁) = 0` because `F` is `0`-regular.

For the second, let `q : F ⟶ C` be the cokernel of the counit. Then `π_* q = 0`. By the first
statement `π_*(q ⊗ 𝒪(n)) = 0` implies `π_*(q ⊗ 𝒪(n + 1)) = 0`, so all these direct images vanish. As
`𝒪(1)` is relatively ample, `q = 0`. This argument needs no finiteness condition on `F`.

## Main results

* `projectiveBundle.epi_tensorToPushforward_universalQuotient_of_isMumfordRegular`: the map
  `E ⊗ π_* F ⟶ π_*(𝒪(1) ⊗ F)` is an epimorphism for `0`-regular `F`;
* `projectiveBundle.epi_counit_app_of_isMumfordRegular`: the counit `π^* π_* F ⟶ F` is an
  epimorphism for `0`-regular quasi-coherent `F`;
* `projectiveBundle.`
  `epi_tensorToPushforward_universalQuotient_tensor_twistingSheaf_of_isMumfordRegular` and
  `projectiveBundle.epi_counit_app_tensor_twistingSheaf_of_isMumfordRegular`: these statements for
  `F ⊗ 𝒪(k)`, where `F` is `m`-regular and `m ≤ k`;
* `projectiveBundle.epi_pullbackTwistAdjunction_counit_app_of_isMumfordRegular`: the evaluation
  `π^* π_*(F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ F` is an epimorphism for `n`-regular quasi-coherent `F`;
* `projectiveBundle.isZero_of_isMumfordRegular_of_isZero_pushforward`: an `m`-regular quasi-coherent
  `F` with `π_*(F ⊗ 𝒪(m)) = 0` is zero.

## References

* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Lemma 4.7.2(b), (c).
* C. A. Weibel, *The K-book*, II.8.7.
* D. Quillen, *Higher algebraic K-theory: I*, §8.
* D. Mumford, *Lectures on curves on an algebraic surface*, Lecture 14.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}}

/-- The isomorphism `(F ⊗ 𝒪(1)) ⊗ (M ⊗ 𝒪(-1)) ≅ M ⊗ F`, natural in `M`. -/
private noncomputable def tensorTwistNegOneIso (E : S.Modules) [E.IsQuasicoherent]
    (F : (projectiveBundle S E).Modules) :
    tensorRight (twistingSheaf S E (-1)).obj ⋙ tensorLeft (F ⊗ (twistingSheaf S E 1).obj) ≅
      tensorRight F :=
  tensorRightCompTensorLeftIso _ _ ≪≫
    (tensoringRight _).mapIso (tensorTwistingSheafIso S E F (add_neg_cancel 1) ≪≫
      (tensorRightTwistingSheafZeroIso S E).app F)

variable {E : FiniteLocallyFreeSheaf S} {F : (projectiveBundle S E.obj).Modules}

/-- If `F` is `0`-regular, then the direct image `π_*(π^* E ⊗ F) ⟶ π_*(𝒪(1) ⊗ F)` of the universal
quotient tensored with `F` is an epimorphism. -/
theorem epi_pushforward_map_universalQuotient_whiskerRight_of_isMumfordRegular
    (hF : isMumfordRegular E.obj 0 F) :
    Epi ((Scheme.Modules.pushforward (projection S E.obj)).map
      (universalQuotient S E.obj ▷ F)) := by
  let P := Scheme.Modules.pushforward (projection S E.obj)
  have : P.Additive := P.additive_of_preserves_binary_products
  let M : (projectiveBundle S E.obj).Modules :=
    (Scheme.Modules.pullback (projection S E.obj)).obj E.obj ⊗ (twistingSheaf S E.obj (-1)).obj
  let φ : M ⟶ 𝟙_ _ := twistedUniversalQuotient S E.obj
  let G := F ⊗ (twistingSheaf S E.obj 1).obj
  have hM := isFiniteLocallyFree_pullback_tensor_twistingSheaf S E.obj E (-1)
  have hK := (P.shortExact_map_of_isZero_rightDerived_one
    (shortExact_map_tensorLeft_cycles_koszulComplex φ hM G 0)
      (isZero_higherDirectImage_tensor_cycles_koszulComplex_of_isMumfordRegular hF one_ne_zero 1
        (n := 1) (by norm_num))).epi_g
  -- Up to isomorphism, the map from the first term of the Koszul complex to `Z₀` is `φ`.
  -- The categories of modules and their units agree by definition.
  let e : Arrow.mk ((Scheme.Modules.koszulComplex φ).toCycles 1 0) ≅ Arrow.mk φ :=
    Arrow.isoMk ((SheafOfModules.exteriorPowerOneIso (projectiveBundle S E.obj).sheaf).app M)
      (SheafOfModules.cyclesKoszulComplexZeroIso (R := (projectiveBundle S E.obj).sheaf) φ)
      (SheafOfModules.toCycles_cyclesKoszulComplexZeroIso_hom
        (R := (projectiveBundle S E.obj).sheaf) φ).symm
  have hφ : Epi (P.map (G ◁ φ)) :=
    ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
      ((tensorLeft G ⋙ P).mapArrow.mapIso e)).1 hK
  have hq : Epi (P.map (G ◁ (universalQuotient S E.obj ▷ (twistingSheaf S E.obj (-1)).obj))) := by
    dsimp only [φ] at hφ
    rw [twistedUniversalQuotient_def, MonoidalCategory.whiskerLeft_comp, P.map_comp] at hφ
    exact (epi_comp_iff_of_isIso _ _).1 hφ
  exact ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (Functor.isoWhiskerRight
      (tensorTwistNegOneIso E.obj F) P)).app (Arrow.mk (universalQuotient S E.obj)))).1 hq

/-- **Multiplication by `E` on the direct images of a regular sheaf.** Let `E` be a vector bundle on
`S` and `F` a `0`-regular sheaf of modules on `P(E)`. Then the map `E ⊗ π_* F ⟶ π_*(𝒪(1) ⊗ F)` given
by the universal quotient `π^* E ⟶ 𝒪(1)` is an epimorphism. -/
theorem epi_tensorToPushforward_universalQuotient_of_isMumfordRegular
    (hF : isMumfordRegular E.obj 0 F) :
    Epi ((projection S E.obj).tensorToPushforward (universalQuotient S E.obj)
      (𝟙 ((Scheme.Modules.pushforward (projection S E.obj)).obj F))) :=
  (Scheme.Hom.epi_tensorToPushforward_iff _ _ _).2
    (epi_pushforward_map_universalQuotient_whiskerRight_of_isMumfordRegular hF)

/-- For `F` `0`-regular, a morphism `g : F ⟶ G` with `π_* g = 0` has `π_*(𝒪(1) ⊗ g) = 0`. -/
private theorem pushforward_map_twistingSheaf_whiskerLeft_eq_zero_of_isMumfordRegular
    {G : (projectiveBundle S E.obj).Modules}
    (hF : isMumfordRegular E.obj 0 F) {g : F ⟶ G}
    (hg : (Scheme.Modules.pushforward (projection S E.obj)).map g = 0) :
    (Scheme.Modules.pushforward (projection S E.obj)).map ((twistingSheaf S E.obj 1).obj ◁ g) =
      0 := by
  have := epi_tensorToPushforward_universalQuotient_of_isMumfordRegular hF
  have h := (projection S E.obj).tensorToPushforward_comp_map (universalQuotient S E.obj)
    (u := 𝟙 _) (v := 𝟙 _) (a := (Scheme.Modules.pushforward (projection S E.obj)).map g) (b := g)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  rw [hg, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h
  exact (cancel_epi _).1 (h.trans comp_zero.symm)

/-- **Relative generation of a regular sheaf.** Let `E` be a vector bundle on `S`. If a
quasi-coherent module `F` on `P(E)` is `0`-regular, then the counit `π^* π_* F ⟶ F` is an
epimorphism. The module `F` need not be of finite type. -/
theorem epi_counit_app_of_isMumfordRegular [F.IsQuasicoherent] (hF : isMumfordRegular E.obj 0 F) :
    Epi ((pullbackPushforwardAdjunction (projection S E.obj)).counit.app F) := by
  let P := Scheme.Modules.pushforward (projection S E.obj)
  let ε : (Scheme.Modules.pullback (projection S E.obj)).obj (P.obj F) ⟶ F :=
    (pullbackPushforwardAdjunction (projection S E.obj)).counit.app F
  refine Preadditive.epi_of_cokernel_zero (f := ε) ?_
  refine InvertibleSheaf.eq_zero_of_eventually_pushforward_map_whiskerRight_tensorPow_eq_zero
    (twistingSheaf S E.obj 1) (isRelativelyAmple_twistingSheaf S E.obj one_pos) _
      (.of_forall fun n ↦ ?_)
  let L := (twistingSheaf S E.obj 1).obj
  induction n with
  | zero =>
    have h₀ : P.map (cokernel.π ε) = 0 := by
      have h := (pullbackPushforwardAdjunction (projection S E.obj)).right_triangle_components F
      rw [← Category.id_comp (P.map (cokernel.π ε)), ← h, Category.assoc, ← P.map_comp,
        cokernel.condition, Functor.map_zero, comp_zero]
    rw [TauCeti.tensorPow_zero, MonoidalCategory.whiskerRight_id, P.map_comp, P.map_comp,
      h₀, zero_comp, comp_zero]
  | succ n ih =>
    have hn : isMumfordRegular E.obj 0 (F ⊗ TauCeti.tensorPow L n) :=
      (isMumfordRegular E.obj 0).prop_of_iso
        (whiskerLeftIso F (tensorPowTwistingSheafIso S E.obj 1 n)).symm
        (isMumfordRegular_tensor_twistingSheaf_iff.2 (isMumfordRegular_of_le (by simp) hF))
    let e := tensorRightCompTensorLeftIso (TauCeti.tensorPow L n) L
    have h : ((tensorRight (TauCeti.tensorPow L n) ⋙ tensorLeft L) ⋙ P).map (cokernel.π ε) = 0 := by
      simpa using
        pushforward_map_twistingSheaf_whiskerLeft_eq_zero_of_isMumfordRegular hn ih
    rw [TauCeti.tensorPow_succ]
    refine (NatIso.naturality_1 (Functor.isoWhiskerRight e P) (cokernel.π ε)).symm.trans ?_
    rw [h, zero_comp, comp_zero]

variable {m k : ℤ}

/-- If `F` is `m`-regular and `m ≤ k`, then the map `E ⊗ π_*(F ⊗ 𝒪(k)) ⟶ π_*(𝒪(1) ⊗ F ⊗ 𝒪(k))` given
by the universal quotient `π^* E ⟶ 𝒪(1)` is an epimorphism. -/
theorem epi_tensorToPushforward_universalQuotient_tensor_twistingSheaf_of_isMumfordRegular
    (hF : isMumfordRegular E.obj m F) (hk : m ≤ k) :
    Epi ((projection S E.obj).tensorToPushforward (universalQuotient S E.obj)
      (𝟙 ((Scheme.Modules.pushforward (projection S E.obj)).obj
        (F ⊗ (twistingSheaf S E.obj k).obj)))) :=
  epi_tensorToPushforward_universalQuotient_of_isMumfordRegular
    (isMumfordRegular_tensor_twistingSheaf_iff.2 (isMumfordRegular_of_le (by simpa using hk) hF))

/-- If a quasi-coherent module `F` is `m`-regular and `m ≤ k`, then the counit
`π^* π_*(F ⊗ 𝒪(k)) ⟶ F ⊗ 𝒪(k)` is an epimorphism. -/
theorem epi_counit_app_tensor_twistingSheaf_of_isMumfordRegular [F.IsQuasicoherent]
    (hF : isMumfordRegular E.obj m F) (hk : m ≤ k) :
    Epi ((pullbackPushforwardAdjunction (projection S E.obj)).counit.app
      (F ⊗ (twistingSheaf S E.obj k).obj)) := by
  have := (twistingSheaf S E.obj k).isQuasicoherent_obj
  exact epi_counit_app_of_isMumfordRegular
    (isMumfordRegular_tensor_twistingSheaf_iff.2 (isMumfordRegular_of_le (by simpa using hk) hF))

/-- The evaluation `π^* π_*(F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ F` is an epimorphism for `F` quasi-coherent and
`n`-regular. -/
theorem epi_pullbackTwistAdjunction_counit_app_of_isMumfordRegular [F.IsQuasicoherent] {n : ℤ}
    (hF : isMumfordRegular E.obj n F) :
    Epi ((pullbackTwistAdjunction S E.obj n).counit.app F) := by
  have := epi_counit_app_tensor_twistingSheaf_of_isMumfordRegular hF le_rfl
  rw [pullbackTwistAdjunction_counit_app]
  exact epi_comp' ((tensorRight (twistingSheaf S E.obj (-n)).obj).map_epi _) inferInstance

/-- A quasi-coherent `m`-regular module `F` with `π_*(F ⊗ 𝒪(m)) = 0` is zero. -/
theorem isZero_of_isMumfordRegular_of_isZero_pushforward [F.IsQuasicoherent] {m : ℤ}
    (hF : isMumfordRegular E.obj m F)
    (h : IsZero ((Scheme.Modules.pushforward (projection S E.obj)).obj
      (F ⊗ (twistingSheaf S E.obj m).obj))) : IsZero F :=
  have := epi_pullbackTwistAdjunction_counit_app_of_isMumfordRegular hF
  IsZero.of_epi ((pullbackTwistAdjunction S E.obj m).counit.app F)
    ((Scheme.Modules.pullback (projection S E.obj) ⋙
      tensorRight (twistingSheaf S E.obj (-m)).obj).map_isZero h)

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
