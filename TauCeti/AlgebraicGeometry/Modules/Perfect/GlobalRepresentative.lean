/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.AlgebraicGeometry.Modules.Perfect.TorAmplitude
public import TauCeti.AlgebraicGeometry.VectorBundle.ResolutionProperty.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Efface
import TauCeti.Algebra.Homology.DerivedCategory.SingleHomology
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Cohomology
import TauCeti.AlgebraicGeometry.VectorBundle.ResolutionProperty.Effacement

/-!
# Perfect complexes on a scheme with the resolution property

A perfect complex on a scheme `X` is by definition only locally quasi-isomorphic to a bounded
complex of finite locally free sheaves. Let `X` be quasi-compact and quasi-separated with the
resolution property. This file proves that every perfect object of `D(𝒪_X)` is then globally
represented by a strictly perfect complex, which can be chosen in degrees `[a, b]` as soon as the
object has Tor amplitude in `[a, b]`.

The representative is built one degree at a time, from the top. Suppose that `P` is strictly perfect
and `f : P ⟶ E` is an isomorphism on cohomology in degrees `> m + 1` and an epimorphism in degree
`m + 1`. The fibre `F` of `f` has cohomology in degrees `≤ m + 1`, and `Hᵐ⁺¹(F)` is of finite type,
so it is a quotient of a finite locally free sheaf. Because finite locally free sheaves efface the
higher `Ext` groups into quasi-coherent sheaves, there is a morphism `V[-m-1] ⟶ F` with `V` finite
locally free which is an epimorphism on `Hᵐ⁺¹`. The composite `V[-m-1] ⟶ P` is a chain map, and its
mapping cone maps to `E` by an isomorphism on cohomology in degrees `> m` and an epimorphism in
degree `m`. Below the Tor amplitude of `E`, a canonical truncation ends the construction.

## Main results

All names are in the namespace `AlgebraicGeometry.Scheme.Modules`.

* `exists_isStrictlyPerfect_homologyEpiIsoAbove`: a bounded below `m`-pseudo-coherent object with
  quasi-coherent cohomology receives a morphism from a strictly perfect complex which is an
  isomorphism on cohomology in degrees `> m` and an epimorphism in degree `m`.
* `exists_isStrictlyPerfect_of_torAmplitude_of_isPseudoCoherentGE`: a perfect object of Tor
  amplitude in `[a, b]` is represented by a strictly perfect complex concentrated in degrees
  `[a, b]`.
* `isPerfect_iff_exists_isStrictlyPerfect` and `isPerfectComplex_iff_exists_isStrictlyPerfect`: an
  object, respectively a complex, is perfect if and only if it is isomorphic in `D(𝒪_X)` to a
  strictly perfect complex.

## References

* The Stacks Project, Derived Categories of Schemes,
  [Lemma 36.37.1](https://stacks.math.columbia.edu/tag/0F8E) and the results following it.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Proposition 2.3.1.
-/

public section

open CategoryTheory DerivedCategory Pretriangulated TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Coherent ZeroObject
open CategoryTheory.Limits hiding pullback

universe w u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [CompactSpace X]
  [QuasiSeparatedSpace X] [X.HasResolutionProperty]

/-- The inductive step: a morphism to `E` from a strictly perfect complex, an isomorphism on
cohomology above degree `m + 1` and an epimorphism in degree `m + 1`, can be improved by one degree
by attaching a finite locally free sheaf in degree `m`. -/
private theorem exists_isStrictlyPerfect_homologyEpiIsoAbove_of_succ {E : DerivedCategory X.Modules}
    (hE : DQCoh X E) (hEb : TStructure.t.bounded E) {m : ℤ} (hm : isPseudoCoherentGE X m E)
    {P : CochainComplex X.Modules ℤ} (hP : isStrictlyPerfect X P) [P.IsStrictlyGE (m + 1)]
    (f : Q.obj P ⟶ E) (hf : homologyEpiIsoAbove _ (m + 1) f) :
    ∃ (P' : CochainComplex X.Modules ℤ) (f' : Q.obj P' ⟶ E), isStrictlyPerfect X P' ∧
      P'.IsStrictlyGE m ∧ homologyEpiIsoAbove _ m f' := by
  let := HasExt.standard X.Modules
  obtain ⟨hf₀, hf₁⟩ := (homologyEpiIsoAbove_iff f).1 hf
  have hQP : isPerfect X (Q.obj P) := isPerfect_Q_obj_of_isStrictlyPerfect hP
  -- The fibre `F` of `f` lies in `D_QCoh`, is bounded, and has finite type cohomology in its top
  -- degree `m + 1`.
  obtain ⟨F, i, δ, hT⟩ := distinguished_cocone_triangle₁ f
  have hFQC : DQCoh X F := (DQCoh X).ext_of_isTriangulatedClosed₁ _ hT (DQCoh.of_isPerfect hQP) hE
  have hPb : TStructure.t.bounded (Q.obj P) := finiteTorAmplitude_le_bounded _
    ((isPerfect_iff_isPseudoCoherentComplex_and_finiteTorAmplitude _).1 hQP).2
  obtain ⟨⟨a, _⟩, -⟩ : TStructure.t.bounded F :=
    TStructure.t.bounded.ext_of_isTriangulatedClosed₁ _ hT hPb hEb
  have : F.IsLE (m + 1) := isLE_obj₁_of_epi_of_isIso _ hT hf₀ hf₁
  have : ((homologyFunctor X.Modules (m + 1)).obj F).IsFiniteType :=
    isFiniteType_homology_of_isPseudoCoherentGE (isPseudoCoherentGE_obj₁ hT
      (isPerfect_le_isPseudoCoherentGE _ _ hQP) hm)
  have := DQCoh.mem_iff.1 hFQC (m + 1)
  -- Cover `Hᵐ⁺¹(F)` by a finite locally free sheaf, placed in degree `m + 1`.
  obtain ⟨V₀, p, hV₀, _⟩ :=
    HasResolutionProperty.exists_epi ((homologyFunctor X.Modules (m + 1)).obj F)
  obtain ⟨V, φ, hV, hφ⟩ :=
    HasResolutionProperty.effacesExt.exists_epi_homologyFunctor_map (a := a)
      ((homologyIn_iff F).2 (DQCoh.mem_iff.1 hFQC)) hV₀ p
  -- Its map to `P` is a chain map, whose mapping cone is the improved complex.
  obtain ⟨c, hc⟩ := exists_singleFunctorIsoCompQ_hom_app_comp_Q_map_eq P (φ ≫ i)
  let e := (singleFunctorIsoCompQ X.Modules (m + 1)).app V
  obtain ⟨f', hf'⟩ := exists_homologyEpiIsoAbove_mappingCone _ hT (e.inv ≫ φ)
    (MorphismProperty.RespectsIso.precomp _ e.inv _ ((homologyEpiIsoAbove_iff φ).2 ⟨hφ, fun j hj ↦
      ((isZero_homologyFunctor_obj_singleFunctor_obj V hj.ne').isIso
        (F.isZero_of_isLE (m + 1) j hj) _)⟩))
    (𝟙 (Q.obj P)) (isomorphisms_le_homologyEpiIsoAbove m _ (inferInstanceAs (IsIso (𝟙 _)))) c
    (by rw [Category.comp_id, Category.assoc, Iso.eq_inv_comp]; exact hc)
  exact ⟨_, f', (isStrictlyPerfect X).prop_mappingCone c (isStrictlyPerfect_single (m + 1) hV) hP,
    CochainComplex.isStrictlyGE_mappingCone c (m + 1) (m + 1) m, hf'⟩

/-- **Global strictly perfect approximations.** Let `X` be quasi-compact and quasi-separated with
the resolution property, and let `E` be an object of `D(𝒪_X)` with quasi-coherent cohomology which
is bounded below. If `E` is `m`-pseudo-coherent, there is a morphism from a strictly perfect complex
in degrees `≥ m` to `E` which is an isomorphism on cohomology in degrees `> m` and an epimorphism in
degree `m`. -/
theorem exists_isStrictlyPerfect_homologyEpiIsoAbove {E : DerivedCategory X.Modules}
    (hE : DQCoh X E) (a : ℤ) [E.IsGE a] {m : ℤ} (hm : isPseudoCoherentGE X m E) :
    ∃ (P : CochainComplex X.Modules ℤ) (f : Q.obj P ⟶ E), isStrictlyPerfect X P ∧
      P.IsStrictlyGE m ∧ homologyEpiIsoAbove _ m f := by
  -- As `X` is quasi-compact, pseudo-coherence bounds `E` above.
  obtain ⟨b, _⟩ := (exists_isLE_derivedCategory_iff_forall_exists_derivedRestrict E).2
    (exists_isLE_derivedRestrict_of_isPseudoCoherentGE hm)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b < m + k := ⟨(b + 1 - m).toNat, by lia⟩
  induction k generalizing m with
  | zero =>
    -- Above degree `b` the zero complex will do.
    have h (i : ℤ) (hi : m ≤ i) : IsIso ((homologyFunctor X.Modules i).map (0 : Q.obj 0 ⟶ E)) :=
      (Functor.map_isZero _ (Q.map_isZero (isZero_zero _))).isIso
        (E.isZero_of_isLE b i (by lia)) _
    have := h m le_rfl
    exact ⟨0, 0, isStrictlyPerfect_zero X, inferInstance,
      (homologyEpiIsoAbove_iff _).2 ⟨inferInstance, fun i hi ↦ h i hi.le⟩⟩
  | succ k ih =>
    obtain ⟨P, f, hP, _, hf⟩ := ih (isPseudoCoherentGE_mono (by lia : m ≤ m + 1) E hm) (by lia)
    exact exists_isStrictlyPerfect_homologyEpiIsoAbove_of_succ hE
      ⟨⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩ hm hP f hf

/-- **Global representatives of given amplitude.** Let `X` be quasi-compact and quasi-separated with
the resolution property. An object of `D(𝒪_X)` which has Tor amplitude in `[a, b]` and is
`(a - 1)`-pseudo-coherent, for instance a perfect object of Tor amplitude in `[a, b]`, is
represented by a strictly perfect complex concentrated in degrees `[a, b]`. -/
theorem exists_isStrictlyPerfect_of_torAmplitude_of_isPseudoCoherentGE
    {E : DerivedCategory X.Modules} {a b : ℤ} (hE : torAmplitude X.Modules a b E)
    (hpc : isPseudoCoherentGE X (a - 1) E) :
    ∃ P : CochainComplex X.Modules ℤ, isStrictlyPerfect X P ∧ P.IsStrictlyGE a ∧
      P.IsStrictlyLE b ∧ Nonempty (Q.obj P ≅ E) := by
  obtain ⟨_, _⟩ := isGE_and_isLE_of_torAmplitude hE
  obtain ⟨P, f, hP, -, hf⟩ := exists_isStrictlyPerfect_homologyEpiIsoAbove
    (DQCoh.of_isPerfect (isPerfect_of_torAmplitude_of_isPseudoCoherentGE hE hpc)) a hpc
  exact exists_isStrictlyPerfect_of_torAmplitude hP f
    (fun i hi ↦ ((homologyEpiIsoAbove_iff f).1 hf).2 i (by lia)) hE

/-- **Perfect objects are globally strictly perfect.** On a quasi-compact quasi-separated scheme
with the resolution property, an object of `D(𝒪_X)` is perfect if and only if it is isomorphic to a
bounded complex of finite locally free sheaves. -/
theorem isPerfect_iff_exists_isStrictlyPerfect (E : DerivedCategory X.Modules) :
    isPerfect X E ↔
      ∃ P : CochainComplex X.Modules ℤ, isStrictlyPerfect X P ∧ Nonempty (Q.obj P ≅ E) := by
  refine ⟨fun hE ↦ ?_, fun ⟨P, hP, ⟨e⟩⟩ ↦
    (isPerfect X).prop_of_iso e (isPerfect_Q_obj_of_isStrictlyPerfect hP)⟩
  obtain ⟨a, b, h⟩ := finiteTorAmplitude_iff.1
    ((isPerfect_iff_isPseudoCoherentComplex_and_finiteTorAmplitude E).1 hE).2
  obtain ⟨P, hP, -, -, e⟩ := exists_isStrictlyPerfect_of_torAmplitude_of_isPseudoCoherentGE h
    (isPerfect_le_isPseudoCoherentGE _ E hE)
  exact ⟨P, hP, e⟩

/-- On a quasi-compact quasi-separated scheme with the resolution property, a complex of
`𝒪_X`-modules is perfect if and only if it is isomorphic in `D(𝒪_X)` to a bounded complex of finite
locally free sheaves. -/
theorem isPerfectComplex_iff_exists_isStrictlyPerfect (K : CochainComplex X.Modules ℤ) :
    isPerfectComplex X K ↔ ∃ P : CochainComplex X.Modules ℤ, isStrictlyPerfect X P ∧
      Nonempty (Q.obj P ≅ Q.obj K) := by
  rw [← isPerfect_Q_obj_iff, isPerfect_iff_exists_isStrictlyPerfect]

end AlgebraicGeometry.Scheme.Modules
