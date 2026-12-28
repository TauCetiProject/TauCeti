/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.TorAmplitude
public import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.FiniteLevel
import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.TorAmplitude
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Comparison
import TauCeti.AlgebraicGeometry.VectorBundle.Flat

/-!
# Perfect complexes are the pseudo-coherent complexes of locally finite Tor amplitude

Let `X` be a scheme and `E` an object of `D(𝒪_X)`. This file proves that `E` is perfect if and only
if it is pseudo-coherent and has locally finite Tor amplitude. No condition on the cohomology
sheaves of `E`, and no finiteness condition on `X`, is assumed; if `X` is quasi-compact, locally
finite Tor amplitude is the same as finite Tor amplitude.

There is a sharper statement for a given interval. If `E` has Tor amplitude in `[a, b]`, then only
`(a - 1)`-pseudo-coherence is needed, and `E` is locally represented by a strictly perfect complex
concentrated in degrees `[a, b]`. For the proof, take locally a strictly perfect complex `P` and a
morphism `P ⟶ E` which is an isomorphism on cohomology in degrees `≥ a`. As `E` has no cohomology
above `b`, the canonical truncation of `P` in degrees `≤ b` is still strictly perfect, so let `P`
vanish in degrees `> b`. The canonical truncation `τ_{≥ a} P` represents `E`. Its terms in degrees
`> a` are those of `P`, and its lowest term is the cokernel of `Pᵃ⁻¹ ⟶ Pᵃ`. This cokernel is of
finite presentation, and it is flat because `E` has Tor amplitude in `[a, b]`; hence it is finite
locally free.

## Main results

All names are in the namespace `AlgebraicGeometry.Scheme.Modules`.

* `torAmplitude_Q_obj_of_isStrictlyPerfect`: a strictly perfect complex concentrated in degrees
  `[a, b]` has Tor amplitude in `[a, b]`.
* `torAmplitude_and_isPseudoCoherentGE_iff`: Tor amplitude in `[a, b]` and
  `(a - 1)`-pseudo-coherence characterize the objects which are locally represented by strictly
  perfect complexes concentrated in degrees `[a, b]`. In particular such objects are perfect
  (`isPerfect_of_torAmplitude_of_isPseudoCoherentGE`).
* `isPerfect_iff_isPseudoCoherentComplex_and_locallyFiniteTorAmplitude` and, on a quasi-compact
  scheme, `isPerfect_iff_isPseudoCoherentComplex_and_finiteTorAmplitude`: the characterization of
  perfect objects.

## References

* The Stacks Project, Cohomology, [Lemma 20.49.4](https://stacks.math.columbia.edu/tag/08CP) and
  [Lemma 20.49.5](https://stacks.math.columbia.edu/tag/08CQ).
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  Proposition 2.2.12.
-/

public section

open CategoryTheory DerivedCategory MonoidalCategory TauCeti.AlgebraicGeometry.PseudoCoherence
  ZeroObject
open CategoryTheory.Limits hiding pullback

universe w u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {a b : ℤ}

/-- A strictly perfect complex concentrated in degrees `[a, b]` has Tor amplitude in `[a, b]`. -/
theorem torAmplitude_Q_obj_of_isStrictlyPerfect {P : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    torAmplitude X.Modules a b (Q.obj P) := by
  have (i : ℤ) : PreservesFiniteLimits (tensorLeft (P.X i)) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree (((isStrictlyPerfect_iff P).1 hP).2 i)
  exact torAmplitude_Q_obj_of_flat P

/-- Let `P` be a strictly perfect complex vanishing in degrees `> b`. If its canonical truncation
`τ_{≥ a} P` has Tor amplitude in `[a, b]`, then the terms of `τ_{≥ a} P` are finite locally free. -/
private theorem isFiniteLocallyFree_truncGE_X {P : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) [P.IsStrictlyLE b]
    (h : torAmplitude X.Modules a b (Q.obj (P.truncGE a))) (i : ℤ) :
    isFiniteLocallyFree X ((P.truncGE a).X i) := by
  have hfl := ((isStrictlyPerfect_iff P).1 hP).2
  have hgt (i : ℤ) (hi : a < i) : isFiniteLocallyFree X ((P.truncGE a).X i) :=
    (isFiniteLocallyFree X).prop_of_iso (P.truncGEXIso a i).symm (hfl i)
  obtain hi | rfl | hi := lt_trichotomy i a
  · exact (isFiniteLocallyFree X).prop_of_isZero ((P.truncGE a).isZero_of_isStrictlyGE a i)
  · -- The lowest term `(τ_{≥ i} P)ⁱ` is the cokernel of `Pⁱ⁻¹ ⟶ Pⁱ`, so it is of finite
    -- presentation. It is flat because of the Tor amplitude.
    have (j : ℤ) : (P.X j).IsFinitePresentation := (hfl j).2
    have : ((P.truncGE i).X i).IsFinitePresentation :=
      (isFinitePresentation X).prop_of_iso
        ((cokernelIsCokernel (P.d (i - 1) i)).coconePointUniqueUpToIso
          (P.opcyclesIsCokernel (i - 1) i (by simp)) ≪≫ (P.truncGEXIsoOpcycles i).symm)
        (isFinitePresentation_cokernel (P.d (i - 1) i))
    exact (isFiniteLocallyFree_iff_preservesFiniteLimits_tensorLeft _).2
      ((P.truncGE i).preservesFiniteLimits_tensorLeft_X_of_torAmplitude (fun j hj ↦
        preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree (hgt j hj)) h i)
  · exact hgt i hi

/-- **Strictly perfect representatives of given amplitude.** Let `E` be an object of `D(𝒪_X)` with
Tor amplitude in `[a, b]`. If there is a morphism from a strictly perfect complex to `E` which is an
isomorphism on cohomology in degrees `≥ a`, then `E` is represented by a strictly perfect complex
concentrated in degrees `[a, b]`. -/
theorem exists_isStrictlyPerfect_of_torAmplitude {P : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) {E : DerivedCategory X.Modules} (f : Q.obj P ⟶ E)
    (hf : ∀ i, a ≤ i → IsIso ((homologyFunctor _ i).map f)) (hE : torAmplitude X.Modules a b E) :
    ∃ P' : CochainComplex X.Modules ℤ, isStrictlyPerfect X P' ∧ P'.IsStrictlyGE a ∧
      P'.IsStrictlyLE b ∧ Nonempty (Q.obj P' ≅ E) := by
  obtain ⟨_, _⟩ := isGE_and_isLE_of_torAmplitude hE
  obtain hab | hab := lt_or_ge b a
  · have hz (i : ℤ) : IsZero ((0 : CochainComplex X.Modules ℤ).X i) :=
      (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
    exact ⟨0, isStrictlyPerfect_zero X, (CochainComplex.isStrictlyGE_iff _ _).2 fun i _ ↦ hz i,
      (CochainComplex.isStrictlyLE_iff _ _).2 fun i _ ↦ hz i,
      ⟨(Q.map_isZero (isZero_zero _)).iso (TStructure.t.isZero E b a hab)⟩⟩
  have hPb : P.IsLE b := (isLE_Q_obj_iff P b).1 ((isLE_iff _ _).2 fun i hi ↦
    have := hf i (by lia)
    (E.isZero_of_isLE b i hi).of_iso (asIso ((homologyFunctor _ i).map f)))
  let P₁ := P.truncLE b
  have hP₁ : isStrictlyPerfect X P₁ := isStrictlyPerfect_truncLE hP ((P.isLE_iff b).1 hPb)
  have : IsIso (Q.map (P.ιTruncLE b)) := (isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  obtain ⟨e⟩ := nonempty_iso_of_isIso_homology_of_isGE (Q.map (P₁.πTruncGE a))
    (Q.map (P.ιTruncLE b) ≫ f) a (fun i hi ↦
      (isIso_homologyFunctor_map_Q_map_iff _ i).2 (P₁.quasiIsoAt_πTruncGE a i hi)) fun i hi ↦ by
      have := hf i hi
      rw [Functor.map_comp]
      infer_instance
  exact ⟨P₁.truncGE a, (isStrictlyPerfect_iff _).2 ⟨(CochainComplex.bounded_iff _ _).2
    ⟨a, b, inferInstance, inferInstance⟩, isFiniteLocallyFree_truncGE_X hP₁
      ((torAmplitude _ a b).prop_of_iso e.symm hE)⟩, inferInstance, inferInstance, ⟨e⟩⟩

/-- **Tor amplitude and local strictly perfect representatives** (Stacks, Lemma 20.49.4, Tag 08CP).
An object of `D(𝒪_X)` has Tor amplitude in `[a, b]` and is `(a - 1)`-pseudo-coherent if and only if
it is locally represented by strictly perfect complexes concentrated in degrees `[a, b]`. -/
theorem torAmplitude_and_isPseudoCoherentGE_iff (E : DerivedCategory X.Modules) :
    torAmplitude X.Modules a b E ∧ isPseudoCoherentGE X (a - 1) E ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ P : CochainComplex U.toScheme.Modules ℤ, isStrictlyPerfect U P ∧ P.IsStrictlyGE a ∧
        P.IsStrictlyLE b ∧ letI := HasDerivedCategory.standard U.toScheme.Modules
          Nonempty (Q.obj P ≅ U.ι.derivedRestrict.obj E) := by
  refine ⟨fun ⟨h, hpc⟩ x ↦ ?_, fun h ↦ ⟨?_,
    isPerfect_le_isPseudoCoherentGE _ _ ((isPerfect_iff E).2 fun x ↦ ?_)⟩⟩
  · obtain ⟨U, hx, P, hP, f, hf⟩ := (isPseudoCoherentGE_iff _ _).1 hpc x
    let := HasDerivedCategory.standard U.toScheme.Modules
    exact ⟨U, hx, exists_isStrictlyPerfect_of_torAmplitude hP f
      (fun i hi ↦ ((homologyEpiIsoAbove_iff f).1 hf).2 i (by lia))
        (torAmplitude_derivedRestrict _ h)⟩
  · choose U hx P hP _ _ e using h
    let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
    exact (torAmplitude_iff_of_isOpenCover (U := U) (.mk (top_le_iff.1 fun x _ ↦
      TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩)) E).2 fun x ↦
        (torAmplitude _ a b).prop_of_iso (e x).some (torAmplitude_Q_obj_of_isStrictlyPerfect (hP x))
  · obtain ⟨U, hx, P, hP, _, _, e⟩ := h x
    exact ⟨U, hx, P, hP, e⟩

/-- An object of `D(𝒪_X)` with Tor amplitude in `[a, b]` is perfect as soon as it is
`(a - 1)`-pseudo-coherent (Stacks, Lemma 20.49.4, Tag 08CP). -/
theorem isPerfect_of_torAmplitude_of_isPseudoCoherentGE {E : DerivedCategory X.Modules}
    (hE : torAmplitude X.Modules a b E) (hpc : isPseudoCoherentGE X (a - 1) E) : isPerfect X E :=
  (isPerfect_iff E).2 fun x ↦
    let ⟨U, hx, P, hP, _, _, e⟩ := (torAmplitude_and_isPseudoCoherentGE_iff E).1 ⟨hE, hpc⟩ x
    ⟨U, hx, P, hP, e⟩

/-- Perfect objects have locally finite Tor amplitude. -/
theorem isPerfect_le_locallyFiniteTorAmplitude :
    isPerfect X ≤ locallyFiniteTorAmplitude X := by
  refine fun E hE ↦ (locallyFiniteTorAmplitude_iff E).2 fun x ↦ ?_
  obtain ⟨U, hx, P, hP, ⟨e⟩⟩ := (isPerfect_iff E).1 hE x
  let := HasDerivedCategory.standard U.toScheme.Modules
  obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ P).1 ((isStrictlyPerfect_iff P).1 hP).1
  exact ⟨U, hx, finiteTorAmplitude_iff.2 ⟨a, b, (torAmplitude _ a b).prop_of_iso e
    (torAmplitude_Q_obj_of_isStrictlyPerfect hP)⟩⟩

/-- **Perfect means pseudo-coherent of locally finite Tor amplitude** (Stacks, Lemma 20.49.5,
Tag 08CQ; TT90, Proposition 2.2.12). An object of `D(𝒪_X)` is perfect if and only if it is
pseudo-coherent and has locally finite Tor amplitude. -/
theorem isPerfect_iff_isPseudoCoherentComplex_and_locallyFiniteTorAmplitude
    (E : DerivedCategory X.Modules) :
    isPerfect X E ↔ IsPseudoCoherentComplex E ∧ locallyFiniteTorAmplitude X E := by
  refine ⟨fun h ↦ ⟨isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE.2 fun m ↦
    isPerfect_le_isPseudoCoherentGE m E h, isPerfect_le_locallyFiniteTorAmplitude E h⟩,
    fun ⟨hpc, h⟩ ↦ ?_⟩
  choose U hx h using (locallyFiniteTorAmplitude_iff E).1 h
  let (x : X) : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  refine (isPerfect_iff_of_isOpenCover (U := U) (.mk (top_le_iff.1 fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩)) E).2 fun x ↦ ?_
  obtain ⟨a, b, h⟩ := finiteTorAmplitude_iff.1 (h x)
  exact isPerfect_of_torAmplitude_of_isPseudoCoherentGE h (isPseudoCoherentGE_derivedRestrict _
    (isPseudoCoherentComplex_iff_forall_isPseudoCoherentGE.1 hpc _))

/-- On a quasi-compact scheme, an object of `D(𝒪_X)` is perfect if and only if it is pseudo-coherent
and has finite Tor amplitude. -/
theorem isPerfect_iff_isPseudoCoherentComplex_and_finiteTorAmplitude [CompactSpace X]
    (E : DerivedCategory X.Modules) :
    isPerfect X E ↔ IsPseudoCoherentComplex E ∧ finiteTorAmplitude X.Modules E := by
  rw [isPerfect_iff_isPseudoCoherentComplex_and_locallyFiniteTorAmplitude,
    locallyFiniteTorAmplitude_eq_finiteTorAmplitude]

end AlgebraicGeometry.Scheme.Modules
