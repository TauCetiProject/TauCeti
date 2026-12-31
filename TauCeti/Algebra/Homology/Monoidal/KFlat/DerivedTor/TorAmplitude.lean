/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Zero

/-!
# Tor amplitude and flat representatives

Let `C` be an abelian braided monoidal category with right exact tensor product and flat
resolutions, for example sheaves of modules over a sheaf of commutative rings. A complex of flat
objects concentrated in degrees `[a, b]` has Tor amplitude in `[a, b]`
(`DerivedCategory.torAmplitude_Q_obj_of_flat`). This file proves the converse: an object with Tor
amplitude in `[a, b]` which is represented by a complex `P` vanishing in degrees `> b`, with flat
terms in degrees `> a`, is represented by the canonical truncation `τ_{≥ a} P`, and this is a
complex of flat objects concentrated in degrees `[a, b]`.

Only the lowest term of `τ_{≥ a} P`, the cokernel of `Pᵃ⁻¹ ⟶ Pᵃ`, needs an argument. It is the third
object of a distinguished triangle whose other two objects are `τ_{≥ a} P` and a complex of flat
objects in degrees `[a + 1, b]`. So, placed in degree `a`, it has Tor amplitude in `[a, b]`, and its
`Tor₁` vanishes.

## Main results

* `DerivedCategory.torAmplitude_singleFunctor_obj_iff`: an object placed in degree `n` has Tor
  amplitude in `[n, n]` if and only if it is flat.
* `CochainComplex.preservesFiniteLimits_tensorLeft_X_of_torAmplitude`: a complex with Tor amplitude
  in `[a, b]`, concentrated in these degrees and with flat terms above `a`, has a flat lowest term.
* `DerivedCategory.exists_flat_iso_of_torAmplitude`: flat representatives in degrees `[a, b]`.

## References

* [Stacks Project, Lemma 20.48.2](https://stacks.math.columbia.edu/tag/08CH) and
  [Lemma 20.48.3](https://stacks.math.columbia.edu/tag/08CI), for ringed spaces.
-/

public section

noncomputable section

universe w

open CategoryTheory Limits HomologicalComplex Pretriangulated TauCeti

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C] [HasFlatResolutions C]
  [∀ X : C, PreservesFiniteColimits (MonoidalCategory.tensorLeft X)]

namespace DerivedCategory

variable {a b n : ℤ}

/-- An object which, placed in degree `n`, has Tor amplitude in `[n, b]` for some `b` is flat. -/
theorem preservesFiniteLimits_tensorLeft_of_torAmplitude {M : C}
    (h : torAmplitude C n b ((singleFunctor C n).obj M)) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft M) := by
  refine (preservesFiniteLimits_tensorLeft_iff_isZero_derivedTor_one M).2 fun Y ↦ ?_
  have e : (singleFunctor C n).obj M ≅ ((singleFunctor C 0).obj M)⟦-n⟧ :=
    (((singleFunctors C).shiftIso (-n) n 0 (by simp)).app M).symm
  have h' := (torAmplitude_shift_iff (-n)).1 ((torAmplitude C n b).prop_of_iso e h)
  exact torAmplitude_iff.1 h' Y _ (.inl (by simp))

/-- An object `M` is flat exactly when, placed in degree `n`, it has Tor amplitude in `[n, n]`. -/
theorem torAmplitude_singleFunctor_obj_iff {M : C} :
    torAmplitude C n n ((singleFunctor C n).obj M) ↔
      PreservesFiniteLimits (MonoidalCategory.tensorLeft M) :=
  ⟨preservesFiniteLimits_tensorLeft_of_torAmplitude,
    fun _ ↦ torAmplitude_singleFunctor_obj_of_flat M n⟩

end DerivedCategory

namespace CochainComplex

open DerivedCategory

variable {a b : ℤ}

/-- Let `L` be a complex concentrated in degrees `[a, b]` whose terms in degrees `> a` are flat. If
`L` has Tor amplitude in `[a, b]`, then all its terms are flat, including the one in degree `a`
(compare Stacks, Lemma 20.48.2, Tag 08CH). -/
theorem preservesFiniteLimits_tensorLeft_X_of_torAmplitude (L : CochainComplex C ℤ)
    [L.IsStrictlyGE a] [L.IsStrictlyLE b]
    (hL : ∀ i, a < i → PreservesFiniteLimits (MonoidalCategory.tensorLeft (L.X i)))
    (h : torAmplitude C a b (Q.obj L)) (i : ℤ) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft (L.X i)) := by
  let P : ObjectProperty C :=
    ObjectProperty.preservesFiniteLimits.inverseImage (MonoidalCategory.curriedTensor C)
  have hP₀ {M : C} (hM : IsZero M) : P M :=
    ⟨fun J _ _ ↦ Functor.preservesLimitsOfShape_of_isZero _
      ((MonoidalCategory.curriedTensor C).map_isZero hM) J⟩
  obtain hi | rfl | hi := lt_trichotomy i a
  · exact hP₀ (L.isZero_of_isStrictlyGE a i)
  swap
  · exact hL i hi
  -- The brutal truncations give a triangle `σ_{> i} L ⟶ L ⟶ Lⁱ[-i]`, where `σ_{> i} L` is a complex
  -- of flat objects in degrees `[i + 1, b + 1]`.
  let S := L.stupidTruncShortComplex i
  have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun j ↦
    (L.stupidTruncShortComplexSplitting i j).shortExact
  have (j : ℤ) : PreservesFiniteLimits (MonoidalCategory.tensorLeft (S.X₁.X j)) := by
    by_cases hj : i < j
    · exact L.prop_stupidTrunc_X _ P (fun e ↦ P.prop_of_iso e) (fun _ ↦ hP₀) (hL j hj)
    · exact hP₀ (L.isZero_stupidTrunc_embeddingUpIntGE_X (i + 1) (by lia))
  have : S.X₁.IsStrictlyLE (b + 1) :=
    have : S.X₁.IsStrictlyLE b := inferInstance
    S.X₁.isStrictlyLE_of_le b _ (by lia)
  have h₃ : torAmplitude C i b (Q.obj S.X₃) :=
    torAmplitude_obj₃_of_distTriang (triangleOfSES_distinguished hS)
      (torAmplitude_Q_obj_of_flat S.X₁) h
  have : S.X₃.IsStrictlyGE i := inferInstance
  have : S.X₃.IsStrictlyLE i := inferInstance
  obtain ⟨M, ⟨e⟩⟩ := S.X₃.exists_iso_single i
  have hM : P M := preservesFiniteLimits_tensorLeft_of_torAmplitude
    ((torAmplitude C i b).prop_of_iso (Q.mapIso e ≪≫ ((singleFunctorIsoCompQ C i).app M).symm) h₃)
  have := L.isIso_πStupidTrunc_f (ComplexShape.embeddingUpIntLE i) (i := 0) (i' := i) (by simp)
  exact P.prop_of_iso (asIso ((L.πStupidTrunc (ComplexShape.embeddingUpIntLE i)).f i) ≪≫
    (HomologicalComplex.eval C _ i).mapIso e ≪≫
      HomologicalComplex.singleObjXSelf (.up ℤ) i M).symm hM

/-- Let `P` be a complex vanishing in degrees `> b` whose terms in degrees `> a` are flat. If its
canonical truncation `τ_{≥ a} P` has Tor amplitude in `[a, b]`, then `τ_{≥ a} P` is a complex of
flat objects. -/
theorem preservesFiniteLimits_tensorLeft_truncGE_X_of_torAmplitude (P : CochainComplex C ℤ)
    [P.IsStrictlyLE b]
    (hP : ∀ i, a < i → PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i)))
    (h : torAmplitude C a b (Q.obj (P.truncGE a))) (i : ℤ) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft ((P.truncGE a).X i)) :=
  (P.truncGE a).preservesFiniteLimits_tensorLeft_X_of_torAmplitude (fun j hj ↦
    have := hP j hj
    preservesFiniteLimits_of_natIso
      ((MonoidalCategory.curriedTensor C).mapIso (P.truncGEXIso a j hj).symm)) h i

/-- **Flat representatives.** If an object `K` with Tor amplitude in `[a, b]` is represented by a
complex vanishing in degrees `> b` whose terms in degrees `> a` are flat, then it is represented by
a complex of flat objects concentrated in degrees `[a, b]`. -/
theorem _root_.DerivedCategory.exists_flat_iso_of_torAmplitude {K : DerivedCategory C}
    (hK : torAmplitude C a b K) (P : CochainComplex C ℤ) [P.IsStrictlyLE b]
    (hP : ∀ i, a < i → PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i)))
    (e : Q.obj P ≅ K) :
    ∃ L : CochainComplex C ℤ, L.IsStrictlyGE a ∧ L.IsStrictlyLE b ∧
      (∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (L.X i))) ∧
        Nonempty (Q.obj L ≅ K) := by
  have hK := (torAmplitude C a b).prop_of_iso e.symm hK
  have : P.IsGE a := (isGE_Q_obj_iff P a).1 (isGE_and_isLE_of_torAmplitude hK).1
  let e' := asIso (Q.map (P.πTruncGE a))
  exact ⟨P.truncGE a, inferInstance, inferInstance,
    P.preservesFiniteLimits_tensorLeft_truncGE_X_of_torAmplitude hP
      ((torAmplitude C a b).prop_of_iso e' hK), ⟨e'.symm ≪≫ e⟩⟩

end CochainComplex
