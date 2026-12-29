/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
public import TauCeti.Algebra.Homology.HomologySequenceBiprod
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced.Colimit
public import TauCeti.CategoryTheory.Abelian.CommSq.ShortExact

/-!
# The Mayer–Vietoris sequence in reduced homology

Consider a pushout square of simplicial sets
```
     t
 X₁  ⟶  X₂
l|       |r
 v       v
 X₃  ⟶  X₄
     b
```
in which `t` is a monomorphism. The augmented chain complexes `C(Xᵢ)` with coefficients in `R` form
a short exact sequence `C(X₁) ⟶ C(X₂) ⊞ C(X₃) ⟶ C(X₄)`, with first map `(t, -l)` and second map
`r + b`. In the degree of the augmentation it is `R ⟶ R ⊞ R ⟶ R`. Its connecting morphism
goes from the reduced homology of `X₄` to that of `X₁`, one degree lower, and is an isomorphism
when the reduced homology of `X₂` and `X₃` vanishes. This is the form in which the sequence computes
the reduced homology of a suspension, including the suspension of the empty simplicial set.

The unreduced sequence is in `TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris`.

## Main declarations

* `SSet.shortExact_augmentedMayerVietorisShortComplex`: the short exact sequence.
* `SSet.augmentedMayerVietorisδ`: its connecting morphism, natural in maps of pushout squares by
  `SSet.augmentedMayerVietorisδ_naturality` and in the coefficients by
  `SSet.augmentedMayerVietorisδ_coefficient_naturality`.
* `SSet.augmentedMayerVietoris_exact₁`, `SSet.augmentedMayerVietoris_exact₂`,
  `SSet.augmentedMayerVietoris_exact₃`: exactness of the long exact sequence at the reduced homology
  of `X₁`, of `X₂` and `X₃`, and of `X₄`.
* `SSet.isIso_augmentedMayerVietorisδ`: it is an isomorphism when `X₂` and `X₃` are acyclic in the
  two degrees concerned.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.2, the
  Mayer–Vietoris sequences for reduced homology.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- **The reduced Mayer–Vietoris short exact sequence.** For a pushout square of simplicial sets
whose top map is a monomorphism, the short complex
`C(X₁) ⟶ C(X₂) ⊞ C(X₃) ⟶ C(X₄)` of augmented chain complexes is short exact. -/
lemma shortExact_augmentedMayerVietorisShortComplex (sq : IsPushout t l r b) [Mono t] :
    (sq.map ((augmentedChainComplexFunctor C).obj R)).shortComplex.ShortExact :=
  (sq.map ((augmentedChainComplexFunctor C).obj R)).shortExact_shortComplex

/-- The connecting morphism of the reduced Mayer–Vietoris sequence, from the homology of the
augmented chain complex of `X₄` in degree `n` to that of `X₁` in degree `m`, where `m + 1 = n`. -/
def augmentedMayerVietorisδ (sq : IsPushout t l r b) [Mono t] (n m : ℕ) (h : m + 1 = n := by lia) :
    (X₄.augmentedChainComplex R).homology n ⟶ (X₁.augmentedChainComplex R).homology m :=
  (shortExact_augmentedMayerVietorisShortComplex R sq).δ n m h

lemma augmentedMayerVietorisδ_def (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) :
    augmentedMayerVietorisδ R sq n m h =
      (shortExact_augmentedMayerVietorisShortComplex R sq).δ n m h := (rfl)

/-- The reduced Mayer–Vietoris short exact sequence, written with its maps `(t, -l)` and `r + b`. -/
private lemma shortExact_augmentedMayerVietoris (sq : IsPushout t l r b) [Mono t] :
    (ShortComplex.mk
      (biprod.lift (augmentedChainComplexMap t R) (-augmentedChainComplexMap l R))
      (biprod.desc (augmentedChainComplexMap r R) (augmentedChainComplexMap b R))
      (sq.map ((augmentedChainComplexFunctor C).obj R)).shortComplex.zero).ShortExact :=
  -- These are by definition the maps of `CommSq.shortComplex`. For the same reason the connecting
  -- morphism of this sequence is `augmentedMayerVietorisδ` in the proofs below.
  shortExact_augmentedMayerVietorisShortComplex R sq

/-- The reduced Mayer–Vietoris connecting morphism followed by the map `(t_*, -l_*)` is zero. -/
@[reassoc (attr := simp)]
lemma augmentedMayerVietorisδ_comp_biprod_lift (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) :
    augmentedMayerVietorisδ R sq n m h ≫
      biprod.lift (HomologicalComplex.homologyMap (augmentedChainComplexMap t R) m)
        (-HomologicalComplex.homologyMap (augmentedChainComplexMap l R) m) = 0 := by
  rw [← HomologicalComplex.homologyMap_neg]
  exact (shortExact_augmentedMayerVietoris R sq).δ_comp_biprod_lift_homologyMap n m h

/-- The map `r_* + b_*` followed by the reduced Mayer–Vietoris connecting morphism is zero. -/
@[reassoc (attr := simp)]
lemma biprod_desc_comp_augmentedMayerVietorisδ (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) :
    biprod.desc (HomologicalComplex.homologyMap (augmentedChainComplexMap r R) n)
        (HomologicalComplex.homologyMap (augmentedChainComplexMap b R) n) ≫
      augmentedMayerVietorisδ R sq n m h = 0 :=
  (shortExact_augmentedMayerVietoris R sq).biprod_desc_homologyMap_comp_δ n m h

/-- **Exactness of the reduced Mayer–Vietoris sequence at the reduced homology of `X₁`.** -/
lemma augmentedMayerVietoris_exact₁ (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (augmentedMayerVietorisδ_comp_biprod_lift R sq n m h)).Exact := by
  simp only [← HomologicalComplex.homologyMap_neg]
  exact (shortExact_augmentedMayerVietoris R sq).biprod_homology_exact₁ n m h

/-- **Exactness of the reduced Mayer–Vietoris sequence at the reduced homology of `X₂` and `X₃`.**
-/
lemma augmentedMayerVietoris_exact₂ (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (ShortComplex.mk
      (biprod.lift (HomologicalComplex.homologyMap (augmentedChainComplexMap t R) n)
        (-HomologicalComplex.homologyMap (augmentedChainComplexMap l R) n))
      (biprod.desc (HomologicalComplex.homologyMap (augmentedChainComplexMap r R) n)
        (HomologicalComplex.homologyMap (augmentedChainComplexMap b R) n))
      (by simp [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, sq.w])).Exact := by
  simp only [← HomologicalComplex.homologyMap_neg]
  exact (shortExact_augmentedMayerVietoris R sq).biprod_homology_exact₂ n

/-- **Exactness of the reduced Mayer–Vietoris sequence at the reduced homology of `X₄`.** -/
lemma augmentedMayerVietoris_exact₃ (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (biprod_desc_comp_augmentedMayerVietorisδ R sq n m h)).Exact :=
  (shortExact_augmentedMayerVietoris R sq).biprod_homology_exact₃ n m h

/-- **Reduced Mayer–Vietoris for two acyclic pieces.** If the reduced homology of `X₂` and `X₃`
vanishes in the two degrees concerned, then the connecting morphism is an isomorphism. -/
lemma isIso_augmentedMayerVietorisδ (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia)
    (h₂ : (X₂.augmentedChainComplex R).ExactAt n) (h₂' : (X₂.augmentedChainComplex R).ExactAt m)
    (h₃ : (X₃.augmentedChainComplex R).ExactAt n) (h₃' : (X₃.augmentedChainComplex R).ExactAt m) :
    IsIso (augmentedMayerVietorisδ R sq n m h) :=
  (shortExact_augmentedMayerVietorisShortComplex R sq).isIso_δ n m h
    ((HomologicalComplex.exactAt_biprod_iff _ _ n).2 ⟨h₂, h₃⟩).isZero_homology
    ((HomologicalComplex.exactAt_biprod_iff _ _ m).2 ⟨h₂', h₃'⟩).isZero_homology

variable {X₁' X₂' X₃' X₄' : SSet.{w}} {t' : X₁' ⟶ X₂'} {l' : X₁' ⟶ X₃'} {r' : X₂' ⟶ X₄'}
  {b' : X₃' ⟶ X₄'} {φ₁ : X₁ ⟶ X₁'} {φ₂ : X₂ ⟶ X₂'} {φ₃ : X₃ ⟶ X₃'} {φ₄ : X₄ ⟶ X₄'}

/-- **Naturality of the reduced Mayer–Vietoris connecting morphism** in maps of pushout squares. -/
@[reassoc]
lemma augmentedMayerVietorisδ_naturality (sq : IsPushout t l r b) [Mono t]
    (sq' : IsPushout t' l' r' b') [Mono t'] (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l')
    (hr : r ≫ φ₄ = φ₂ ≫ r') (hb : b ≫ φ₄ = φ₃ ≫ b') (n m : ℕ) (h : m + 1 = n := by lia) :
    augmentedMayerVietorisδ R sq n m h ≫
        HomologicalComplex.homologyMap (augmentedChainComplexMap φ₁ R) m =
      HomologicalComplex.homologyMap (augmentedChainComplexMap φ₄ R) n ≫
        augmentedMayerVietorisδ R sq' n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((sq.map ((augmentedChainComplexFunctor C).obj R)).shortComplexMap
      (sq'.map ((augmentedChainComplexFunctor C).obj R)).toCommSq ((CommSq.mk ht).map _).w
        ((CommSq.mk hl).map _).w ((CommSq.mk hr).map _).w ((CommSq.mk hb).map _).w) _ _ n m h

/-- The reduced Mayer–Vietoris connecting morphism is natural in the coefficients. -/
@[reassoc]
lemma augmentedMayerVietorisδ_coefficient_naturality {R R' : C} (φ : R ⟶ R')
    (sq : IsPushout t l r b) [Mono t] (n m : ℕ) (h : m + 1 = n := by lia) :
    augmentedMayerVietorisδ R sq n m h ≫
        HomologicalComplex.homologyMap (((augmentedChainComplexFunctor C).map φ).app X₁) m =
      HomologicalComplex.homologyMap (((augmentedChainComplexFunctor C).map φ).app X₄) n ≫
        augmentedMayerVietorisδ R' sq n m h :=
  let α := (augmentedChainComplexFunctor C).map φ
  HomologicalComplex.HomologySequence.δ_naturality
    ((sq.map _).shortComplexMap (sq.map _).toCommSq (α.naturality t) (α.naturality l)
      (α.naturality r) (α.naturality b)) _ _ n m h

end SSet
