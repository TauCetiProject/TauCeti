/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Reduced
import Mathlib.CategoryTheory.Limits.Connected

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

* `SSet.preservesColimitsOfShape_augmentedChainComplexFunctor`: the augmented chain complex functor
  preserves connected colimits.
* `SSet.shortExact_augmentedMayerVietorisShortComplex`: the short exact sequence.
* `SSet.augmentedMayerVietorisδ`: its connecting morphism, natural in maps of pushout squares by
  `SSet.augmentedMayerVietorisδ_naturality`.
* `SSet.isIso_augmentedMayerVietorisδ`: it is an isomorphism when `X₂` and `X₃` are acyclic in the
  two degrees concerned.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.2, the
  Mayer–Vietoris sequences for reduced homology.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u v' u'

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]

section Preadditive

variable [Preadditive C] (R : C)

/-- The degree `0` part of the augmented chain complex is constant. -/
private def augmentedChainComplexEvalZeroIso :
    (Functor.const SSet.{w}).obj R ≅
      (augmentedChainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ 0 :=
  NatIso.ofComponents (fun X ↦ (X.augmentedChainComplexXZeroIso R).symm) fun f ↦ by simp

/-- The degree `n + 1` part of the augmented chain complex is that of `n`-chains. -/
private def augmentedChainComplexEvalSuccIso (n : ℕ) :
    (chainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ n ≅
      (augmentedChainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ (n + 1) :=
  NatIso.ofComponents (fun X : SSet.{w} ↦ (X.augmentedChainComplexXSuccIso R n).symm)
    fun {X Y : SSet.{w}} f ↦ chainComplex_hom_ext (X := X) fun x ↦ by simp

/-- The augmented chain complex functor preserves connected colimits. It does not preserve
coproducts, since the augmented chain complex of every simplicial set is `R` in degree `0`. -/
instance preservesColimitsOfShape_augmentedChainComplexFunctor {J : Type u'} [Category.{v'} J]
    [IsConnected J] [HasColimitsOfShape J (Type w)] :
    PreservesColimitsOfShape J ((augmentedChainComplexFunctor.{w} C).obj R) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun
    | 0 =>
      have : PreservesColimitsOfShape J ((Functor.const SSet.{w}).obj R) :=
        ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨isColimitConstCocone J R⟩⟩⟩
      preservesColimitsOfShape_of_natIso (augmentedChainComplexEvalZeroIso R)
    | n + 1 =>
      -- Degree `n` of the chain complex is by definition evaluation at `⦋n⦌` followed by
      -- `sigmaConst.obj R`.
      have : PreservesColimitsOfShape J
          ((chainComplexFunctor.{w} C).obj R ⋙ HomologicalComplex.eval C _ n) :=
        inferInstanceAs (PreservesColimitsOfShape J
          ((evaluation SimplexCategoryᵒᵖ (Type w)).obj (Opposite.op ⦋n⦌) ⋙ sigmaConst.obj R))
      preservesColimitsOfShape_of_natIso (augmentedChainComplexEvalSuccIso R n)

end Preadditive

section Abelian

variable [Abelian C] (R : C)
  {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- The map of augmented chain complexes induced by a monomorphism is a monomorphism. -/
instance mono_augmentedChainComplexMap [Mono t] : Mono (augmentedChainComplexMap t R) := by
  have key {F G : SSet.{w} ⥤ C} (e : F ≅ G) : Mono (F.map t) → Mono (G.map t) :=
    ((MorphismProperty.monomorphisms C).arrow_mk_iso_iff (Arrow.isoOfNatIso e (Arrow.mk t))).1
  exact HomologicalComplex.mono_of_mono_f _ fun
    | 0 => key (augmentedChainComplexEvalZeroIso R) (inferInstanceAs (Mono (𝟙 R)))
    | n + 1 => key (augmentedChainComplexEvalSuccIso R n) (mono_chainComplexMap_f t R n)

/-- **The reduced Mayer–Vietoris short exact sequence.** For a pushout square of simplicial sets
whose top map is a monomorphism, the short complex
`C(X₁) ⟶ C(X₂) ⊞ C(X₃) ⟶ C(X₄)` of augmented chain complexes is short exact. -/
lemma shortExact_augmentedMayerVietorisShortComplex (sq : IsPushout t l r b) [Mono t] :
    (sq.map ((augmentedChainComplexFunctor C).obj R)).shortComplex.ShortExact where
  exact := (sq.map ((augmentedChainComplexFunctor C).obj R)).exact_shortComplex
  mono_f := mono_of_mono_fac
    (biprod.lift_fst (augmentedChainComplexMap t R) (-augmentedChainComplexMap l R))
  epi_g := (sq.map ((augmentedChainComplexFunctor C).obj R)).epi_shortComplex_g

/-- The connecting morphism of the reduced Mayer–Vietoris sequence, from the homology of the
augmented chain complex of `X₄` in degree `n` to that of `X₁` in degree `m`, where `m + 1 = n`. -/
def augmentedMayerVietorisδ (sq : IsPushout t l r b) [Mono t] (n m : ℕ) (h : m + 1 = n := by lia) :
    (X₄.augmentedChainComplex R).homology n ⟶ (X₁.augmentedChainComplex R).homology m :=
  (shortExact_augmentedMayerVietorisShortComplex R sq).δ n m h

lemma augmentedMayerVietorisδ_def (sq : IsPushout t l r b) [Mono t] (n m : ℕ)
    (h : m + 1 = n := by lia) :
    augmentedMayerVietorisδ R sq n m h =
      (shortExact_augmentedMayerVietorisShortComplex R sq).δ n m h := (rfl)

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
        augmentedMayerVietorisδ R sq' n m h := by
  let F := (augmentedChainComplexFunctor C).obj R
  let φ : (sq.map F).shortComplex ⟶ (sq'.map F).shortComplex :=
    { τ₁ := F.map φ₁
      τ₂ := biprod.map (F.map φ₂) (F.map φ₃)
      τ₃ := F.map φ₄
      comm₁₂ := by
        apply biprod.hom_ext <;> simp [← Functor.map_comp, ht, hl]
      comm₂₃ := by
        apply biprod.hom_ext' <;> simp [← Functor.map_comp, hr, hb] }
  exact HomologicalComplex.HomologySequence.δ_naturality φ
    (shortExact_augmentedMayerVietorisShortComplex R sq)
    (shortExact_augmentedMayerVietorisShortComplex R sq') n m h

end Abelian

end SSet
