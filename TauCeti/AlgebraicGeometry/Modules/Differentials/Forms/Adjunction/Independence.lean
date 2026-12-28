/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Adjunction
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal.Rank
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.Transport
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Adjunction.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.Immersion
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp

/-!
# The adjunction line bundle does not depend on the embedding

Let `i : X ⟶ P` be a regular immersion of codimension `c` over `Spec R` into a scheme `P` that is
smooth over `Spec R`, with ideal `I`. Its adjunction line bundle is
`ω = i^* det Ω_{P/R} ⊗ det (I/I²)^∨` (`Scheme.Hom.IsRegularImmersion.adjunctionLineBundle`). For two
such immersions `i₁ : X ⟶ P₁` and `i₂ : X ⟶ P₂` this file constructs a canonical isomorphism
`ω₁ ≅ ω₂`, when `P₁` and `P₂` have constant relative dimension over `Spec R`, and proves that these
isomorphisms satisfy the cocycle condition. So `ω` does not depend on the embedding, up to canonical
isomorphism. The cocycle condition is one ingredient of gluing `ω` over local embeddings. The other,
that the comparison isomorphisms are compatible with restriction to opens, is not proved here, and
neither is their compatibility with base change.

The class of `ω` in the Picard group is the same for any two embeddings into smooth
`Spec R`-schemes, without a condition on the relative dimensions.

## The construction

The line `ω` is determined by the evaluation `ω ⊗ det (I/I²) ≅ i^* det Ω_{P/R}`
(`adjunctionEvaluation`). Let `j : X ⟶ Q` be an immersion with ideal `J` and let `p : Q ⟶ P` be a
smooth morphism with `j ≫ p = i`. The conormal sheaves of `i` and `j` and the restrictions of
`Ω_{P/R}` and `Ω_{Q/R}` are related by the short exact sequences

`0 ⟶ I/I² ⟶ J/J² ⟶ j^* Ω_{Q/P} ⟶ 0` and `0 ⟶ i^* Ω_{P/R} ⟶ j^* Ω_{Q/R} ⟶ j^* Ω_{Q/P} ⟶ 0`

with the same third term. Taking determinants, the evaluation for `i` induces an isomorphism
`ω ⊗ det (J/J²) ≅ j^* det Ω_{Q/R}` (`extendEvaluation`). Two immersions `i₁` and `i₂` are compared
through the immersion `(i₁, i₂)` into the product `P₁ ×_R P₂`: both `ω₁ ⊗ det (J/J²)` and
`ω₂ ⊗ det (J/J²)` are identified with `j^* det Ω_{Q/R}`, and `det (J/J²)` is invertible. That
the immersion `(i₁, i₂)` is regular is not needed. The cocycle condition is checked in the triple
product, by transitivity of the determinant of an extension.

The relative dimensions `n₁` and `n₂` of the two ambient schemes are assumed to be constant. Then
`c₁ + n₂ = c₂ + n₁` when `X` is nonempty (`codimension_add_eq_of_nonempty`); for empty `X` the
comparison is the isomorphism of zero modules.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundleIso`: the canonical
  isomorphism between the adjunction line bundles of two embeddings.
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.whiskerRightIso_adjunctionLineBundleIso`: its
  characterization by the evaluations, in any scheme smooth over the product. By
  `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.eq_adjunctionLineBundleIso` it is the only
  isomorphism with this property.
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundleIso_trans`,
  `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundleIso_refl` and
  `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundleIso_symm`: the cocycle
  condition, and its consequences for equal and exchanged embeddings; `simp` uses the forms
  `adjunctionLineBundleIso_hom_comp_hom` and `adjunctionLineBundleIso_inv` for morphisms.
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.mk_adjunctionLineBundle_eq_of_comp_eq`: the
  class of the adjunction line bundle in the Picard group, computed in an immersion into a scheme
  that is smooth over the ambient scheme.
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.mk_adjunctionLineBundle_eq`: this class does not
  depend on the embedding into a smooth `Spec R`-scheme.
* `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.pullback_mk_adjunctionLineBundle_eq`: when the
  base change of `i` to `Spec S` is regular of the same codimension, the pullback of the class is
  the class of any regular immersion of the base change of `X` into a smooth `Spec S`-scheme.

## References

* [The Stacks Project, Lemma 48.29.2](https://stacks.math.columbia.edu/tag/0E9Z).
* [The Stacks Project, Section 0E6N](https://stacks.math.columbia.edu/tag/0E6N).
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open AlgebraicGeometry.Scheme.Modules (isVectorBundleOfRank isVectorBundleOfRank_iff)

universe u

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

variable {X : Scheme.{u}}

local notation "D[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf d) A : X.Modules)

section Extend

variable (R : Type u) [CommRing R] {P Q : Scheme.{u}} {i : X ⟶ P} {j : X ⟶ Q} {p : Q ⟶ P}
  [IsImmersion i] [IsImmersion j] [P.Over (Spec (.of R))] [Q.Over (Spec (.of R))]
  [p.IsOver (Spec (.of R))] [Smooth p] {n r m c d : ℕ}
  [SmoothOfRelativeDimension n (P ↘ Spec (.of R))]
  [SmoothOfRelativeDimension m (Q ↘ Spec (.of R))]

/-- Let `i : X ⟶ P` and `j : X ⟶ Q` be immersions and let `p : Q ⟶ P` be smooth with `j ≫ p = i`. An
isomorphism from `L ⊗ det (I/I²)` to the restriction of `det Ω_{P/R}` induces the analogous
isomorphism for `j`, through the determinants of the conormal sequence and of the cotangent sequence
of `p`. -/
def extendEvaluation {L : X.Modules} (hi : isVectorBundleOfRank X c i.conormalModule)
    (h : j ≫ p = i) (hr : n + r = m) (hd : c + r = d)
    (e : L ⊗ D[c,i.conormalModule] ≅
      D[n,(Scheme.Modules.pullback i).obj (P.relativeDifferentials R)]) :
    L ⊗ D[d,j.conormalModule] ≅ D[m,(Scheme.Modules.pullback j).obj (Q.relativeDifferentials R)] :=
  extendDeterminantIso (C := .ofIsVectorBundleOfRank hi)
    (W := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_relativeDifferentials R i n))
    (E := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_cokernel_cotangentMap R p j hr))
    (shortExact_conormalHom R h)
    (shortExact_pullbackCotangentMap R h) hd hr e

/-- `extendEvaluation` is `extendDeterminantIso` for the conormal sequence and the pullback of the
cotangent sequence of `p`. It is characterized by
`FiniteLocallyFreeSheaf.whiskerLeft_comp_extendDeterminantIso_hom`. -/
theorem extendEvaluation_def {L : X.Modules}
    (hi : isVectorBundleOfRank X c i.conormalModule) (h : j ≫ p = i)
    (hr : n + r = m) (hd : c + r = d)
    (e : L ⊗ D[c,i.conormalModule] ≅
      D[n,(Scheme.Modules.pullback i).obj (P.relativeDifferentials R)]) :
    extendEvaluation R hi h hr hd e =
      extendDeterminantIso (C := .ofIsVectorBundleOfRank hi)
        (W := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_relativeDifferentials R i n))
        (E := .ofIsVectorBundleOfRank
          (isVectorBundleOfRank_pullback_cokernel_cotangentMap R p j hr))
        (shortExact_conormalHom R h)
        (shortExact_pullbackCotangentMap R h) hd hr e :=
  (rfl)

/-- `extendEvaluation` commutes with changing `L` by an isomorphism. -/
theorem extendEvaluation_whiskerRightIso {L L₂ : X.Modules}
    (hi : isVectorBundleOfRank X c i.conormalModule) (h : j ≫ p = i) (hr : n + r = m)
    (hd : c + r = d) (θ : L ≅ L₂)
    (e : L₂ ⊗ D[c,i.conormalModule] ≅
      D[n,(Scheme.Modules.pullback i).obj (P.relativeDifferentials R)]) :
    extendEvaluation R hi h hr hd (whiskerRightIso θ _ ≪≫ e) =
      whiskerRightIso θ _ ≪≫ extendEvaluation R hi h hr hd e :=
  extendDeterminantIso_whiskerRightIso (C := .ofIsVectorBundleOfRank hi)
    (W := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_relativeDifferentials R i n))
    (E := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_cokernel_cotangentMap R p j hr))
    (shortExact_conormalHom R h)
    (shortExact_pullbackCotangentMap R h) hd hr θ e

/-- `extendEvaluation` is transitive in towers of smooth morphisms. -/
theorem extendEvaluation_comp {Q' : Scheme.{u}} {j' : X ⟶ Q'} {q : Q' ⟶ Q} [IsImmersion j']
    [Q'.Over (Spec (.of R))] [q.IsOver (Spec (.of R))] [Smooth q] {r' m' d' s : ℕ}
    [SmoothOfRelativeDimension m' (Q' ↘ Spec (.of R))] {L : X.Modules}
    (hi : isVectorBundleOfRank X c i.conormalModule) (h : j ≫ p = i) (hr : n + r = m)
    (hd : c + r = d) (hj : isVectorBundleOfRank X d j.conormalModule) (h' : j' ≫ q = j)
    (hr' : m + r' = m') (hd' : d + r' = d')
    (h'' : j' ≫ q ≫ p = i) (hs : n + s = m') (hs' : c + s = d')
    (e : L ⊗ D[c,i.conormalModule] ≅
      D[n,(Scheme.Modules.pullback i).obj (P.relativeDifferentials R)]) :
    extendEvaluation R hj h' hr' hd' (extendEvaluation R hi h hr hd e) =
      extendEvaluation R hi h'' hs hs' e := by
  obtain ⟨π₁, π₂, hπ, hG, h₁, h₂⟩ :=
    (shortExact_pullbackCotangentMap R h).exists_shortExact_quotients
    (shortExact_pullbackCotangentMap R h') (shortExact_pullbackCotangentMap R h'')
    (pullbackCotangentMap_comp R h h' h'')
  have h₃ : conormalRelativeDifferential R j' (q ≫ p) ≫ π₂ =
      conormalRelativeDifferential R j' q := by
    rw [← conormalMap_comp_map_cokernel_π, Category.assoc, h₂,
      conormalMap_comp_map_cokernel_π]
  have h₄ : conormalHom h' ≫ conormalRelativeDifferential R j' (q ≫ p) =
      conormalRelativeDifferential R j p ≫ π₁ := by
    rw [← conormalMap_comp_map_cokernel_π, conormalHom_comp_conormalMap_assoc, h₁,
      conormalMap_comp_map_cokernel_π_assoc]
  exact extendDeterminantIso_trans (C := .ofIsVectorBundleOfRank hi)
    (W := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_relativeDifferentials R i n))
    (C₁ := .ofIsVectorBundleOfRank hj)
    (W₁ := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_relativeDifferentials R j m))
    (P := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_cokernel_cotangentMap R p j hr))
    (Q := .ofIsVectorBundleOfRank (isVectorBundleOfRank_pullback_cokernel_cotangentMap R q j' hr'))
    (G := .ofIsVectorBundleOfRank
      (isVectorBundleOfRank_pullback_cokernel_cotangentMap R (q ≫ p) j' hs))
    (shortExact_conormalHom R h) (shortExact_conormalHom R h') (shortExact_conormalHom R h'')
    (shortExact_pullbackCotangentMap R h) (shortExact_pullbackCotangentMap R h')
    (shortExact_pullbackCotangentMap R h'') hG (by omega) hd hd' hs' hr hr' hs
    (conormalHom_comp h h' h'') h₃ h₄ (pullbackCotangentMap_comp R h h' h'') h₂ h₁ e

end Extend

namespace IsRegularImmersion

section Evaluation

variable {P : Scheme.{u}} {i : X ⟶ P} [IsImmersion i] {c : ℕ} (h : i.IsRegularImmersion c)
  (R : Type u) [CommRing R] [P.Over (Spec (.of R))]

variable (n : ℕ) [Smooth (P ↘ Spec (.of R))] [SmoothOfRelativeDimension n (P ↘ Spec (.of R))]

variable (i) in
/-- The restriction to `X` of the canonical bundle of the ambient scheme is the determinant of the
restriction of its differentials. -/
def pullbackAmbientDeterminantIso :
    ((InvertibleSheaf.pullback i).obj
        (det (FiniteLocallyFreeSheaf.relativeDifferentials R P))).obj ≅
      D[n,(Scheme.Modules.pullback i).obj (P.relativeDifferentials R)] :=
  (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback i).mapIso
      (eqToIso (congrArg det (FixedRank.relativeDifferentials_obj R P n).symm) ≪≫
        detIsoDeterminant (FixedRank.relativeDifferentials R P n)) ≪≫
    (pullbackDeterminantIso i n).app _) ≪≫
    eqToIso ((determinant_obj_obj ((FixedRank.pullback i).obj _)).trans (congrArg (D[n,·]) (by
      rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
        FixedRank.relativeDifferentials_obj_obj])))

omit [IsImmersion i] in
variable (i) in
/-- `pullbackAmbientDeterminantIso` is the comparison `det Ω_{P/R} ≅ ⋀ⁿ Ω_{P/R}`, pulled back to
`X`, followed by the compatibility of determinants with pullback. -/
theorem pullbackAmbientDeterminantIso_def :
    pullbackAmbientDeterminantIso i R n =
      (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback i).mapIso
          (eqToIso (congrArg det (FixedRank.relativeDifferentials_obj R P n).symm) ≪≫
            detIsoDeterminant (FixedRank.relativeDifferentials R P n)) ≪≫
        (pullbackDeterminantIso i n).app _) ≪≫
        eqToIso ((determinant_obj_obj ((FixedRank.pullback i).obj _)).trans (congrArg (D[n,·]) (by
          rw [FixedRank.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj,
            FixedRank.relativeDifferentials_obj_obj]))) :=
  (rfl)

/-- The evaluation isomorphism `ω ⊗ det (I/I²) ≅ i^* det Ω_{P/R}` of the adjunction line bundle
`ω = i^* det Ω_{P/R} ⊗ det (I/I²)^∨` of a regular immersion `i : X ⟶ P`. -/
def adjunctionEvaluation :
    (h.adjunctionLineBundle R).obj ⊗ D[c,i.conormalModule] ≅
      D[n,(Scheme.Modules.pullback i).obj (P.relativeDifferentials R)] :=
  let A := (InvertibleSheaf.pullback i).obj (det (FiniteLocallyFreeSheaf.relativeDifferentials R P))
  let K := (determinant X c).obj h.conormal
  whiskerRightIso ((ObjectProperty.ι _).mapIso (eqToIso (h.adjunctionLineBundle_def R)) ≪≫
      InvertibleSheaf.tensorProductObjIso A K.dual) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso A.obj (whiskerLeftIso K.dual.obj
        (eqToIso (by rw [determinant_obj_obj, h.conormal_obj_obj])) ≪≫
      β_ _ _ ≪≫ InvertibleSheaf.evaluationDualIso K) ≪≫ ρ_ _ ≪≫
    pullbackAmbientDeterminantIso i R n

/-- `adjunctionEvaluation` is the evaluation `det (I/I²)^∨ ⊗ det (I/I²) ≅ 𝒪_X`, tensored with
`i^* det Ω_{P/R}` and followed by `pullbackAmbientDeterminantIso`. -/
theorem adjunctionEvaluation_def :
    letI A := (InvertibleSheaf.pullback i).obj
      (det (FiniteLocallyFreeSheaf.relativeDifferentials R P))
    letI K := (determinant X c).obj h.conormal
    h.adjunctionEvaluation R n =
      whiskerRightIso ((ObjectProperty.ι _).mapIso (eqToIso (h.adjunctionLineBundle_def R)) ≪≫
          InvertibleSheaf.tensorProductObjIso A K.dual) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso A.obj (whiskerLeftIso K.dual.obj
            (eqToIso (by rw [determinant_obj_obj, h.conormal_obj_obj])) ≪≫
          β_ _ _ ≪≫ InvertibleSheaf.evaluationDualIso K) ≪≫ ρ_ _ ≪≫
        pullbackAmbientDeterminantIso i R n :=
  (rfl)

end Evaluation

section PicardClass

variable (R : Type u) [CommRing R]

/-- **The class of the adjunction line bundle in a smooth tower.** Let `i : X ⟶ P` be a regular
immersion into a smooth `Spec R`-scheme, let `p : Q ⟶ P` be smooth and let `j : X ⟶ Q` be an
immersion with ideal `J` and `j ≫ p = i`. The class of the adjunction line bundle of `i` is
`[j^* det Ω_{Q/R}] * [det (J/J²)]⁻¹`. -/
theorem mk_adjunctionLineBundle_eq_of_comp_eq {P Q : Scheme.{u}} {i : X ⟶ P} {j : X ⟶ Q}
    [IsImmersion i] [IsImmersion j] {c : ℕ} (h : i.IsRegularImmersion c) [P.Over (Spec (.of R))]
    [Smooth (P ↘ Spec (.of R))] [Q.Over (Spec (.of R))] [Smooth (Q ↘ Spec (.of R))] {p : Q ⟶ P}
    [p.IsOver (Spec (.of R))] [Smooth p] (hj : j ≫ p = i)
    (hJ : Scheme.Modules.isFiniteLocallyFree X j.conormalModule) :
    LineBundleClass.mk (h.adjunctionLineBundle R) =
      LineBundleClass.pullback j
          (LineBundleClass.mk (det (FiniteLocallyFreeSheaf.relativeDifferentials R Q))) *
        (LineBundleClass.mk (det ⟨j.conormalModule, hJ⟩))⁻¹ := by
  -- The class of the pullback of `det Ω`, as the class of the determinant of the pullback of `Ω`.
  have key {Y : Scheme.{u}} [Y.Over (Spec (.of R))] [Smooth (Y ↘ Spec (.of R))] (f : X ⟶ Y) :
      ∃ E : FiniteLocallyFreeSheaf X,
        E.obj = (Scheme.Modules.pullback f).obj (Y.relativeDifferentials R) ∧
        LineBundleClass.pullback f
          (LineBundleClass.mk (det (FiniteLocallyFreeSheaf.relativeDifferentials R Y))) =
            LineBundleClass.mk (det E) := by
    refine ⟨(FiniteLocallyFreeSheaf.pullback f).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R Y), ?_, ?_⟩
    · rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    · rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
      exact ⟨(ObjectProperty.ι _).mapIso (pullbackDetIso f _)⟩
  obtain ⟨⟨_, hE⟩, rfl, eP⟩ := key i
  obtain ⟨⟨_, hF⟩, rfl, eQ⟩ := key j
  let G : FiniteLocallyFreeSheaf X := ⟨_, Scheme.Modules.isFiniteLocallyFree_pullback j
    (isFiniteLocallyFree_cokernel_cotangentMap R p)⟩
  let C : FiniteLocallyFreeSheaf X := ⟨i.conormalModule, h.isFiniteLocallyFree_conormal⟩
  have hC : LineBundleClass.mk ((determinant X c).obj h.conormal) = LineBundleClass.mk (det C) := by
    have hC' : h.conormal.obj = C := ObjectProperty.FullSubcategory.ext h.conormal_obj_obj
    rw [← hC', LineBundleClass.mk_eq_mk_iff]
    exact ⟨(ObjectProperty.ι _).mapIso (detIsoDeterminant h.conormal).symm⟩
  have h₁ := LineBundleClass.mk_det_of_shortExact (E := C)
    (F := ⟨j.conormalModule, hJ⟩) (G := G) (shortExact_conormalHom R hj)
  have h₂ := LineBundleClass.mk_det_of_shortExact (E := ⟨_, hE⟩) (F := ⟨_, hF⟩) (G := G)
    (shortExact_pullbackCotangentMap R hj)
  rw [h.mk_adjunctionLineBundle, eP, eQ, hC, h₁, h₂, ← div_eq_mul_inv, ← div_eq_mul_inv,
    mul_div_mul_right_eq_div]

end PicardClass

section Independence

variable (R : Type u) [CommRing R] {P₁ P₂ P₃ : Scheme.{u}} {i₁ : X ⟶ P₁} {i₂ : X ⟶ P₂}
  {i₃ : X ⟶ P₃} [IsImmersion i₁] [IsImmersion i₂] [IsImmersion i₃] {c₁ c₂ c₃ : ℕ}
  (h₁ : i₁.IsRegularImmersion c₁) (h₂ : i₂.IsRegularImmersion c₂) (h₃ : i₃.IsRegularImmersion c₃)
  [P₁.Over (Spec (.of R))] [P₂.Over (Spec (.of R))] [P₃.Over (Spec (.of R))] (n₁ n₂ n₃ : ℕ)
  [Smooth (P₁ ↘ Spec (.of R))] [SmoothOfRelativeDimension n₁ (P₁ ↘ Spec (.of R))]
  [Smooth (P₂ ↘ Spec (.of R))] [SmoothOfRelativeDimension n₂ (P₂ ↘ Spec (.of R))]
  [Smooth (P₃ ↘ Spec (.of R))] [SmoothOfRelativeDimension n₃ (P₃ ↘ Spec (.of R))]

section Dominating

variable {Q : Scheme.{u}} {j : X ⟶ Q} [IsImmersion j] [Q.Over (Spec (.of R))] {p₁ : Q ⟶ P₁}
  {p₂ : Q ⟶ P₂} [p₁.IsOver (Spec (.of R))] [p₂.IsOver (Spec (.of R))] [Smooth p₁] [Smooth p₂]
  {m d r₁ r₂ : ℕ} [SmoothOfRelativeDimension m (Q ↘ Spec (.of R))]
  (hj₁ : j ≫ p₁ = i₁) (hj₂ : j ≫ p₂ = i₂) (hr₁ : n₁ + r₁ = m) (hr₂ : n₂ + r₂ = m)
  (hd₁ : c₁ + r₁ = d) (hd₂ : c₂ + r₂ = d)

/-- The comparison of two adjunction line bundles through an immersion into a scheme that is smooth
over both ambient schemes. -/
private def comparison :
    (h₁.adjunctionLineBundle R).obj ≅ (h₂.adjunctionLineBundle R).obj :=
  haveI := isEquivalence_tensorRight_exteriorPower
    (isVectorBundleOfRank_conormal_of_comp_eq R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁)
  isoOfTensorIso (T := D[d,j.conormalModule])
    (extendEvaluation R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁
      (h₁.adjunctionEvaluation R n₁))
    (extendEvaluation R h₂.isVectorBundleOfRank_conormal hj₂ hr₂ hd₂
      (h₂.adjunctionEvaluation R n₂))

private theorem whiskerRightIso_comparison :
    whiskerRightIso (comparison R h₁ h₂ n₁ n₂ hj₁ hj₂ hr₁ hr₂ hd₁ hd₂) D[d,j.conormalModule] ≪≫
        extendEvaluation R h₂.isVectorBundleOfRank_conormal hj₂ hr₂ hd₂
          (h₂.adjunctionEvaluation R n₂) =
      extendEvaluation R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁
        (h₁.adjunctionEvaluation R n₁) :=
  haveI := isEquivalence_tensorRight_exteriorPower
    (isVectorBundleOfRank_conormal_of_comp_eq R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁)
  whiskerRightIso_isoOfTensorIso _ _

/-- An isomorphism that intertwines the extended evaluations is the comparison. -/
private theorem eq_comparison
    {θ : (h₁.adjunctionLineBundle R).obj ≅ (h₂.adjunctionLineBundle R).obj}
    (h : whiskerRightIso θ D[d,j.conormalModule] ≪≫
        extendEvaluation R h₂.isVectorBundleOfRank_conormal hj₂ hr₂ hd₂
          (h₂.adjunctionEvaluation R n₂) =
      extendEvaluation R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁
        (h₁.adjunctionEvaluation R n₁)) :
    θ = comparison R h₁ h₂ n₁ n₂ hj₁ hj₂ hr₁ hr₂ hd₁ hd₂ :=
  haveI := isEquivalence_tensorRight_exteriorPower
    (isVectorBundleOfRank_conormal_of_comp_eq R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁)
  eq_isoOfTensorIso h

/-- The comparison does not change when the dominating immersion is replaced by one that is smooth
over it. -/
private theorem comparison_eq_of_smooth {Q' : Scheme.{u}} {j' : X ⟶ Q'} [IsImmersion j']
    [Q'.Over (Spec (.of R))] {q : Q' ⟶ Q} {p₁' : Q' ⟶ P₁} {p₂' : Q' ⟶ P₂}
    [q.IsOver (Spec (.of R))] [p₁'.IsOver (Spec (.of R))] [p₂'.IsOver (Spec (.of R))] [Smooth q]
    [Smooth p₁'] [Smooth p₂'] {m' d' r r₁' r₂' : ℕ}
    [SmoothOfRelativeDimension m' (Q' ↘ Spec (.of R))] (hq : j' ≫ q = j) (hq₁ : q ≫ p₁ = p₁')
    (hq₂ : q ≫ p₂ = p₂') (hr : m + r = m') (hj₁' : j' ≫ p₁' = i₁) (hj₂' : j' ≫ p₂' = i₂)
    (hr₁' : n₁ + r₁' = m') (hr₂' : n₂ + r₂' = m') (hd₁' : c₁ + r₁' = d') (hd₂' : c₂ + r₂' = d') :
    comparison R h₁ h₂ n₁ n₂ hj₁ hj₂ hr₁ hr₂ hd₁ hd₂ =
      comparison R h₁ h₂ n₁ n₂ hj₁' hj₂' hr₁' hr₂' hd₁' hd₂' := by
  subst hq₁ hq₂
  refine eq_comparison R h₁ h₂ n₁ n₂ hj₁' hj₂' hr₁' hr₂' hd₁' hd₂' ?_
  have hj := isVectorBundleOfRank_conormal_of_comp_eq R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁
  have hd : d + r = d' := by omega
  have key := congrArg (extendEvaluation R hj hq hr hd)
    (whiskerRightIso_comparison R h₁ h₂ n₁ n₂ hj₁ hj₂ hr₁ hr₂ hd₁ hd₂)
  rw [extendEvaluation_whiskerRightIso] at key
  rwa [extendEvaluation_comp R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁ hj hq hr hd hj₁'
      hr₁' hd₁',
    extendEvaluation_comp R h₂.isVectorBundleOfRank_conormal hj₂ hr₂ hd₂ hj hq hr hd hj₂'
      hr₂' hd₂'] at key

end Dominating

section Product

variable (P₁ P₂) in
/-- The product of the ambient schemes over `Spec R`. -/
private abbrev product : Scheme.{u} :=
  pullback (P₁ ↘ Spec (.of R)) (P₂ ↘ Spec (.of R))

private local instance productOver : (product R P₁ P₂).Over (Spec (.of R)) :=
  ⟨pullback.fst _ _ ≫ (P₁ ↘ Spec (.of R))⟩

private local instance isOver_fst :
    Scheme.Hom.IsOver (pullback.fst _ _ : product R P₁ P₂ ⟶ P₁) (Spec (.of R)) :=
  ⟨rfl⟩

private local instance isOver_snd :
    Scheme.Hom.IsOver (pullback.snd _ _ : product R P₁ P₂ ⟶ P₂) (Spec (.of R)) :=
  ⟨pullback.condition.symm⟩

omit [Smooth (P₁ ↘ Spec (.of R))] [Smooth (P₂ ↘ Spec (.of R))] in
private theorem smooth_product : SmoothOfRelativeDimension (n₁ + n₂)
    (product R P₁ P₂ ↘ Spec (.of R)) := by
  rw [add_comm]
  exact inferInstanceAs (SmoothOfRelativeDimension (n₂ + n₁)
    (pullback.fst (P₁ ↘ Spec (.of R)) (P₂ ↘ Spec (.of R)) ≫ (P₁ ↘ Spec (.of R))))

include h₁ h₂ in
omit [Smooth (P₁ ↘ Spec (.of R))] [Smooth (P₂ ↘ Spec (.of R))] in
/-- The difference `n - c` of the relative dimension of the ambient scheme and the codimension is
the same for two regular immersions of a nonempty scheme into smooth schemes. -/
theorem codimension_add_eq_of_nonempty [Nonempty X]
    (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R))) : c₁ + n₂ = c₂ + n₁ := by
  have := SmoothOfRelativeDimension.smooth n₁ (P₁ ↘ Spec (.of R))
  have := SmoothOfRelativeDimension.smooth n₂ (P₂ ↘ Spec (.of R))
  have := smooth_product R (P₁ := P₁) (P₂ := P₂) n₁ n₂
  obtain ⟨_, h⟩ := isVectorBundleOfRank_iff.mp <| isVectorBundleOfRank_conormal_of_comp_eq R
    h₁.isVectorBundleOfRank_conormal (pullback.lift_fst i₁ i₂ w) (rfl : n₁ + n₂ = _) rfl
  obtain ⟨_, h'⟩ := isVectorBundleOfRank_iff.mp <| isVectorBundleOfRank_conormal_of_comp_eq R
    h₂.isVectorBundleOfRank_conormal (pullback.lift_snd i₁ i₂ w) (add_comm n₂ n₁) rfl
  let x := Classical.arbitrary X
  exact ((isConstantRank_iff _ _).mp h x).symm.trans ((isConstantRank_iff _ _).mp h' x)

/-- **The adjunction line bundle does not depend on the embedding.** Let `i₁ : X ⟶ P₁` and
`i₂ : X ⟶ P₂` be regular immersions over `Spec R`, of codimensions `c₁` and `c₂`, into schemes
smooth over `Spec R` of relative dimensions `n₁` and `n₂`. This is the
canonical isomorphism from the adjunction line bundle `i₁^* det Ω_{P₁/R} ⊗ det (I₁/I₁²)^∨` to that
of `i₂`, obtained by comparing both with the immersion `(i₁, i₂)` of `X` into `P₁ ×_R P₂`. If `X` is
empty, both line bundles are zero. -/
def adjunctionLineBundleIso
    (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R))) :
    h₁.adjunctionLineBundle R ≅ h₂.adjunctionLineBundle R :=
  haveI := smooth_product R (P₁ := P₁) (P₂ := P₂) n₁ n₂
  open Classical in
  ObjectProperty.isoMk _ <| if hX : Nonempty X then
    comparison R h₁ h₂ n₁ n₂ (pullback.lift_fst i₁ i₂ w) (pullback.lift_snd i₁ i₂ w) rfl
      (add_comm n₂ n₁) rfl (codimension_add_eq_of_nonempty R h₁ h₂ n₁ n₂ w).symm
  else
    haveI := not_nonempty_iff.mp hX
    (Scheme.Modules.isZero_of_isEmpty _).iso (Scheme.Modules.isZero_of_isEmpty _)

/-- The adjunction line bundles of immersions of the empty scheme have only one isomorphism between
them. -/
private theorem adjunctionLineBundle_iso_ext [IsEmpty X]
    (θ θ' : (h₁.adjunctionLineBundle R).obj ≅ (h₂.adjunctionLineBundle R).obj) : θ = θ' :=
  Iso.ext ((Scheme.Modules.isZero_of_isEmpty _).eq_of_src _ _)

/-- The comparison of the adjunction line bundles of `i₁` and `i₂` can be computed with any
immersion `j : X ⟶ Q` over both, for `Q` smooth over `P₁ ×_R P₂`. -/
private theorem adjunctionLineBundleIso_eq_comparison
    (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R)))
    {Q : Scheme.{u}} {j : X ⟶ Q} [IsImmersion j] [Q.Over (Spec (.of R))] {p₁ : Q ⟶ P₁}
    {p₂ : Q ⟶ P₂} [p₁.IsOver (Spec (.of R))] [p₂.IsOver (Spec (.of R))] [Smooth p₁] [Smooth p₂]
    {m d r₁ r₂ : ℕ} [SmoothOfRelativeDimension m (Q ↘ Spec (.of R))]
    (hj₁ : j ≫ p₁ = i₁) (hj₂ : j ≫ p₂ = i₂) (hr₁ : n₁ + r₁ = m) (hr₂ : n₂ + r₂ = m)
    (hd₁ : c₁ + r₁ = d) (hd₂ : c₂ + r₂ = d) (q : Q ⟶ product R P₁ P₂) [Smooth q]
    (hq₁ : q ≫ pullback.fst _ _ = p₁) (hq₂ : q ≫ pullback.snd _ _ = p₂) {r : ℕ}
    (hr : n₁ + n₂ + r = m) :
    (ObjectProperty.ι _).mapIso (adjunctionLineBundleIso R h₁ h₂ n₁ n₂ w) =
      comparison R h₁ h₂ n₁ n₂ hj₁ hj₂ hr₁ hr₂ hd₁ hd₂ := by
  obtain hX | hX := isEmpty_or_nonempty X
  · exact adjunctionLineBundle_iso_ext R h₁ h₂ _ _
  have := smooth_product R (P₁ := P₁) (P₂ := P₂) n₁ n₂
  have : q.IsOver (Spec (.of R)) := ⟨by
    subst hq₁
    exact (Category.assoc _ _ _).symm.trans (comp_over (q ≫ pullback.fst _ _) (Spec (.of R)))⟩
  have hj : j ≫ q = pullback.lift i₁ i₂ w := by
    ext1
    · rw [Category.assoc, hq₁, hj₁, pullback.lift_fst]
    · rw [Category.assoc, hq₂, hj₂, pullback.lift_snd]
  refine Eq.trans (Iso.ext (congrArg Iso.hom (dite_eq_left hX))) ?_
  exact comparison_eq_of_smooth R h₁ h₂ n₁ n₂ (pullback.lift_fst i₁ i₂ w)
    (pullback.lift_snd i₁ i₂ w) rfl (add_comm n₂ n₁) rfl
    (codimension_add_eq_of_nonempty R h₁ h₂ n₁ n₂ w).symm hj hq₁ hq₂ hr hj₁ hj₂ hr₁ hr₂ hd₁ hd₂

/-- **Characterization of the comparison of adjunction line bundles.** Let `j : X ⟶ Q` be an
immersion into a smooth `Spec R`-scheme with a smooth morphism `q : Q ⟶ P₁ ×_R P₂` such that
`j ≫ q = (i₁, i₂)`. The isomorphism `adjunctionLineBundleIso` intertwines the evaluations
`ω₁ ⊗ det (I₁/I₁²) ≅ i₁^* det Ω_{P₁/R}` and `ω₂ ⊗ det (I₂/I₂²) ≅ i₂^* det Ω_{P₂/R}`, after both are
extended to `j`. -/
theorem whiskerRightIso_adjunctionLineBundleIso
    (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R)))
    {Q : Scheme.{u}} {j : X ⟶ Q} [IsImmersion j] [Q.Over (Spec (.of R))] {p₁ : Q ⟶ P₁}
    {p₂ : Q ⟶ P₂} [p₁.IsOver (Spec (.of R))] [p₂.IsOver (Spec (.of R))] [Smooth p₁] [Smooth p₂]
    {m d r₁ r₂ : ℕ} [SmoothOfRelativeDimension m (Q ↘ Spec (.of R))]
    (hj₁ : j ≫ p₁ = i₁) (hj₂ : j ≫ p₂ = i₂) (hr₁ : n₁ + r₁ = m) (hr₂ : n₂ + r₂ = m)
    (hd₁ : c₁ + r₁ = d) (hd₂ : c₂ + r₂ = d)
    (q : Q ⟶ pullback (P₁ ↘ Spec (.of R)) (P₂ ↘ Spec (.of R))) [Smooth q]
    (hq₁ : q ≫ pullback.fst _ _ = p₁) (hq₂ : q ≫ pullback.snd _ _ = p₂) {r : ℕ}
    (hr : n₁ + n₂ + r = m) :
    whiskerRightIso ((ObjectProperty.ι _).mapIso (adjunctionLineBundleIso R h₁ h₂ n₁ n₂ w))
          D[d,j.conormalModule] ≪≫
        extendEvaluation R h₂.isVectorBundleOfRank_conormal hj₂ hr₂ hd₂
          (h₂.adjunctionEvaluation R n₂) =
      extendEvaluation R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁
        (h₁.adjunctionEvaluation R n₁) := by
  rw [adjunctionLineBundleIso_eq_comparison R h₁ h₂ n₁ n₂ w hj₁ hj₂ hr₁ hr₂ hd₁ hd₂ q hq₁ hq₂ hr]
  exact whiskerRightIso_comparison R h₁ h₂ n₁ n₂ hj₁ hj₂ hr₁ hr₂ hd₁ hd₂

/-- **Uniqueness of the comparison of adjunction line bundles.** Let `j : X ⟶ Q` be as in
`whiskerRightIso_adjunctionLineBundleIso`. An isomorphism `ω₁ ≅ ω₂` that intertwines the
evaluations, after both are extended to `j`, is `adjunctionLineBundleIso`. -/
theorem eq_adjunctionLineBundleIso
    (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R)))
    {Q : Scheme.{u}} {j : X ⟶ Q} [IsImmersion j] [Q.Over (Spec (.of R))] {p₁ : Q ⟶ P₁}
    {p₂ : Q ⟶ P₂} [p₁.IsOver (Spec (.of R))] [p₂.IsOver (Spec (.of R))] [Smooth p₁] [Smooth p₂]
    {m d r₁ r₂ : ℕ} [SmoothOfRelativeDimension m (Q ↘ Spec (.of R))]
    (hj₁ : j ≫ p₁ = i₁) (hj₂ : j ≫ p₂ = i₂) (hr₁ : n₁ + r₁ = m) (hr₂ : n₂ + r₂ = m)
    (hd₁ : c₁ + r₁ = d) (hd₂ : c₂ + r₂ = d)
    (q : Q ⟶ pullback (P₁ ↘ Spec (.of R)) (P₂ ↘ Spec (.of R))) [Smooth q]
    (hq₁ : q ≫ pullback.fst _ _ = p₁) (hq₂ : q ≫ pullback.snd _ _ = p₂) {r : ℕ}
    (hr : n₁ + n₂ + r = m) {θ : (h₁.adjunctionLineBundle R).obj ≅ (h₂.adjunctionLineBundle R).obj}
    (hθ : whiskerRightIso θ D[d,j.conormalModule] ≪≫
        extendEvaluation R h₂.isVectorBundleOfRank_conormal hj₂ hr₂ hd₂
          (h₂.adjunctionEvaluation R n₂) =
      extendEvaluation R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ hd₁
        (h₁.adjunctionEvaluation R n₁)) :
    θ = (ObjectProperty.ι _).mapIso (adjunctionLineBundleIso R h₁ h₂ n₁ n₂ w) :=
  (eq_comparison R h₁ h₂ n₁ n₂ hj₁ hj₂ hr₁ hr₂ hd₁ hd₂ hθ).trans
    (adjunctionLineBundleIso_eq_comparison R h₁ h₂ n₁ n₂ w hj₁ hj₂ hr₁ hr₂ hd₁ hd₂ q hq₁ hq₂
      hr).symm

omit [IsImmersion i₁] [IsImmersion i₂] [Smooth (P₁ ↘ Spec (.of R))] [Smooth (P₂ ↘ Spec (.of R))] in
private theorem lift_comp_over (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R))) :
    (pullback.lift i₁ i₂ w : X ⟶ product R P₁ P₂) ≫ (product R P₁ P₂ ↘ Spec (.of R)) =
      i₁ ≫ (P₁ ↘ Spec (.of R)) :=
  pullback.lift_fst_assoc _ _ _ _

/-- **Cocycle condition.** The comparisons of the adjunction line bundles of three regular
immersions compose. -/
@[simp]
theorem adjunctionLineBundleIso_trans
    (w₁₂ : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R)))
    (w₂₃ : i₂ ≫ (P₂ ↘ Spec (.of R)) = i₃ ≫ (P₃ ↘ Spec (.of R))) :
    adjunctionLineBundleIso R h₁ h₂ n₁ n₂ w₁₂ ≪≫ adjunctionLineBundleIso R h₂ h₃ n₂ n₃ w₂₃ =
      adjunctionLineBundleIso R h₁ h₃ n₁ n₃ (w₁₂.trans w₂₃) := by
  refine (ObjectProperty.ι _).mapIso_injective ?_
  obtain hX | hX := isEmpty_or_nonempty X
  · exact adjunctionLineBundle_iso_ext R h₁ h₃ _ _
  have hn₁₂ := codimension_add_eq_of_nonempty R h₁ h₂ n₁ n₂ w₁₂
  have hn₂₃ := codimension_add_eq_of_nonempty R h₂ h₃ n₂ n₃ w₂₃
  have := smooth_product R (P₁ := P₁) (P₂ := P₂) n₁ n₂
  have := smooth_product R (P₁ := product R P₁ P₂) (P₂ := P₃) (n₁ + n₂) n₃
  have : Smooth (product R P₁ P₂ ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth (n₁ + n₂) _
  -- Compare all three through the embedding of `X` into the triple product.
  let Q := product R (product R P₁ P₂) P₃
  let j₁₂ : X ⟶ product R P₁ P₂ := pullback.lift i₁ i₂ w₁₂
  have w : j₁₂ ≫ (product R P₁ P₂ ↘ Spec (.of R)) = i₃ ≫ (P₃ ↘ Spec (.of R)) :=
    (lift_comp_over R w₁₂).trans (w₁₂.trans w₂₃)
  let j : X ⟶ Q := pullback.lift j₁₂ i₃ w
  let p₁ : Q ⟶ P₁ := pullback.fst _ _ ≫ pullback.fst _ _
  let p₂ : Q ⟶ P₂ := pullback.fst _ _ ≫ pullback.snd _ _
  let p₃ : Q ⟶ P₃ := pullback.snd _ _
  have hj₁ : j ≫ p₁ = i₁ := by simp [j, p₁, j₁₂]
  have hj₂ : j ≫ p₂ = i₂ := by simp [j, p₂, j₁₂]
  have hj₃ : j ≫ p₃ = i₃ := by simp [j, p₃]
  let q₁₃ : Q ⟶ product R P₁ P₃ :=
    pullback.map _ _ _ _ (pullback.fst _ _) (𝟙 _) (𝟙 _) (by simp) (by simp)
  let q₂₃ : Q ⟶ product R P₂ P₃ :=
    pullback.map _ _ _ _ (pullback.snd _ _) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : Smooth q₁₃ := MorphismProperty.pullbackMap (P := @Smooth) inferInstance inferInstance rfl
    (Category.id_comp _).symm
  have : Smooth q₂₃ := MorphismProperty.pullbackMap (P := @Smooth) inferInstance inferInstance
    pullback.condition (Category.id_comp _).symm
  have : Smooth p₃ := inferInstanceAs
    (Smooth (pullback.snd (product R P₁ P₂ ↘ Spec (.of R)) (P₃ ↘ Spec (.of R))))
  have : p₁.IsOver (Spec (.of R)) := inferInstance
  have : p₂.IsOver (Spec (.of R)) := inferInstance
  have : p₃.IsOver (Spec (.of R)) := inferInstance
  have hd : c₂ + (n₁ + n₃) = c₁ + (n₂ + n₃) := by omega
  have hd' : c₃ + (n₁ + n₂) = c₁ + (n₂ + n₃) := by omega
  have hr₁ : n₁ + (n₂ + n₃) = n₁ + n₂ + n₃ := by omega
  have hr₂ : n₂ + (n₁ + n₃) = n₁ + n₂ + n₃ := by omega
  have hr₃ : n₃ + (n₁ + n₂) = n₁ + n₂ + n₃ := by omega
  have e₁₂ := adjunctionLineBundleIso_eq_comparison R h₁ h₂ n₁ n₂ w₁₂ hj₁ hj₂ hr₁ hr₂ rfl hd
    (pullback.fst _ _) rfl rfl rfl
  have e₂₃ := adjunctionLineBundleIso_eq_comparison R h₂ h₃ n₂ n₃ w₂₃ hj₂ hj₃ hr₂ hr₃ hd hd'
    q₂₃ (by simp [q₂₃, p₂]) (by simp [q₂₃, p₃]) (r := n₁) (by omega)
  have e₁₃ := adjunctionLineBundleIso_eq_comparison R h₁ h₃ n₁ n₃ (w₁₂.trans w₂₃) hj₁ hj₃ hr₁
    hr₃ rfl hd' q₁₃ (by simp [q₁₃, p₁]) (by simp [q₁₃, p₃]) (r := n₂) (by omega)
  rw [Functor.mapIso_trans, e₁₂, e₂₃, e₁₃]
  have := isEquivalence_tensorRight_exteriorPower
    (isVectorBundleOfRank_conormal_of_comp_eq R h₁.isVectorBundleOfRank_conormal hj₁ hr₁ rfl)
  exact isoOfTensorIso_trans _ _ _

/-- **Cocycle condition**, for the underlying morphisms. -/
@[reassoc (attr := simp)]
theorem adjunctionLineBundleIso_hom_comp_hom
    (w₁₂ : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R)))
    (w₂₃ : i₂ ≫ (P₂ ↘ Spec (.of R)) = i₃ ≫ (P₃ ↘ Spec (.of R))) :
    (adjunctionLineBundleIso R h₁ h₂ n₁ n₂ w₁₂).hom ≫
        (adjunctionLineBundleIso R h₂ h₃ n₂ n₃ w₂₃).hom =
      (adjunctionLineBundleIso R h₁ h₃ n₁ n₃ (w₁₂.trans w₂₃)).hom :=
  congrArg Iso.hom (adjunctionLineBundleIso_trans R h₁ h₂ h₃ n₁ n₂ n₃ w₁₂ w₂₃)

/-- The comparison of the adjunction line bundle of an immersion with itself is the identity. -/
@[simp]
theorem adjunctionLineBundleIso_refl (h : i₁.IsRegularImmersion c₁) :
    adjunctionLineBundleIso R h₁ h n₁ n₁ rfl = Iso.refl _ := by
  have := adjunctionLineBundleIso_trans R h₁ h₁ h₁ n₁ n₁ n₁ rfl rfl
  ext1
  rw [← cancel_epi (adjunctionLineBundleIso R h₁ h₁ n₁ n₁ rfl).hom]
  exact (congrArg Iso.hom this).trans (Category.comp_id _).symm

/-- Exchanging the two immersions inverts the comparison of their adjunction line bundles. -/
@[simp]
theorem adjunctionLineBundleIso_symm
    (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R))) :
    (adjunctionLineBundleIso R h₁ h₂ n₁ n₂ w).symm =
      adjunctionLineBundleIso R h₂ h₁ n₂ n₁ w.symm := by
  have h := adjunctionLineBundleIso_trans R h₁ h₂ h₁ n₁ n₂ n₁ w w.symm
  rw [adjunctionLineBundleIso_refl] at h
  ext1
  exact ((Iso.hom_comp_eq_id _).mp (congrArg Iso.hom h)).symm

/-- The inverse of the comparison of two adjunction line bundles is the comparison in the other
direction. -/
@[simp]
theorem adjunctionLineBundleIso_inv
    (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R))) :
    (adjunctionLineBundleIso R h₁ h₂ n₁ n₂ w).inv =
      (adjunctionLineBundleIso R h₂ h₁ n₂ n₁ w.symm).hom :=
  congrArg Iso.hom (adjunctionLineBundleIso_symm R h₁ h₂ n₁ n₂ w)

/-- **The class of the adjunction line bundle does not depend on the embedding.** The classes in the
Picard group of the adjunction line bundles of two regular immersions of `X` into smooth
`Spec R`-schemes, compatible over `Spec R`, are equal. -/
theorem mk_adjunctionLineBundle_eq
    (w : i₁ ≫ (P₁ ↘ Spec (.of R)) = i₂ ≫ (P₂ ↘ Spec (.of R))) :
    LineBundleClass.mk (h₁.adjunctionLineBundle R) =
      LineBundleClass.mk (h₂.adjunctionLineBundle R) := by
  -- Compute both classes in the immersion `(i₁, i₂)` into the product.
  have : Smooth (product R P₁ P₂ ↘ Spec (.of R)) :=
    inferInstanceAs (Smooth (pullback.fst (P₁ ↘ Spec (.of R)) (P₂ ↘ Spec (.of R)) ≫ _))
  have hJ := isFiniteLocallyFree_conormal_of_comp_eq R h₁.isFiniteLocallyFree_conormal
    (pullback.lift_fst i₁ i₂ w)
  rw [h₁.mk_adjunctionLineBundle_eq_of_comp_eq R (pullback.lift_fst i₁ i₂ w) hJ,
    h₂.mk_adjunctionLineBundle_eq_of_comp_eq R (pullback.lift_snd i₁ i₂ w) hJ]

end Product

/-- **Base change of the class of the adjunction line bundle, in any embedding.** Let `X` be
regularly immersed by `i` in the smooth `Spec R`-scheme `P`, and suppose that the base change
`i' : X' ⟶ P'` of `i` along `R → S` is regular of the same codimension. The pullback to `X'` of the
class of the adjunction line bundle of `i` is the class of the adjunction line bundle of every
regular immersion `k` of `X'` into a smooth `Spec S`-scheme, if `k` and `i'` are compatible over
`Spec S`. -/
theorem pullback_mk_adjunctionLineBundle_eq {S : Type u} [CommRing S] [Algebra R S]
    {X' P P' P'' : Scheme.{u}} [P.Over (Spec (.of R))] [Smooth (P ↘ Spec (.of R))]
    [P'.Over (Spec (.of S))] [Smooth (P' ↘ Spec (.of S))] [P''.Over (Spec (.of S))]
    [Smooth (P'' ↘ Spec (.of S))] {i : X ⟶ P} {i' : X' ⟶ P'} {k : X' ⟶ P''} {g : X' ⟶ X}
    {f : P' ⟶ P} [IsImmersion i] [IsImmersion i'] [IsImmersion k] {c c' : ℕ}
    (hi : i.IsRegularImmersion c) (hi' : i'.IsRegularImmersion c) (hk : k.IsRegularImmersion c')
    (h : IsPullback i' g f i)
    (H : IsPullback f (P' ↘ Spec (.of S)) (P ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (w : i' ≫ (P' ↘ Spec (.of S)) = k ≫ (P'' ↘ Spec (.of S))) :
    LineBundleClass.pullback g (LineBundleClass.mk (hi.adjunctionLineBundle R)) =
      LineBundleClass.mk (hk.adjunctionLineBundle S) :=
  (hi.pullback_mk_adjunctionLineBundle_baseChange hi' h H).trans
    (mk_adjunctionLineBundle_eq S hi' hk w)

end Independence

end IsRegularImmersion

end

end AlgebraicGeometry.Scheme.Hom
