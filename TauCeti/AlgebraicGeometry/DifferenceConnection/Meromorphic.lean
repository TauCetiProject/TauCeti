/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Functoriality
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Sum
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Meromorphic morphisms of relative difference connections

For a scheme `X`, an endomorphism `σ : X ⟶ X`, and an allowed class `𝒟 : PoleClass σ` of effective
Cartier pole divisors closed under `⊤`, products, and pullback along `σ`, this file constructs:
* the category `RelativeDifferenceConnection.Meromorphic 𝒟` of connections with allowed pole divisor
  and horizontal morphisms defined away from allowed divisors, identified on common enlargements;
* the faithful functor `toMeromorphic 𝒟 I hI` and its compatibility `enlargeToMeromorphicIso`;
* the characterization `Meromorphic.isIso_mkHom_iff` of meromorphic isomorphisms;
* the subsheaf criteria `exists_regularHom_iff_image_range_subset` and
  `exists_regularIso_iff_image_range_eq` for extending meromorphic maps and isomorphisms;
* equivariant pullback `Meromorphic.pullback`, `toMeromorphicPullbackIso`, and arbitrary base
  change `Meromorphic.baseChange` for relative effective Cartier pole divisors.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**, 6921–6954,
  Definition 1.5 (arXiv:1506.06718v2).
* The Stacks Project, *Effective Cartier divisors* (Tag 01WQ).
-/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open Scheme.Hom
  (pullbackOpenHom pullbackOpenHom_id pullbackOpenHom_comp pullbackOpenHom_inv pullbackOpenHom_map
    restrictOpenHom_pullbackOpenHom pullbackOpenHom_restrictOpenHom pullbackOpenHom_comp_base)
open Scheme.Opens (ι)
open Scheme.IdealSheafData
  (compl_support_mul compl_support_comap comap_mul compl_support_mul_comap_le_preimage_right)

universe u

noncomputable section

open FiniteLocallyFreeSheaf

namespace RelativeDifferenceConnection

/-! ### Allowed classes of pole divisors -/

/-- A class of allowed pole divisors on `(X, σ)`: effective Cartier divisors containing `⊤`,
closed under addition (`I * J`), and closed under pullback along `σ`. -/
structure PoleClass {X : Scheme.{u}} (σ : X ⟶ X) extends Submonoid X.IdealSheafData where
  /-- Every allowed pole divisor is effective Cartier. -/
  isEffectiveCartier' : ∀ {I : X.IdealSheafData}, I ∈ carrier → I.IsEffectiveCartier
  /-- Pullback along `σ` preserves allowed divisors. -/
  comap_mem' : ∀ {I : X.IdealSheafData}, I ∈ carrier → (I.comap σ) ∈ carrier

namespace PoleClass

variable {X : Scheme.{u}} {σ : X ⟶ X}

instance : SetLike (PoleClass σ) X.IdealSheafData where
  coe 𝒟 := 𝒟.carrier
  coe_injective := by
    rintro ⟨A, _, _⟩ ⟨B, _, _⟩ h
    obtain rfl : A = B := SetLike.coe_injective h
    rfl

instance : SubmonoidClass (PoleClass σ) X.IdealSheafData where
  one_mem 𝒟 := 𝒟.one_mem'
  mul_mem {𝒟} := 𝒟.mul_mem'

@[ext] theorem ext {𝒟 𝒟' : PoleClass σ} (h : ∀ I, I ∈ 𝒟 ↔ I ∈ 𝒟') : 𝒟 = 𝒟' :=
  SetLike.ext h

/-- Every divisor in the pole class is effective Cartier. -/
theorem isEffectiveCartier (𝒟 : PoleClass σ) {I : X.IdealSheafData} (hI : I ∈ 𝒟) :
    I.IsEffectiveCartier :=
  𝒟.isEffectiveCartier' hI

/-- Pullback along the endomorphism preserves membership in the pole class. -/
theorem comap_mem (𝒟 : PoleClass σ) {I : X.IdealSheafData} (hI : I ∈ 𝒟) :
    I.comap σ ∈ 𝒟 :=
  𝒟.comap_mem' hI

/-- The class of all effective Cartier divisors on `X`, for a flat endomorphism `σ`. -/
def effectiveCartier (σ : X ⟶ X) [Flat σ] : PoleClass σ where
  carrier := {I | I.IsEffectiveCartier}
  isEffectiveCartier' h := h
  one_mem' := by
    rw [Set.mem_ofPred_eq, Scheme.IdealSheafData.one_eq_top]
    exact Scheme.IdealSheafData.isEffectiveCartier_top X
  mul_mem' := TauCeti.isEffectiveCartier_mul
  comap_mem' hI := hI.comap σ
@[simp] lemma mem_effectiveCartier_iff (σ : X ⟶ X) [Flat σ] {I : X.IdealSheafData} :
    I ∈ effectiveCartier σ ↔ I.IsEffectiveCartier := Iff.rfl
/-- The class of all effective Cartier divisors relative to `S`, for a flat `S`-endomorphism `σ`. -/
def relativeEffectiveCartier {S : Scheme.{u}} (f : X ⟶ S) (σ : X ⟶ X) [Flat σ]
    (hσ : σ ≫ f = f) : PoleClass σ where
  carrier := {I | I.IsRelativeEffectiveCartier f}
  isEffectiveCartier' h := h.isEffectiveCartier
  one_mem' := by
    rw [Set.mem_ofPred_eq, Scheme.IdealSheafData.one_eq_top]
    exact Scheme.IdealSheafData.isRelativeEffectiveCartier_top f
  mul_mem' := TauCeti.isRelativeEffectiveCartier_mul
  comap_mem' hI := hσ ▸ hI.comap_of_flat σ
@[simp] lemma mem_relativeEffectiveCartier_iff {S : Scheme.{u}} (f : X ⟶ S) (σ : X ⟶ X) [Flat σ]
    (hσ : σ ≫ f = f) {I : X.IdealSheafData} :
    I ∈ relativeEffectiveCartier f σ hσ ↔ I.IsRelativeEffectiveCartier f := Iff.rfl
/-- Relative effective Cartier pole divisors on a base change `X ×_B S`. -/
def relativeOnPullback {B S X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (σ : X ⟶ X)
    [Flat σ] (hσ : σ ≫ f = f) :
    PoleClass (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) :=
  have : Flat (Limits.pullback.map f s f s σ (𝟙 S) (𝟙 B) (by simp [hσ]) (by simp)) :=
    MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance
      hσ.symm (Category.id_comp s).symm
  relativeEffectiveCartier (Limits.pullback.snd f s) _ (by simp)

@[simp] theorem mem_relativeOnPullback_iff {B S X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B)
    (σ : X ⟶ X) [Flat σ] (hσ : σ ≫ f = f) {I : (Limits.pullback f s).IdealSheafData} :
    I ∈ relativeOnPullback f s σ hσ ↔ I.IsRelativeEffectiveCartier (Limits.pullback.snd f s) :=
  Iff.rfl

/-- Arbitrary base change preserves relative effective Cartier pole divisors, with no flatness
hypothesis on `g : S' ⟶ S` or `f : X ⟶ B`. -/
lemma comap_mapSnd_mem_relativeOnPullback {B S S' X : Scheme.{u}}
    (f : X ⟶ B) (s : S ⟶ B) (s' : S' ⟶ B) (g : S' ⟶ S)
    (hs : g ≫ s = s') (σ : X ⟶ X) [Flat σ] (hσ : σ ≫ f = f)
    {I : (Limits.pullback f s).IdealSheafData} (hI : I ∈ relativeOnPullback f s σ hσ) :
    I.comap (Limits.pullback.mapSnd f s s' g hs) ∈ relativeOnPullback f s' σ hσ := by
  subst s'
  rw [mem_relativeOnPullback_iff] at hI ⊢
  exact hI.comap_of_isPullback (isPullback_mapSnd_snd g s rfl f)

/-- Pullback by the identity preserves the pole class. -/
lemma comap_id_mem (𝒟 : PoleClass σ) {I : X.IdealSheafData} (hI : I ∈ 𝒟) : I.comap (𝟙 X) ∈ 𝒟 := by
  rwa [Scheme.IdealSheafData.comap_id]

section

variable {X' X'' : Scheme.{u}} {σ' : X' ⟶ X'} {σ'' : X'' ⟶ X''}
  {𝒟 : PoleClass σ} {𝒟' : PoleClass σ'} {𝒟'' : PoleClass σ''}
  (p : X' ⟶ X) (q : X'' ⟶ X')
  (dp : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap p ∈ 𝒟')
  (dq : ∀ {J : X'.IdealSheafData}, J ∈ 𝒟' → J.comap q ∈ 𝒟'')

include dp dq in
/-- Composable pullbacks preserving the chosen pole classes preserve them on the composite. -/
lemma comap_comp_mem {I : X.IdealSheafData} (hI : I ∈ 𝒟) : I.comap (q ≫ p) ∈ 𝒟'' := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact dq (dp hI)

end

end PoleClass

/-! ### The meromorphic category -/

/-- An object of the meromorphic category: a relative difference connection with an allowed pole
divisor. -/
structure Meromorphic {X : Scheme.{u}} {σ : X ⟶ X} (𝒟 : PoleClass σ) where
  /-- The allowed pole divisor of the connection. -/
  pole : X.IdealSheafData
  /-- Proof that `pole` belongs to the allowed class `𝒟`. -/
  pole_mem : pole ∈ 𝒟
  /-- The underlying relative difference connection on `(X, σ, pole)`. -/
  conn : RelativeDifferenceConnection σ pole

namespace Meromorphic

section Core

variable {X : Scheme.{u}} {σ : X ⟶ X} {𝒟 : PoleClass σ}

/-- A representative of a meromorphic horizontal morphism: a morphism on `X ∖ V(bound)` for an
allowed divisor `bound`, intertwining the connections on `X ∖ V(bound * bound.comap σ)`. -/
structure HomRep (E F : Meromorphic 𝒟) where
  /-- An allowed divisor bounding the poles of the morphism. -/
  bound : X.IdealSheafData
  /-- Proof that `bound` belongs to `𝒟`. -/
  bound_mem : bound ∈ 𝒟
  /-- The complement of `bound` lies inside the complement of the source pole divisor. -/
  le_src : bound.support.compl ≤ E.pole.support.compl
  /-- The complement of `bound` lies inside the complement of the target pole divisor. -/
  le_tgt : bound.support.compl ≤ F.pole.support.compl
  /-- The underlying sheaf morphism on `X ∖ V(bound)`. -/
  hom : (FiniteLocallyFreeSheaf.pullback (ι bound.support.compl)).obj E.conn.sheaf ⟶
    (FiniteLocallyFreeSheaf.pullback (ι bound.support.compl)).obj F.conn.sheaf
  /-- Horizontality after restricting to `X ∖ V(bound * bound.comap σ)`. -/
  horizontal :
    restrictOpenHom (((compl_support_mul bound (bound.comap σ)).le.trans inf_le_left).trans le_src)
        E.conn.iso.hom ≫
        pullbackOpenHom σ (compl_support_mul_comap_le_preimage_right σ bound bound) hom =
      restrictOpenHom ((compl_support_mul bound (bound.comap σ)).le.trans inf_le_left) hom ≫
        restrictOpenHom
          (((compl_support_mul bound (bound.comap σ)).le.trans inf_le_left).trans le_tgt)
          F.conn.iso.hom

/-- Restrict a representative to a larger allowed pole divisor. -/
-- The bound must reduce in the type of the representative's morphism.
@[expose]
def HomRep.restrict {E F : Meromorphic 𝒟} (r : HomRep E F) {K : X.IdealSheafData} (hK : K ∈ 𝒟)
    (hle : K.support.compl ≤ r.bound.support.compl) : HomRep E F where
  bound := K; bound_mem := hK; le_src := hle.trans r.le_src; le_tgt := hle.trans r.le_tgt
  hom := restrictOpenHom hle r.hom
  horizontal := by
    have hKσ : (K * K.comap σ).support.compl ≤ (r.bound * r.bound.comap σ).support.compl := by
      simp only [compl_support_mul, compl_support_comap]
      exact inf_le_inf hle (Set.preimage_mono hle)
    have h := congrArg (restrictOpenHom hKσ) r.horizontal
    simpa only [restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_pullbackOpenHom,
      pullbackOpenHom_restrictOpenHom] using h

@[simp] theorem HomRep.restrict_bound {E F : Meromorphic 𝒟} (r : HomRep E F)
    {K : X.IdealSheafData} (hK : K ∈ 𝒟) (hle : K.support.compl ≤ r.bound.support.compl) :
    (r.restrict hK hle).bound = K := (rfl)

@[simp] theorem HomRep.restrict_hom {E F : Meromorphic 𝒟} (r : HomRep E F)
    {K : X.IdealSheafData} (hK : K ∈ 𝒟) (hle : K.support.compl ≤ r.bound.support.compl) :
    (r.restrict hK hle).hom = restrictOpenHom hle r.hom := (rfl)

/-- Two representatives define the same meromorphic morphism when they agree on the complement of
`r₁.bound * r₂.bound`. -/
def HomRep.Rel {E F : Meromorphic 𝒟} (r₁ r₂ : HomRep E F) : Prop :=
  restrictOpenHom ((compl_support_mul r₁.bound r₂.bound).le.trans inf_le_left) r₁.hom =
    restrictOpenHom ((compl_support_mul r₁.bound r₂.bound).le.trans inf_le_right) r₂.hom

/-- The relation compares the representatives on the complement of the product of their bounds. -/
theorem HomRep.rel_def {E F : Meromorphic 𝒟} (r₁ r₂ : HomRep E F) :
    r₁.Rel r₂ ↔
      restrictOpenHom ((compl_support_mul r₁.bound r₂.bound).le.trans inf_le_left) r₁.hom =
        restrictOpenHom ((compl_support_mul r₁.bound r₂.bound).le.trans inf_le_right) r₂.hom :=
  (Iff.rfl)

lemma HomRep.rel_iff_exists {E F : Meromorphic 𝒟} (r₁ r₂ : HomRep E F) :
    r₁.Rel r₂ ↔ ∃ (K : X.IdealSheafData) (_ : K ∈ 𝒟)
      (h₁ : K.support.compl ≤ r₁.bound.support.compl)
      (h₂ : K.support.compl ≤ r₂.bound.support.compl),
      restrictOpenHom h₁ r₁.hom = restrictOpenHom h₂ r₂.hom := by
  refine ⟨fun h ↦ ⟨r₁.bound * r₂.bound, mul_mem r₁.bound_mem r₂.bound_mem,
    (compl_support_mul _ _).le.trans inf_le_left,
    (compl_support_mul _ _).le.trans inf_le_right, h⟩, ?_⟩
  rintro ⟨K, hK, h₁, h₂, hEq⟩
  let L := K * (r₁.bound * r₂.bound)
  have hLK : L.support.compl ≤ K.support.compl := (compl_support_mul _ _).le.trans inf_le_left
  have hL12 : L.support.compl ≤ (r₁.bound * r₂.bound).support.compl :=
    (compl_support_mul _ _).le.trans inf_le_right
  refine restrictOpenHom_injective_of_isEffectiveCartier hL12
    (𝒟.isEffectiveCartier (mul_mem hK (mul_mem r₁.bound_mem r₂.bound_mem))) ?_
  rw [restrictOpenHom_trans, restrictOpenHom_trans,
    ← restrictOpenHom_trans h₁ hLK, ← restrictOpenHom_trans h₂ hLK, hEq]

instance HomRep.setoid (E F : Meromorphic 𝒟) : Setoid (HomRep E F) where
  r := HomRep.Rel
  iseqv :=
    { refl := fun r ↦ (HomRep.rel_iff_exists r r).mpr ⟨r.bound, r.bound_mem, le_rfl, le_rfl, rfl⟩
      symm := fun {r₁ r₂} h ↦ by
        obtain ⟨K, hK, h₁, h₂, hEq⟩ := (HomRep.rel_iff_exists r₁ r₂).mp h
        exact (HomRep.rel_iff_exists r₂ r₁).mpr ⟨K, hK, h₂, h₁, hEq.symm⟩
      trans := fun {r₁ r₂ r₃} h₁₂ h₂₃ ↦ by
        obtain ⟨K₁, hK₁, a₁, a₂, e₁⟩ := (HomRep.rel_iff_exists r₁ r₂).mp h₁₂
        obtain ⟨K₂, hK₂, b₂, b₃, e₂⟩ := (HomRep.rel_iff_exists r₂ r₃).mp h₂₃
        have hL1 : (K₁ * K₂).support.compl ≤ K₁.support.compl :=
          (compl_support_mul K₁ K₂).le.trans inf_le_left
        have hL2 : (K₁ * K₂).support.compl ≤ K₂.support.compl :=
          (compl_support_mul K₁ K₂).le.trans inf_le_right
        refine (HomRep.rel_iff_exists r₁ r₃).mpr
          ⟨K₁ * K₂, mul_mem hK₁ hK₂, hL1.trans a₁, hL2.trans b₃, ?_⟩
        rw [← restrictOpenHom_trans a₁ hL1, e₁, restrictOpenHom_trans,
          ← restrictOpenHom_trans b₃ hL2, ← e₂, restrictOpenHom_trans] }

/-- Identity representative on the complement of `E.pole`. -/
-- The bound must reduce in the type of the representative's morphism.
@[expose] def HomRep.id (E : Meromorphic 𝒟) : HomRep E E where
  bound := E.pole; bound_mem := E.pole_mem; le_src := le_rfl; le_tgt := le_rfl; hom := 𝟙 _
  horizontal := by rw [pullbackOpenHom_id, restrictOpenHom_id, Category.comp_id, Category.id_comp]

@[simp] theorem HomRep.id_bound (E : Meromorphic 𝒟) : (id E).bound = E.pole := (rfl)

@[simp] theorem HomRep.id_hom (E : Meromorphic 𝒟) : (id E).hom = 𝟙 _ := (rfl)

/-- Composite representative on the complement of `r₁.bound * r₂.bound`. -/
-- The bound must reduce in the type of the representative's morphism.
@[expose]
def HomRep.comp {E F G : Meromorphic 𝒟} (r₁ : HomRep E F) (r₂ : HomRep F G) : HomRep E G where
  bound := r₁.bound * r₂.bound; bound_mem := mul_mem r₁.bound_mem r₂.bound_mem
  le_src := ((compl_support_mul _ _).le.trans inf_le_left).trans r₁.le_src
  le_tgt := ((compl_support_mul _ _).le.trans inf_le_right).trans r₂.le_tgt
  hom := restrictOpenHom ((compl_support_mul _ _).le.trans inf_le_left) r₁.hom ≫
    restrictOpenHom ((compl_support_mul _ _).le.trans inf_le_right) r₂.hom
  horizontal := by
    have hK := mul_mem r₁.bound_mem r₂.bound_mem
    have e₁ := (r₁.restrict hK ((compl_support_mul _ _).le.trans inf_le_left)).horizontal
    have e₂ := (r₂.restrict hK ((compl_support_mul _ _).le.trans inf_le_right)).horizontal
    dsimp only [HomRep.restrict] at e₁ e₂
    simp only [pullbackOpenHom_comp, restrictOpenHom_comp]
    -- The two restrictions have definitionally equal bounds and inclusion proofs.
    -- Match their horizontal equations through those projections, then use proof irrelevance.
    erw [← Category.assoc, e₁, Category.assoc, e₂, Category.assoc]
    rfl

@[simp] theorem HomRep.comp_bound {E F G : Meromorphic 𝒟} (r₁ : HomRep E F) (r₂ : HomRep F G) :
    (r₁.comp r₂).bound = r₁.bound * r₂.bound := (rfl)

@[simp] theorem HomRep.comp_hom {E F G : Meromorphic 𝒟} (r₁ : HomRep E F) (r₂ : HomRep F G) :
    (r₁.comp r₂).hom =
      restrictOpenHom ((compl_support_mul r₁.bound r₂.bound).le.trans inf_le_left) r₁.hom ≫
        restrictOpenHom ((compl_support_mul r₁.bound r₂.bound).le.trans inf_le_right) r₂.hom :=
  (rfl)

private theorem HomRep.le_compl_support_comp {E F G : Meromorphic 𝒟}
    (r₁ : HomRep E F) (r₂ : HomRep F G) {U : X.Opens}
    (h₁ : U ≤ r₁.bound.support.compl) (h₂ : U ≤ r₂.bound.support.compl) :
    U ≤ (r₁.comp r₂).bound.support.compl := by
  rw [HomRep.comp_bound, compl_support_mul]
  exact le_inf h₁ h₂

/-- Composition of representatives respects `HomRep.Rel`. -/
lemma HomRep.Rel.comp {E F G : Meromorphic 𝒟}
    {r₁ s₁ : HomRep E F} {r₂ s₂ : HomRep F G} (h₁ : r₁.Rel s₁) (h₂ : r₂.Rel s₂) :
    (r₁.comp r₂).Rel (s₁.comp s₂) := by
  obtain ⟨K₁, hK₁, a₁, b₁, e₁⟩ := (HomRep.rel_iff_exists r₁ s₁).mp h₁
  obtain ⟨K₂, hK₂, a₂, b₂, e₂⟩ := (HomRep.rel_iff_exists r₂ s₂).mp h₂
  have hL1 : (K₁ * K₂).support.compl ≤ K₁.support.compl :=
    (compl_support_mul K₁ K₂).le.trans inf_le_left
  have hL2 : (K₁ * K₂).support.compl ≤ K₂.support.compl :=
    (compl_support_mul K₁ K₂).le.trans inf_le_right
  have ha : (K₁ * K₂).support.compl ≤ (r₁.bound * r₂.bound).support.compl := by
    simpa only [compl_support_mul] using inf_le_inf a₁ a₂
  have hb : (K₁ * K₂).support.compl ≤ (s₁.bound * s₂.bound).support.compl := by
    simpa only [compl_support_mul] using inf_le_inf b₁ b₂
  refine (HomRep.rel_iff_exists _ _).mpr ⟨K₁ * K₂, mul_mem hK₁ hK₂, ha, hb, ?_⟩
  simp only [HomRep.comp, restrictOpenHom_comp, restrictOpenHom_trans]
  rw [← restrictOpenHom_trans a₁ hL1, e₁, restrictOpenHom_trans,
    ← restrictOpenHom_trans a₂ hL2, e₂, restrictOpenHom_trans]

instance : Category (Meromorphic 𝒟) where
  Hom E F := Quotient (HomRep.setoid E F)
  id E := Quotient.mk _ (HomRep.id E)
  comp := Quotient.lift₂ (fun r₁ r₂ ↦ Quotient.mk _ (r₁.comp r₂)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (h₁.comp h₂)
  id_comp {E F} f := Quotient.inductionOn f fun r ↦ Quotient.sound <| by
    refine (HomRep.rel_iff_exists _ _).mpr ⟨E.pole * r.bound, mul_mem E.pole_mem r.bound_mem,
      le_rfl, (compl_support_mul E.pole r.bound).le.trans inf_le_right, ?_⟩
    simp only [HomRep.comp, HomRep.id, restrictOpenHom_id, Category.id_comp, restrictOpenHom_trans]
  comp_id {E F} f := Quotient.inductionOn f fun r ↦ Quotient.sound <| by
    refine (HomRep.rel_iff_exists _ _).mpr ⟨r.bound * F.pole, mul_mem r.bound_mem F.pole_mem,
      le_rfl, (compl_support_mul r.bound F.pole).le.trans inf_le_left, ?_⟩
    simp only [HomRep.comp, HomRep.id, restrictOpenHom_id, Category.comp_id, restrictOpenHom_trans]
  assoc f g h := Quotient.inductionOn₃ f g h fun r₁ r₂ r₃ ↦ Quotient.sound <| by
    have hle : (r₁.bound * r₂.bound * r₃.bound).support.compl ≤
        (r₁.bound * (r₂.bound * r₃.bound)).support.compl := by
      simp only [compl_support_mul, inf_assoc]; exact le_rfl
    refine (HomRep.rel_iff_exists _ _).mpr ⟨r₁.bound * r₂.bound * r₃.bound,
      mul_mem (mul_mem r₁.bound_mem r₂.bound_mem) r₃.bound_mem, le_rfl, hle, ?_⟩
    simp only [HomRep.comp, restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_rfl,
      Category.assoc]
/-- Construct a meromorphic morphism from a representative. -/
def mkHom {E F : Meromorphic 𝒟} (r : HomRep E F) : E ⟶ F := Quotient.mk _ r

/-- Every meromorphic morphism is the class of a representative. -/
theorem mkHom_surjective {E F : Meromorphic 𝒟} :
    Function.Surjective (mkHom (E := E) (F := F)) :=
  Quotient.mk_surjective

lemma mkHom_eq_iff {E F : Meromorphic 𝒟} (r₁ r₂ : HomRep E F) :
    mkHom r₁ = mkHom r₂ ↔ r₁.Rel r₂ := Quotient.eq
@[simp] lemma mkHom_restrict {E F : Meromorphic 𝒟} (r : HomRep E F) {K : X.IdealSheafData}
    (hK : K ∈ 𝒟) (hle : K.support.compl ≤ r.bound.support.compl) :
    mkHom (r.restrict hK hle) = mkHom r := (mkHom_eq_iff _ _).mpr <| (HomRep.rel_iff_exists _ _).mpr
  ⟨K, hK, le_rfl, hle, by simp [HomRep.restrict]⟩
@[simp] lemma mkHom_id (E : Meromorphic 𝒟) : mkHom (HomRep.id E) = 𝟙 E := (rfl)
@[simp] lemma mkHom_comp {E F G : Meromorphic 𝒟} (r₁ : HomRep E F) (r₂ : HomRep F G) :
    mkHom (r₁.comp r₂) = mkHom r₁ ≫ mkHom r₂ := (rfl)

/-! ### Comparison with regular relative difference connections -/

/-- A regular morphism defines a meromorphic representative on the complement of its pole
divisor. -/
-- The bound must reduce in the type of the representative's morphism.
@[expose] def HomRep.ofRegular {I : X.IdealSheafData} (hI : I ∈ 𝒟)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    HomRep (⟨I, hI, E⟩ : Meromorphic 𝒟) ⟨I, hI, F⟩ where
  bound := I; bound_mem := hI; le_src := le_rfl; le_tgt := le_rfl
  hom := (FiniteLocallyFreeSheaf.pullback (ι I.support.compl)).map f.hom.hom
  horizontal := by
    have h := congrArg (restrictOpenHom ((compl_support_mul I (I.comap σ)).le.trans inf_le_left))
      (comm f)
    simpa only [restrictOpenHom_comp, pullbackOpenHom_map, restrictOpenHom_map] using h

@[simp] theorem HomRep.ofRegular_bound {I : X.IdealSheafData} (hI : I ∈ 𝒟)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) : (ofRegular hI f).bound = I := (rfl)

@[simp] theorem HomRep.ofRegular_hom {I : X.IdealSheafData} (hI : I ∈ 𝒟)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    (ofRegular hI f).hom = (FiniteLocallyFreeSheaf.pullback (ι I.support.compl)).map f.hom.hom :=
  (rfl)

/-- Retain a regular connection and its pole divisor, and send each regular morphism to its
meromorphic class. -/
-- Exposed so `toMeromorphic_obj_pole` and `toMeromorphic_obj_conn` reduce in `HomRep` types.
@[expose]
def toMeromorphic (𝒟 : PoleClass σ) (I : X.IdealSheafData) (hI : I ∈ 𝒟) :
    RelativeDifferenceConnection σ I ⥤ Meromorphic 𝒟 where
  obj E := ⟨I, hI, E⟩
  map f := mkHom (HomRep.ofRegular hI f)
  map_id E := by
    rw [← mkHom_id]
    simp [HomRep.id, HomRep.ofRegular, -mkHom_id]
  map_comp f g := by
    rw [← mkHom_comp, mkHom_eq_iff, HomRep.rel_iff_exists]
    refine ⟨I * I, mul_mem hI hI, (compl_support_mul I I).le.trans inf_le_left, le_rfl, ?_⟩
    dsimp only [HomRep.comp, HomRep.ofRegular]
    simp only [restrictOpenHom_map, ← Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom]
    exact restrictOpenHom_map ((compl_support_mul I I).le.trans inf_le_left) _

/-- The functor represents a regular morphism by its restriction off the pole divisor. -/
@[simp] theorem toMeromorphic_map {I : X.IdealSheafData} (hI : I ∈ 𝒟)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    (toMeromorphic 𝒟 I hI).map f = mkHom (HomRep.ofRegular hI f) := (rfl)

@[simp] lemma toMeromorphic_obj_pole (I : X.IdealSheafData) (hI : I ∈ 𝒟)
    (E : RelativeDifferenceConnection σ I) : ((toMeromorphic 𝒟 I hI).obj E).pole = I := (rfl)
@[simp] lemma toMeromorphic_obj_conn (I : X.IdealSheafData) (hI : I ∈ 𝒟)
    (E : RelativeDifferenceConnection σ I) : ((toMeromorphic 𝒟 I hI).obj E).conn = E := (rfl)
instance toMeromorphic_faithful (I : X.IdealSheafData) (hI : I ∈ 𝒟) :
    (toMeromorphic 𝒟 I hI).Faithful where
  map_injective {E F} f g hfg := by
    have hrel := (mkHom_eq_iff (HomRep.ofRegular hI f) (HomRep.ofRegular hI g)).mp hfg
    dsimp only [HomRep.Rel, HomRep.ofRegular] at hrel
    simp only [restrictOpenHom_map] at hrel
    have := FiniteLocallyFreeSheaf.pullback_ι_faithful_of_isEffectiveCartier
      (𝒟.isEffectiveCartier (mul_mem hI hI))
    exact hom_ext <| (FiniteLocallyFreeSheaf.pullback (ι (I * I).support.compl)).map_injective hrel

/-! ### Meromorphic isomorphisms -/

/-- Inverse representative of a meromorphic morphism whose underlying map on the complement of
`bound` is an isomorphism. -/
-- The unchanged bound must reduce in the type of the inverse morphism.
@[expose]
def HomRep.inv {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] : HomRep F E where
  bound := r.bound; bound_mem := r.bound_mem; le_src := r.le_tgt; le_tgt := r.le_src
  hom := CategoryTheory.inv r.hom
  horizontal := by
    rw [restrictOpenHom_inv, pullbackOpenHom_inv]
    exact (CommSq.vert_inv
      (g := asIso (restrictOpenHom
        ((compl_support_mul r.bound (r.bound.comap σ)).le.trans inf_le_left) r.hom))
      (h := asIso (pullbackOpenHom σ (compl_support_mul_comap_le_preimage_right σ r.bound r.bound)
        r.hom))
      (CommSq.mk r.horizontal)).w

@[simp] lemma HomRep.inv_bound {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] :
    r.inv.bound = r.bound := (rfl)

@[simp] lemma HomRep.inv_hom {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] :
    r.inv.hom = CategoryTheory.inv r.hom := (rfl)

private lemma mkHom_comp_eq_id_of_restrict {E F : Meromorphic 𝒟}
    (r : HomRep E F) (s : HomRep F E) {K : X.IdealSheafData} (hK : K ∈ 𝒟)
    (hr : K.support.compl ≤ r.bound.support.compl)
    (hs : K.support.compl ≤ s.bound.support.compl)
    (h : restrictOpenHom hr r.hom ≫ restrictOpenHom hs s.hom = 𝟙 _) :
    mkHom r ≫ mkHom s = 𝟙 E := by
  rw [← mkHom_comp, ← mkHom_id, mkHom_eq_iff, HomRep.rel_iff_exists]
  have hle : K.support.compl ≤ (r.bound * s.bound).support.compl :=
    (le_inf hr hs).trans (compl_support_mul _ _).ge
  refine ⟨K, hK, hle, hr.trans r.le_src, ?_⟩
  dsimp only [HomRep.comp, HomRep.id]
  rw [restrictOpenHom_comp, restrictOpenHom_trans, restrictOpenHom_trans]
  exact h.trans (restrictOpenHom_id (hr.trans r.le_src) E.conn.sheaf).symm

/-- Construct an isomorphism in `Meromorphic 𝒟` from a representative that is an isomorphism on
its pole complement. -/
def isoOfRep {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] : E ≅ F where
  hom := mkHom r; inv := mkHom r.inv
  hom_inv_id := mkHom_comp_eq_id_of_restrict r r.inv r.bound_mem le_rfl le_rfl (by
    -- The inverse representative has the same bound as the original.
    change restrictOpenHom le_rfl r.hom ≫ restrictOpenHom le_rfl (CategoryTheory.inv r.hom) = _
    simp)
  inv_hom_id := mkHom_comp_eq_id_of_restrict r.inv r r.bound_mem le_rfl le_rfl (by
    -- Both restrictions are along the identity inclusion of the common complement.
    change restrictOpenHom le_rfl (CategoryTheory.inv r.hom) ≫ restrictOpenHom le_rfl r.hom = _
    simp)

@[simp] lemma isoOfRep_hom {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] :
    (isoOfRep r).hom = mkHom r := (rfl)
@[simp] lemma isoOfRep_inv {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] :
    (isoOfRep r).inv = mkHom r.inv := (rfl)

instance {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] : IsIso (mkHom r) := by
  rw [← isoOfRep_hom]
  infer_instance

/-- Inverting the meromorphic morphism represented by an isomorphism inverts its representative. -/
@[simp] theorem mkHom_inv {E F : Meromorphic 𝒟} (r : HomRep E F) [IsIso r.hom] :
    mkHom r.inv = CategoryTheory.inv (mkHom r) := by
  symm
  exact IsIso.inv_eq_of_hom_inv_id (isoOfRep r).hom_inv_id

/-- A meromorphic morphism is an isomorphism exactly when it becomes an isomorphism away from some
allowed divisor (bounding the poles of both the map and its inverse). -/
theorem isIso_mkHom_iff {E F : Meromorphic 𝒟} (r : HomRep E F) :
    IsIso (mkHom r) ↔ ∃ (K : X.IdealSheafData) (_ : K ∈ 𝒟)
      (hK : K.support.compl ≤ r.bound.support.compl), IsIso (restrictOpenHom hK r.hom) := by
  refine ⟨fun _ ↦ ?_, fun ⟨K, hK, hle, hIso⟩ ↦ by
    rw [← mkHom_restrict r hK hle]
    have : IsIso (r.restrict hK hle).hom := by rw [HomRep.restrict_hom]; exact hIso
    exact (isoOfRep (r.restrict hK hle)).isIso_hom⟩
  obtain ⟨s, hs⟩ := mkHom_surjective (CategoryTheory.inv (mkHom r))
  obtain ⟨K₁, hK₁, a₁, w₁, e₁⟩ := (HomRep.rel_iff_exists _ _).mp
    ((mkHom_eq_iff _ _).mp (show mkHom (r.comp s) = 𝟙 E by rw [mkHom_comp, hs, IsIso.hom_inv_id]))
  obtain ⟨K₂, hK₂, a₂, w₂, e₂⟩ := (HomRep.rel_iff_exists _ _).mp
    ((mkHom_eq_iff _ _).mp (show mkHom (s.comp r) = 𝟙 F by rw [mkHom_comp, hs, IsIso.inv_hom_id]))
  dsimp only [HomRep.comp, HomRep.id] at a₁ w₁ e₁ a₂ w₂ e₂
  have hL1 := (compl_support_mul K₁ K₂).le.trans inf_le_left
  have hL2 := (compl_support_mul K₁ K₂).le.trans inf_le_right
  refine ⟨K₁ * K₂, mul_mem hK₁ hK₂,
    hL1.trans (a₁.trans ((compl_support_mul _ _).le.trans inf_le_left)),
    ⟨restrictOpenHom (hL1.trans (a₁.trans ((compl_support_mul _ _).le.trans inf_le_right))) s.hom,
      ?_, ?_⟩⟩
  · simpa only [restrictOpenHom_trans, restrictOpenHom_comp, restrictOpenHom_id] using
      congrArg (restrictOpenHom hL1) e₁
  · simpa only [restrictOpenHom_trans, restrictOpenHom_comp, restrictOpenHom_id] using
      congrArg (restrictOpenHom hL2) e₂
/-- The identity on the smaller open represents the comparison with the original connection. -/
@[expose] def HomRep.enlarge {I' I : X.IdealSheafData} (hI : I ∈ 𝒟) (hI' : I' ∈ 𝒟)
    (h : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    HomRep (⟨I', hI', (RelativeDifferenceConnection.enlarge σ h).obj E⟩ : Meromorphic 𝒟)
      ⟨I, hI, E⟩ where
  bound := I'
  bound_mem := hI'
  le_src := le_rfl
  le_tgt := h
  hom := 𝟙 _
  horizontal := by
    dsimp only [RelativeDifferenceConnection.enlarge, RelativeDifferenceConnection.mk_sheaf]
    rw [pullbackOpenHom_id, restrictOpenHom_id, Category.comp_id, Category.id_comp,
      RelativeDifferenceConnection.mk_iso, enlargeIso_hom_eq_restrictOpenHom,
      restrictOpenHom_trans]

@[simp] theorem HomRep.enlarge_bound {I' I : X.IdealSheafData} (hI : I ∈ 𝒟) (hI' : I' ∈ 𝒟)
    (h : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    (enlarge hI hI' h E).bound = I' := (rfl)

@[simp] theorem HomRep.enlarge_hom {I' I : X.IdealSheafData} (hI : I ∈ 𝒟) (hI' : I' ∈ 𝒟)
    (h : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    (enlarge hI hI' h E).hom = 𝟙 _ := (rfl)

instance {I' I : X.IdealSheafData} (hI : I ∈ 𝒟) (hI' : I' ∈ 𝒟)
    (h : I'.support.compl ≤ I.support.compl) (E : RelativeDifferenceConnection σ I) :
    IsIso (HomRep.enlarge hI hI' h E).hom := by
  rw [HomRep.enlarge_hom]
  exact IsIso.id _

/-- Enlarging the pole divisor commutes with `toMeromorphic` up to canonical natural
isomorphism. -/
def enlargeToMeromorphicIso {I' I : X.IdealSheafData} (hI : I ∈ 𝒟) (hI' : I' ∈ 𝒟)
    (h : I'.support.compl ≤ I.support.compl) :
    enlarge σ h ⋙ toMeromorphic 𝒟 I' hI' ≅ toMeromorphic 𝒟 I hI := NatIso.ofComponents
  (fun E ↦ by
    have e := isoOfRep (HomRep.enlarge hI hI' h E)
    exact e)
  (fun {E F} f ↦ by
    simp only [Functor.comp_map]
    calc
      _ = mkHom (HomRep.ofRegular hI' ((enlarge σ h).map f)) ≫
          mkHom (HomRep.enlarge hI hI' h F) :=
        congrArg₂ (· ≫ ·) (toMeromorphic_map hI' _) (isoOfRep_hom _)
      _ = mkHom (HomRep.enlarge hI hI' h E) ≫ mkHom (HomRep.ofRegular hI f) := by
        simp only [← mkHom_comp, mkHom_eq_iff, HomRep.rel_iff_exists]
        have hle₁ : I'.support.compl ≤ (I' * I').support.compl := by
          simp only [compl_support_mul, inf_idem]; exact le_rfl
        have hle₂ : I'.support.compl ≤ (I' * I).support.compl := by
          simp only [compl_support_mul, le_inf_iff]; exact ⟨le_rfl, h⟩
        refine ⟨I', hI', hle₁, hle₂, ?_⟩
        dsimp only [HomRep.comp, HomRep.ofRegular, HomRep.enlarge, enlarge,
          RelativeDifferenceConnection.mk_sheaf]
        simp only [restrictOpenHom_id, Category.comp_id, Category.id_comp, restrictOpenHom_map,
          homMk_hom_hom]
        rw [restrictOpenHom_map hle₁, restrictOpenHom_map hle₂]
      _ = _ := congrArg₂ (· ≫ ·) (isoOfRep_hom _).symm (toMeromorphic_map hI _).symm)

@[simp] theorem enlargeToMeromorphicIso_hom_app {I' I : X.IdealSheafData}
    (hI : I ∈ 𝒟) (hI' : I' ∈ 𝒟) (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (enlargeToMeromorphicIso hI hI' h).hom.app E = mkHom (HomRep.enlarge hI hI' h E) := (rfl)

@[simp] theorem enlargeToMeromorphicIso_inv_app {I' I : X.IdealSheafData}
    (hI : I ∈ 𝒟) (hI' : I' ∈ 𝒟) (h : I'.support.compl ≤ I.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    (enlargeToMeromorphicIso hI hI' h).inv.app E =
      mkHom (HomRep.enlarge hI hI' h E).inv := (rfl)

/-- Every meromorphic isomorphism has an invertible representative on an allowed open. -/
theorem exists_isoOfRep_eq {E F : Meromorphic 𝒟} (e : E ≅ F) :
    ∃ (r : HomRep E F) (_ : IsIso r.hom), isoOfRep r = e := by
  obtain ⟨r, hr⟩ := mkHom_surjective e.hom
  obtain ⟨K, hK, hle, hIso⟩ := (isIso_mkHom_iff r).mp (by rw [hr]; infer_instance)
  have : IsIso (r.restrict hK hle).hom := by rw [HomRep.restrict_hom]; exact hIso
  exact ⟨r.restrict hK hle, this, Iso.ext (by rw [isoOfRep_hom, mkHom_restrict, hr])⟩

/-! ### Subsheaf criteria for regular extensions and isomorphisms -/

/-- A meromorphic morphism between regular connections extends to a regular morphism iff on every
open it carries sections of the source sheaf into sections of the target sheaf. -/
theorem exists_regularHom_iff_image_range_subset {I : X.IdealSheafData} (hI : I ∈ 𝒟)
    {E F : RelativeDifferenceConnection σ I}
    (r : HomRep ((toMeromorphic 𝒟 I hI).obj E) ((toMeromorphic 𝒟 I hI).obj F)) :
    (∃ f : E ⟶ F, (toMeromorphic 𝒟 I hI).map f = mkHom r) ↔ ∀ W : X.Opens,
      ((Scheme.Modules.pushforward (ι r.bound.support.compl)).map (toModuleHom r.hom)).app W ''
        Set.range
          (((Scheme.Modules.pullbackPushforwardAdjunction (ι r.bound.support.compl)).unit.app
            E.sheaf.obj).app W) ⊆
        Set.range
          (((Scheme.Modules.pullbackPushforwardAdjunction (ι r.bound.support.compl)).unit.app
            F.sheaf.obj).app W) := by
  let j := ι r.bound.support.compl
  let uE := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app E.sheaf.obj
  let uF := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F.sheaf.obj
  have hcart := 𝒟.isEffectiveCartier r.bound_mem
  have : IsSchemeTheoreticallyDominant j := hcart.isSchemeTheoreticallyDominant_support_compl_ι
  have : IsAffineHom j :=
    r.bound.isAffineHom_support_compl_ι_of_locallyPrincipal hcart.locallyPrincipal
  have : Mono uF := j.mono_pullbackPushforwardAdjunction_unit F.sheaf.property
  let g : E.sheaf.obj ⟶ (Scheme.Modules.pullback j ⋙ Scheme.Modules.pushforward j).obj
      F.sheaf.obj := uE ≫ (Scheme.Modules.pushforward j).map (toModuleHom r.hom)
  trans (∃ f₀ : E.sheaf.obj ⟶ F.sheaf.obj, f₀ ≫ uF = g)
  swap
  · exact (uF.exists_comp_eq_iff_range_subset g).trans <| forall_congr' fun W ↦ by
      -- Pushforward acts on sections by the same component on the inverse image.
      dsimp only [g, toMeromorphic]; rw [← Set.range_comp]; rfl
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  have htransport (f₀ : E.sheaf.obj ⟶ F.sheaf.obj) :
      (Scheme.Modules.pullback j).map f₀ = toModuleHom r.hom ↔ f₀ ≫ uF = g := by
    have h := adj.homEquiv_naturality_right_square_iff f₀ uF uE (toModuleHom r.hom)
    simp only [uE, uF, adj, Adjunction.homEquiv_symm_unit, Category.comp_id,
      Category.id_comp] at h
    exact h
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f₀, hf₀⟩ ↦ ?_⟩
  · obtain ⟨K, hK, h₁, h₂, hEq⟩ := (HomRep.rel_iff_exists _ _).mp ((mkHom_eq_iff _ _).mp hf)
    have heq : (FiniteLocallyFreeSheaf.pullback j).map f.hom.hom = r.hom :=
      restrictOpenHom_injective_of_isEffectiveCartier h₂ (𝒟.isEffectiveCartier hK)
        (by rwa [restrictOpenHom_map, ← restrictOpenHom_map h₁ f.hom.hom])
    exact ⟨f.hom.hom.hom, (htransport _).mp
      ((toModuleHom_map f.hom.hom).symm.trans (congrArg toModuleHom heq))⟩
  · let f₁ : E.sheaf ⟶ F.sheaf := ObjectProperty.homMk f₀
    have hmap : (FiniteLocallyFreeSheaf.pullback j).map f₁ = r.hom :=
      hom_ext_of_toModuleHom_eq <| (toModuleHom_map f₁).trans ((htransport f₀).mpr hf₀)
    have hle : (r.bound * r.bound.comap σ).support.compl ≤ I.support.compl :=
      ((compl_support_mul r.bound (r.bound.comap σ)).le.trans inf_le_left).trans r.le_src
    have := pullback_homOfLE_faithful_of_isEffectiveCartier hle
      (𝒟.isEffectiveCartier (mul_mem r.bound_mem (𝒟.comap_mem r.bound_mem)))
    have hhor := (FiniteLocallyFreeSheaf.pullback (X.homOfLE hle)).map_injective <|
      (enlarge_comm_iff σ hle f₁).mp <| by
        rw [enlargeIso_hom_eq_restrictOpenHom, enlargeIso_hom_eq_restrictOpenHom]
        have hr := r.horizontal; dsimp only [toMeromorphic] at hr
        rw [← hmap, pullbackOpenHom_map, restrictOpenHom_map] at hr; exact hr
    have hsrc : r.bound.support.compl ≤ I.support.compl := by
      simpa only [toMeromorphic_obj_pole] using r.le_src
    exact ⟨homMk f₁ hhor, (mkHom_eq_iff _ _).mpr <| (HomRep.rel_iff_exists _ _).mpr
      ⟨r.bound, r.bound_mem, hsrc, le_rfl, by
        rw [restrictOpenHom_rfl]
        exact (restrictOpenHom_map hsrc f₁).trans hmap⟩⟩

/-- For a representative `r` invertible on the complement of its bound, `isoOfRep r` comes from
a regular isomorphism iff it maps sections of the source sheaf onto sections of the target sheaf
on every open. -/
theorem exists_regularIso_iff_image_range_eq {I : X.IdealSheafData} (hI : I ∈ 𝒟)
    {E F : RelativeDifferenceConnection σ I}
    (r : HomRep ((toMeromorphic 𝒟 I hI).obj E) ((toMeromorphic 𝒟 I hI).obj F)) [IsIso r.hom] :
    (∃ e : E ≅ F, (toMeromorphic 𝒟 I hI).mapIso e = isoOfRep r) ↔ ∀ W : X.Opens,
      ((Scheme.Modules.pushforward (ι r.bound.support.compl)).map (toModuleHom r.hom)).app W ''
        Set.range
          (((Scheme.Modules.pullbackPushforwardAdjunction (ι r.bound.support.compl)).unit.app
            E.sheaf.obj).app W) =
        Set.range
          (((Scheme.Modules.pullbackPushforwardAdjunction (ι r.bound.support.compl)).unit.app
            F.sheaf.obj).app W) := by
  let j := ι r.bound.support.compl
  let uE := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app E.sheaf.obj
  let uF := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F.sheaf.obj
  dsimp only [toMeromorphic, Functor.comp_obj, Functor.id_obj]
  let e := (Scheme.Modules.pushforward j).mapIso (asIso (toModuleHom r.hom))
  have hinclusion (W : X.Opens) :
      ((Scheme.Modules.pushforward j).map
        (toModuleHom (CategoryTheory.inv r.hom))).app W '' Set.range (uF.app W) ⊆
          Set.range (uE.app W) ↔
        Set.range (uF.app W) ⊆
          ((Scheme.Modules.pushforward j).map (toModuleHom r.hom)).app W ''
            Set.range (uE.app W) := by
    rw [toModuleHom_inv]
    let eW := (Scheme.Modules.sectionsLinearEquiv e W).toEquiv
    have hhom : ⇑eW = ⇑(e.hom.app W) := funext (Scheme.Modules.sectionsLinearEquiv_apply e W)
    have hinv : ⇑eW.symm = ⇑(e.inv.app W) :=
      funext (Scheme.Modules.sectionsLinearEquiv_symm_apply e W)
    have h := eW.symm_image_subset (Set.range (uE.app W)) (Set.range (uF.app W))
    rw [hhom, hinv] at h
    exact h
  have hinv_iff : (∃ g : F ⟶ E, (toMeromorphic 𝒟 I hI).map g = mkHom r.inv) ↔
      ∀ W : X.Opens, ((Scheme.Modules.pushforward j).map
        (toModuleHom (CategoryTheory.inv r.hom))).app W '' Set.range (uF.app W) ⊆
          Set.range (uE.app W) := exists_regularHom_iff_image_range_subset hI r.inv
  refine ⟨fun ⟨e, he⟩ W ↦ Set.Subset.antisymm
    ((exists_regularHom_iff_image_range_subset hI r).mp ⟨e.hom, congrArg Iso.hom he⟩ W)
    ((hinclusion W).mp (hinv_iff.mp ⟨e.inv, congrArg Iso.inv he⟩ W)), fun heq ↦ ?_⟩
  obtain ⟨f, hf⟩ := (exists_regularHom_iff_image_range_subset hI r).mpr fun W ↦ (heq W).subset
  obtain ⟨g, hg⟩ := hinv_iff.mpr fun W ↦ (hinclusion W).mpr (heq W).symm.subset
  refine ⟨⟨f, g, ?_, ?_⟩, Iso.ext hf⟩
  · apply (toMeromorphic 𝒟 I hI).map_injective
    rw [Functor.map_comp, (toMeromorphic 𝒟 I hI).map_id, hf, hg,
      ← isoOfRep_hom r, ← isoOfRep_inv r, Iso.hom_inv_id]
  · apply (toMeromorphic 𝒟 I hI).map_injective
    rw [Functor.map_comp, (toMeromorphic 𝒟 I hI).map_id, hg, hf,
      ← isoOfRep_hom r, ← isoOfRep_inv r, Iso.inv_hom_id]

end Core

/-! ### Equivariant pullback and base change -/

section Pullback

variable {X X' : Scheme.{u}} {σ : X ⟶ X} {σ' : X' ⟶ X'}
  {𝒟 : PoleClass σ} {𝒟' : PoleClass σ'}

/-- Pull back a representative of a meromorphic horizontal morphism along an equivariant map
`h : X' ⟶ X` preserving allowed pole divisors. -/
-- The bound must reduce in the type of the representative's morphism.
@[expose] def HomRep.pullback (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    {E F : Meromorphic 𝒟} (r : HomRep E F) :
    HomRep
      (⟨E.pole.comap h, h𝒟 E.pole_mem,
        (RelativeDifferenceConnection.pullback h hcomm E.pole).obj E.conn⟩ : Meromorphic 𝒟')
      ⟨F.pole.comap h, h𝒟 F.pole_mem,
        (RelativeDifferenceConnection.pullback h hcomm F.pole).obj F.conn⟩ where
  bound := r.bound.comap h; bound_mem := h𝒟 r.bound_mem
  le_src := Scheme.IdealSheafData.compl_support_comap_mono r.le_src h
  le_tgt := Scheme.IdealSheafData.compl_support_comap_mono r.le_tgt h
  hom := pullbackOpenHom h (r.bound.compl_support_comap h).le r.hom
  horizontal := by
    have hle : (r.bound.comap h * (r.bound.comap h).comap σ').support.compl ≤
        h ⁻¹ᵁ (r.bound * r.bound.comap σ).support.compl := by
      simp only [compl_support_mul, compl_support_comap, ← Scheme.Hom.comp_preimage, ← hcomm]
      exact le_rfl
    have hpb := congrArg (pullbackOpenHom h hle) r.horizontal
    rw [pullbackOpenHom_comp, pullbackOpenHom_comp] at hpb
    have heq := (CommSq.mk hcomm).pullbackOpenHom_pullbackOpenHom
      (compl_support_mul_comap_le_preimage_right σ r.bound r.bound)
      (r.bound.compl_support_comap h).le
      (compl_support_mul_comap_le_preimage_right σ' (r.bound.comap h) (r.bound.comap h)) hle r.hom
    dsimp only [RelativeDifferenceConnection.pullback, RelativeDifferenceConnection.mk_sheaf]
    rw [heq]
    have hpb' := congrArg
      (· ≫ (FiniteLocallyFreeSheaf.pullback _).map
        ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app F.conn.sheaf)) hpb
    rw [RelativeDifferenceConnection.mk_iso, RelativeDifferenceConnection.mk_iso,
      pullbackIso_hom_eq_pullbackOpenHom h hcomm E.pole E.conn,
      pullbackIso_hom_eq_pullbackOpenHom h hcomm F.pole F.conn]
    simp only [restrictOpenHom_comp,
      restrictOpenHom_pullbackOpenHom, pullbackOpenHom_restrictOpenHom, restrictOpenHom_map,
      Category.assoc] at hpb' ⊢
    simpa only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.id_comp] using hpb'

@[simp] theorem HomRep.pullback_bound (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    {E F : Meromorphic 𝒟} (r : HomRep E F) :
    (r.pullback h hcomm h𝒟).bound = r.bound.comap h := (rfl)

@[simp] theorem HomRep.pullback_hom (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    {E F : Meromorphic 𝒟} (r : HomRep E F) :
    (r.pullback h hcomm h𝒟).hom = pullbackOpenHom h (r.bound.compl_support_comap h).le r.hom :=
  (rfl)

/-- Equivariant pullback of meromorphic relative difference connections along `h : X' ⟶ X`
preserving allowed pole divisors. -/
-- The object function must reduce in the type of the mapped representative.
@[expose] def pullback (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟') :
    Meromorphic 𝒟 ⥤ Meromorphic 𝒟' where
  obj E := ⟨E.pole.comap h, h𝒟 E.pole_mem,
    (RelativeDifferenceConnection.pullback h hcomm E.pole).obj E.conn⟩
  map f := Quotient.liftOn f (fun r ↦ mkHom (r.pullback h hcomm h𝒟)) fun r₁ r₂ hrel ↦ by
    obtain ⟨K, hK, h₁, h₂, hEq⟩ := (HomRep.rel_iff_exists r₁ r₂).mp hrel
    refine (mkHom_eq_iff _ _).mpr <| (HomRep.rel_iff_exists _ _).mpr
      ⟨K.comap h, h𝒟 hK, Scheme.IdealSheafData.compl_support_comap_mono h₁ h,
        Scheme.IdealSheafData.compl_support_comap_mono h₂ h, ?_⟩
    dsimp only [HomRep.pullback, RelativeDifferenceConnection.pullback,
      RelativeDifferenceConnection.mk_sheaf]
    rw [restrictOpenHom_pullbackOpenHom, restrictOpenHom_pullbackOpenHom,
      ← pullbackOpenHom_restrictOpenHom h h₁ (K.compl_support_comap h).le, hEq,
      pullbackOpenHom_restrictOpenHom]
  map_id E := by
    rw [← mkHom_id]
    -- The map of the functor sends the class of the identity representative to its pullback.
    change mkHom _ = mkHom _
    rw [mkHom_eq_iff, HomRep.rel_iff_exists]
    refine ⟨E.pole.comap h, h𝒟 E.pole_mem, le_rfl, le_rfl, ?_⟩
    dsimp only [HomRep.id, HomRep.pullback, RelativeDifferenceConnection.pullback,
      RelativeDifferenceConnection.mk_sheaf]
    rw [restrictOpenHom_rfl, restrictOpenHom_rfl, pullbackOpenHom_id]
  map_comp f g := Quotient.inductionOn₂ f g fun r₁ r₂ ↦ by
    -- The quotient maps evaluate on representatives in each of the two compositions.
    change mkHom _ = mkHom _ ≫ mkHom _
    rw [← mkHom_comp, mkHom_eq_iff, HomRep.rel_iff_exists]
    have hle : (r₁.bound.comap h * r₂.bound.comap h).support.compl ≤
        ((r₁.bound * r₂.bound).comap h).support.compl := by simp [comap_mul]
    refine ⟨r₁.bound.comap h * r₂.bound.comap h, mul_mem (h𝒟 r₁.bound_mem) (h𝒟 r₂.bound_mem),
      hle, le_rfl, ?_⟩
    dsimp only [HomRep.comp, HomRep.pullback, RelativeDifferenceConnection.pullback,
      RelativeDifferenceConnection.mk_sheaf]
    simp only [restrictOpenHom_rfl, restrictOpenHom_comp, restrictOpenHom_pullbackOpenHom,
      pullbackOpenHom_comp, pullbackOpenHom_restrictOpenHom]

theorem pullback_obj (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟') (E : Meromorphic 𝒟) :
    (pullback h hcomm h𝒟).obj E = ⟨E.pole.comap h, h𝒟 E.pole_mem,
      (RelativeDifferenceConnection.pullback h hcomm E.pole).obj E.conn⟩ := (rfl)

@[simp] theorem pullback_obj_pole (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟') (E : Meromorphic 𝒟) :
    ((pullback h hcomm h𝒟).obj E).pole = E.pole.comap h := (rfl)

@[simp] theorem pullback_obj_conn (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟') (E : Meromorphic 𝒟) :
    ((pullback h hcomm h𝒟).obj E).conn =
      (RelativeDifferenceConnection.pullback h hcomm E.pole).obj E.conn := (rfl)

/-- The sheaf of the pullback is the ordinary pullback of the underlying sheaf. -/
theorem pullback_obj_conn_sheaf (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟') (E : Meromorphic 𝒟) :
    ((pullback h hcomm h𝒟).obj E).conn.sheaf =
      (FiniteLocallyFreeSheaf.pullback h).obj E.conn.sheaf := (rfl)

@[simp] theorem pullback_map_mkHom (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    {E F : Meromorphic 𝒟} (r : HomRep E F) :
    (pullback h hcomm h𝒟).map (mkHom r) = mkHom (r.pullback h hcomm h𝒟) := (rfl)

/-- `toMeromorphic` commutes with equivariant pullback up to canonical natural isomorphism. -/
def toMeromorphicPullbackIso (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    (I : X.IdealSheafData) (hI : I ∈ 𝒟) :
    RelativeDifferenceConnection.pullback h hcomm I ⋙ toMeromorphic 𝒟' (I.comap h) (h𝒟 hI) ≅
      toMeromorphic 𝒟 I hI ⋙ pullback h hcomm h𝒟 :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    simp only [Functor.comp_map, Iso.refl_hom]
    have hleft := toMeromorphic_map (h𝒟 hI)
      ((RelativeDifferenceConnection.pullback h hcomm I).map f)
    have hright := (congrArg (pullback h hcomm h𝒟).map (toMeromorphic_map hI f)).trans
      (pullback_map_mkHom h hcomm h𝒟 _)
    have hrep :
        mkHom (HomRep.ofRegular (h𝒟 hI) ((RelativeDifferenceConnection.pullback h hcomm I).map f)) =
          mkHom ((HomRep.ofRegular hI f).pullback h hcomm h𝒟) := by
      rw [mkHom_eq_iff, HomRep.rel_iff_exists]
      refine ⟨I.comap h, h𝒟 hI, le_rfl, le_rfl, ?_⟩
      dsimp only [HomRep.pullback, HomRep.ofRegular]
      simp only [restrictOpenHom_rfl, RelativeDifferenceConnection.pullback_map_hom,
        pullbackOpenHom_map]
      exact (restrictOpenHom_rfl _).symm
    exact (Category.comp_id _).trans (hleft.trans (hrep.trans
      (hright.symm.trans (Category.id_comp _).symm)))

@[simp] theorem toMeromorphicPullbackIso_hom_app (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    (I : X.IdealSheafData) (hI : I ∈ 𝒟) (E : RelativeDifferenceConnection σ I) :
    (toMeromorphicPullbackIso h hcomm h𝒟 I hI).hom.app E = 𝟙 _ := (rfl)

@[simp] theorem toMeromorphicPullbackIso_inv_app (h : X' ⟶ X) (hcomm : h ≫ σ = σ' ≫ h)
    (h𝒟 : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap h ∈ 𝒟')
    (I : X.IdealSheafData) (hI : I ∈ 𝒟) (E : RelativeDifferenceConnection σ I) :
    (toMeromorphicPullbackIso h hcomm h𝒟 I hI).inv.app E = 𝟙 _ := (rfl)

/-- A regular map after enlarging the source defines a meromorphic representative on the
target's pole complement. -/
@[expose] def HomRep.ofEnlarged {E F : Meromorphic 𝒟}
    (h : F.pole.support.compl ≤ E.pole.support.compl)
    (f : (RelativeDifferenceConnection.enlarge σ h).obj E.conn ⟶ F.conn) : HomRep E F where
  bound := F.pole
  bound_mem := F.pole_mem
  le_src := h
  le_tgt := le_rfl
  hom := (FiniteLocallyFreeSheaf.pullback (ι F.pole.support.compl)).map f.hom.hom
  horizontal := by
    have hc := (HomRep.ofRegular F.pole_mem f).horizontal
    dsimp only [HomRep.ofRegular] at hc
    rw [enlarge_obj_iso, enlargeIso_hom_eq_restrictOpenHom] at hc
    -- The sheaf of the enlarged source reduces to `E.conn.sheaf` by `enlarge_obj_sheaf`.
    erw [restrictOpenHom_trans] at hc
    exact hc

@[simp] lemma HomRep.ofEnlarged_bound {E F : Meromorphic 𝒟}
    (h : F.pole.support.compl ≤ E.pole.support.compl)
    (f : (RelativeDifferenceConnection.enlarge σ h).obj E.conn ⟶ F.conn) :
    (ofEnlarged h f).bound = F.pole := (rfl)

@[simp] lemma HomRep.ofEnlarged_hom {E F : Meromorphic 𝒟}
    (h : F.pole.support.compl ≤ E.pole.support.compl)
    (f : (RelativeDifferenceConnection.enlarge σ h).obj E.conn ⟶ F.conn) :
    (ofEnlarged h f).hom = (FiniteLocallyFreeSheaf.pullback (ι F.pole.support.compl)).map
      f.hom.hom := (rfl)

private lemma mkHom_comp_eq_mkHom_comp_of_restrict {E F G H : Meromorphic 𝒟}
    (a : HomRep E F) (b : HomRep F H) (c : HomRep E G) (d : HomRep G H)
    {K : X.IdealSheafData} (hK : K ∈ 𝒟)
    (ha : K.support.compl ≤ a.bound.support.compl) (hb : K.support.compl ≤ b.bound.support.compl)
    (hc : K.support.compl ≤ c.bound.support.compl) (hd : K.support.compl ≤ d.bound.support.compl)
    (h : restrictOpenHom ha a.hom ≫ restrictOpenHom hb b.hom =
      restrictOpenHom hc c.hom ≫ restrictOpenHom hd d.hom) :
    mkHom a ≫ mkHom b = mkHom c ≫ mkHom d := by
  rw [← mkHom_comp, ← mkHom_comp, mkHom_eq_iff, HomRep.rel_iff_exists]
  refine ⟨K, hK, HomRep.le_compl_support_comp a b ha hb,
    HomRep.le_compl_support_comp c d hc hd, ?_⟩
  rw [HomRep.comp_hom, HomRep.comp_hom]
  -- Use the supplied inclusion proofs, since the composition bounds occur in the morphism types.
  refine Eq.trans (restrictOpenHom_comp _ _ _) (Eq.trans ?_ (restrictOpenHom_comp _ _ _).symm)
  have hab := HomRep.le_compl_support_comp a b ha hb
  have hcd := HomRep.le_compl_support_comp c d hc hd
  refine (congrArg₂ (· ≫ ·) (restrictOpenHom_trans _ hab a.hom)
    (restrictOpenHom_trans _ hab b.hom)).trans (h.trans ?_)
  exact (congrArg₂ (· ≫ ·) (restrictOpenHom_trans _ hcd c.hom)
    (restrictOpenHom_trans _ hcd d.hom)).symm

section Identity

variable (𝒟 : PoleClass σ)

/-- The unit comparison on the complement of the original pole divisor. -/
@[expose] def HomRep.pullbackId (E : Meromorphic 𝒟) :
    HomRep ((Meromorphic.pullback (𝟙 X) (by simp) (PoleClass.comap_id_mem 𝒟)).obj E) E :=
  ofEnlarged (by simp)
    ((RelativeDifferenceConnection.pullbackId σ E.pole).hom.app E.conn)

@[simp] lemma HomRep.pullbackId_bound (E : Meromorphic 𝒟) :
    (pullbackId 𝒟 E).bound = E.pole := (rfl)

@[simp] lemma HomRep.pullbackId_hom (E : Meromorphic 𝒟) :
    (pullbackId 𝒟 E).hom =
      (FiniteLocallyFreeSheaf.pullback (ι E.pole.support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackId X).hom.app E.conn.sheaf) := by
  dsimp only [pullbackId, ofEnlarged]
  rw [RelativeDifferenceConnection.pullbackId_hom_app_hom_hom]
  -- The enlargement leaves the underlying pullback sheaf fixed, so the transport is reflexive.
  change (FiniteLocallyFreeSheaf.pullback (ι E.pole.support.compl)).map
    (eqToHom (rfl : (FiniteLocallyFreeSheaf.pullback (𝟙 X)).obj E.conn.sheaf = _) ≫
      (FiniteLocallyFreeSheaf.pullbackId X).hom.app E.conn.sheaf) = _
  rw [eqToHom_refl, Category.id_comp]

instance (E : Meromorphic 𝒟) : IsIso (HomRep.pullbackId 𝒟 E).hom := by
  rw [HomRep.pullbackId_hom]
  exact ((FiniteLocallyFreeSheaf.pullback (ι E.pole.support.compl)).mapIso
    ((FiniteLocallyFreeSheaf.pullbackId X).app E.conn.sheaf)).isIso_hom

/-- Pullback along the identity is naturally isomorphic to the identity on meromorphic
connections. -/
def pullbackId : pullback (𝟙 X) (by simp) (PoleClass.comap_id_mem 𝒟) ≅ 𝟭 (Meromorphic 𝒟) :=
  NatIso.ofComponents (fun E ↦ isoOfRep (HomRep.pullbackId 𝒟 E)) fun {E F} f ↦ by
    obtain ⟨r, rfl⟩ := mkHom_surjective f
    refine mkHom_comp_eq_mkHom_comp_of_restrict
      (r.pullback (𝟙 X) (by simp) (PoleClass.comap_id_mem 𝒟)) (HomRep.pullbackId 𝒟 F)
      (HomRep.pullbackId 𝒟 E) r r.bound_mem ?_ r.le_tgt r.le_src le_rfl ?_
    · rw [HomRep.pullback_bound, Scheme.IdealSheafData.comap_id]
    rw [HomRep.pullback_hom, HomRep.pullbackId_hom, HomRep.pullbackId_hom]
    have hw : r.bound.support.compl ≤ (r.bound.comap (𝟙 X)).support.compl := by simp
    -- The sheaf in `pullback_obj_conn_sheaf` is an index of the morphism type.
    -- Rewriting it alone leaves the morphism and the restriction at the old indices, so
    -- use definitional equality to unfold the sheaf and the open bound together.
    change restrictOpenHom hw (pullbackOpenHom (𝟙 X) (r.bound.compl_support_comap _).le r.hom) ≫
        restrictOpenHom r.le_tgt ((FiniteLocallyFreeSheaf.pullback (ι _)).map
          ((FiniteLocallyFreeSheaf.pullbackId X).hom.app F.conn.sheaf)) =
      restrictOpenHom r.le_src ((FiniteLocallyFreeSheaf.pullback (ι _)).map
        ((FiniteLocallyFreeSheaf.pullbackId X).hom.app E.conn.sheaf)) ≫
        restrictOpenHom le_rfl r.hom
    rw [restrictOpenHom_map, restrictOpenHom_map, restrictOpenHom_pullbackOpenHom,
      restrictOpenHom_rfl, pullbackOpenHom_id_base, Category.assoc, Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id_app]
    congr 1
    exact (congrArg (r.hom ≫ ·)
      ((FiniteLocallyFreeSheaf.pullback (ι r.bound.support.compl)).map_id F.conn.sheaf)).trans
        (Category.comp_id r.hom)

@[simp] theorem pullbackId_hom_app (E : Meromorphic 𝒟) :
    (pullbackId 𝒟).hom.app E = mkHom (HomRep.pullbackId 𝒟 E) := (rfl)

@[simp] theorem pullbackId_inv_app (E : Meromorphic 𝒟) :
    (pullbackId 𝒟).inv.app E = mkHom (HomRep.pullbackId 𝒟 E).inv := (rfl)

end Identity

section Composition

variable {X'' : Scheme.{u}} {σ'' : X'' ⟶ X''} {𝒟'' : PoleClass σ''}
  (p : X' ⟶ X) (q : X'' ⟶ X') (hp : p ≫ σ = σ' ≫ p) (hq : q ≫ σ' = σ'' ≫ q)
  (dp : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap p ∈ 𝒟')
  (dq : ∀ {J : X'.IdealSheafData}, J ∈ 𝒟' → J.comap q ∈ 𝒟'')

/-- The comparison between two successive pullbacks and pullback along their composite. -/
@[expose] def HomRep.pullbackComp (E : Meromorphic 𝒟) :
    HomRep ((Meromorphic.pullback q hq dq).obj ((Meromorphic.pullback p hp dp).obj E))
      ((Meromorphic.pullback (q ≫ p) ((CommSq.mk hq.symm).vert_comp
        (CommSq.mk hp.symm)).w.symm (PoleClass.comap_comp_mem p q dp dq)).obj E) :=
  ofEnlarged (by simp [Scheme.IdealSheafData.comap_comp])
    ((RelativeDifferenceConnection.pullbackComp p q hp hq E.pole).hom.app E.conn)

@[simp] lemma HomRep.pullbackComp_bound (E : Meromorphic 𝒟) :
    (pullbackComp p q hp hq dp dq E).bound = E.pole.comap (q ≫ p) := (rfl)

@[simp] lemma HomRep.pullbackComp_hom (E : Meromorphic 𝒟) :
    (pullbackComp p q hp hq dp dq E).hom =
      (FiniteLocallyFreeSheaf.pullback (ι (E.pole.comap (q ≫ p)).support.compl)).map
        ((FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E.conn.sheaf) := by
  exact congrArg (fun g ↦ (FiniteLocallyFreeSheaf.pullback
    (ι (E.pole.comap (q ≫ p)).support.compl)).map g)
      (RelativeDifferenceConnection.pullbackComp_hom_app_hom_hom p q hp hq E.pole E.conn)

instance (E : Meromorphic 𝒟) : IsIso (HomRep.pullbackComp p q hp hq dp dq E).hom := by
  rw [HomRep.pullbackComp_hom]
  exact ((FiniteLocallyFreeSheaf.pullback (ι (E.pole.comap (q ≫ p)).support.compl)).mapIso
    ((FiniteLocallyFreeSheaf.pullbackComp q p).app E.conn.sheaf)).isIso_hom

/-- Two successive equivariant pullbacks are naturally isomorphic to pullback along the
composite. -/
def pullbackComp : pullback p hp dp ⋙ pullback q hq dq ≅
    pullback (q ≫ p) ((CommSq.mk hq.symm).vert_comp (CommSq.mk hp.symm)).w.symm
      (PoleClass.comap_comp_mem p q dp dq) :=
  NatIso.ofComponents (fun E ↦ isoOfRep (HomRep.pullbackComp p q hp hq dp dq E))
    fun {E F} f ↦ by
      obtain ⟨r, rfl⟩ := mkHom_surjective f
      refine mkHom_comp_eq_mkHom_comp_of_restrict
        ((r.pullback p hp dp).pullback q hq dq) (HomRep.pullbackComp p q hp hq dp dq F)
        (HomRep.pullbackComp p q hp hq dp dq E)
        (r.pullback (q ≫ p) ((CommSq.mk hq.symm).vert_comp (CommSq.mk hp.symm)).w.symm
          (PoleClass.comap_comp_mem p q dp dq))
        (PoleClass.comap_comp_mem p q dp dq r.bound_mem) ?_
        (Scheme.IdealSheafData.compl_support_comap_mono r.le_tgt _)
        (Scheme.IdealSheafData.compl_support_comap_mono r.le_src _) le_rfl ?_
      · rw [HomRep.pullback_bound, HomRep.pullback_bound, ← Scheme.IdealSheafData.comap_comp]
      simp only [HomRep.pullback_hom, HomRep.pullbackComp_hom]
      let W := (r.bound.comap (q ≫ p)).support.compl
      have hw : W ≤ ((r.bound.comap p).comap q).support.compl := by
        rw [← Scheme.IdealSheafData.comap_comp]
      -- The sheaves and the open bounds occur in the types of the restricted morphisms.
      -- Rewriting with `pullback_obj_conn_sheaf` alone would abstract the sheaf out of those
      -- types without transporting the morphisms. Unfold the dependent indices together.
      change restrictOpenHom hw (pullbackOpenHom q ((r.bound.comap p).compl_support_comap q).le
          (pullbackOpenHom p (r.bound.compl_support_comap p).le r.hom)) ≫
          restrictOpenHom (Scheme.IdealSheafData.compl_support_comap_mono r.le_tgt (q ≫ p))
            ((FiniteLocallyFreeSheaf.pullback (ι _)).map
              ((FiniteLocallyFreeSheaf.pullbackComp q p).hom.app F.conn.sheaf)) =
        restrictOpenHom (Scheme.IdealSheafData.compl_support_comap_mono r.le_src (q ≫ p))
          ((FiniteLocallyFreeSheaf.pullback (ι _)).map
            ((FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E.conn.sheaf)) ≫
          restrictOpenHom le_rfl (pullbackOpenHom (q ≫ p)
            (r.bound.compl_support_comap (q ≫ p)).le r.hom)
      rw [restrictOpenHom_map, restrictOpenHom_map, restrictOpenHom_pullbackOpenHom,
        restrictOpenHom_rfl, pullbackOpenHom_comp_base]

@[simp] theorem pullbackComp_hom_app (E : Meromorphic 𝒟) :
    (pullbackComp p q hp hq dp dq).hom.app E =
      mkHom (HomRep.pullbackComp p q hp hq dp dq E) := (rfl)

@[simp] theorem pullbackComp_inv_app (E : Meromorphic 𝒟) :
    (pullbackComp p q hp hq dp dq).inv.app E =
      mkHom (HomRep.pullbackComp p q hp hq dp dq E).inv := (rfl)

end Composition

/-- Equal equivariant morphisms induce the same meromorphic pullback. -/
lemma pullback_congr {p q : X' ⟶ X} {hp : p ≫ σ = σ' ≫ p} {hq : q ≫ σ = σ' ≫ q}
    {dp : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap p ∈ 𝒟'}
    {dq : ∀ {I : X.IdealSheafData}, I ∈ 𝒟 → I.comap q ∈ 𝒟'} (h : p = q) :
    pullback p hp dp = pullback q hq dq := by
  subst q
  rfl

section BaseChange

variable {B S S' S'' X : Scheme.{u}} (f : X ⟶ B) (s : S ⟶ B) (s' : S' ⟶ B)
  (s'' : S'' ⟶ B) (g : S' ⟶ S) (g' : S'' ⟶ S') (hs : g ≫ s = s') (hs' : g' ≫ s' = s'')
  (σ : X ⟶ X) [Flat σ] (hσ : σ ≫ f = f)

/-- Base change along a morphism over `B`, with the target structure map supplied explicitly. -/
-- Expose the pullback endpoints used in the composition comparison's component formulas.
@[expose] def baseChange :
    Meromorphic (PoleClass.relativeOnPullback f s σ hσ) ⥤
      Meromorphic (PoleClass.relativeOnPullback f s' σ hσ) :=
  pullback (Limits.pullback.mapSnd f s s' g hs) (by ext <;> simp)
    (PoleClass.comap_mapSnd_mem_relativeOnPullback f s s' g hs σ hσ)

theorem baseChange_eq_pullback :
    baseChange f s s' g hs σ hσ =
    pullback (Limits.pullback.mapSnd f s s' g hs) (by ext <;> simp)
      (PoleClass.comap_mapSnd_mem_relativeOnPullback f s s' g hs σ hσ) := (rfl)

/-- Base change along the identity agrees with pullback along the identity of the fiber product. -/
theorem baseChange_id_eq_pullback_id :
    baseChange f s s (𝟙 S) (Category.id_comp s) σ hσ =
      pullback (𝟙 _) (by simp) (PoleClass.comap_id_mem _) :=
  (baseChange_eq_pullback f s s (𝟙 S) (Category.id_comp s) σ hσ).trans <|
    pullback_congr (Limits.pullback.mapSnd_id f s)

/-- Base change along the identity is naturally isomorphic to the identity functor. -/
def baseChangeId :
    baseChange f s s (𝟙 S) (Category.id_comp s) σ hσ ≅ 𝟭 _ :=
  eqToIso (baseChange_id_eq_pullback_id f s σ hσ) ≪≫ pullbackId _

/-- The identity comparison is represented by the underlying pullback comparison after transport. -/
@[simp] theorem baseChangeId_hom_app (E : Meromorphic (PoleClass.relativeOnPullback f s σ hσ)) :
    (baseChangeId f s σ hσ).hom.app E =
      (eqToIso (baseChange_id_eq_pullback_id f s σ hσ)).hom.app E ≫
        mkHom (HomRep.pullbackId (PoleClass.relativeOnPullback f s σ hσ) E) := by
  -- In both directions evaluate the composite only after identifying the natural transformation.
  have h : (baseChangeId f s σ hσ).hom =
      (eqToIso (baseChange_id_eq_pullback_id f s σ hσ)).hom ≫ (pullbackId _).hom := by
    rw [baseChangeId, Iso.trans_hom]
  refine (NatTrans.congr_app h E).trans ?_
  refine (NatTrans.comp_app _ _ E).trans ?_
  -- In all four proofs compare composition and its two arguments separately to keep the
  -- quotient maps folded. Only the pullback component changes. The transport is unchanged.
  refine congr (congr ?_ ?_) ?_
  · rfl -- The identity functor sends E to E by definition.
  · rfl
  · exact pullbackId_hom_app _ E

/-- The inverse identity comparison uses the inverse representative before transporting back. -/
@[simp] theorem baseChangeId_inv_app (E : Meromorphic (PoleClass.relativeOnPullback f s σ hσ)) :
    (baseChangeId f s σ hσ).inv.app E =
      mkHom (HomRep.pullbackId (PoleClass.relativeOnPullback f s σ hσ) E).inv ≫
        (eqToIso (baseChange_id_eq_pullback_id f s σ hσ)).inv.app E := by
  have h : (baseChangeId f s σ hσ).inv =
      (pullbackId _).inv ≫ (eqToIso (baseChange_id_eq_pullback_id f s σ hσ)).inv := by
    rw [baseChangeId, Iso.trans_inv]
  refine (NatTrans.congr_app h E).trans ?_
  refine (NatTrans.comp_app _ _ E).trans ?_
  refine congr (congr ?_ ?_) ?_
  · rfl
  · exact pullbackId_inv_app _ E
  · rfl

/-- Pullback along the composite of the two induced maps is base change along the composite. -/
theorem pullback_mapSnd_comp_mapSnd_eq_baseChange_comp :
    pullback (Limits.pullback.mapSnd f s' s'' g' hs' ≫ Limits.pullback.mapSnd f s s' g hs)
      (by ext <;> simp)
      (PoleClass.comap_comp_mem _ _
        (PoleClass.comap_mapSnd_mem_relativeOnPullback f s s' g hs σ hσ)
        (PoleClass.comap_mapSnd_mem_relativeOnPullback f s' s'' g' hs' σ hσ)) =
      baseChange f s s'' (g' ≫ g) (by rw [Category.assoc, hs, hs']) σ hσ :=
  (pullback_congr (Limits.pullback.mapSnd_comp f s s' s'' g hs g' hs')).trans
    (baseChange_eq_pullback f s s'' (g' ≫ g) (by rw [Category.assoc, hs, hs']) σ hσ).symm

/-- Two successive base changes agree with base change along the composite over `B`. -/
def baseChangeComp :
    baseChange f s s' g hs σ hσ ⋙ baseChange f s' s'' g' hs' σ hσ ≅
      baseChange f s s'' (g' ≫ g) (by rw [Category.assoc, hs, hs']) σ hσ :=
  pullbackComp (Limits.pullback.mapSnd f s s' g hs) (Limits.pullback.mapSnd f s' s'' g' hs')
      (by ext <;> simp) (by ext <;> simp)
      (PoleClass.comap_mapSnd_mem_relativeOnPullback f s s' g hs σ hσ)
      (PoleClass.comap_mapSnd_mem_relativeOnPullback f s' s'' g' hs' σ hσ) ≪≫
    eqToIso (pullback_mapSnd_comp_mapSnd_eq_baseChange_comp f s s' s'' g g' hs hs' σ hσ)

/-- The composition comparison is represented by the underlying pullback comparison,
followed by transport to base change along the composite. -/
@[simp] theorem baseChangeComp_hom_app
    (E : Meromorphic (PoleClass.relativeOnPullback f s σ hσ)) :
    (baseChangeComp f s s' s'' g g' hs hs' σ hσ).hom.app E =
      mkHom (HomRep.pullbackComp (Limits.pullback.mapSnd f s s' g hs)
        (Limits.pullback.mapSnd f s' s'' g' hs') (by ext <;> simp) (by ext <;> simp)
        (PoleClass.comap_mapSnd_mem_relativeOnPullback f s s' g hs σ hσ)
        (PoleClass.comap_mapSnd_mem_relativeOnPullback f s' s'' g' hs' σ hσ) E) ≫
      (eqToIso (pullback_mapSnd_comp_mapSnd_eq_baseChange_comp
        f s s' s'' g g' hs hs' σ hσ)).hom.app E := by
  -- Keep the two base changes as the source here and the target for the inverse.
  -- Inferring this endpoint from pullbackComp makes the kernel unfold meromorphic composition.
  -- Unfolding baseChange below uses the definitional equality in baseChange_eq_pullback.
  have h : (baseChangeComp f s s' s'' g g' hs hs' σ hσ).hom =
      CategoryStruct.comp
        (X := baseChange f s s' g hs σ hσ ⋙ baseChange f s' s'' g' hs' σ hσ)
        (pullbackComp _ _ _ _ _ _).hom
        (eqToIso (pullback_mapSnd_comp_mapSnd_eq_baseChange_comp
          f s s' s'' g g' hs hs' σ hσ)).hom := by
    unfold baseChangeComp baseChange
    rw [Iso.trans_hom]
  refine (NatTrans.congr_app h E).trans ?_
  refine (NatTrans.comp_app _ _ E).trans ?_
  refine congr (congr ?_ ?_) ?_
  · rfl
  · exact pullbackComp_hom_app _ _ _ _ _ _ E
  · rfl

/-- The inverse composition comparison applies the inverse transport before the inverse
pullback comparison. -/
@[simp] theorem baseChangeComp_inv_app
    (E : Meromorphic (PoleClass.relativeOnPullback f s σ hσ)) :
    (baseChangeComp f s s' s'' g g' hs hs' σ hσ).inv.app E =
      (eqToIso (pullback_mapSnd_comp_mapSnd_eq_baseChange_comp
        f s s' s'' g g' hs hs' σ hσ)).inv.app E ≫
      mkHom (HomRep.pullbackComp (Limits.pullback.mapSnd f s s' g hs)
        (Limits.pullback.mapSnd f s' s'' g' hs') (by ext <;> simp) (by ext <;> simp)
        (PoleClass.comap_mapSnd_mem_relativeOnPullback f s s' g hs σ hσ)
        (PoleClass.comap_mapSnd_mem_relativeOnPullback f s' s'' g' hs' σ hσ) E).inv := by
  have h : (baseChangeComp f s s' s'' g g' hs hs' σ hσ).inv =
      CategoryStruct.comp
        (Z := baseChange f s s' g hs σ hσ ⋙ baseChange f s' s'' g' hs' σ hσ)
        (eqToIso (pullback_mapSnd_comp_mapSnd_eq_baseChange_comp
          f s s' s'' g g' hs hs' σ hσ)).inv
        (pullbackComp _ _ _ _ _ _).inv := by
    unfold baseChangeComp baseChange
    rw [Iso.trans_inv]
  refine (NatTrans.congr_app h E).trans ?_
  refine (NatTrans.comp_app _ _ E).trans ?_
  refine congr (congr ?_ ?_) ?_
  · rfl -- The composite evaluates by applying the two pullbacks successively.
  · rfl
  · exact pullbackComp_inv_app _ _ _ _ _ _ E

end BaseChange

end Pullback

end Meromorphic

end RelativeDifferenceConnection

end

end TauCeti.AlgebraicGeometry
