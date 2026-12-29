/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Linear.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Monoidal
public import TauCeti.CategoryTheory.Bicategory.Linear.Basic
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Tensor.Basic
public import TauCeti.CategoryTheory.Enriched.Linear
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic

/-!
# Graded local operations of a bicategory

The local gradings are native `TauCeti.HomGrading`s over the degree-zero base ring `k`.
The graded coefficient algebra `A` acts on the entire modules of 2-morphisms. Vertical
and horizontal composition are balanced over `A`, without a sign. Horizontal composition
uses the order earlier tensor later; the order in Goertz–Marino–Wedrich (4.7) is obtained
by the unsigned symmetry of `GradedModuleCat`.

The weak comparisons use the actual bicategory associator and unitors. For foam evaluation,
the degree-preserving hypotheses refer to the corrected boundary grading of §4.5,
Example 4.30, after assuming graded labeling, evaluation and graded property (A).
The uncorrected cobordism degree does not in general satisfy these hypotheses.

## References

* Goertz, Marino, Wedrich, *Monoidal 2-categories from foam evaluation*,
  arXiv:2602.11120v1, §§4.3–4.5, pp. 40–46.
* Kelly, *Basic Concepts of Enriched Category Theory*, TAC Reprints 10 (2005),
  §1.4, p. 12, (1.17)–(1.18).
-/

@[expose] public section

noncomputable section

universe uk w v u

namespace TauCeti.Bicategory

open CategoryTheory Bicategory MonoidalCategory
open scoped TensorProduct

variable {k : Type uk} {A : Type w} [CommRing k] [CommRing A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  (B : Type u) [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [∀ a b : B, Linear A (a ⟶ b)]
  [∀ (a b : B) (f g : a ⟶ b), IsScalarTower k A (f ⟶ g)]

/-- Native local gradings with a graded coefficient action and balanced horizontal composition.
Whisker linearity is derived by inserting an identity into horizontal composition. -/
structure Graded where
  /-- The native grading of each local category. -/
  localGrading : ∀ a b : B, TauCeti.HomGrading k (a ⟶ b)
  /-- Homogeneous coefficients add their degree to that of a 2-morphism. -/
  gradedSMul : ∀ {a b : B} (f g : a ⟶ b),
    SetLike.GradedSMul 𝒜 ((localGrading a b).hom f g).piece
  /-- Horizontal composition adds degrees. -/
  hcomp_mem : ∀ {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {p q : ℤ}
    {η : f ⟶ f'} {θ : g ⟶ g'},
    η ∈ ((localGrading a b).hom f f').piece p →
    θ ∈ ((localGrading b c).hom g g').piece q →
    η ▷ g ≫ f' ◁ θ ∈ ((localGrading a c).hom (f ≫ g) (f' ≫ g')).piece (p + q)
  /-- Coefficients in the earlier factor act on the horizontal composite. -/
  smul_hcomp : ∀ {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (r : A) (η : f ⟶ f') (θ : g ⟶ g'),
    (r • η) ▷ g ≫ f' ◁ θ = r • (η ▷ g ≫ f' ◁ θ)
  /-- Coefficients in the later factor act on the horizontal composite. -/
  hcomp_smul : ∀ {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (r : A) (η : f ⟶ f') (θ : g ⟶ g'),
    η ▷ g ≫ f' ◁ (r • θ) = r • (η ▷ g ≫ f' ◁ θ)

namespace Graded

variable {𝒜 B} (G : Graded 𝒜 B)

/-- The full graded module of 2-morphisms, including all nonzero degrees. -/
abbrev hom {a b : B} (f g : a ⟶ b) : GradedModuleCat.{w} 𝒜 where
  carrier := f ⟶ g
  grading := (G.localGrading a b).hom f g
  gradedSMul := G.gradedSMul f g

variable {a b c d : B}

omit [GradedAlgebra 𝒜] [∀ (a b : B) (f g : a ⟶ b), IsScalarTower k A (f ⟶ g)] in
include G in
/-- Left whiskering is coefficient-linear by horizontal composition with an identity. -/
theorem whiskerLeft_smul (f : a ⟶ b) {g g' : b ⟶ c} (r : A) (θ : g ⟶ g') :
    f ◁ (r • θ) = r • (f ◁ θ) := by
  simpa only [Bicategory.id_whiskerRight, Category.id_comp] using G.hcomp_smul r (𝟙 f) θ

omit [GradedAlgebra 𝒜] [∀ (a b : B) (f g : a ⟶ b), IsScalarTower k A (f ⟶ g)] in
include G in
/-- Right whiskering is coefficient-linear by horizontal composition with an identity. -/
theorem smul_whiskerRight {f f' : a ⟶ b} (r : A) (η : f ⟶ f') (g : b ⟶ c) :
    (r • η) ▷ g = r • (η ▷ g) := by
  simpa only [Bicategory.whiskerLeft_id, Category.comp_id] using G.smul_hcomp r η (𝟙 g)

variable [LocallyPreadditive B]

omit [GradedAlgebra 𝒜] [∀ (a b : B) (f g : a ⟶ b), IsScalarTower k A (f ⟶ g)] in
include G in
/-- The locally linear structure follows from the balanced horizontal operation. -/
theorem locallyLinear : LocallyLinear A B :=
  { whiskerLeft_smul := G.whiskerLeft_smul
    smul_whiskerRight := G.smul_whiskerRight }

/-- The enriched unit sends each coefficient to its multiple of the identity 2-morphism. -/
def unit {a b : B} (f : a ⟶ b) : 𝟙_ (GradedModuleCat.{w} 𝒜) ⟶ G.hom f f :=
  GradedModuleCat.ofHom (LinearMap.toSpanSingleton A _ (𝟙 f)) (by
    rw [LinearMap.isHomogeneous_def]
    intro p r hr
    rw [GradedModuleCat.tensorUnit_grading, GradedModuleCat.regular_grading_piece] at hr
    change r • 𝟙 f ∈ ((G.localGrading a b).hom f f).piece (p + 0)
    exact (G.gradedSMul f f).smul_mem hr ((G.localGrading a b).id_mem f))

/-- Vertical composition on full Hom objects, balanced over the graded coefficient algebra. -/
def vertical (f g h : a ⟶ b) : G.hom f g ⊗ G.hom g h ⟶ G.hom f h :=
  GradedModuleCat.tensorLift (Linear.comp (S := A) f g h)
    (fun hη hθ ↦ by
      rw [Linear.comp_apply]
      exact (G.localGrading a b).comp_mem hη hθ)

/-- Horizontal composition on full Hom objects in earlier-tensor-later order. -/
def horizontal {f f' : a ⟶ b} {g g' : b ⟶ c} :
    G.hom f f' ⊗ G.hom g g' ⟶ G.hom (f ≫ g) (f' ≫ g') := by
  letI := G.locallyLinear
  exact GradedModuleCat.tensorLift (LocallyLinear.hcomp A) (fun hη hθ ↦ by
    rw [LocallyLinear.hcomp_apply_apply]
    exact G.hcomp_mem hη hθ)

omit [LocallyPreadditive B] in
/-- The unit formula holds for every coefficient, not only the scalar one. -/
@[simp] theorem unit_apply (f : a ⟶ b) (r : A) : (G.unit f).hom r = r • 𝟙 f := rfl

omit [LocallyPreadditive B] in
/-- Vertical composition evaluates as the native local composition on arbitrary pure tensors. -/
@[simp] theorem vertical_tmul {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (G.vertical f g h).hom (η ⊗ₜ[A] θ) = η ≫ θ := by
  rw [vertical, GradedModuleCat.tensorLift_tmul, Linear.comp_apply, Linear.leftComp_apply]

/-- Horizontal composition evaluates as the native whisker word on arbitrary pure tensors. -/
@[simp] theorem horizontal_tmul {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    G.horizontal.hom (η ⊗ₜ[A] θ) = η ▷ g ≫ f' ◁ θ := by
  let := G.locallyLinear
  unfold horizontal
  rw [GradedModuleCat.tensorLift_tmul, LocallyLinear.hcomp_apply_apply]

/-- Enrich each local category in full graded coefficient modules. -/
@[instance_reducible] def localEnrichment (a b : B) :
    EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) where
  Hom := G.hom
  id := G.unit
  comp := G.vertical
  id_comp f g := by
    apply GradedModuleCat.hom_ext
    ext η
    change (G.vertical f f g).hom (((1 : A) • 𝟙 f) ⊗ₜ[A] η) = η
    rw [one_smul, vertical_tmul, Category.id_comp]
  comp_id f g := by
    apply GradedModuleCat.hom_ext
    ext η
    change (G.vertical f g g).hom (η ⊗ₜ[A] ((1 : A) • 𝟙 g)) = η
    rw [one_smul, vertical_tmul, Category.comp_id]
  assoc e f g h := by
    apply GradedModuleCat.hom_ext
    refine TensorProduct.ext <| LinearMap.ext fun η ↦
      TensorProduct.ext <| LinearMap.ext₂ fun θ ζ ↦ ?_
    change (G.vertical e g h).hom ((G.vertical e f g).hom (η ⊗ₜ[A] θ) ⊗ₜ[A] ζ) =
      (G.vertical e f h).hom (η ⊗ₜ[A] (G.vertical f g h).hom (θ ⊗ₜ[A] ζ))
    rw [vertical_tmul G (η : e ⟶ f) (θ : f ⟶ g),
      vertical_tmul G (θ : f ⟶ g) (ζ : g ⟶ h), vertical_tmul G _ (ζ : g ⟶ h),
      vertical_tmul G (η : e ⟶ f) _, Category.assoc]

/-- Horizontal composition preserves the enriched identity and middle-four composition laws. -/
def horizontalFunctor (a b c : B) :
    letI : ∀ a b : B, EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) := G.localEnrichment
    EnrichedFunctor (GradedModuleCat.{w} 𝒜) ((a ⟶ b) × (b ⟶ c)) (a ⟶ c) := by
  letI : ∀ a b : B, EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) := G.localEnrichment
  exact {
    obj X := X.1 ≫ X.2
    map _ _ := G.horizontal
    map_id X := by
      rw [TauCeti.eId_tensor_eq]
      apply GradedModuleCat.hom_ext
      apply LinearMap.ext_ring
      change G.horizontal.hom (((1 : A) • 𝟙 X.1) ⊗ₜ[A] ((1 : A) • 𝟙 X.2)) =
        (1 : A) • 𝟙 (X.1 ≫ X.2)
      rw [one_smul, one_smul, one_smul, horizontal_tmul G (𝟙 X.1) (𝟙 X.2),
        Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp]
    map_comp X Y Z := by
      rw [TauCeti.eComp_tensor_eq]
      apply GradedModuleCat.hom_ext
      refine TensorProduct.ext <| TensorProduct.ext <| LinearMap.ext₂ fun η θ ↦
        TensorProduct.ext <| LinearMap.ext₂ fun η' θ' ↦ ?_
      change X.1 ⟶ Y.1 at η
      change X.2 ⟶ Y.2 at θ
      change Y.1 ⟶ Z.1 at η'
      change Y.2 ⟶ Z.2 at θ'
      change G.horizontal.hom
        ((G.vertical X.1 Y.1 Z.1).hom (η ⊗ₜ[A] η') ⊗ₜ[A]
          (G.vertical X.2 Y.2 Z.2).hom (θ ⊗ₜ[A] θ')) =
        (G.vertical (X.1 ≫ X.2) (Y.1 ≫ Y.2) (Z.1 ≫ Z.2)).hom
          (G.horizontal.hom (η ⊗ₜ[A] θ) ⊗ₜ[A] G.horizontal.hom (η' ⊗ₜ[A] θ'))
      rw [vertical_tmul G η η', vertical_tmul G θ θ',
        horizontal_tmul G (η ≫ η') (θ ≫ θ'), horizontal_tmul G η θ,
        horizontal_tmul G η' θ', vertical_tmul G _ _]
      simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
      rw [Bicategory.whisker_exchange_assoc] }

/-- Precomposition by a degree-zero native 2-morphism on the full graded Hom module. -/
def pre {f g h : a ⟶ b} (η : f ⟶ g) (hη : η ∈ (G.hom f g).grading.piece 0) :
    G.hom g h ⟶ G.hom f h :=
  GradedModuleCat.ofHom (Linear.leftComp A h η) (by
    rw [LinearMap.isHomogeneous_def]
    intro p θ hθ
    change η ≫ θ ∈ (G.hom f h).grading.piece (p + 0)
    simpa only [zero_add, add_zero] using (G.localGrading a b).comp_mem hη hθ)

/-- Postcomposition by a degree-zero native 2-morphism on the full graded Hom module. -/
def post {f g h : a ⟶ b} (θ : g ⟶ h) (hθ : θ ∈ (G.hom g h).grading.piece 0) :
    G.hom f g ⟶ G.hom f h :=
  GradedModuleCat.ofHom (Linear.rightComp A f θ)
    (by
      rw [LinearMap.isHomogeneous_def]
      intro p η hη
      exact (G.localGrading a b).comp_mem hη hθ)

/-- Degree-zero coherence for a weak bicategory. No strictness is imposed. -/
structure Coherent where
  /-- The forward associator has degree zero. -/
  associator_mem : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    (α_ f g h).hom ∈ (G.hom ((f ≫ g) ≫ h) (f ≫ (g ≫ h))).grading.piece 0
  /-- The forward left unitor has degree zero. -/
  leftUnitor_mem : ∀ {a b : B} (f : a ⟶ b),
    (Bicategory.leftUnitor f).hom ∈ (G.hom (𝟙 a ≫ f) f).grading.piece 0
  /-- The forward right unitor has degree zero. -/
  rightUnitor_mem : ∀ {a b : B} (f : a ⟶ b),
    (Bicategory.rightUnitor f).hom ∈ (G.hom (f ≫ 𝟙 b) f).grading.piece 0

namespace Coherent

variable {G} (C : G.Coherent)

omit [LocallyPreadditive B] [GradedAlgebra 𝒜] in
include C in
/-- The inverse associator degree follows from the native grading of isomorphisms. -/
theorem associator_inv_mem (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv ∈ (G.hom (f ≫ (g ≫ h)) ((f ≫ g) ≫ h)).grading.piece 0 := by
  apply (G.localGrading a d).inv_mem_of_hom_mem
  simpa only [neg_zero] using C.associator_mem f g h

omit [LocallyPreadditive B] [GradedAlgebra 𝒜] in
include C in
/-- The inverse left unitor degree is derived, rather than an additional hypothesis. -/
theorem leftUnitor_inv_mem (f : a ⟶ b) :
    (Bicategory.leftUnitor f).inv ∈ (G.hom f (𝟙 a ≫ f)).grading.piece 0 := by
  apply (G.localGrading a b).inv_mem_of_hom_mem
  simpa only [neg_zero] using C.leftUnitor_mem f

omit [LocallyPreadditive B] [GradedAlgebra 𝒜] in
include C in
/-- The inverse right unitor degree is derived, rather than an additional hypothesis. -/
theorem rightUnitor_inv_mem (f : a ⟶ b) :
    (Bicategory.rightUnitor f).inv ∈ (G.hom f (f ≫ 𝟙 b)).grading.piece 0 := by
  apply (G.localGrading a b).inv_mem_of_hom_mem
  simpa only [neg_zero] using C.rightUnitor_mem f

end Coherent

variable {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}

/-- Iterated horizontal composition with the output bracketed on the left. -/
def reassociateLeft :
    (G.hom f f' ⊗ G.hom g g') ⊗ G.hom h h' ⟶
      G.hom ((f ≫ g) ≫ h) ((f' ≫ g') ≫ h') :=
  (G.horizontal ⊗ₘ 𝟙 (G.hom h h')) ≫ G.horizontal

/-- Iterated horizontal composition, including the reassociation of its full input tensor. -/
def reassociateRight :
    (G.hom f f' ⊗ G.hom g g') ⊗ G.hom h h' ⟶
      G.hom (f ≫ (g ≫ h)) (f' ≫ (g' ≫ h')) :=
  (α_ (G.hom f f') (G.hom g g') (G.hom h h')).hom ≫
    (𝟙 (G.hom f f') ⊗ₘ G.horizontal) ≫ G.horizontal

/-- The weak forward associator comparison on the entire tensor of three Hom objects. -/
theorem associator (C : G.Coherent) :
    G.reassociateLeft ≫ G.post (α_ f' g' h').hom (C.associator_mem f' g' h') =
      G.reassociateRight ≫ G.pre (α_ f g h).hom (C.associator_mem f g h) := by
  apply GradedModuleCat.hom_ext
  refine TensorProduct.ext <| TensorProduct.ext <| LinearMap.ext₂ fun η θ ↦
    LinearMap.ext fun κ ↦ ?_
  change G.horizontal.hom (G.horizontal.hom (η ⊗ₜ[A] θ) ⊗ₜ[A] κ) ≫
      (α_ f' g' h').hom =
    (α_ f g h).hom ≫ G.horizontal.hom (η ⊗ₜ[A] G.horizontal.hom (θ ⊗ₜ[A] κ))
  rw [horizontal_tmul G (η : f ⟶ f') (θ : g ⟶ g'),
    horizontal_tmul G (θ : g ⟶ g') (κ : h ⟶ h'),
    horizontal_tmul G (η ▷ g ≫ f' ◁ θ) (κ : h ⟶ h'),
    horizontal_tmul G (η : f ⟶ f') (θ ▷ h ≫ g' ◁ κ)]
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [Bicategory.associator_naturality_right, Bicategory.associator_naturality_middle_assoc,
    Bicategory.associator_naturality_left_assoc]

/-- The weak inverse associator comparison uses the derived inverse degrees. -/
theorem associator_inv (C : G.Coherent) :
    G.reassociateRight ≫ G.post (α_ f' g' h').inv (C.associator_inv_mem f' g' h') =
      G.reassociateLeft ≫ G.pre (α_ f g h).inv (C.associator_inv_mem f g h) := by
  apply GradedModuleCat.hom_ext
  refine TensorProduct.ext <| TensorProduct.ext <| LinearMap.ext₂ fun η θ ↦
    LinearMap.ext fun κ ↦ ?_
  change G.horizontal.hom (η ⊗ₜ[A] G.horizontal.hom (θ ⊗ₜ[A] κ)) ≫
      (α_ f' g' h').inv =
    (α_ f g h).inv ≫ G.horizontal.hom (G.horizontal.hom (η ⊗ₜ[A] θ) ⊗ₜ[A] κ)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  have eq := congrArg
    (fun m ↦ m.hom ((η ⊗ₜ[A] θ) ⊗ₜ[A] κ)) (G.associator C (f := f) (g := g) (h := h)
      (f' := f') (g' := g') (h' := h'))
  exact eq.symm

/-- Insert the regular unit on the left, retaining arbitrary coefficients in its tensor factor. -/
theorem leftUnitor (C : G.Coherent) :
    (G.unit (𝟙 a) ⊗ₘ 𝟙 (G.hom f f')) ≫ G.horizontal ≫
        G.post (Bicategory.leftUnitor f').hom (C.leftUnitor_mem f') =
      (λ_ (G.hom f f')).hom ≫
        G.pre (Bicategory.leftUnitor f).hom (C.leftUnitor_mem f) := by
  apply GradedModuleCat.tensor_ext
  intro r η
  change G.horizontal.hom ((r • 𝟙 (𝟙 a)) ⊗ₜ[A] η) ≫
      (Bicategory.leftUnitor f').hom = (Bicategory.leftUnitor f).hom ≫ (r • η)
  let := G.locallyLinear
  rw [horizontal_tmul]
  simpa only [LocallyLinear.smul_whiskerRight, Bicategory.id_whiskerRight, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul] using
      congrArg (fun x : (𝟙 a ≫ f) ⟶ f' ↦ r • x) (Bicategory.leftUnitor_naturality η)

/-- Insert the regular unit on the right, retaining arbitrary coefficients in its tensor factor. -/
theorem rightUnitor (C : G.Coherent) :
    (𝟙 (G.hom f f') ⊗ₘ G.unit (𝟙 b)) ≫ G.horizontal ≫
        G.post (Bicategory.rightUnitor f').hom (C.rightUnitor_mem f') =
      (ρ_ (G.hom f f')).hom ≫
        G.pre (Bicategory.rightUnitor f).hom (C.rightUnitor_mem f) := by
  apply GradedModuleCat.tensor_ext
  intro η r
  change G.horizontal.hom (η ⊗ₜ[A] (r • 𝟙 (𝟙 b))) ≫
      (Bicategory.rightUnitor f').hom = (Bicategory.rightUnitor f).hom ≫ (r • η)
  let := G.locallyLinear
  rw [horizontal_tmul]
  simpa only [LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id, Linear.comp_smul,
    Category.comp_id, Linear.smul_comp] using
      congrArg (fun x : (f ≫ 𝟙 b) ⟶ f' ↦ r • x) (Bicategory.rightUnitor_naturality η)

/-- The inverse left-unit comparison on the full Hom object. -/
theorem leftUnitor_inv (C : G.Coherent) :
    (λ_ (G.hom f f')).hom ≫
        G.post (Bicategory.leftUnitor f').inv (C.leftUnitor_inv_mem f') =
      (G.unit (𝟙 a) ⊗ₘ 𝟙 (G.hom f f')) ≫ G.horizontal ≫
        G.pre (Bicategory.leftUnitor f).inv (C.leftUnitor_inv_mem f) := by
  apply GradedModuleCat.tensor_ext
  intro r η
  change (r • η) ≫ (Bicategory.leftUnitor f').inv =
    (Bicategory.leftUnitor f).inv ≫ G.horizontal.hom ((r • 𝟙 (𝟙 a)) ⊗ₜ[A] η)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (congrArg (fun m ↦ m.hom (r ⊗ₜ[A] η))
    (G.leftUnitor C (f := f) (f' := f'))).symm

/-- The inverse right-unit comparison on the full Hom object. -/
theorem rightUnitor_inv (C : G.Coherent) :
    (ρ_ (G.hom f f')).hom ≫
        G.post (Bicategory.rightUnitor f').inv (C.rightUnitor_inv_mem f') =
      (𝟙 (G.hom f f') ⊗ₘ G.unit (𝟙 b)) ≫ G.horizontal ≫
        G.pre (Bicategory.rightUnitor f).inv (C.rightUnitor_inv_mem f) := by
  apply GradedModuleCat.tensor_ext
  intro η r
  change (r • η) ≫ (Bicategory.rightUnitor f').inv =
    (Bicategory.rightUnitor f).inv ≫ G.horizontal.hom (η ⊗ₜ[A] (r • 𝟙 (𝟙 b)))
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (congrArg (fun m ↦ m.hom (η ⊗ₜ[A] r))
    (G.rightUnitor C (f := f) (f' := f'))).symm

/-- Unit points in this local enrichment are evaluated at the coefficient one. -/
def unitPoint (f g : a ⟶ b) :
    (𝟙_ (GradedModuleCat.{w} 𝒜) ⟶ G.hom f g) ≃ (G.hom f g).grading.piece 0 where
  toFun p := ⟨p.hom 1, GradedModuleCat.map_mem p (by
    rw [GradedModuleCat.tensorUnit_grading, GradedModuleCat.regular_grading_piece]
    exact SetLike.one_mem_graded 𝒜)⟩
  invFun η := GradedModuleCat.ofHom (LinearMap.toSpanSingleton A _ η.val) (by
    rw [LinearMap.isHomogeneous_def]
    intro p r hr
    rw [GradedModuleCat.tensorUnit_grading, GradedModuleCat.regular_grading_piece] at hr
    change r • η.val ∈ (G.hom f g).grading.piece (p + 0)
    exact (G.gradedSMul f g).smul_mem hr η.property)
  left_inv p := by
    apply GradedModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact one_smul A (p.hom 1)
  right_inv η := by
    apply Subtype.ext
    exact one_smul A η.val

omit [LocallyPreadditive B] in
/-- Forgetting the grading retains the concrete unit formula on every coefficient. -/
theorem forget_unit (f : a ⟶ b) (r : A) :
    ((GradedModuleCat.toModuleCat (𝒜 := 𝒜)).map (G.unit f)).hom r = r • 𝟙 f := by
  change (G.unit f).hom r = r • 𝟙 f
  exact G.unit_apply f r

omit [LocallyPreadditive B] in
/-- Forgetting the grading retains native vertical composition on arbitrary pure tensors. -/
theorem forget_vertical {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    ((GradedModuleCat.toModuleCat (𝒜 := 𝒜)).map (G.vertical f g h)).hom
      (η ⊗ₜ[A] θ) = η ≫ θ := by
  change (G.vertical f g h).hom (η ⊗ₜ[A] θ) = η ≫ θ
  exact G.vertical_tmul η θ

/-- Forgetting the grading retains native horizontal composition on arbitrary pure tensors. -/
theorem forget_horizontal {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    ((GradedModuleCat.toModuleCat (𝒜 := 𝒜)).map G.horizontal).hom
      (η ⊗ₜ[A] θ) = η ▷ g ≫ f' ◁ θ := by
  change G.horizontal.hom (η ⊗ₜ[A] θ) = η ▷ g ≫ f' ◁ θ
  exact G.horizontal_tmul η θ

omit [GradedAlgebra 𝒜] [LocallyPreadditive B] in
/-- Left whiskering preserves every homogeneous piece by insertion of an identity. -/
theorem whiskerLeft_mem (f : a ⟶ b) {g g' : b ⟶ c} {θ : g ⟶ g'} {p : ℤ}
    (hθ : θ ∈ (G.hom g g').grading.piece p) :
    f ◁ θ ∈ (G.hom (f ≫ g) (f ≫ g')).grading.piece p := by
  simpa only [zero_add, Bicategory.id_whiskerRight, Category.id_comp] using
    G.hcomp_mem ((G.localGrading a b).id_mem f) hθ

omit [GradedAlgebra 𝒜] [LocallyPreadditive B] in
/-- Right whiskering preserves every homogeneous piece by insertion of an identity. -/
theorem whiskerRight_mem {f f' : a ⟶ b} (g : b ⟶ c) {η : f ⟶ f'} {p : ℤ}
    (hη : η ∈ (G.hom f f').grading.piece p) :
    η ▷ g ∈ (G.hom (f ≫ g) (f' ≫ g)).grading.piece p := by
  simpa only [add_zero, Bicategory.whiskerLeft_id, Category.comp_id] using
    G.hcomp_mem hη ((G.localGrading b c).id_mem g)

/-- Left whiskering as a morphism of full graded Hom modules. -/
def whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} :
    G.hom g g' ⟶ G.hom (f ≫ g) (f ≫ g') := by
  let L : (g ⟶ g') →ₗ[A] (f ≫ g ⟶ f ≫ g') :=
    { toFun := (f ◁ ·)
      map_add' := LocallyPreadditive.whiskerLeft_add f
      map_smul' := G.whiskerLeft_smul f }
  exact GradedModuleCat.ofHom L (by
    rw [LinearMap.isHomogeneous_def]
    intro p θ hθ
    change f ◁ θ ∈ (G.hom (f ≫ g) (f ≫ g')).grading.piece (p + 0)
    simpa only [add_zero] using G.whiskerLeft_mem f hθ)

/-- Right whiskering as a morphism of full graded Hom modules. -/
def whiskerRight {f f' : a ⟶ b} (g : b ⟶ c) :
    G.hom f f' ⟶ G.hom (f ≫ g) (f' ≫ g) := by
  let L : (f ⟶ f') →ₗ[A] (f ≫ g ⟶ f' ≫ g) :=
    { toFun := (· ▷ g)
      map_add' := fun η θ ↦ LocallyPreadditive.add_whiskerRight η θ g
      map_smul' := fun r η ↦ G.smul_whiskerRight r η g }
  exact GradedModuleCat.ofHom L (by
    rw [LinearMap.isHomogeneous_def]
    intro p η hη
    change η ▷ g ∈ (G.hom (f ≫ g) (f' ≫ g)).grading.piece (p + 0)
    simpa only [add_zero] using G.whiskerRight_mem g hη)

/-- Identity insertion recovers left whiskering on the entire Hom object. -/
theorem horizontal_unit_left (f : a ⟶ b) {g g' : b ⟶ c} :
    (λ_ (G.hom g g')).inv ≫ (G.unit f ⊗ₘ 𝟙 (G.hom g g')) ≫ G.horizontal =
      G.whiskerLeft f := by
  apply GradedModuleCat.hom_ext
  ext θ
  change G.horizontal.hom (((1 : A) • 𝟙 f) ⊗ₜ[A] θ) = f ◁ θ
  rw [one_smul, horizontal_tmul G (𝟙 f) (θ : g ⟶ g'),
    Bicategory.id_whiskerRight, Category.id_comp]

/-- Identity insertion recovers right whiskering on the entire Hom object. -/
theorem horizontal_unit_right {f f' : a ⟶ b} (g : b ⟶ c) :
    (ρ_ (G.hom f f')).inv ≫ (𝟙 (G.hom f f') ⊗ₘ G.unit g) ≫ G.horizontal =
      G.whiskerRight g := by
  apply GradedModuleCat.hom_ext
  ext η
  change G.horizontal.hom (η ⊗ₜ[A] ((1 : A) • 𝟙 g)) = η ▷ g
  rw [one_smul, horizontal_tmul G (η : f ⟶ f') (𝟙 g),
    Bicategory.whiskerLeft_id, Category.comp_id]

section Tensoring

open TauCeti.SemistrictMonoidal

variable [SemistrictMonoidal B]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Linear A]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Linear A]

/-- Fixed-object tensoring preserves degree; the native forward crossing has degree zero. -/
structure TensorGrading where
  /-- Left tensoring preserves every homogeneous piece. -/
  left_mem : ∀ (s : B) {a b : B} {f g : a ⟶ b} {η : f ⟶ g} {p : ℤ},
    η ∈ (G.hom f g).grading.piece p →
      tensorLeftMap₂ s η ∈ (G.hom (tensorLeftMap s f) (tensorLeftMap s g)).grading.piece p
  /-- Right tensoring preserves every homogeneous piece. -/
  right_mem : ∀ (s : B) {a b : B} {f g : a ⟶ b} {η : f ⟶ g} {p : ℤ},
    η ∈ (G.hom f g).grading.piece p →
      tensorRightMap₂ η s ∈ (G.hom (tensorRightMap f s) (tensorRightMap g s)).grading.piece p
  /-- The native forward tensorator is homogeneous of degree zero. -/
  tensorator_mem : ∀ {a b c d : B} (f : a ⟶ b) (g : c ⟶ d),
    (tensorator f g).hom ∈ (G.hom
      (tensorLeftMap a g ≫ tensorRightMap f d)
      (tensorRightMap f c ≫ tensorLeftMap b g)).grading.piece 0

variable (T : G.TensorGrading)

omit [GradedAlgebra 𝒜] [LocallyPreadditive B]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Linear A]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Linear A] in
include T in
/-- The inverse crossing degree follows from the native local grading of isomorphisms. -/
theorem tensorator_inv_mem (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).inv ∈ (G.hom
      (tensorRightMap f c ≫ tensorLeftMap b g)
      (tensorLeftMap a g ≫ tensorRightMap f d)).grading.piece 0 := by
  apply (G.localGrading (a ⊠ c) (b ⊠ d)).inv_mem_of_hom_mem
  simpa only [neg_zero] using T.tensorator_mem f g

/-- Fixed left tensoring on full graded Hom modules. -/
def leftMap (s : B) {f f' : a ⟶ b} :
    G.hom f f' ⟶ G.hom (tensorLeftMap s f) (tensorLeftMap s f') :=
  let F := (tensorLeft s).mapFunctor a b
  let L : (f ⟶ f') →ₗ[A] (tensorLeftMap s f ⟶ tensorLeftMap s f') :=
    { toFun := tensorLeftMap₂ s
      map_add' := fun η θ ↦ F.map_add (f := η) (g := θ)
      map_smul' := fun r η ↦ F.map_smul r η }
  GradedModuleCat.ofHom L (by
    rw [LinearMap.isHomogeneous_def]
    intro p η hη
    change tensorLeftMap₂ s η ∈
      (G.hom (tensorLeftMap s f) (tensorLeftMap s f')).grading.piece (p + 0)
    rw [add_zero]
    exact T.left_mem s hη)

/-- Fixed right tensoring on full graded Hom modules. -/
def rightMap (s : B) {f f' : a ⟶ b} :
    G.hom f f' ⟶ G.hom (tensorRightMap f s) (tensorRightMap f' s) :=
  let F := (tensorRight s).mapFunctor a b
  let L : (f ⟶ f') →ₗ[A] (tensorRightMap f s ⟶ tensorRightMap f' s) :=
    { toFun := fun η ↦ tensorRightMap₂ η s
      map_add' := fun η θ ↦ F.map_add (f := η) (g := θ)
      map_smul' := fun r η ↦ F.map_smul r η }
  GradedModuleCat.ofHom L (by
    rw [LinearMap.isHomogeneous_def]
    intro p η hη
    change tensorRightMap₂ η s ∈
      (G.hom (tensorRightMap f s) (tensorRightMap f' s)).grading.piece (p + 0)
    rw [add_zero]
    exact T.right_mem s hη)

/-- The first ordered Gray tensoring, using the unsigned swap of its input factors. -/
def forward {f f' : a ⟶ b} {g g' : c ⟶ d} :
    G.hom f f' ⊗ G.hom g g' ⟶
      G.hom (tensorLeftMap a g ≫ tensorRightMap f d)
        (tensorLeftMap a g' ≫ tensorRightMap f' d) :=
  (β_ _ _).hom ≫ (G.leftMap T a ⊗ₘ G.rightMap T d) ≫ G.horizontal

/-- The reverse ordered Gray tensoring retains the input factor order. -/
def reverse {f f' : a ⟶ b} {g g' : c ⟶ d} :
    G.hom f f' ⊗ G.hom g g' ⟶
      G.hom (tensorRightMap f c ≫ tensorLeftMap b g)
        (tensorRightMap f' c ≫ tensorLeftMap b g') :=
  (G.rightMap T c ⊗ₘ G.leftMap T b) ≫ G.horizontal

/-- The first graded tensoring agrees with the native ordinary tensor hom-functor. -/
theorem forward_tmul {f f' : a ⟶ b} {g g' : c ⟶ d}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (G.forward T).hom (η ⊗ₜ[A] θ) =
      tensorLeftMap₂ a θ ▷ tensorRightMap f d ≫
        tensorLeftMap a g' ◁ tensorRightMap₂ η d := by
  change G.horizontal.hom (tensorLeftMap₂ a θ ⊗ₜ[A] tensorRightMap₂ η d) = _
  exact G.horizontal_tmul (tensorLeftMap₂ a θ) (tensorRightMap₂ η d)

/-- The reverse graded tensoring agrees with the native reverse tensor hom-functor. -/
theorem reverse_tmul {f f' : a ⟶ b} {g g' : c ⟶ d}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (G.reverse T).hom (η ⊗ₜ[A] θ) =
      tensorRightMap₂ η c ▷ tensorLeftMap b g ≫
        tensorRightMap f' c ◁ tensorLeftMap₂ b θ := by
  change G.horizontal.hom (tensorRightMap₂ η c ⊗ₜ[A] tensorLeftMap₂ b θ) = _
  exact G.horizontal_tmul (tensorRightMap₂ η c) (tensorLeftMap₂ b θ)

/-- The forward sliding square is an equality on the whole tensor of graded Hom modules. -/
theorem tensorator_hom_square {f f' : a ⟶ b} {g g' : c ⟶ d} :
    G.forward T ≫ G.post (tensorator f' g').hom (T.tensorator_mem f' g') =
      G.reverse T ≫ G.pre (tensorator f g).hom (T.tensorator_mem f g) := by
  apply GradedModuleCat.tensor_ext
  intro η θ
  change (G.forward T).hom (η ⊗ₜ[A] θ) ≫ (tensorator f' g').hom =
    (tensorator f g).hom ≫ (G.reverse T).hom (η ⊗ₜ[A] θ)
  rw [forward_tmul G T (η : f ⟶ f') (θ : g ⟶ g'),
    reverse_tmul G T (η : f ⟶ f') (θ : g ⟶ g')]
  rw [Category.assoc, tensorator_hom_naturality_left, ← Category.assoc,
    tensorator_hom_naturality_right, Category.assoc, Bicategory.whisker_exchange]

/-- The inverse sliding square uses the derived inverse crossing degrees. -/
theorem tensorator_inv_square {f f' : a ⟶ b} {g g' : c ⟶ d} :
    G.reverse T ≫ G.post (tensorator f' g').inv (G.tensorator_inv_mem T f' g') =
      G.forward T ≫ G.pre (tensorator f g).inv (G.tensorator_inv_mem T f g) := by
  apply GradedModuleCat.tensor_ext
  intro η θ
  change (G.reverse T).hom (η ⊗ₜ[A] θ) ≫ (tensorator f' g').inv =
    (tensorator f g).inv ≫ (G.forward T).hom (η ⊗ₜ[A] θ)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (congrArg (fun m ↦ m.hom (η ⊗ₜ[A] θ))
    (G.tensorator_hom_square T (f := f) (f' := f') (g := g) (g' := g'))).symm

/-- The forward ordered tensoring is an enriched functor on full graded Hom modules. -/
def forwardFunctor (a b c d : B) :
    letI : ∀ a b : B, EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) := G.localEnrichment
    EnrichedFunctor (GradedModuleCat.{w} 𝒜) ((a ⟶ b) × (c ⟶ d))
      (a ⊠ c ⟶ b ⊠ d) := by
  letI : ∀ a b : B, EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) := G.localEnrichment
  exact {
    obj X := tensorLeftMap a X.2 ≫ tensorRightMap X.1 d
    map _ _ := G.forward T
    map_id X := by
      rw [TauCeti.eId_tensor_eq]
      apply GradedModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (G.forward T).hom (((1 : A) • 𝟙 X.1) ⊗ₜ[A] ((1 : A) • 𝟙 X.2)) =
        (1 : A) • 𝟙 (tensorLeftMap a X.2 ≫ tensorRightMap X.1 d)
      rw [one_smul, one_smul, one_smul, forward_tmul G T (𝟙 X.1) (𝟙 X.2),
        tensorLeftMap₂_id, tensorRightMap₂_id, Bicategory.id_whiskerRight,
        Bicategory.whiskerLeft_id, Category.id_comp]
    map_comp X Y Z := by
      rw [TauCeti.eComp_tensor_eq]
      apply GradedModuleCat.hom_ext
      refine TensorProduct.ext <| TensorProduct.ext <| LinearMap.ext₂ fun η θ ↦
        TensorProduct.ext <| LinearMap.ext₂ fun η' θ' ↦ ?_
      change X.1 ⟶ Y.1 at η
      change X.2 ⟶ Y.2 at θ
      change Y.1 ⟶ Z.1 at η'
      change Y.2 ⟶ Z.2 at θ'
      change (G.forward T).hom
        ((G.vertical X.1 Y.1 Z.1).hom (η ⊗ₜ[A] η') ⊗ₜ[A]
          (G.vertical X.2 Y.2 Z.2).hom (θ ⊗ₜ[A] θ')) =
        (G.vertical _ _ _).hom
          ((G.forward T).hom (η ⊗ₜ[A] θ) ⊗ₜ[A] (G.forward T).hom (η' ⊗ₜ[A] θ'))
      rw [vertical_tmul G η η', vertical_tmul G θ θ',
        forward_tmul G T (η ≫ η') (θ ≫ θ'), forward_tmul G T η θ,
        forward_tmul G T η' θ', vertical_tmul G _ _]
      simp only [tensorLeftMap₂_comp, tensorRightMap₂_comp, Bicategory.comp_whiskerRight,
        Bicategory.whiskerLeft_comp, Category.assoc]
      rw [Bicategory.whisker_exchange_assoc] }

/-- The reverse ordered tensoring is an enriched functor on full graded Hom modules. -/
def reverseFunctor (a b c d : B) :
    letI : ∀ a b : B, EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) := G.localEnrichment
    EnrichedFunctor (GradedModuleCat.{w} 𝒜) ((a ⟶ b) × (c ⟶ d))
      (a ⊠ c ⟶ b ⊠ d) := by
  letI : ∀ a b : B, EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) := G.localEnrichment
  exact {
    obj X := tensorRightMap X.1 c ≫ tensorLeftMap b X.2
    map _ _ := G.reverse T
    map_id X := by
      rw [TauCeti.eId_tensor_eq]
      apply GradedModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (G.reverse T).hom (((1 : A) • 𝟙 X.1) ⊗ₜ[A] ((1 : A) • 𝟙 X.2)) =
        (1 : A) • 𝟙 (tensorRightMap X.1 c ≫ tensorLeftMap b X.2)
      rw [one_smul, one_smul, one_smul, reverse_tmul G T (𝟙 X.1) (𝟙 X.2),
        tensorRightMap₂_id, tensorLeftMap₂_id, Bicategory.id_whiskerRight,
        Bicategory.whiskerLeft_id, Category.id_comp]
    map_comp X Y Z := by
      rw [TauCeti.eComp_tensor_eq]
      apply GradedModuleCat.hom_ext
      refine TensorProduct.ext <| TensorProduct.ext <| LinearMap.ext₂ fun η θ ↦
        TensorProduct.ext <| LinearMap.ext₂ fun η' θ' ↦ ?_
      change X.1 ⟶ Y.1 at η
      change X.2 ⟶ Y.2 at θ
      change Y.1 ⟶ Z.1 at η'
      change Y.2 ⟶ Z.2 at θ'
      change (G.reverse T).hom
        ((G.vertical X.1 Y.1 Z.1).hom (η ⊗ₜ[A] η') ⊗ₜ[A]
          (G.vertical X.2 Y.2 Z.2).hom (θ ⊗ₜ[A] θ')) =
        (G.vertical _ _ _).hom
          ((G.reverse T).hom (η ⊗ₜ[A] θ) ⊗ₜ[A] (G.reverse T).hom (η' ⊗ₜ[A] θ'))
      rw [vertical_tmul G η η', vertical_tmul G θ θ',
        reverse_tmul G T (η ≫ η') (θ ≫ θ'), reverse_tmul G T η θ,
        reverse_tmul G T η' θ', vertical_tmul G _ _]
      simp only [tensorRightMap₂_comp, tensorLeftMap₂_comp, Bicategory.comp_whiskerRight,
        Bicategory.whiskerLeft_comp, Category.assoc]
      rw [Bicategory.whisker_exchange_assoc] }
/-- The first ordered map recovers the landed ordinary functor, with its object transports. -/
theorem forward_tmul_native {f f' : a ⟶ b} {g g' : c ⟶ d}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (G.forward T).hom (η ⊗ₜ[A] θ) ≍
      (tensorHomFunctor a b c d).map (X := (f, g)) (Y := (f', g')) (η, θ) := by
  rw [forward_tmul]
  exact (tensorHomFunctor_map_heq η θ).symm

/-- The second ordered map recovers the landed reverse functor, with its object transports. -/
theorem reverse_tmul_native {f f' : a ⟶ b} {g g' : c ⟶ d}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (G.reverse T).hom (η ⊗ₜ[A] θ) ≍
      (tensorHomFunctorReverse a b c d).map (X := (f, g)) (Y := (f', g')) (η, θ) := by
  rw [reverse_tmul]
  exact (tensorHomFunctorReverse_map_heq η θ).symm

/-- A native crossing and its derived inverse define an isomorphism of enriched unit points. -/
def tensoratorComponent (f : a ⟶ b) (g : c ⟶ d) :
    letI := G.localEnrichment (a ⊠ c) (b ⊠ d)
    ForgetEnrichment.of (GradedModuleCat.{w} 𝒜)
      (tensorLeftMap a g ≫ tensorRightMap f d) ≅
    ForgetEnrichment.of (GradedModuleCat.{w} 𝒜)
      (tensorRightMap f c ≫ tensorLeftMap b g) := by
  letI := G.localEnrichment (a ⊠ c) (b ⊠ d)
  exact {
    hom := (G.unitPoint _ _).symm ⟨(tensorator f g).hom, T.tensorator_mem f g⟩
    inv := (G.unitPoint _ _).symm ⟨(tensorator f g).inv, G.tensorator_inv_mem T f g⟩
    hom_inv_id := by
      apply GradedModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (G.vertical _ _ _).hom
        (((1 : A) • (tensorator f g).hom) ⊗ₜ[A]
          ((1 : A) • (tensorator f g).inv)) = (1 : A) • 𝟙 _
      rw [one_smul, one_smul, one_smul, vertical_tmul, Iso.hom_inv_id]
    inv_hom_id := by
      apply GradedModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (G.vertical _ _ _).hom
        (((1 : A) • (tensorator f g).inv) ⊗ₜ[A]
          ((1 : A) • (tensorator f g).hom)) = (1 : A) • 𝟙 _
      rw [one_smul, one_smul, one_smul, vertical_tmul, Iso.inv_hom_id] }

/-- The degree-zero native crossing is a natural isomorphism of the ordered enriched functors.
Its naturality follows from the full graded Hom sliding square, including arbitrary unit points. -/
def tensoratorIso (a b c d : B) :
    letI : ∀ a b : B, EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) := G.localEnrichment
    G.forwardFunctor T a b c d ≅ G.reverseFunctor T a b c d := by
  letI : ∀ a b : B, EnrichedCategory (GradedModuleCat.{w} 𝒜) (a ⟶ b) := G.localEnrichment
  apply EnrichedFunctor.isoMk
  refine NatIso.ofComponents (fun X ↦ G.tensoratorComponent T X.1 X.2) ?_
  intro X Y p
  let x := ForgetEnrichment.to (GradedModuleCat.{w} 𝒜) X
  let y := ForgetEnrichment.to (GradedModuleCat.{w} 𝒜) Y
  let point := ForgetEnrichment.homTo (GradedModuleCat.{w} 𝒜) p
  apply GradedModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (G.vertical _ _ _).hom
      ((G.forward T).hom (point.hom 1) ⊗ₜ[A] ((1 : A) • (tensorator y.1 y.2).hom)) =
    (G.vertical _ _ _).hom
      (((1 : A) • (tensorator x.1 x.2).hom) ⊗ₜ[A] (G.reverse T).hom (point.hom 1))
  rw [one_smul, one_smul, vertical_tmul, vertical_tmul]
  exact congrArg (fun m ↦ m.hom (point.hom 1))
    (G.tensorator_hom_square T (f := x.1) (f' := y.1) (g := x.2) (g' := y.2))

/-- A degree-zero local 2-cell; no auxiliary view category is introduced. -/
abbrev ZeroCell (f g : a ⟶ b) := (G.hom f g).grading.piece 0

/-- Left whiskering of a fixed degree-zero cell. -/
def cellLeft (f : a ⟶ b) {g g' : b ⟶ c} (θ : G.ZeroCell g g') :
    G.ZeroCell (f ≫ g) (f ≫ g') :=
  ⟨f ◁ θ.val, G.whiskerLeft_mem f θ.property⟩

/-- Right whiskering of a fixed degree-zero cell. -/
def cellRight {f f' : a ⟶ b} (η : G.ZeroCell f f') (g : b ⟶ c) :
    G.ZeroCell (f ≫ g) (f' ≫ g) :=
  ⟨η.val ▷ g, G.whiskerRight_mem g η.property⟩

/-- The actual boundary equality transport has degree zero. -/
def cellTransport {f g : a ⟶ b} (h : f = g) : G.ZeroCell f g :=
  ⟨eqToHom h, by subst g; exact (G.localGrading a b).id_mem f⟩

/-- The semistrict associator is the degree-zero equality transport. -/
def cellAssociatorHom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    G.ZeroCell ((f ≫ g) ≫ h) (f ≫ (g ≫ h)) :=
  ⟨(α_ f g h).hom, by
    rw [Strict.associator_eqToIso f g h]
    exact (G.cellTransport _).property⟩

/-- The inverse semistrict associator is the reverse equality transport. -/
def cellAssociatorInv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    G.ZeroCell (f ≫ (g ≫ h)) ((f ≫ g) ≫ h) :=
  ⟨(α_ f g h).inv, by
    rw [Strict.associator_eqToIso f g h]
    exact (G.cellTransport _).property⟩

/-- The native forward crossing as a fixed degree-zero cell. -/
def cellCrossing (f : a ⟶ b) (g : c ⟶ d) :
    G.ZeroCell (tensorLeftMap a g ≫ tensorRightMap f d)
      (tensorRightMap f c ≫ tensorLeftMap b g) :=
  ⟨(tensorator f g).hom, T.tensorator_mem f g⟩

/-- The native reverse crossing, using its derived homogeneous degree. -/
def cellCrossingInv (f : a ⟶ b) (g : c ⟶ d) :
    G.ZeroCell (tensorRightMap f c ≫ tensorLeftMap b g)
      (tensorLeftMap a g ≫ tensorRightMap f d) :=
  ⟨(tensorator f g).inv, G.tensorator_inv_mem T f g⟩

/-- Postcomposition by a fixed cell acts on the entire graded Hom object. -/
def postCell {f g h : a ⟶ b} (θ : G.ZeroCell g h) : G.hom f g ⟶ G.hom f h :=
  G.post θ.val θ.property


omit [GradedAlgebra 𝒜] [LocallyPreadditive B]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Linear A]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Linear A] in
/-- The same seven-factor crossing law holds by postcomposition on every graded Hom piece. -/
theorem post_crossing_comp_left {s t u s' t' : B} (f₁ : s ⟶ t) (f₂ : t ⟶ u) (g : s' ⟶ t')
    {h : s ⊠ s' ⟶ u ⊠ t'} :
    G.postCell (f := h) (G.cellCrossing T (f₁ ≫ f₂) g) =
      G.postCell (G.cellLeft (tensorLeftMap s g) (G.cellTransport (tensorRightMap_comp f₁ f₂ t'))) ≫
      G.postCell (G.cellAssociatorInv _ _ _) ≫
      G.postCell (G.cellRight (G.cellCrossing T f₁ g) (tensorRightMap f₂ t')) ≫
      G.postCell (G.cellAssociatorHom _ _ _) ≫
      G.postCell (G.cellLeft (tensorRightMap f₁ s') (G.cellCrossing T f₂ g)) ≫
      G.postCell (G.cellAssociatorInv _ _ _) ≫
G.postCell (G.cellRight (G.cellTransport (tensorRightMap_comp f₁ f₂ s').symm) (tensorLeftMap u g))
        := by
  apply GradedModuleCat.hom_ext
  ext η
  change η ≫ (G.cellCrossing T (f₁ ≫ f₂) g).val =
    (((((((η ≫
      (G.cellLeft (tensorLeftMap s g) (G.cellTransport (tensorRightMap_comp f₁ f₂ t'))).val) ≫
      (G.cellAssociatorInv _ _ _).val) ≫
      (G.cellRight (G.cellCrossing T f₁ g) (tensorRightMap f₂ t')).val) ≫
      (G.cellAssociatorHom _ _ _).val) ≫
      (G.cellLeft (tensorRightMap f₁ s') (G.cellCrossing T f₂ g)).val) ≫
      (G.cellAssociatorInv _ _ _).val) ≫
      (G.cellRight (G.cellTransport (tensorRightMap_comp f₁ f₂ s').symm) (tensorLeftMap u g)).val)
  simp only [cellCrossing, cellLeft, cellRight,
    cellTransport, cellAssociatorHom, cellAssociatorInv]
  rw [tensorator_hom_comp_left f₁ f₂ g]
  simp only [Category.assoc]

omit [GradedAlgebra 𝒜] [LocallyPreadditive B]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Linear A]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Linear A] in
/-- The same seven-factor crossing law holds by postcomposition on every graded Hom piece. -/
theorem post_crossing_comp_right {s t s' t' u' : B} (f : s ⟶ t) (g₁ : s' ⟶ t') (g₂ : t' ⟶ u')
    {h : s ⊠ s' ⟶ t ⊠ u'} :
    G.postCell (f := h) (G.cellCrossing T f (g₁ ≫ g₂)) =
G.postCell (G.cellRight (G.cellTransport (tensorLeftMap_comp s g₁ g₂)) (tensorRightMap f u')) ≫
      G.postCell (G.cellAssociatorHom _ _ _) ≫
      G.postCell (G.cellLeft (tensorLeftMap s g₁) (G.cellCrossing T f g₂)) ≫
      G.postCell (G.cellAssociatorInv _ _ _) ≫
      G.postCell (G.cellRight (G.cellCrossing T f g₁) (tensorLeftMap t g₂)) ≫
      G.postCell (G.cellAssociatorHom _ _ _) ≫
G.postCell (G.cellLeft (tensorRightMap f s') (G.cellTransport (tensorLeftMap_comp t g₁ g₂).symm))
        := by
  apply GradedModuleCat.hom_ext
  ext η
  change η ≫ (G.cellCrossing T f (g₁ ≫ g₂)).val =
    (((((((η ≫
      (G.cellRight (G.cellTransport (tensorLeftMap_comp s g₁ g₂)) (tensorRightMap f u')).val) ≫
      (G.cellAssociatorHom _ _ _).val) ≫
      (G.cellLeft (tensorLeftMap s g₁) (G.cellCrossing T f g₂)).val) ≫
      (G.cellAssociatorInv _ _ _).val) ≫
      (G.cellRight (G.cellCrossing T f g₁) (tensorLeftMap t g₂)).val) ≫
      (G.cellAssociatorHom _ _ _).val) ≫
      (G.cellLeft (tensorRightMap f s') (G.cellTransport (tensorLeftMap_comp t g₁ g₂).symm)).val)
  simp only [cellCrossing, cellLeft, cellRight,
    cellTransport, cellAssociatorHom, cellAssociatorInv]
  rw [tensorator_hom_comp_right f g₁ g₂]
  simp only [Category.assoc]

omit [GradedAlgebra 𝒜] [LocallyPreadditive B]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Linear A]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Linear A] in
/-- The same seven-factor crossing law holds by postcomposition on every graded Hom piece. -/
theorem post_crossing_inv_comp_left {s t u s' t' : B} (f₁ : s ⟶ t) (f₂ : t ⟶ u) (g : s' ⟶ t')
    {h : s ⊠ s' ⟶ u ⊠ t'} :
    G.postCell (f := h) (G.cellCrossingInv T (f₁ ≫ f₂) g) =
G.postCell (G.cellRight (G.cellTransport (tensorRightMap_comp f₁ f₂ s')) (tensorLeftMap u g)) ≫
      G.postCell (G.cellAssociatorHom _ _ _) ≫
      G.postCell (G.cellLeft (tensorRightMap f₁ s') (G.cellCrossingInv T f₂ g)) ≫
      G.postCell (G.cellAssociatorInv _ _ _) ≫
      G.postCell (G.cellRight (G.cellCrossingInv T f₁ g) (tensorRightMap f₂ t')) ≫
      G.postCell (G.cellAssociatorHom _ _ _) ≫
G.postCell (G.cellLeft (tensorLeftMap s g) (G.cellTransport (tensorRightMap_comp f₁ f₂ t').symm))
        := by
  apply GradedModuleCat.hom_ext
  ext η
  change η ≫ (G.cellCrossingInv T (f₁ ≫ f₂) g).val =
    (((((((η ≫
      (G.cellRight (G.cellTransport (tensorRightMap_comp f₁ f₂ s')) (tensorLeftMap u g)).val) ≫
      (G.cellAssociatorHom _ _ _).val) ≫
      (G.cellLeft (tensorRightMap f₁ s') (G.cellCrossingInv T f₂ g)).val) ≫
      (G.cellAssociatorInv _ _ _).val) ≫
      (G.cellRight (G.cellCrossingInv T f₁ g) (tensorRightMap f₂ t')).val) ≫
      (G.cellAssociatorHom _ _ _).val) ≫
      (G.cellLeft (tensorLeftMap s g) (G.cellTransport (tensorRightMap_comp f₁ f₂ t').symm)).val)
  simp only [cellCrossingInv, cellLeft, cellRight,
    cellTransport, cellAssociatorHom, cellAssociatorInv]
  rw [tensorator_inv_comp_left f₁ f₂ g]
  simp only [Category.assoc]

omit [GradedAlgebra 𝒜] [LocallyPreadditive B]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Additive]
  [∀ a b c : B, ((tensorLeft a).mapFunctor b c).Linear A]
  [∀ a b c : B, ((tensorRight a).mapFunctor b c).Linear A] in
/-- The same seven-factor crossing law holds by postcomposition on every graded Hom piece. -/
theorem post_crossing_inv_comp_right {s t s' t' u' : B} (f : s ⟶ t) (g₁ : s' ⟶ t') (g₂ : t' ⟶ u')
    {h : s ⊠ s' ⟶ t ⊠ u'} :
    G.postCell (f := h) (G.cellCrossingInv T f (g₁ ≫ g₂)) =
      G.postCell (G.cellLeft (tensorRightMap f s') (G.cellTransport (tensorLeftMap_comp t g₁ g₂))) ≫
      G.postCell (G.cellAssociatorInv _ _ _) ≫
      G.postCell (G.cellRight (G.cellCrossingInv T f g₁) (tensorLeftMap t g₂)) ≫
      G.postCell (G.cellAssociatorHom _ _ _) ≫
      G.postCell (G.cellLeft (tensorLeftMap s g₁) (G.cellCrossingInv T f g₂)) ≫
      G.postCell (G.cellAssociatorInv _ _ _) ≫
G.postCell (G.cellRight (G.cellTransport (tensorLeftMap_comp s g₁ g₂).symm) (tensorRightMap f u'))
        := by
  apply GradedModuleCat.hom_ext
  ext η
  change η ≫ (G.cellCrossingInv T f (g₁ ≫ g₂)).val =
    (((((((η ≫
      (G.cellLeft (tensorRightMap f s') (G.cellTransport (tensorLeftMap_comp t g₁ g₂))).val) ≫
      (G.cellAssociatorInv _ _ _).val) ≫
      (G.cellRight (G.cellCrossingInv T f g₁) (tensorLeftMap t g₂)).val) ≫
      (G.cellAssociatorHom _ _ _).val) ≫
      (G.cellLeft (tensorLeftMap s g₁) (G.cellCrossingInv T f g₂)).val) ≫
      (G.cellAssociatorInv _ _ _).val) ≫
      (G.cellRight (G.cellTransport (tensorLeftMap_comp s g₁ g₂).symm) (tensorRightMap f u')).val)
  simp only [cellCrossingInv, cellLeft, cellRight,
    cellTransport, cellAssociatorHom, cellAssociatorInv]
  rw [tensorator_inv_comp_right f g₁ g₂]
  simp only [Category.assoc]

end Tensoring

end Graded
end TauCeti.Bicategory
