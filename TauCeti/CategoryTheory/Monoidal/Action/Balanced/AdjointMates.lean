/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing

/-!
# Balanced structures and adjoint module structures

Let `M` be a right module category over a rigid monoidal category `C`, let `N` be a
left module category, and write `K` for a linear model of the functor category
`Mᵒᵖ ⥤ N`.  The two shifts appearing in the balancing condition are

* `P c T = T ∘ (R (cʳ))ᵒᵖ`, and
* `Q c T = L c ∘ T`.

The right adjoints are precomposition by `(R c)ᵒᵖ` and postcomposition by `L (cʳ)`.
This file isolates the categorical argument from the chosen ordinary Deligne model.  A
`RelativeAdjointShifts` records the four actual shifts and their adjunctions.  For an
adjunction `F ⊣ G`, conjugation gives, actor by actor,

`P c ⋙ F ≅ Q c ⋙ F    ⇔    G ⋙ Qʳ c ≅ G ⋙ Pʳ c`.

The equivalence is `balancedAdjointLiftEquiv`.  The subsequent results do not merely
record a pointwise bijection: they show that actor naturality is carried to the
equivariance square, that identities and products are carried to identities and
reverse-ordered composites, and that a transformation of left adjoints induces a
transformation of right adjoints in the opposite direction.  These are the mate
calculations behind ENO, Proposition 3.5 and the duality twist emphasized in DSPS,
Remark 3.5.

The final sections give the model-independent representing Hom equivalence used with a
left adjoint to `ModuleFunctor.forget`, and the regular-module unit/evaluation check.

## References

* P. Etingof, D. Nikshych and V. Ostrik, *Fusion categories and homotopy theory*,
  equations (5)--(7) and Proposition 3.5.
* C. Douglas, C. Schommer-Pries and N. Snyder, *Dualizable tensor categories*,
  Proposition 2.4.10, Corollary 2.4.11 and Remark 2.4.12.

Author: jcguu95@gmail.com; aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe v u

namespace TauCeti.RelativeBalancedTensor

variable (C : Type u) (K : Type u) [Category.{v} K]

/-- The two balancing shifts and their chosen right adjoints.

In the ordinary functor-category model, `P c` is precomposition by
`(R (cʳ))ᵒᵖ`, `Pright c` is precomposition by `(R c)ᵒᵖ`, `Q c` is
postcomposition by `L c`, and `Qright c` is postcomposition by `L (cʳ)`.
The adjunctions are obtained from the action dual pair, `Adjunction.op`, and
`Adjunction.whiskerLeft`/`Adjunction.whiskerRight`. -/
structure RelativeAdjointShifts where
  /-- The source-side shift of the balancing. -/
  P : C → K ⥤ K
  /-- The target-side shift of the balancing. -/
  Q : C → K ⥤ K
  /-- The chosen right adjoint of `P c`. -/
  Pright : C → K ⥤ K
  /-- The chosen right adjoint of `Q c`. -/
  Qright : C → K ⥤ K
  /-- The opposite-precomposition adjunction. -/
  pAdj (c : C) : P c ⊣ Pright c
  /-- The postcomposition action adjunction. -/
  qAdj (c : C) : Q c ⊣ Qright c

namespace RelativeAdjointShifts

variable
  {M : Type u} [Category.{u} M]
  {N : Type u} [Category.{u} N]

/-- The shifts on the actual plain functor category `Mᵒᵖ ⥤ N`.

The input `rightAdj c : rightDualAction c ⊣ rightAction c` is the action
adjunction `R_(cʳ) ⊣ R_c`.  Passing to opposites reverses it, and
`Adjunction.whiskerLeft` reverses it once more, giving the required adjunction
between precomposition functors.  Postcomposition uses
`Adjunction.whiskerRight` directly.  Thus this constructor verifies, rather
than assumes, the right-adjoint formulas for `P` and `Q`. -/
@[expose] def functorCategory
    (rightDualAction rightAction : C → M ⥤ M)
    (leftAction leftDualAction : C → N ⥤ N)
    (rightAdj : ∀ c, rightDualAction c ⊣ rightAction c)
    (leftAdj : ∀ c, leftAction c ⊣ leftDualAction c) :
    RelativeAdjointShifts C (Mᵒᵖ ⥤ N) where
  P c := (whiskeringLeft Mᵒᵖ Mᵒᵖ N).obj (rightDualAction c).op
  Q c := (whiskeringRight Mᵒᵖ N N).obj (leftAction c)
  Pright c := (whiskeringLeft Mᵒᵖ Mᵒᵖ N).obj (rightAction c).op
  Qright c := (whiskeringRight Mᵒᵖ N N).obj (leftDualAction c)
  pAdj c := (rightAdj c).op.whiskerLeft N
  qAdj c := (leftAdj c).whiskerRight Mᵒᵖ

/-- In the plain functor model, `P c` is literal precomposition by the opposite
of the right action by `cʳ`. -/
@[simp]
theorem functorCategory_P
    (rightDualAction rightAction : C → M ⥤ M)
    (leftAction leftDualAction : C → N ⥤ N)
    (rightAdj : ∀ c, rightDualAction c ⊣ rightAction c)
    (leftAdj : ∀ c, leftAction c ⊣ leftDualAction c) (c : C) (T : Mᵒᵖ ⥤ N) :
    ((functorCategory C rightDualAction rightAction leftAction leftDualAction
      rightAdj leftAdj).P c).obj T = (rightDualAction c).op ⋙ T :=
  rfl

/-- In the plain functor model, `Q c` is literal postcomposition by the left
action by `c`. -/
@[simp]
theorem functorCategory_Q
    (rightDualAction rightAction : C → M ⥤ M)
    (leftAction leftDualAction : C → N ⥤ N)
    (rightAdj : ∀ c, rightDualAction c ⊣ rightAction c)
    (leftAdj : ∀ c, leftAction c ⊣ leftDualAction c) (c : C) (T : Mᵒᵖ ⥤ N) :
    ((functorCategory C rightDualAction rightAction leftAction leftDualAction
      rightAdj leftAdj).Q c).obj T = T ⋙ leftAction c :=
  rfl

/-- The right adjoint of `P c` is literal precomposition by `(R_c)ᵒᵖ`. -/
@[simp]
theorem functorCategory_Pright
    (rightDualAction rightAction : C → M ⥤ M)
    (leftAction leftDualAction : C → N ⥤ N)
    (rightAdj : ∀ c, rightDualAction c ⊣ rightAction c)
    (leftAdj : ∀ c, leftAction c ⊣ leftDualAction c) (c : C) (T : Mᵒᵖ ⥤ N) :
    ((functorCategory C rightDualAction rightAction leftAction leftDualAction
      rightAdj leftAdj).Pright c).obj T = (rightAction c).op ⋙ T :=
  rfl

/-- The right adjoint of `Q c` is literal postcomposition by `L_(cʳ)`. -/
@[simp]
theorem functorCategory_Qright
    (rightDualAction rightAction : C → M ⥤ M)
    (leftAction leftDualAction : C → N ⥤ N)
    (rightAdj : ∀ c, rightDualAction c ⊣ rightAction c)
    (leftAdj : ∀ c, leftAction c ⊣ leftDualAction c) (c : C) (T : Mᵒᵖ ⥤ N) :
    ((functorCategory C rightDualAction rightAction leftAction leftDualAction
      rightAdj leftAdj).Qright c).obj T = T ⋙ leftDualAction c :=
  rfl

end RelativeAdjointShifts

/-! ### Exterior actions on the functor-category model -/

namespace ExteriorAction

variable
  {M : Type u} [Category.{u} M]
  {N : Type u} [Category.{u} N]
  {D : Type u}
  {E : Type u}

/-- The DSPS left exterior action on `Mᵒᵖ ⥤ N`: precomposition by the
opposite of the original left action of the chosen left dual of `d`. -/
@[expose] def left (leftDualAction : D → M ⥤ M) (d : D) :
    (Mᵒᵖ ⥤ N) ⥤ (Mᵒᵖ ⥤ N) :=
  (whiskeringLeft Mᵒᵖ Mᵒᵖ N).obj (leftDualAction d).op

/-- The DSPS right exterior action on `Mᵒᵖ ⥤ N`: postcomposition by the
original right action of `e` on `N`. -/
@[expose] def right (rightAction : E → N ⥤ N) (e : E) :
    (Mᵒᵖ ⥤ N) ⥤ (Mᵒᵖ ⥤ N) :=
  (whiskeringRight Mᵒᵖ N N).obj (rightAction e)

/-- Object formula for the left exterior action. -/
@[simp]
theorem left_obj (leftDualAction : D → M ⥤ M) (d : D) (T : Mᵒᵖ ⥤ N) :
    (left leftDualAction d).obj T = (leftDualAction d).op ⋙ T :=
  rfl

/-- Object formula for the right exterior action. -/
@[simp]
theorem right_obj (rightAction : E → N ⥤ N) (e : E) (T : Mᵒᵖ ⥤ N) :
    (right rightAction e).obj T = T ⋙ rightAction e :=
  rfl

end ExteriorAction

variable {C K}

namespace RelativeAdjointShifts

variable (S : RelativeAdjointShifts C K)
  {A : Type u} [Category.{v} A]
  {F : K ⥤ A} {G : A ⥤ K} (adj : F ⊣ G)

/-- The composite adjunction whose left adjoint is `P c ⋙ F`. -/
def pCompAdj (c : C) : S.P c ⋙ F ⊣ G ⋙ S.Pright c :=
  (S.pAdj c).comp adj

/-- The composite adjunction whose left adjoint is `Q c ⋙ F`. -/
def qCompAdj (c : C) : S.Q c ⋙ F ⊣ G ⋙ S.Qright c :=
  (S.qAdj c).comp adj

/-- A balancing on `F`: the two shifts agree after applying `F`. -/
abbrev BalancedStructure := ∀ c : C, S.P c ⋙ F ≅ S.Q c ⋙ F

/-- The corresponding strong lineators on `G`.  In the duality-twisted opposite
model this is precisely the structure of a strong module-functor lift. -/
abbrev ModuleLift := ∀ c : C, G ⋙ S.Qright c ≅ G ⋙ S.Pright c

/-- Conjugate one balancing isomorphism to the lineator on the right adjoint. -/
@[expose] def mateIso (c : C) :
    (S.P c ⋙ F ≅ S.Q c ⋙ F) ≃
      (G ⋙ S.Qright c ≅ G ⋙ S.Pright c) :=
  conjugateIsoEquiv (S.qCompAdj adj c) (S.pCompAdj adj c)

/-- **Balanced-adjoint lift equivalence.**  Balanced structures on a left adjoint
are equivalent to strong lineator families on its right adjoint. -/
@[expose] def balancedAdjointLiftEquiv :
    S.BalancedStructure (F := F) ≃ S.ModuleLift (G := G) where
  toFun b c := S.mateIso adj c (b c)
  invFun ℓ c := (S.mateIso adj c).symm (ℓ c)
  left_inv b := funext fun c ↦ (S.mateIso adj c).left_inv (b c)
  right_inv ℓ := funext fun c ↦ (S.mateIso adj c).right_inv (ℓ c)

/-- The forward lineator is the conjugate of the forward balance map. -/
@[simp]
theorem balancedAdjointLiftEquiv_apply_hom
    (b : S.BalancedStructure (F := F)) (c : C) :
    ((balancedAdjointLiftEquiv S adj b) c).hom =
      conjugateEquiv (S.qCompAdj adj c) (S.pCompAdj adj c) (b c).hom :=
  rfl

/-- The inverse lineator is the conjugate of the inverse balance map. -/
@[simp]
theorem balancedAdjointLiftEquiv_apply_inv
    (b : S.BalancedStructure (F := F)) (c : C) :
    ((balancedAdjointLiftEquiv S adj b) c).inv =
      conjugateEquiv (S.pCompAdj adj c) (S.qCompAdj adj c) (b c).inv :=
  rfl

/-- Recovering a balance from its lineator is pointwise inverse to taking mates. -/
@[simp]
theorem balancedAdjointLiftEquiv_symm_apply (b : S.BalancedStructure (F := F)) :
    (balancedAdjointLiftEquiv S adj).symm (balancedAdjointLiftEquiv S adj b) = b :=
  (balancedAdjointLiftEquiv S adj).left_inv b

/-- Taking a mate after recovering the balance is pointwise the identity. -/
@[simp]
theorem balancedAdjointLiftEquiv_apply_symm (ℓ : S.ModuleLift (G := G)) :
    balancedAdjointLiftEquiv S adj ((balancedAdjointLiftEquiv S adj).symm ℓ) = ℓ :=
  (balancedAdjointLiftEquiv S adj).right_inv ℓ

/-- Construct the balancing on a left adjoint from a supplied strong lift of
its right adjoint.  Applied to the identity lift of the module-functor
forgetful functor, this is the canonical balance on its left adjoint. -/
def balanceOfModuleLift (ℓ : S.ModuleLift (G := G)) :
    S.BalancedStructure (F := F) :=
  (balancedAdjointLiftEquiv S adj).symm ℓ

/-- The mate of the canonical balance constructed from a lift is the original
lift, with no choice or uniqueness argument remaining. -/
@[simp]
theorem balancedAdjointLiftEquiv_balanceOfModuleLift
    (ℓ : S.ModuleLift (G := G)) :
    balancedAdjointLiftEquiv S adj (S.balanceOfModuleLift adj ℓ) = ℓ :=
  (balancedAdjointLiftEquiv S adj).right_inv ℓ

section ActorNaturality

variable {c d : C}

/-- Naturality of a balance with respect to a supplied actor map. -/
def BalanceNaturalAt (b : S.BalancedStructure (F := F))
    (p : S.P c ⟶ S.P d) (q : S.Q c ⟶ S.Q d) : Prop :=
  whiskerRight p F ≫ (b d).hom = (b c).hom ≫ whiskerRight q F

/-- The right-adjoint form of actor naturality.  Notice both the reversal of the
actor maps and the placement of the lineators. -/
def LiftNaturalAt (ℓ : S.ModuleLift (G := G))
    (p : S.P c ⟶ S.P d) (q : S.Q c ⟶ S.Q d) : Prop :=
  (ℓ d).hom ≫
      conjugateEquiv (S.pCompAdj adj d) (S.pCompAdj adj c) (whiskerRight p F) =
    conjugateEquiv (S.qCompAdj adj d) (S.qCompAdj adj c) (whiskerRight q F) ≫
      (ℓ c).hom

/-- Actor naturality is preserved and reflected by the mate correspondence.  This
is the equivariance square after identifying the two displayed conjugates with the
maps of `Pright` and `Qright`. -/
theorem balanceNaturalAt_iff_liftNaturalAt (b : S.BalancedStructure (F := F))
    (p : S.P c ⟶ S.P d) (q : S.Q c ⟶ S.Q d) :
    S.BalanceNaturalAt b p q ↔
      S.LiftNaturalAt adj (balancedAdjointLiftEquiv S adj b) p q := by
  constructor
  · intro h
    dsimp only [BalanceNaturalAt, LiftNaturalAt]
    rw [balancedAdjointLiftEquiv_apply_hom, balancedAdjointLiftEquiv_apply_hom]
    rw [conjugateEquiv_comp, conjugateEquiv_comp, h]
  · intro h
    dsimp only [BalanceNaturalAt, LiftNaturalAt] at h ⊢
    apply (conjugateEquiv (S.qCompAdj adj d) (S.pCompAdj adj c)).injective
    rw [← conjugateEquiv_comp (S.qCompAdj adj d) (S.pCompAdj adj d),
      ← conjugateEquiv_comp (S.qCompAdj adj d) (S.qCompAdj adj c)]
    simpa only [balancedAdjointLiftEquiv_apply_hom] using h

end ActorNaturality

end RelativeAdjointShifts

namespace RelativeAdjointShifts

variable (S : RelativeAdjointShifts C K)
  {A : Type u} [Category.{v} A]
  {G G' G'' : A ⥤ K}

/-- A generic equivariance square between two lift lineators.  The exterior
`D` and `E` comparisons give the vertical maps `q` and `p`; the equation is
exactly their compatibility with the middle `C`-lineator. -/
def LiftEquivarianceSquare
    (ℓ : S.ModuleLift (G := G)) (ℓ' : S.ModuleLift (G := G')) (c : C)
    (q : G' ⋙ S.Qright c ⟶ G ⋙ S.Qright c)
    (p : G' ⋙ S.Pright c ⟶ G ⋙ S.Pright c) : Prop :=
  (ℓ' c).hom ≫ p = q ≫ (ℓ c).hom

/-- Identity exterior comparisons satisfy the equivariance square. -/
@[simp]
theorem liftEquivarianceSquare_id
    (ℓ : S.ModuleLift (G := G)) (c : C) :
    S.LiftEquivarianceSquare ℓ ℓ c (𝟙 _) (𝟙 _) := by
  simp [LiftEquivarianceSquare]

/-- Exterior equivariance squares compose, matching composition of exterior
module transformations. -/
theorem liftEquivarianceSquare_comp
    (ℓ : S.ModuleLift (G := G)) (ℓ' : S.ModuleLift (G := G'))
    (ℓ'' : S.ModuleLift (G := G'')) (c : C)
    (q₁ : G' ⋙ S.Qright c ⟶ G ⋙ S.Qright c)
    (p₁ : G' ⋙ S.Pright c ⟶ G ⋙ S.Pright c)
    (q₂ : G'' ⋙ S.Qright c ⟶ G' ⋙ S.Qright c)
    (p₂ : G'' ⋙ S.Pright c ⟶ G' ⋙ S.Pright c)
    (h₁ : S.LiftEquivarianceSquare ℓ ℓ' c q₁ p₁)
    (h₂ : S.LiftEquivarianceSquare ℓ' ℓ'' c q₂ p₂) :
    S.LiftEquivarianceSquare ℓ ℓ'' c (q₂ ≫ q₁) (p₂ ≫ p₁) := by
  dsimp only [LiftEquivarianceSquare] at h₁ h₂ ⊢
  rw [← Category.assoc, h₂, Category.assoc, h₁]
  simp only [Category.assoc]

end RelativeAdjointShifts

/-! ### Balanced transformations -/

namespace RelativeAdjointShifts

variable (S : RelativeAdjointShifts C K)
  {A : Type u} [Category.{v} A]
  {F F' : K ⥤ A} {G G' : A ⥤ K}
  (adj : F ⊣ G) (adj' : F' ⊣ G')

/-- The balancing square for a transformation of left adjoints, at one actor. -/
def BalancedTransformationAt
    (b : S.BalancedStructure (F := F))
    (b' : S.BalancedStructure (F := F'))
    (τ : F ⟶ F') (c : C) : Prop :=
  whiskerLeft (S.P c) τ ≫ (b' c).hom =
    (b c).hom ≫ whiskerLeft (S.Q c) τ

/-- The equivariance square between the corresponding right-adjoint lifts.

The two vertical maps are written as the canonical mates of the whiskered
transformation.  For the concrete functor-category shifts these are the usual
right whiskerings of the conjugate of `τ`; this formulation also works before
those associator identifications are simplified. -/
def LiftTransformationAt
    (ℓ : S.ModuleLift (G := G))
    (ℓ' : S.ModuleLift (G := G'))
    (τ : F ⟶ F') (c : C) : Prop :=
  (ℓ' c).hom ≫
      conjugateEquiv (S.pCompAdj adj' c) (S.pCompAdj adj c)
        (whiskerLeft (S.P c) τ) =
    conjugateEquiv (S.qCompAdj adj' c) (S.qCompAdj adj c)
        (whiskerLeft (S.Q c) τ) ≫ (ℓ c).hom

/-- A balanced transformation induces an equivariant transformation between
the lifts of the right adjoints, in the opposite direction; the converse also
holds. -/
theorem balancedTransformationAt_iff_liftTransformationAt
    (b : S.BalancedStructure (F := F))
    (b' : S.BalancedStructure (F := F'))
    (τ : F ⟶ F') (c : C) :
    S.BalancedTransformationAt b b' τ c ↔
      S.LiftTransformationAt adj adj'
        (balancedAdjointLiftEquiv S adj b)
        (balancedAdjointLiftEquiv S adj' b') τ c := by
  constructor
  · intro h
    dsimp only [BalancedTransformationAt, LiftTransformationAt]
    rw [balancedAdjointLiftEquiv_apply_hom, balancedAdjointLiftEquiv_apply_hom]
    rw [conjugateEquiv_comp, conjugateEquiv_comp, h]
  · intro h
    dsimp only [BalancedTransformationAt, LiftTransformationAt] at h ⊢
    apply (conjugateEquiv (S.qCompAdj adj' c) (S.pCompAdj adj c)).injective
    rw [← conjugateEquiv_comp (S.qCompAdj adj' c) (S.pCompAdj adj' c),
      ← conjugateEquiv_comp (S.qCompAdj adj' c) (S.qCompAdj adj c)]
    simpa only [balancedAdjointLiftEquiv_apply_hom] using h

/-- The identity is balanced, and its induced map on the right adjoint is the
identity.  This records both halves of the transformation identity law without
introducing an alias for Mathlib's conjugation map. -/
theorem balancedTransformationAt_id
    (b : S.BalancedStructure (F := F)) (c : C) :
    S.BalancedTransformationAt b b (𝟙 F) c ∧
      conjugateEquiv adj adj (𝟙 F) = 𝟙 G := by
  constructor
  · simp [BalancedTransformationAt]
  · exact conjugateEquiv_id adj

/-- Balanced transformations are closed under composition, while their maps
on right adjoints compose in the reverse order. -/
theorem balancedTransformationAt_comp
    {F'' : K ⥤ A} {G'' : A ⥤ K} (adj'' : F'' ⊣ G'')
    (b : S.BalancedStructure (F := F))
    (b' : S.BalancedStructure (F := F'))
    (b'' : S.BalancedStructure (F := F''))
    (τ : F ⟶ F') (σ : F' ⟶ F'') (c : C)
    (hτ : S.BalancedTransformationAt b b' τ c)
    (hσ : S.BalancedTransformationAt b' b'' σ c) :
    S.BalancedTransformationAt b b'' (τ ≫ σ) c ∧
      conjugateEquiv adj'' adj' σ ≫ conjugateEquiv adj' adj τ =
        conjugateEquiv adj'' adj (τ ≫ σ) := by
  constructor
  · dsimp only [BalancedTransformationAt] at hτ hσ ⊢
    rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, hσ,
      ← Category.assoc, hτ, Category.assoc]
  · exact conjugateEquiv_comp adj'' adj' adj σ τ

end RelativeAdjointShifts

/-! ### The ordinary finite-semisimple representing step -/

section NativeModuleFunctorRepresentation

open MonoidalCategory MonoidalLeftAction

variable (R : Type*) [Semiring R]
  (C : Type u) [Category.{v} C] [MonoidalCategory C]
  (M : Type u) [Category.{v} M] [Preadditive M] [Linear R M]
    [MonoidalLeftAction C M]
  (N : Type u) [Category.{v} N] [Preadditive N] [Linear R N]
    [MonoidalLeftAction C N]
  {X : Type u} [Category.{v} X]

/-- The native data used in the finite-semisimple representing step.

The adjunction field gives the required representing equivalence directly as
`model.adj.homEquiv (model.elementary.obj x) H`; no renamed wrapper around the
more general Mathlib equivalence is introduced.  The two preservation fields
record the pointwise and forgetful inputs to the finite-limit factorization. -/
structure NativeModuleFunctorRepresentation where
  /-- The left adjoint which equips a plain functor with its module structure. -/
  lift : (M ⥤ N) ⥤ ModuleFunctor R C M N
  /-- The representing adjunction against the native forgetful functor. -/
  adj : lift ⊣ ModuleFunctor.forget (R := R) (C := C) (M := M) (N := N)
  /-- The elementary ordinary-Deligne family to which the adjunction is applied. -/
  elementary : X ⥤ (M ⥤ N)
  /-- A lifted right-adjoint family carrying its strong module structure. -/
  liftedFamily : X ⥤ ModuleFunctor R C M N
  /-- Pointwise finite limits are preserved by the lifted family. -/
  preservesLiftedFamily : PreservesFiniteLimits liftedFamily
  /-- Forgetting the strong module structure preserves finite limits. -/
  preservesForget : PreservesFiniteLimits
    (ModuleFunctor.forget (R := R) (C := C) (M := M) (N := N))

/-- The underlying plain-functor family in a native representation preserves
finite limits.  This instance is the factorization needed for left exactness. -/
instance NativeModuleFunctorRepresentation.preservesFiniteLimits_underlyingFamily
    (model : NativeModuleFunctorRepresentation R C M N (X := X)) :
    PreservesFiniteLimits
      (model.liftedFamily ⋙
        ModuleFunctor.forget (R := R) (C := C) (M := M) (N := N)) := by
  let _ := model.preservesLiftedFamily
  let _ := model.preservesForget
  infer_instance

end NativeModuleFunctorRepresentation

/-! ### Regular-module consumer -/

section RegularConsumer

open MonoidalCategory MonoidalLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]

/-- In the regular actor-unit case, the identity balancing mates to the identity
lineator, while evaluation of the actor dual pair is the composite of the two
native action unitors.  This simultaneously checks the mate and its unit
component in an ordinary import. -/
theorem regularActorUnitMate (m : M) :
    (conjugateEquiv
      (actionLeftAdjunction (M := M) (𝟙_ C) (𝟙_ C))
      (actionLeftAdjunction (M := M) (𝟙_ C) (𝟙_ C)) (𝟙 _)).app m = 𝟙 _ ∧
    (actionLeftAdjunction (M := M) (𝟙_ C) (𝟙_ C)).counit.app m =
      (λₗ (𝟙_ C ⊙ₗ m)).hom ≫ (λₗ m).hom := by
  constructor
  · rw [conjugateEquiv_id]
    rfl
  · rw [actionLeftAdjunction_counit_app]
    exact actionPairingCounit_unit m

end RegularConsumer

end TauCeti.RelativeBalancedTensor
