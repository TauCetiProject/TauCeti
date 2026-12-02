/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.Geometry.Manifold.Algebra.SMul

/-!
# Smooth monoid morphisms

Identity, composition, product projections, and their laws for bundled smooth multiplicative and
additive monoid morphisms. It also lifts `C^n` monoid morphisms from a group into a complete normed
ring to its group of units, and propagates the regularity of multiplicative and additive maps from
a group at any one point to the whole group.

The projections `ContMDiffMonoidMorphism.fst` and `ContMDiffMonoidMorphism.snd` have coercion
formulas `ContMDiffMonoidMorphism.coe_fst` and `ContMDiffMonoidMorphism.coe_snd`, and underlying
monoid homomorphisms `MonoidHom.fst` and `MonoidHom.snd`
(`ContMDiffMonoidMorphism.toMonoidHom_fst`, `ContMDiffMonoidMorphism.toMonoidHom_snd`). The
corresponding additive declarations are `ContMDiffAddMonoidMorphism.fst`,
`ContMDiffAddMonoidMorphism.snd`, `ContMDiffAddMonoidMorphism.coe_fst`,
`ContMDiffAddMonoidMorphism.coe_snd`, `ContMDiffAddMonoidMorphism.toAddMonoidHom_fst`, and
`ContMDiffAddMonoidMorphism.toAddMonoidHom_snd`. `ContMDiffMonoidMorphism.unitsCoeHom`
bundles `Units.val : Aˣ → A` as a `C^n` morphism, and `ContMDiffMonoidMorphism.toHomUnits` lifts a
`C^n` morphism from a group `G` into a complete normed ring `A` (over any nontrivially normed field
`𝕜` and regularity `n : ℕ∞ω`) to a `C^n` morphism into `Aˣ`, with coercion formula
`ContMDiffMonoidMorphism.coe_toHomUnits`, round-trip laws
`ContMDiffMonoidMorphism.unitsCoeHom_comp_toHomUnits` and
`ContMDiffMonoidMorphism.toHomUnits_unitsCoeHom_comp`, and uniqueness characterization
`ContMDiffMonoidMorphism.eq_toHomUnits_iff`.

The inclusions `ContMDiffMonoidMorphism.inl` and `ContMDiffMonoidMorphism.inr` of the two factors
are smooth monoid morphisms into the product. Two smooth monoid morphisms with commuting images
multiply to a smooth monoid morphism out of the product, `ContMDiffMonoidMorphism.noncommCoprod`,
which restricts to them along the inclusions. A smooth monoid morphism into a group with smooth
multiplication can be conjugated by an element of the target, `ContMDiffMonoidMorphism.conj`.

A pointwise product of `C^n` maps, in the order of a list, is `C^n` (`TauCeti.contMDiff_list_prod`,
with additive form `TauCeti.contMDiff_list_sum`), in a monoid that need not be commutative.
-/

public section

open Function Manifold
open scoped ContDiff Manifold

namespace ContMDiffMonoidMorphism

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Monoid G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Monoid G']

/-- The identity smooth monoid morphism. -/
@[to_additive /-- The identity smooth additive monoid morphism. -/]
def id : ContMDiffMonoidMorphism I I n G G where
  toMonoidHom := MonoidHom.id G
  contMDiff_toFun := contMDiff_id

@[to_additive (attr := simp)]
theorem coe_id : ⇑(id (n := n) (I := I) (G := G)) = _root_.id := (rfl)

@[to_additive (attr := simp)]
theorem coe_one : ⇑(1 : ContMDiffMonoidMorphism I I' n G G') = fun _ ↦ 1 := (rfl)

@[to_additive (attr := simp)]
theorem coe_toMonoidHom (φ : ContMDiffMonoidMorphism I I' n G G') : ⇑φ.toMonoidHom = ⇑φ :=
  (rfl)

/-- The first projection as a smooth monoid morphism. -/
@[to_additive /-- The first projection as a smooth additive monoid morphism. -/]
def fst : ContMDiffMonoidMorphism (I.prod I') I n (G × G') G where
  toMonoidHom := MonoidHom.fst G G'
  contMDiff_toFun := contMDiff_fst

@[to_additive (attr := simp)]
theorem coe_fst : ⇑(fst (I := I) (I' := I') (n := n) (G := G) (G' := G')) = Prod.fst := by
  rfl

@[to_additive (attr := simp)]
theorem toMonoidHom_fst :
    (fst (I := I) (I' := I') (n := n) (G := G) (G' := G')).toMonoidHom = MonoidHom.fst G G' := by
  rfl

/-- The second projection as a smooth monoid morphism. -/
@[to_additive /-- The second projection as a smooth additive monoid morphism. -/]
def snd : ContMDiffMonoidMorphism (I.prod I') I' n (G × G') G' where
  toMonoidHom := MonoidHom.snd G G'
  contMDiff_toFun := contMDiff_snd

@[to_additive (attr := simp)]
theorem coe_snd : ⇑(snd (I := I) (I' := I') (n := n) (G := G) (G' := G')) = Prod.snd := by
  rfl

@[to_additive (attr := simp)]
theorem toMonoidHom_snd :
    (snd (I := I) (I' := I') (n := n) (G := G) (G' := G')).toMonoidHom = MonoidHom.snd G G' := by
  rfl

/-- The first inclusion `g ↦ (g, 1)` as a smooth monoid morphism. -/
@[to_additive /-- The first inclusion `g ↦ (g, 0)` as a smooth additive monoid morphism. -/]
def inl : ContMDiffMonoidMorphism I (I.prod I') n G (G × G') where
  toMonoidHom := MonoidHom.inl G G'
  contMDiff_toFun := contMDiff_id.prodMk contMDiff_const

@[to_additive (attr := simp)]
theorem coe_inl : ⇑(inl (I := I) (I' := I') (n := n) (G := G) (G' := G')) = fun g ↦ (g, 1) :=
  (rfl)

@[to_additive (attr := simp)]
theorem toMonoidHom_inl :
    (inl (I := I) (I' := I') (n := n) (G := G) (G' := G')).toMonoidHom = MonoidHom.inl G G' :=
  (rfl)

/-- The second inclusion `g' ↦ (1, g')` as a smooth monoid morphism. -/
@[to_additive /-- The second inclusion `g' ↦ (0, g')` as a smooth additive monoid morphism. -/]
def inr : ContMDiffMonoidMorphism I' (I.prod I') n G' (G × G') where
  toMonoidHom := MonoidHom.inr G G'
  contMDiff_toFun := contMDiff_const.prodMk contMDiff_id

@[to_additive (attr := simp)]
theorem coe_inr : ⇑(inr (I := I) (I' := I') (n := n) (G := G) (G' := G')) = fun g' ↦ (1, g') :=
  (rfl)

@[to_additive (attr := simp)]
theorem toMonoidHom_inr :
    (inr (I := I) (I' := I') (n := n) (G := G) (G' := G')).toMonoidHom = MonoidHom.inr G G' :=
  (rfl)

/-- Composition of smooth monoid morphisms. -/
@[to_additive /-- Composition of smooth additive monoid morphisms. -/]
def comp
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Monoid G'']
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'')
    (φ : ContMDiffMonoidMorphism I I' n G G') :
    ContMDiffMonoidMorphism I I'' n G G'' where
  toMonoidHom := ψ.toMonoidHom.comp φ.toMonoidHom
  contMDiff_toFun := ψ.contMDiff_toFun.comp φ.contMDiff_toFun

@[to_additive (attr := simp)]
theorem coe_comp
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Monoid G'']
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'')
    (φ : ContMDiffMonoidMorphism I I' n G G') :
    ⇑(ψ.comp φ) = ⇑ψ ∘ ⇑φ := (rfl)

/-- The identity smooth monoid morphism is the identity continuous monoid homomorphism. -/
@[to_additive (attr := simp) /-- The identity smooth additive monoid morphism is the identity
continuous additive monoid homomorphism. -/]
theorem toContinuousMonoidHom_id :
    (id (n := n) (I := I) (G := G) : G →ₜ* G) = ContinuousMonoidHom.id G :=
  ContinuousMonoidHom.ext fun _ ↦ rfl

/-- The continuous monoid homomorphism of a composite of smooth monoid morphisms is the
composite. -/
@[to_additive (attr := simp) /-- The continuous additive monoid homomorphism of a composite of
smooth additive monoid morphisms is the composite. -/]
theorem toContinuousMonoidHom_comp
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Monoid G'']
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'')
    (φ : ContMDiffMonoidMorphism I I' n G G') :
    (ψ.comp φ : G →ₜ* G'') = (ψ : G' →ₜ* G'').comp (φ : G →ₜ* G') :=
  ContinuousMonoidHom.ext fun _ ↦ rfl

/-- The identity smooth monoid morphism is a left unit for composition. -/
@[to_additive (attr := simp)
  /-- The identity smooth additive monoid morphism is a left unit for composition. -/]
theorem id_comp (φ : ContMDiffMonoidMorphism I I' n G G') :
    (id (I := I') (G := G')).comp φ = φ := by
  apply DFunLike.coe_injective
  rfl

/-- The identity smooth monoid morphism is a right unit for composition. -/
@[to_additive (attr := simp)
  /-- The identity smooth additive monoid morphism is a right unit for composition. -/]
theorem comp_id (φ : ContMDiffMonoidMorphism I I' n G G') :
    φ.comp (id (I := I) (G := G)) = φ := by
  apply DFunLike.coe_injective
  rfl

/-- Composition of smooth monoid morphisms is associative. -/
@[to_additive (attr := simp) /-- Composition of smooth additive monoid morphisms is associative. -/]
theorem comp_assoc
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Monoid G'']
    {E''' : Type*} [NormedAddCommGroup E'''] [NormedSpace 𝕜 E''']
    {H''' : Type*} [TopologicalSpace H'''] {I''' : ModelWithCorners 𝕜 E''' H'''}
    {G''' : Type*} [TopologicalSpace G'''] [ChartedSpace H''' G'''] [Monoid G''']
    (χ : ContMDiffMonoidMorphism I'' I''' n G'' G''')
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'')
    (φ : ContMDiffMonoidMorphism I I' n G G') :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  apply DFunLike.coe_injective
  rfl

@[to_additive (attr := simp)]
theorem fst_comp_inl :
    (fst (I := I) (I' := I') (n := n) (G := G) (G' := G')).comp inl = id :=
  (rfl)

@[to_additive (attr := simp)]
theorem fst_comp_inr :
    (fst (I := I) (I' := I') (n := n) (G := G) (G' := G')).comp inr = 1 :=
  (rfl)

@[to_additive (attr := simp)]
theorem snd_comp_inl :
    (snd (I := I) (I' := I') (n := n) (G := G) (G' := G')).comp inl = 1 :=
  (rfl)

@[to_additive (attr := simp)]
theorem snd_comp_inr :
    (snd (I := I) (I' := I') (n := n) (G := G) (G' := G')).comp inr = id :=
  (rfl)

section NoncommCoprod

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {G'' : Type*} [TopologicalSpace G''] [ChartedSpace H'' G''] [Monoid G''] [ContMDiffMul I'' n G'']

/-- The product `(g, g') ↦ φ g * ψ g'` of two smooth monoid morphisms with commuting images, as a
smooth monoid morphism out of the product: the smooth form of `MonoidHom.noncommCoprod`. -/
@[to_additive /-- The sum `(g, g') ↦ φ g + ψ g'` of two smooth additive monoid morphisms with
commuting images, as a smooth additive monoid morphism out of the product: the smooth form of
`AddMonoidHom.noncommCoprod`. -/]
def noncommCoprod (φ : ContMDiffMonoidMorphism I I'' n G G'')
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'') (h : ∀ g g', Commute (φ g) (ψ g')) :
    ContMDiffMonoidMorphism (I.prod I') I'' n (G × G') G'' where
  toMonoidHom := φ.toMonoidHom.noncommCoprod ψ.toMonoidHom h
  contMDiff_toFun :=
    (φ.contMDiff_toFun.comp contMDiff_fst).mul (ψ.contMDiff_toFun.comp contMDiff_snd)

@[to_additive (attr := simp)]
theorem noncommCoprod_apply (φ : ContMDiffMonoidMorphism I I'' n G G'')
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'') (h : ∀ g g', Commute (φ g) (ψ g'))
    (p : G × G') : φ.noncommCoprod ψ h p = φ p.1 * ψ p.2 :=
  (rfl)

@[to_additive (attr := simp)]
theorem toMonoidHom_noncommCoprod (φ : ContMDiffMonoidMorphism I I'' n G G'')
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'') (h : ∀ g g', Commute (φ g) (ψ g')) :
    (φ.noncommCoprod ψ h).toMonoidHom = φ.toMonoidHom.noncommCoprod ψ.toMonoidHom h :=
  (rfl)

@[to_additive (attr := simp)]
theorem noncommCoprod_comp_inl (φ : ContMDiffMonoidMorphism I I'' n G G'')
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'') (h : ∀ g g', Commute (φ g) (ψ g')) :
    (φ.noncommCoprod ψ h).comp inl = φ :=
  DFunLike.ext _ _ fun g ↦ by
    simp only [coe_comp, Function.comp_apply, coe_inl, noncommCoprod_apply, map_one, mul_one]

@[to_additive (attr := simp)]
theorem noncommCoprod_comp_inr (φ : ContMDiffMonoidMorphism I I'' n G G'')
    (ψ : ContMDiffMonoidMorphism I' I'' n G' G'') (h : ∀ g g', Commute (φ g) (ψ g')) :
    (φ.noncommCoprod ψ h).comp inr = ψ :=
  DFunLike.ext _ _ fun g' ↦ by
    simp only [coe_comp, Function.comp_apply, coe_inr, noncommCoprod_apply, map_one, one_mul]

end NoncommCoprod

section Conj

variable {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [Group K] [ContMDiffMul I' n K]

/-- The conjugate `x ↦ g * φ x * g⁻¹` of a smooth monoid morphism `φ` by an element `g` of its
target. -/
def conj (φ : ContMDiffMonoidMorphism I I' n G K) (g : K) : ContMDiffMonoidMorphism I I' n G K where
  toMonoidHom := (MulAut.conj g).toMonoidHom.comp φ.toMonoidHom
  contMDiff_toFun := (contMDiff_const.mul φ.contMDiff_toFun).mul contMDiff_const

@[simp]
theorem conj_apply (φ : ContMDiffMonoidMorphism I I' n G K) (g : K) (x : G) :
    φ.conj g x = g * φ x * g⁻¹ :=
  (rfl)

end Conj

end ContMDiffMonoidMorphism

namespace ContMDiffMonoidMorphism

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {A : Type*} [NormedRing A] [NormedSpace 𝕜 A] [CompleteSpace A]

/-- The inclusion `Units.val : Aˣ → A` (`Units.coeHom A`) as a `C^n` monoid morphism. -/
def unitsCoeHom : ContMDiffMonoidMorphism 𝓘(𝕜, A) 𝓘(𝕜, A) n Aˣ A where
  toMonoidHom := Units.coeHom A
  contMDiff_toFun := contMDiff_isOpenEmbedding Units.isOpenEmbedding_val

/-- The underlying monoid homomorphism of `unitsCoeHom` is `Units.coeHom A`. -/
@[simp]
theorem toMonoidHom_unitsCoeHom :
    (unitsCoeHom (𝕜 := 𝕜) (n := n) (A := A)).toMonoidHom = Units.coeHom A :=
  (rfl)

/-- Coercing `unitsCoeHom` as a function recovers `Units.val`. -/
@[simp]
theorem coe_unitsCoeHom :
    ⇑(unitsCoeHom (𝕜 := 𝕜) (n := n) (A := A)) = Units.val :=
  (rfl)

/-- Any `C^n` monoid morphism from a group `G` into a complete normed ring `A` lifts to a `C^n`
monoid morphism into the group of units `Aˣ`. -/
def toHomUnits (f : ContMDiffMonoidMorphism I 𝓘(𝕜, A) n G A) :
    ContMDiffMonoidMorphism I 𝓘(𝕜, A) n G Aˣ where
  toMonoidHom := f.toMonoidHom.toHomUnits
  contMDiff_toFun :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val f.contMDiff_toFun

/-- The underlying monoid homomorphism of `f.toHomUnits` is `f.toMonoidHom.toHomUnits`. -/
@[simp]
theorem toMonoidHom_toHomUnits (f : ContMDiffMonoidMorphism I 𝓘(𝕜, A) n G A) :
    f.toHomUnits.toMonoidHom = f.toMonoidHom.toHomUnits :=
  (rfl)

/-- Coercing `f.toHomUnits g` back to `A` recovers `f g`. -/
@[simp]
theorem coe_toHomUnits (f : ContMDiffMonoidMorphism I 𝓘(𝕜, A) n G A) (g : G) :
    ((f.toHomUnits g : Aˣ) : A) = f g :=
  (rfl)

/-- Composing `unitsCoeHom` with the lifted morphism `f.toHomUnits` recovers `f`. -/
@[simp]
theorem unitsCoeHom_comp_toHomUnits (f : ContMDiffMonoidMorphism I 𝓘(𝕜, A) n G A) :
    (unitsCoeHom (𝕜 := 𝕜) (n := n) (A := A)).comp f.toHomUnits = f := by
  apply DFunLike.coe_injective
  funext g
  simp only [coe_comp, Function.comp_apply, coe_unitsCoeHom, coe_toHomUnits]

/-- Lifting the composition of `unitsCoeHom` with `g : G → Aˣ` recovers `g`. -/
@[simp]
theorem toHomUnits_unitsCoeHom_comp (g : ContMDiffMonoidMorphism I 𝓘(𝕜, A) n G Aˣ) :
    ((unitsCoeHom (𝕜 := 𝕜) (n := n) (A := A)).comp g).toHomUnits = g := by
  apply DFunLike.coe_injective
  funext x
  apply Units.ext
  simp only [coe_toHomUnits, coe_comp, Function.comp_apply, coe_unitsCoeHom]

/-- Uniqueness of the smooth lift to `Aˣ`: a smooth morphism `g` into `Aˣ` equals `f.toHomUnits`
if and only if composing with `unitsCoeHom` yields `f`. -/
theorem eq_toHomUnits_iff (f : ContMDiffMonoidMorphism I 𝓘(𝕜, A) n G A)
    (g : ContMDiffMonoidMorphism I 𝓘(𝕜, A) n G Aˣ) :
    g = f.toHomUnits ↔ (unitsCoeHom (𝕜 := 𝕜) (n := n) (A := A)).comp g = f := by
  constructor
  · rintro rfl
    exact unitsCoeHom_comp_toHomUnits f
  · rintro rfl
    exact (toHomUnits_unitsCoeHom_comp g).symm

end ContMDiffMonoidMorphism

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {G' : Type*} [Mul G'] [TopologicalSpace G'] [ChartedSpace H' G']
  {F : Type*} [FunLike F G G'] [MulHomClass F G G']
  {n : ℕ∞ω} [ContMDiffConstSMul I n G G] [ContMDiffConstSMul I' n G' G']

/-- A multiplicative map from a group that is `C^n` at one point is `C^n` everywhere.

This is a smooth generalization of Mathlib's `continuous_of_continuousAt_one`, with regularity
assumed at an arbitrary basepoint.

The map need not preserve an identity. Only the individual left translations on the source
and target must be `C^n`, as expressed by `ContMDiffConstSMul` for multiplication acting on
itself. In particular, smooth multiplication suffices; smooth inversion is not required. -/
@[to_additive
  /-- An additive map from an additive group that is `C^n` at one point is `C^n` everywhere.

  This is a smooth generalization of Mathlib's `continuous_of_continuousAt_zero`, with regularity
  assumed at an arbitrary basepoint.

  The map need not preserve a zero. Only the individual left translations on the source
  and target must be `C^n`, as expressed by `ContMDiffConstVAdd` for addition acting on
  itself. In particular, smooth addition suffices; smooth negation is not required. -/]
theorem contMDiff_of_contMDiffAt_mulHom (f : F) {a : G}
    (hf : ContMDiffAt I I' n f a) : ContMDiff I I' n f := by
  intro x
  have hcomp := hf.comp_of_eq ((contMDiff_const_smul (a * x⁻¹)).contMDiffAt (x := x))
    (by simp [mul_assoc])
  have hmul := hcomp.const_smul (f (x * a⁻¹))
  convert hmul using 1
  funext y
  simp [Function.comp_def, smul_eq_mul, ← map_mul, mul_assoc]

section ListProd

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Monoid G] [ContMDiffMul I n G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- A pointwise product of `C^n` maps into a monoid with `C^n` multiplication, taken in the order
of a list, is `C^n`. This is the smooth counterpart of `continuous_list_prod`, and needs no
commutativity. -/
@[to_additive /-- A pointwise sum of `C^n` maps into an additive monoid with `C^n` addition,
taken in the order of a list, is `C^n`. -/]
theorem contMDiff_list_prod {ι : Type*} {f : ι → M → G} (l : List ι)
    (h : ∀ i ∈ l, ContMDiff J I n (f i)) :
    ContMDiff J I n fun x ↦ (l.map fun i ↦ f i x).prod := by
  induction l with
  | nil => simpa using contMDiff_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun i hi ↦ h i (List.mem_cons_of_mem a hi))

end ListProd

end TauCeti
