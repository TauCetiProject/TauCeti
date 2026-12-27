/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.RingTheory.DiscreteValuationRing.TamelyRamified

import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.DiscreteValuationRing.BaseChange.TamelyRamified
import TauCeti.RingTheory.DiscreteValuationRing.BaseChange.Unramified

/-!
# Unramified and tamely ramified covers in codimension one

Let `X` be a scheme, `U ⊆ X` an open subscheme and `f : Y ⟶ U` a morphism, typically a finite
étale cover of `U`. Following Stacks, Section 58.31, `Y` is *unramified* (resp. *tamely
ramified*) *over `X` in codimension one* if for every codimension-one point `ξ ∉ U` of `X` the
generic fibre of `Y` over `Spec 𝒪_{X,ξ}` is unramified (resp. tamely ramified) with respect to
`𝒪_{X,ξ}`, in the sense of `TauCeti.Algebra.IsUnramifiedWRT` (resp.
`TauCeti.Algebra.IsTamelyRamifiedWRT`).

Stacks writes the generic fibre as `Y ×_U Spec K_ξ = Spec L_ξ`, where `K_ξ` is the fraction field
of the discrete valuation ring `𝒪_{X,ξ}`, and asks the condition of each field factor of the
finite separable `K_ξ`-algebra `L_ξ`. Here the condition is stated pointwise. The points of
`Spec 𝒪_{X,ξ}` map bijectively onto the generizations of `ξ`; for a discrete valuation ring the
only one other than `ξ` is the image `η` of the generic point, and `κ(η)` is `K_ξ`
(`TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes`). The field
factors of `L_ξ` are the residue fields `κ(y)` of the points `y` of `Y` over `η`, as
`𝒪_{X,ξ}`-algebras through `𝒪_{X,ξ} ⟶ κ(η) ⟶ κ(y)`. So the definitions ask, for every `y : Y`
whose image in `X` generizes `ξ`, that `κ(y)` be unramified (resp. tamely ramified) with respect
to `𝒪_{X,ξ}`. Since `ξ ∉ U`, such an image is never `ξ` itself.

Hypotheses such as `X` locally Noetherian, `U` dense, `f` finite étale and `𝒪_{X,ξ}` a discrete
valuation ring are carried by the statements that use them, not by the definitions.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsUnramifiedInCodimOne f`: `f : Y ⟶ U` is unramified over `X`
  in codimension one.
* `AlgebraicGeometry.Scheme.Hom.IsTamelyRamifiedInCodimOne f`: `f : Y ⟶ U` is tamely ramified
  over `X` in codimension one.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsUnramifiedInCodimOne.isTamelyRamifiedInCodimOne`: unramified
  in codimension one implies tamely ramified in codimension one.
* `AlgebraicGeometry.Scheme.Hom.isUnramifiedInCodimOne_of_isOpenImmersion`: if the codimension
  one points outside `U` have regular local rings, every open subscheme of `U`, for instance the
  trivial cover `𝟙 U`, is unramified over `X` in codimension one.
* `AlgebraicGeometry.Scheme.Hom.IsUnramifiedInCodimOne.of_comp`: if the codimension
  one points outside `U` have regular local rings and `f` is locally quasi-finite, being unramified
  in codimension one descends to `f` along a surjection `Z ⟶ Y`; in particular it is then invariant
  under isomorphisms of covers.
* `AlgebraicGeometry.Scheme.Hom.IsUnramifiedInCodimOne.baseChange` and
  `AlgebraicGeometry.Scheme.Hom.IsTamelyRamifiedInCodimOne.baseChange`: being unramified, resp.
  tamely ramified, in codimension one is stable under base change along `g : X' ⟶ X`, if `g` maps
  the codimension-one points of `X'` outside `g⁻¹ U` to codimension-one points of `X`, and the
  local rings at these points are discrete valuation rings (Stacks, Lemma 58.31.1 (0EYD)).

The base change theorems reduce to the base change of unramified, resp. tamely ramified,
extensions of discrete valuation rings, `TauCeti.Algebra.IsUnramifiedWRT.baseChange` and
`TauCeti.Algebra.IsTamelyRamifiedWRT.baseChange` (Stacks, Lemma 15.116.9 (0EXY)):
for a point `y'` of the base change over `y ∈ Y`, the residue field `κ(y')` is a quotient of
`κ(x') ⊗[κ(x)] κ(y)`, where `x` and `x'` are the images of `y` and `y'` in `X` and `X'`
(`AlgebraicGeometry.Scheme.Pullback.closure_range_residueFieldMap_eq_top`). Because the
definitions are pointwise, Stacks' hypotheses that `X` and `X'` are locally Noetherian and that
`g⁻¹ U` is dense are not needed.

## References

* [Stacks Project, Section 58.31](https://stacks.math.columbia.edu/tag/0BSE), the definitions
  preceding Lemma 58.31.1, and [Lemma 58.31.1](https://stacks.math.columbia.edu/tag/0EYD).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} {U : X.Opens} (f : Y ⟶ U)

/-- `f : Y ⟶ U` is **unramified over `X` in codimension one**: for every codimension-one point `ξ`
of `X` outside `U` and every point `y` of `Y` whose image in `X` generizes `ξ`, the residue field
`κ(y)` is unramified with respect to `𝒪_{X,ξ}`, as an algebra through `𝒪_{X,ξ} ⟶ κ(f y) ⟶ κ(y)`.
For `f` finite étale and `𝒪_{X,ξ}` a discrete valuation ring, these residue fields are the field
factors of the generic fibre `L_ξ` of `Y` over `Spec 𝒪_{X,ξ}`. -/
@[stacks 0BSE "unramified over `X` in codimension one, stated on residue fields of points"]
def IsUnramifiedInCodimOne : Prop :=
  ∀ ξ : CodimensionOnePoint X, (ξ : X) ∉ U → ∀ (y : Y) (h : (f ≫ U.ι) y ⤳ ξ),
    letI := (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
      (f ≫ U.ι).residueFieldMap y).hom.toAlgebra
    TauCeti.Algebra.IsUnramifiedWRT (X.presheaf.stalk ξ) (Y.residueField y)

/-- `f : Y ⟶ U` is **tamely ramified over `X` in codimension one**: for every codimension-one point
`ξ` of `X` outside `U` and every point `y` of `Y` whose image in `X` generizes `ξ`, the residue
field `κ(y)` is tamely ramified with respect to `𝒪_{X,ξ}`, as an algebra through
`𝒪_{X,ξ} ⟶ κ(f y) ⟶ κ(y)`. For `f` finite étale and `𝒪_{X,ξ}` a discrete valuation ring, these
residue fields are the field factors of the generic fibre `L_ξ` of `Y` over `Spec 𝒪_{X,ξ}`. -/
@[stacks 0BSE "tamely ramified over `X` in codimension one, stated on residue fields of points"]
def IsTamelyRamifiedInCodimOne : Prop :=
  ∀ ξ : CodimensionOnePoint X, (ξ : X) ∉ U → ∀ (y : Y) (h : (f ≫ U.ι) y ⤳ ξ),
    letI := (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
      (f ≫ U.ι).residueFieldMap y).hom.toAlgebra
    TauCeti.Algebra.IsTamelyRamifiedWRT (X.presheaf.stalk ξ) (Y.residueField y)

/-- Unfolds `IsUnramifiedInCodimOne` to its condition on the residue fields of points. -/
theorem isUnramifiedInCodimOne_def :
    f.IsUnramifiedInCodimOne ↔
      ∀ ξ : CodimensionOnePoint X, (ξ : X) ∉ U → ∀ (y : Y) (h : (f ≫ U.ι) y ⤳ ξ),
        letI := (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
          (f ≫ U.ι).residueFieldMap y).hom.toAlgebra
        TauCeti.Algebra.IsUnramifiedWRT (X.presheaf.stalk ξ) (Y.residueField y) :=
  Iff.rfl

/-- Unfolds `IsTamelyRamifiedInCodimOne` to its condition on the residue fields of points. -/
theorem isTamelyRamifiedInCodimOne_def :
    f.IsTamelyRamifiedInCodimOne ↔
      ∀ ξ : CodimensionOnePoint X, (ξ : X) ∉ U → ∀ (y : Y) (h : (f ≫ U.ι) y ⤳ ξ),
        letI := (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
          (f ≫ U.ι).residueFieldMap y).hom.toAlgebra
        TauCeti.Algebra.IsTamelyRamifiedWRT (X.presheaf.stalk ξ) (Y.residueField y) :=
  Iff.rfl

variable {f}

/-- A cover unramified over `X` in codimension one is tamely ramified over `X` in codimension
one. -/
theorem IsUnramifiedInCodimOne.isTamelyRamifiedInCodimOne (hf : f.IsUnramifiedInCodimOne) :
    f.IsTamelyRamifiedInCodimOne := fun ξ hξ y h ↦
  letI := (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
    (f ≫ U.ι).residueFieldMap y).hom.toAlgebra
  (hf ξ hξ y h).isTamelyRamifiedWRT

/-- If the local rings of `X` at the codimension-one points outside `U` are regular, so discrete
valuation rings, then an open immersion into `U`, for instance the trivial cover `𝟙 U`, is
unramified over `X` in codimension one: each residue field `κ(y)` is the fraction field `K_ξ`. -/
theorem isUnramifiedInCodimOne_of_isOpenImmersion [IsOpenImmersion f]
    (hX : ∀ ξ : CodimensionOnePoint X, (ξ : X) ∉ U → IsRegularLocalRing (X.presheaf.stalk ξ)) :
    f.IsUnramifiedInCodimOne := by
  intro ξ hξ y h
  have := hX ξ hξ
  have hne : (f ≫ U.ι) y ≠ ξ := fun he ↦ hξ (he ▸ (f y).property)
  -- The residue field at the image of `y` is the fraction field of `𝒪_{X,ξ}`.
  let := (X.presheaf.stalkSpecializes h ≫ X.residue _).hom.toAlgebra
  have := Scheme.isFractionRing_residueField_of_specializes h hne
  -- An open immersion induces an isomorphism of residue fields.
  let := (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
    (f ≫ U.ι).residueFieldMap y).hom.toAlgebra
  have : IsFractionRing (X.presheaf.stalk ξ) (Y.residueField y) :=
    IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofCommutes
      (e := (asIso ((f ≫ U.ι).residueFieldMap y)).commRingCatIsoToRingEquiv) fun _ ↦ rfl)
  exact TauCeti.Algebra.isUnramifiedWRT_of_isFractionRing _ _

/-- **Descent of unramifiedness in codimension one along a surjection.** Suppose that the
codimension-one points of `X` outside `U` have regular local rings and that `f : Y ⟶ U` is locally
quasi-finite, so that its residue field extensions are finite. If `p : Z ⟶ Y` is surjective and
`p ≫ f : Z ⟶ U` is unramified over `X` in codimension one, then so is `f`. For `p` an isomorphism,
this says that being unramified in codimension one depends only on the isomorphism class of the
cover. -/
theorem IsUnramifiedInCodimOne.of_comp {Z : Scheme.{u}} (p : Z ⟶ Y) [Surjective p]
    [LocallyQuasiFinite f]
    (hX : ∀ ξ : CodimensionOnePoint X, (ξ : X) ∉ U → IsRegularLocalRing (X.presheaf.stalk ξ))
    (h : (p ≫ f).IsUnramifiedInCodimOne) : f.IsUnramifiedInCodimOne := by
  intro ξ hξ y hy
  obtain ⟨z, rfl⟩ := p.surjective y
  have := hX ξ hξ
  have hne : (f ≫ U.ι) (p z) ≠ ξ := fun he ↦ hξ (he ▸ (f (p z)).property)
  let A := X.presheaf.stalk ξ
  let K := X.residueField ((f ≫ U.ι) (p z))
  let : Algebra A K := (X.presheaf.stalkSpecializes hy ≫ X.residue _).hom.toAlgebra
  have : IsFractionRing A K := Scheme.isFractionRing_residueField_of_specializes hy hne
  let : Algebra K (Y.residueField (p z)) := ((f ≫ U.ι).residueFieldMap (p z)).hom.toAlgebra
  let : Algebra A (Y.residueField (p z)) := (X.presheaf.stalkSpecializes hy ≫ X.residue _ ≫
    (f ≫ U.ι).residueFieldMap (p z)).hom.toAlgebra
  let : Algebra (Y.residueField (p z)) (Z.residueField z) := (p.residueFieldMap z).hom.toAlgebra
  -- The point of `X` below `z` through `p ≫ f` is the point below `p z` through `f`. The residue
  -- fields at the two are identified along this equation.
  have hpz : ((p ≫ f) ≫ U.ι) z = (f ≫ U.ι) (p z) := by
    rw [Category.assoc, Scheme.Hom.comp_apply p]
  have hz : ((p ≫ f) ≫ U.ι) z ⤳ ξ := by rwa [hpz]
  let : Algebra A (Z.residueField z) := (X.presheaf.stalkSpecializes hz ≫ X.residue _ ≫
    ((p ≫ f) ≫ U.ι).residueFieldMap z).hom.toAlgebra
  have : IsScalarTower A K (Y.residueField (p z)) := .of_algebraMap_eq fun _ ↦ rfl
  have hcomp : (X.residueFieldCongr hpz).inv ≫ ((p ≫ f) ≫ U.ι).residueFieldMap z =
      (f ≫ U.ι).residueFieldMap (p z) ≫ p.residueFieldMap z := by
    rw [residueFieldCongr_inv_residueFieldMap_congr (Category.assoc p f U.ι) hpz
      (Scheme.Hom.comp_apply p (f ≫ U.ι) z),
      residueFieldCongr_inv_residueFieldMap_comp p (f ≫ U.ι) rfl rfl]
    simp
  have hmap : X.presheaf.stalkSpecializes hz ≫ X.residue _ ≫
        ((p ≫ f) ≫ U.ι).residueFieldMap z =
      (X.presheaf.stalkSpecializes hy ≫ X.residue _ ≫ (f ≫ U.ι).residueFieldMap (p z)) ≫
        p.residueFieldMap z := by
    have hres {x x' : X} (e : x = x') (hx : x ⤳ ξ) (hx' : x' ⤳ ξ) :
        X.presheaf.stalkSpecializes hx' ≫ X.residue x' ≫ (X.residueFieldCongr e).inv =
          X.presheaf.stalkSpecializes hx ≫ X.residue x := by
      subst e
      simp
    rw [Category.assoc (X.presheaf.stalkSpecializes hy), Category.assoc (X.residue _), ← hcomp,
      ← reassoc_of% hres hpz hz hy]
  have : IsScalarTower A (Y.residueField (p z)) (Z.residueField z) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hmap)
  have : FiniteDimensional K (Y.residueField (p z)) := Scheme.Hom.finite_residueField (f ≫ U.ι) _
  exact TauCeti.Algebra.IsUnramifiedWRT.tower_bot (K := K) (h ξ hξ z hz)

variable {X' : Scheme.{u}} (g : X' ⟶ X)

/-- The fibre square of a base change commutes. -/
private lemma fst_comp_comp_eq {X' : Scheme.{u}} (g : X' ⟶ X) :
    pullback.fst f (g ∣_ U) ≫ f ≫ U.ι = pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι ≫ g := by
  rw [pullback.condition_assoc, morphismRestrict_ι]

/-- The fibre square of a base change commutes on points. -/
private lemma fst_apply_eq_snd_apply {X' : Scheme.{u}} {g : X' ⟶ X}
    (y' : (pullback f (g ∣_ U) : Scheme.{u})) :
    (f ≫ U.ι) (pullback.fst f (g ∣_ U) y') = g ((pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι) y') := by
  exact congr($(fst_comp_comp_eq (f := f) g) y')

/-- The two ways around the residue fields of the fibre square of a base change agree. -/
private lemma residueFieldMap_fst_comp_eq {X' : Scheme.{u}} {g : X' ⟶ X}
    {y' : (pullback f (g ∣_ U) : Scheme.{u})}
    (hx : (f ≫ U.ι) (pullback.fst f (g ∣_ U) y') =
      g ((pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι) y')) :
    (f ≫ U.ι).residueFieldMap (pullback.fst f (g ∣_ U) y') ≫
        (pullback.fst f (g ∣_ U)).residueFieldMap y' =
      ((X.residueFieldCongr hx).hom ≫ g.residueFieldMap _) ≫
        (pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι).residueFieldMap y' := by
  rw [← Scheme.residueFieldMap_comp, Category.assoc, ← Scheme.residueFieldMap_comp,
    Scheme.Hom.residueFieldMap_congr (fst_comp_comp_eq (f := f) g)]
  -- The two sides differ only by associativity of composition, which holds definitionally.
  rfl

/-- Let `P` be a property of algebras `L` over a discrete valuation ring `A` that passes to the
factors of `K' ⊗[K] L`, in the form of `TauCeti.Algebra.IsUnramifiedWRT.baseChange`. If `P` holds
of the residue field of every point of `Y` over a generization of a codimension-one point `ξ ∉ U`
of `X`, as an algebra over `𝒪_{X,ξ}`, then the same holds for the base change of `f` along `g`,
under the hypotheses of Stacks, Lemma 58.31.1. This is the common part of the unramified and tame
cases of that lemma. -/
private theorem forall_residueField_baseChange
    (P : ∀ (A L : Type u) [CommRing A] [IsLocalRing A] [Field L] [Algebra A L], Prop)
    (hP : ∀ {A K L A' K' L' : Type u}
      [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Algebra A K]
      [IsFractionRing A K] [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
      [FiniteDimensional K L] [Algebra.IsSeparable K L]
      [CommRing A'] [IsDomain A'] [IsDiscreteValuationRing A'] [Field K'] [Algebra A' K']
      [IsFractionRing A' K'] [Algebra A A'] [Algebra A K'] [Algebra K K'] [IsScalarTower A A' K']
      [IsScalarTower A K K'] [Field L'] [Algebra K' L'] [Algebra A' L'] [IsScalarTower A' K' L'],
      P A L → ∀ φ : K' ⊗[K] L →ₐ[K'] L', Function.Surjective φ → P A' L')
    [FormallyUnramified f] [LocallyOfFiniteType f]
    (hf : ∀ ξ : CodimensionOnePoint X, (ξ : X) ∉ U → ∀ (y : Y) (h : (f ≫ U.ι) y ⤳ ξ),
      letI := (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫
        (f ≫ U.ι).residueFieldMap y).hom.toAlgebra
      P (X.presheaf.stalk ξ) (Y.residueField y))
    (hg : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U → Order.coheight (g ξ') = 1)
    (hX : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U →
      IsRegularLocalRing (X.presheaf.stalk (g ξ')))
    (hX' : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U →
      IsRegularLocalRing (X'.presheaf.stalk ξ'))
    (ξ' : CodimensionOnePoint X') (hξ' : (ξ' : X') ∉ g ⁻¹ᵁ U)
    (y' : (pullback f (g ∣_ U) : Scheme.{u}))
    (h' : (pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι) y' ⤳ ξ') :
    letI := (X'.presheaf.stalkSpecializes h' ≫ X'.residue _ ≫
      (pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι).residueFieldMap y').hom.toAlgebra
    P (X'.presheaf.stalk ξ') ((pullback f (g ∣_ U) : Scheme.{u}).residueField y') := by
  -- Let `y'` lie over `y ∈ Y`, with images `x ∈ X` and `x' ∈ X'`, and `x' ⤳ ξ'`. With
  -- `A = 𝒪_{X,g ξ'}`, `K = κ(x)`, `L = κ(y)` and `A' = 𝒪_{X',ξ'}`, `K' = κ(x')`, `L' = κ(y')`,
  -- the field `L` satisfies `P` over `A` by assumption, and `L'` is a quotient of `K' ⊗[K] L`,
  -- so `hP` applies.
  let ξ : CodimensionOnePoint X := ⟨g ξ', hg ξ' hξ'⟩
  set y := pullback.fst f (g ∣_ U) y'
  set x' := (pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι) y'
  have hx : (f ≫ U.ι) y = g x' := fst_apply_eq_snd_apply y'
  have h : (f ≫ U.ι) y ⤳ ξ := hx ▸ h'.map g.continuous
  have := hX ξ' hξ'
  have := hX' ξ' hξ'
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk ξ
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk ξ'
  set K := X.residueField ((f ≫ U.ι) y)
  set L := Y.residueField y
  set K' := X'.residueField x'
  set L' := (pullback f (g ∣_ U)).residueField y'
  -- The fields `K ⊆ L` over `A`, with the algebra structure of `hf`.
  let : Algebra (X.presheaf.stalk ξ) K :=
    (X.presheaf.stalkSpecializes h ≫ X.residue _).hom.toAlgebra
  let : Algebra K L := ((f ≫ U.ι).residueFieldMap y).hom.toAlgebra
  let : Algebra (X.presheaf.stalk ξ) L :=
    (X.presheaf.stalkSpecializes h ≫ X.residue _ ≫ (f ≫ U.ι).residueFieldMap y).hom.toAlgebra
  have : IsScalarTower (X.presheaf.stalk ξ) K L := .of_algebraMap_eq fun _ ↦ rfl
  have hξU : (ξ : X) ∉ U := by simpa [ξ] using hξ'
  have hne : (f ≫ U.ι) y ≠ ξ := fun e ↦ hξU (e ▸ (f y).property)
  have := Scheme.isFractionRing_residueField_of_specializes h hne
  have : FormallyUnramified (f ≫ U.ι) := MorphismProperty.comp_mem _ _ _ ‹_› inferInstance
  -- The fields `K' ⊆ L'` over `A'`, with the algebra structure of the conclusion.
  let : Algebra (X'.presheaf.stalk ξ') K' :=
    (X'.presheaf.stalkSpecializes h' ≫ X'.residue _).hom.toAlgebra
  let : Algebra K' L' :=
    ((pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι).residueFieldMap y').hom.toAlgebra
  let : Algebra (X'.presheaf.stalk ξ') L' := (X'.presheaf.stalkSpecializes h' ≫ X'.residue _ ≫
    (pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι).residueFieldMap y').hom.toAlgebra
  have : IsScalarTower (X'.presheaf.stalk ξ') K' L' := .of_algebraMap_eq fun _ ↦ rfl
  have := Scheme.isFractionRing_residueField_of_specializes h'
    (fun e ↦ hξ' (e ▸ (pullback.snd f (g ∣_ U) y').property) : x' ≠ ξ')
  -- The maps `A ⟶ A'` and `K ⟶ K'` induced by `g`, and their compatibility.
  let : Algebra (X.presheaf.stalk ξ) (X'.presheaf.stalk ξ') := (g.stalkMap ξ').hom.toAlgebra
  let : Algebra (X.presheaf.stalk ξ) K' :=
    (g.stalkMap ξ' ≫ X'.presheaf.stalkSpecializes h' ≫ X'.residue _).hom.toAlgebra
  let : Algebra K K' := ((X.residueFieldCongr hx).hom ≫ g.residueFieldMap x').hom.toAlgebra
  have : IsScalarTower (X.presheaf.stalk ξ) (X'.presheaf.stalk ξ') K' :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (X.presheaf.stalk ξ) K K' :=
    .of_algebraMap_eq' <| congrArg CommRingCat.Hom.hom <| Eq.symm <|
      g.stalkSpecializes_residue_residueFieldCongr_residueFieldMap hx h h'
  -- The map `K' ⊗[K] L ⟶ L'` given by the two projections of the fibre product.
  let : Algebra K L' := (((X.residueFieldCongr hx).hom ≫ g.residueFieldMap x') ≫
    (pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι).residueFieldMap y').hom.toAlgebra
  have : IsScalarTower K K' L' := .of_algebraMap_eq fun _ ↦ rfl
  let ψ : L →ₐ[K] L' :=
    { ((pullback.fst f (g ∣_ U)).residueFieldMap y').hom with
      commutes' := fun k ↦ ConcreteCategory.congr_hom (residueFieldMap_fst_comp_eq hx) k }
  -- It is surjective: its range contains the images of `κ(y)` and of `κ(x')`.
  have hφ : Function.Surjective (AlgHom.liftEquiv _ K' _ _ ψ) := by
    refine Scheme.Pullback.surjective_liftEquiv_residueFieldMap y'
      (RingHom.Finite.to_isIntegral (Scheme.Hom.finite_residueField f _)) ψ (fun _ ↦ rfl) ?_
    rintro _ ⟨z, rfl⟩
    -- Every residue field element of `g⁻¹ U` at `snd y'` comes from `κ(x')`, as `ι` is an open
    -- immersion, and the residue field map of `snd ≫ ι` is that of `snd` after that of `ι`.
    obtain ⟨k, rfl⟩ : ∃ k₀ : K', ((g ⁻¹ᵁ U).ι.residueFieldMap _) k₀ = z :=
      (ConcreteCategory.bijective_of_isIso ((g ⁻¹ᵁ U).ι.residueFieldMap _)).2 z
    have hk : (pullback.snd f (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι).residueFieldMap y' k =
        (pullback.snd f (g ∣_ U)).residueFieldMap y' ((g ⁻¹ᵁ U).ι.residueFieldMap _ k) := by
      rw [Scheme.residueFieldMap_comp]
      -- The point `(snd ≫ ι) y'` is `ι (snd y')` by definition, but `rw` cannot see it.
      rfl
    exact ⟨k, hk⟩
  exact hP (hf ξ hξU y h) _ hφ

/-- **Base change of covers unramified in codimension one.** Let `f : Y ⟶ U` be unramified over
`X` in codimension one, formally unramified and locally of finite type (for instance finite
étale), and let `g : X' ⟶ X` map each codimension-one point `ξ'` of `X'` outside `g⁻¹ U` to a
codimension-one point of `X`, with `𝒪_{X,g ξ'}` and `𝒪_{X',ξ'}` regular, so discrete valuation
rings. Then the base change `Y ×_U g⁻¹ U ⟶ g⁻¹ U` is unramified over `X'` in codimension one. -/
@[stacks 0EYD "unramified case"]
theorem IsUnramifiedInCodimOne.baseChange [FormallyUnramified f] [LocallyOfFiniteType f]
    (hf : f.IsUnramifiedInCodimOne)
    (hg : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U → Order.coheight (g ξ') = 1)
    (hX : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U →
      IsRegularLocalRing (X.presheaf.stalk (g ξ')))
    (hX' : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U →
      IsRegularLocalRing (X'.presheaf.stalk ξ')) :
    (pullback.snd f (g ∣_ U)).IsUnramifiedInCodimOne :=
  forall_residueField_baseChange (f := f) g
    (fun A L _ _ _ _ ↦ TauCeti.Algebra.IsUnramifiedWRT A L) (fun h ↦ h.baseChange) hf hg hX hX'

/-- **Base change of covers tamely ramified in codimension one.** Let `f : Y ⟶ U` be tamely
ramified over `X` in codimension one, formally unramified and locally of finite type (for instance
finite étale), and let `g : X' ⟶ X` map each codimension-one point `ξ'` of `X'` outside `g⁻¹ U` to
a codimension-one point of `X`, with `𝒪_{X,g ξ'}` and `𝒪_{X',ξ'}` regular, so discrete valuation
rings. Then the base change `Y ×_U g⁻¹ U ⟶ g⁻¹ U` is tamely ramified over `X'` in codimension
one. -/
@[stacks 0EYD "tame case"]
theorem IsTamelyRamifiedInCodimOne.baseChange [FormallyUnramified f] [LocallyOfFiniteType f]
    (hf : f.IsTamelyRamifiedInCodimOne)
    (hg : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U → Order.coheight (g ξ') = 1)
    (hX : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U →
      IsRegularLocalRing (X.presheaf.stalk (g ξ')))
    (hX' : ∀ ξ' : CodimensionOnePoint X', (ξ' : X') ∉ g ⁻¹ᵁ U →
      IsRegularLocalRing (X'.presheaf.stalk ξ')) :
    (pullback.snd f (g ∣_ U)).IsTamelyRamifiedInCodimOne :=
  forall_residueField_baseChange (f := f) g
    (fun A L _ _ _ _ ↦ TauCeti.Algebra.IsTamelyRamifiedWRT A L) (fun h ↦ h.baseChange) hf hg hX hX'

end AlgebraicGeometry.Scheme.Hom
