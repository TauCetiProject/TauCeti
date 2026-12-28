/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rep

/-!
# Objects of `Ell/B` which are flat over `Ell/B`

An object `V` of `Ell/B` is *flat over `Ell/B`* (`EllObj.IsFlat`) if every object `X` of `Ell/B` has
a product with `V` whose projection to `X` is flat on bases. If `V` represents a moduli problem `𝒬`,
this product is the base change of `X = (E/S)` to the representing scheme `𝒬_{E/S}`, so `V` is flat
over `Ell/B` as soon as `𝒬` is (`ModuliProblem.RelRepData.HasProperty.isFlat`). In particular the
objects over which Katz and Mazur test quotients of moduli problems, those representing étale
surjective moduli problems, are flat over `Ell/B`.

For a flat object `V`, `EllObj.IsFlat.prod` is a chosen product with an object `X`, with projections
`EllObj.IsFlat.fst` and `EllObj.IsFlat.snd`; the product of two flat objects is flat
(`EllObj.IsFlat.isFlat_prod`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.3 and 7.1.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

namespace EllObj

/-- An object `V` of `Ell/B` is **flat over `Ell/B`** if every object `X` has a product with `V` in
`Ell/B` whose projection to `X` is flat on bases. -/
def IsFlat (V : EllObj B) : Prop :=
  ∀ X : EllObj B, ∃ (W : EllObj B) (p : W ⟶ X) (a : W ⟶ V),
    Nonempty (IsLimit (BinaryFan.mk p a)) ∧ Flat p.base

/-- An object `V` is flat over `Ell/B` if and only if every object `X` has a product with `V` whose
projection to `X` is flat on bases. -/
theorem isFlat_iff {V : EllObj B} : V.IsFlat ↔ ∀ X : EllObj B, ∃ (W : EllObj B) (p : W ⟶ X)
    (a : W ⟶ V), Nonempty (IsLimit (BinaryFan.mk p a)) ∧ Flat p.base :=
  Iff.rfl

namespace IsFlat

variable {V : EllObj B} (hV : V.IsFlat) (X : EllObj B)

/-- A chosen product of `X` and an object `V` flat over `Ell/B`, with flat projection to `X`. -/
noncomputable def prod : EllObj B := (hV X).choose

/-- The projection of `hV.prod X` to `X`. -/
noncomputable def fst : hV.prod X ⟶ X := (hV X).choose_spec.choose

/-- The projection of `hV.prod X` to `V`. -/
noncomputable def snd : hV.prod X ⟶ V := (hV X).choose_spec.choose_spec.choose

/-- `hV.prod X` is the product of `X` and `V`. -/
noncomputable def isLimit : IsLimit (BinaryFan.mk (hV.fst X) (hV.snd X)) :=
  (hV X).choose_spec.choose_spec.choose_spec.1.some

/-- The projection of `hV.prod X` to `X` is flat on bases. -/
instance flat_fst_base : Flat (hV.fst X).base := (hV X).choose_spec.choose_spec.choose_spec.2

variable {X}

/-- The arrow to `hV.prod X` with components `f` and `a`. -/
noncomputable def lift {Y : EllObj B} (f : Y ⟶ X) (a : Y ⟶ V) : Y ⟶ hV.prod X :=
  (hV.isLimit X).lift (BinaryFan.mk f a)

/-- The first component of `hV.lift f a` is `f`. -/
@[reassoc (attr := simp)]
theorem lift_fst {Y : EllObj B} (f : Y ⟶ X) (a : Y ⟶ V) : hV.lift f a ≫ hV.fst X = f :=
  (hV.isLimit X).fac _ ⟨.left⟩

/-- The second component of `hV.lift f a` is `a`. -/
@[reassoc (attr := simp)]
theorem lift_snd {Y : EllObj B} (f : Y ⟶ X) (a : Y ⟶ V) : hV.lift f a ≫ hV.snd X = a :=
  (hV.isLimit X).fac _ ⟨.right⟩

/-- Two arrows to `hV.prod X` with the same components are equal. -/
theorem hom_ext {Y : EllObj B} {f g : Y ⟶ hV.prod X} (h₁ : f ≫ hV.fst X = g ≫ hV.fst X)
    (h₂ : f ≫ hV.snd X = g ≫ hV.snd X) : f = g :=
  BinaryFan.IsLimit.hom_ext (hV.isLimit X) h₁ h₂

/-- The product of two objects flat over `Ell/B` is flat over `Ell/B`. -/
theorem isFlat_prod {V' : EllObj B} (hV' : V'.IsFlat) : (hV.prod V').IsFlat := fun X ↦ by
  refine ⟨hV.prod (hV'.prod X), hV.fst _ ≫ hV'.fst X,
    hV.lift (hV.fst _ ≫ hV'.snd X) (hV.snd _),
    ⟨BinaryFan.isLimitMk
      (fun s ↦ hV.lift (hV'.lift s.fst (s.snd ≫ hV.fst _)) (s.snd ≫ hV.snd _))
      (fun s ↦ by simp) (fun s ↦ hV.hom_ext (by simp) (by simp))
      fun s m h₁ h₂ ↦ hV.hom_ext (hV'.hom_ext (by simp [← h₁]) (by simp [← h₂])) (by simp [← h₂])⟩,
    ?_⟩
  rw [comp_base]
  infer_instance

end IsFlat

end EllObj

namespace ModuliProblem

/-- **An object representing a flat moduli problem is flat over `Ell/B`.** If `𝒬` is represented by
`V`, the product of `X = (E/S)` with `V` is the base change of `E` to `𝒬_{E/S}`, since an arrow to
`V` is a `𝒬`-structure. -/
theorem RelRepData.HasProperty.isFlat {Q : ModuliProblem B} {D : Q.RelRepData}
    (hD : D.HasProperty @Flat) {V : EllObj B} (R : Q.RepresentableBy V) : V.IsFlat := fun X ↦ by
  refine ⟨_, X.baseChangeFunctorHom (D.rep X), R.homEquiv.symm (D.universal X),
    ⟨BinaryFan.isLimitMk (fun s ↦ D.classify s.fst (R.homEquiv s.snd)) (fun s ↦ by simp)
      (fun s ↦ R.homEquiv.injective ?_) fun s m h₁ h₂ ↦ D.hom_ext_universal (by simp [h₁]) ?_⟩, ?_⟩
  · rw [R.homEquiv_comp, Equiv.apply_symm_apply, D.map_classify_universal]
  · rw [D.map_classify_universal, ← h₂, R.homEquiv_comp, Equiv.apply_symm_apply]
  · rw [EllObj.baseChangeFunctorHom_base]
    exact D.hasProperty_iff.mp hD X

end ModuliProblem

end TauCeti.AlgebraicGeometry
