/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ExtendScalars
public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.NumberTheory.LocalField.Unramified.Completion

import TauCeti.Algebra.AlgebraicGroup.BaseChange.AutomorphismDescent
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# Extended pure inner twists of an affine group over a local field

Let `E` be a nonarchimedean local field, `E^{ur}` its maximal unramified extension, `Breve E` the
completion of `E^{ur}`, and `σ` the arithmetic Frobenius. Let `G` be an affine group over `E`. An
**extended pure inner twist** of `G` is a triple `(G', ψ, b)` of an affine group `G'` over `E`, an
isomorphism `ψ : G ≅ G'` over `E^{ur}`, and a point `b ∈ G(E^{ur})`, such that

`ψ⁻¹ ∘ σ(ψ) = Ad(b)`.

This relation implies that `b` is basic
(`TauCeti.ExtendedPureInnerTwist.isBasic_kottwitzClass`), so this is not a separate condition.

An isomorphism `(G'₁, ψ₁, b₁) ≅ (G'₂, ψ₂, b₂)` is a pair `(f, g)` of an isomorphism `f : G'₁ ≅ G'₂`
over `E` and a point `g ∈ G(Breve E)` with

`f ∘ ψ₁ = ψ₂ ∘ Ad(g)` over `Breve E` and `b₂ = g b₁ σ(g)⁻¹`.

The point `b` replaces the cocycle of a pure inner twist. A cocycle of the Galois group of
`E^{ur}/E` is determined by its value `b` at `σ`, and the values that occur satisfy
`b σ(b) ⋯ σ^(n-1)(b) = 1` for some `n > 0`. An extended pure inner twist does not require this
equation. For example, the unit group of a quaternion division algebra over `E` underlies an
extended pure inner twist of `GL₂`, but no pure inner twist.

The point `g` has coordinates in `Breve E` and not only in `E^{ur}`. For example, for `G = 𝔾ₘ` and a
unit `u` of the ring of integers of `E`, the equation `u = g σ(g)⁻¹` has a solution in `Breve E`,
but it has a solution in `E^{ur}` only if `u` is a root of unity.

Affine groups are represented by their coordinate Hopf algebras, so `ψ` and `f` are given by
coordinate maps in the opposite direction. The group `G` is arbitrary; for `G` connected reductive
these are the extended pure inner twists of the Langlands programme.

The groupoid structure and its interface are adapted from the formalization of pure inner twists in
`TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic`.

## Main definitions

* `TauCeti.ExtendedPureInnerTwist H`: the extended pure inner twists of the affine group with
  coordinate Hopf algebra `H`.
* `TauCeti.ExtendedPureInnerTwist.Hom`: isomorphisms of extended pure inner twists, with the
  groupoid structure on `TauCeti.ExtendedPureInnerTwist H`.
* `TauCeti.ExtendedPureInnerTwist.homOfPoint`: the isomorphism with a given point `g ∈ G(Breve E)`.
* `TauCeti.ExtendedPureInnerTwist.ofIsCentralPoint`: the extended pure inner twist `(G, id, b)` for
  a central point `b`.
* `TauCeti.ExtendedPureInnerTwist.trivial`: the trivial extended pure inner twist `(G, id, 1)`.

## Main results

* `TauCeti.ExtendedPureInnerTwist.hom_ext`: an isomorphism `(f, g)` is determined by `g`.
* `TauCeti.ExtendedPureInnerTwist.existsUnique_hom_point_eq`: every `g ∈ G(Breve E)` with
  `b₂ = g b₁ σ(g)⁻¹` is the point of exactly one isomorphism.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §2.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints MaxUnramifiedCompletion

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- An **extended pure inner twist** of the affine group `G` over the nonarchimedean local field `E`
with coordinate Hopf algebra `H`: a triple `(G', ψ, b)` of an affine group `G'` over `E`, an
isomorphism `ψ : G ≅ G'` over the maximal unramified extension `E^{ur}`, and a point `b` of
`G(E^{ur})` with `ψ⁻¹ ∘ σ(ψ) = Ad(b)` for the arithmetic Frobenius `σ`. The point `b` is
automatically basic (`TauCeti.ExtendedPureInnerTwist.isBasic_kottwitzClass`). -/
structure ExtendedPureInnerTwist (H : _root_.CommHopfAlgCat.{u} E) where
  /-- The coordinate Hopf algebra of the affine group `G'` over `E`. -/
  form : _root_.CommHopfAlgCat.{u} E
  /-- The coordinate map of the isomorphism `ψ : G ≅ G'` over `E^{ur}`. -/
  iso : baseChange (K := Unramified E) form ≅ baseChange (K := Unramified E) H
  /-- The point `b` of `G(E^{ur})`. -/
  point : GaloisPoints E H (Unramified E)
  /-- The relation `σ(ψ) = ψ ∘ Ad(b)`. -/
  scalarConj_iso :
    iso.hom.hom.scalarConj (unramifiedFrobenius E) = (iso.hom ≫ (conjIso point).hom).hom

namespace ExtendedPureInnerTwist

variable {H : _root_.CommHopfAlgCat.{u} E}

/-- The point `b` of an extended pure inner twist `(G', ψ, b)`, as a point of `G(Breve E)`. -/
noncomputable def brevePoint (P : ExtendedPureInnerTwist H) : GaloisPoints E H (Breve E) :=
  mapValue H (IsScalarTower.toAlgHom E (Unramified E) (Breve E)) P.point

/-- The coordinate map of the isomorphism `ψ` of an extended pure inner twist `(G', ψ, b)`, extended
to `Breve E`. -/
noncomputable def breveIso (P : ExtendedPureInnerTwist H) :
    baseChange (K := Breve E) P.form ≅ baseChange (K := Breve E) H :=
  extendScalarsIso (Breve E) P.iso

/-- The point of `G(Breve E)` is the image of the point of `G(E^{ur})`. -/
theorem brevePoint_def (P : ExtendedPureInnerTwist H) :
    P.brevePoint = mapValue H (IsScalarTower.toAlgHom E (Unramified E) (Breve E)) P.point :=
  (rfl)

/-- The isomorphism over `Breve E` is the extension of the isomorphism over `E^{ur}`. -/
theorem breveIso_def (P : ExtendedPureInnerTwist H) :
    P.breveIso = extendScalarsIso (Breve E) P.iso :=
  (rfl)

/-- The relation `σ(ψ) = ψ ∘ Ad(b)` over `Breve E`. -/
theorem scalarConj_breveIso (P : ExtendedPureInnerTwist H) :
    P.breveIso.hom.hom.scalarConj (MaxUnramifiedCompletion.frobenius E) =
      (P.breveIso.hom ≫ (conjIso P.brevePoint).hom).hom := by
  rw [breveIso_def, brevePoint_def, extendScalarsIso_hom,
    scalarConj_extendScalars (Breve E) (fun x ↦ frobenius_coe x), P.scalarConj_iso,
    _root_.CommHopfAlgCat.ofHom_hom, extendScalars_comp, extendScalars_conjIso_hom]

/-- An isomorphism `(G'₁, ψ₁, b₁) ≅ (G'₂, ψ₂, b₂)` of extended pure inner twists: a pair `(f, g)` of
an isomorphism `f : G'₁ ≅ G'₂` over `E` and a point `g ∈ G(Breve E)` with `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` over
`Breve E` and `b₂ = g b₁ σ(g)⁻¹`. -/
structure Hom (P Q : ExtendedPureInnerTwist H) where
  /-- The coordinate map of the isomorphism `f : G'₁ ≅ G'₂`. -/
  iso : Q.form ≅ P.form
  /-- The point `g ∈ G(Breve E)`. -/
  point : GaloisPoints E H (Breve E)
  /-- The relation `f ∘ ψ₁ = ψ₂ ∘ Ad(g)`. -/
  baseChangeMap_comp :
    baseChangeMap (K := Breve E) iso.hom ≫ P.breveIso.hom = Q.breveIso.hom ≫ (conjIso point).hom
  /-- The relation `b₂ = g b₁ σ(g)⁻¹`. -/
  brevePoint_eq :
    Q.brevePoint = point * P.brevePoint * (MaxUnramifiedCompletion.frobenius E • point)⁻¹

attribute [reassoc] Hom.baseChangeMap_comp

variable {P Q R : ExtendedPureInnerTwist H}

/-- An isomorphism `(f, g)` of extended pure inner twists is determined by the point `g`. -/
theorem Hom.ext_point {a b : Hom P Q} (h : a.point = b.point) : a = b := by
  have hiso : a.iso = b.iso := by
    apply Iso.ext
    apply baseChangeMap_injective_hom (K := Breve E) (algebraMap E (Breve E)).injective
    rw [← cancel_mono P.breveIso.hom, a.baseChangeMap_comp, b.baseChangeMap_comp, h]
  cases a
  cases b
  cases h
  cases hiso
  rfl

-- The arguments of the identities for twisted conjugation are explicit here and below, because over
-- `Breve E` unification does not identify the several paths to the ring structure.
/-- The identity is `(id, 1)`, and the composite of `(f, g)` and `(f', g')` is `(f' ∘ f, g' g)`. -/
noncomputable instance : CategoryStruct (ExtendedPureInnerTwist H) where
  Hom := Hom
  id P :=
    { iso := Iso.refl _
      point := 1
      baseChangeMap_comp := by
        rw [Iso.refl_hom, baseChangeMap_id, conjIso_one, Iso.refl_hom, Category.id_comp,
          Category.comp_id]
      brevePoint_eq := by
        exact (one_mul_mul_smul_one_inv (MaxUnramifiedCompletion.frobenius E) P.brevePoint).symm }
  comp {P _ _} a b :=
    { iso := b.iso ≪≫ a.iso
      point := b.point * a.point
      baseChangeMap_comp :=
        baseChangeMap_comp_comp_eq_comp_conjIso_mul a.baseChangeMap_comp b.baseChangeMap_comp
      brevePoint_eq := by
        rw [b.brevePoint_eq, a.brevePoint_eq]
        exact (mul_mul_smul_mul_inv (MaxUnramifiedCompletion.frobenius E) b.point a.point
          P.brevePoint).symm }

/-- An isomorphism `(f, g)` of extended pure inner twists is determined by the point `g`. -/
@[ext]
theorem hom_ext {a b : P ⟶ Q} (h : Hom.point a = Hom.point b) : a = b :=
  Hom.ext_point h

/-- The point of the identity is `1`. -/
@[simp]
theorem id_point (P : ExtendedPureInnerTwist H) : Hom.point (𝟙 P) = 1 :=
  (rfl)

/-- The isomorphism over `E` of the identity is the identity. -/
@[simp]
theorem id_iso (P : ExtendedPureInnerTwist H) : Hom.iso (𝟙 P) = Iso.refl _ :=
  (rfl)

/-- The point of a composite is the product of the points. -/
@[simp]
theorem comp_point (a : P ⟶ Q) (b : Q ⟶ R) :
    Hom.point (a ≫ b) = Hom.point b * Hom.point a :=
  (rfl)

/-- The isomorphism over `E` of a composite is the composite, in coordinates in the opposite
order. -/
@[simp]
theorem comp_iso (a : P ⟶ Q) (b : Q ⟶ R) : Hom.iso (a ≫ b) = Hom.iso b ≪≫ Hom.iso a :=
  (rfl)

noncomputable instance : Category (ExtendedPureInnerTwist H) where
  id_comp a := hom_ext (by rw [comp_point, id_point, mul_one])
  comp_id a := hom_ext (by rw [comp_point, id_point, one_mul])
  assoc a b c := hom_ext (by simp only [comp_point, mul_assoc])

/-- If `b₂ = g b₁ σ(g)⁻¹`, the isomorphism `ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹` is defined over `E`. -/
private theorem exists_iso (g : GaloisPoints E H (Breve E))
    (hg : Q.brevePoint = g * P.brevePoint * (MaxUnramifiedCompletion.frobenius E • g)⁻¹) :
    ∃ f : Q.form ≅ P.form, baseChangeMap (K := Breve E) f.hom ≫ P.breveIso.hom =
      Q.breveIso.hom ≫ (conjIso g).hom := by
  let e := Q.breveIso ≪≫ conjIso g ≪≫ P.breveIso.symm
  have he : e.hom ≫ P.breveIso.hom = Q.breveIso.hom ≫ (conjIso g).hom := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  obtain ⟨f, hf⟩ := exists_iso_baseChangeMap_eq (fixedPoints_frobenius E) e <|
    scalarConj_eq_self_of_comp_eq P.scalarConj_breveIso Q.scalarConj_breveIso hg he
  exact ⟨f, hf ▸ he⟩

/-- A point `g ∈ G(Breve E)` with `b₂ = g b₁ σ(g)⁻¹` gives the isomorphism `(ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹, g)`
of extended pure inner twists. -/
noncomputable def homOfPoint (g : GaloisPoints E H (Breve E))
    (hg : Q.brevePoint = g * P.brevePoint * (MaxUnramifiedCompletion.frobenius E • g)⁻¹) :
    P ⟶ Q where
  iso := (exists_iso g hg).choose
  point := g
  baseChangeMap_comp := (exists_iso g hg).choose_spec
  brevePoint_eq := hg

/-- The point of the isomorphism given by a point `g` is `g`. -/
@[simp]
theorem homOfPoint_point (g : GaloisPoints E H (Breve E))
    (hg : Q.brevePoint = g * P.brevePoint * (MaxUnramifiedCompletion.frobenius E • g)⁻¹) :
    Hom.point (homOfPoint g hg) = g :=
  (rfl)

/-- **Isomorphisms of extended pure inner twists are points of `G(Breve E)`.** For every
`g ∈ G(Breve E)` with `b₂ = g b₁ σ(g)⁻¹` there is exactly one isomorphism
`(f, g) : (G'₁, ψ₁, b₁) ≅ (G'₂, ψ₂, b₂)`. -/
theorem existsUnique_hom_point_eq (g : GaloisPoints E H (Breve E))
    (hg : Q.brevePoint = g * P.brevePoint * (MaxUnramifiedCompletion.frobenius E • g)⁻¹) :
    ∃! a : P ⟶ Q, Hom.point a = g :=
  ⟨homOfPoint g hg, homOfPoint_point g hg, fun _ ha ↦ hom_ext ha⟩

/-- Every morphism of extended pure inner twists is invertible, with inverse `(f⁻¹, g⁻¹)`. -/
noncomputable instance : Groupoid (ExtendedPureInnerTwist H) where
  inv {P Q} a := homOfPoint (Hom.point a)⁻¹ <| by
    rw [Hom.brevePoint_eq a]
    exact (inv_mul_mul_mul_smul_inv_inv (MaxUnramifiedCompletion.frobenius E) (Hom.point a)
      P.brevePoint).symm
  inv_comp a := hom_ext (by rw [comp_point, homOfPoint_point, id_point, mul_inv_cancel])
  comp_inv a := hom_ext (by rw [comp_point, homOfPoint_point, id_point, inv_mul_cancel])

/-- The point of the inverse is the inverse of the point. -/
@[simp]
theorem inv_point (a : P ⟶ Q) : Hom.point (inv a) = (Hom.point a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← comp_point, IsIso.hom_inv_id, id_point])

/-- The isomorphism over `E` of the inverse is the inverse. -/
@[simp]
theorem inv_iso (a : P ⟶ Q) : Hom.iso (inv a) = (Hom.iso a).symm := by
  apply Iso.ext
  rw [Iso.symm_hom, ← Iso.comp_hom_eq_id, ← Iso.trans_hom, ← comp_iso, IsIso.hom_inv_id, id_iso,
    Iso.refl_hom]

/-- For a central point `b` of `G(E^{ur})`, the extended pure inner twist `(G, id, b)`, whose
underlying group is `G` itself. If `G` is commutative, every `b` is central
(`TauCeti.HopfAlgebra.isCentralPoint_of_isCocomm`). -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def ofIsCentralPoint (b : GaloisPoints E H (Unramified E))
    (hb : HopfAlgebra.IsCentralPoint ((equiv E H (Unramified E)).symm b)) :
    ExtendedPureInnerTwist H where
  form := H
  iso := Iso.refl _
  point := b
  scalarConj_iso := by
    simpa only [MulEquiv.apply_symm_apply] using scalarConj_refl_hom_of_isCentralPoint hb

section OfIsCentralPoint

variable (b : GaloisPoints E H (Unramified E))
  (hb : HopfAlgebra.IsCentralPoint ((equiv E H (Unramified E)).symm b))

/-- The point of `G(Breve E)` of the extended pure inner twist `(G, id, b)` is the image of `b`. -/
@[simp]
theorem brevePoint_ofIsCentralPoint : (ofIsCentralPoint b hb).brevePoint =
    mapValue H (IsScalarTower.toAlgHom E (Unramified E) (Breve E)) b := by
  rw [brevePoint_def, ofIsCentralPoint_point]

/-- The isomorphism over `Breve E` of the extended pure inner twist `(G, id, b)` is the identity. -/
@[simp]
theorem breveIso_ofIsCentralPoint : (ofIsCentralPoint b hb).breveIso = Iso.refl _ := by
  rw [breveIso_def, ofIsCentralPoint_iso]
  exact extendScalarsIso_refl _

end OfIsCentralPoint

/-- The trivial extended pure inner twist `(G, id, 1)`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps!]
noncomputable def trivial : ExtendedPureInnerTwist H :=
  ofIsCentralPoint 1 (by rw [map_one]; exact HopfAlgebra.isCentralPoint_one)

noncomputable instance : Inhabited (ExtendedPureInnerTwist H) := ⟨trivial⟩

/-- The point of `G(Breve E)` of the trivial extended pure inner twist is `1`. -/
@[simp]
theorem brevePoint_trivial : (trivial : ExtendedPureInnerTwist H).brevePoint = 1 :=
  (brevePoint_ofIsCentralPoint _ _).trans (map_one _)

/-- The isomorphism over `Breve E` of the trivial extended pure inner twist is the identity. -/
@[simp]
theorem breveIso_trivial : (trivial : ExtendedPureInnerTwist H).breveIso = Iso.refl _ :=
  breveIso_ofIsCentralPoint _ _

end ExtendedPureInnerTwist

end TauCeti
