/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Pure inner twists of an affine group

Let `G` be an affine group over a field `k` and let `L/k` be a field extension, for instance a
separable closure. A **pure inner twist** of `G` split by `L` is a triple `(G', ψ, z)` of an affine
group `G'` over `k`, an isomorphism `ψ : G_L ≅ G'_L`, and a continuous 1-cocycle `z` of `Gal(L/k)`
in the discrete group `G(L)`, such that

`ψ⁻¹ ∘ σ(ψ) = Ad(z(σ))` for every `σ ∈ Gal(L/k)`.

An isomorphism `(G'₁, ψ₁, z₁) ≅ (G'₂, ψ₂, z₂)` is a pair `(f, g)` of an isomorphism `f : G'₁ ≅ G'₂`
over `k` and a point `g ∈ G(L)` with

`f ∘ ψ₁ = ψ₂ ∘ Ad(g)` and `z₂(σ) = g z₁(σ) σ(g)⁻¹`.

Unlike an inner twist `(G', ψ)`, a pure inner twist remembers the cocycle `z` in `G(L)` and not only
its image in the adjoint group. This removes the outer automorphisms of `G'(k)`: if `L/k` is Galois,
the automorphism group of a pure inner twist is `G'(k)`, acting on `G'` by conjugation, which is
what makes a family of representations of the groups `G'(k)` well defined on isomorphism classes.

Affine groups are represented by their coordinate Hopf algebras, so `ψ` and `f` are given by
coordinate maps in the opposite direction. The group `G` is arbitrary; for `G` connected reductive
and `L` a separable closure these are the pure inner twists of the Langlands programme.

## Main definitions

* `TauCeti.PureInnerTwist H L`: the pure inner twists, split by `L`, of the affine group with
  coordinate Hopf algebra `H`.
* `TauCeti.PureInnerTwist.Hom`: isomorphisms of pure inner twists, with the groupoid structure on
  `TauCeti.PureInnerTwist H L`.
* `TauCeti.PureInnerTwist.homOfPoint`: the isomorphism with a given point `g ∈ G(L)` relating the
  cocycles.
* `TauCeti.PureInnerTwist.trivial`: the trivial pure inner twist `(G, id, 1)`.
* `TauCeti.PureInnerTwist.ofIsCocomm`: the pure inner twist `(G, id, z)` of a commutative `G`.

## Main results

* `TauCeti.PureInnerTwist.ext`: the form, isomorphism and cocycle determine a pure inner twist.
* `TauCeti.PureInnerTwist.hom_ext`: an isomorphism `(f, g)` is determined by `g`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §1 and §5.1.
* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values, and
  restriction problems in the representation theory of classical groups*, Astérisque 346 (2012), §9.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k]

/-- A **pure inner twist**, split by the extension `L/k`, of the affine group `G` over `k` with
coordinate Hopf algebra `H`: a triple `(G', ψ, z)` of an affine group `G'` over `k`, an isomorphism
`ψ : G_L ≅ G'_L` and a continuous cocycle `z` of `Gal(L/k)` in `G(L)` with `ψ⁻¹ ∘ σ(ψ) = Ad(z(σ))`
for all `σ`. -/
structure PureInnerTwist (H : _root_.CommHopfAlgCat.{u} k) (L : Type u) [Field L]
    [Algebra k L] where
  /-- The coordinate Hopf algebra of the affine group `G'` over `k`. -/
  form : _root_.CommHopfAlgCat.{u} k
  /-- The coordinate map `O(G'_L) ≅ O(G_L)` of the isomorphism `ψ : G_L ≅ G'_L`. -/
  iso : baseChange (K := L) form ≅ baseChange (K := L) H
  /-- The cocycle `z` with values in `G(L)`. -/
  cocycle : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)
  /-- The relation `σ(ψ) = ψ ∘ Ad(z(σ))`. -/
  scalarConj_iso (σ : L ≃ₐ[k] L) :
    iso.hom.hom.scalarConj σ = (iso.hom ≫ (conjIso (cocycle σ)).hom).hom

namespace PureInnerTwist

variable {L : Type u} [Field L] [Algebra k L] {H : _root_.CommHopfAlgCat.{u} k}

/-- Equality of the three components suffices, even though the isomorphism depends on the form. -/
@[ext]
theorem ext {P Q : PureInnerTwist H L} (h : P.form = Q.form)
    (hi : HEq P.iso Q.iso) (hc : P.cocycle = Q.cocycle) : P = Q := by
  cases P
  cases Q
  cases h
  cases eq_of_heq hi
  cases hc
  rfl

/-- An isomorphism `(G'₁, ψ₁, z₁) ≅ (G'₂, ψ₂, z₂)` of pure inner twists: a pair `(f, g)` of an
isomorphism `f : G'₁ ≅ G'₂` over `k` and a point `g ∈ G(L)` with `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` and
`z₂(σ) = g z₁(σ) σ(g)⁻¹`. -/
structure Hom (P Q : PureInnerTwist H L) where
  /-- The coordinate map `O(G'₂) ≅ O(G'₁)` of the isomorphism `f : G'₁ ≅ G'₂`. -/
  iso : Q.form ≅ P.form
  /-- The point `g ∈ G(L)`. -/
  point : GaloisPoints k H L
  /-- The relation `f ∘ ψ₁ = ψ₂ ∘ Ad(g)`. -/
  baseChangeMap_comp :
    baseChangeMap (K := L) iso.hom ≫ P.iso.hom = Q.iso.hom ≫ (conjIso point).hom
  /-- The relation `z₂(σ) = g z₁(σ) σ(g)⁻¹`. -/
  cocycle_eq (σ : L ≃ₐ[k] L) : Q.cocycle σ = point * P.cocycle σ * (σ • point)⁻¹

attribute [reassoc] Hom.baseChangeMap_comp

variable {P Q R : PureInnerTwist H L}

/-- An isomorphism `(f, g)` of pure inner twists is determined by the point `g`. -/
theorem Hom.ext_point {a b : Hom P Q} (h : a.point = b.point) : a = b := by
  have hiso : a.iso = b.iso := by
    apply Iso.ext
    apply baseChangeMap_injective_hom (K := L) (algebraMap k L).injective
    rw [← cancel_mono P.iso.hom, a.baseChangeMap_comp, b.baseChangeMap_comp, h]
  cases a
  cases b
  cases h
  cases hiso
  rfl

/-- The identity is `(id, 1)`, and the composite of `(f, g)` and `(f', g')` is `(f' ∘ f, g' g)`. -/
noncomputable instance : CategoryStruct (PureInnerTwist H L) where
  Hom := Hom
  id P :=
    { iso := Iso.refl _
      point := 1
      baseChangeMap_comp := by
        rw [Iso.refl_hom, ← baseChangeFunctor_map, CategoryTheory.Functor.map_id, conjIso_one]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      cocycle_eq := fun σ ↦ by rw [smul_one, inv_one, one_mul, mul_one] }
  comp a b :=
    { iso := b.iso ≪≫ a.iso
      point := b.point * a.point
      baseChangeMap_comp := by
        rw [Iso.trans_hom, ← baseChangeFunctor_map, CategoryTheory.Functor.map_comp,
          Category.assoc, baseChangeFunctor_map, baseChangeFunctor_map, a.baseChangeMap_comp,
          b.baseChangeMap_comp_assoc, conjIso_mul, Iso.trans_hom]
      cocycle_eq := fun σ ↦ by
        rw [b.cocycle_eq, a.cocycle_eq, smul_mul', mul_inv_rev]
        simp only [mul_assoc] }

/-- An isomorphism `(f, g)` of pure inner twists is determined by the point `g`. -/
@[ext]
theorem hom_ext {a b : P ⟶ Q} (h : Hom.point a = Hom.point b) : a = b :=
  Hom.ext_point h

/-- The point of the identity is `1`. -/
@[simp]
theorem id_point (P : PureInnerTwist H L) : Hom.point (𝟙 P) = 1 :=
  (rfl)

/-- The isomorphism over `k` of the identity is the identity. -/
@[simp]
theorem id_iso (P : PureInnerTwist H L) : Hom.iso (𝟙 P) = Iso.refl _ :=
  (rfl)

/-- The point of a composite is the product of the points. -/
@[simp]
theorem comp_point (a : P ⟶ Q) (b : Q ⟶ R) :
    Hom.point (a ≫ b) = Hom.point b * Hom.point a :=
  (rfl)

/-- The isomorphism over `k` of a composite is the composite, in coordinates in the opposite
order. -/
@[simp]
theorem comp_iso (a : P ⟶ Q) (b : Q ⟶ R) : Hom.iso (a ≫ b) = Hom.iso b ≪≫ Hom.iso a :=
  (rfl)

noncomputable instance : Category (PureInnerTwist H L) where
  id_comp a := hom_ext (by rw [comp_point, id_point, mul_one])
  comp_id a := hom_ext (by rw [comp_point, id_point, one_mul])
  assoc a b c := hom_ext (by simp only [comp_point, mul_assoc])

section Galois

/-- If `z₂(σ) = g z₁(σ) σ(g)⁻¹`, then a homomorphism `F` over `L` with `F ∘ ψ₁ = ψ₂ ∘ Ad(g)` is
fixed by the Galois group. -/
private theorem scalarConj_eq_self (g : GaloisPoints k H L)
    (hg : ∀ σ : L ≃ₐ[k] L, Q.cocycle σ = g * P.cocycle σ * (σ • g)⁻¹)
    {F : baseChange (K := L) Q.form ⟶ baseChange (K := L) P.form}
    (hF : F ≫ P.iso.hom = Q.iso.hom ≫ (conjIso g).hom) (σ : L ≃ₐ[k] L) :
    F.hom.scalarConj σ = F.hom := by
  -- Conjugate `F ∘ ψ₁ = ψ₂ ∘ Ad(g)` by `σ` and use the relations for `σ(ψ₁)` and `σ(ψ₂)`.
  have hσ := congrArg (fun f ↦ BialgHom.scalarConj σ (_root_.CommHopfAlgCat.Hom.hom f)) hF
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.scalarConj_comp, P.scalarConj_iso,
    Q.scalarConj_iso, scalarConj_conjIso] at hσ
  have hz : (conjIso (Q.cocycle σ)).hom ≫ (conjIso (σ • g)).hom =
      (conjIso g).hom ≫ (conjIso (P.cocycle σ)).hom := by
    rw [← Iso.trans_hom, ← Iso.trans_hom, ← conjIso_mul, ← conjIso_mul, hg,
      inv_mul_cancel_right]
  have h : _root_.CommHopfAlgCat.ofHom (F.hom.scalarConj σ) ≫ P.iso.hom ≫
      (conjIso (P.cocycle σ)).hom = F ≫ P.iso.hom ≫ (conjIso (P.cocycle σ)).hom := by
    rw [reassoc_of% hF, ← hz]
    apply _root_.CommHopfAlgCat.hom_ext
    simpa only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
      BialgHom.comp_assoc] using hσ
  rw [← _root_.CommHopfAlgCat.hom_ofHom (F.hom.scalarConj σ), (cancel_mono _).mp h]

/-- The isomorphism `ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹` over `L`, in coordinates. -/
private noncomputable def isoOfPoint (P Q : PureInnerTwist H L) (g : GaloisPoints k H L) :
    baseChange (K := L) Q.form ≅ baseChange (K := L) P.form :=
  Q.iso ≪≫ conjIso g ≪≫ P.iso.symm

private theorem isoOfPoint_hom_comp (P Q : PureInnerTwist H L) (g : GaloisPoints k H L) :
    (isoOfPoint P Q g).hom ≫ P.iso.hom = Q.iso.hom ≫ (conjIso g).hom := by
  rw [isoOfPoint, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, a point `g ∈ G(L)`
with `z₂(σ) = g z₁(σ) σ(g)⁻¹` gives the isomorphism `(ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹, g)` of pure inner
twists. -/
noncomputable def homOfPoint (g : GaloisPoints k H L)
    (hg : ∀ σ : L ≃ₐ[k] L, Q.cocycle σ = g * P.cocycle σ * (σ • g)⁻¹) : P ⟶ Q where
  iso := galoisDescendIso (isoOfPoint P Q g) (scalarConj_eq_self g hg (isoOfPoint_hom_comp P Q g))
  point := g
  baseChangeMap_comp := by
    rw [baseChangeMap_galoisDescendIso_hom, isoOfPoint_hom_comp]
  cocycle_eq := hg

/-- The point of the isomorphism given by a point `g` is `g`. -/
@[simp]
theorem homOfPoint_point (g : GaloisPoints k H L)
    (hg : ∀ σ : L ≃ₐ[k] L, Q.cocycle σ = g * P.cocycle σ * (σ • g)⁻¹) :
    Hom.point (homOfPoint g hg) = g :=
  (rfl)

end Galois

/-- Every morphism of pure inner twists is invertible, with inverse `(f⁻¹, g⁻¹)`. -/
noncomputable instance : Groupoid (PureInnerTwist H L) where
  inv {P Q} a :=
    { iso := (Hom.iso a).symm
      point := (Hom.point a)⁻¹
      baseChangeMap_comp := by
        have h := Hom.baseChangeMap_comp a
        rw [← baseChangeFunctor_map, ← CategoryTheory.Functor.mapIso_hom] at h ⊢
        rw [CategoryTheory.Functor.mapIso_symm, Iso.symm_hom, Iso.inv_comp_eq, conjIso_inv,
          Iso.symm_hom, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
      cocycle_eq := fun σ ↦ by
        rw [Hom.cocycle_eq a σ, smul_inv']
        group }
  inv_comp a := hom_ext (by rw [comp_point, id_point, mul_inv_cancel])
  comp_inv a := hom_ext (by rw [comp_point, id_point, inv_mul_cancel])

/-- The point of the inverse is the inverse of the point. -/
@[simp]
theorem inv_point (a : P ⟶ Q) : Hom.point (inv a) = (Hom.point a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← comp_point, IsIso.hom_inv_id, id_point])

/-- The isomorphism over `k` of the inverse is the inverse. -/
@[simp]
theorem inv_iso (a : P ⟶ Q) : Hom.iso (inv a) = (Hom.iso a).symm := by
  apply Iso.ext
  rw [Iso.symm_hom, ← Iso.comp_hom_eq_id, ← Iso.trans_hom, ← comp_iso, IsIso.hom_inv_id, id_iso,
    Iso.refl_hom]

/-- The relation defining a pure inner twist, for the identity of `G_L` and a point acting
trivially. -/
private theorem scalarConj_refl_hom {σ : L ≃ₐ[k] L} {g : GaloisPoints k H L}
    (hg : conjIso g = Iso.refl _) :
    (Iso.refl (baseChange (K := L) H)).hom.hom.scalarConj σ =
      ((Iso.refl (baseChange (K := L) H)).hom ≫ (conjIso g).hom).hom := by
  rw [hg, Iso.refl_hom, Category.comp_id, hom_id_eq_bialgHom_id, AlgEquiv.scalarConj_bialgHom_id]

/-- The trivial pure inner twist `(G, id, 1)`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def trivial (H : _root_.CommHopfAlgCat.{u} k) (L : Type u) [Field L]
    [Algebra k L] : PureInnerTwist H L where
  form := H
  iso := Iso.refl _
  cocycle := 1
  scalarConj_iso σ := by
    exact scalarConj_refl_hom (by rw [NonabelianH1.Cocycle.one_apply, conjIso_one])

noncomputable instance : Inhabited (PureInnerTwist H L) := ⟨trivial H L⟩

/-- For a commutative affine group `G`, every cocycle `z` with values in `G(L)` gives a pure inner
twist `(G, id, z)`, whose underlying group is `G` itself. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def ofIsCocomm [Coalgebra.IsCocomm k H]
    (z : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) : PureInnerTwist H L where
  form := H
  iso := Iso.refl _
  cocycle := z
  scalarConj_iso _ := by exact scalarConj_refl_hom (conjIso_of_isCocomm _)

end PureInnerTwist

end TauCeti
