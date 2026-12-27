/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic

/-!
# Rigid inner twists of an affine group

Let `G` be an affine group over a field `k`, let `L/k` be a field extension, and let
`π : W → Gal(L/k)` be a homomorphism of groups, for instance the projection of an extension `W` of
the Galois group. The group `W` acts on `G(L)` through `π`. Let `Z` be a subgroup of `G(L)`, for
instance the points of a finite central subgroup of `G`.

A **rigid inner twist** of `G` realized by `Z` is a triple `(G', ψ, z)` of an affine group `G'` over
`k`, an isomorphism `ψ : G_L ≅ G'_L`, and a continuous 1-cocycle `z` of `W` in the discrete group
`G(L)` with values in `Z` on the kernel of `π`, such that

`ψ⁻¹ ∘ π(w)(ψ) = Ad(z(w))` for every `w ∈ W`.

An isomorphism `(G'₁, ψ₁, z₁) ≅ (G'₂, ψ₂, z₂)` is a pair `(f, g)` of an isomorphism `f : G'₁ ≅ G'₂`
over `k` and a point `g ∈ G(L)` with `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` and `z₂(w) = g z₁(w) w(g)⁻¹`.

In Kaletha's definition `k` is a local field of characteristic zero, `L` is a separable closure and
`W` is the extension of `Gal(L/k)` by his profinite group `u`. The definition here is for each `W`.
For `W = Gal(L/k)` and `Z = 1` it is the definition of `TauCeti.PureInnerTwist`.

As for pure inner twists, affine groups are represented by their coordinate Hopf algebras, so `ψ`
and `f` are given by coordinate maps in the opposite direction.

## Main definitions

* `TauCeti.RigidInnerTwist H π Z`: the rigid inner twists, realized by `Z`, of the affine group with
  coordinate Hopf algebra `H`. They form a groupoid.
* `TauCeti.RigidInnerTwist.homOfPoint`: the isomorphism of a point `g` with
  `z₂(w) = g z₁(w) w(g)⁻¹`.
* `TauCeti.RigidInnerTwist.ofPure`: a pure inner twist is a rigid one, by inflation of the cocycle.
* `TauCeti.RigidInnerTwist.ofIsCocomm`: the rigid inner twist `(G, id, z)` of a commutative group.

## Main results

* `TauCeti.RigidInnerTwist.hom_ext`: an isomorphism `(f, g)` is determined by `g`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

/-- A **rigid inner twist** of the affine group `G` over `k` with coordinate Hopf algebra `H`,
realized by the subgroup `Z` of `G(L)`, for a homomorphism `π : W → Gal(L/k)`: a triple `(G', ψ, z)`
of an affine group `G'` over `k`, an isomorphism `ψ : G_L ≅ G'_L` and a continuous cocycle `z` of
`W` in `G(L)` with values in `Z` on the kernel of `π` and `ψ⁻¹ ∘ π(w)(ψ) = Ad(z(w))` for all `w`. -/
structure RigidInnerTwist {k : Type u} [Field k] (H : _root_.CommHopfAlgCat.{u} k) {L : Type u}
    [Field L] [Algebra k L] {W : Type*} [Group W] [TopologicalSpace W]
    [MulDistribMulAction W (GaloisPoints k H L)] (π : W →* (L ≃ₐ[k] L))
    (Z : Subgroup (GaloisPoints k H L)) where
  /-- The coordinate Hopf algebra of the affine group `G'` over `k`. -/
  form : _root_.CommHopfAlgCat.{u} k
  /-- The coordinate map `O(G'_L) ≅ O(G_L)` of the isomorphism `ψ : G_L ≅ G'_L`. -/
  iso : baseChange (K := L) form ≅ baseChange (K := L) H
  /-- The cocycle `z` of `W` with values in `G(L)`. -/
  cocycle : NonabelianH1.Cocycle W (GaloisPoints k H L)
  /-- The relation `π(w)(ψ) = ψ ∘ Ad(z(w))`. -/
  scalarConj_iso (w : W) :
    iso.hom.hom.scalarConj (π w) = (iso.hom ≫ (conjIso (cocycle w)).hom).hom
  /-- The values of `z` on the kernel of `π` are in `Z`. -/
  cocycle_mem (n : W) (hn : n ∈ π.ker) : cocycle n ∈ Z

namespace RigidInnerTwist

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {L : Type u} [Field L]
  [Algebra k L] {W : Type*} [Group W] [TopologicalSpace W]
  [MulDistribMulAction W (GaloisPoints k H L)] {π : W →* (L ≃ₐ[k] L)}
  {Z : Subgroup (GaloisPoints k H L)}

/-- An isomorphism `(G'₁, ψ₁, z₁) ≅ (G'₂, ψ₂, z₂)` of rigid inner twists: a pair `(f, g)` of an
isomorphism `f : G'₁ ≅ G'₂` over `k` and a point `g ∈ G(L)` with `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` and
`z₂(w) = g z₁(w) w(g)⁻¹`. -/
structure Hom (P Q : RigidInnerTwist H π Z) where
  /-- The coordinate map `O(G'₂) ≅ O(G'₁)` of the isomorphism `f : G'₁ ≅ G'₂`. -/
  iso : Q.form ≅ P.form
  /-- The point `g ∈ G(L)`. -/
  point : GaloisPoints k H L
  /-- The relation `f ∘ ψ₁ = ψ₂ ∘ Ad(g)`. -/
  baseChangeMap_comp :
    baseChangeMap (K := L) iso.hom ≫ P.iso.hom = Q.iso.hom ≫ (conjIso point).hom
  /-- The relation `z₂(w) = g z₁(w) w(g)⁻¹`. -/
  cocycle_eq (w : W) : Q.cocycle w = point * P.cocycle w * (w • point)⁻¹

attribute [reassoc] Hom.baseChangeMap_comp

variable {P Q R : RigidInnerTwist H π Z}

/-- An isomorphism `(f, g)` of rigid inner twists is determined by the point `g`. -/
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
noncomputable instance : CategoryStruct (RigidInnerTwist H π Z) where
  Hom := Hom
  id P :=
    { iso := Iso.refl _
      point := 1
      baseChangeMap_comp := by
        rw [Iso.refl_hom, ← baseChangeFunctor_map, CategoryTheory.Functor.map_id, conjIso_one]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      cocycle_eq := fun w ↦ by rw [smul_one, inv_one, one_mul, mul_one] }
  comp a b :=
    { iso := b.iso ≪≫ a.iso
      point := b.point * a.point
      baseChangeMap_comp := by
        rw [Iso.trans_hom, ← baseChangeFunctor_map, CategoryTheory.Functor.map_comp,
          Category.assoc, baseChangeFunctor_map, baseChangeFunctor_map, a.baseChangeMap_comp,
          b.baseChangeMap_comp_assoc, conjIso_mul, Iso.trans_hom]
      cocycle_eq := fun w ↦ by
        rw [b.cocycle_eq, a.cocycle_eq, smul_mul', mul_inv_rev]
        simp only [mul_assoc] }

/-- An isomorphism `(f, g)` of rigid inner twists is determined by the point `g`. -/
@[ext]
theorem hom_ext {a b : P ⟶ Q} (h : Hom.point a = Hom.point b) : a = b :=
  Hom.ext_point h

/-- The point of the identity is `1`. -/
@[simp]
theorem id_point (P : RigidInnerTwist H π Z) : Hom.point (𝟙 P) = 1 :=
  (rfl)

/-- The isomorphism over `k` of the identity is the identity. -/
@[simp]
theorem id_iso (P : RigidInnerTwist H π Z) : Hom.iso (𝟙 P) = Iso.refl _ :=
  (rfl)

/-- The point of a composite is the product of the points. -/
@[simp]
theorem comp_point (a : P ⟶ Q) (b : Q ⟶ R) : Hom.point (a ≫ b) = Hom.point b * Hom.point a :=
  (rfl)

/-- The isomorphism over `k` of a composite is the composite, in coordinates in the opposite
order. -/
@[simp]
theorem comp_iso (a : P ⟶ Q) (b : Q ⟶ R) : Hom.iso (a ≫ b) = Hom.iso b ≪≫ Hom.iso a :=
  (rfl)

/-- Every morphism of rigid inner twists is invertible, with inverse `(f⁻¹, g⁻¹)`. -/
noncomputable instance : Groupoid (RigidInnerTwist H π Z) where
  id_comp a := hom_ext (by rw [comp_point, id_point, mul_one])
  comp_id a := hom_ext (by rw [comp_point, id_point, one_mul])
  assoc a b c := hom_ext (by simp only [comp_point, mul_assoc])
  inv {P Q} a :=
    { iso := (Hom.iso a).symm
      point := (Hom.point a)⁻¹
      baseChangeMap_comp := by
        have h := Hom.baseChangeMap_comp a
        rw [← baseChangeFunctor_map, ← CategoryTheory.Functor.mapIso_hom] at h ⊢
        rw [CategoryTheory.Functor.mapIso_symm, Iso.symm_hom, Iso.inv_comp_eq, conjIso_inv,
          Iso.symm_hom, reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
      cocycle_eq := fun w ↦ by
        rw [Hom.cocycle_eq a w, smul_inv']
        group }
  inv_comp a := hom_ext (by rw [comp_point, id_point, mul_inv_cancel])
  comp_inv a := hom_ext (by rw [comp_point, id_point, inv_mul_cancel])

/-- The point of the inverse is the inverse of the point. -/
@[simp]
theorem inv_point (a : P ⟶ Q) : Hom.point (inv a) = (Hom.point a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← comp_point, IsIso.hom_inv_id, id_point])

section Galois

/-- The isomorphism `ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹` over `L`, in coordinates. -/
private noncomputable def isoOfPoint (P Q : RigidInnerTwist H π Z) (g : GaloisPoints k H L) :
    baseChange (K := L) Q.form ≅ baseChange (K := L) P.form :=
  Q.iso ≪≫ conjIso g ≪≫ P.iso.symm

private theorem isoOfPoint_hom_comp (P Q : RigidInnerTwist H π Z) (g : GaloisPoints k H L) :
    (isoOfPoint P Q g).hom ≫ P.iso.hom = Q.iso.hom ≫ (conjIso g).hom := by
  rw [isoOfPoint, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- Let `W → Gal(L/k)` be surjective, and let `W` act on `G(L)` through it. If `k` is the fixed
field of `Gal(L/k)`, for instance if `L/k` is Galois, a point `g ∈ G(L)` with
`z₂(w) = g z₁(w) w(g)⁻¹` gives the isomorphism `(ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹, g)` of rigid inner twists. -/
noncomputable def homOfPoint (hπ : Function.Surjective π)
    (hact : ∀ (w : W) (g : GaloisPoints k H L), w • g = π w • g) (g : GaloisPoints k H L)
    (hg : ∀ w : W, Q.cocycle w = g * P.cocycle w * (w • g)⁻¹) : P ⟶ Q where
  iso := galoisDescendIso (isoOfPoint P Q g) fun σ ↦ by
    obtain ⟨w, rfl⟩ := hπ σ
    exact scalarConj_eq_self_of_comp_eq (P.scalarConj_iso w) (Q.scalarConj_iso w)
      ((hg w).trans (by rw [hact])) (isoOfPoint_hom_comp P Q g)
  point := g
  baseChangeMap_comp := by
    rw [baseChangeMap_galoisDescendIso_hom, isoOfPoint_hom_comp]
  cocycle_eq := hg

/-- The point of the isomorphism given by a point `g` is `g`. -/
@[simp]
theorem homOfPoint_point (hπ : Function.Surjective π)
    (hact : ∀ (w : W) (g : GaloisPoints k H L), w • g = π w • g) (g : GaloisPoints k H L)
    (hg : ∀ w : W, Q.cocycle w = g * P.cocycle w * (w • g)⁻¹) :
    Hom.point (homOfPoint hπ hact g hg) = g :=
  (rfl)

end Galois

/-- A pure inner twist `(G', ψ, z)` gives the rigid inner twist `(G', ψ, z ∘ π)`, for each `Z`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def ofPure (π : W →ₜ* (L ≃ₐ[k] L)) (Z : Subgroup (GaloisPoints k H L))
    (hact : ∀ (w : W) (g : GaloisPoints k H L), π w • g = w • g) (P : PureInnerTwist H L) :
    RigidInnerTwist H (π : W →* (L ≃ₐ[k] L)) Z where
  form := P.form
  iso := P.iso
  cocycle := P.cocycle.map π (.id _) fun w g ↦ by simpa using hact w g
  scalarConj_iso w := by
    have h : P.cocycle.map π (.id _) (fun w g ↦ by simpa using hact w g) w =
        P.cocycle (π w) := by simp
    exact (P.scalarConj_iso (π w)).trans (by rw [h])
  cocycle_mem n hn := by
    have h : P.cocycle.map π (.id _) (fun w g ↦ by simpa using hact w g) n = 1 := by
      have hn' : π n = 1 := hn
      simp [hn']
    rw [h]
    exact one_mem Z

/-- For a commutative affine group `G`, every cocycle `z` of `W` with values in `Z` on the kernel of
`π` gives a rigid inner twist `(G, id, z)`, whose underlying group is `G` itself. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def ofIsCocomm [Coalgebra.IsCocomm k H] (π : W →* (L ≃ₐ[k] L))
    (Z : Subgroup (GaloisPoints k H L)) (z : NonabelianH1.Cocycle W (GaloisPoints k H L))
    (hz : ∀ n ∈ π.ker, z n ∈ Z) : RigidInnerTwist H π Z where
  form := H
  iso := Iso.refl _
  cocycle := z
  scalarConj_iso w := by
    exact (PureInnerTwist.trivial H L).scalarConj_iso (π w) |>.trans <| by
      rw [conjIso_of_isCocomm, conjIso_of_isCocomm]
      rfl
  cocycle_mem := hz

end RigidInnerTwist

end TauCeti
