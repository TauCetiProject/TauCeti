/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicCocycle.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic
import TauCeti.GroupTheory.GroupExtension.Basic

/-!
# Inner twists rigidified by algebraic 1-cocycles

Let `L/k` be a field extension, let `1 → Lˣ → W → Gal(L/k) → 1` be an extension of groups, and let
`G` be an affine group over `k`. This file studies the triples `(G', ψ, b)` of an affine group `G'`
over `k`, an isomorphism `ψ : G_L ≅ G'_L`, and an algebraic 1-cocycle `b = (ν, x)` of `W` in `G(L)`,
such that

`ψ⁻¹ ∘ σ(ψ) = Ad(x(w))` whenever `w ∈ W` maps to `σ ∈ Gal(L/k)`.

An isomorphism `(G'₁, ψ₁, b₁) ≅ (G'₂, ψ₂, b₂)` is a pair `(f, g)` of an isomorphism `f : G'₁ ≅ G'₂`
over `k` and a point `g ∈ G(L)` with `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` and `b₂ = g • b₁`, that is,
`ν₂ = g ν₁ g⁻¹` and `x₂(w) = g x₁(w) w(g)⁻¹`.

For the Weil group of `ℝ` or `ℂ` these are the **extended pure inner twists** of `G`. Compared with
a pure inner twist, the cocycle need not be trivial on `Lˣ`, so more inner forms occur. The element
`z ∈ Lˣ` maps to `1 ∈ Gal(L/k)`, so `Ad(ν(z)) = 1`. If `L` is infinite, it follows that the
cocharacter `ν` is central, and there is no need to include this condition in the definition.

Affine groups are represented by their coordinate Hopf algebras, so `ψ` and `f` are given by
coordinate maps in the opposite direction.

## Main definitions

* `TauCeti.AlgebraicInnerTwist S H`: the triples `(G', ψ, b)` for an extension `S` and the affine
  group with coordinate Hopf algebra `H`.
* `TauCeti.AlgebraicInnerTwist.Hom`: isomorphisms of such triples, with the groupoid structure on
  `TauCeti.AlgebraicInnerTwist S H`.
* `TauCeti.AlgebraicInnerTwist.homOfPoint`: the isomorphism with a given point `g ∈ G(L)` relating
  the cocycles.
* `TauCeti.AlgebraicInnerTwist.ofPure`: the triple of a pure inner twist, by inflation.
* `TauCeti.AlgebraicInnerTwist.ofIsCocomm`: the triple `(G, id, b)` of a commutative `G`.
* `TauCeti.AlgebraicInnerTwist.ofCentralCocharacter`: for trivial `Gal(L/k)`, the triple
  `(G, id, ν)` of a central cocharacter `ν`.

## Main results

* `TauCeti.AlgebraicInnerTwist.ext`: the components `G'`, `ψ` and `b` determine a triple.
* `TauCeti.AlgebraicInnerTwist.isInnerTwist`: the isomorphism `ψ` is an inner twist in the sense of
  `TauCeti.GaloisPoints.IsInnerTwist`.
* `TauCeti.AlgebraicInnerTwist.hom_ext`: an isomorphism `(f, g)` is determined by `g`.
* `TauCeti.AlgebraicInnerTwist.isBasic_mk_cocycle`: the algebraic 1-cocycle `b` is basic.
* `TauCeti.AlgebraicInnerTwist.smul_newtonPoint`: the Newton point of `b` is fixed by conjugation.

## Implementation notes

The structure, its isomorphisms and the groupoid are adapted from `TauCeti.RigidInnerTwist`,
`TauCeti.RigidInnerTwist.Hom` and `TauCeti.RigidInnerTwist.homOfPoint` in
`TauCeti.Algebra.AlgebraicGroup.RigidInnerTwist.Basic` and from their specialization
`TauCeti.PureInnerTwist` in `TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic`, with an algebraic
1-cocycle in place of a continuous one. The common calculations with `ψ`, `f` and `g` are in
`TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation`.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §4.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §§2.3–2.6.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {W : Type*} [Group W]

/-- An **inner twist rigidified by an algebraic 1-cocycle** of the extension
`1 → Lˣ → W → Gal(L/k) → 1`: a triple `(G', ψ, b)` of an affine group `G'` over `k`, an isomorphism
`ψ : G_L ≅ G'_L` and an algebraic 1-cocycle `b = (ν, x)` of `W` in `G(L)` with
`ψ⁻¹ ∘ σ(ψ) = Ad(x(w))` if `w` maps to `σ`. Here `G` is the affine group over `k` with coordinate
Hopf algebra `H`. For the Weil group of an archimedean local field this is an extended pure inner
twist of `G`. -/
structure AlgebraicInnerTwist (S : GroupExtension Lˣ W (L ≃ₐ[k] L))
    (H : _root_.CommHopfAlgCat.{u} k) where
  /-- The coordinate Hopf algebra of the affine group `G'` over `k`. -/
  form : _root_.CommHopfAlgCat.{u} k
  /-- The coordinate map `O(G'_L) ≅ O(G_L)` of the isomorphism `ψ : G_L ≅ G'_L`. -/
  iso : baseChange (K := L) form ≅ baseChange (K := L) H
  /-- The algebraic 1-cocycle `b = (ν, x)` with values in `G(L)`. -/
  cocycle : AlgebraicCocycle S H
  /-- The relation `σ(ψ) = ψ ∘ Ad(x(w))`, where `w` maps to `σ`. -/
  scalarConj_iso (w : W) : iso.hom.hom.scalarConj (S.rightHom w) =
    (iso.hom ≫ (conjIso (cocycle.toCrossedCocycle w)).hom).hom

namespace AlgebraicInnerTwist

variable {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H : _root_.CommHopfAlgCat.{u} k}

/-- Equality of the three components suffices, even though the isomorphism depends on the form. -/
@[ext]
theorem ext {P Q : AlgebraicInnerTwist S H} (h : P.form = Q.form) (hi : HEq P.iso Q.iso)
    (hc : P.cocycle = Q.cocycle) : P = Q := by
  cases P
  cases Q
  cases h
  cases eq_of_heq hi
  cases hc
  rfl

/-- **The isomorphism `ψ` of a triple `(G', ψ, b)` is an inner twist.** The values of `b` are the
points in the definition of an inner twist. -/
theorem isInnerTwist (P : AlgebraicInnerTwist S H) : IsInnerTwist P.iso :=
  isInnerTwist_iff.mpr <| S.rightHom_surjective.forall.mpr fun w ↦
    ⟨P.cocycle.toCrossedCocycle w, P.scalarConj_iso w⟩

/-- An isomorphism `(G'₁, ψ₁, b₁) ≅ (G'₂, ψ₂, b₂)`: a pair `(f, g)` of an isomorphism
`f : G'₁ ≅ G'₂` over `k` and a point `g ∈ G(L)` with `f ∘ ψ₁ = ψ₂ ∘ Ad(g)` and `b₂ = g • b₁`. -/
structure Hom (P Q : AlgebraicInnerTwist S H) where
  /-- The coordinate map `O(G'₂) ≅ O(G'₁)` of the isomorphism `f : G'₁ ≅ G'₂`. -/
  iso : Q.form ≅ P.form
  /-- The point `g ∈ G(L)`. -/
  point : GaloisPoints k H L
  /-- The relation `f ∘ ψ₁ = ψ₂ ∘ Ad(g)`. -/
  baseChangeMap_comp :
    baseChangeMap (K := L) iso.hom ≫ P.iso.hom = Q.iso.hom ≫ (conjIso point).hom
  /-- The relation `b₂ = g • b₁`. -/
  smul_cocycle : point • P.cocycle = Q.cocycle

attribute [reassoc] Hom.baseChangeMap_comp

variable {P Q R : AlgebraicInnerTwist S H}

/-- An isomorphism `(f, g)` is determined by the point `g`. -/
theorem Hom.ext_point {a b : Hom P Q} (h : a.point = b.point) : a = b := by
  have hiso : a.iso = b.iso := iso_eq_of_baseChangeMap_hom_comp_eq (algebraMap k L).injective
    a.baseChangeMap_comp (h ▸ b.baseChangeMap_comp)
  cases a
  cases b
  cases h
  cases hiso
  rfl

/-- The identity is `(id, 1)`, and the composite of `(f, g)` and `(f', g')` is `(f' ∘ f, g' g)`. -/
noncomputable instance : CategoryStruct (AlgebraicInnerTwist S H) where
  Hom := Hom
  id P :=
    { iso := Iso.refl _
      point := 1
      baseChangeMap_comp := baseChangeMap_refl_hom_comp P.iso
      smul_cocycle := one_smul _ _ }
  comp a b :=
    { iso := b.iso ≪≫ a.iso
      point := b.point * a.point
      baseChangeMap_comp := baseChangeMap_trans_hom_comp a.baseChangeMap_comp b.baseChangeMap_comp
      smul_cocycle := by rw [mul_smul, a.smul_cocycle, b.smul_cocycle] }

/-- An isomorphism `(f, g)` is determined by the point `g`. -/
@[ext]
theorem hom_ext {a b : P ⟶ Q} (h : Hom.point a = Hom.point b) : a = b :=
  Hom.ext_point h

/-- The point of the identity is `1`. -/
@[simp]
theorem id_point (P : AlgebraicInnerTwist S H) : Hom.point (𝟙 P) = 1 :=
  (rfl)

/-- The isomorphism over `k` of the identity is the identity. -/
@[simp]
theorem id_iso (P : AlgebraicInnerTwist S H) : Hom.iso (𝟙 P) = Iso.refl _ :=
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

/-- Every morphism is invertible, with inverse `(f⁻¹, g⁻¹)`. -/
noncomputable instance : Groupoid (AlgebraicInnerTwist S H) where
  id_comp a := hom_ext (by rw [comp_point, id_point, mul_one])
  comp_id a := hom_ext (by rw [comp_point, id_point, one_mul])
  assoc a b c := hom_ext (by simp only [comp_point, mul_assoc])
  inv {P Q} a :=
    { iso := (Hom.iso a).symm
      point := (Hom.point a)⁻¹
      baseChangeMap_comp := baseChangeMap_symm_hom_comp (Hom.baseChangeMap_comp a)
      smul_cocycle := inv_smul_eq_iff.mpr (Hom.smul_cocycle a).symm }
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

section Galois

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, a point `g ∈ G(L)`
with `b₂ = g • b₁` gives the isomorphism `(ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹, g)`. -/
noncomputable def homOfPoint (g : GaloisPoints k H L) (hg : g • P.cocycle = Q.cocycle) : P ⟶ Q :=
  have hF : (Q.iso ≪≫ conjIso g ≪≫ P.iso.symm).hom ≫ P.iso.hom = Q.iso.hom ≫ (conjIso g).hom := by
    simp
  { iso := galoisDescendIso (Q.iso ≪≫ conjIso g ≪≫ P.iso.symm) fun σ ↦ by
      obtain ⟨w, rfl⟩ := S.rightHom_surjective σ
      exact scalarConj_eq_self_of_comp_eq (P.scalarConj_iso w) (Q.scalarConj_iso w)
        (by rw [← hg]; simp) hF
    point := g
    baseChangeMap_comp := by rw [baseChangeMap_galoisDescendIso_hom, hF]
    smul_cocycle := hg }

/-- The point of the isomorphism given by a point `g` is `g`. -/
@[simp]
theorem homOfPoint_point (g : GaloisPoints k H L) (hg : g • P.cocycle = Q.cocycle) :
    Hom.point (homOfPoint g hg) = g :=
  (rfl)

end Galois

/-- **The algebraic 1-cocycle of `(G', ψ, b)` is basic**, if `L` has infinitely many units, for
instance if `L` is an infinite field. The reason is that `Lˣ` acts trivially on `ψ`, so that the
values of the Newton point act trivially on `G_L`. -/
theorem isBasic_mk_cocycle [Infinite Lˣ] (P : AlgebraicInnerTwist S H) :
    (AlgebraicH1.mk P.cocycle).IsBasic := by
  refine AlgebraicH1.isBasic_mk_iff.mpr <|
    isCentralPoint_cocharacter_iff_forall_ofCocharacter.mpr fun z ↦ conjIso_eq_refl_iff.mp ?_
  have h := P.scalarConj_iso (S.inl z)
  rw [S.rightHom_inl, P.cocycle.apply_inl, BialgHom.scalarConj_one] at h
  apply Iso.ext
  rw [← cancel_epi P.iso.hom, Iso.refl_hom, Category.comp_id]
  exact (_root_.CommHopfAlgCat.hom_ext h).symm

/-- The Newton point of `(G', ψ, b)` is fixed by conjugation with the points of `G(L)`, if `L` has
infinitely many units. The reason is that it is central. -/
@[simp]
theorem smul_newtonPoint [Infinite Lˣ] (P : AlgebraicInnerTwist S H) (g : GaloisPoints k H L) :
    g • P.cocycle.newtonPoint = P.cocycle.newtonPoint :=
  smul_cocharacter_eq_self_of_isCentralPoint g (AlgebraicH1.isBasic_mk_iff.mp P.isBasic_mk_cocycle)

/-- Isomorphic triples have the same Newton point, if `L` has infinitely many units. -/
theorem Hom.newtonPoint_eq [Infinite Lˣ] (a : Hom P Q) :
    P.cocycle.newtonPoint = Q.cocycle.newtonPoint :=
  P.isBasic_mk_cocycle.newtonPoint_eq (AlgebraicH1.mk_eq_mk_iff.mpr ⟨a.point, a.smul_cocycle⟩)

/-! ### Constructions -/

variable (S) in
/-- A pure inner twist `(G', ψ, z)` gives the triple `(G', ψ, b)`, where `b` is the inflation of `z`
to `W`. It has trivial Newton point. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def ofPure (P : PureInnerTwist H L) : AlgebraicInnerTwist S H where
  form := P.form
  iso := P.iso
  cocycle := .inflate S (P.cocycle.toCrossedCocycle fun _ _ ↦ by simp)
  scalarConj_iso w := by simpa using P.scalarConj_iso (S.rightHom w)

noncomputable instance : Inhabited (AlgebraicInnerTwist S H) := ⟨ofPure S (.trivial H L)⟩

/-- For a commutative affine group `G`, every algebraic 1-cocycle `b` with values in `G(L)` gives
the triple `(G, id, b)`, whose underlying group is `G` itself. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def ofIsCocomm [Coalgebra.IsCocomm k H] (b : AlgebraicCocycle S H) :
    AlgebraicInnerTwist S H where
  form := H
  iso := Iso.refl _
  cocycle := b
  scalarConj_iso _ := scalarConj_refl_hom_of_conjIso_eq_refl (conjIso_of_isCocomm _)

/-- If `Gal(L/k)` is trivial, for instance if `L = k`, a central cocharacter `ν` of `G_L` gives the
triple `(G, id, ν)`, whose underlying group is `G` itself. Here `ν` also denotes the algebraic
1-cocycle with Newton point `ν`. -/
-- Exposed because the types of the other components depend on the component `form`.
@[expose, simps]
noncomputable def ofCentralCocharacter [Subsingleton (L ≃ₐ[k] L)]
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L)
    (hν : HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (WithConv.toConv ν.toAlgHom)) :
    AlgebraicInnerTwist S H where
  form := H
  iso := Iso.refl _
  cocycle := .ofCocharacter ν
  scalarConj_iso w := scalarConj_refl_hom_of_conjIso_eq_refl <| conjIso_eq_refl_iff.mpr <| by
    obtain ⟨z, rfl⟩ := S.inl_surjective w
    rw [AlgebraicCocycle.apply_inl, AlgebraicCocycle.newtonPoint_ofCocharacter]
    exact isCentralPoint_ofCocharacter hν z

end AlgebraicInnerTwist

end TauCeti
