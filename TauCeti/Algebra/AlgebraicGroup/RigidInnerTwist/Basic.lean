/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# Rigid inner twists of an affine group

Let `G` be an affine group over a field `k`, let `L/k` be a field extension, and let
`π : W → Gal(L/k)` be a homomorphism of groups, for instance the projection of an extension `W` of
the Galois group. The action of `W` on `G(L)` is a parameter. The intended action
is through `π`, as required by `hact` in the descent argument. Let `Z` be a subgroup of `G(L)`,
for instance the points of a finite central subgroup of `G`.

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
* `TauCeti.RigidInnerTwist.map`: pullback along a compatible homomorphism over the Galois group
  and enlargement of the subgroup.
* `TauCeti.RigidInnerTwist.Hom.map`, `TauCeti.RigidInnerTwist.mapFunctor`:
  pullback on the groupoids of rigid inner twists.
* `TauCeti.RigidInnerTwist.homOfPoint`: the isomorphism of a point `g` with
  `z₂(w) = g z₁(w) w(g)⁻¹`.
* `TauCeti.RigidInnerTwist.ofIsCocomm`: the rigid inner twist `(G, id, z)` of a commutative group.

## Main results

* `TauCeti.RigidInnerTwist.isInnerTwist`: if `π` is surjective, the isomorphism `ψ` of a rigid
  inner twist is an inner twist in the sense of `TauCeti.GaloisPoints.IsInnerTwist`.
* `TauCeti.RigidInnerTwist.ext`: the form, splitting isomorphism and cocycle determine a twist.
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
`W` in `G(L)` with values in `Z` on the kernel of `π` and `ψ⁻¹ ∘ π(w)(ψ) = Ad(z(w))` for all `w`.
The action on `G(L)` is a parameter. Descent assumes it factors through `π` via `hact`. -/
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

/-- **The isomorphism of a rigid inner twist is an inner twist**, if `π : W → Gal(L/k)` is
surjective. The values of the cocycle are the points in the definition of an inner twist. -/
theorem isInnerTwist (P : RigidInnerTwist H π Z) (hπ : Function.Surjective π) :
    IsInnerTwist P.iso :=
  isInnerTwist_iff.mpr <| hπ.forall.mpr fun w ↦ ⟨P.cocycle w, P.scalarConj_iso w⟩

section Map

variable {W' : Type*} [Group W'] [TopologicalSpace W']
  [MulDistribMulAction W' (GaloisPoints k H L)] {π' : W' →* (L ≃ₐ[k] L)}
  {Z' : Subgroup (GaloisPoints k H L)}

/-- Pull a rigid inner twist back along a continuous homomorphism over the Galois group
that respects the actions on `G(L)`, and enlarge the subgroup from `Z` to `Z'`. -/
-- Keep the form transparent so simp can identify the source of the projected isomorphism.
@[simps]
noncomputable abbrev map (φ : W' →ₜ* W) (hφ : ∀ w, π' w = π (φ w))
    (hact : ∀ (w : W') (g : GaloisPoints k H L), w • g = φ w • g)
    (hZ : Z ≤ Z') (P : RigidInnerTwist H π Z) : RigidInnerTwist H π' Z' where
  form := P.form
  iso := P.iso
  cocycle := P.cocycle.map φ (.id _) fun w g ↦ by simpa using (hact w g).symm
  scalarConj_iso w := by
    rw [hφ, P.scalarConj_iso]
    simp
  cocycle_mem n hn := by
    have hn' : φ n ∈ π.ker := by
      rw [MonoidHom.mem_ker, ← hφ]
      exact MonoidHom.mem_ker.mp hn
    simpa using hZ (P.cocycle_mem (φ n) hn')

/-- Pullback along the identity with unchanged subgroup fixes every rigid inner twist. -/
@[simp]
theorem map_id (P : RigidInnerTwist H π Z) :
    map (π' := π) (.id W) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (le_refl Z) P = P := by
  cases P
  unfold map
  congr 1
  exact NonabelianH1.Cocycle.map_id _

/-- Successive pullbacks agree with pullback along the composite homomorphism. -/
@[simp]
theorem map_map {W'' : Type*} [Group W''] [TopologicalSpace W'']
    [MulDistribMulAction W'' (GaloisPoints k H L)] {π'' : W'' →* (L ≃ₐ[k] L)}
    {Z'' : Subgroup (GaloisPoints k H L)} (φ : W' →ₜ* W) (hφ : ∀ w, π' w = π (φ w))
    (hact : ∀ (w : W') (g : GaloisPoints k H L), w • g = φ w • g) (hZ : Z ≤ Z')
    (ψ : W'' →ₜ* W') (hψ : ∀ w, π'' w = π' (ψ w))
    (hact' : ∀ (w : W'') (g : GaloisPoints k H L), w • g = ψ w • g) (hZ' : Z' ≤ Z'')
    (P : RigidInnerTwist H π Z) :
    map ψ hψ hact' hZ' (map φ hφ hact hZ P) =
      map (φ.comp ψ) (fun w ↦ (hψ w).trans (hφ (ψ w)))
        (fun w g ↦ (hact' w g).trans (hact (ψ w) g)) (hZ.trans hZ') P := by
  unfold map
  congr 1
  exact NonabelianH1.Cocycle.map_map P.cocycle φ (.id _) (fun w g ↦ by
    simpa using (hact w g).symm) ψ (.id _) (fun w g ↦ by simpa using (hact' w g).symm)

end Map

/-- Equality of the three components suffices, even though the isomorphism depends on the form. -/
@[ext]
theorem ext {P Q : RigidInnerTwist H π Z} (h : P.form = Q.form)
    (hi : HEq P.iso Q.iso) (hc : P.cocycle = Q.cocycle) : P = Q := by
  cases P
  cases Q
  cases h
  cases eq_of_heq hi
  cases hc
  rfl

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

/-- The isomorphism over `k` of the inverse is the inverse. -/
@[simp]
theorem inv_iso (a : P ⟶ Q) : Hom.iso (inv a) = (Hom.iso a).symm := by
  apply Iso.ext
  rw [Iso.symm_hom, ← Iso.comp_hom_eq_id, ← Iso.trans_hom, ← comp_iso, IsIso.hom_inv_id, id_iso,
    Iso.refl_hom]

section MapFunctor

variable {W' : Type*} [Group W'] [TopologicalSpace W']
  [MulDistribMulAction W' (GaloisPoints k H L)] {π' : W' →* (L ≃ₐ[k] L)}
  {Z' : Subgroup (GaloisPoints k H L)}
  (φ : W' →ₜ* W) (hφ : ∀ w, π' w = π (φ w))
  (hact : ∀ (w : W') (g : GaloisPoints k H L), w • g = φ w • g) (hZ : Z ≤ Z')

/-- Pullback sends an isomorphism to the same pair of an isomorphism over the base field
and a point. -/
noncomputable def Hom.map (a : Hom P Q) :
    RigidInnerTwist.map φ hφ hact hZ P ⟶ RigidInnerTwist.map φ hφ hact hZ Q where
  iso := Hom.iso (P := P) (Q := Q) a
  point := a.point
  baseChangeMap_comp := Hom.baseChangeMap_comp (P := P) (Q := Q) a
  cocycle_eq w := by
    simpa [hact w a.point] using a.cocycle_eq (φ w)

/-- Pullback preserves the point of an isomorphism. -/
@[simp]
theorem Hom.map_point (a : Hom P Q) :
    Hom.point (a.map φ hφ hact hZ) = a.point :=
  (rfl)

/-- Pullback preserves the isomorphism over the base field. -/
@[simp]
theorem Hom.map_iso (a : Hom P Q) :
    Hom.iso (a.map φ hφ hact hZ) = a.iso :=
  (rfl)

/-- Pullback preserves the identity. -/
@[simp]
theorem Hom.map_id (P : RigidInnerTwist H π Z) :
    Hom.map φ hφ hact hZ (𝟙 P) = 𝟙 (RigidInnerTwist.map φ hφ hact hZ P) := by
  apply hom_ext
  simp only [Hom.map_point, id_point]

/-- Pullback preserves composition. -/
@[simp]
theorem Hom.map_comp (a : P ⟶ Q) (b : Q ⟶ R) :
    Hom.map φ hφ hact hZ (a ≫ b) = Hom.map φ hφ hact hZ a ≫ Hom.map φ hφ hact hZ b := by
  apply hom_ext
  simp only [Hom.map_point, comp_point]

/-- Pullback along a compatible homomorphism over the Galois group and enlargement of the
subgroup define a functor. -/
-- Keep the object transparent for the dependent type of the isomorphism over k.
@[simps obj]
noncomputable abbrev mapFunctor : RigidInnerTwist H π Z ⥤ RigidInnerTwist H π' Z' where
  obj := map φ hφ hact hZ
  map {X Y} a := Hom.map (P := X) (Q := Y) φ hφ hact hZ a
  map_id := Hom.map_id φ hφ hact hZ
  map_comp {X Y T} a b := Hom.map_comp (P := X) (Q := Y) (R := T) φ hφ hact hZ a b

end MapFunctor

section Galois

/-- The isomorphism `ψ₂ ∘ Ad(g) ∘ ψ₁⁻¹` over `L`, in coordinates. -/
private noncomputable def isoOfPoint (P Q : RigidInnerTwist H π Z) (g : GaloisPoints k H L) :
    baseChange (K := L) Q.form ≅ baseChange (K := L) P.form :=
  Q.iso ≪≫ conjIso g ≪≫ P.iso.symm

/-- The comparison over `L` intertwines the two splitting isomorphisms up to conjugation. -/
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
  scalarConj_iso _ := by exact scalarConj_refl_hom_of_conjIso_eq_refl (conjIso_of_isCocomm _)
  cocycle_mem := hz

end RigidInnerTwist

end TauCeti
