/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing
import Mathlib.Tactic.Abel
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The cube class of a line bundle

For a class `c` on a monoid scheme `G` over `S`, the cube class is the alternating product of the
pullbacks of `c` along the partial products of the three coordinates of `G ×ₛ G ×ₛ G`. The term
for the empty product accounts for the restriction of the line bundle to the unit section.

The cube class tests multiplicativity of `LineBundleClass.pairing`. Its pullback by three
`T`-points is the quotient of the pairing on the product of the first two points by the product
of their individual pairings. If the cube class is trivial, the pairing is multiplicative in
both arguments on all test schemes over `S`. Cube classes are compatible with arbitrary base
change of a monoid scheme.

## References

* J. S. Milne, *Abelian Varieties* (2008), Corollary 5.2.
* B. Conrad, *Abelian Varieties*, notes by T. Feng (2015), Theorem 3.1.6.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {S : AlgebraicGeometry.Scheme.{u}}

section Monoid

variable {G : Over S} [MonObj G]

/-- The cube construction as a homomorphism from the Picard group of `G` to that of
`G ×ₛ G ×ₛ G`. The empty subset contributes the inverse of the pullback by the unit
section composed with the structure morphism. -/
noncomputable def cubeClass : LineBundleClass G.left →* LineBundleClass ((G ⊗ G) ⊗ G).left :=
  let x := fst (G ⊗ G) G ≫ fst G G
  let y := fst (G ⊗ G) G ≫ snd G G
  let z := snd (G ⊗ G) G
  pairingClassHom (x * y) z / (pairingClassHom x z * pairingClassHom y z)

/-- The cube class is the alternating product over the eight subsets of three coordinates. -/
lemma cubeClass_eq (c : LineBundleClass G.left) :
    let x := fst (G ⊗ G) G ≫ fst G G
    let y := fst (G ⊗ G) G ≫ snd G G
    let z := snd (G ⊗ G) G
    cubeClass c = pullback ((x * y) * z).left c * pullback x.left c * pullback y.left c *
      pullback z.left c / (pullback (x * y).left c * pullback (x * z).left c *
        pullback (y * z).left c * pullback (1 : (G ⊗ G) ⊗ G ⟶ G).left c) := by
  apply Additive.ofMul.injective
  simp only [cubeClass, MonoidHom.div_apply, MonoidHom.mul_apply, pairingClassHom_apply,
    pairing_def, ofMul_mul, ofMul_inv, ofMul_div]
  abel

/-- The cube class pulled back along three points measures multiplicativity of the pairing
in the first argument. -/
-- Rewrite before `Over.lift_left` unfolds the slice lifts.
@[simp↓]
lemma pullback_cubeClass (c : LineBundleClass G.left) {T : Over S} (x y z : T ⟶ G) :
    pullback (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x y) z).left
      (cubeClass c) =
      pairing c (x * y) z / (pairing c x z * pairing c y z) := by
  simp only [cubeClass, MonoidHom.div_apply, MonoidHom.mul_apply, pairingClassHom_apply]
  simp only [div_eq_mul_inv, pullback_mul, pullback_inv, pullback_pairing,
    MonObj.comp_mul, lift_fst_assoc, lift_fst, lift_snd]

/-- The cube class is trivial exactly when the pairing is multiplicative in its first argument
on every test scheme. -/
lemma cubeClass_eq_one_iff (c : LineBundleClass G.left) :
    cubeClass c = 1 ↔ ∀ (T : Over S) (x y z : T ⟶ G),
      pairing c (x * y) z = pairing c x z * pairing c y z := by
  constructor
  · intro h T x y z
    exact div_eq_one.mp (by simpa only [h, pullback_one] using (pullback_cubeClass c x y z).symm)
  · intro h
    simp only [cubeClass, MonoidHom.div_apply, MonoidHom.mul_apply, pairingClassHom_apply,
      div_eq_one]
    exact h _ _ _ _

/-- A trivial cube class makes the pairing multiplicative in its first argument. -/
lemma pairing_mul_left_of_cubeClass_eq_one {c : LineBundleClass G.left} (h : cubeClass c = 1)
    {T : Over S} (x y z : T ⟶ G) :
    pairing c (x * y) z = pairing c x z * pairing c y z :=
  (cubeClass_eq_one_iff c).mp h T x y z

/-- A trivial cube class makes the pairing multiplicative in its second argument. -/
lemma pairing_mul_right_of_cubeClass_eq_one {c : LineBundleClass G.left} (h : cubeClass c = 1)
    {T : Over S} (x y z : T ⟶ G) :
    pairing c x (y * z) = pairing c x y * pairing c x z := by
  have hAssoc := pairing_mul_pairing_assoc c x y z
  rw [pairing_mul_left_of_cubeClass_eq_one h, ← mul_assoc] at hAssoc
  exact (mul_right_cancel hAssoc).symm

/-- The pairing of a class with trivial cube is a monoid homomorphism in each point variable. -/
noncomputable def pairingHom {c : LineBundleClass G.left} (hc : cubeClass c = 1) (T : Over S) :
    (T ⟶ G) →* ((T ⟶ G) →* LineBundleClass T.left) where
  toFun x :=
    { toFun := pairing c x
      map_one' := pairing_one_right c x
      map_mul' := pairing_mul_right_of_cubeClass_eq_one hc x }
  map_one' := MonoidHom.ext (pairing_one_left c)
  map_mul' x y := MonoidHom.ext (pairing_mul_left_of_cubeClass_eq_one hc x y)

/-- Evaluating the two homomorphisms of the pairing recovers its value at the given points. -/
@[simp]
lemma pairingHom_apply {c : LineBundleClass G.left} (hc : cubeClass c = 1) {T : Over S}
    (x y : T ⟶ G) : pairingHom hc T x y = pairing c x y := (rfl)

/-- A class pulled back from the base has trivial cube class. -/
-- Rewrite before simp unfolds the underlying scheme of the triple product.
@[simp↓]
lemma cubeClass_pullback_hom (d : LineBundleClass S) :
    cubeClass (pullback G.hom d) = 1 := by
  simp only [cubeClass, MonoidHom.div_apply, MonoidHom.mul_apply, pairingClassHom_apply,
    pairing_pullback_hom, mul_one, div_one]

/-- Tensoring with a line bundle pulled back from the base does not change the cube class.
In particular the cube class can be computed after normalizing the bundle at the unit. -/
@[simp↓]
lemma cubeClass_mul_pullback (c : LineBundleClass G.left) (d : LineBundleClass S) :
    cubeClass (c * pullback G.hom d) = cubeClass c := by
  simp only [map_mul, cubeClass_pullback_hom, mul_one]

end Monoid

/-- For a class with trivial cube, inverting the second point inverts the pairing. -/
lemma pairing_inv_right_of_cubeClass_eq_one {G : Over S} [GrpObj G] {c : LineBundleClass G.left}
    (hc : cubeClass c = 1) {T : Over S} (x y : T ⟶ G) :
    pairing c x y⁻¹ = (pairing c x y)⁻¹ := by
  simpa only [pairingHom_apply] using map_inv (pairingHom hc T x) y

section BaseChange

open scoped CategoryTheory.Obj

variable {S' : AlgebraicGeometry.Scheme.{u}} (s : S' ⟶ S) {G : Over S} [MonObj G]

/-- The cube of the base-changed line-bundle class is the pullback of the original cube
along the canonical map of triple products. -/
lemma cubeClass_pullback_fst (c : LineBundleClass G.left) :
    let F := Over.pullback s
    let π₃ := (Functor.LaxMonoidal.μ F G G ▷ F.obj G) ≫
      Functor.LaxMonoidal.μ F (G ⊗ G) G
    cubeClass (G := F.obj G) (pullback (Limits.pullback.fst G.hom s) c) =
      pullback (π₃.left ≫ Limits.pullback.fst ((G ⊗ G) ⊗ G).hom s) c.cubeClass := by
  let F := Over.pullback s
  let H := F.obj G
  let T := (H ⊗ H) ⊗ H
  let x := fst (H ⊗ H) H ≫ fst H H
  let y := fst (H ⊗ H) H ≫ snd H H
  let z := snd (H ⊗ H) H
  let π₃ := (Functor.LaxMonoidal.μ F G G ▷ H) ≫
    Functor.LaxMonoidal.μ F (G ⊗ G) G
  let a := Over.mapPullbackAdj s
  let π₃' := (a.homEquiv T ((G ⊗ G) ⊗ G)).symm π₃
  let e := (a.homEquiv T G).symm
  have hπ : π₃'.left = π₃.left ≫ Limits.pullback.fst ((G ⊗ G) ⊗ G).hom s := by
    simp only [π₃', a, Adjunction.homEquiv_counit, Over.comp_left, Over.map_map_left,
      Over.mapPullbackAdj_counit_app, Over.homMk_left]
  dsimp only
  rw [← hπ]
  have hl : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x y) z = 𝟙 T := by
    dsimp only [x, y, z, T]
    rw [← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd]
  -- The comparison map projects to the adjoints of the three base-changed projections.
  have hx : π₃' ≫ fst (G ⊗ G) G ≫ fst G G = e x := by
    simp only [π₃', e, ← a.homEquiv_naturality_right_symm,
      Functor.map_comp, π₃, Category.assoc, Functor.Monoidal.μ_fst_assoc, whiskerRight_fst_assoc,
      Functor.Monoidal.μ_fst, x, H, F]
  have hy : π₃' ≫ fst (G ⊗ G) G ≫ snd G G = e y := by
    simp only [π₃', e, ← a.homEquiv_naturality_right_symm,
      Functor.map_comp, π₃, Category.assoc, Functor.Monoidal.μ_fst_assoc, whiskerRight_fst_assoc,
      Functor.Monoidal.μ_snd, y, H, F]
  have hz : π₃' ≫ snd (G ⊗ G) G = e z := by
    simp only [π₃', e, ← a.homEquiv_naturality_right_symm,
      π₃, Category.assoc, Functor.Monoidal.μ_snd, whiskerRight_snd, z, H, F]
  have hp : π₃' = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (e x) (e y))
      (e z) := by
    ext <;> simp only [Category.assoc, lift_fst, lift_snd, hx, hy, hz]
  rw [hp, pullback_cubeClass]
  have hmul : e (x * y) = e x * e y := Over.mapPullbackAdj_homEquiv_symm_mul s x y
  rw [← hmul]
  have hbase := pullback_cubeClass (pullback (Limits.pullback.fst G.hom s) c) x y z
  rw [hl, Over.id_left, pullback_id] at hbase
  simpa only [pairing_pullback_fst] using hbase

/-- A trivial cube class remains trivial after any base change of the monoid scheme. -/
lemma cubeClass_pullback_fst_eq_one {c : LineBundleClass G.left} (hc : cubeClass c = 1) :
    cubeClass (G := (Over.pullback s).obj G) (pullback (Limits.pullback.fst G.hom s) c) = 1 := by
  rw [cubeClass_pullback_fst s c]
  rw [hc, pullback_one]

end BaseChange

end TauCeti.AlgebraicGeometry.LineBundleClass
