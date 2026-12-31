/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
import Mathlib.Tactic.Abel
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The cube class of a line bundle

For a class `c` on a monoid scheme `G` over `S`, the cube class is the alternating product of the
pullbacks of `c` along the partial products of the three coordinates of `G ×ₛ G ×ₛ G`. The term
for the empty product accounts for the restriction of the line bundle to the unit section.

The cube class tests multiplicativity of `LineBundleClass.pairing`. Its pullback by three
`T`-points is the quotient of the pairing on the product of the first two points by the product
of their individual pairings. If the cube class is trivial, the pairing is multiplicative in
both arguments on all test schemes over `S`; on a group scheme, the pairing of a point with
itself is then determined by pullbacks along the point and its inverse, and a symmetric class
satisfies the parallelogram law. Translating a class by an `S`-point of `G` does not change its
pairing (`pairing_pullback_mulLeft_of_cubeClass_eq_one`). Cube classes are natural along
homomorphisms of monoid schemes, so trivial cube classes are preserved by pullback along them.
Cube classes are compatible with arbitrary base change of a monoid scheme.

A trivial cube class gives the theorem of the square on test points,
`(x y z)^*c · z^*c = (x z)^*c · (y z)^*c · ⟨x, y⟩_c`
(`pullback_mul_mul_mul_pullback_of_cubeClass_eq_one`). If `c` is also trivial along the unit
section, the pullbacks along the seven nonempty partial products of three points satisfy
`(x y z)^*c · x^*c · y^*c · z^*c = (x y)^*c · (x z)^*c · (y z)^*c`
(`pullback_mul_mul_mul_pullback_mul_pullback_mul_pullback_of_cubeClass_eq_one_of_unit_eq_one`).

## References

* J. S. Milne, *Abelian Varieties* (2008), Corollary 5.2 and Theorem 5.5.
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
  simp only [cubeClass, div_apply, mul_apply, pairingClassHom_apply,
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
  simp only [cubeClass, div_apply, mul_apply, pairingClassHom_apply]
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
    simp only [cubeClass, div_apply, mul_apply, pairingClassHom_apply,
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

/-- **The theorem of the square** on test points. For a class with trivial cube,
`(x y z)^*c · z^*c = (x z)^*c · (y z)^*c · ⟨x, y⟩_c` for all `T`-points `x`, `y`, `z`. Taking
`T = G`, `z = 𝟙 G` and for `x`, `y` the constant points at `S`-points `a`, `b`, this says that the
left translates satisfy `t_{a b}^*c · c = t_a^*c · t_b^*c` up to the pullback of the class
`⟨a, b⟩_c` from the base. -/
lemma pullback_mul_mul_mul_pullback_of_cubeClass_eq_one {c : LineBundleClass G.left}
    (h : cubeClass c = 1) {T : Over S} (x y z : T ⟶ G) :
    pullback (x * y * z).left c * pullback z.left c =
      pullback (x * z).left c * pullback (y * z).left c * pairing c x y := by
  have hxy := pairing_mul_left_of_cubeClass_eq_one h x y z
  rw [← div_eq_one] at hxy ⊢
  refine Eq.trans ?_ hxy
  apply Additive.ofMul.injective
  simp only [pairing_def, ofMul_div, ofMul_mul, ofMul_inv]
  abel

/-- **The seven-term identity.** For a class with trivial cube that is trivial along the unit
section, `(x y z)^*c · x^*c · y^*c · z^*c = (x y)^*c · (x z)^*c · (y z)^*c` for all `T`-points `x`,
`y`, `z`. -/
lemma pullback_mul_mul_mul_pullback_mul_pullback_mul_pullback_of_cubeClass_eq_one_of_unit_eq_one
    {c : LineBundleClass G.left} (h : cubeClass c = 1) (hunit : pullback η[G].left c = 1)
    {T : Over S} (x y z : T ⟶ G) :
    pullback (x * y * z).left c * pullback x.left c * pullback y.left c * pullback z.left c =
      pullback (x * y).left c * pullback (x * z).left c * pullback (y * z).left c := by
  have hxyz := pullback_mul_mul_mul_pullback_of_cubeClass_eq_one h x y z
  rw [pairing_def, pullback_one_point hunit] at hxyz
  rw [← div_eq_one] at hxyz ⊢
  refine Eq.trans ?_ hxyz
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- For a class with trivial cube, translating the class by an `S`-point `a` of `G` does not
change its pairing: `⟨x, y⟩_{t_a^*c} = ⟨x, y⟩_c`, where `t_a = TauCeti.MonObj.mulLeft a` is left
multiplication `g ↦ a g`. -/
lemma pairing_pullback_mulLeft_of_cubeClass_eq_one {c : LineBundleClass G.left}
    (hc : cubeClass c = 1) (a : 𝟙_ (Over S) ⟶ G) {T : Over S} (x y : T ⟶ G) :
    pairing (pullback (MonObj.mulLeft a).left c) x y = pairing c x y := by
  have h := pairing_mul_left_of_cubeClass_eq_one hc (toUnit T ≫ a) x y
  rw [← div_eq_iff_eq_mul'] at h
  rw [← h]
  simp only [pairing_def, pullback_comp, ← Over.comp_left, MonObj.comp_mulLeft,
    _root_.mul_one, _root_.mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_div]
  abel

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
  simp only [cubeClass, div_apply, mul_apply, pairingClassHom_apply,
    pairing_pullback_hom, mul_one, div_one]

/-- Tensoring with a line bundle pulled back from the base does not change the cube class.
In particular the cube class can be computed after normalizing the bundle at the unit. -/
@[simp↓]
lemma cubeClass_mul_pullback (c : LineBundleClass G.left) (d : LineBundleClass S) :
    cubeClass (c * pullback G.hom d) = cubeClass c := by
  simp only [map_mul, cubeClass_pullback_hom, mul_one]

/-- The cube class is natural along homomorphisms of monoid schemes: the cube of the pullback
of `c` along `f : H ⟶ G` is the pullback of the cube of `c` along `f × f × f`. -/
lemma cubeClass_pullback {H : Over S} [MonObj H] (f : H ⟶ G) [IsMonHom f]
    (c : LineBundleClass G.left) :
    cubeClass (pullback f.left c) = pullback ((f ⊗ₘ f) ⊗ₘ f).left (cubeClass c) := by
  simp only [cubeClass, div_apply, mul_apply, pairingClassHom_apply]
  simp only [div_eq_mul_inv, pullback_mul, pullback_inv, pullback_pairing,
    pairing_pullback, MonObj.comp_mul, MonObj.mul_comp, Category.assoc, tensorHom_fst,
    tensorHom_snd, tensorHom_fst_assoc]

/-- A trivial cube class stays trivial under pullback along a homomorphism of monoid schemes. -/
-- Rewrite before simp unfolds the underlying scheme of the triple product.
@[simp↓]
lemma cubeClass_pullback_eq_one {H : Over S} [MonObj H] (f : H ⟶ G) [IsMonHom f]
    {c : LineBundleClass G.left} (hc : cubeClass c = 1) :
    cubeClass (pullback f.left c) = 1 := by
  rw [cubeClass_pullback, hc, pullback_one]

end Monoid

/-- For a class with trivial cube, inverting the second point inverts the pairing. -/
lemma pairing_inv_right_of_cubeClass_eq_one {G : Over S} [GrpObj G] {c : LineBundleClass G.left}
    (hc : cubeClass c = 1) {T : Over S} (x y : T ⟶ G) :
    pairing c x y⁻¹ = (pairing c x y)⁻¹ := by
  simpa only [pairingHom_apply] using map_inv (pairingHom hc T x) y

/-- For a class with trivial cube, the pairing is bimultiplicative also for integer powers:
`⟨xᵐ, yⁿ⟩_c = ⟨x, y⟩_c ^ (m n)`. -/
lemma pairing_zpow_zpow_of_cubeClass_eq_one {G : Over S} [GrpObj G] {c : LineBundleClass G.left}
    (hc : cubeClass c = 1) {T : Over S} (x y : T ⟶ G) (m n : ℤ) :
    pairing c (x ^ m) (y ^ n) = pairing c x y ^ (m * n) := by
  simp only [← pairingHom_apply hc, map_zpow, pow_apply, ← zpow_mul]

/-- For a class with trivial cube, the pairing of a point with itself is the product of the
pullbacks along the point and along its inverse, both normalized at the unit point. -/
lemma pairing_self_of_cubeClass_eq_one {G : Over S} [GrpObj G] {c : LineBundleClass G.left}
    (hc : cubeClass c = 1) {T : Over S} (x : T ⟶ G) :
    pairing c x x =
      (pullback x.left c / pullback (1 : T ⟶ G).left c) *
      (pullback (x⁻¹).left c / pullback (1 : T ⟶ G).left c) := by
  have h := div_pullback_one_mul c x x⁻¹
  rw [mul_inv_cancel, div_self', pairing_inv_right_of_cubeClass_eq_one hc, ← div_eq_mul_inv] at h
  exact (div_eq_one.mp h.symm).symm

/-- A symmetric class with trivial cube satisfies the parallelogram law. In particular,
the sum–difference map pulls the exterior product of a normalized symmetric class with
itself back to the exterior product of its squares. -/
lemma parallelogramLaw_of_cubeClass_eq_one {G : Over S} [GrpObj G] {c : LineBundleClass G.left}
    (hc : cubeClass c = 1) (hsym : pullback ι[G].left c = c) : ParallelogramLaw c := by
  rw [parallelogramLaw_iff]
  intro T x y
  have hy : pullback (y⁻¹).left c = pullback y.left c := by rw [pullback_inv_point, hsym]
  calc
    _ = (pairing c x y * pairing c x y⁻¹) * (pullback x.left c * pullback y.left c) ^ 2 := by
      rw [div_eq_mul_inv x y, pairing_def, pairing_def, hy]
      apply Additive.ofMul.injective
      simp only [pow_two, ofMul_mul, ofMul_inv]
      abel
    _ = _ := by rw [pairing_inv_right_of_cubeClass_eq_one hc, mul_inv_cancel, _root_.one_mul]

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
  let x := fst (H ⊗ H) H ≫ fst H H
  let y := fst (H ⊗ H) H ≫ snd H H
  let z := snd (H ⊗ H) H
  let e := ((Over.mapPullbackAdj s).homEquiv ((H ⊗ H) ⊗ H) G).symm
  have hl : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift x y) z =
      𝟙 ((H ⊗ H) ⊗ H) := by
    dsimp only [x, y, z]
    rw [← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd]
  -- The comparison map is the transpose of the triple of base-changed projections.
  have hp : ((Over.mapPullbackAdj s).homEquiv _ _).symm
      ((Functor.LaxMonoidal.μ F G G ▷ H) ≫ Functor.LaxMonoidal.μ F (G ⊗ G) G) =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (e x) (e y)) (e z) := by
    rw [← Category.id_comp (Functor.LaxMonoidal.μ F G G ▷ H), ← hl, lift_whiskerRight,
      Over.mapPullbackAdj_homEquiv_symm_lift_comp_μ,
      Over.mapPullbackAdj_homEquiv_symm_lift_comp_μ]
  dsimp only
  rw [← Over.mapPullbackAdj_homEquiv_symm_left, hp, pullback_cubeClass,
    ← (Over.mapPullbackAdj s).homEquiv_symm_mul]
  have hbase := pullback_cubeClass (pullback (Limits.pullback.fst G.hom s) c) x y z
  rw [hl, Over.id_left, pullback_id] at hbase
  simpa only [pairing_pullback_fst] using hbase

/-- A trivial cube class remains trivial after any base change of the monoid scheme. -/
-- Rewrite before simp unfolds the underlying schemes of the base change.
@[simp↓]
lemma cubeClass_pullback_fst_eq_one {c : LineBundleClass G.left} (hc : cubeClass c = 1) :
    cubeClass (G := (Over.pullback s).obj G) (pullback (Limits.pullback.fst G.hom s) c) = 1 := by
  rw [cubeClass_pullback_fst s c]
  rw [hc, pullback_one]

/-- The cube class of the base-changed class is trivial exactly when the original cube class
becomes trivial after base change: the canonical map of triple products is an isomorphism. -/
lemma cubeClass_pullback_fst_eq_one_iff (c : LineBundleClass G.left) :
    cubeClass (G := (Over.pullback s).obj G) (pullback (Limits.pullback.fst G.hom s) c) = 1 ↔
      pullback (Limits.pullback.fst ((G ⊗ G) ⊗ G).hom s) c.cubeClass = 1 := by
  let π₃ := (Functor.LaxMonoidal.μ (Over.pullback s) G G ▷ (Over.pullback s).obj G) ≫
    Functor.LaxMonoidal.μ (Over.pullback s) (G ⊗ G) G
  -- `π₃.left` is `(Over.forget _).map π₃`, the form in which instance search sees the isomorphism.
  have : IsIso π₃.left := inferInstanceAs (IsIso ((Over.forget _).map π₃))
  rw [cubeClass_pullback_fst s c, ← pullback_comp]
  simpa only [pullbackEquiv_apply, asIso_hom] using (pullbackEquiv (asIso π₃.left)).map_eq_one_iff

end BaseChange

end TauCeti.AlgebraicGeometry.LineBundleClass
