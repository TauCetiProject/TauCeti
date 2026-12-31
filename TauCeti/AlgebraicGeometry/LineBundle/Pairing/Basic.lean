/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.Tactic.Abel
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The pairing of a line bundle class on a group scheme

Let `G` be a monoid object of `Over S`, for instance a group scheme over `S`. Its `T`-points
`x y : T ⟶ G`, for `T` over `S`, form a monoid (Mathlib's scoped instance
`CategoryTheory.Hom.monoid`), written multiplicatively like the Picard group
`LineBundleClass`. A class `c` of line bundles on `G` pulls back along a `T`-point `x` to the
class `x^*c = LineBundleClass.pullback x.left c` on `T`. This file defines

* `LineBundleClass.pairing c x y = (x y)^*c · (x^*c)⁻¹ · (y^*c)⁻¹ · 1^*c`, a class on `T`, which
  measures how far `x ↦ x^*c` is from being multiplicative; written additively it is
  `⟨x, y⟩_c = (x + y)^*c − x^*c − y^*c + 0^*c`;
* `LineBundleClass.normalizedPullback c T`, the function `x ↦ x^*c · (1^*c)⁻¹` from the `T`-points
  of `G` to the classes on `T`, both written additively. If `G` is a commutative group object, its
  polarisation is the pairing (`LineBundleClass.polar_normalizedPullback`). It is a homomorphism
  in the class (`LineBundleClass.normalizedPullbackClassHom`);
* `LineBundleClass.ParallelogramLaw c`, for a group object `G`: for every `T` over `S` and all
  `T`-points `x`, `y`, `(x y)^*c · (x / y)^*c · (1^*c)² = (x^*c · y^*c)²`; additively,
  `(x + y)^*c + (x − y)^*c + 2·0^*c = 2(x^*c + y^*c)`.

The pairing is natural in `T` (`LineBundleClass.pullback_pairing`), trivial when one point is the
unit (`LineBundleClass.pairing_one_left`, `LineBundleClass.pairing_one_right`), and a group
homomorphism in the class (`LineBundleClass.pairingClassHom`, with `LineBundleClass.pairing_pow`
and `LineBundleClass.pairing_zpow`), compatible with pullback along monoid homomorphisms
(`LineBundleClass.pairing_pullback`), and symmetric on a commutative monoid object
(`LineBundleClass.pairing_comm`). Pullback along the inverse of a
point is pullback along the point of the pullback along the inversion
(`LineBundleClass.pullback_inv_point`). If an endomorphism `g` is adjoint to `f` for the
pairing, then so are their powers (`LineBundleClass.pairing_comp_pow_eq_of_adjoint`). The classes
satisfying the parallelogram law form a subgroup (`LineBundleClass.ParallelogramLaw.one`,
`LineBundleClass.ParallelogramLaw.mul`, `LineBundleClass.ParallelogramLaw.inv`), and the law passes
to pullbacks along homomorphisms (`LineBundleClass.ParallelogramLaw.pullback`) and is stable under
base change (`LineBundleClass.ParallelogramLaw.baseChange`).

## References

* The definitions follow the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.Pic.atPoint`, `New.Pic.pairing`,
  `New.Pic.ParallelogramLaw`).
* `LineBundleClass.pairing_comm` and `LineBundleClass.pairing_pullback` state
  `New.Variety.pairing_comm` and `New.Variety.pairing_comp` of `Lib/Shimura/AbelianScheme/Pairings`
  in the same repository and commit.
* `LineBundleClass.pairing_pow`, `LineBundleClass.pairing_zpow`, `LineBundleClass.pairing_pullback`
  and `LineBundleClass.pairing_comm` are adapted from
  [Tau Ceti PR #50491](https://github.com/TauCetiProject/TauCeti/pull/50491) by @righi, at commit
  `b1e5eb414b97dbb97f7504de32a1d9aea49718da`.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti

namespace AlgebraicGeometry

namespace LineBundleClass

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S}

section Monoid

variable [MonObj G] {T : Over S}

/-- The **pairing** `⟨x, y⟩_c` of a line bundle class `c` on a monoid object `G` of `Over S`
(for instance a group scheme), evaluated at two `T`-points `x` and `y`: the class
`(x y)^*c · (x^*c)⁻¹ · (y^*c)⁻¹ · 1^*c` on `T`. Additively,
`⟨x, y⟩_c = (x + y)^*c − x^*c − y^*c + 0^*c`. -/
noncomputable def pairing (c : LineBundleClass G.left) {T : Over S} (x y : T ⟶ G) :
    LineBundleClass T.left :=
  pullback (x * y).left c * (pullback x.left c)⁻¹ * (pullback y.left c)⁻¹ *
    pullback (1 : T ⟶ G).left c

/-- Unfolding lemma for `LineBundleClass.pairing`. -/
lemma pairing_def (c : LineBundleClass G.left) {T : Over S} (x y : T ⟶ G) :
    pairing c x y = pullback (x * y).left c * (pullback x.left c)⁻¹ * (pullback y.left c)⁻¹ *
      pullback (1 : T ⟶ G).left c :=
  (rfl)

/-- Pullback along the unit point factors through pullback along the unit section and then along
the structure morphism of the test scheme. -/
lemma pullback_one_point_eq (c : LineBundleClass G.left) (T : Over S) :
    pullback (1 : T ⟶ G).left c = pullback T.hom (pullback η[G].left c) := by
  rw [Hom.one_def, Over.comp_left, Over.toUnit_left, pullback_comp]

/-- Over a base with trivial Picard group, for instance the spectrum of a field, every class is
trivial along the unit section. -/
@[simp]
lemma pullback_one_left_eq_one [Subsingleton (LineBundleClass S)] (c : LineBundleClass G.left) :
    pullback η[G].left c = 1 :=
  Subsingleton.elim (α := LineBundleClass S) _ _

/-- A class trivial along the unit section pulls back to the trivial class at the unit point. -/
@[simp]
lemma pullback_one_point {c : LineBundleClass G.left} (hunit : pullback η[G].left c = 1) :
    pullback (1 : T ⟶ G).left c = 1 := by
  rw [pullback_one_point_eq, hunit, pullback_one]

/-- After normalization at the unit point, the discrepancy between pullback at `x * y` and
the product of pullbacks at `x` and `y` is the pairing. -/
lemma div_pullback_one_mul (c : LineBundleClass G.left) (x y : T ⟶ G) :
    pullback (x * y).left c / pullback (1 : T ⟶ G).left c =
      (pullback x.left c / pullback (1 : T ⟶ G).left c) *
      (pullback y.left c / pullback (1 : T ⟶ G).left c) * pairing c x y := by
  apply Additive.ofMul.injective
  simp only [pairing_def, ofMul_mul, ofMul_div, ofMul_inv]
  abel

/-- The normalised pullback `x ↦ x^*c · (1^*c)⁻¹` of a class `c`, as a function from the `T`-points
of `G` to the classes on `T`, both written additively: `x ↦ x^*c − 0^*c`. -/
noncomputable def normalizedPullback (c : LineBundleClass G.left) (T : Over S) :
    Additive (T ⟶ G) → Additive (LineBundleClass T.left) :=
  fun x ↦ .ofMul (pullback x.toMul.left c / pullback (1 : T ⟶ G).left c)

/-- The normalised pullback of `c` along a `T`-point `x` is `x^*c · (1^*c)⁻¹`. -/
@[simp]
lemma normalizedPullback_ofMul (c : LineBundleClass G.left) (x : T ⟶ G) :
    normalizedPullback c T (.ofMul x) =
      .ofMul (pullback x.left c / pullback (1 : T ⟶ G).left c) :=
  (rfl)

/-- The normalised pullback along the unit point is trivial. -/
@[simp]
lemma normalizedPullback_zero (c : LineBundleClass G.left) (T : Over S) :
    normalizedPullback c T 0 = 0 := by
  rw [← ofMul_one, normalizedPullback_ofMul, div_self', ofMul_one]

/-- The normalised pullback is natural in the test object. -/
@[simp]
lemma pullback_normalizedPullback (c : LineBundleClass G.left) {T T' : Over S} (g : T' ⟶ T)
    (x : Additive (T ⟶ G)) :
    pullback g.left (normalizedPullback c T x).toMul =
      (normalizedPullback c T' (.ofMul (g ≫ x.toMul))).toMul := by
  induction x using Additive.rec
  simp [pullback_comp, ← Over.comp_left, MonObj.comp_one, pullback_div]

variable (G) in
/-- The normalised pullback as a homomorphism in the class, from the classes on `G` to the
functions from the `T`-points of `G` to the classes on `T`, all written additively. -/
noncomputable def normalizedPullbackClassHom (T : Over S) :
    Additive (LineBundleClass G.left) →+ (Additive (T ⟶ G) → Additive (LineBundleClass T.left)) :=
  .pi fun x ↦ (pullbackHom x.toMul.left / pullbackHom (1 : T ⟶ G).left).toAdditive

/-- The value of the homomorphism at a class is the normalised pullback of the class. -/
@[simp]
lemma normalizedPullbackClassHom_apply (T : Over S) (c : Additive (LineBundleClass G.left)) :
    normalizedPullbackClassHom G T c = normalizedPullback c.toMul T := by
  ext x
  induction x using Additive.rec
  simp [normalizedPullbackClassHom]

/-- The normalised pullback of the trivial class is trivial. -/
@[simp]
lemma normalizedPullback_one (T : Over S) :
    normalizedPullback (1 : LineBundleClass G.left) T = 0 := by
  simpa using map_zero (normalizedPullbackClassHom G T)

/-- The normalised pullback is multiplicative in the class. -/
@[simp]
lemma normalizedPullback_mul (c d : LineBundleClass G.left) (T : Over S) :
    normalizedPullback (c * d) T = normalizedPullback c T + normalizedPullback d T := by
  simpa using map_add (normalizedPullbackClassHom G T) (.ofMul c) (.ofMul d)

/-- The normalised pullback of the inverse class is the negative of the normalised pullback. -/
@[simp]
lemma normalizedPullback_inv (c : LineBundleClass G.left) (T : Over S) :
    normalizedPullback c⁻¹ T = -normalizedPullback c T := by
  simpa using map_neg (normalizedPullbackClassHom G T) (.ofMul c)

/-- The normalised pullback of a power of a class is the multiple of the normalised pullback. -/
@[simp]
lemma normalizedPullback_pow (c : LineBundleClass G.left) (n : ℕ) (T : Over S) :
    normalizedPullback (c ^ n) T = n • normalizedPullback c T := by
  simpa using map_nsmul (normalizedPullbackClassHom G T) n (.ofMul c)

/-- The normalised pullback of an integer power of a class is the integer multiple of the
normalised pullback. -/
@[simp]
lemma normalizedPullback_zpow (c : LineBundleClass G.left) (n : ℤ) (T : Over S) :
    normalizedPullback (c ^ n) T = n • normalizedPullback c T := by
  simpa using map_zsmul (normalizedPullbackClassHom G T) n (.ofMul c)

/-- The normalised pullback of a class pulled back from the base is trivial. -/
@[simp]
lemma normalizedPullback_pullback_hom (d : LineBundleClass S) (T : Over S) :
    normalizedPullback (pullback G.hom d) T = 0 := by
  ext x
  induction x using Additive.rec
  simp [pullback_comp]

/-- The normalised pullback of a class pulled back along a morphism `f : H ⟶ G` of monoid objects
which preserves the unit is the normalised pullback of the class along the composites with `f`. -/
@[simp]
lemma normalizedPullback_pullback {H : Over S} [MonObj H] {f : H ⟶ G} (hf : η[H] ≫ f = η[G])
    (c : LineBundleClass G.left) (T : Over S) (x : Additive (T ⟶ H)) :
    normalizedPullback (pullback f.left c) T x =
      normalizedPullback c T (.ofMul (x.toMul ≫ f)) := by
  induction x using Additive.rec
  simp [pullback_comp, ← Over.comp_left, Hom.one_def, hf]

/-- The pairing is a cocycle on test points. -/
lemma pairing_mul_pairing_assoc (c : LineBundleClass G.left) (x y z : T ⟶ G) :
    pairing c x y * pairing c (x * y) z = pairing c x (y * z) * pairing c y z := by
  apply Additive.ofMul.injective
  simp only [pairing_def, _root_.mul_assoc, ofMul_mul, ofMul_inv]
  abel

/-- The pairing is natural in the test object: pulling `⟨x, y⟩_c` back along `g : T' ⟶ T` gives
the pairing of the composites `g ≫ x` and `g ≫ y`. -/
@[simp]
lemma pullback_pairing (c : LineBundleClass G.left) {T T' : Over S} (g : T' ⟶ T)
    (x y : T ⟶ G) : pullback g.left (pairing c x y) = pairing c (g ≫ x) (g ≫ y) := by
  simp only [pairing_def, pullback_mul, pullback_inv, pullback_comp, ← Over.comp_left,
    MonObj.comp_mul, MonObj.comp_one]

/-- The pairing with the unit point on the left is trivial. -/
@[simp]
lemma pairing_one_left (c : LineBundleClass G.left) {T : Over S} (y : T ⟶ G) :
    pairing c 1 y = 1 := by
  rw [pairing_def, _root_.one_mul, mul_right_comm _ (pullback y.left c)⁻¹, inv_mul_cancel_right,
    mul_inv_cancel]

/-- The pairing with the unit point on the right is trivial. -/
@[simp]
lemma pairing_one_right (c : LineBundleClass G.left) {T : Over S} (x : T ⟶ G) :
    pairing c x 1 = 1 := by
  rw [pairing_def, _root_.mul_one, mul_inv_cancel, _root_.one_mul, inv_mul_cancel]

/-- The pairing of a class pulled back from the base is trivial. -/
@[simp]
lemma pairing_pullback_hom (d : LineBundleClass S) (x y : T ⟶ G) :
    pairing (pullback G.hom d) x y = 1 := by
  simp only [pairing_def, pullback_comp, Over.w, mul_inv_cancel, _root_.one_mul, inv_mul_cancel]

/-- The pairing of the trivial class is trivial. -/
@[simp]
lemma pairing_one {T : Over S} (x y : T ⟶ G) : pairing (1 : LineBundleClass G.left) x y = 1 := by
  simp only [pairing_def, pullback_one, inv_one, _root_.mul_one]

/-- The pairing is multiplicative in the class: `⟨x, y⟩_{c d} = ⟨x, y⟩_c · ⟨x, y⟩_d`. -/
@[simp]
lemma pairing_mul (c d : LineBundleClass G.left) {T : Over S} (x y : T ⟶ G) :
    pairing (c * d) x y = pairing c x y * pairing d x y := by
  simp only [pairing_def, pullback_mul, mul_inv]
  ac_rfl

/-- Pairing at two fixed test points as a homomorphism of Picard groups. -/
noncomputable def pairingClassHom (x y : T ⟶ G) :
    LineBundleClass G.left →* LineBundleClass T.left where
  toFun c := pairing c x y
  map_one' := pairing_one x y
  map_mul' c d := pairing_mul c d x y

/-- Evaluation of the homomorphism at a line-bundle class gives its pairing at the test points. -/
@[simp]
lemma pairingClassHom_apply (c : LineBundleClass G.left) (x y : T ⟶ G) :
    pairingClassHom x y c = pairing c x y := (rfl)

/-- The pairing of the inverse class is the inverse of the pairing. -/
@[simp]
lemma pairing_inv (c : LineBundleClass G.left) {T : Over S} (x y : T ⟶ G) :
    pairing c⁻¹ x y = (pairing c x y)⁻¹ :=
  map_inv (pairingClassHom x y) c

/-- The pairing of a power of a class is the power of the pairing:
`⟨x, y⟩_{c ^ n} = ⟨x, y⟩_c ^ n`. -/
@[simp]
lemma pairing_pow (c : LineBundleClass G.left) (n : ℕ) {T : Over S} (x y : T ⟶ G) :
    pairing (c ^ n) x y = pairing c x y ^ n :=
  map_pow (pairingClassHom x y) c n

/-- The pairing of an integer power of a class is the integer power of the pairing:
`⟨x, y⟩_{c ^ n} = ⟨x, y⟩_c ^ n`. -/
@[simp]
lemma pairing_zpow (c : LineBundleClass G.left) (n : ℤ) {T : Over S} (x y : T ⟶ G) :
    pairing (c ^ n) x y = pairing c x y ^ n :=
  map_zpow (pairingClassHom x y) c n

/-- The pairing of a pulled-back class: for a homomorphism `f : H ⟶ G` of monoid objects,
`⟨x, y⟩_{f^*c} = ⟨f x, f y⟩_c`. -/
@[simp]
lemma pairing_pullback {H : Over S} [MonObj H] (f : H ⟶ G) [IsMonHom f]
    (c : LineBundleClass G.left) {T : Over S} (x y : T ⟶ H) :
    pairing (pullback f.left c) x y = pairing c (x ≫ f) (y ≫ f) := by
  simp only [pairing_def, pullback_comp, ← Over.comp_left, MonObj.mul_comp, MonObj.one_comp]

/-- On a commutative monoid object the pairing is symmetric: `⟨x, y⟩_c = ⟨y, x⟩_c`. -/
lemma pairing_comm [IsCommMonObj G] (c : LineBundleClass G.left) {T : Over S} (x y : T ⟶ G) :
    pairing c x y = pairing c y x := by
  rw [pairing_def, pairing_def, mul_comm x y, mul_right_comm _ (pullback x.left c)⁻¹]

/-- **Pairing with the tautological point over a test scheme with trivial Picard group.** When
every line bundle on `T` is trivial, for instance when `T` is the spectrum of a field, a `T`-point
`a` pairs trivially with the second projection of `T ×_S G` exactly when the translation
`(t, x) ↦ (t, a(t) x)` of `T ×_S G` fixes the pullback of `c`. -/
lemma pairing_fst_comp_snd_eq_one_iff [Subsingleton (LineBundleClass T.left)]
    {c : LineBundleClass G.left} {a : T ⟶ G} :
    pairing c (fst T G ≫ a) (snd T G) = 1 ↔
      pullback ((fst T G ≫ a) * snd T G).left c = pullback (snd T G).left c := by
  -- The two factors of the pairing pulled back along the first projection are trivial.
  have h (b : T ⟶ G) : pullback (fst T G ≫ b).left c = 1 := by
    rw [Over.comp_left, ← pullback_comp, Subsingleton.elim (pullback b.left c) 1, pullback_one]
  rw [pairing_def, h, ← MonObj.comp_one (fst T G), h, inv_one, _root_.mul_one, _root_.mul_one,
    mul_inv_eq_one]

/-- **Powers of adjoint endomorphisms are adjoint.** If the endomorphism `g` of `G` is adjoint to
`f` for the pairing of `c` on `T`-points, `⟨f x, y⟩_c = ⟨x, g y⟩_c`, then `gᵏ` is adjoint to `fᵏ`:
`⟨fᵏ x, y⟩_c = ⟨x, gᵏ y⟩_c`. -/
lemma pairing_comp_pow_eq_of_adjoint (c : LineBundleClass G.left) {f g : End G}
    (hfg : ∀ x y : T ⟶ G, pairing c (x ≫ f.asHom) y = pairing c x (y ≫ g.asHom))
    (k : ℕ) (x y : T ⟶ G) :
    pairing c (x ≫ (f ^ k).asHom) y = pairing c x (y ≫ (g ^ k).asHom) := by
  induction k generalizing x with
  | zero => simp only [pow_zero, End.one_asHom, Category.comp_id]
  | succ k ih =>
    simp only [pow_succ f, pow_succ' g, End.mul_asHom, ← Category.assoc]
    rw [ih, hfg]

end Monoid

section BaseChange

open scoped CategoryTheory.Obj

variable {S' : AlgebraicGeometry.Scheme.{u}} (s : S' ⟶ S) [MonObj G]

omit [MonObj G] in
/-- Pull-back of a class along the first projection of a base change, read at a point, is the
class read at the transposed point over the original base. -/
lemma pullback_left_pullback_fst (c : LineBundleClass G.left) {T : Over S'}
    (p : T ⟶ (Over.pullback s).obj G) :
    pullback p.left (pullback (Limits.pullback.fst G.hom s) c) =
      pullback (((Over.mapPullbackAdj s).homEquiv T G).symm p).left c := by
  rw [Over.mapPullbackAdj_homEquiv_symm_left, pullback_comp]

/-- Pairing a line-bundle class after base change agrees with pairing the projected points
over the original base. -/
lemma pairing_pullback_fst (c : LineBundleClass G.left) {T : Over S'}
    (x y : T ⟶ (Over.pullback s).obj G) :
    pairing (pullback (Limits.pullback.fst G.hom s) c) x y =
      pairing c (((Over.mapPullbackAdj s).homEquiv T G).symm x)
        (((Over.mapPullbackAdj s).homEquiv T G).symm y) := by
  simp only [pairing_def, pullback_left_pullback_fst, (Over.mapPullbackAdj s).homEquiv_symm_mul,
    (Over.mapPullbackAdj s).homEquiv_symm_one]

/-- The normalised pullback of a class after base change is the normalised pullback along the
projected point over the original base. -/
lemma normalizedPullback_pullback_fst (c : LineBundleClass G.left) {T : Over S'}
    (x : Additive (T ⟶ (Over.pullback s).obj G)) :
    normalizedPullback (pullback (Limits.pullback.fst G.hom s) c) T x =
      normalizedPullback c ((Over.map s).obj T)
        (.ofMul (((Over.mapPullbackAdj s).homEquiv T G).symm x.toMul)) := by
  induction x using Additive.rec
  simp only [normalizedPullback_ofMul, pullback_left_pullback_fst,
    (Over.mapPullbackAdj s).homEquiv_symm_one, toMul_ofMul]

end BaseChange

section Group

variable [GrpObj G]

/-- Pullback along the inverse of a point is pullback along the point of the pullback along the
inversion of `G`. -/
lemma pullback_inv_point (c : LineBundleClass G.left) {T : Over S} (x : T ⟶ G) :
    pullback (x⁻¹).left c = pullback x.left (pullback ι[G].left c) := by
  rw [Hom.inv_def, Over.comp_left, pullback_comp]

/-- The product of a class with its pullback along the inversion of `G` is **symmetric**: it is
its own pullback along the inversion. -/
lemma pullback_inv_left_mul_pullback_inv_left (c : LineBundleClass G.left) :
    pullback ι[G].left (c * pullback ι[G].left c) = c * pullback ι[G].left c := by
  rw [pullback_mul, pullback_comp, ← Over.comp_left, GrpObj.inv_comp_inv, Over.id_left,
    pullback_id, _root_.mul_comm]

/-- The quotient of a class by its pullback along the inversion of `G` is **antisymmetric**: its
pullback along the inversion is its inverse. -/
lemma pullback_inv_left_div_pullback_inv_left (c : LineBundleClass G.left) :
    pullback ι[G].left (c / pullback ι[G].left c) = (c / pullback ι[G].left c)⁻¹ := by
  rw [div_eq_mul_inv, pullback_mul, pullback_inv, pullback_comp, ← Over.comp_left,
    GrpObj.inv_comp_inv, Over.id_left, pullback_id, mul_inv_rev, inv_inv]

/-- The polarisation of the normalised pullback is the pairing. -/
@[simp]
lemma polar_normalizedPullback [IsCommMonObj G] (c : LineBundleClass G.left) {T : Over S}
    (x y : T ⟶ G) :
    _root_.QuadraticMap.polar (normalizedPullback c T) (.ofMul x) (.ofMul y) =
      .ofMul (pairing c x y) := by
  rw [_root_.QuadraticMap.polar, ← ofMul_mul, normalizedPullback_ofMul, div_pullback_one_mul]
  simp only [ofMul_mul, normalizedPullback_ofMul]
  abel

/-- A line bundle class `c` on a group object `G` of `Over S` satisfies the **parallelogram law**
if `(x y)^*c · (x / y)^*c · (1^*c)² = (x^*c · y^*c)²` for every `T` over `S` and all `T`-points
`x` and `y`; additively, `(x + y)^*c + (x − y)^*c + 2·0^*c = 2(x^*c + y^*c)`. -/
def ParallelogramLaw (c : LineBundleClass G.left) : Prop :=
  ∀ (T : Over S) (x y : T ⟶ G), pullback (x * y).left c * pullback (x / y).left c *
    pullback (1 : T ⟶ G).left c ^ 2 = (pullback x.left c * pullback y.left c) ^ 2

/-- Unfolding lemma for `LineBundleClass.ParallelogramLaw`. -/
lemma parallelogramLaw_iff (c : LineBundleClass G.left) :
    ParallelogramLaw c ↔ ∀ (T : Over S) (x y : T ⟶ G), pullback (x * y).left c *
      pullback (x / y).left c * pullback (1 : T ⟶ G).left c ^ 2 =
        (pullback x.left c * pullback y.left c) ^ 2 :=
  Iff.rfl

namespace ParallelogramLaw

/-- The trivial class satisfies the parallelogram law. -/
lemma one : ParallelogramLaw (1 : LineBundleClass G.left) := fun T x y ↦ by
  simp only [pullback_one, one_pow, _root_.mul_one]

/-- The product of two classes satisfying the parallelogram law satisfies it. -/
lemma mul {c d : LineBundleClass G.left} (hc : ParallelogramLaw c) (hd : ParallelogramLaw d) :
    ParallelogramLaw (c * d) := fun T x y ↦ by
  -- Multiply the two laws; both sides then agree up to reordering the factors.
  have h := congrArg₂ (· * ·) (hc T x y) (hd T x y)
  simp only [pullback_mul, mul_pow] at h ⊢
  exact (by ac_rfl : _ = _).trans (h.trans (by ac_rfl))

/-- The inverse of a class satisfying the parallelogram law satisfies it. -/
lemma inv {c : LineBundleClass G.left} (hc : ParallelogramLaw c) : ParallelogramLaw c⁻¹ :=
  fun T x y ↦ by
    simp only [pullback_inv, ← mul_inv, inv_pow, hc T x y]

/-- The powers of a class satisfying the parallelogram law satisfy it. -/
lemma pow {c : LineBundleClass G.left} (hc : ParallelogramLaw c) (n : ℕ) :
    ParallelogramLaw (c ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hc

/-- **The parallelogram law along homomorphisms.** If the class `c` on `G` satisfies the
parallelogram law, so does its pullback along a homomorphism `f : H ⟶ G`. -/
protected lemma pullback {H : Over S} [GrpObj H] (f : H ⟶ G) [IsMonHom f]
    {c : LineBundleClass G.left} (hc : ParallelogramLaw c) :
    ParallelogramLaw (pullback f.left c) := fun T x y ↦ by
  simp only [pullback_comp, ← Over.comp_left, MonObj.mul_comp, GrpObj.div_comp, MonObj.one_comp]
  exact hc T (x ≫ f) (y ≫ f)

open scoped CategoryTheory.Obj in
/-- **Base change of the parallelogram law.** If `c` satisfies the parallelogram law on `G`, its
pull-back along the first projection satisfies it on the base change of `G` along any
`s : S' ⟶ S`. -/
lemma baseChange {c : LineBundleClass G.left} (hc : ParallelogramLaw c)
    {S' : AlgebraicGeometry.Scheme.{u}} (s : S' ⟶ S) :
    ParallelogramLaw (G := (Over.pullback s).obj G) (pullback (Limits.pullback.fst G.hom s) c) :=
  (parallelogramLaw_iff _).2 fun T x y ↦ by
    let e := (Over.mapPullbackAdj s).homEquiv T G
    have hd : e.symm (x / y) = e.symm x / e.symm y := by
      rw [div_eq_mul_inv, div_eq_mul_inv, (Over.mapPullbackAdj s).homEquiv_symm_mul,
        (Over.mapPullbackAdj s).homEquiv_symm_inv]
    -- the law at the transposed points `e.symm x` and `e.symm y`, read back on the base change
    have := (parallelogramLaw_iff c).1 hc _ (e.symm x) (e.symm y)
    rw [← (Over.mapPullbackAdj s).homEquiv_symm_mul, ← hd,
      ← (Over.mapPullbackAdj s).homEquiv_symm_one (T := T)] at this
    simp only [e, ← pullback_left_pullback_fst] at this
    exact this

end ParallelogramLaw

end Group

end LineBundleClass

end AlgebraicGeometry

end TauCeti
