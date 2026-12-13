/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.GroupTheory.FreeGroup.Basic
import TauCeti.Algebra.Group.Units.Basic

/-!
# The cyclic presentation of the GL double affine Hecke algebra

`TauCeti.DoubleAffineHeckeAlgebra k q t n` has `n + 1` Laurent generators, `n` finite
Hecke generators and a rotation `π`. The Laurent generators have no determinant constraint.
We use the GL version of the double affine relations (cf. I. G. Macdonald, *Affine Hecke
Algebras and Orthogonal Polynomials*, §§3.4–3.5, 4.7), with finite generators of eigenvalues
`t, -1` and rotation taking the last coordinate to `q⁻¹` times the first.

The algebra represents `CyclicData`: to construct a representation it suffices to give units
satisfying the displayed relations. As in `TauCeti.TypeAHeckeAlgebra.lift` we descend maps
through `RingQuot`, but start from the group algebra of a free group so that all letters
are invertible before imposing relations. In particular `hom_ext` needs no inverse letters.
-/

public section

noncomputable section

namespace TauCeti

variable (k : Type*) [CommRing k] (q t : kˣ) (n : ℕ)

namespace DoubleAffineHeckeAlgebra

/-- The cyclic GL presentation in a `k`-algebra `A`, with indices starting at zero.
Conjugation relations are written with the rotation moved to the right. When `n = 1`,
`wrap_T` asserts commutation with `π²`, not triviality of the sole Hecke generator.
When `n = 0`, only the quantum torus relation `π X₀ = q⁻¹ X₀ π` remains. -/
@[ext]
structure CyclicData (k A : Type*) [CommRing k] [Semiring A] [Algebra k A] (q t : kˣ) (n : ℕ) where
  /-- Laurent coordinates. -/
  X : Fin (n + 1) → Aˣ
  /-- Finite Hecke generators, in the normalization `T = vU` when `t = v²`. -/
  T : Fin n → Aˣ
  /-- Cyclic rotation. -/
  π : Aˣ
  /-- The coordinates commute. -/
  commute_X : ∀ i j, Commute (X i) (X j)
  /-- The finite quadratic relation. -/
  quadratic : ∀ i, (T i : A) * T i = algebraMap k A ((t : k) - 1) * T i + algebraMap k A t
  /-- Adjacent braid relation. -/
  braid : ∀ i j, i.val + 1 = j.val → T i * T j * T i = T j * T i * T j
  /-- Distant finite generators commute. -/
  distant : ∀ i j, i.val + 1 < j.val → Commute (T i) (T j)
  /-- Bernstein relation on consecutive coordinates. -/
  cross : ∀ i, (T i : A) * X i.castSucc * T i = algebraMap k A t * X i.succ
  /-- The crossing fixes coordinates away from its two strands. -/
  cross_distant : ∀ i j, j ≠ i.castSucc → j ≠ i.succ → Commute (T i) (X j)
  /-- Rotation advances each nonfinal coordinate. -/
  cyclic_X : ∀ i : Fin n, π * X i.castSucc = X i.succ * π
  /-- Passing the last coordinate contributes `q⁻¹`. -/
  wrap_X : (π : A) * X (Fin.last n) = algebraMap k A (↑q⁻¹ : k) * X 0 * π
  /-- Rotation advances each nonfinal finite generator. -/
  cyclic_T : ∀ i j, i.val + 1 = j.val → π * T i = T j * π
  /-- Two rotations carry the last finite generator to the first. -/
  wrap_T : ∀ i j, i.val + 1 = n → j.val = 0 → π ^ 2 * T i = T j * π ^ 2

private inductive Letter (n : ℕ)
  | X (i : Fin (n + 1))
  | T (i : Fin n)
  | rot

private abbrev Words (k : Type*) [CommRing k] (n : ℕ) := MonoidAlgebra k (FreeGroup (Letter n))

private def letter {n : ℕ} (a : Letter n) : Words k n :=
  MonoidAlgebra.of k _ (FreeGroup.of a)

-- Keep the presentation internal: users work with the bundled relations on units.
private inductive Rel : Words k n → Words k n → Prop
  | commute_X (i j : Fin (n + 1)) :
      Rel (letter k (.X i) * letter k (.X j)) (letter k (.X j) * letter k (.X i))
  | quadratic (i : Fin n) :
      Rel (letter k (.T i) * letter k (.T i))
        (algebraMap k _ ((t : k) - 1) * letter k (.T i) + algebraMap k _ t)
  | braid (i j : Fin n) (h : i.val + 1 = j.val) :
      Rel (letter k (.T i) * letter k (.T j) * letter k (.T i))
        (letter k (.T j) * letter k (.T i) * letter k (.T j))
  | distant (i j : Fin n) (h : i.val + 1 < j.val) :
      Rel (letter k (.T i) * letter k (.T j)) (letter k (.T j) * letter k (.T i))
  | cross (i : Fin n) :
      Rel (letter k (.T i) * letter k (.X i.castSucc) * letter k (.T i))
        (algebraMap k _ t * letter k (.X i.succ))
  | cross_distant (i : Fin n) (j : Fin (n + 1)) (h : j ≠ i.castSucc) (h' : j ≠ i.succ) :
      Rel (letter k (.T i) * letter k (.X j)) (letter k (.X j) * letter k (.T i))
  | cyclic_X (i : Fin n) :
      Rel (letter k .rot * letter k (.X i.castSucc)) (letter k (.X i.succ) * letter k .rot)
  | wrap_X :
      Rel (letter k .rot * letter k (.X (Fin.last n)))
        (algebraMap k _ (↑q⁻¹ : k) * letter k (.X 0) * letter k .rot)
  | cyclic_T (i j : Fin n) (h : i.val + 1 = j.val) :
      Rel (letter k .rot * letter k (.T i)) (letter k (.T j) * letter k .rot)
  | wrap_T (i j : Fin n) (h : i.val + 1 = n) (h' : j.val = 0) :
      Rel (letter k .rot ^ 2 * letter k (.T i)) (letter k (.T j) * letter k .rot ^ 2)

end DoubleAffineHeckeAlgebra

/-- The double affine Hecke algebra of `GL (n + 1)` with rotation parameter `q` and
finite Hecke parameter `t`, given by the cyclic presentation. -/
def DoubleAffineHeckeAlgebra : Type _ := RingQuot (DoubleAffineHeckeAlgebra.Rel k q t n)

@[no_expose] instance : Ring (DoubleAffineHeckeAlgebra k q t n) :=
  inferInstanceAs (Ring (RingQuot (DoubleAffineHeckeAlgebra.Rel k q t n)))

@[no_expose] instance : Algebra k (DoubleAffineHeckeAlgebra k q t n) :=
  inferInstanceAs (Algebra k (RingQuot (DoubleAffineHeckeAlgebra.Rel k q t n)))

namespace DoubleAffineHeckeAlgebra

variable {k q t n} {A : Type*} [Semiring A] [Algebra k A]

private def image (F : Words k n →ₐ[k] A) (a : Letter n) : Aˣ :=
  (F.toMonoidHom.comp (MonoidAlgebra.of k _)).toHomUnits (FreeGroup.of a)

private theorem val_image (F : Words k n →ₐ[k] A) (a : Letter n) :
    (image F a : A) = F (letter k a) := (rfl)

private def ofRel (F : Words k n →ₐ[k] A) (h : ∀ ⦃x y⦄, Rel k q t n x y → F x = F y) :
    CyclicData k A q t n where
  X i := image F (.X i)
  T i := image F (.T i)
  π := image F .rot
  commute_X i j := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.commute_X i j)
  quadratic i := by
    simpa only [val_image, map_mul, map_add, AlgHom.commutes] using h (.quadratic i)
  braid i j hij := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.braid i j hij)
  distant i j hij := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.distant i j hij)
  cross i := by
    simpa only [val_image, map_mul, AlgHom.commutes] using h (.cross i)
  cross_distant i j hi hj := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.cross_distant i j hi hj)
  cyclic_X i := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.cyclic_X i)
  wrap_X := by
    simpa only [val_image, map_mul, AlgHom.commutes] using h .wrap_X
  cyclic_T i j hij := by
    apply Units.ext
    simpa only [Units.val_mul, val_image, map_mul] using h (.cyclic_T i j hij)
  wrap_T i j hi hj := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, val_image, map_mul, map_pow] using
      h (.wrap_T i j hi hj)

variable (q t n) in
/-- The canonical units of the cyclic presentation, with their defining relations. -/
def generators : CyclicData k (DoubleAffineHeckeAlgebra k q t n) q t n :=
  ofRel (RingQuot.mkAlgHom k (Rel k q t n)) (fun _ _ h ↦ RingQuot.mkAlgHom_rel k h)

/-- Algebra maps out of the double affine Hecke algebra are determined by the images of
the Laurent coordinates, the finite Hecke generators and the rotation. -/
@[ext high]
theorem hom_ext {F G : DoubleAffineHeckeAlgebra k q t n →ₐ[k] A}
    (hX : ∀ i, F ((generators q t n).X i) = G ((generators q t n).X i))
    (hT : ∀ i, F ((generators q t n).T i) = G ((generators q t n).T i))
    (hπ : F (generators q t n).π = G (generators q t n).π) : F = G := by
  apply RingQuot.ringQuot_ext' k F G
  apply (MonoidAlgebra.lift k A _).symm.injective
  apply FreeGroup.ext_hom
  rintro (i | i | _)
  · exact hX i
  · exact hT i
  · exact hπ

variable (d : CyclicData k A q t n)

private def assign : Letter n → Aˣ
  | .X i => d.X i
  | .T i => d.T i
  | .rot => d.π

private def eval : Words k n →ₐ[k] A :=
  MonoidAlgebra.lift k A _ ((Units.coeHom A).comp (FreeGroup.lift (assign d)))

private theorem eval_letter (a : Letter n) : eval d (letter k a) = assign d a := by
  simp only [eval, letter, MonoidAlgebra.lift_of, MonoidHom.comp_apply,
    FreeGroup.lift_apply_of, Units.coeHom_apply]

private theorem eval_rel ⦃x y : Words k n⦄ (h : Rel k q t n x y) : eval d x = eval d y := by
  cases h <;> simp only [map_mul, map_add, map_pow, AlgHom.commutes, eval_letter, assign]
  case commute_X i j => exact congrArg Units.val (d.commute_X i j).eq
  case quadratic i => exact d.quadratic i
  case braid i j h => exact congrArg Units.val (d.braid i j h)
  case distant i j h => exact congrArg Units.val (d.distant i j h).eq
  case cross i => exact d.cross i
  case cross_distant i j h h' => exact congrArg Units.val (d.cross_distant i j h h').eq
  case cyclic_X i => exact congrArg Units.val (d.cyclic_X i)
  case wrap_X => exact d.wrap_X
  case cyclic_T i j h => exact congrArg Units.val (d.cyclic_T i j h)
  case wrap_T i j h h' => exact congrArg Units.val (d.wrap_T i j h h')

private theorem lift_letter (a : Letter n) :
    RingQuot.liftAlgHom k ⟨eval d, eval_rel d⟩
      (RingQuot.mkAlgHom k (Rel k q t n) (letter k a)) = assign d a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (eval_letter d a)

/-- The universal property of the cyclic presentation: a choice of units satisfying the
relations extends uniquely to an algebra map. The inverse reads off the generator images. -/
def lift : CyclicData k A q t n ≃ (DoubleAffineHeckeAlgebra k q t n →ₐ[k] A) where
  toFun d := RingQuot.liftAlgHom k ⟨eval d, eval_rel d⟩
  invFun F := ofRel (F.comp (RingQuot.mkAlgHom k (Rel k q t n)))
    (fun _ _ h ↦ congrArg F (RingQuot.mkAlgHom_rel k h))
  left_inv d := by
    apply CyclicData.ext
    · exact funext fun i ↦ Units.ext (lift_letter d (.X i))
    · exact funext fun i ↦ Units.ext (lift_letter d (.T i))
    · exact Units.ext (lift_letter d .rot)
  right_inv F := by
    apply hom_ext
    · exact fun i ↦ lift_letter _ (.X i)
    · exact fun i ↦ lift_letter _ (.T i)
    · exact lift_letter _ .rot

/-- The extension takes each Laurent coordinate to the specified unit. -/
@[simp]
theorem lift_X (i : Fin (n + 1)) : lift d ((generators q t n).X i) = d.X i :=
  lift_letter d (.X i)

/-- The extension takes each Hecke generator to the specified unit. -/
@[simp]
theorem lift_T (i : Fin n) : lift d ((generators q t n).T i) = d.T i :=
  lift_letter d (.T i)

/-- The extension takes the rotation to the specified unit. -/
@[simp]
theorem lift_π : lift d (generators q t n).π = d.π :=
  lift_letter d .rot

/-- The extension preserves inverse Laurent coordinates. -/
@[simp]
theorem lift_inv_X (i : Fin (n + 1)) :
    lift d (↑((generators q t n).X i)⁻¹) = ↑(d.X i)⁻¹ := by
  simpa only [zpow_neg_one] using Units.map_val_zpow (lift_X d i) (-1)

/-- The extension preserves inverse Hecke generators. -/
@[simp]
theorem lift_inv_T (i : Fin n) : lift d (↑((generators q t n).T i)⁻¹) = ↑(d.T i)⁻¹ := by
  simpa only [zpow_neg_one] using Units.map_val_zpow (lift_T d i) (-1)

/-- The extension preserves the inverse rotation. -/
@[simp]
theorem lift_inv_π : lift d (↑(generators q t n).π⁻¹) = ↑d.π⁻¹ := by
  simpa only [zpow_neg_one] using Units.map_val_zpow (lift_π d) (-1)

/-- Extending the canonical generators gives the identity. -/
@[simp]
theorem lift_generators : lift (generators q t n) = AlgHom.id k _ := by
  apply hom_ext <;> simp

/-- The identity map corresponds to the canonical generators. -/
@[simp]
theorem lift_symm_id : lift.symm (AlgHom.id k (DoubleAffineHeckeAlgebra k q t n)) =
    generators q t n :=
  lift.symm_apply_eq.mpr lift_generators.symm

variable (F : DoubleAffineHeckeAlgebra k q t n →ₐ[k] A)

/-- The Laurent coordinates associated to an algebra map. -/
@[simp]
theorem lift_symm_X (i : Fin (n + 1)) :
    (lift.symm F).X i = Units.map F.toMonoidHom ((generators q t n).X i) := (rfl)

/-- The Hecke generators associated to an algebra map. -/
@[simp]
theorem lift_symm_T (i : Fin n) :
    (lift.symm F).T i = Units.map F.toMonoidHom ((generators q t n).T i) := (rfl)

/-- The rotation associated to an algebra map. -/
@[simp]
theorem lift_symm_π : (lift.symm F).π = Units.map F.toMonoidHom (generators q t n).π := (rfl)

end DoubleAffineHeckeAlgebra

end TauCeti
