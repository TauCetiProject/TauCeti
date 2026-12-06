/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Algebra.Quasiregular
public import TauCeti.Algebra.Algebra.Unitization.Matrix
public import TauCeti.Algebra.Algebra.Unitization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Ring.Units
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Invertible matrices over a forced unitization

Let `A` be a possibly nonunital algebra over a commutative semiring `R`, and
`A⁺ = Unitization R A` its forced unitization. An `n × n` matrix over `A⁺` is a pair of a
scalar matrix over `R` and a matrix over `A`. The invertible matrices whose scalar part is the
identity matrix form a subgroup `unitizationGLFstOne R A n` of `GLₙ(A⁺)`, the kernel of the map
to `GLₙ(R)` induced by the augmentation. Such a matrix is `1 + x` for a matrix `x` over `A`, and
`(1 + x) * (1 + y) = 1 + (x + y + x * y)`, so this subgroup is the group of quasi-units of the
nonunital matrix ring `Mₙ(A)`. In particular it does not depend on the scalar ring `R`: for an
algebra `R → S` and an `S`-algebra `A`, the change of scalars `Unitization.mapScalars`,
`(r, a) ↦ (algebraMap R S r, a)`, matches the two subgroups. When `A` itself has an identity,
quasi-units of `Mₙ(A)` are invertible matrices over `A`, and the subgroup is isomorphic to
`GLₙ(A)` through the map `Unitization R A → A`, `(r, a) ↦ r • 1 + a`.

Writing `s(g)` for the scalar part of `g ∈ GLₙ(A⁺)` included back into `GLₙ(A⁺)`, the map
`g ↦ g · s(g)⁻¹` is a retraction of `GLₙ(A⁺)` onto `unitizationGLFstOne R A n`. When `A` and `R`
carry compatible stars, the scalar part of a unitary matrix is unitary, so the retraction
preserves unitary matrices.

This is the matrix form of Mathlib's `Unitization.unitsFstOne_mulEquiv_quasiregular`, which
treats the units of `A⁺` itself. Since matrices with identity scalar part represent every class
of the relative `K₁` of `A`, it compares relative `K₁` over different scalar rings, and with
`K₁(A)` when `A` is unital.

## Main definitions

* `TauCeti.unitizationGLFstOne R A n`: invertible matrices over `A⁺` with identity scalar part.
* `TauCeti.unitizationGLFst R A n`, `TauCeti.unitizationGLInl R A n`: the scalar part
  `GLₙ(A⁺) →* GLₙ(R)`, whose kernel is `unitizationGLFstOne R A n`, and the inclusion
  `GLₙ(R) →* GLₙ(A⁺)` of invertible scalar matrices.
* `TauCeti.unitizationGLRetract R A n`: the retraction `g ↦ g · s(g)⁻¹` onto
  `unitizationGLFstOne R A n`.
* `TauCeti.unitizationGLFstOneEquiv R A n`: its isomorphism with the quasi-units of `Mₙ(A)`,
  `u ↦ u - 1`, with inverse `x ↦ 1 + x`.
* `TauCeti.unitizationGLFstOneEquivGL R A n`: for a unital algebra `A`, its isomorphism with
  `GLₙ(A)`, `(r, a) ↦ r • 1 + a` on entries.

## Main results

* `TauCeti.mem_unitizationGLFstOne_iff`: membership means that the scalar part is the identity.
* `TauCeti.unitizationGLRetract_mem_unitizationGLFstOne`, `TauCeti.unitizationGLRetract_of_mem`:
  the retraction lands in `unitizationGLFstOne R A n` and fixes it.
* `TauCeti.stabilizeGL_mem_unitizationGLFstOne`: stabilization preserves the identity scalar part.
* `TauCeti.coe_unitizationGLFst_mem_unitary`, `TauCeti.coe_unitizationGLInl_mem_unitary`,
  `TauCeti.coe_unitizationGLRetract_mem_unitary`: the scalar part, the inclusion of scalar matrices
  and the retraction preserve unitary matrices.
* `TauCeti.units_map_starMap_mul_inv_mul`: an invertible matrix `u` over `(A × B)⁺` with scalar
  part `s` is `e₁(u) · s⁻¹ · e₂(u)`, for `e₁(a, b) = (a, 0)` and `e₂(a, b) = (0, b)`.
* `TauCeti.units_map_unitizationGLFstOneEquiv_symm`: the inverse isomorphisms for two scalar rings
  `R → S` are compatible with `Unitization R A → Unitization S A`.
* `TauCeti.mem_range_starMap_of_map_starMap_eq_map_algebraMap`: for an extension
  `0 → J → A → Q → 0`, the entries of a matrix over `A⁺` congruent to a scalar matrix modulo `J`
  lie in the image of `J⁺`.
* `TauCeti.exists_units_map_starMap_eq_of_units_map_starMap_eq_one`: for an extension
  `0 → J → A → Q → 0`, an invertible matrix over `A⁺` congruent to the identity modulo `J` comes
  from an invertible matrix over `J⁺`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Remark 2.2.1, for matrices congruent to `1` modulo a
  nonunital algebra, independently of the unital ring acting on it.
-/

public section

noncomputable section

namespace TauCeti

open Unitization

section Semiring

variable (R A : Type*) [CommSemiring R] [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] (n : Type*) [Fintype n] [DecidableEq n]

/-- The invertible `n × n` matrices over `A⁺ = Unitization R A` whose scalar part is the identity
matrix: the kernel of the homomorphism `GLₙ(A⁺) →* GLₙ(R)` induced by the augmentation. -/
def unitizationGLFstOne : Subgroup (GL n (Unitization R A)) :=
  (Units.map ((fstHom R A : Unitization R A →+* R).mapMatrix (m := n)).toMonoidHom).ker

variable {R A n}

/-- `unitizationGLFstOne` is the kernel of the map induced by the augmentation. -/
theorem unitizationGLFstOne_def :
    unitizationGLFstOne R A n =
      (Units.map ((fstHom R A : Unitization R A →+* R).mapMatrix (m := n)).toMonoidHom).ker :=
  (rfl)

/-- An invertible matrix over `A⁺` lies in `unitizationGLFstOne` exactly when its scalar part is
the identity matrix. -/
@[simp]
theorem mem_unitizationGLFstOne_iff {u : GL n (Unitization R A)} :
    u ∈ unitizationGLFstOne R A n ↔
      (fstHom R A : Unitization R A →+* R).mapMatrix (u : Matrix n n (Unitization R A)) = 1 := by
  simp [unitizationGLFstOne, Units.ext_iff]

/-- An invertible matrix in `unitizationGLFstOne` has identity scalar part, stated entrywise with
`Matrix.map` rather than `RingHom.mapMatrix`. -/
private theorem map_fst_of_mem {u : GL n (Unitization R A)}
    (hu : u ∈ unitizationGLFstOne R A n) :
    (u : Matrix n n (Unitization R A)).map (fun x ↦ x.fst) = 1 := by
  ext i j
  simpa using congr_fun₂ (mem_unitizationGLFstOne_iff.1 hu) i j

/-- The matrix of components in `A` of a matrix with identity scalar part, as a quasi-unit. -/
private def toQuasiregular (u : unitizationGLFstOne R A n) :
    (PreQuasiregular (Matrix n n A))ˣ where
  val := PreQuasiregular.equiv (((u : GL n (Unitization R A)) : Matrix n n (Unitization R A)).map
    fun x ↦ x.snd)
  inv := PreQuasiregular.equiv ((((u⁻¹ : unitizationGLFstOne R A n) : GL n (Unitization R A)) :
    Matrix n n (Unitization R A)).map fun x ↦ x.snd)
  val_inv := PreQuasiregular.equiv.symm.injective <| by
    simp only [PreQuasiregular.equiv_symm_apply, PreQuasiregular.val_mul,
      PreQuasiregular.val_one]
    exact Matrix.map_snd_add_map_snd_add_mul_eq_zero (map_fst_of_mem u.property)
      (map_fst_of_mem u⁻¹.property) (by simp)
  inv_val := PreQuasiregular.equiv.symm.injective <| by
    simp only [PreQuasiregular.equiv_symm_apply, PreQuasiregular.val_mul,
      PreQuasiregular.val_one]
    exact Matrix.map_snd_add_map_snd_add_mul_eq_zero (map_fst_of_mem u⁻¹.property)
      (map_fst_of_mem u.property) (by simp)

private theorem val_val_toQuasiregular (u : unitizationGLFstOne R A n) :
    (toQuasiregular u).val.val =
      ((u : GL n (Unitization R A)) : Matrix n n (Unitization R A)).map fun x ↦ x.snd :=
  (rfl)

/-- The matrix `1 + x` over `A⁺` of a quasi-unit `x` of `Mₙ(A)`. -/
private def ofQuasiregular (x : (PreQuasiregular (Matrix n n A))ˣ) :
    unitizationGLFstOne R A n :=
  ⟨{ val := 1 + x.val.val.map (↑)
     inv := 1 + x⁻¹.val.val.map (↑)
     val_inv := by simp [Matrix.one_add_map_inr_mul_one_add_map_inr, Matrix.map_zero _ (inr_zero R)]
     inv_val := by
      simp [Matrix.one_add_map_inr_mul_one_add_map_inr, Matrix.map_zero _ (inr_zero R)] },
    mem_unitizationGLFstOne_iff.2 (Matrix.map_fst_one_add_map_inr _)⟩

private theorem coe_ofQuasiregular (x : (PreQuasiregular (Matrix n n A))ˣ) :
    (((ofQuasiregular x : unitizationGLFstOne R A n) : GL n (Unitization R A)) :
      Matrix n n (Unitization R A)) = 1 + x.val.val.map (↑) :=
  (rfl)

variable (R A n)

/-- The invertible matrices over `A⁺ = Unitization R A` with identity scalar part are the
quasi-units of the nonunital matrix ring `Mₙ(A)`: `u ↦ u - 1`, with inverse `x ↦ 1 + x`. The
target does not involve `R`. -/
def unitizationGLFstOneEquiv :
    unitizationGLFstOne R A n ≃* (PreQuasiregular (Matrix n n A))ˣ where
  toFun := toQuasiregular
  invFun := ofQuasiregular
  left_inv u := Subtype.ext <| Units.ext <| by
    rw [coe_ofQuasiregular, val_val_toQuasiregular]
    exact Matrix.one_add_map_inr_map_snd (map_fst_of_mem u.property)
  right_inv x := Units.ext <| PreQuasiregular.equiv.symm.injective <| by
    simp only [PreQuasiregular.equiv_symm_apply, val_val_toQuasiregular, coe_ofQuasiregular]
    exact Matrix.map_snd_one_add_map_inr _
  map_mul' u v := Units.ext <| PreQuasiregular.equiv.symm.injective <| by
    simp only [PreQuasiregular.equiv_symm_apply, Units.val_mul, PreQuasiregular.val_mul,
      val_val_toQuasiregular, Subgroup.coe_mul]
    exact Matrix.map_snd_mul_of_map_fst_eq_one (map_fst_of_mem u.property)
      (map_fst_of_mem v.property)

variable {R A n}

/-- `unitizationGLFstOneEquiv` sends a matrix to its matrix of components in `A`. -/
@[simp]
theorem val_val_unitizationGLFstOneEquiv_apply (u : unitizationGLFstOne R A n) :
    (unitizationGLFstOneEquiv R A n u).val.val =
      ((u : GL n (Unitization R A)) : Matrix n n (Unitization R A)).map fun x ↦ x.snd :=
  (rfl)

/-- The inverse of `unitizationGLFstOneEquiv` sends a quasi-unit `x` to `1 + x`. -/
@[simp]
theorem coe_unitizationGLFstOneEquiv_symm_apply (x : (PreQuasiregular (Matrix n n A))ˣ) :
    (((unitizationGLFstOneEquiv R A n).symm x : GL n (Unitization R A)) :
      Matrix n n (Unitization R A)) = 1 + x.val.val.map (↑) :=
  (rfl)

/-! ### The scalar part and the retraction onto `unitizationGLFstOne` -/

variable (R A n) in
/-- The scalar part `GLₙ(A⁺) →* GLₙ(R)` of an invertible matrix over `A⁺ = Unitization R A`,
induced by the augmentation. Its kernel is `unitizationGLFstOne R A n`. -/
def unitizationGLFst : GL n (Unitization R A) →* GL n R :=
  Units.map ((fstHom R A : Unitization R A →+* R).mapMatrix (m := n)).toMonoidHom

variable (R A n) in
/-- The inclusion `GLₙ(R) →* GLₙ(A⁺)` of invertible scalar matrices. -/
def unitizationGLInl : GL n R →* GL n (Unitization R A) :=
  Units.map ((inlRingHom R A).mapMatrix (m := n)).toMonoidHom

/-- `unitizationGLFst` applies the augmentation to the entries. -/
theorem unitizationGLFst_def :
    unitizationGLFst R A n =
      Units.map ((fstHom R A : Unitization R A →+* R).mapMatrix (m := n)).toMonoidHom :=
  (rfl)

/-- `unitizationGLInl` applies the inclusion `R →+* A⁺` to the entries. -/
theorem unitizationGLInl_def :
    unitizationGLInl R A n = Units.map ((inlRingHom R A).mapMatrix (m := n)).toMonoidHom :=
  (rfl)

/-- The matrix of the scalar part is the entrywise scalar part. -/
@[simp]
theorem coe_unitizationGLFst (u : GL n (Unitization R A)) :
    ((unitizationGLFst R A n u : GL n R) : Matrix n n R) =
      (u : Matrix n n (Unitization R A)).map fun x ↦ x.fst :=
  (rfl)

/-- The matrix of an included scalar matrix is its entrywise inclusion. -/
@[simp]
theorem coe_unitizationGLInl (g : GL n R) :
    ((unitizationGLInl R A n g : GL n (Unitization R A)) : Matrix n n (Unitization R A)) =
      (g : Matrix n n R).map Unitization.inl :=
  (rfl)

variable (R A n) in
/-- The kernel of the scalar part is the group `unitizationGLFstOne` of invertible matrices with
identity scalar part. -/
theorem ker_unitizationGLFst : (unitizationGLFst R A n).ker = unitizationGLFstOne R A n :=
  unitizationGLFstOne_def.symm

/-- An invertible matrix over `A⁺` lies in `unitizationGLFstOne` exactly when its scalar part
`unitizationGLFst` is `1`. -/
theorem mem_unitizationGLFstOne_iff_unitizationGLFst {u : GL n (Unitization R A)} :
    u ∈ unitizationGLFstOne R A n ↔ unitizationGLFst R A n u = 1 := by
  rw [← ker_unitizationGLFst, MonoidHom.mem_ker]

/-- The scalar part of an included scalar matrix is the matrix itself. -/
@[simp]
theorem unitizationGLFst_unitizationGLInl (g : GL n R) :
    unitizationGLFst R A n (unitizationGLInl R A n g) = g :=
  Units.ext <| by
    ext i j
    simp

variable (R A n) in
/-- The retraction `g ↦ g · s(g)⁻¹` of `GLₙ(A⁺)` onto the invertible matrices with identity
scalar part, where `s(g)` is the scalar part of `g` included back into `GLₙ(A⁺)`. -/
def unitizationGLRetract (g : GL n (Unitization R A)) : GL n (Unitization R A) :=
  g * (unitizationGLInl R A n (unitizationGLFst R A n g))⁻¹

/-- The retraction multiplies by the inverse of the included scalar part. -/
theorem unitizationGLRetract_def (g : GL n (Unitization R A)) :
    unitizationGLRetract R A n g = g * (unitizationGLInl R A n (unitizationGLFst R A n g))⁻¹ :=
  (rfl)

/-- The retraction has identity scalar part. -/
theorem unitizationGLRetract_mem_unitizationGLFstOne (g : GL n (Unitization R A)) :
    unitizationGLRetract R A n g ∈ unitizationGLFstOne R A n :=
  mem_unitizationGLFstOne_iff_unitizationGLFst.2 <| by simp [unitizationGLRetract_def]

/-- The retraction fixes the invertible matrices with identity scalar part. -/
theorem unitizationGLRetract_of_mem {g : GL n (Unitization R A)}
    (hg : g ∈ unitizationGLFstOne R A n) : unitizationGLRetract R A n g = g := by
  simp [unitizationGLRetract_def, mem_unitizationGLFstOne_iff_unitizationGLFst.1 hg]

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]

/-- The scalar part commutes with stabilization. -/
theorem unitizationGLFst_stabilizeGL {m n : ℕ} (h : m ≤ n) (u : GL (Fin m) (Unitization R A)) :
    unitizationGLFst R A (Fin n) (stabilizeGL _ h u) =
      stabilizeGL R h (unitizationGLFst R A (Fin m) u) :=
  (stabilizeGL_map h _ u).symm

/-- Stabilization preserves the invertible matrices with identity scalar part. -/
theorem stabilizeGL_mem_unitizationGLFstOne {m n : ℕ} (h : m ≤ n)
    {u : GL (Fin m) (Unitization R A)} (hu : u ∈ unitizationGLFstOne R A (Fin m)) :
    stabilizeGL _ h u ∈ unitizationGLFstOne R A (Fin n) := by
  rw [mem_unitizationGLFstOne_iff_unitizationGLFst, unitizationGLFst_stabilizeGL,
    mem_unitizationGLFstOne_iff_unitizationGLFst.1 hu, map_one]

end Ring

section Star

variable {R A : Type*} [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A] {n : Type*}
  [Fintype n] [DecidableEq n]

/-- The scalar part of a unitary matrix over `A⁺` is a unitary scalar matrix. -/
theorem coe_unitizationGLFst_mem_unitary {g : GL n (Unitization R A)}
    (hg : (g : Matrix n n (Unitization R A)) ∈ unitary _) :
    ((unitizationGLFst R A n g : GL n R) : Matrix n n R) ∈ unitary (Matrix n n R) := by
  have h : (fun x : Unitization R A ↦ x.fst) = ⇑(fstHom R A : Unitization R A →+* R) :=
    funext fun x ↦ (fstHom_apply R A x).symm
  rw [coe_unitizationGLFst, h]
  exact Matrix.map_mem_unitary _ fst_star hg

/-- A unitary scalar matrix stays unitary over `A⁺`. -/
theorem coe_unitizationGLInl_mem_unitary {g : GL n R}
    (hg : (g : Matrix n n R) ∈ unitary (Matrix n n R)) :
    ((unitizationGLInl R A n g : GL n (Unitization R A)) : Matrix n n (Unitization R A)) ∈
      unitary _ := by
  rw [coe_unitizationGLInl, ← funext (inlRingHom_apply R A)]
  exact Matrix.map_mem_unitary _ (fun x ↦ inl_star x) hg

/-- The retraction `g ↦ g · s(g)⁻¹` onto the matrices with identity scalar part preserves unitary
matrices. -/
theorem coe_unitizationGLRetract_mem_unitary {g : GL n (Unitization R A)}
    (hg : (g : Matrix n n (Unitization R A)) ∈ unitary _) :
    ((unitizationGLRetract R A n g : GL n (Unitization R A)) : Matrix n n (Unitization R A)) ∈
      unitary _ := by
  have h := coe_unitizationGLInl_mem_unitary (A := A) (coe_unitizationGLFst_mem_unitary hg)
  rw [unitizationGLRetract_def, Units.val_mul, ← Units.mem_unitary_iff_star_eq_inv.1 h]
  exact mul_mem hg (Unitary.star_mem h)

end Star

section Prod

variable {R A B : Type*} [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A]
  [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
  [NonUnitalSemiring B] [StarRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  [StarModule R B] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Decomposition of an invertible matrix over `(A × B)⁺`.** With `e₁(a, b) = (a, 0)`,
`e₂(a, b) = (0, b)` and `s` the scalar part of `u`, `e₁(u) · s⁻¹ · e₂(u) = u`. -/
theorem units_map_starMap_mul_inv_mul (u : GL n (Unitization R (A × B))) :
    Units.map ((starMap ((NonUnitalStarAlgHom.inl R A B).comp
        (NonUnitalStarAlgHom.fst R A B)) : Unitization R (A × B) →+* Unitization R (A × B)
          ).mapMatrix (m := n)).toMonoidHom u *
      (unitizationGLInl R (A × B) n (unitizationGLFst R (A × B) n u))⁻¹ *
      Units.map ((starMap ((NonUnitalStarAlgHom.inr R A B).comp
        (NonUnitalStarAlgHom.snd R A B)) : Unitization R (A × B) →+* Unitization R (A × B)
          ).mapMatrix (m := n)).toMonoidHom u = u := by
  -- `u = s + N₁ + N₂`, with `s` the scalar part and `N₁`, `N₂` the parts with entries in `A`
  -- and in `B`; then `e₁(u) = s + N₁` and `e₂(u) = s + N₂`.
  set s := unitizationGLInl R (A × B) n (unitizationGLFst R (A × B) n u)
  let N₁ : Matrix n n (Unitization R (A × B)) :=
    (u : Matrix n n (Unitization R (A × B))).map fun x ↦ inr (x.snd.1, 0)
  let N₂ : Matrix n n (Unitization R (A × B)) :=
    (u : Matrix n n (Unitization R (A × B))).map fun x ↦ inr (0, x.snd.2)
  have hs : (s : Matrix n n (Unitization R (A × B))) =
      (u : Matrix n n (Unitization R (A × B))).map fun x ↦ inl x.fst := by
    simp [s, Matrix.map_map, Function.comp_def]
  have hN : N₁ * (s⁻¹ : GL n (Unitization R (A × B))) * N₂ = 0 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    simp [s, N₁, N₂, ← map_inv, Unitization.inr_mul_inl, ← Unitization.inr_mul, Prod.mk_zero_zero]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Units.coe_map, Units.coe_map]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.mapMatrix_apply]
  have h₁ : (u : Matrix n n (Unitization R (A × B))).map
      (starMap ((NonUnitalStarAlgHom.inl R A B).comp (NonUnitalStarAlgHom.fst R A B)) :
        Unitization R (A × B) →+* Unitization R (A × B)) = s + N₁ := by
    rw [hs]
    ext i j <;> simp [N₁]
  have h₂ : (u : Matrix n n (Unitization R (A × B))).map
      (starMap ((NonUnitalStarAlgHom.inr R A B).comp (NonUnitalStarAlgHom.snd R A B)) :
        Unitization R (A × B) →+* Unitization R (A × B)) = s + N₂ := by
    rw [hs]
    ext i j <;> simp [N₂]
  have hu : (u : Matrix n n (Unitization R (A × B))) = s + N₁ + N₂ := by
    rw [hs]
    ext i j <;> simp [N₁, N₂]
  rw [h₁, h₂, add_mul_mul_add_of_mul_eq_one (Units.mul_inv s) (Units.inv_mul s) hN, hu]

end Prod

section Extension

variable {R J A Q : Type*} [CommSemiring R] [StarRing R]
  [NonUnitalSemiring J] [StarRing J] [Module R J] [IsScalarTower R J J] [SMulCommClass R J J]
  [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [StarModule R A]
  [NonUnitalSemiring Q] [StarRing Q] [Module R Q] [IsScalarTower R Q Q] [SMulCommClass R Q Q]
  [StarModule R Q] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrices congruent to a scalar matrix modulo an ideal.** Let `π : A → Q` vanish only on the
image of `ι : J → A`, as for an extension `0 → J → A → Q → 0`. The entries of a matrix over `A⁺`
which `π⁺` sends to a scalar matrix lie in the image of `ι⁺`. -/
theorem mem_range_starMap_of_map_starMap_eq_map_algebraMap {ι : J →⋆ₙₐ[R] A}
    {π : A →⋆ₙₐ[R] Q} (h : ∀ a, π a = 0 → a ∈ Set.range ι) {l m : Type*}
    {M : Matrix l m (Unitization R A)} {N : Matrix l m R}
    (hM : M.map (starMap π) = N.map (algebraMap R (Unitization R Q))) (i : l) (j : m) :
    M i j ∈ Set.range (starMap ι) :=
  mem_range_starMap_iff.2 <| h _ <| by
    simpa using congrArg (fun x : Unitization R Q ↦ x.snd) (congr_fun₂ hM i j)

/-- **Invertible matrices congruent to the identity modulo an ideal.** Let `ι : J → A` be injective
and `π : A → Q` vanish only on the image of `ι`, as for an extension `0 → J → A → Q → 0`. An
invertible matrix over `A⁺` which `π⁺` sends to the identity matrix is the image under `ι⁺` of an
invertible matrix over `J⁺`. -/
theorem exists_units_map_starMap_eq_of_units_map_starMap_eq_one {ι : J →⋆ₙₐ[R] A}
    {π : A →⋆ₙₐ[R] Q} (hι : Function.Injective ι) (h : ∀ a, π a = 0 → a ∈ Set.range ι)
    {g : GL n (Unitization R A)}
    (hg : Units.map ((starMap π : Unitization R A →+* Unitization R Q).mapMatrix
      (m := n)).toMonoidHom g = 1) :
    ∃ y : GL n (Unitization R J),
      Units.map ((starMap ι : Unitization R J →+* Unitization R A).mapMatrix
        (m := n)).toMonoidHom y = g := by
  -- A matrix sent to the identity matrix by `π⁺` has its entries in the image of `ι⁺`.
  have hrange {M : Matrix n n (Unitization R A)}
      (hM : (starMap π : Unitization R A →+* Unitization R Q).mapMatrix M = 1) :
      M ∈ Set.range (starMap ι : Unitization R J →+* Unitization R A).mapMatrix := by
    choose N hN using mem_range_starMap_of_map_starMap_eq_map_algebraMap h (M := M) (N := 1)
      (by rw [Matrix.map_one _ (map_zero _) (map_one _)]; simpa using hM)
    exact ⟨Matrix.of N, Matrix.ext fun i j ↦ hN i j⟩
  refine exists_units_map_eq_of_mem_range
    (Matrix.map_injective (starMap_injective hι)) (hrange ?_) (hrange ?_)
  · simpa using congr_arg Units.val hg
  · simpa using congr_arg Units.val (congr_arg Inv.inv hg)

end Extension

section ChangeOfScalars

variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [NonUnitalSemiring A]
  [Module S A] [IsScalarTower S A A] [SMulCommClass S A A] [Module R A] [IsScalarTower R S A]
  [IsScalarTower R A A] [SMulCommClass R A A] {n : Type*} [Fintype n] [DecidableEq n]

/-- The isomorphisms `unitizationGLFstOneEquiv` for scalar rings `R` and `S` are compatible with
the change of scalars `Unitization.mapScalars`, `(r, a) ↦ (algebraMap R S r, a)`: the matrix
`1 + x` over `Unitization R A` goes to the matrix `1 + x` over `Unitization S A`. -/
theorem units_map_unitizationGLFstOneEquiv_symm (x : (PreQuasiregular (Matrix n n A))ˣ) :
    Units.map ((mapScalars R S A : Unitization R A →+* Unitization S A).mapMatrix
        (m := n)).toMonoidHom
      ((unitizationGLFstOneEquiv R A n).symm x) = (unitizationGLFstOneEquiv S A n).symm x := by
  ext i j : 2
  by_cases hij : i = j <;> simp [hij]

end ChangeOfScalars

section Unital

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A] (n : Type*) [Fintype n]
  [DecidableEq n]

/-- For a unital algebra `A`, the invertible matrices over `A⁺ = Unitization R A` with identity
scalar part are isomorphic to `GLₙ(A)`, through the map `(r, a) ↦ r • 1 + a` on entries: both are
the quasi-units of `Mₙ(A)`. The inverse sends `u` to `1 + (u - 1)`. -/
def unitizationGLFstOneEquivGL : unitizationGLFstOne R A n ≃* GL n A :=
  (unitizationGLFstOneEquiv R A n).trans
    (Units.mapEquiv (PreQuasiregular.oneAddMulEquiv (Matrix n n A)))

variable {R A n}

/-- `unitizationGLFstOneEquivGL` applies `(r, a) ↦ r • 1 + a` to the entries. -/
@[simp]
theorem unitizationGLFstOneEquivGL_apply (u : unitizationGLFstOne R A n) :
    unitizationGLFstOneEquivGL R A n u =
      Units.map ((lift (NonUnitalAlgHom.id R A) : Unitization R A →+* A).mapMatrix
        (m := n)).toMonoidHom u := by
  ext i j
  have h := congr_fun₂ (map_fst_of_mem u.property) i j
  simp only [Matrix.map_apply, Matrix.one_apply] at h
  simp [unitizationGLFstOneEquivGL, Matrix.one_apply, h, apply_ite (algebraMap R A)]

/-- The inverse of `unitizationGLFstOneEquivGL` sends `u` to `1 + (u - 1)`, with `u - 1` read in
`A ⊆ A⁺`. -/
@[simp]
theorem coe_unitizationGLFstOneEquivGL_symm_apply (u : GL n A) :
    (((unitizationGLFstOneEquivGL R A n).symm u : GL n (Unitization R A)) :
      Matrix n n (Unitization R A)) = 1 + ((u : Matrix n n A) - 1).map (↑) := by
  simp [unitizationGLFstOneEquivGL]

end Unital

end TauCeti
