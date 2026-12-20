/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.TimeTransport
public import TauCeti.FieldTheory.RatFunc.RescaleEval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Framing uniqueness and automorphism bitorsors for rational q-difference systems

This file establishes three complementary ingredients for uniqueness of horizontal maps and
time transport of matrix difference systems `σ(Y) = A Y`:

1. **Automorphism bitorsors.** Over any semiring `R` with an endomorphism `σ`, the invertible
   horizontal self-intertwiners of `A : GL ι R` form a subgroup `horizontalAut σ A` (identified
   with `CategoryTheory.Aut` for `Fin n`), and the set `horizontalIsos σ A B` of horizontal
   isomorphisms from `A` to `B` is simultaneously a right `horizontalAut σ A`-torsor and a left
   `horizontalAut σ B`-torsor (with compatible commuting actions and conjugation comparison).

2. **Singular support and orbit avoidance.** Over `RatFunc K`, a matrix is regular at `t : K`
   when every entry lies in `TauCeti.RationalSpecialization.regularSubring t`
   (`IsRegularMatrixAt`). The `singularSupport` of `A : GL n (RatFunc K)` is the finite set of
   points where `A` or `A⁻¹` has a pole, equivalently where `A` fails to be regular or its value
   fails to be invertible (`notMem_singularSupport_iff_isUnit_map_eval`). Under
   `Infinite (Kˣ ⧸ Subgroup.zpowers q)` every finite family of singular supports is avoided by a
   full `q^ℤ`-orbit; over an uncountable field such as `ℂ`, every countable family is avoided.

3. **Orbit propagation and framing uniqueness.** For the rational shift `RatFunc.rescale q` with
   `¬ IsOfFinOrder q`, a horizontal matrix `H` satisfying `H(q z) A(z) = B(z) H(z)` propagates
   regularity and vanishing along the forward orbit `q^ℕ * z₀` (and regularity along `q^ℤ * z₀`
   when the full orbit avoids both singular supports). Since the forward orbit is infinite, `H` is
   uniquely determined by its value at a single framing point `z₀`
   (`eq_of_horizontal_eval_eq`). In particular, evaluation at `z₀` is injective on regular
   horizontal automorphisms, and a time-transport cocycle `IsTimeTransport` is uniquely determined
   by its framed values (on all arrows, or only on generators of a surjection from a free group).
-/

public section

noncomputable section

open CategoryTheory Matrix TauCeti.AutomorphicBundles TauCeti.RationalSpecialization

universe u

namespace TauCeti.MatrixDifferenceSystem

/-! ### Automorphism bitorsor on horizontal isomorphisms -/

section Bitorsor

variable {R : Type u} [Semiring R]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The subgroup of invertible horizontal automorphisms of a matrix difference system `A`:
matrices `U ∈ GL ι R` satisfying `U.map σ * A = A * U`. -/
def horizontalAut (σ : R →+* R) (A : GL ι R) : Subgroup (GL ι R) where
  carrier := {U | U.val.map σ * A.val = A.val * U.val}
  one_mem' := by simp [Matrix.map_one]
  mul_mem' {U V} hU hV := by
    rw [Set.mem_ofPred_eq, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc, hV,
      ← Matrix.mul_assoc, hU, Matrix.mul_assoc]
  inv_mem' {U} hU := Matrix.map_inv_mul_eq_mul_inv σ hU

/-- Membership in `horizontalAut σ A` is the horizontal commutation equation `σ(U) A = A U`. -/
@[simp]
theorem mem_horizontalAut {σ : R →+* R} {A U : GL ι R} :
    U ∈ horizontalAut σ A ↔ U.val.map σ * A.val = A.val * U.val :=
  (Iff.rfl)

/-- The set of horizontal isomorphisms from `A` to `B`: matrices `G ∈ GL ι R` satisfying
`G.map σ * A = B * G`. -/
def horizontalIsos (σ : R →+* R) (A B : GL ι R) : Set (GL ι R) :=
  {G | G.val.map σ * A.val = B.val * G.val}

/-- Membership in `horizontalIsos σ A B` is the horizontal equation `σ(G) A = B G`. -/
@[simp]
theorem mem_horizontalIsos {σ : R →+* R} {A B G : GL ι R} :
    G ∈ horizontalIsos σ A B ↔ G.val.map σ * A.val = B.val * G.val :=
  (Iff.rfl)

/-- Right multiplication by a horizontal automorphism of `A` preserves `horizontalIsos σ A B`. -/
theorem mul_mem_horizontalIsos_of_mem_horizontalAut_right {σ : R →+* R} {A B G U : GL ι R}
    (hG : G ∈ horizontalIsos σ A B) (hU : U ∈ horizontalAut σ A) :
    G * U ∈ horizontalIsos σ A B := by
  rw [mem_horizontalIsos, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc,
    mem_horizontalAut.mp hU, ← Matrix.mul_assoc, mem_horizontalIsos.mp hG, Matrix.mul_assoc]

/-- Left multiplication by a horizontal automorphism of `B` preserves `horizontalIsos σ A B`. -/
theorem mul_mem_horizontalIsos_of_mem_horizontalAut_left {σ : R →+* R} {A B V G : GL ι R}
    (hV : V ∈ horizontalAut σ B) (hG : G ∈ horizontalIsos σ A B) :
    V * G ∈ horizontalIsos σ A B := by
  rw [mem_horizontalIsos, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc,
    mem_horizontalIsos.mp hG, ← Matrix.mul_assoc, mem_horizontalAut.mp hV, Matrix.mul_assoc]

/-- The inverse of a horizontal isomorphism from `A` to `B` goes from `B` to `A`. -/
theorem inv_mem_horizontalIsos {σ : R →+* R} {A B G : GL ι R}
    (hG : G ∈ horizontalIsos σ A B) : G⁻¹ ∈ horizontalIsos σ B A :=
  Matrix.map_inv_mul_eq_mul_inv σ hG

/-- The ratio `G₁⁻¹ * G₂` of two horizontal isomorphisms from `A` to `B` is a horizontal
automorphism of `A`. -/
theorem inv_mul_mem_horizontalAut {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    G₁⁻¹ * G₂ ∈ horizontalAut σ A := by
  rw [mem_horizontalAut, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc,
    mem_horizontalIsos.mp h₂, ← Matrix.mul_assoc, mem_horizontalIsos.mp (inv_mem_horizontalIsos h₁),
    Matrix.mul_assoc]

/-- The ratio `G₂ * G₁⁻¹` of two horizontal isomorphisms from `A` to `B` is a horizontal
automorphism of `B`. -/
theorem mul_inv_mem_horizontalAut {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    G₂ * G₁⁻¹ ∈ horizontalAut σ B := by
  rw [mem_horizontalAut, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc,
    mem_horizontalIsos.mp (inv_mem_horizontalIsos h₁), ← Matrix.mul_assoc,
    mem_horizontalIsos.mp h₂, Matrix.mul_assoc]

/-- **Right torsor property.** Any two horizontal isomorphisms `G₁, G₂ : A → B` differ on the
right by a unique horizontal automorphism of `A`. -/
theorem existsUnique_mul_eq_of_mem_horizontalIsos {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    ∃! U : horizontalAut σ A, G₁ * (U : GL ι R) = G₂ := by
  refine ⟨⟨G₁⁻¹ * G₂, inv_mul_mem_horizontalAut h₁ h₂⟩, by simp, fun U hU ↦ ?_⟩
  exact Subtype.ext (eq_inv_mul_of_mul_eq hU)

/-- **Left torsor property.** Any two horizontal isomorphisms `G₁, G₂ : A → B` differ on the
left by a unique horizontal automorphism of `B`. -/
theorem existsUnique_left_mul_eq_of_mem_horizontalIsos {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    ∃! V : horizontalAut σ B, (V : GL ι R) * G₁ = G₂ := by
  refine ⟨⟨G₂ * G₁⁻¹, mul_inv_mem_horizontalAut h₁ h₂⟩, by simp, fun V hV ↦ ?_⟩
  exact Subtype.ext (eq_mul_inv_of_mul_eq hV)

/-- Given a basepoint `G₀ : A → B`, right multiplication identifies `horizontalAut σ A` with
`horizontalIsos σ A B`. -/
def rightTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    horizontalAut σ A ≃ horizontalIsos σ A B where
  toFun U := ⟨G₀ * U.val, mul_mem_horizontalIsos_of_mem_horizontalAut_right hG₀ U.property⟩
  invFun G := ⟨G₀⁻¹ * G.val, inv_mul_mem_horizontalAut hG₀ G.property⟩
  left_inv U := Subtype.ext (inv_mul_cancel_left G₀ U.val)
  right_inv G := Subtype.ext (mul_inv_cancel_left G₀ G.val)

/-- The forward map of `rightTorsorEquiv` multiplies on the left by the basepoint `G₀`. -/
@[simp]
theorem coe_rightTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B)
    (U : horizontalAut σ A) : ((rightTorsorEquiv hG₀ U : horizontalIsos σ A B) : GL ι R) =
      G₀ * U.val := (rfl)

/-- The inverse map of `rightTorsorEquiv` multiplies on the left by `G₀⁻¹`. -/
@[simp]
theorem coe_rightTorsorEquiv_symm {σ : R →+* R} {A B G₀ : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) (G : horizontalIsos σ A B) :
    ((rightTorsorEquiv hG₀).symm G : GL ι R) = G₀⁻¹ * G.val := (rfl)

/-- Given a basepoint `G₀ : A → B`, left multiplication identifies `horizontalAut σ B` with
`horizontalIsos σ A B`. -/
def leftTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    horizontalAut σ B ≃ horizontalIsos σ A B where
  toFun V := ⟨V.val * G₀, mul_mem_horizontalIsos_of_mem_horizontalAut_left V.property hG₀⟩
  invFun G := ⟨G.val * G₀⁻¹, mul_inv_mem_horizontalAut hG₀ G.property⟩
  left_inv V := Subtype.ext (mul_inv_cancel_right V.val G₀)
  right_inv G := Subtype.ext (inv_mul_cancel_right G.val G₀)

/-- The forward map of `leftTorsorEquiv` multiplies on the right by the basepoint `G₀`. -/
@[simp]
theorem coe_leftTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B)
    (V : horizontalAut σ B) : ((leftTorsorEquiv hG₀ V : horizontalIsos σ A B) : GL ι R) =
      V.val * G₀ := (rfl)

/-- The inverse map of `leftTorsorEquiv` multiplies on the right by `G₀⁻¹`. -/
@[simp]
theorem coe_leftTorsorEquiv_symm {σ : R →+* R} {A B G₀ : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) (G : horizontalIsos σ A B) :
    ((leftTorsorEquiv hG₀).symm G : GL ι R) = G.val * G₀⁻¹ := (rfl)

/-- Conjugation by a horizontal isomorphism `G₀ : A → B` identifies `horizontalAut σ A` with
`horizontalAut σ B`. -/
theorem conj_mem_horizontalAut_iff {σ : R →+* R} {A B G₀ U : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    G₀ * U * G₀⁻¹ ∈ horizontalAut σ B ↔ U ∈ horizontalAut σ A := by
  constructor
  · intro h
    have h' := mul_mem_horizontalIsos_of_mem_horizontalAut_left h hG₀
    rw [mul_assoc, inv_mul_cancel, mul_one] at h'
    simpa only [inv_mul_cancel_left] using inv_mul_mem_horizontalAut hG₀ h'
  · intro hU
    exact mul_inv_mem_horizontalAut hG₀
      (mul_mem_horizontalIsos_of_mem_horizontalAut_right hG₀ hU)

end Matrix

/-- For a matrix difference system `A`, `horizontalAut σ A.matrix` is multiplicatively
equivalent to the categorical automorphism group `CategoryTheory.Aut A`. -/
def horizontalAutEquivAut {σ : R →+* R} (A : MatrixDifferenceSystem σ) :
    horizontalAut σ A.matrix ≃* Aut A where
  toFun U := Aut.of
    { hom := homMk U.val.val (mem_horizontalAut.mp U.property)
      inv := homMk U.val⁻¹.val (Matrix.map_inv_mul_eq_mul_inv σ (mem_horizontalAut.mp U.property))
      hom_inv_id := hom_ext (by
        rw [comp_val, id_val, homMk_val, homMk_val]; exact Units.inv_mul U.val)
      inv_hom_id := hom_ext (by
        rw [comp_val, id_val, homMk_val, homMk_val]; exact Units.mul_inv U.val) }
  invFun e := ⟨⟨e.asIso.hom.val, e.asIso.inv.val,
      congrArg Subtype.val e.asIso.inv_hom_id, congrArg Subtype.val e.asIso.hom_inv_id⟩,
    mem_horizontalAut.mpr e.asIso.hom.property⟩
  left_inv U := Subtype.ext (Units.ext (homMk_val U.val.val _))
  right_inv e := Aut.ext (Iso.ext (hom_ext (by simp [homMk_val])))
  map_mul' U V := Aut.ext (Iso.ext (hom_ext (by simp [homMk_val, comp_val])))

/-- The forward morphism matrix of `horizontalAutEquivAut A U` is `U`. -/
@[simp]
theorem horizontalAutEquivAut_hom_val {σ : R →+* R} (A : MatrixDifferenceSystem σ)
    (U : horizontalAut σ A.matrix) :
    (horizontalAutEquivAut A U).asIso.hom.val = U.val.val := by
  simp [horizontalAutEquivAut]

/-- The inverse morphism matrix of `horizontalAutEquivAut A U` is `U⁻¹`. -/
@[simp]
theorem horizontalAutEquivAut_inv_val {σ : R →+* R} (A : MatrixDifferenceSystem σ)
    (U : horizontalAut σ A.matrix) :
    (horizontalAutEquivAut A U).asIso.inv.val = (U.val⁻¹).val := by
  simp [horizontalAutEquivAut]

/-- The inverse of `horizontalAutEquivAut A` extracts the forward morphism matrix. -/
@[simp]
theorem coe_horizontalAutEquivAut_symm {σ : R →+* R} (A : MatrixDifferenceSystem σ) (e : Aut A) :
    ((horizontalAutEquivAut A).symm e : GL (Fin A.size) R).val = e.asIso.hom.val := by
  simp [horizontalAutEquivAut]

/-- Horizontal isomorphisms between `⟨n, A⟩` and `⟨n, B⟩` correspond bijectively to categorical
isomorphisms in `MatrixDifferenceSystem σ`. -/
def horizontalIsosEquivIso {σ : R →+* R} {n : ℕ} (A B : GL (Fin n) R) :
    horizontalIsos σ A B ≃ ((⟨n, A⟩ : MatrixDifferenceSystem σ) ≅ ⟨n, B⟩) where
  toFun G :=
    { hom := homMk G.val.val (mem_horizontalIsos.mp G.property)
      inv := homMk G.val⁻¹.val (Matrix.map_inv_mul_eq_mul_inv σ (mem_horizontalIsos.mp G.property))
      hom_inv_id := hom_ext (by
        rw [comp_val, id_val, homMk_val, homMk_val]; exact Units.inv_mul G.val)
      inv_hom_id := hom_ext (by
        rw [comp_val, id_val, homMk_val, homMk_val]; exact Units.mul_inv G.val) }
  invFun e := ⟨⟨e.hom.val, e.inv.val,
      congrArg Subtype.val e.inv_hom_id, congrArg Subtype.val e.hom_inv_id⟩,
    mem_horizontalIsos.mpr e.hom.property⟩
  left_inv G := Subtype.ext (Units.ext (by simp [homMk_val]))
  right_inv e := Iso.ext (hom_ext (by simp [homMk_val]))

/-- The forward morphism matrix of `horizontalIsosEquivIso A B G` is `G`. -/
@[simp]
theorem horizontalIsosEquivIso_hom_val {σ : R →+* R} {n : ℕ} {A B : GL (Fin n) R}
    (G : horizontalIsos σ A B) : (horizontalIsosEquivIso A B G).hom.val = G.val.val := by
  simp [horizontalIsosEquivIso]

/-- The inverse morphism matrix of `horizontalIsosEquivIso A B G` is `G⁻¹`. -/
@[simp]
theorem horizontalIsosEquivIso_inv_val {σ : R →+* R} {n : ℕ} {A B : GL (Fin n) R}
    (G : horizontalIsos σ A B) : (horizontalIsosEquivIso A B G).inv.val = (G.val⁻¹).val := by
  simp [horizontalIsosEquivIso]

/-- The inverse of `horizontalIsosEquivIso A B` extracts the forward morphism matrix. -/
@[simp]
theorem coe_horizontalIsosEquivIso_symm {σ : R →+* R} {n : ℕ} {A B : GL (Fin n) R}
    (e : (⟨n, A⟩ : MatrixDifferenceSystem σ) ≅ ⟨n, B⟩) :
    ((horizontalIsosEquivIso A B).symm e : GL (Fin n) R).val = e.hom.val := by
  simp [horizontalIsosEquivIso]

end Bitorsor

/-! ### Regularity, evaluation, and singular support over `RatFunc K` -/

section SingularSupport

variable {K : Type*} [Field K]

/-- A matrix over `RatFunc K` is regular at `t : K` when every entry lies in
`TauCeti.RationalSpecialization.regularSubring t`. -/
def IsRegularMatrixAt {m n : Type*} (t : K) (M : Matrix m n (RatFunc K)) : Prop :=
  ∀ i j, M i j ∈ regularSubring t

/-- Unfolding characterization of entrywise regularity of a matrix at `t`. -/
@[simp]
theorem isRegularMatrixAt_iff {m n : Type*} {t : K} {M : Matrix m n (RatFunc K)} :
    IsRegularMatrixAt t M ↔ ∀ i j, M i j ∈ regularSubring t :=
  (Iff.rfl)

/-- The zero matrix is regular at every point `t`. -/
theorem IsRegularMatrixAt.zero {m n : Type*} (t : K) :
    IsRegularMatrixAt t (0 : Matrix m n (RatFunc K)) :=
  fun _ _ ↦ zero_mem _

/-- The identity matrix is regular at every point `t`. -/
theorem IsRegularMatrixAt.one {n : Type*} [DecidableEq n] (t : K) :
    IsRegularMatrixAt t (1 : Matrix n n (RatFunc K)) := fun i j ↦ by
  by_cases h : i = j
  · simp [Matrix.one_apply, h, one_mem]
  · simp [h, zero_mem]

/-- Sums of matrices regular at `t` are regular at `t`. -/
theorem IsRegularMatrixAt.add {m n : Type*} {t : K} {M N : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    IsRegularMatrixAt t (M + N) :=
  fun i j ↦ add_mem (hM i j) (hN i j)

/-- The negation of a matrix regular at `t` is regular at `t`. -/
theorem IsRegularMatrixAt.neg {m n : Type*} {t : K} {M : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) : IsRegularMatrixAt t (-M) :=
  fun i j ↦ neg_mem (hM i j)

/-- Differences of matrices regular at `t` are regular at `t`. -/
theorem IsRegularMatrixAt.sub {m n : Type*} {t : K} {M N : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    IsRegularMatrixAt t (M - N) :=
  fun i j ↦ sub_mem (hM i j) (hN i j)

/-- Products of matrices regular at `t` are regular at `t`. -/
theorem IsRegularMatrixAt.mul {m k n : Type*} [Fintype k] {t : K}
    {M : Matrix m k (RatFunc K)} {N : Matrix k n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    IsRegularMatrixAt t (M * N) := fun i j ↦ by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ ↦ mul_mem (hM i l) (hN l j)

/-- A rescaled matrix `M.map (rescale q)` is regular at `t` iff `M` is regular at `q * t`. -/
theorem isRegularMatrixAt_map_rescale_iff {m n : Type*} (q : Kˣ) (t : K)
    (M : Matrix m n (RatFunc K)) :
    IsRegularMatrixAt t (M.map (TauCeti.RatFunc.rescale q)) ↔
      IsRegularMatrixAt ((q : K) * t) M := by
  simp only [isRegularMatrixAt_iff, Matrix.map_apply,
    _root_.RatFunc.rescale_mem_regularSubring_iff]

/-- Entrywise total evaluation of a rescaled matrix at `t` equals evaluation at `q * t`. -/
theorem map_eval_map_rescale {m n : Type*} (q : Kˣ) (t : K)
    (M : Matrix m n (RatFunc K)) :
    (M.map (TauCeti.RatFunc.rescale q)).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) * t)) := by
  ext i j
  simp only [Matrix.map_apply, _root_.RatFunc.eval_rescale]

/-- Entrywise evaluation is additive on matrices regular at `t`. -/
theorem map_eval_add_of_isRegularMatrixAt {m n : Type*} {t : K}
    {M N : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    (M + N).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) t) +
        N.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  ext i j
  have h := map_add (regularEval t) ⟨M i j, hM i j⟩ ⟨N i j, hN i j⟩
  rw [regularEval_apply, regularEval_apply, regularEval_apply, Subring.coe_add] at h
  simpa only [Matrix.map_apply, Matrix.add_apply] using h

/-- Entrywise evaluation is subtractive on matrices regular at `t`. -/
theorem map_eval_sub_of_isRegularMatrixAt {m n : Type*} {t : K}
    {M N : Matrix m n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    (M - N).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) t) -
        N.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  ext i j
  have h := map_sub (regularEval t) ⟨M i j, hM i j⟩ ⟨N i j, hN i j⟩
  rw [regularEval_apply, regularEval_apply, regularEval_apply, AddSubgroupClass.coe_sub] at h
  simpa only [Matrix.map_apply, Matrix.sub_apply] using h

/-- Entrywise evaluation is multiplicative on matrices regular at `t`. -/
theorem map_eval_mul_of_isRegularMatrixAt {m k n : Type*} [Fintype k] {t : K}
    {M : Matrix m k (RatFunc K)} {N : Matrix k n (RatFunc K)}
    (hM : IsRegularMatrixAt t M) (hN : IsRegularMatrixAt t N) :
    (M * N).map (_root_.RatFunc.eval (RingHom.id K) t) =
      M.map (_root_.RatFunc.eval (RingHom.id K) t) *
        N.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  ext i j
  have h := map_sum (regularEval t) (fun l : k ↦ (⟨M i l, hM i l⟩ : regularSubring t) *
    ⟨N l j, hN l j⟩) Finset.univ
  have hcoe : (↑(∑ l : k, (⟨M i l, hM i l⟩ : regularSubring t) * ⟨N l j, hN l j⟩) : RatFunc K) =
      ∑ l : k, M i l * N l j := by
    simpa only [Subring.coe_subtype, map_mul] using
      map_sum (regularSubring t).subtype
        (fun l : k ↦ (⟨M i l, hM i l⟩ : regularSubring t) * ⟨N l j, hN l j⟩) Finset.univ
  rw [regularEval_apply, hcoe] at h
  simpa only [Matrix.map_apply, Matrix.mul_apply, map_mul, regularEval_apply] using h

/-- A finite matrix over `RatFunc K` fails to be regular at only finitely many points. -/
theorem finite_setOf_not_isRegularMatrixAt {m n : Type*} [Finite m] [Finite n]
    (M : Matrix m n (RatFunc K)) :
    {t : K | ¬ IsRegularMatrixAt t M}.Finite := by
  have heq : {t : K | ¬ IsRegularMatrixAt t M} =
      ⋃ p : m × n, {t : K | M p.1 p.2 ∉ regularSubring t} := by
    ext t
    simp [isRegularMatrixAt_iff, not_forall]
  rw [heq]
  exact Set.finite_iUnion fun p ↦ _root_.RatFunc.finite_setOf_not_mem_regularSubring (M p.1 p.2)

/-- The finite singular support of `A ∈ GL n (RatFunc K)`: points where `A` or `A⁻¹` has a
pole. -/
def singularSupport {n : Type*} [Fintype n] [DecidableEq n] (A : GL n (RatFunc K)) : Set K :=
  {t : K | ¬ IsRegularMatrixAt t A.val ∨ ¬ IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val}

/-- Membership in `singularSupport A`: `A` or `A⁻¹` fails to be regular at `t`. -/
@[simp]
theorem mem_singularSupport {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∈ singularSupport A ↔
      ¬ IsRegularMatrixAt t A.val ∨ ¬ IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val :=
  (Iff.rfl)

/-- A point lies outside `singularSupport A` iff both `A` and `A⁻¹` are regular there. -/
theorem notMem_singularSupport_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∉ singularSupport A ↔
      IsRegularMatrixAt t A.val ∧ IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val := by
  simp [singularSupport, not_or]

/-- A point lies outside `singularSupport A` iff `A` is regular there and its evaluated matrix
is invertible. -/
theorem notMem_singularSupport_iff_isUnit_map_eval {n : Type*} [Fintype n] [DecidableEq n]
    {A : GL n (RatFunc K)} {t : K} :
    t ∉ singularSupport A ↔
      IsRegularMatrixAt t A.val ∧
        IsUnit (A.val.map (_root_.RatFunc.eval (RingHom.id K) t)) := by
  rw [notMem_singularSupport_iff]
  constructor
  · rintro ⟨hA, hAinv⟩
    refine ⟨hA, ⟨⟨A.val.map (_root_.RatFunc.eval (RingHom.id K) t),
      (A⁻¹ : GL n (RatFunc K)).val.map (_root_.RatFunc.eval (RingHom.id K) t), ?_, ?_⟩, rfl⟩⟩
    · rw [← map_eval_mul_of_isRegularMatrixAt hA hAinv, Units.mul_inv]
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · rw [← map_eval_mul_of_isRegularMatrixAt hAinv hA, Units.inv_mul]
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · rintro ⟨hA, hu⟩
    refine ⟨hA, ?_⟩
    let A₀ : Matrix n n (regularSubring t) := fun i j ↦ ⟨A.val i j, hA i j⟩
    have hmap : A₀.map (regularEval t) = A.val.map (_root_.RatFunc.eval (RingHom.id K) t) := by
      ext i j; rw [Matrix.map_apply, Matrix.map_apply, regularEval_apply]
    have hdet : IsUnit A₀.det := by
      rw [isUnit_iff_regularEval_ne_zero]
      have hd : regularEval t A₀.det = (A₀.map (regularEval t)).det := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
      rw [hd, hmap]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det A₀).mpr hdet
    have hmapA : GeneralLinearGroup.map (regularSubring t).subtype U = A :=
      Units.ext (Matrix.ext fun i j ↦ by
        simp only [GeneralLinearGroup.map_apply, hU, A₀]; rfl)
    intro i j
    have hinv : (A⁻¹ : GL n (RatFunc K)).val i j =
        (GeneralLinearGroup.map (regularSubring t).subtype U⁻¹).val i j := by
      rw [← hmapA, ← map_inv]
    rw [hinv, GeneralLinearGroup.map_apply]
    exact ((U⁻¹ : GL n (regularSubring t)).val i j).property

/-- The singular support of an invertible rational matrix is finite. -/
theorem finite_singularSupport {n : Type*} [Fintype n] [DecidableEq n]
    (A : GL n (RatFunc K)) : (singularSupport A).Finite :=
  (finite_setOf_not_isRegularMatrixAt A.val).union
    (finite_setOf_not_isRegularMatrixAt (A⁻¹ : GL n (RatFunc K)).val)

/-- When `Kˣ ⧸ Subgroup.zpowers q` is infinite, there is a basepoint whose full `q^ℤ`-orbit
avoids the singular supports of any two invertible rational systems. -/
theorem exists_orbit_disjoint_singularSupport {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (q : Kˣ) [Infinite (Kˣ ⧸ Subgroup.zpowers q)]
    (A : GL n (RatFunc K)) (B : GL m (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ singularSupport A ∪ singularSupport B :=
  TauCeti.RatFunc.exists_zpow_mul_notMem_of_finite q
    ((finite_singularSupport A).union (finite_singularSupport B))

/-- When `Kˣ ⧸ Subgroup.zpowers q` is infinite, there is a basepoint whose full `q^ℤ`-orbit
avoids the singular supports of any finite family of invertible rational systems. -/
theorem exists_orbit_disjoint_iUnion_singularSupport {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] (q : Kˣ) [Infinite (Kˣ ⧸ Subgroup.zpowers q)]
    (A : ι → GL n (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ ⋃ i, singularSupport (A i) :=
  TauCeti.RatFunc.exists_zpow_mul_notMem_of_finite q
    (Set.finite_iUnion fun i ↦ finite_singularSupport (A i))

/-- Over an uncountable field `K`, there is a basepoint whose full `q^ℤ`-orbit avoids the
singular supports of any countable family of invertible rational systems. -/
theorem exists_orbit_disjoint_iUnion_singularSupport_of_countable {ι n : Type*} [Countable ι]
    [Fintype n] [DecidableEq n] (q : Kˣ) [Uncountable K] (A : ι → GL n (RatFunc K)) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ ⋃ i, singularSupport (A i) :=
  TauCeti.RatFunc.exists_zpow_mul_notMem_of_countable q
    (Set.countable_iUnion fun i ↦ (finite_singularSupport (A i)).countable)

end SingularSupport

/-! ### Orbit propagation and framing uniqueness -/

section FramingUniqueness

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- One forward propagation step for regularity: if `H(q z) A(z) = B(z) H(z)` and `A⁻¹`, `B`,
and `H` are regular at `t`, then `H` is regular at `q * t`. -/
theorem isRegularMatrixAt_mul_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {t : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val)
    (hB : IsRegularMatrixAt t B) (hreg : IsRegularMatrixAt t H) :
    IsRegularMatrixAt ((q : K) * t) H := by
  have hstep : H.map (TauCeti.RatFunc.rescale q) = B * H * (A⁻¹ : GL n (RatFunc K)).val := by
    rw [← hH, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← isRegularMatrixAt_map_rescale_iff q t H, hstep]
  exact (hB.mul hreg).mul hAinv

/-- One forward propagation step for evaluation: if `H(q z) A(z) = B(z) H(z)` and `A⁻¹`, `B`,
and `H` are regular at `t`, then `H(q * t) = B(t) * H(t) * A(t)⁻¹`. -/
theorem map_eval_mul_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {t : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val)
    (hB : IsRegularMatrixAt t B) (hreg : IsRegularMatrixAt t H) :
    H.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) * t)) =
      B.map (_root_.RatFunc.eval (RingHom.id K) t) *
        H.map (_root_.RatFunc.eval (RingHom.id K) t) *
          (A⁻¹ : GL n (RatFunc K)).val.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  have hstep : H.map (TauCeti.RatFunc.rescale q) = B * H * (A⁻¹ : GL n (RatFunc K)).val := by
    rw [← hH, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← map_eval_map_rescale q t H, hstep,
    map_eval_mul_of_isRegularMatrixAt (hB.mul hreg) hAinv,
    map_eval_mul_of_isRegularMatrixAt hB hreg]

/-- Forward orbit propagation of regularity along `q^ℕ * z₀`. -/
theorem isRegularMatrixAt_pow_mul_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {z₀ : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * z₀) (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * z₀) B)
    (hreg : IsRegularMatrixAt z₀ H) (k : ℕ) :
    IsRegularMatrixAt ((q : K) ^ k * z₀) H := by
  induction k with
  | zero => simpa using hreg
  | succ k ih =>
    have hstep : (q : K) ^ (k + 1) * z₀ = (q : K) * ((q : K) ^ k * z₀) := by
      rw [pow_succ', mul_assoc]
    rw [hstep]
    exact isRegularMatrixAt_mul_of_horizontal hH (hAinv k) (hB k) ih

/-- Forward orbit propagation of vanishing along `q^ℕ * z₀`. -/
theorem map_eval_pow_mul_eq_zero_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {z₀ : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * z₀) (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * z₀) B)
    (hreg : IsRegularMatrixAt z₀ H)
    (hval : H.map (_root_.RatFunc.eval (RingHom.id K) z₀) = 0) (k : ℕ) :
    H.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) ^ k * z₀)) = 0 := by
  induction k with
  | zero => simpa using hval
  | succ k ih =>
    have hstep : (q : K) ^ (k + 1) * z₀ = (q : K) * ((q : K) ^ k * z₀) := by
      rw [pow_succ', mul_assoc]
    rw [hstep, map_eval_mul_of_horizontal hH (hAinv k) (hB k)
      (isRegularMatrixAt_pow_mul_of_horizontal hH hAinv hB hreg k), ih]
    simp

/-- Full `q^ℤ`-orbit propagation of regularity when the orbit avoids `singularSupport A` and
`singularSupport B`. -/
theorem isRegularMatrixAt_zpow_mul_of_horizontal [DecidableEq m] {q z₀ : Kˣ}
    {A : GL n (RatFunc K)} {B : GL m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H)
    (horbit : ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ singularSupport A ∪ singularSupport B)
    (hreg : IsRegularMatrixAt (z₀ : K) H) (k : ℤ) :
    IsRegularMatrixAt ((q ^ k * z₀ : Kˣ) : K) H := by
  have hmem (j : ℤ) := horbit j
  induction k using Int.induction_on with
  | zero => simpa using hreg
  | succ k ih =>
    have hk := (notMem_singularSupport_iff.mp (fun h ↦ hmem k (Or.inl h))).2
    have hB := (notMem_singularSupport_iff.mp (fun h ↦ hmem k (Or.inr h))).1
    have hstep : ((q ^ ((k : ℤ) + 1) * z₀ : Kˣ) : K) = (q : K) * ((q ^ (k : ℤ) * z₀ : Kˣ) : K) := by
      rw [zpow_add_one, mul_comm (q ^ (k : ℤ)) q]; simp [mul_assoc]
    rw [hstep]
    exact isRegularMatrixAt_mul_of_horizontal hH hk hB ih
  | pred k ih =>
    let t := ((q ^ (-(k : ℤ) - 1) * z₀ : Kˣ) : K)
    have hqt : (q : K) * t = ((q ^ (-(k : ℤ)) * z₀ : Kˣ) : K) := by
      have : q * (q ^ (-(k : ℤ) - 1) * z₀) = q ^ (-(k : ℤ)) * z₀ := by
        rw [← mul_assoc, ← zpow_one_add, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by omega]
      exact congrArg Units.val this
    have hA : IsRegularMatrixAt t A.val :=
      (notMem_singularSupport_iff.mp (fun h ↦ hmem (-(k : ℤ) - 1) (Or.inl h))).1
    have hBinv : IsRegularMatrixAt t (B⁻¹ : GL m (RatFunc K)).val :=
      (notMem_singularSupport_iff.mp (fun h ↦ hmem (-(k : ℤ) - 1) (Or.inr h))).2
    have hres : IsRegularMatrixAt t (H.map (TauCeti.RatFunc.rescale q)) := by
      rw [isRegularMatrixAt_map_rescale_iff, hqt]
      exact ih
    have hback : H = (B⁻¹ : GL m (RatFunc K)).val * H.map (TauCeti.RatFunc.rescale q) * A.val := by
      rw [Matrix.mul_assoc, hH, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hres' : IsRegularMatrixAt t H := by
      rw [hback]
      exact (hBinv.mul hres).mul hA
    exact hres'

private theorem injective_pow_mul_of_not_isOfFinOrder {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q) :
    Function.Injective fun k : ℕ ↦ (q : K) ^ k * (z₀ : K) := fun _ _ hjk ↦
  (injective_pow_iff_not_isOfFinOrder.mpr hq) <|
    Units.ext (mul_right_cancel₀ z₀.ne_zero hjk)

/-- **Vanishing from a single framing point.** If `q` has infinite multiplicative order and a
rational horizontal matrix `H` satisfying `H(q z) A(z) = B(z) H(z)` is regular at `z₀` and
vanishes there, with `A⁻¹` and `B` regular on the forward orbit `q^ℕ * z₀`, then `H = 0`. -/
theorem eq_zero_of_horizontal_eval_eq_zero {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : GL n (RatFunc K)} {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) B)
    (hreg : IsRegularMatrixAt (z₀ : K) H)
    (hval : H.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) = 0) : H = 0 := by
  let S : Set K := Set.range fun k : ℕ ↦ (q : K) ^ k * (z₀ : K)
  have hS : S.Infinite := Set.infinite_range_of_injective (injective_pow_mul_of_not_isOfFinOrder hq)
  ext i j
  refine TauCeti.RatFunc.eq_zero_of_infinite_regular_eval_eq_zero hS ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact isRegularMatrixAt_pow_mul_of_horizontal hH hAinv hB hreg k i j
  · rintro _ ⟨k, rfl⟩
    have h0 := congr_fun₂ (map_eval_pow_mul_eq_zero_of_horizontal hH hAinv hB hreg hval k) i j
    simpa only [Matrix.map_apply, Matrix.zero_apply] using h0

/-- **Framing uniqueness for rational horizontal maps.** If `q` has infinite multiplicative
order, two horizontal matrices `H₁, H₂` regular at `z₀` with the same value at `z₀` coincide,
provided `A⁻¹` and `B` are regular along the forward orbit `q^ℕ * z₀`. -/
theorem eq_of_horizontal_eval_eq {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : GL n (RatFunc K)} {B : Matrix m m (RatFunc K)} {H₁ H₂ : Matrix m n (RatFunc K)}
    (hH₁ : H₁.map (TauCeti.RatFunc.rescale q) * A.val = B * H₁)
    (hH₂ : H₂.map (TauCeti.RatFunc.rescale q) * A.val = B * H₂)
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) B)
    (hreg₁ : IsRegularMatrixAt (z₀ : K) H₁) (hreg₂ : IsRegularMatrixAt (z₀ : K) H₂)
    (hval : H₁.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      H₂.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : H₁ = H₂ := by
  refine sub_eq_zero.mp (eq_zero_of_horizontal_eval_eq_zero hq ?_ hAinv hB (hreg₁.sub hreg₂) ?_)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, Matrix.mul_sub, hH₁, hH₂]
  · rw [map_eval_sub_of_isRegularMatrixAt hreg₁ hreg₂, hval, sub_self]

/-- Categorical form of framing uniqueness for morphisms in
`MatrixDifferenceSystem (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom`. -/
theorem hom_eq_of_eval_eq {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A B : MatrixDifferenceSystem (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom}
    {f₁ f₂ : A ⟶ B}
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
      (A.matrix⁻¹ : GL (Fin A.size) (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) B.matrix.val)
    (hreg₁ : IsRegularMatrixAt (z₀ : K) f₁.val) (hreg₂ : IsRegularMatrixAt (z₀ : K) f₂.val)
    (hval : f₁.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      f₂.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : f₁ = f₂ :=
  hom_ext (eq_of_horizontal_eval_eq hq f₁.property f₂.property hAinv hB hreg₁ hreg₂ hval)

/-- Framing uniqueness for horizontal isomorphisms in `horizontalIsos`. -/
theorem eq_of_mem_horizontalIsos_eval_eq {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A B G₁ G₂ : GL n (RatFunc K)}
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
      (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) B.val)
    (h₁ : G₁ ∈ horizontalIsos (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B)
    (h₂ : G₂ ∈ horizontalIsos (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B)
    (hreg₁ : IsRegularMatrixAt (z₀ : K) G₁.val) (hreg₂ : IsRegularMatrixAt (z₀ : K) G₂.val)
    (hval : G₁.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      G₂.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : G₁ = G₂ :=
  Units.ext (eq_of_horizontal_eval_eq hq h₁ h₂ hAinv hB hreg₁ hreg₂ hval)

/-- Evaluation at a framing point `z₀` whose forward orbit avoids the poles of `A` and `A⁻¹` is
injective on regular horizontal automorphisms of `A`. -/
theorem injOn_eval_horizontalAut {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q) (A : GL n (RatFunc K))
    (horbit : ∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉ singularSupport A) :
    Set.InjOn (fun U : GL n (RatFunc K) ↦ U.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)))
      {U ∈ (horizontalAut (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A : Set (GL n _)) |
        IsRegularMatrixAt (z₀ : K) U.val} := by
  intro U₁ hU₁ U₂ hU₂ hval
  exact Units.ext (eq_of_horizontal_eval_eq hq hU₁.1 hU₂.1
    (fun k ↦ (notMem_singularSupport_iff.mp (horbit k)).2)
    (fun k ↦ (notMem_singularSupport_iff.mp (horbit k)).1)
    hU₁.2 hU₂.2 hval)

end FramingUniqueness

/-! ### Uniqueness of framed time transport -/

section FramedTimeTransport

variable {K : Type*} [Field K] {G τ : Type*} {r : ℕ}

/-- Two time-transport cocycles for the same rational family `A` coincide if, for every arrow
`(g, t)`, there is a framing point `z₀` whose forward orbit avoids poles of `(A t)⁻¹` and
`A (g • t)` and at which both transport matrices are regular and have the same value. -/
theorem IsTimeTransport.eq_of_eval_eq [Monoid G] [MulAction G τ] {q : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : τ → GL (Fin r) (RatFunc K)}
    {B₁ B₂ : AutomorphyFactor G τ (GL (Fin r) (RatFunc K))}
    (hB₁ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₁)
    (hB₂ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₂)
    (hframe : ∀ g t, ∃ z₀ : Kˣ,
      (∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
        ((A t)⁻¹ : GL (Fin r) (RatFunc K)).val) ∧
      (∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) (A (g • t)).val) ∧
      IsRegularMatrixAt (z₀ : K) (B₁ g t).val ∧
      IsRegularMatrixAt (z₀ : K) (B₂ g t).val ∧
      (B₁ g t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
        (B₂ g t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) :
    B₁ = B₂ := by
  ext g t
  obtain ⟨z₀, hAinv, hB, hreg₁, hreg₂, hval⟩ := hframe g t
  exact congr_fun₂ (eq_of_horizontal_eval_eq hq (hB₁.horizontal g t) (hB₂.horizontal g t)
    hAinv hB hreg₁ hreg₂ hval) _ _

/-- Given a surjective homomorphism `π : FreeGroup ι →* G`, two time-transport cocycles for `A`
coincide as soon as they agree at a framing point on each generator `π (FreeGroup.of i)`. -/
theorem IsTimeTransport.eq_of_eval_eq_generators [Group G] [MulAction G τ] {ι : Type*} {q : Kˣ}
    (hq : ¬ IsOfFinOrder q)
    (π : FreeGroup ι →* G) (hπ : Function.Surjective π)
    {A : τ → GL (Fin r) (RatFunc K)}
    {B₁ B₂ : AutomorphyFactor G τ (GL (Fin r) (RatFunc K))}
    (hB₁ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₁)
    (hB₂ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₂)
    (hframe : ∀ i t, ∃ z₀ : Kˣ,
      (∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
        ((A t)⁻¹ : GL (Fin r) (RatFunc K)).val) ∧
      (∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
        (A (π (FreeGroup.of i) • t)).val) ∧
      IsRegularMatrixAt (z₀ : K) (B₁ (π (FreeGroup.of i)) t).val ∧
      IsRegularMatrixAt (z₀ : K) (B₂ (π (FreeGroup.of i)) t).val ∧
      (B₁ (π (FreeGroup.of i)) t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
        (B₂ (π (FreeGroup.of i)) t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) :
    B₁ = B₂ := by
  refine AutomorphyFactor.ext_of_surjective π hπ
    (B := fun i t ↦ B₂ (π (FreeGroup.of i)) t) (fun i t ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨z₀, hAinv, hB, hreg₁, hreg₂, hval⟩ := hframe i t
  exact Units.ext (eq_of_horizontal_eval_eq hq
    (hB₁.horizontal (π (FreeGroup.of i)) t) (hB₂.horizontal (π (FreeGroup.of i)) t)
    hAinv hB hreg₁ hreg₂ hval)

end FramedTimeTransport

end TauCeti.MatrixDifferenceSystem
