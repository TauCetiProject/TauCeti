/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Group.Subgroup.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.Data.Matrix.Mul

/-!
# Normalized changes of fusion basis

For fixed fusion rules, a normalized gauge consists of invertible matrices on every fusion
space, with identity matrices on the two unit fusion spaces. The changes of the composite left
and right bases are block diagonal Kronecker products. Their multiplication laws give the
composition law for the change of coordinates `F' = G_L * F * G_R⁻¹`.

Normalized gauges act on `PreFSymbols` and `FSymbols`, preserving inverse matrices and the
triangle and pentagon equations. The identity gauge acts trivially, and multiplication of
gauges composes these changes of fusion basis.

The corresponding action on fusion bases of a monoidal category, and the compatibility of the
extraction of F-symbols with it, are in `TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Extraction`.

## References

A. Kitaev, *Anyons in an exactly solved model and beyond*, Annals of Physics 321 (2006),
Appendix E, §E.6.1, equations (239)–(242), pp. 90–91. The normalized change of fusion basis is
used here over a commutative semiring, without a unitarity assumption.
-/

public section

open scoped Kronecker

namespace TauCeti.FusionRules

universe u v

variable {ι : Type u}

/-- The subgroup of fusion-space basis changes normalized on both unit edges. -/
def gaugeGroup (N : FusionRules ι) (R : Type v) [Semiring R] :
    Subgroup (∀ a b c, (Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)ˣ) where
  carrier := {g | ∀ a, g N.unit a a = 1 ∧ g a N.unit a = 1}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh a
    constructor
    · simp only [Pi.mul_apply, (hg a).1, (hh a).1, mul_one]
    · simp only [Pi.mul_apply, (hg a).2, (hh a).2, mul_one]
  inv_mem' := by
    intro g hg a
    constructor
    · simp only [Pi.inv_apply, (hg a).1, inv_one]
    · simp only [Pi.inv_apply, (hg a).2, inv_one]

/-- Membership in the gauge group means normalization on both unit fusion spaces. -/
@[simp]
theorem mem_gaugeGroup {N : FusionRules ι} {R : Type v} [Semiring R]
    (g : ∀ a b c, (Matrix (Fin (N.N a b c)) (Fin (N.N a b c)) R)ˣ) :
    g ∈ N.gaugeGroup R ↔ ∀ a, g N.unit a a = 1 ∧ g a N.unit a = 1 := Iff.rfl

namespace gaugeGroup

section Semiring

variable {R : Type v} [Semiring R]
variable {N : FusionRules ι} (g h : N.gaugeGroup R)

@[simp]
theorem unit_left (a : ι) : g.val N.unit a a = 1 := (g.property a).1

@[simp]
theorem unit_right (a : ι) : g.val a N.unit a = 1 := (g.property a).2

end Semiring

variable [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
variable {N : FusionRules ι} (g h : N.gaugeGroup R)

/-- Change of the left composite fusion basis, with one Kronecker block per internal label. -/
def left (a b c d : ι) : (Matrix (N.Left a b c d) (N.Left a b c d) R)ˣ :=
  TauCeti.blockDiagonal'GL R _ fun e ↦
    Matrix.GeneralLinearGroup.kronecker (g.val a b e) (g.val e c d)

/-- Change of the right composite fusion basis, with one Kronecker block per internal label. -/
def right (a b c d : ι) : (Matrix (N.Right a b c d) (N.Right a b c d) R)ˣ :=
  TauCeti.blockDiagonal'GL R _ fun f ↦
    Matrix.GeneralLinearGroup.kronecker (g.val b c f) (g.val a f d)

/-- The matrix of the left composite basis change. -/
@[simp]
theorem left_val (a b c d : ι) :
    (left g a b c d).val = Matrix.blockDiagonal' fun e ↦
      (g.val a b e).val ⊗ₖ (g.val e c d).val := by
  rw [left, TauCeti.coe_blockDiagonal'GL]
  rfl

/-- The matrix of the right composite basis change. -/
@[simp]
theorem right_val (a b c d : ι) :
    (right g a b c d).val = Matrix.blockDiagonal' fun f ↦
      (g.val b c f).val ⊗ₖ (g.val a f d).val := by
  rw [right, TauCeti.coe_blockDiagonal'GL]
  rfl

/-- The inverse left composite basis change is assembled from the inverse fusion blocks. -/
@[simp high]
theorem left_inv_val (a b c d : ι) :
    ((left g a b c d)⁻¹).val = Matrix.blockDiagonal' fun e ↦
      (g.val a b e).inv ⊗ₖ (g.val e c d).inv := by
  rw [left, TauCeti.coe_blockDiagonal'GL_inv]
  rfl

/-- The inverse right composite basis change is assembled from the inverse fusion blocks. -/
@[simp high]
theorem right_inv_val (a b c d : ι) :
    ((right g a b c d)⁻¹).val = Matrix.blockDiagonal' fun f ↦
      (g.val b c f).inv ⊗ₖ (g.val a f d).inv := by
  rw [right, TauCeti.coe_blockDiagonal'GL_inv]
  rfl

@[simp]
theorem left_one (a b c d : ι) : left (1 : N.gaugeGroup R) a b c d = 1 := by
  apply Units.ext
  simp only [left_val, Subgroup.coe_one, Pi.one_apply, Units.val_one,
    Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal'_one

@[simp]
theorem right_one (a b c d : ι) : right (1 : N.gaugeGroup R) a b c d = 1 := by
  apply Units.ext
  simp only [right_val, Subgroup.coe_one, Pi.one_apply, Units.val_one,
    Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal'_one

@[simp]
theorem left_mul (a b c d : ι) : left (g * h) a b c d = left g a b c d * left h a b c d := by
  apply Units.ext
  simp only [left_val, Subgroup.coe_mul, Pi.mul_apply, Units.val_mul,
    Matrix.mul_kronecker_mul]
  exact Matrix.blockDiagonal'_mul _ _

@[simp]
theorem right_mul (a b c d : ι) : right (g * h) a b c d = right g a b c d * right h a b c d := by
  apply Units.ext
  simp only [right_val, Subgroup.coe_mul, Pi.mul_apply, Units.val_mul,
    Matrix.mul_kronecker_mul]
  exact Matrix.blockDiagonal'_mul _ _

/-- The coordinate matrix after changing both composite fusion bases. -/
def change (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R)
    (a b c d : ι) : Matrix (N.Left a b c d) (N.Right a b c d) R :=
  (left g a b c d).val * F a b c d * ((right g a b c d)⁻¹).val

/-- The changed coordinate matrix is `G_L * F * G_R⁻¹`. -/
theorem change_def (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R)
    (a b c d : ι) :
    change g F a b c d = (left g a b c d).val * F a b c d * ((right g a b c d)⁻¹).val := (rfl)

/-- The identity gauge preserves every family of fusion-coordinate matrices. -/
@[simp]
theorem change_one (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R) :
    change (1 : N.gaugeGroup R) F = F := by
  funext a b c d
  simp [change]

/-- Successive changes of fusion coordinates multiply the normalized gauges in order. -/
theorem change_mul (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R) :
    change (g * h) F = change g (change h F) := by
  funext a b c d
  simp only [change, left_mul, right_mul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- The changed fusion matrix in the original fusion-space coordinates. -/
theorem change_apply
    (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R)
    (a b c d e f : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    change g F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ =
      ∑ k' : Fin (N.N b c f), ∑ l' : Fin (N.N a f d),
        ∑ i' : Fin (N.N a b e), ∑ j' : Fin (N.N e c d),
          (g.val a b e).val i i' * (g.val e c d).val j j' *
            F a b c d ⟨e, i', j'⟩ ⟨f, k', l'⟩ *
              (g.val b c f).inv k' k * (g.val a f d).inv l' l := by
  rw [change, Matrix.mul_apply]
  simp only [Fintype.sum_sigma]
  -- The right basis matrix is zero outside the fixed internal label f.
  rw [Fintype.sum_eq_single f]
  · simp only [right_inv_val, Matrix.blockDiagonal'_apply_eq,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_sigma]
    -- The left basis matrix similarly selects the fixed internal label e.
    rw [Fintype.sum_eq_single e]
    · simp only [left_val, Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
    · intro e' he'
      exact Finset.sum_eq_zero fun _ _ => by
        rw [left_val, Matrix.blockDiagonal'_apply_ne _ _ _ he'.symm, zero_mul]
  · intro f' hf'
    exact Finset.sum_eq_zero fun _ _ => by
      rw [right_inv_val, Matrix.blockDiagonal'_apply_ne _ _ _ hf', mul_zero]

/-- Normalized changes of fusion basis preserve the middle-unit triangle. -/
theorem change_triangle (P : PreFSymbols R N) (a c d : ι)
    (j l : Fin (N.N a c d)) :
    change g P.F a N.unit c d ⟨a, N.unitRight a, j⟩ ⟨c, N.unitLeft c, l⟩ =
      if j = l then 1 else 0 := by
  rw [change_apply]
  have ha : (default : Fin (N.N a N.unit a)) = N.unitRight a := Subsingleton.elim _ _
  have hc : (default : Fin (N.N N.unit c c)) = N.unitLeft c := Subsingleton.elim _ _
  simp [ha, hc, P.triangle, ← Matrix.mul_apply, Matrix.one_apply]

/-- The inverse fusion matrix changes by the opposite pair of composite basis changes. -/
theorem change_mul_inverse (P : PreFSymbols R N) (a b c d : ι) :
    change g P.F a b c d *
      ((right g a b c d).val * P.Finv a b c d * ((left g a b c d)⁻¹).val) = 1 := by
  rw [change_def]
  exact Matrix.mul_mul_mul_mul_mul_eq_one (Units.mul_inv _) (Units.inv_mul _) (P.F_mul_Finv a b c d)

/-- The changed inverse fusion matrix is also a left inverse of the changed forward matrix. -/
theorem inverse_mul_change (P : PreFSymbols R N) (a b c d : ι) :
    ((right g a b c d).val * P.Finv a b c d * ((left g a b c d)⁻¹).val) *
      change g P.F a b c d = 1 := by
  rw [change_def]
  exact Matrix.mul_mul_mul_mul_mul_eq_one (Units.mul_inv _) (Units.inv_mul _) (P.Finv_mul_F a b c d)

/-- Change the fusion bases of invertible F-matrices satisfying the middle-unit triangle. -/
def changePreFSymbols (P : PreFSymbols R N) : PreFSymbols R N where
  F := change g P.F
  Finv a b c d := (right g a b c d).val * P.Finv a b c d * ((left g a b c d)⁻¹).val
  F_mul_Finv := change_mul_inverse g P
  Finv_mul_F := inverse_mul_change g P
  triangle := change_triangle g P

/-- The forward fusion matrices of the changed invertible fusion data. -/
@[simp]
theorem changePreFSymbols_F (P : PreFSymbols R N) :
    (changePreFSymbols g P).F = change g P.F := by rw [changePreFSymbols]

/-- The inverse fusion matrices of the changed invertible fusion data. -/
@[simp]
theorem changePreFSymbols_Finv (P : PreFSymbols R N) (a b c d : ι) :
    (changePreFSymbols g P).Finv a b c d =
      (right g a b c d).val * P.Finv a b c d * ((left g a b c d)⁻¹).val := by
  rw [changePreFSymbols]

/-- Gauge scalar multiplication changes the invertible fusion data. -/
instance instSMulPreFSymbols : SMul (N.gaugeGroup R) (PreFSymbols R N) where
  smul := changePreFSymbols

/-- Gauge scalar multiplication is the change of the invertible fusion data. -/
theorem smul_eq_changePreFSymbols (P : PreFSymbols R N) :
    g • P = changePreFSymbols g P := rfl

/-- Normalized gauges act on invertible fusion data with its triangle equation. -/
instance instMulActionPreFSymbols : MulAction (N.gaugeGroup R) (PreFSymbols R N) where
  toSMul := instSMulPreFSymbols
  one_smul P := by
    rw [smul_eq_changePreFSymbols]
    apply PreFSymbols.ext
    rw [changePreFSymbols_F, change_one]
  mul_smul g h P := by
    rw [smul_eq_changePreFSymbols, smul_eq_changePreFSymbols, smul_eq_changePreFSymbols]
    apply PreFSymbols.ext
    rw [changePreFSymbols_F, changePreFSymbols_F, changePreFSymbols_F, change_mul]

/-- Gauge scalar multiplication changes the forward matrices by the public basis change. -/
@[simp]
theorem smul_preFSymbols_F (P : PreFSymbols R N) :
    (g • P).F = change g P.F := by
  rw [smul_eq_changePreFSymbols, changePreFSymbols_F]

/-- Gauge scalar multiplication changes inverse matrices by the inverse basis change. -/
@[simp]
theorem smul_preFSymbols_Finv (P : PreFSymbols R N) (a b c d : ι) :
    (g • P).Finv a b c d =
      (right g a b c d).val * P.Finv a b c d * ((left g a b c d)⁻¹).val := by
  rw [smul_eq_changePreFSymbols, changePreFSymbols_Finv]

/-- The gauge change of the F-matrices without inverses of the gauge: `F' * G_R = G_L * F`. -/
theorem smul_preFSymbols_F_mul_right (P : PreFSymbols R N) (a b c d : ι) :
    (g • P).F a b c d * (right g a b c d).val = (left g a b c d).val * P.F a b c d := by
  rw [smul_preFSymbols_F, change_def, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- The gauge change of the inverse F-matrices without inverses of the gauge:
`F'⁻¹ * G_L = G_R * F⁻¹`. -/
theorem smul_preFSymbols_Finv_mul_left (P : PreFSymbols R N) (a b c d : ι) :
    (g • P).Finv a b c d * (left g a b c d).val = (right g a b c d).val * P.Finv a b c d := by
  rw [smul_preFSymbols_Finv, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- The changed inverse fusion matrix in the original fusion-space coordinates. -/
theorem smul_preFSymbols_Finv_apply (P : PreFSymbols R N) (a b c d e f : ι)
    (i : Fin (N.N a b e)) (j : Fin (N.N e c d)) (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    (g • P).Finv a b c d ⟨f, k, l⟩ ⟨e, i, j⟩ =
      ∑ i' : Fin (N.N a b e), ∑ j' : Fin (N.N e c d),
        ∑ k' : Fin (N.N b c f), ∑ l' : Fin (N.N a f d),
          (g.val b c f).val k k' * (g.val a f d).val l l' *
            P.Finv a b c d ⟨f, k', l'⟩ ⟨e, i', j'⟩ *
              (g.val a b e).inv i' i * (g.val e c d).inv j' j := by
  rw [smul_preFSymbols_Finv, Matrix.mul_apply]
  simp only [Fintype.sum_sigma]
  -- The left basis matrix is zero outside the fixed internal label `e`.
  rw [Fintype.sum_eq_single e]
  · simp only [left_inv_val, Matrix.blockDiagonal'_apply_eq,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_sigma]
    -- The right basis matrix similarly selects the fixed internal label `f`.
    rw [Fintype.sum_eq_single f]
    · simp only [right_val, Matrix.blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
    · intro f' hf'
      exact Finset.sum_eq_zero fun _ _ => by
        rw [right_val, Matrix.blockDiagonal'_apply_ne _ _ _ hf'.symm, zero_mul]
  · intro e' he'
    exact Finset.sum_eq_zero fun _ _ => by
      rw [left_inv_val, Matrix.blockDiagonal'_apply_ne _ _ _ he', mul_zero]

private theorem change_pentagon_left
    (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R)
    (A B C D E p q r s : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r))
    (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    (∑ l : Fin (N.N p r E),
      change g F p C D E ⟨q, i₂, i₃⟩ ⟨r, k, l⟩ *
        change g F A B r E ⟨p, i₁, l⟩ ⟨s, m, n⟩) =
      ∑ i₁' : Fin (N.N A B p), ∑ i₂' : Fin (N.N p C q),
        ∑ i₃' : Fin (N.N q D E), ∑ k' : Fin (N.N C D r),
          ∑ m' : Fin (N.N B r s), ∑ n' : Fin (N.N A s E),
            ((g.val A B p).val i₁ i₁' * (g.val p C q).val i₂ i₂' *
              (g.val q D E).val i₃ i₃') *
              (∑ l' : Fin (N.N p r E),
                F p C D E ⟨q, i₂', i₃'⟩ ⟨r, k', l'⟩ *
                  F A B r E ⟨p, i₁', l'⟩ ⟨s, m', n'⟩) *
              ((g.val C D r).inv k' k * (g.val B r s).inv m' m *
                (g.val A s E).inv n' n) := by
  let α (i₂' : Fin (N.N p C q)) (i₃' : Fin (N.N q D E))
      (k' : Fin (N.N C D r)) (l' : Fin (N.N p r E)) :=
    (g.val p C q).val i₂ i₂' * (g.val q D E).val i₃ i₃' *
      F p C D E ⟨q, i₂', i₃'⟩ ⟨r, k', l'⟩ * (g.val C D r).inv k' k
  let β (i₁' : Fin (N.N A B p)) (m' : Fin (N.N B r s))
      (n' : Fin (N.N A s E)) (l' : Fin (N.N p r E)) :=
    (g.val A B p).val i₁ i₁' * F A B r E ⟨p, i₁', l'⟩ ⟨s, m', n'⟩ *
      (g.val B r s).inv m' m * (g.val A s E).inv n' n
  -- Re-index into a dot product, cancel the shared gauge, then expand the remaining sums.
  calc
    -- Re-index the expanded changes to pair the inverse and forward p r E gauges.
    _ = ∑ i₁', ∑ i₂', ∑ i₃', ∑ k', ∑ m', ∑ n', ∑ l,
        (∑ l', α i₂' i₃' k' l' * (g.val p r E).inv l' l) *
          (∑ l', (g.val p r E).val l l' * β i₁' m' n' l') := by
      let e : (Fin (N.N p r E) ×
          (Fin (N.N B r s) × Fin (N.N A s E) × Fin (N.N A B p) ×
            Fin (N.N p r E)) × Fin (N.N C D r) × Fin (N.N p r E) ×
          Fin (N.N p C q) × Fin (N.N q D E)) ≃
          (Fin (N.N A B p) × Fin (N.N p C q) × Fin (N.N q D E) ×
          Fin (N.N C D r) × Fin (N.N B r s) × Fin (N.N A s E) ×
          Fin (N.N p r E) × Fin (N.N p r E) × Fin (N.N p r E)) := {
        toFun := fun ⟨l, ⟨m', n', i₁', l''⟩, k', l', i₂', i₃'⟩ =>
          ⟨i₁', i₂', i₃', k', m', n', l, l'', l'⟩
        invFun := fun ⟨i₁', i₂', i₃', k', m', n', l, l', l''⟩ =>
          ⟨l, ⟨m', n', i₁', l'⟩, k', l'', i₂', i₃'⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      simp only [change_apply, Finset.sum_mul, Finset.mul_sum,
        ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv e
      rintro ⟨l, ⟨m', n', i₁', l''⟩, k', l', i₂', i₃'⟩
      dsimp [e, α, β]
      ac_rfl
    -- Cancel the p r E gauge in the row/column dot product.
    _ = ∑ i₁', ∑ i₂', ∑ i₃', ∑ k', ∑ m', ∑ n', ∑ l',
        α i₂' i₃' k' l' * β i₁' m' n' l' := by
      refine Finset.sum_congr rfl fun i₁' _ => ?_
      refine Finset.sum_congr rfl fun i₂' _ => ?_
      refine Finset.sum_congr rfl fun i₃' _ => ?_
      refine Finset.sum_congr rfl fun k' _ => ?_
      refine Finset.sum_congr rfl fun m' _ => ?_
      refine Finset.sum_congr rfl fun n' _ => ?_
      -- These finite sums are the dot product of a row and column after inverse basis changes.
      change dotProduct (Matrix.vecMul (α i₂' i₃' k') (g.val p r E).inv)
        (Matrix.mulVec (g.val p r E).val (β i₁' m' n')) =
        dotProduct (α i₂' i₃' k') (β i₁' m' n')
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, (g.val p r E).inv_val,
        Matrix.vecMul_one]
    -- Expand α and β, factoring the surviving outer gauges around the original channel sum.
    _ = _ := by
      refine Finset.sum_congr rfl fun i₁' _ => ?_
      refine Finset.sum_congr rfl fun i₂' _ => ?_
      refine Finset.sum_congr rfl fun i₃' _ => ?_
      refine Finset.sum_congr rfl fun k' _ => ?_
      refine Finset.sum_congr rfl fun m' _ => ?_
      refine Finset.sum_congr rfl fun n' _ => ?_
      simp only [α, β, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      ac_rfl

private theorem change_apply_left_factor
    (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R)
    (a b c d e f : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    change g F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ =
      ∑ i', ∑ j', ((g.val a b e).val i i' * (g.val e c d).val j j') *
        ((g.val b c f).inv.transpose *
          Matrix.of (fun k' l' => F a b c d ⟨e, i', j'⟩ ⟨f, k', l'⟩) *
          (g.val a f d).inv) k l := by
  simp only [change_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum, Matrix.of_apply]
  conv_lhs => enter [2, k']; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, i', 2, k']; rw [Finset.sum_comm]
  conv_lhs => enter [2, i']; rw [Finset.sum_comm]
  conv_lhs => enter [2, i', 2, j']; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun k' _ => ?_
  ac_rfl

private theorem change_apply_mixed_factor
    (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R)
    (a b c d e f : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    change g F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ =
      ∑ j', ∑ l', (g.val e c d).val j j' *
        ((g.val a b e).val *
          Matrix.of (fun i' k' => F a b c d ⟨e, i', j'⟩ ⟨f, k', l'⟩) *
          (g.val b c f).inv) i k * (g.val a f d).inv l' l := by
  simp only [change_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, Matrix.of_apply]
  conv_lhs => enter [2, k', 2, l']; rw [Finset.sum_comm]
  conv_lhs => enter [2, k']; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, j']; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l' _ =>
    Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun i' _ => ?_
  ac_rfl

private theorem change_apply_right_factor
    (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R)
    (a b c d e f : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    change g F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ =
      ∑ k', ∑ l',
        ((g.val a b e).val *
          Matrix.of (fun i' j' => F a b c d ⟨e, i', j'⟩ ⟨f, k', l'⟩) *
          (g.val e c d).val.transpose) i j *
          ((g.val b c f).inv k' k * (g.val a f d).inv l' l) := by
  simp only [change_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Matrix.of_apply]
  conv_lhs => enter [2, k', 2, l']; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ =>
    Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
  ac_rfl

private theorem change_pentagon_right_channel
    (F : ∀ a b c d, Matrix (N.Left a b c d) (N.Right a b c d) R)
    (A B C D E p q r s t : ι) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ : Fin (N.N q D E)) (k : Fin (N.N C D r))
    (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    (∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q), ∑ z : Fin (N.N t D s),
      change g F A B C q ⟨p, i₁, i₂⟩ ⟨t, x, y⟩ *
        change g F A t D E ⟨q, y, i₃⟩ ⟨s, z, n⟩ *
          change g F B C D s ⟨t, x, z⟩ ⟨r, k, m⟩) =
      ∑ i₁' : Fin (N.N A B p), ∑ i₂' : Fin (N.N p C q),
        ∑ i₃' : Fin (N.N q D E), ∑ k' : Fin (N.N C D r),
          ∑ m' : Fin (N.N B r s), ∑ n' : Fin (N.N A s E),
            ((g.val A B p).val i₁ i₁' * (g.val p C q).val i₂ i₂' *
              (g.val q D E).val i₃ i₃') *
              (∑ x : Fin (N.N B C t), ∑ y : Fin (N.N A t q),
                ∑ z : Fin (N.N t D s),
                  F A B C q ⟨p, i₁', i₂'⟩ ⟨t, x, y⟩ *
                    F A t D E ⟨q, y, i₃'⟩ ⟨s, z, n'⟩ *
                      F B C D s ⟨t, x, z⟩ ⟨r, k', m'⟩) *
              ((g.val C D r).inv k' k * (g.val B r s).inv m' m *
                (g.val A s E).inv n' n) := by
  let M₁ (i₁' : Fin (N.N A B p)) (i₂' : Fin (N.N p C q)) :=
    Matrix.of fun x y => F A B C q ⟨p, i₁', i₂'⟩ ⟨t, x, y⟩
  let M₂ (i₃' : Fin (N.N q D E)) (n' : Fin (N.N A s E)) :=
    Matrix.of fun y z => F A t D E ⟨q, y, i₃'⟩ ⟨s, z, n'⟩
  let M₃ (k' : Fin (N.N C D r)) (m' : Fin (N.N B r s)) :=
    Matrix.of fun x z => F B C D s ⟨t, x, z⟩ ⟨r, k', m'⟩
  let U := g.val B C t
  let V := g.val A t q
  let W := g.val t D s
  have htrace (i₁' : Fin (N.N A B p)) (i₂' : Fin (N.N p C q))
      (i₃' : Fin (N.N q D E)) (k' : Fin (N.N C D r))
      (m' : Fin (N.N B r s)) (n' : Fin (N.N A s E)) :
      Matrix.trace ((U.inv.transpose * M₁ i₁' i₂' * V.inv) *
        (V.val * M₂ i₃' n' * W.inv) *
        (U.val * M₃ k' m' * W.val.transpose).transpose) =
      ∑ x, ∑ z, ∑ y,
        (U.inv.transpose * M₁ i₁' i₂' * V.inv) x y *
          (V.val * M₂ i₃' n' * W.inv) y z *
            (U.val * M₃ k' m' * W.val.transpose) x z := by
    rw [← Matrix.trace_transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_transpose_mul_eq_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  -- Re-index into a trace, cancel the internal gauges, then expand the original channel sum.
  calc
    -- Re-index the three changed factors into the trace contraction supplied by htrace.
    _ = ∑ i₁', ∑ i₂', ∑ i₃', ∑ k', ∑ m', ∑ n',
        ((g.val A B p).val i₁ i₁' * (g.val p C q).val i₂ i₂' *
          (g.val q D E).val i₃ i₃') *
          Matrix.trace ((U.inv.transpose * M₁ i₁' i₂' * V.inv) *
            (V.val * M₂ i₃' n' * W.inv) *
              (U.val * M₃ k' m' * W.val.transpose).transpose) *
          ((g.val C D r).inv k' k * (g.val B r s).inv m' m *
            (g.val A s E).inv n' n) := by
      let perm : (Fin (N.N B C t) × Fin (N.N A t q) × Fin (N.N t D s) ×
          (Fin (N.N C D r) × Fin (N.N B r s)) ×
          (Fin (N.N q D E) × Fin (N.N A s E)) ×
          Fin (N.N A B p) × Fin (N.N p C q)) ≃
          (Fin (N.N A B p) × Fin (N.N p C q) × Fin (N.N q D E) ×
          Fin (N.N C D r) × Fin (N.N B r s) × Fin (N.N A s E) ×
          Fin (N.N B C t) × Fin (N.N t D s) × Fin (N.N A t q)) := {
        toFun := fun ⟨x, y, z, ⟨k', m'⟩, ⟨i₃', n'⟩, i₁', i₂'⟩ =>
          ⟨i₁', i₂', i₃', k', m', n', x, z, y⟩
        invFun := fun ⟨i₁', i₂', i₃', k', m', n', x, z, y⟩ =>
          ⟨x, y, z, ⟨k', m'⟩, ⟨i₃', n'⟩, i₁', i₂'⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      simp only [htrace]
      dsimp only [M₁, M₂, M₃, U, V, W]
      simp only [change_apply_left_factor g F A B C q p t,
        change_apply_mixed_factor g F A t D E q s,
        change_apply_right_factor g F B C D s t r,
        Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv perm
      rintro ⟨x, y, z, ⟨k', m'⟩, ⟨i₃', n'⟩, i₁', i₂'⟩
      dsimp only [perm]
      ac_rfl
    -- Cancel V and W, then remove the remaining U conjugation by invariance of trace.
    _ = ∑ i₁', ∑ i₂', ∑ i₃', ∑ k', ∑ m', ∑ n',
        ((g.val A B p).val i₁ i₁' * (g.val p C q).val i₂ i₂' *
          (g.val q D E).val i₃ i₃') *
          Matrix.trace (M₁ i₁' i₂' * M₂ i₃' n' * (M₃ k' m').transpose) *
          ((g.val C D r).inv k' k * (g.val B r s).inv m' m *
            (g.val A s E).inv n' n) := by
      refine Finset.sum_congr rfl fun i₁' _ => Finset.sum_congr rfl fun i₂' _ =>
        Finset.sum_congr rfl fun i₃' _ => Finset.sum_congr rfl fun k' _ =>
          Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun n' _ => ?_
      congr 2
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.inv V.val, V.inv_val, Matrix.one_mul,
        ← Matrix.mul_assoc W.inv W.val, W.inv_val, Matrix.one_mul]
      -- Explicit transpose fields make the unit used by trace conjugacy definitionally visible.
      -- Transpose reverses products, so its two inverse certificates use the opposite laws of U.
      let UT : (Matrix (Fin (N.N B C t)) (Fin (N.N B C t)) R)ˣ :=
        { val := U.val.transpose
          inv := U.inv.transpose
          val_inv := by rw [← Matrix.transpose_mul, U.inv_val, Matrix.transpose_one]
          inv_val := by rw [← Matrix.transpose_mul, U.val_inv, Matrix.transpose_one] }
      have h := Matrix.trace_units_conj' UT
        (M₁ i₁' i₂' * M₂ i₃' n' * (M₃ k' m').transpose)
      -- This local unit records the transpose and transpose inverse used by native conjugacy.
      change Matrix.trace (U.inv.transpose *
        (M₁ i₁' i₂' * M₂ i₃' n' * (M₃ k' m').transpose) * U.val.transpose) = _ at h
      simpa only [Matrix.mul_assoc] using h
    -- Expand the unchanged trace into finite matrix-entry sums and restore the channel order.
    _ = _ := by
      refine Finset.sum_congr rfl fun i₁' _ => Finset.sum_congr rfl fun i₂' _ =>
        Finset.sum_congr rfl fun i₃' _ => Finset.sum_congr rfl fun k' _ =>
          Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun n' _ => ?_
      congr 2
      rw [← Matrix.trace_transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_transpose_mul_eq_sum]
      simp only [Matrix.mul_apply, Finset.sum_mul, M₁, M₂, M₃, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A normalized change of fusion basis preserves each pentagon equation. -/
theorem pentagonAt_changePreFSymbols (P : PreFSymbols R N) (A B C D E : ι)
    (hP : P.PentagonAt A B C D E) :
    (changePreFSymbols g P).PentagonAt A B C D E := by
  rw [PreFSymbols.pentagonAt_iff] at hP ⊢
  simp only [changePreFSymbols_F]
  intro p q r s i₁ i₂ i₃ k m n
  rw [change_pentagon_left]
  simp_rw [change_pentagon_right_channel, hP]
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i₁', 2, i₂', 2, i₃', 2, k', 2, m']; rw [Finset.sum_comm]
  conv_lhs => enter [2, i₁', 2, i₂', 2, i₃', 2, k']; rw [Finset.sum_comm]
  conv_lhs => enter [2, i₁', 2, i₂', 2, i₃']; rw [Finset.sum_comm]
  conv_lhs => enter [2, i₁', 2, i₂']; rw [Finset.sum_comm]
  conv_lhs => enter [2, i₁']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Change fusion basis while preserving inverses, triangle and pentagon coherence. -/
def changeFSymbols (P : FSymbols R N) : FSymbols R N where
  toPreFSymbols := changePreFSymbols g P.toPreFSymbols
  pentagon A B C D E := pentagonAt_changePreFSymbols g P.toPreFSymbols A B C D E
    (P.pentagon A B C D E)

/-- The underlying invertible fusion data of the changed coherent F-symbols. -/
@[simp]
theorem changeFSymbols_toPreFSymbols (P : FSymbols R N) :
    (changeFSymbols g P).toPreFSymbols = changePreFSymbols g P.toPreFSymbols := by
  rw [changeFSymbols]

/-- The forward fusion matrices of the changed coherent F-symbols. -/
theorem changeFSymbols_F (P : FSymbols R N) :
    (changeFSymbols g P).F = change g P.F := by
  rw [changeFSymbols, changePreFSymbols_F]

/-- Gauge scalar multiplication changes the coherent fusion data. -/
instance instSMulFSymbols : SMul (N.gaugeGroup R) (FSymbols R N) where
  smul := changeFSymbols

/-- Gauge scalar multiplication is the coherent change of fusion basis. -/
theorem smul_eq_changeFSymbols (P : FSymbols R N) :
    g • P = changeFSymbols g P := rfl

/-- Normalized gauges act on F-symbols with their full triangle and pentagon equations. -/
instance instMulActionFSymbols : MulAction (N.gaugeGroup R) (FSymbols R N) where
  toSMul := instSMulFSymbols
  one_smul P := by
    rw [smul_eq_changeFSymbols]
    apply FSymbols.ext
    rw [changeFSymbols_F, change_one]
  mul_smul g h P := by
    rw [smul_eq_changeFSymbols, smul_eq_changeFSymbols, smul_eq_changeFSymbols]
    apply FSymbols.ext
    rw [changeFSymbols_F, changeFSymbols_F, changeFSymbols_F, change_mul]

/-- The coherent gauge action agrees with the action on its underlying invertible data. -/
@[simp]
theorem smul_fSymbols_toPreFSymbols (P : FSymbols R N) :
    (g • P).toPreFSymbols = g • P.toPreFSymbols := by
  rw [smul_eq_changeFSymbols, changeFSymbols_toPreFSymbols, smul_eq_changePreFSymbols]

/-- Gauge scalar multiplication changes coherent forward matrices by the basis change. -/
theorem smul_fSymbols_F (P : FSymbols R N) :
    (g • P).F = change g P.F := by
  rw [smul_eq_changeFSymbols, changeFSymbols_F]

end gaugeGroup

end TauCeti.FusionRules
