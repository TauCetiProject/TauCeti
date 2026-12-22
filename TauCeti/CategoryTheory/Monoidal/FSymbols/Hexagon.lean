/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Data.Matrix.Block

/-!
# The hexagon equations as matrix identities

Let `X` be pre-R-symbols for F-symbols `P`. At fixed outer indices `a b c` and total `d`, the
entries of the R-matrices assemble into four block diagonal matrices between the index types of the
F-matrices, one for each way a braiding occurs in a hexagon:

* `TauCeti.PreRSymbols.braidWhiskerRight`, for `β_{a,b} ▷ c`;
* `TauCeti.PreRSymbols.braidWhiskerLeft`, for `a ◁ β_{b,c}`;
* `TauCeti.PreRSymbols.braidTensorRight`, for `β_{a, b ⊗ c}`;
* `TauCeti.PreRSymbols.braidTensorLeft`, for `β_{a ⊗ b, c}`.

In these terms the two hexagons are identities between products of three matrices
(`TauCeti.PreRSymbols.hexagonForwardAt_iff_mul` and
`TauCeti.PreRSymbols.hexagonReverseAt_iff_mul`). This is the form in which changes of basis and the
braiding of the model category are compared with the hexagons.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, eq. (207) and Fig. 20.
-/

public section

open Matrix

open scoped Kronecker

namespace TauCeti.PreRSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [CommSemiring K]
  {N : FusionRules ι} {P : FSymbols K N} (X : PreRSymbols P)

/-- The matrix of `β_{a,b} ▷ c` between the left fusion bases of total `d`: it is `R^{ab}_e` on the
first fusion channel and the identity on the second, for each internal label `e`. -/
def braidWhiskerRight (a b c d : ι) : Matrix (N.Left a b c d) (N.Left b a c d) K :=
  blockDiagonal' fun e ↦ X.R a b e ⊗ₖ (1 : Matrix (Fin (N.N e c d)) (Fin (N.N e c d)) K)

/-- The matrix of `a ◁ β_{b,c}` between the right fusion bases of total `d`: it is `R^{bc}_f` on the
first fusion channel and the identity on the second, for each internal label `f`. -/
def braidWhiskerLeft (a b c d : ι) : Matrix (N.Right a b c d) (N.Right a c b d) K :=
  blockDiagonal' fun f ↦ X.R b c f ⊗ₖ (1 : Matrix (Fin (N.N a f d)) (Fin (N.N a f d)) K)

/-- The matrix of `β_{a, b ⊗ c}` from the right fusion basis of `a ⊗ (b ⊗ c)` to the left fusion
basis of `(b ⊗ c) ⊗ a`, of total `d`: it is `R^{af}_d` on the second fusion channel and the identity
on the first, for each internal label `f`. -/
def braidTensorRight (a b c d : ι) : Matrix (N.Right a b c d) (N.Left b c a d) K :=
  blockDiagonal' fun f ↦ (1 : Matrix (Fin (N.N b c f)) (Fin (N.N b c f)) K) ⊗ₖ X.R a f d

/-- The matrix of `β_{a ⊗ b, c}` from the left fusion basis of `(a ⊗ b) ⊗ c` to the right fusion
basis of `c ⊗ (a ⊗ b)`, of total `d`: it is `R^{ec}_d` on the second fusion channel and the identity
on the first, for each internal label `e`. -/
def braidTensorLeft (a b c d : ι) : Matrix (N.Left a b c d) (N.Right c a b d) K :=
  blockDiagonal' fun e ↦ (1 : Matrix (Fin (N.N a b e)) (Fin (N.N a b e)) K) ⊗ₖ X.R e c d

theorem braidWhiskerRight_eq (a b c d : ι) : X.braidWhiskerRight a b c d =
    blockDiagonal' fun e ↦ X.R a b e ⊗ₖ (1 : Matrix (Fin (N.N e c d)) (Fin (N.N e c d)) K) :=
  (rfl)

theorem braidWhiskerLeft_eq (a b c d : ι) : X.braidWhiskerLeft a b c d =
    blockDiagonal' fun f ↦ X.R b c f ⊗ₖ (1 : Matrix (Fin (N.N a f d)) (Fin (N.N a f d)) K) :=
  (rfl)

theorem braidTensorRight_eq (a b c d : ι) : X.braidTensorRight a b c d =
    blockDiagonal' fun f ↦ (1 : Matrix (Fin (N.N b c f)) (Fin (N.N b c f)) K) ⊗ₖ X.R a f d :=
  (rfl)

theorem braidTensorLeft_eq (a b c d : ι) : X.braidTensorLeft a b c d =
    blockDiagonal' fun e ↦ (1 : Matrix (Fin (N.N a b e)) (Fin (N.N a b e)) K) ⊗ₖ X.R e c d :=
  (rfl)

section BlockSums

variable {l : Type*} {m n p q : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]

/-- Multiplying on the right by a block diagonal matrix with blocks `1 ⊗ M i`. -/
private theorem mul_blockDiagonal'_one_kronecker_apply [∀ i, Fintype (p i)]
    (A : Matrix l (Σ i, m i × p i) K)
    (M : ∀ i, Matrix (p i) (q i) K) (x : l) (i : ι) (k : m i) (s : q i) :
    (A * blockDiagonal' fun i ↦ (1 : Matrix (m i) (m i) K) ⊗ₖ M i) x ⟨i, k, s⟩ =
      ∑ r, A x ⟨i, k, r⟩ * M i r s := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' A
    (fun i ↦ (1 : Matrix (m i) (m i) K) ⊗ₖ M i) id i) x (k, s)).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single k fun k' hk ↦
    Fintype.sum_eq_zero _ fun r ↦ by simp [hk]]
  simp

/-- Multiplying on the right by a block diagonal matrix with blocks `M i ⊗ 1`. -/
private theorem mul_blockDiagonal'_kronecker_one_apply [∀ i, Fintype (p i)]
    (A : Matrix l (Σ i, p i × n i) K)
    (M : ∀ i, Matrix (p i) (q i) K) (x : l) (i : ι) (s : q i) (k : n i) :
    (A * blockDiagonal' fun i ↦ M i ⊗ₖ (1 : Matrix (n i) (n i) K)) x ⟨i, s, k⟩ =
      ∑ r, A x ⟨i, r, k⟩ * M i r s := by
  refine (congr_fun₂ (submatrix_mul_blockDiagonal' A
    (fun i ↦ M i ⊗ₖ (1 : Matrix (n i) (n i) K)) id i) x (s, k)).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  rw [Fintype.sum_eq_single k fun k' hk ↦ by simp [hk]]
  simp

/-- Multiplying on the left by a block diagonal matrix with blocks `M i ⊗ 1`. -/
private theorem blockDiagonal'_kronecker_one_mul_apply [∀ i, Fintype (q i)]
    (A : Matrix (Σ i, q i × n i) l K)
    (M : ∀ i, Matrix (p i) (q i) K) (y : l) (i : ι) (r : p i) (k : n i) :
    ((blockDiagonal' fun i ↦ M i ⊗ₖ (1 : Matrix (n i) (n i) K)) * A) ⟨i, r, k⟩ y =
      ∑ s, M i r s * A ⟨i, s, k⟩ y := by
  refine (congr_fun₂ (submatrix_blockDiagonal'_mul
    (fun i ↦ M i ⊗ₖ (1 : Matrix (n i) (n i) K)) A i id) (r, k) y).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun s ↦ ?_
  rw [Fintype.sum_eq_single k fun k' hk ↦ by simp [hk.symm]]
  simp

end BlockSums

/-- **The forward hexagon as a matrix identity.** The left side braids `a` past `b ⊗ c` between two
F-matrices, and the right side braids `a` past `b` and then past `c`. -/
theorem hexagonForwardAt_iff_mul (a b c : ι) :
    X.HexagonForwardAt a b c ↔ ∀ d,
      P.F a b c d * X.braidTensorRight a b c d * P.F b c a d =
        X.braidWhiskerRight a b c d * P.F b a c d * X.braidWhiskerLeft b a c d := by
  have key (d e g : ι) (i : Fin (N.N a b e)) (j : Fin (N.N e c d)) (n : Fin (N.N c a g))
      (o : Fin (N.N b g d)) :
      ((P.F a b c d * X.braidTensorRight a b c d * P.F b c a d) ⟨e, i, j⟩ ⟨g, n, o⟩ =
        ∑ f : ι, ∑ k : Fin (N.N b c f), ∑ l : Fin (N.N a f d), ∑ m : Fin (N.N f a d),
          P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ * X.R a f d l m * P.F b c a d ⟨f, k, m⟩ ⟨g, n, o⟩) ∧
      ((X.braidWhiskerRight a b c d * P.F b a c d * X.braidWhiskerLeft b a c d) ⟨e, i, j⟩
          ⟨g, n, o⟩ =
        ∑ p : Fin (N.N b a e), ∑ q : Fin (N.N a c g),
          X.R a b e i p * P.F b a c d ⟨e, p, j⟩ ⟨g, q, o⟩ * X.R a c g q n) := by
    constructor
    · rw [Matrix.mul_apply, Fintype.sum_sigma]
      refine Fintype.sum_congr _ _ fun f ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun k ↦ ?_
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun m ↦ ?_
      rw [braidTensorRight, mul_blockDiagonal'_one_kronecker_apply, Finset.sum_mul]
    · rw [braidWhiskerLeft, mul_blockDiagonal'_kronecker_one_apply, Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun q ↦ ?_
      rw [braidWhiskerRight, blockDiagonal'_kronecker_one_mul_apply, Finset.sum_mul]
  rw [hexagonForwardAt_iff]
  refine ⟨fun h d ↦ ?_, fun h d e g i j n o ↦ ?_⟩
  · ext ⟨e, i, j⟩ ⟨g, n, o⟩
    rw [(key ..).1, (key ..).2]
    exact h d e g i j n o
  · rw [← (key ..).1, ← (key ..).2, h d]

/-- **The reverse hexagon as a matrix identity.** The left side braids `a ⊗ b` past `c` between two
inverse F-matrices, and the right side braids `b` past `c` and then `a` past `c`. -/
theorem hexagonReverseAt_iff_mul (a b c : ι) :
    X.HexagonReverseAt a b c ↔ ∀ d,
      P.Finv a b c d * X.braidTensorLeft a b c d * P.Finv c a b d =
        X.braidWhiskerLeft a b c d * P.Finv a c b d * X.braidWhiskerRight a c b d := by
  have key (d f g : ι) (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) (n : Fin (N.N c a g))
      (o : Fin (N.N g b d)) :
      ((P.Finv a b c d * X.braidTensorLeft a b c d * P.Finv c a b d) ⟨f, k, l⟩ ⟨g, n, o⟩ =
        ∑ e : ι, ∑ i : Fin (N.N a b e), ∑ j : Fin (N.N e c d), ∑ m : Fin (N.N c e d),
          P.Finv a b c d ⟨f, k, l⟩ ⟨e, i, j⟩ * X.R e c d j m *
            P.Finv c a b d ⟨e, i, m⟩ ⟨g, n, o⟩) ∧
      ((X.braidWhiskerLeft a b c d * P.Finv a c b d * X.braidWhiskerRight a c b d) ⟨f, k, l⟩
          ⟨g, n, o⟩ =
        ∑ p : Fin (N.N c b f), ∑ q : Fin (N.N a c g),
          X.R b c f k p * P.Finv a c b d ⟨f, p, l⟩ ⟨g, q, o⟩ * X.R a c g q n) := by
    constructor
    · rw [Matrix.mul_apply, Fintype.sum_sigma]
      refine Fintype.sum_congr _ _ fun e ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_congr _ _ fun i ↦ ?_
      rw [Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun m ↦ ?_
      rw [braidTensorLeft, mul_blockDiagonal'_one_kronecker_apply, Finset.sum_mul]
    · rw [braidWhiskerRight, mul_blockDiagonal'_kronecker_one_apply, Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun q ↦ ?_
      rw [braidWhiskerLeft, blockDiagonal'_kronecker_one_mul_apply, Finset.sum_mul]
  rw [hexagonReverseAt_iff]
  refine ⟨fun h d ↦ ?_, fun h d f g k l n o ↦ ?_⟩
  · ext ⟨f, k, l⟩ ⟨g, n, o⟩
    rw [(key ..).1, (key ..).2]
    exact h d f g k l n o
  · rw [← (key ..).1, ← (key ..).2, h d]

end TauCeti.PreRSymbols
