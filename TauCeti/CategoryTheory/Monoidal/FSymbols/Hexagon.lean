/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal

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
`TauCeti.PreRSymbols.hexagonReverseAt_iff_mul`). A change of fusion basis multiplies both sides of
such an identity by the same matrices.

The F-matrices are invertible, so a hexagon determines the R-matrices in its left side from those in
its right side: `R^{af}` for the fusion channels `f` of `b` and `c`
(`TauCeti.PreRSymbols.R_eq_of_hexagonForwardAt`), and `R^{ec}` for the fusion channels `e` of `a`
and `b` (`TauCeti.PreRSymbols.R_eq_of_hexagonReverseAt`).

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

/-- **The forward hexagon as a matrix identity.** The left side braids `a` past `b ⊗ c` between two
F-matrices, and the right side braids `a` past `b` and then past `c`. -/
theorem hexagonForwardAt_iff_mul (a b c : ι) :
    X.HexagonForwardAt a b c ↔ ∀ d,
      P.F a b c d * X.braidTensorRight a b c d * P.F b c a d =
        X.braidWhiskerRight a b c d * P.F b a c d * X.braidWhiskerLeft b a c d := by
  rw [hexagonForwardAt_iff]
  refine ⟨fun h d ↦ ?_, fun h d e g i j n o ↦ ?_⟩
  · ext ⟨e, i, j⟩ ⟨g, n, o⟩
    rw [braidTensorRight, braidWhiskerRight, braidWhiskerLeft,
      mul_blockDiagonal'_one_kronecker_mul_apply,
      blockDiagonal'_kronecker_one_mul_mul_blockDiagonal'_kronecker_one_apply]
    exact h d e g i j n o
  · have h' := congr_fun₂ (h d) ⟨e, i, j⟩ ⟨g, n, o⟩
    rwa [braidTensorRight, braidWhiskerRight, braidWhiskerLeft,
      mul_blockDiagonal'_one_kronecker_mul_apply,
      blockDiagonal'_kronecker_one_mul_mul_blockDiagonal'_kronecker_one_apply] at h'

/-- **The reverse hexagon as a matrix identity.** The left side braids `a ⊗ b` past `c` between two
inverse F-matrices, and the right side braids `b` past `c` and then `a` past `c`. -/
theorem hexagonReverseAt_iff_mul (a b c : ι) :
    X.HexagonReverseAt a b c ↔ ∀ d,
      P.Finv a b c d * X.braidTensorLeft a b c d * P.Finv c a b d =
        X.braidWhiskerLeft a b c d * P.Finv a c b d * X.braidWhiskerRight a c b d := by
  rw [hexagonReverseAt_iff]
  refine ⟨fun h d ↦ ?_, fun h d f g k l n o ↦ ?_⟩
  · ext ⟨f, k, l⟩ ⟨g, n, o⟩
    rw [braidTensorLeft, braidWhiskerLeft, braidWhiskerRight,
      mul_blockDiagonal'_one_kronecker_mul_apply,
      blockDiagonal'_kronecker_one_mul_mul_blockDiagonal'_kronecker_one_apply]
    exact h d f g k l n o
  · have h' := congr_fun₂ (h d) ⟨f, k, l⟩ ⟨g, n, o⟩
    rwa [braidTensorLeft, braidWhiskerLeft, braidWhiskerRight,
      mul_blockDiagonal'_one_kronecker_mul_apply,
      blockDiagonal'_kronecker_one_mul_mul_blockDiagonal'_kronecker_one_apply] at h'

variable {X} {Y : PreRSymbols P} {a b c : ι}

/-- **The forward hexagon determines the R-matrices at the channels of `b ⊗ c`.** If `X` and `Y`
satisfy the forward hexagon at `a, b, c` and have the same matrices `R^{ab}` and `R^{ac}`, then they
have the same matrices `R^{af}` for every `f` with `N_{bc}^f ≠ 0`. -/
theorem R_eq_of_hexagonForwardAt (hX : X.HexagonForwardAt a b c) (hY : Y.HexagonForwardAt a b c)
    (hb : X.R a b = Y.R a b) (hc : X.R a c = Y.R a c) {f : ι} (hf : N.N b c f ≠ 0) :
    X.R a f = Y.R a f := by
  funext d
  have h : P.F a b c d * X.braidTensorRight a b c d * P.F b c a d =
      P.F a b c d * Y.braidTensorRight a b c d * P.F b c a d := by
    rw [(X.hexagonForwardAt_iff_mul a b c).mp hX, (Y.hexagonForwardAt_iff_mul a b c).mp hY]
    simp only [braidWhiskerRight_eq, braidWhiskerLeft_eq, hb, hc]
  have h' := mul_right_injective_of_inv _ _ (P.Finv_mul_F a b c d)
    (mul_left_injective_of_inv _ _ (P.F_mul_Finv b c a d) h)
  rw [braidTensorRight_eq, braidTensorRight_eq, blockDiagonal'_one_kronecker_inj] at h'
  exact h' f (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hf))

/-- **The reverse hexagon determines the R-matrices at the channels of `a ⊗ b`.** If `X` and `Y`
satisfy the reverse hexagon at `a, b, c` and have the same matrices `R^{ac}` and `R^{bc}`, then they
have the same matrices `R^{ec}` for every `e` with `N_{ab}^e ≠ 0`. -/
theorem R_eq_of_hexagonReverseAt (hX : X.HexagonReverseAt a b c) (hY : Y.HexagonReverseAt a b c)
    (ha : X.R a c = Y.R a c) (hb : X.R b c = Y.R b c) {e : ι} (he : N.N a b e ≠ 0) :
    X.R e c = Y.R e c := by
  funext d
  have h : P.Finv a b c d * X.braidTensorLeft a b c d * P.Finv c a b d =
      P.Finv a b c d * Y.braidTensorLeft a b c d * P.Finv c a b d := by
    rw [(X.hexagonReverseAt_iff_mul a b c).mp hX, (Y.hexagonReverseAt_iff_mul a b c).mp hY]
    simp only [braidWhiskerRight_eq, braidWhiskerLeft_eq, ha, hb]
  have h' := mul_right_injective_of_inv _ _ (P.F_mul_Finv a b c d)
    (mul_left_injective_of_inv _ _ (P.Finv_mul_F c a b d) h)
  rw [braidTensorLeft_eq, braidTensorLeft_eq, blockDiagonal'_one_kronecker_inj] at h'
  exact h' e (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero he))

end TauCeti.PreRSymbols
