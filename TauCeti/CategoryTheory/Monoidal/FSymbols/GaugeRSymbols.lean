/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Hexagon

/-!
# Normalized changes of fusion basis on R-symbols

A normalized gauge `g` changes the chosen bases of the fusion spaces, and with them the matrices of
a braiding: `R'^{ab}_c = g^{ab}_c R^{ab}_c (g^{ba}_c)⁻¹`. The result is a system of R-symbols for
the changed F-symbols `g • P`, because each hexagon equation for the changed matrices is the
original one multiplied on the left and on the right by invertible matrices.

R-symbols for different F-symbols have different types, so the gauge group does not act on
`TauCeti.RSymbols P` for one `P`. It acts on the pairs of F-symbols and R-symbols for them.

## Main definitions

* `TauCeti.PreRSymbols.changeGauge` and `TauCeti.RSymbols.changeGauge`: the changed pre-R-symbols
  and R-symbols, for the F-symbols `g • P`.
* `TauCeti.FusionRules.gaugeGroup.instMulActionSigmaRSymbols`: the action of the gauge group on
  pairs `⟨P, Q⟩` with `Q : TauCeti.RSymbols P`.

## Main results

* `TauCeti.PreRSymbols.hexagonForwardAt_changeGauge_iff` and
  `TauCeti.PreRSymbols.hexagonReverseAt_changeGauge_iff`: a gauge change preserves and reflects each
  hexagon equation at fixed outer indices.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, eqs. (239)–(242), pp. 90–91.
-/

public section

open Matrix

open scoped Kronecker

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : FSymbols R N}

open FusionRules.gaugeGroup

namespace PreRSymbols

variable (g h : N.gaugeGroup R) (X : PreRSymbols P)

/-- Pre-R-symbols after the change of fusion basis by the normalized gauge `g`: the matrix
`R^{ab}_c` becomes `g^{ab}_c R^{ab}_c (g^{ba}_c)⁻¹`. -/
def changeGauge : PreRSymbols (g • P) where
  R a b c := (g.val a b c).val * X.R a b c * (g.val b a c).inv
  Rinv a b c := (g.val b a c).val * X.Rinv a b c * (g.val a b c).inv
  R_mul_Rinv a b c := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (g.val b a c).inv,
      ← Matrix.mul_assoc (g.val b a c).inv, (g.val b a c).inv_val, Matrix.one_mul,
      ← Matrix.mul_assoc (X.R a b c), X.R_mul_Rinv, Matrix.one_mul, (g.val a b c).val_inv]
  Rinv_mul_R a b c := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (g.val a b c).inv,
      ← Matrix.mul_assoc (g.val a b c).inv, (g.val a b c).inv_val, Matrix.one_mul,
      ← Matrix.mul_assoc (X.Rinv a b c), X.Rinv_mul_R, Matrix.one_mul, (g.val b a c).val_inv]

@[simp]
theorem changeGauge_R (a b c : ι) :
    (X.changeGauge g).R a b c = (g.val a b c).val * X.R a b c * (g.val b a c).inv := (rfl)

@[simp]
theorem changeGauge_Rinv (a b c : ι) :
    (X.changeGauge g).Rinv a b c = (g.val b a c).val * X.Rinv a b c * (g.val a b c).inv := (rfl)

/-- The identity gauge does not change the R-matrices. -/
theorem changeGauge_one_R : (X.changeGauge 1).R = X.R := by
  funext a b c
  rw [changeGauge_R]
  exact (Matrix.mul_one _).trans (Matrix.one_mul _)

/-- Successive changes of fusion basis multiply the gauges in order. -/
theorem changeGauge_mul_R : (X.changeGauge (g * h)).R = ((X.changeGauge h).changeGauge g).R := by
  funext a b c
  have hinv : ((g * h).val b a c).inv = (h.val b a c).inv * (g.val b a c).inv := rfl
  have hval : ((g * h).val a b c).val = (g.val a b c).val * (h.val a b c).val := rfl
  simp only [changeGauge_R, hinv, hval, Matrix.mul_assoc]

/-- The gauge change of the matrix of `β_{a,b} ▷ c`. -/
private theorem braidWhiskerRight_changeGauge (a b c d : ι) :
    (X.changeGauge g).braidWhiskerRight a b c d * (left g b a c d).val =
      (left g a b c d).val * X.braidWhiskerRight a b c d := by
  rw [braidWhiskerRight_eq, braidWhiskerRight_eq, left_val, left_val, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]
  congr 1
  funext e
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, changeGauge_R,
    Matrix.mul_assoc _ _ (g.val b a e).val,
    (g.val b a e).inv_val, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The gauge change of the matrix of `a ◁ β_{b,c}`. -/
private theorem braidWhiskerLeft_changeGauge (a b c d : ι) :
    (X.changeGauge g).braidWhiskerLeft a b c d * (right g a c b d).val =
      (right g a b c d).val * X.braidWhiskerLeft a b c d := by
  rw [braidWhiskerLeft_eq, braidWhiskerLeft_eq, right_val, right_val, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]
  congr 1
  funext f
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, changeGauge_R,
    Matrix.mul_assoc _ _ (g.val c b f).val,
    (g.val c b f).inv_val, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The gauge change of the matrix of `β_{a, b ⊗ c}`. -/
private theorem braidTensorRight_changeGauge (a b c d : ι) :
    (X.changeGauge g).braidTensorRight a b c d * (left g b c a d).val =
      (right g a b c d).val * X.braidTensorRight a b c d := by
  rw [braidTensorRight_eq, braidTensorRight_eq, left_val, right_val, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]
  congr 1
  funext f
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, changeGauge_R,
    Matrix.mul_assoc _ _ (g.val f a d).val,
    (g.val f a d).inv_val, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The gauge change of the matrix of `β_{a ⊗ b, c}`. -/
private theorem braidTensorLeft_changeGauge (a b c d : ι) :
    (X.changeGauge g).braidTensorLeft a b c d * (right g c a b d).val =
      (left g a b c d).val * X.braidTensorLeft a b c d := by
  rw [braidTensorLeft_eq, braidTensorLeft_eq, left_val, right_val, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]
  congr 1
  funext e
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, changeGauge_R,
    Matrix.mul_assoc _ _ (g.val c e d).val,
    (g.val c e d).inv_val, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

section Cancel

variable {l₁ l₂ l₃ l₄ : Type*} [Fintype l₁] [Fintype l₂] [Fintype l₃] [Fintype l₄]

/-- A product of three matrices changes only by its outer factors when each factor `Aᵢ` is changed
to `Aᵢ'` with `Aᵢ' Uᵢ = Uᵢ₋₁ Aᵢ`. -/
private theorem mul_mul_change {A A' : Matrix l₁ l₂ R} {B B' : Matrix l₂ l₃ R}
    {C C' : Matrix l₃ l₄ R} {U₀ : Matrix l₁ l₁ R} {U₁ : Matrix l₂ l₂ R} {U₂ : Matrix l₃ l₃ R}
    {U₃ : Matrix l₄ l₄ R} (hA : A' * U₁ = U₀ * A) (hB : B' * U₂ = U₁ * B)
    (hC : C' * U₃ = U₂ * C) : A' * B' * C' * U₃ = U₀ * (A * B * C) := by
  rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, Matrix.mul_assoc A', hB, ← Matrix.mul_assoc A',
    hA]
  simp only [Matrix.mul_assoc]

/-- Two matrices changed by the same invertible matrices are equal exactly when the original ones
are. -/
private theorem eq_iff_of_change [DecidableEq l₁] [DecidableEq l₂]
    {A A' B B' : Matrix l₁ l₂ R} (U : (Matrix l₁ l₁ R)ˣ) (V : (Matrix l₂ l₂ R)ˣ)
    (hA : A' * V.val = U.val * A) (hB : B' * V.val = U.val * B) :
    A' = B' ↔ A = B := by
  constructor
  · intro h
    have h' : U.val * A = U.val * B := by rw [← hA, ← hB, h]
    simpa [← Matrix.mul_assoc] using congrArg (U.inv * ·) h'
  · intro h
    have h' : A' * V.val = B' * V.val := by rw [hA, hB, h]
    simpa [Matrix.mul_assoc] using congrArg (· * V.inv) h'

end Cancel

private theorem F_changeGauge (P : FSymbols R N) (a b c d : ι) :
    (g • P).F a b c d * (right g a b c d).val = (left g a b c d).val * P.F a b c d := by
  rw [smul_fSymbols_F, change_eq_mul, Matrix.mul_assoc, Units.inv_mul,
    Matrix.mul_one]

private theorem Finv_changeGauge (P : FSymbols R N) (a b c d : ι) :
    (g • P).Finv a b c d * (left g a b c d).val = (right g a b c d).val * P.Finv a b c d := by
  rw [smul_fSymbols_toPreFSymbols, smul_preFSymbols_Finv, Matrix.mul_assoc, Units.inv_mul,
    Matrix.mul_one]

/-- A gauge change preserves and reflects the forward hexagon at fixed outer indices. -/
@[simp]
theorem hexagonForwardAt_changeGauge_iff {a b c : ι} :
    (X.changeGauge g).HexagonForwardAt a b c ↔ X.HexagonForwardAt a b c := by
  rw [hexagonForwardAt_iff_mul, hexagonForwardAt_iff_mul]
  exact forall_congr' fun d ↦ eq_iff_of_change (left g a b c d) (right g b c a d)
    (mul_mul_change (F_changeGauge g P a b c d) (X.braidTensorRight_changeGauge g a b c d)
      (F_changeGauge g P b c a d))
    (mul_mul_change (X.braidWhiskerRight_changeGauge g a b c d) (F_changeGauge g P b a c d)
      (X.braidWhiskerLeft_changeGauge g b a c d))

/-- A gauge change preserves and reflects the reverse hexagon at fixed outer indices. -/
@[simp]
theorem hexagonReverseAt_changeGauge_iff {a b c : ι} :
    (X.changeGauge g).HexagonReverseAt a b c ↔ X.HexagonReverseAt a b c := by
  rw [hexagonReverseAt_iff_mul, hexagonReverseAt_iff_mul]
  exact forall_congr' fun d ↦ eq_iff_of_change (right g a b c d) (left g c a b d)
    (mul_mul_change (Finv_changeGauge g P a b c d) (X.braidTensorLeft_changeGauge g a b c d)
      (Finv_changeGauge g P c a b d))
    (mul_mul_change (X.braidWhiskerLeft_changeGauge g a b c d) (Finv_changeGauge g P a c b d)
      (X.braidWhiskerRight_changeGauge g a c b d))

end PreRSymbols

namespace RSymbols

variable (g h : N.gaugeGroup R) (Q : RSymbols P)

/-- R-symbols after the change of fusion basis by the normalized gauge `g`, as R-symbols for the
changed F-symbols `g • P`. -/
def changeGauge : RSymbols (g • P) where
  toPreRSymbols := Q.toPreRSymbols.changeGauge g
  hexagon_forward a b c :=
    (Q.toPreRSymbols.hexagonForwardAt_changeGauge_iff g).mpr (Q.hexagon_forward a b c)
  hexagon_reverse a b c :=
    (Q.toPreRSymbols.hexagonReverseAt_changeGauge_iff g).mpr (Q.hexagon_reverse a b c)

@[simp]
theorem changeGauge_toPreRSymbols :
    (Q.changeGauge g).toPreRSymbols = Q.toPreRSymbols.changeGauge g := (rfl)

end RSymbols

namespace FusionRules.gaugeGroup

/-- The gauge group acts on pairs of F-symbols and R-symbols for them. -/
instance instSMulSigmaRSymbols : SMul (N.gaugeGroup R) (Σ P : FSymbols R N, RSymbols P) where
  smul g x := ⟨g • x.1, x.2.changeGauge g⟩

@[simp]
theorem smul_sigma_mk (g : N.gaugeGroup R) (P : FSymbols R N) (Q : RSymbols P) :
    g • (⟨P, Q⟩ : Σ P : FSymbols R N, RSymbols P) = ⟨g • P, Q.changeGauge g⟩ := (rfl)

/-- Pairs of F-symbols and R-symbols are equal when their F-symbols and their R-matrices are. -/
private theorem sigma_ext {x y : Σ P : FSymbols R N, RSymbols P} (h : x.1 = y.1)
    (hR : x.2.R = y.2.R) : x = y := by
  obtain ⟨P, Q⟩ := x
  obtain ⟨P', Q'⟩ := y
  obtain rfl : P = P' := h
  rw [show Q = Q' from RSymbols.ext hR]

/-- **The gauge action on braided fusion data.** Normalized gauges act on pairs of F-symbols and
R-symbols for them, preserving the pentagon and both hexagons. -/
instance instMulActionSigmaRSymbols :
    MulAction (N.gaugeGroup R) (Σ P : FSymbols R N, RSymbols P) where
  one_smul x := by exact sigma_ext (one_smul _ x.1) x.2.toPreRSymbols.changeGauge_one_R
  mul_smul g h x := by
    exact sigma_ext (mul_smul g h x.1) (x.2.toPreRSymbols.changeGauge_mul_R g h)

end FusionRules.gaugeGroup

end TauCeti
