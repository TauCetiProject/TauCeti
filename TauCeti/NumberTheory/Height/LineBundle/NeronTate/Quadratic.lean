/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.NeronSeveri
public import TauCeti.NumberTheory.Height.LineBundle.NeronTate.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Product
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem

/-!
# The Néron–Tate height is quadratic

Let `A` be an abelian variety over a generalized global field `K`, and `c` a line-bundle class on
`A`. The theorem of the cube is an identity between pullbacks of `c` along homomorphisms
`A × A × A ⟶ A`. The Néron–Tate height is exactly additive in the line bundle and exactly compatible
with homomorphisms, so it turns this identity into an identity of functions on `A(Ω)`: the *polar
form* `h^NT_c(P + Q) - h^NT_c(P) - h^NT_c(Q)` is biadditive, for every `c`. Hence

* for symmetric `c`, the function `h^NT_c` is a quadratic form on `A(Ω)` and satisfies the
  parallelogram law;
* for antisymmetric `c`, and for `c` in `Pic⁰(A)`, the function `h^NT_c` is additive;
* for every `c`, torsion points have height zero, and translation by a torsion point does not change
  the height.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeightQuadraticMap`: the Néron–Tate height of a
  symmetric class as a quadratic map from `A(Ω)` to `ℝ` over `ℤ`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.polar_neronTateHeight_add_left`: the polar form is
  biadditive.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_add_add_neronTateHeight_sub`: the
  **parallelogram law** for a symmetric class.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_add_of_antisymmetric` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_add_of_mem_picZero`: additivity.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_add_of_isOfFinAddOrder`: invariance
  under translation by torsion points.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass
open scoped Hom

variable {K : Type u} [Field K] [Height.GeneralizedGlobalField K]
  {A B : AbelianVariety K} (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-! ### The polar form -/

/-- The Néron–Tate height of the pairing `⟨f, g⟩_c = (f + g)^* c - f^* c - g^* c` of two
homomorphisms is the polar form of the Néron–Tate height of `c` at the images of the point. -/
theorem neronTateHeight_pairing (c : LineBundleClass B.toScheme) (f g : A ⟶ B) (P : A.Points Ω) :
    A.neronTateHeight Ω (pairing (G := B.toOver) c (Hom.toOverHom f) (Hom.toOverHom g)) P =
      QuadraticMap.polar (B.neronTateHeight Ω c) (Points.mapHom Ω f P) (Points.mapHom Ω g P) := by
  have h (φ : A ⟶ B) : A.neronTateHeight Ω (pullback (Hom.toOverHom φ).left c) P =
      B.neronTateHeight Ω c (Points.mapHom Ω φ P) :=
    congrFun (neronTateHeight_pullback_toSchemeHom Ω φ c) P
  rw [pairing_def, ← Hom.toOverHom_mul, ← Hom.toOverHom_one]
  simp only [neronTateHeight_mul, neronTateHeight_inv, Pi.add_apply, Pi.neg_apply, h,
    Points.mapHom_mul, Points.mapHom_one, add_apply, zero_apply,
    neronTateHeight_zero, QuadraticMap.polar]
  ring

/-- **The theorem of the cube for the Néron–Tate height**: for every line-bundle class `c`, the
polar form `h^NT_c(P + Q) - h^NT_c(P) - h^NT_c(Q)` is additive in `P`. -/
theorem polar_neronTateHeight_add_left (c : LineBundleClass A.toScheme) (P P' Q : A.Points Ω) :
    QuadraticMap.polar (A.neronTateHeight Ω c) (P + P') Q =
      QuadraticMap.polar (A.neronTateHeight Ω c) P Q +
        QuadraticMap.polar (A.neronTateHeight Ω c) P' Q := by
  -- Evaluate the identity of pairings of the three projections of `(A × A) × A` at `((P, P'), Q)`.
  let x := prod.fst (prod A A) A ≫ prod.fst A A
  let y := prod.fst (prod A A) A ≫ prod.snd A A
  let z := prod.snd (prod A A) A
  let R := (Points.prodEquiv (prod A A) A Ω).symm ((Points.prodEquiv A A Ω).symm (P, P'), Q)
  have hx : Points.mapHom Ω x R = P := by simp [x, R, Points.mapHom_comp]
  have hy : Points.mapHom Ω y R = P' := by simp [y, R, Points.mapHom_comp]
  have hz : Points.mapHom Ω z R = Q := by simp [z, R]
  have h := pairing_mul_left_of_cubeClass_eq_one (cubeClass_eq_one (G := A.toOver) c)
    (Hom.toOverHom x) (Hom.toOverHom y) (Hom.toOverHom z)
  rw [← Hom.toOverHom_mul] at h
  have h' := congrFun (congrArg ((prod (prod A A) A).neronTateHeight Ω) h) R
  simpa only [neronTateHeight_mul, Pi.add_apply, neronTateHeight_pairing, Points.mapHom_mul,
    add_apply, hx, hy, hz] using h'

/-- For every line-bundle class `c`, the polar form of `h^NT_c` is additive in the second point. -/
theorem polar_neronTateHeight_add_right (c : LineBundleClass A.toScheme) (P Q Q' : A.Points Ω) :
    QuadraticMap.polar (A.neronTateHeight Ω c) P (Q + Q') =
      QuadraticMap.polar (A.neronTateHeight Ω c) P Q +
        QuadraticMap.polar (A.neronTateHeight Ω c) P Q' := by
  simp only [QuadraticMap.polar_comm _ P, polar_neronTateHeight_add_left]

/-- For every line-bundle class `c`, the polar form of `h^NT_c` is homogeneous in the first point
for multiplication by integers. -/
theorem polar_neronTateHeight_zsmul_left (c : LineBundleClass A.toScheme) (n : ℤ)
    (P Q : A.Points Ω) :
    QuadraticMap.polar (A.neronTateHeight Ω c) (n • P) Q =
      n • QuadraticMap.polar (A.neronTateHeight Ω c) P Q :=
  map_zsmul (AddMonoidHom.mk' (QuadraticMap.polar (A.neronTateHeight Ω c) · Q)
    fun P P' ↦ polar_neronTateHeight_add_left Ω c P P' Q) n P

/-- For every line-bundle class `c`, the polar form of `h^NT_c` is homogeneous in the second point
for multiplication by integers. -/
theorem polar_neronTateHeight_zsmul_right (c : LineBundleClass A.toScheme) (n : ℤ)
    (P Q : A.Points Ω) :
    QuadraticMap.polar (A.neronTateHeight Ω c) P (n • Q) =
      n • QuadraticMap.polar (A.neronTateHeight Ω c) P Q := by
  simp only [QuadraticMap.polar_comm _ P, polar_neronTateHeight_zsmul_left]

/-! ### Negation -/

/-- The Néron–Tate height of `[-1]^* c` at `P` is the Néron–Tate height of `c` at `-P`. -/
@[simp]
theorem neronTateHeight_pullback_inv (c : LineBundleClass A.toScheme) (P : A.Points Ω) :
    A.neronTateHeight Ω (pullback ι[A.toOver].left c) P = A.neronTateHeight Ω c (-P) := by
  have h := congrFun (neronTateHeight_pullback_toSchemeHom Ω (𝟙 A)⁻¹ c) P
  rwa [Hom.toSchemeHom, Hom.toOverHom_inv, Hom.toOverHom_id, pullback_inv_point, Over.id_left,
    pullback_id, Function.comp_apply, Points.mapHom_inv, Points.mapHom_id] at h

/-- The Néron–Tate height of a symmetric class is an even function. -/
theorem neronTateHeight_neg_of_symmetric {c : LineBundleClass A.toScheme}
    (hc : pullback ι[A.toOver].left c = c) (P : A.Points Ω) :
    A.neronTateHeight Ω c (-P) = A.neronTateHeight Ω c P := by
  rw [← neronTateHeight_pullback_inv, hc]

/-- The Néron–Tate height of an antisymmetric class is an odd function. -/
theorem neronTateHeight_neg_of_antisymmetric {c : LineBundleClass A.toScheme}
    (hc : pullback ι[A.toOver].left c = c⁻¹) (P : A.Points Ω) :
    A.neronTateHeight Ω c (-P) = -A.neronTateHeight Ω c P := by
  rw [← neronTateHeight_pullback_inv, hc, neronTateHeight_inv, Pi.neg_apply]

/-! ### Symmetric classes -/

/-- **The Néron–Tate height of a symmetric class as a quadratic map** `A(Ω) → ℝ` over `ℤ`. -/
noncomputable def neronTateHeightQuadraticMap {c : LineBundleClass A.toScheme}
    (hc : pullback ι[A.toOver].left c = c) : QuadraticMap ℤ (A.Points Ω) ℝ :=
  .ofPolar (A.neronTateHeight Ω c)
    (fun n P ↦ by
      rw [neronTateHeight_zsmul_of_symmetric Ω hc, zsmul_eq_mul, Int.cast_mul, sq])
    (polar_neronTateHeight_add_left Ω c) (polar_neronTateHeight_zsmul_left Ω c)

@[simp]
theorem coe_neronTateHeightQuadraticMap {c : LineBundleClass A.toScheme}
    (hc : pullback ι[A.toOver].left c = c) :
    ⇑(neronTateHeightQuadraticMap Ω hc) = A.neronTateHeight Ω c :=
  (rfl)

/-- **The parallelogram law.** The Néron–Tate height of a symmetric class `c` satisfies
`h^NT_c(P + Q) + h^NT_c(P - Q) = 2 h^NT_c(P) + 2 h^NT_c(Q)`. -/
theorem neronTateHeight_add_add_neronTateHeight_sub {c : LineBundleClass A.toScheme}
    (hc : pullback ι[A.toOver].left c = c) (P Q : A.Points Ω) :
    A.neronTateHeight Ω c (P + Q) + A.neronTateHeight Ω c (P - Q) =
      2 * A.neronTateHeight Ω c P + 2 * A.neronTateHeight Ω c Q := by
  have h := polar_neronTateHeight_zsmul_right Ω c (-1) P Q
  simp only [QuadraticMap.polar, neg_smul, one_smul, ← sub_eq_add_neg,
    neronTateHeight_neg_of_symmetric Ω hc] at h
  linarith

/-! ### Antisymmetric classes and `Pic⁰` -/

/-- **The Néron–Tate height of an antisymmetric class is additive**:
`h^NT_c(P + Q) = h^NT_c(P) + h^NT_c(Q)` if `[-1]^* c = c⁻¹`. -/
theorem neronTateHeight_add_of_antisymmetric {c : LineBundleClass A.toScheme}
    (hc : pullback ι[A.toOver].left c = c⁻¹) (P Q : A.Points Ω) :
    A.neronTateHeight Ω c (P + Q) = A.neronTateHeight Ω c P + A.neronTateHeight Ω c Q := by
  -- The polar form is even in the pair `(P, Q)`, since it is biadditive, and odd, since `h` is odd.
  have h : QuadraticMap.polar (A.neronTateHeight Ω c) ((-1 : ℤ) • P) ((-1 : ℤ) • Q) =
      QuadraticMap.polar (A.neronTateHeight Ω c) P Q := by
    rw [polar_neronTateHeight_zsmul_left, polar_neronTateHeight_zsmul_right, smul_smul,
      neg_one_mul, neg_neg, one_smul]
  simp only [QuadraticMap.polar, neg_smul, one_smul, ← neg_add,
    neronTateHeight_neg_of_antisymmetric Ω hc] at h
  linarith

/-- **The Néron–Tate height of a class in `Pic⁰(A)` is additive.** -/
theorem neronTateHeight_add_of_mem_picZero {c : LineBundleClass A.toScheme} (hc : c ∈ A.picZero)
    (P Q : A.Points Ω) :
    A.neronTateHeight Ω c (P + Q) = A.neronTateHeight Ω c P + A.neronTateHeight Ω c Q := by
  let R := (Points.prodEquiv A A Ω).symm (P, Q)
  have h : pairing (G := A.toOver) c (Hom.toOverHom (prod.fst A A))
      (Hom.toOverHom (prod.snd A A)) = 1 := by
    have h := (GroupScheme.forall_pairingKernel_eq_top_iff.mpr hc _).ge
      (Subgroup.mem_top (Hom.toOverHom (prod.fst A A)))
    simpa only [Category.id_comp] using mem_pairingKernel_iff_forall.mp h (𝟙 _) _
  have h' := neronTateHeight_pairing Ω c (prod.fst A A) (prod.snd A A) R
  simp only [h, neronTateHeight_one, Pi.zero_apply, R, Points.mapHom_fst_prodEquiv_symm,
    Points.mapHom_snd_prodEquiv_symm, QuadraticMap.polar] at h'
  linarith

/-- **Symmetric classes with the same Néron–Severi class have the same Néron–Tate height.** -/
theorem neronTateHeight_eq_of_symmetric_of_div_mem_picZero {a b : LineBundleClass A.toScheme}
    (ha : pullback ι[A.toOver].left a = a) (hb : pullback ι[A.toOver].left b = b)
    (hab : a / b ∈ A.picZero) : A.neronTateHeight Ω a = A.neronTateHeight Ω b := by
  -- The height of `a / b` is additive and even, so it is zero.
  funext P
  have h := neronTateHeight_add_of_mem_picZero Ω hab P (-P)
  simp only [add_neg_cancel, neronTateHeight_zero, neronTateHeight_div, Pi.sub_apply,
    neronTateHeight_neg_of_symmetric Ω ha, neronTateHeight_neg_of_symmetric Ω hb] at h
  linarith

/-! ### Torsion points -/

/-- The polar form of the Néron–Tate height vanishes if the second point is a torsion point. -/
theorem polar_neronTateHeight_eq_zero_of_isOfFinAddOrder (c : LineBundleClass A.toScheme)
    (P : A.Points Ω) {Q : A.Points Ω} (hQ : IsOfFinAddOrder Q) :
    QuadraticMap.polar (A.neronTateHeight Ω c) P Q = 0 := by
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQ
  have h' := polar_neronTateHeight_zsmul_right Ω c n P Q
  rw [natCast_zsmul, h, QuadraticMap.polar, add_zero, neronTateHeight_zero, sub_self, sub_zero]
    at h'
  exact (smul_eq_zero.mp h'.symm).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

/-- **Torsion points have Néron–Tate height zero**, for every line-bundle class. -/
theorem neronTateHeight_eq_zero_of_isOfFinAddOrder (c : LineBundleClass A.toScheme)
    {P : A.Points Ω} (hP : IsOfFinAddOrder P) : A.neronTateHeight Ω c P = 0 := by
  -- The polar form at `(P, -P)` gives `h(P) + h(-P) = 0`. The height of the antisymmetric class
  -- `c / [-1]^* c` is a homomorphism, so it vanishes at `P`, which gives `h(P) - h(-P) = 0`.
  have h₁ := polar_neronTateHeight_eq_zero_of_isOfFinAddOrder Ω c P hP.neg
  rw [QuadraticMap.polar, add_neg_cancel, neronTateHeight_zero] at h₁
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
  have h₂ := neronTateHeight_zsmul_of_antisymmetric Ω
    (pullback_inv_left_div_pullback_inv_left (G := A.toOver) c) n P
  rw [natCast_zsmul, h, neronTateHeight_zero, neronTateHeight_div, Pi.sub_apply,
    neronTateHeight_pullback_inv, Int.cast_natCast, eq_comm, mul_eq_zero] at h₂
  linarith [h₂.resolve_left (Nat.cast_ne_zero.mpr hn.ne')]

/-- **Invariance under translation by torsion points**: `h^NT_c(P + Q) = h^NT_c(P)` for every
line-bundle class `c` and every torsion point `Q`. -/
theorem neronTateHeight_add_of_isOfFinAddOrder (c : LineBundleClass A.toScheme) (P : A.Points Ω)
    {Q : A.Points Ω} (hQ : IsOfFinAddOrder Q) :
    A.neronTateHeight Ω c (P + Q) = A.neronTateHeight Ω c P := by
  have h := polar_neronTateHeight_eq_zero_of_isOfFinAddOrder Ω c P hQ
  rw [QuadraticMap.polar, neronTateHeight_eq_zero_of_isOfFinAddOrder Ω c hQ] at h
  linarith

end TauCeti.AlgebraicGeometry.AbelianVariety
