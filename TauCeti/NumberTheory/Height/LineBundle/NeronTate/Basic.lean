/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LineBundle.AbelianVariety
public import TauCeti.NumberTheory.Height.TateLimit
import TauCeti.AlgebraicGeometry.AbelianVariety.PullbackMulBy
import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic

/-!
# The Néron–Tate height of a line bundle on an abelian variety

Let `K` be a generalized global field, for instance a number field, `Ω` an algebraic extension of
`K`, `A` an abelian variety over `K` and `c` a line-bundle class on `A`. The Weil height of `c` is a
function on `A(Ω)` modulo bounded functions. The *Néron–Tate height*
`TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight` is a canonical function `h^NT_c` on
`A(Ω)` in this class.

Doubling multiplies the Weil height of a symmetric class by `4` and that of an antisymmetric class
by `2`, up to a bounded function, so Tate's limit along `P ↦ 2 P` gives functions with the exact
scaling. For a general class `c`, the product `c⁺ = c · [-1]^* c` is symmetric, the quotient
`c⁻ = c / [-1]^* c` is antisymmetric, and `c⁺ · c⁻ = c²`. The Néron–Tate height is
`h^NT_c = (h^NT_(c⁺) + h^NT_(c⁻)) / 2`.

The height is relative to `K`, like `TauCeti.AlgebraicGeometry.weilHeight`: for a number field it
is not divided by `[K : ℚ]`. It is attached to the isomorphism class of a line bundle, so isomorphic
line bundles have the same Néron–Tate height, by
`TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.mk_neronTateHeight`: `h^NT_c` is a Weil height of `c`;
  by `TauCeti.AlgebraicGeometry.AbelianVariety.exists_abs_neronTateHeight_sub_le` its difference
  from every Weil height of `c` is bounded.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_neronTateHeight_eq_add` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_add`: `h^NT_c` is a sum of a function
  that doubling multiplies by `4` and one that it multiplies by `2`, and it is the only Weil height
  of `c` of this form.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_tateLimit_of_symmetric` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_tateLimit_of_antisymmetric`: for
  symmetric and antisymmetric classes, `h^NT_c` is a single Tate limit.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_pullback_toSchemeHom`:
  `h^NT_(φ^* c) = h^NT_c ∘ φ` for a homomorphism `φ` of abelian varieties. It is a case of
  `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_mul_of_weilHeight_eq_smul_pullback`:
  an identity of Weil heights along a homomorphism of groups of points holds exactly for the
  Néron–Tate heights.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_zsmul_of_symmetric` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_zsmul_of_antisymmetric`:
  `h^NT_c(n P) = n² h^NT_c(P)` for symmetric `c` and `h^NT_c(n P) = n h^NT_c(P)` for
  antisymmetric `c`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_mul`: `h^NT_(a b) = h^NT_a + h^NT_b`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] [Height.GeneralizedGlobalField K]
  (A : AbelianVariety K) (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]

/-- **The Néron–Tate height** `h^NT_c : A(Ω) → ℝ` of a line-bundle class `c` on an abelian variety
`A`, relative to the base field `K`: half the sum of the Tate limits along `P ↦ 2 P` of the Weil
heights of the symmetric class `c · [-1]^* c`, with factor `4`, and of the antisymmetric class
`c / [-1]^* c`, with factor `2`. It is a Weil height of `c`
(`TauCeti.AlgebraicGeometry.AbelianVariety.mk_neronTateHeight`), characterized by
`TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_add`. -/
noncomputable def neronTateHeight (c : LineBundleClass A.toScheme) (P : A.Points Ω) : ℝ :=
  (HeightClass.tateLimit (fun Q : A.Points Ω ↦ 2 • Q) 4
      (A.weilHeight Ω (.ofMul (c * LineBundleClass.pullback ι[A.toOver].left c))) P +
    HeightClass.tateLimit (fun Q : A.Points Ω ↦ 2 • Q) 2
      (A.weilHeight Ω (.ofMul (c / LineBundleClass.pullback ι[A.toOver].left c))) P) / 2

theorem neronTateHeight_def (c : LineBundleClass A.toScheme) (P : A.Points Ω) :
    A.neronTateHeight Ω c P =
      (HeightClass.tateLimit (fun Q : A.Points Ω ↦ 2 • Q) 4
          (A.weilHeight Ω (.ofMul (c * LineBundleClass.pullback ι[A.toOver].left c))) P +
        HeightClass.tateLimit (fun Q : A.Points Ω ↦ 2 • Q) 2
          (A.weilHeight Ω (.ofMul (c / LineBundleClass.pullback ι[A.toOver].left c))) P) / 2 :=
  (rfl)

variable {A}

private theorem pullback_two_nsmul_weilHeight_of_symmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) :
    HeightClass.pullback (fun P : A.Points Ω ↦ 2 • P) (A.weilHeight Ω (.ofMul c)) =
      (4 : ℝ) • A.weilHeight Ω (.ofMul c) := by
  have h := pullback_zsmul_weilHeight_of_symmetric Ω hc 2
  norm_num at h
  exact h

private theorem pullback_two_nsmul_weilHeight_of_antisymmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c⁻¹) :
    HeightClass.pullback (fun P : A.Points Ω ↦ 2 • P) (A.weilHeight Ω (.ofMul c)) =
      (2 : ℝ) • A.weilHeight Ω (.ofMul c) := by
  have h := pullback_zsmul_weilHeight_of_antisymmetric Ω hc 2
  norm_num at h
  exact h

/-- **Existence of the decomposition of the Néron–Tate height.** The Néron–Tate height of `c` is a
sum `q + l` with `q(2 P) = 4 q(P)` and `l(2 P) = 2 l(P)` for all points `P`, and this sum is a Weil
height of `c`. This is the existence half of the characterization whose uniqueness half is
`TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_add`. -/
theorem exists_neronTateHeight_eq_add (c : LineBundleClass A.toScheme) :
    ∃ q l : A.Points Ω → ℝ, (∀ P, q (2 • P) = 4 * q P) ∧ (∀ P, l (2 • P) = 2 * l P) ∧
      HeightClass.mk (q + l) = A.weilHeight Ω (.ofMul c) ∧ A.neronTateHeight Ω c = q + l := by
  have hq := pullback_two_nsmul_weilHeight_of_symmetric Ω
    (LineBundleClass.pullback_inv_left_mul_pullback_inv_left c)
  have hl := pullback_two_nsmul_weilHeight_of_antisymmetric Ω
    (LineBundleClass.pullback_inv_left_div_pullback_inv_left c)
  refine ⟨(2⁻¹ : ℝ) • HeightClass.tateLimit (fun Q : A.Points Ω ↦ 2 • Q) 4
      (A.weilHeight Ω (.ofMul (c * LineBundleClass.pullback ι[A.toOver].left c))),
    (2⁻¹ : ℝ) • HeightClass.tateLimit (fun Q : A.Points Ω ↦ 2 • Q) 2
      (A.weilHeight Ω (.ofMul (c / LineBundleClass.pullback ι[A.toOver].left c))),
    fun P ↦ ?_, fun P ↦ ?_, ?_, ?_⟩
  · have h := HeightClass.tateLimit_comp (by norm_num) hq P
    simp only [Pi.smul_apply, smul_eq_mul, h]
    ring
  · have h := HeightClass.tateLimit_comp (by norm_num) hl P
    simp only [Pi.smul_apply, smul_eq_mul, h]
    ring
  · -- `2⁻¹ (T₄ + T₂)` has class `2⁻¹ (h_(c⁺) + h_(c⁻))`, and `c⁺ · c⁻ = c²`.
    have hc : A.weilHeight Ω (.ofMul (c * LineBundleClass.pullback ι[A.toOver].left c)) +
        A.weilHeight Ω (.ofMul (c / LineBundleClass.pullback ι[A.toOver].left c)) =
          (2 : ℝ) • A.weilHeight Ω (.ofMul c) := by
      rw [← map_add, ← ofMul_mul, mul_mul_div_cancel, ofMul_mul, map_add, two_smul]
    simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
      HeightClass.mk_tateLimit (by norm_num : (1 : ℝ) < 4) hq,
      HeightClass.mk_tateLimit (by norm_num : (1 : ℝ) < 2) hl]
    rw [← smul_add, hc, inv_smul_smul₀ two_ne_zero]
  · funext P
    simp only [neronTateHeight_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The Néron–Tate height is a Weil height.** -/
@[simp]
theorem mk_neronTateHeight (c : LineBundleClass A.toScheme) :
    HeightClass.mk (A.neronTateHeight Ω c) = A.weilHeight Ω (.ofMul c) := by
  obtain ⟨q, l, -, -, h, h'⟩ := exists_neronTateHeight_eq_add Ω c
  rw [h', h]

/-- The difference of the Néron–Tate height and any Weil height of `c` is bounded. -/
theorem exists_abs_neronTateHeight_sub_le {c : LineBundleClass A.toScheme} {h : A.Points Ω → ℝ}
    (hh : HeightClass.mk h = A.weilHeight Ω (.ofMul c)) :
    ∃ C, ∀ P, |A.neronTateHeight Ω c P - h P| ≤ C :=
  HeightClass.mk_eq_mk_iff.mp ((mk_neronTateHeight Ω c).trans hh.symm)

/-- **Uniqueness of the Néron–Tate height.** If a Weil height of `c` is a sum `q + l` with
`q(2 P) = 4 q(P)` and `l(2 P) = 2 l(P)` for all points `P`, then it is the Néron–Tate height. -/
theorem neronTateHeight_eq_add {c : LineBundleClass A.toScheme} {q l : A.Points Ω → ℝ}
    (hq : ∀ P, q (2 • P) = 4 * q P) (hl : ∀ P, l (2 • P) = 2 * l P)
    (h : HeightClass.mk (q + l) = A.weilHeight Ω (.ofMul c)) :
    A.neronTateHeight Ω c = q + l := by
  obtain ⟨q', l', hq', hl', h₁, h₂⟩ := exists_neronTateHeight_eq_add Ω c
  obtain ⟨C, hC⟩ := HeightClass.mk_eq_mk_iff.mp (h₁.trans h.symm)
  obtain ⟨h₃, h₄⟩ := eq_zero_and_eq_zero_of_abs_add_le (φ := fun P : A.Points Ω ↦ 2 • P)
    (q := q' - q) (l := l' - l) (d := 4) (e := 2) (B := C) (by norm_num) (by norm_num)
    (by norm_num) (fun P ↦ by simp only [Pi.sub_apply, hq, hq']; ring)
    (fun P ↦ by simp only [Pi.sub_apply, hl, hl']; ring)
    (fun P ↦ by simpa only [Pi.sub_apply, Pi.add_apply, add_sub_add_comm] using hC P)
  rw [h₂, sub_eq_zero.mp h₃, sub_eq_zero.mp h₄]

/-! ### Symmetric and antisymmetric classes -/

/-- The Néron–Tate height of a symmetric class is the only Weil height that doubling multiplies by
`4`. -/
theorem neronTateHeight_eq_of_two_nsmul_eq_four_mul {c : LineBundleClass A.toScheme}
    {q : A.Points Ω → ℝ} (hq : ∀ P, q (2 • P) = 4 * q P)
    (h : HeightClass.mk q = A.weilHeight Ω (.ofMul c)) : A.neronTateHeight Ω c = q := by
  simpa using neronTateHeight_eq_add Ω (l := 0) hq (fun _ ↦ by simp) (by rwa [add_zero])

/-- The Néron–Tate height of an antisymmetric class is the only Weil height that doubling multiplies
by `2`. -/
theorem neronTateHeight_eq_of_two_nsmul_eq_two_mul {c : LineBundleClass A.toScheme}
    {l : A.Points Ω → ℝ} (hl : ∀ P, l (2 • P) = 2 * l P)
    (h : HeightClass.mk l = A.weilHeight Ω (.ofMul c)) : A.neronTateHeight Ω c = l := by
  simpa using neronTateHeight_eq_add Ω (q := 0) (fun _ ↦ by simp) hl (by rwa [zero_add])

/-- **The Néron–Tate height of a symmetric class** is the Tate limit of its Weil height along
`P ↦ 2 P`, with factor `4`. -/
theorem neronTateHeight_eq_tateLimit_of_symmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) :
    A.neronTateHeight Ω c =
      HeightClass.tateLimit (fun P : A.Points Ω ↦ 2 • P) 4 (A.weilHeight Ω (.ofMul c)) := by
  have h := pullback_two_nsmul_weilHeight_of_symmetric Ω hc
  exact neronTateHeight_eq_of_two_nsmul_eq_four_mul Ω
    (HeightClass.tateLimit_comp (by norm_num) h) (HeightClass.mk_tateLimit (by norm_num) h)

/-- **The Néron–Tate height of an antisymmetric class** is the Tate limit of its Weil height along
`P ↦ 2 P`, with factor `2`. -/
theorem neronTateHeight_eq_tateLimit_of_antisymmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c⁻¹) :
    A.neronTateHeight Ω c =
      HeightClass.tateLimit (fun P : A.Points Ω ↦ 2 • P) 2 (A.weilHeight Ω (.ofMul c)) := by
  have h := pullback_two_nsmul_weilHeight_of_antisymmetric Ω hc
  exact neronTateHeight_eq_of_two_nsmul_eq_two_mul Ω
    (HeightClass.tateLimit_comp (by norm_num) h) (HeightClass.mk_tateLimit (by norm_num) h)

/-! ### The value at the origin and additivity in the line bundle -/

/-- The Néron–Tate height vanishes at the origin. -/
@[simp]
theorem neronTateHeight_zero (c : LineBundleClass A.toScheme) :
    A.neronTateHeight Ω c 0 = 0 := by
  obtain ⟨q, l, hq, hl, -, h⟩ := exists_neronTateHeight_eq_add Ω c
  have hq₀ := hq 0
  have hl₀ := hl 0
  rw [smul_zero] at hq₀ hl₀
  rw [h, Pi.add_apply]
  linarith

/-- **Additivity of the Néron–Tate height in the line bundle**: `h^NT_(a b) = h^NT_a + h^NT_b`,
where the product of classes is the tensor product of line bundles. -/
@[simp]
theorem neronTateHeight_mul (a b : LineBundleClass A.toScheme) :
    A.neronTateHeight Ω (a * b) = A.neronTateHeight Ω a + A.neronTateHeight Ω b := by
  obtain ⟨q, l, hq, hl, h, h'⟩ := exists_neronTateHeight_eq_add Ω a
  obtain ⟨r, m, hr, hm, k, k'⟩ := exists_neronTateHeight_eq_add Ω b
  rw [h', k', add_add_add_comm]
  refine neronTateHeight_eq_add Ω (fun P ↦ ?_) (fun P ↦ ?_) ?_
  · simp only [Pi.add_apply, hq, hr, mul_add]
  · simp only [Pi.add_apply, hl, hm, mul_add]
  · rw [add_add_add_comm, ofMul_mul, map_add, ← h, ← k, HeightClass.mk,
      Submodule.Quotient.mk_add]

variable (A) in
/-- The Néron–Tate height as a homomorphism from the group of line-bundle classes on `A`, written
additively, to the real functions on `A(Ω)`. It lifts the homomorphism
`TauCeti.AlgebraicGeometry.AbelianVariety.weilHeight` to functions. -/
noncomputable def neronTateHeightHom :
    Additive (LineBundleClass A.toScheme) →+ (A.Points Ω → ℝ) :=
  AddMonoidHom.mk' (fun c ↦ A.neronTateHeight Ω c.toMul) fun a b ↦
    neronTateHeight_mul Ω a.toMul b.toMul

@[simp]
theorem neronTateHeightHom_apply (c : Additive (LineBundleClass A.toScheme)) :
    A.neronTateHeightHom Ω c = A.neronTateHeight Ω c.toMul :=
  (rfl)

/-- The Néron–Tate height of the structure sheaf is zero. -/
@[simp]
theorem neronTateHeight_one : A.neronTateHeight Ω 1 = 0 :=
  map_zero (A.neronTateHeightHom Ω)

/-- The Néron–Tate height of the dual line bundle is the negative of the Néron–Tate height. -/
@[simp]
theorem neronTateHeight_inv (c : LineBundleClass A.toScheme) :
    A.neronTateHeight Ω c⁻¹ = -A.neronTateHeight Ω c :=
  map_neg (A.neronTateHeightHom Ω) (.ofMul c)

@[simp]
theorem neronTateHeight_div (a b : LineBundleClass A.toScheme) :
    A.neronTateHeight Ω (a / b) = A.neronTateHeight Ω a - A.neronTateHeight Ω b :=
  map_sub (A.neronTateHeightHom Ω) (.ofMul a) (.ofMul b)

@[simp]
theorem neronTateHeight_pow (c : LineBundleClass A.toScheme) (n : ℕ) :
    A.neronTateHeight Ω (c ^ n) = n • A.neronTateHeight Ω c :=
  map_nsmul (A.neronTateHeightHom Ω) n (.ofMul c)

@[simp]
theorem neronTateHeight_zpow (c : LineBundleClass A.toScheme) (n : ℤ) :
    A.neronTateHeight Ω (c ^ n) = n • A.neronTateHeight Ω c :=
  map_zsmul (A.neronTateHeightHom Ω) n (.ofMul c)

/-- A class of finite order has Néron–Tate height zero. -/
theorem neronTateHeight_eq_zero_of_isOfFinOrder {c : LineBundleClass A.toScheme}
    (hc : IsOfFinOrder c) : A.neronTateHeight Ω c = 0 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hc
  have h' := neronTateHeight_pow Ω c n
  rw [h, neronTateHeight_one] at h'
  exact (smul_eq_zero.mp h'.symm).resolve_left hn.ne'

/-! ### Functoriality and multiplication by integers -/

/-- **Transport of the Néron–Tate height along a homomorphism of groups of points.** Let `A` and `B`
be abelian varieties, possibly over different base fields, and `e : A(Ω) → B(Ω')` a homomorphism of
groups. If the Weil height of `c` is `r` times the pullback along `e` of the Weil height of `d`, up
to bounded functions, then the same holds exactly for the Néron–Tate heights:
`h^NT_c(P) = r h^NT_d(e(P))`. -/
theorem neronTateHeight_eq_mul_of_weilHeight_eq_smul_pullback {K' : Type u} [Field K']
    [Height.GeneralizedGlobalField K'] {B : AbelianVariety K'} {Ω' : Type u} [Field Ω']
    [Algebra K' Ω'] [Algebra.IsAlgebraic K' Ω'] {c : LineBundleClass A.toScheme}
    {d : LineBundleClass B.toScheme} (e : A.Points Ω →+ B.Points Ω') {r : ℝ}
    (h : A.weilHeight Ω (.ofMul c) = r • HeightClass.pullback e (B.weilHeight Ω' (.ofMul d)))
    (P : A.Points Ω) : A.neronTateHeight Ω c P = r * B.neronTateHeight Ω' d (e P) := by
  obtain ⟨q, l, hq, hl, hd, hd'⟩ := exists_neronTateHeight_eq_add Ω' d
  have key := neronTateHeight_eq_add Ω (c := c) (q := r • (q ∘ e)) (l := r • (l ∘ e))
    (fun Q ↦ by simp only [Pi.smul_apply, Function.comp_apply, map_nsmul, hq, mul_smul_comm])
    (fun Q ↦ by simp only [Pi.smul_apply, Function.comp_apply, map_nsmul, hl, mul_smul_comm])
    (by rw [h, ← hd, HeightClass.pullback_mk, ← smul_add, ← Pi.add_comp,
      ← Submodule.Quotient.mk_smul])
  rw [key, hd']
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, mul_add]

/-- **Functoriality of the Néron–Tate height.** For a homomorphism `φ : A ⟶ B` of abelian varieties,
`h^NT_(φ^* c)(P) = h^NT_c(φ(P))`. -/
theorem neronTateHeight_pullback_toSchemeHom {B : AbelianVariety K} (φ : A ⟶ B)
    (c : LineBundleClass B.toScheme) :
    A.neronTateHeight Ω (LineBundleClass.pullback (Hom.toSchemeHom φ) c) =
      B.neronTateHeight Ω c ∘ Points.mapHom Ω φ := by
  funext P
  rw [neronTateHeight_eq_mul_of_weilHeight_eq_smul_pullback Ω (Points.mapHom Ω φ) (r := 1)
    (by rw [weilHeight_pullback_toSchemeHom, one_smul]) P, one_mul, Function.comp_apply]

open scoped Hom in
/-- The Néron–Tate height of `[-1]^* c` at `P` is the Néron–Tate height of `c` at `-P`. -/
@[simp]
theorem neronTateHeight_pullback_inv (c : LineBundleClass A.toScheme) (P : A.Points Ω) :
    A.neronTateHeight Ω (LineBundleClass.pullback ι[A.toOver].left c) P =
      A.neronTateHeight Ω c (-P) := by
  have h := congrFun (neronTateHeight_pullback_toSchemeHom Ω (𝟙 A)⁻¹ c) P
  rwa [Hom.toSchemeHom, Hom.toOverHom_inv, Hom.toOverHom_id,
    LineBundleClass.pullback_inv_point, Over.id_left, LineBundleClass.pullback_id,
    Function.comp_apply, Points.mapHom_inv, Points.mapHom_id] at h

/-- The Néron–Tate height of a symmetric class is an even function. -/
theorem neronTateHeight_neg_of_symmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) (P : A.Points Ω) :
    A.neronTateHeight Ω c (-P) = A.neronTateHeight Ω c P := by
  rw [← neronTateHeight_pullback_inv, hc]

/-- The Néron–Tate height of an antisymmetric class is an odd function. -/
theorem neronTateHeight_neg_of_antisymmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c⁻¹) (P : A.Points Ω) :
    A.neronTateHeight Ω c (-P) = -A.neronTateHeight Ω c P := by
  rw [← neronTateHeight_pullback_inv, hc, neronTateHeight_inv, Pi.neg_apply]

/-- **The Néron–Tate height of a symmetric class** satisfies `h^NT_c(n P) = n² h^NT_c(P)` for every
integer `n`. -/
theorem neronTateHeight_zsmul_of_symmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) (n : ℤ) (P : A.Points Ω) :
    A.neronTateHeight Ω c (n • P) = n ^ 2 * A.neronTateHeight Ω c P := by
  have h := congrFun (neronTateHeight_pullback_toSchemeHom Ω (mulBy A n) c) P
  rw [A.pullback_toSchemeHom_mulBy_of_symmetric hc, neronTateHeight_zpow] at h
  simpa using h.symm

/-- **The Néron–Tate height of an antisymmetric class** satisfies `h^NT_c(n P) = n h^NT_c(P)` for
every integer `n`. -/
theorem neronTateHeight_zsmul_of_antisymmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c⁻¹) (n : ℤ) (P : A.Points Ω) :
    A.neronTateHeight Ω c (n • P) = n * A.neronTateHeight Ω c P := by
  have h := congrFun (neronTateHeight_pullback_toSchemeHom Ω (mulBy A n) c) P
  rw [A.pullback_toSchemeHom_mulBy_of_antisymmetric hc, neronTateHeight_zpow] at h
  simpa using h.symm

end TauCeti.AlgebraicGeometry.AbelianVariety
