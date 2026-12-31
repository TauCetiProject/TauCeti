/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LineBundle.AbelianVariety
public import TauCeti.NumberTheory.Height.TateLimit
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
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_add`: `h^NT_c` is the only Weil
  height of `c` that is a sum of a function that doubling multiplies by `4` and one that it
  multiplies by `2`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_tateLimit_of_symmetric` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.neronTateHeight_eq_tateLimit_of_antisymmetric`: for
  symmetric and antisymmetric classes, `h^NT_c` is a single Tate limit.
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

omit [Height.GeneralizedGlobalField K] in
/-- The quotient of a class by its pullback along `[-1]` is antisymmetric. -/
private theorem pullback_inv_left_div (c : LineBundleClass A.toScheme) :
    LineBundleClass.pullback ι[A.toOver].left (c / LineBundleClass.pullback ι[A.toOver].left c) =
      (c / LineBundleClass.pullback ι[A.toOver].left c)⁻¹ := by
  rw [div_eq_mul_inv, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_comp, ← Over.comp_left, GrpObj.inv_comp_inv, Over.id_left,
    LineBundleClass.pullback_id, mul_inv_rev, inv_inv]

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

/-- The Néron–Tate height is a Weil height of `c`, with parts of scaling factor `4` and `2`. -/
private theorem exists_neronTateHeight_eq_add (c : LineBundleClass A.toScheme) :
    ∃ q l : A.Points Ω → ℝ, (∀ P, q (2 • P) = 4 * q P) ∧ (∀ P, l (2 • P) = 2 * l P) ∧
      HeightClass.mk (q + l) = A.weilHeight Ω (.ofMul c) ∧ A.neronTateHeight Ω c = q + l := by
  have hq := pullback_two_nsmul_weilHeight_of_symmetric Ω
    (LineBundleClass.pullback_inv_left_mul_pullback_inv_left c)
  have hl := pullback_two_nsmul_weilHeight_of_antisymmetric Ω (pullback_inv_left_div c)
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
  · rw [← smul_add]
    refine ((Submodule.Quotient.mk_smul _ _ _).trans
      (congrArg _ ((Submodule.Quotient.mk_add _).trans
        (congrArg₂ (· + ·) (HeightClass.mk_tateLimit (by norm_num) hq)
          (HeightClass.mk_tateLimit (by norm_num) hl))))).trans ?_
    rw [← map_add, ← ofMul_mul, mul_mul_div_cancel, ← pow_two, ofMul_pow, map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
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

/-- **The Néron–Tate height of a symmetric class** satisfies `h^NT_c(n P) = n² h^NT_c(P)` for every
integer `n`. -/
theorem neronTateHeight_zsmul_of_symmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c) (n : ℤ) (P : A.Points Ω) :
    A.neronTateHeight Ω c (n • P) = n ^ 2 * A.neronTateHeight Ω c P := by
  refine HeightClass.comp_eq_mul_of_pullback_mk_eq_smul (φ := fun Q : A.Points Ω ↦ 2 • Q)
    (ψ := fun Q ↦ n • Q) (d := 4) (by norm_num) (fun Q ↦ ?_) (fun Q ↦ smul_comm n 2 Q)
    (by rw [mk_neronTateHeight, pullback_zsmul_weilHeight_of_symmetric Ω hc]) P
  rw [neronTateHeight_eq_tateLimit_of_symmetric Ω hc]
  exact HeightClass.tateLimit_comp (by norm_num)
    (pullback_two_nsmul_weilHeight_of_symmetric Ω hc) Q

/-- **The Néron–Tate height of an antisymmetric class** satisfies `h^NT_c(n P) = n h^NT_c(P)` for
every integer `n`. -/
theorem neronTateHeight_zsmul_of_antisymmetric {c : LineBundleClass A.toScheme}
    (hc : LineBundleClass.pullback ι[A.toOver].left c = c⁻¹) (n : ℤ) (P : A.Points Ω) :
    A.neronTateHeight Ω c (n • P) = n * A.neronTateHeight Ω c P := by
  refine HeightClass.comp_eq_mul_of_pullback_mk_eq_smul (φ := fun Q : A.Points Ω ↦ 2 • Q)
    (ψ := fun Q ↦ n • Q) (d := 2) (by norm_num) (fun Q ↦ ?_) (fun Q ↦ smul_comm n 2 Q)
    (by rw [mk_neronTateHeight, pullback_zsmul_weilHeight_of_antisymmetric Ω hc]) P
  rw [neronTateHeight_eq_tateLimit_of_antisymmetric Ω hc]
  exact HeightClass.tateLimit_comp (by norm_num)
    (pullback_two_nsmul_weilHeight_of_antisymmetric Ω hc) Q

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
  · rw [add_add_add_comm, ofMul_mul, map_add, ← h, ← k]
    exact Submodule.Quotient.mk_add _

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

end TauCeti.AlgebraicGeometry.AbelianVariety
