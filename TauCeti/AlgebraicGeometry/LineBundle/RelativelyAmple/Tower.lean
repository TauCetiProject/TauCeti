/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple

/-!
# Ample line bundles on towers of schemes

Let `⋯ ⟶ X 2 ⟶ X 1 ⟶ X 0` be a tower of schemes, for example an iterated bundle of Grassmannians,
with a line-bundle class `b` on `X 0` and a class `a i` on `X (i + 1)`, for every `i`, that is
relatively ample for `X (i + 1) ⟶ X i`. The product of the pullbacks of these classes to `X m` need
not be ample: the classes of the lower stages must be raised to high powers. This file shows that a
bound on the ratios of consecutive exponents is enough. If `b` is ample, then for every `m` there is
a constant `C` such that

`b ^ w 0 * a 0 ^ w 1 * ⋯ * a (m - 1) ^ w m`

is ample on `X m` for all exponents with `w m > 0` and `C * w (i + 1) ≤ w i` for `i < m`. The same
holds for relative ampleness over a quasi-compact base.

For the tower of Grassmannian bundles which resolves a Schubert variety in an affine Grassmannian,
and the determinants of the universal quotients, Bhatt and Scholze state this in the form
`w 0 ≫ w 1 ≫ ⋯ > 0`.

## Main results

Both are in the namespace `TauCeti.AlgebraicGeometry.LineBundleClass`.

* `exists_forall_isRelativelyAmple_pullback_pow_mul_prod`: the relative statement.
* `exists_forall_isAmple_pullback_pow_mul_prod`: the absolute statement.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemma 8.9.
* The Stacks Project, [Tag 0C4K](https://stacks.math.columbia.edu/tag/0C4K), for a tower of two
  morphisms.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- If consecutive exponents have ratio at least `C`, and the last ratio is at least `c`, then
`w i` is at least `c * C ^ (m - i) * w (m + 1)`. -/
private theorem mul_pow_mul_le {C c m : ℕ} {w : ℕ → ℕ} (hc : c * w (m + 1) ≤ w m)
    (hC : ∀ i < m, C * w (i + 1) ≤ w i) {i : ℕ} (hi : i ≤ m) :
    c * C ^ (m - i) * w (m + 1) ≤ w i := by
  induction hi using Nat.decreasingInduction with
  | self => simpa using hc
  | of_succ i hi ih =>
    calc c * C ^ (m - i) * w (m + 1) = C * (c * C ^ (m - (i + 1)) * w (m + 1)) := by
          rw [show m - i = m - (i + 1) + 1 by omega]; ring
      _ ≤ w i := (Nat.mul_le_mul_left C ih).trans (hC i hi)

variable (F : ℕᵒᵖ ⥤ Scheme.{u}) {b : LineBundleClass (F.obj (op 0))} {m : ℕ}
  {a : ∀ i : Fin m, LineBundleClass (F.obj (op (i + 1)))}

variable (b a) in
/-- The product `b ^ v 0 * a 0 ^ v 1 * ⋯ * a (m - 1) ^ v m` of pullbacks to the `m`-th stage. -/
private noncomputable abbrev weightedClass (v : ℕ → ℕ) : LineBundleClass (F.obj (op m)) :=
  pullback (F.map (homOfLE m.zero_le).op) b ^ v 0 *
    ∏ i : Fin m, pullback (F.map (homOfLE i.is_lt).op) (a i) ^ v (i + 1)

/-- The weighted product at stage `m + 1` is the pullback of the one at stage `m`, times a power of
the last class `a'`. -/
private theorem weightedClass_succ {a : ∀ i : Fin (m + 1), LineBundleClass (F.obj (op (i + 1)))}
    {a' : LineBundleClass (F.obj (op (m + 1)))} (ha' : a (Fin.last m) = a') (v : ℕ → ℕ) :
    weightedClass F b a v =
      pullback (F.map (homOfLE m.le_succ).op) (weightedClass F b (fun i ↦ a i.castSucc) v) *
        a' ^ v (m + 1) := by
  subst ha'
  simp only [weightedClass, Fin.prod_univ_castSucc, pullback_mul, pullback_prod, pullback_pow,
    pullback_comp, ← F.map_comp, ← op_comp, homOfLE_comp, Fin.val_castSucc, Fin.val_last,
    homOfLE_refl, op_id, F.map_id, pullback_id, mul_assoc]

/-- The weighted products are multiplicative in the exponents. -/
private theorem weightedClass_eq_pow_mul {n : ℕ} {v v' w : ℕ → ℕ}
    (h : ∀ i ≤ m, w i = v i * n + v' i) :
    weightedClass F b a w = weightedClass F b a v ^ n * weightedClass F b a v' := by
  simp only [weightedClass, mul_pow, ← Finset.prod_pow, ← pow_mul]
  rw [mul_mul_mul_comm, ← pow_add, ← Finset.prod_mul_distrib, h 0 m.zero_le]
  simp only [← pow_add]
  exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [h (i + 1) i.is_lt])

/-- **Weighted products of relatively ample classes on a tower.** Let `⋯ ⟶ F 1 ⟶ F 0 ⟶ T` be a tower
of schemes over a quasi-compact scheme `T`, let `b` be a line-bundle class on `F 0` relatively ample
over `T` and, for `i < m`, let `a i` be a class on `F (i + 1)` relatively ample over `F i`. Then
there is a constant `C` such that the product of the pullbacks to `F m` of `b ^ w 0` and of the
classes `a i ^ w (i + 1)`, for `i < m`, is relatively ample over `T` whenever `w m > 0` and
`C * w (i + 1) ≤ w i` for all `i < m`. -/
theorem exists_forall_isRelativelyAmple_pullback_pow_mul_prod {T : Scheme.{u}} [CompactSpace T]
    (g : F.obj (op 0) ⟶ T) (hb : b.IsRelativelyAmple g)
    (ha : ∀ i : Fin m, (a i).IsRelativelyAmple (F.map (homOfLE (Nat.le_succ i)).op)) :
    ∃ C : ℕ, ∀ w : ℕ → ℕ, 0 < w m → (∀ i < m, C * w (i + 1) ≤ w i) →
      (pullback (F.map (homOfLE m.zero_le).op) b ^ w 0 *
        ∏ i : Fin m, pullback (F.map (homOfLE i.is_lt).op) (a i) ^ w (i + 1)).IsRelativelyAmple
          (F.map (homOfLE m.zero_le).op ≫ g) := by
  induction m with
  | zero => exact ⟨0, fun w hw _ ↦ by simpa using hb.pow hw⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih fun i ↦ ha i.castSucc
    let a₀ (i : Fin m) := a i.castSucc
    let aₘ : LineBundleClass (F.obj (op (m + 1))) := a (Fin.last m)
    -- With the exponents `C ^ (m - i)` the product `B₀` on `F m` is relatively ample over `T`. So
    -- `aₘ * B₀ ^ c` is relatively ample over `T` for some `c`.
    have hB₀ := hC (fun i ↦ C ^ (m - i)) (by simp) fun i hi ↦ by
      rw [← pow_succ', show m - (i + 1) + 1 = m - i by omega]
    obtain ⟨c, hc⟩ :=
      ((ha (Fin.last m)).eventually_isRelativelyAmple_comp_mul_pullback_pow hB₀).exists
    -- For exponents `w` with ratios at least `C + c + 1`, the product is the `w (m + 1)`-st power
    -- of `aₘ * B₀ ^ c` times the product on `F m` with the exponents `v`.
    refine ⟨C + c + 1, fun w hw hwC ↦ ?_⟩
    have hwC' (i : ℕ) (hi : i < m) : C * w (i + 1) ≤ w i :=
      (Nat.mul_le_mul_right _ (by omega)).trans (hwC i (by omega))
    have hwc : (c + 1) * w (m + 1) ≤ w m :=
      (Nat.mul_le_mul_right _ (by omega)).trans (hwC m m.lt_succ_self)
    let v (i : ℕ) : ℕ := w i - c * C ^ (m - i) * w (m + 1)
    have hv := hC v (by simp only [v, Nat.sub_self, pow_zero, mul_one]; lia) fun i hi ↦ by
      simp only [v]
      rw [Nat.mul_sub, show C * (c * C ^ (m - (i + 1)) * w (m + 1)) =
        c * C ^ (m - (i + 1) + 1) * w (m + 1) by ring, show m - (i + 1) + 1 = m - i by omega]
      exact Nat.sub_le_sub_right (hwC' i hi) _
    have hwv : weightedClass F b a₀ w =
        weightedClass F b a₀ (fun i ↦ C ^ (m - i)) ^ (c * w (m + 1)) * weightedClass F b a₀ v :=
      weightedClass_eq_pow_mul F fun i hi ↦ by
        have := mul_pow_mul_le ((Nat.mul_le_mul_right _ c.le_succ).trans hwc) hwC' hi
        simp only [v]
        rw [show C ^ (m - i) * (c * w (m + 1)) = c * C ^ (m - i) * w (m + 1) by ring]
        omega
    have hprod : weightedClass F b a w =
        (aₘ * pullback (F.map (homOfLE m.le_succ).op)
          (weightedClass F b a₀ fun i ↦ C ^ (m - i)) ^ c) ^ w (m + 1) *
            pullback (F.map (homOfLE m.le_succ).op) (weightedClass F b a₀ v) := by
      rw [weightedClass_succ F (a' := aₘ) rfl, hwv, pullback_mul, pullback_pow, mul_pow, ← pow_mul,
        mul_comm _ (aₘ ^ _), mul_assoc]
    have key := (hc.pow hw).mul_pullback hv
    rw [← Category.assoc, ← F.map_comp, ← op_comp, homOfLE_comp] at key
    rwa [← weightedClass, hprod]

/-- **Weighted products of relatively ample classes on a tower, absolute version.** Let
`⋯ ⟶ F 1 ⟶ F 0` be a tower of schemes, let `b` be an ample line-bundle class on `F 0` and, for
`i < m`, let `a i` be a class on `F (i + 1)` relatively ample over `F i`. Then there is a constant
`C` such that the product of the pullbacks to `F m` of `b ^ w 0` and of the classes
`a i ^ w (i + 1)`, for `i < m`, is ample whenever `w m > 0` and `C * w (i + 1) ≤ w i` for all
`i < m`. If `F 0` is quasi-affine, one can take `b = 1`. -/
theorem exists_forall_isAmple_pullback_pow_mul_prod (hb : b.IsAmple)
    (ha : ∀ i : Fin m, (a i).IsRelativelyAmple (F.map (homOfLE (Nat.le_succ i)).op)) :
    ∃ C : ℕ, ∀ w : ℕ → ℕ, 0 < w m → (∀ i < m, C * w (i + 1) ≤ w i) →
      (pullback (F.map (homOfLE m.zero_le).op) b ^ w 0 *
        ∏ i : Fin m, pullback (F.map (homOfLE i.is_lt).op) (a i) ^ w (i + 1)).IsAmple := by
  obtain ⟨C, hC⟩ := exists_forall_isRelativelyAmple_pullback_pow_mul_prod F
    (terminal.from (F.obj (op 0))) (hb.isRelativelyAmple _) ha
  exact ⟨C, fun w hw hwC ↦ (hC w hw hwC).isAmple⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
