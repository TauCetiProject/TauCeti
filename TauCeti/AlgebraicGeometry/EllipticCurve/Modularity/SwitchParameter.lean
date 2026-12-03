/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.MarkedPoint
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard

/-!
# The parameters of the elliptic prime switch

Let `E` be a Weierstrass curve over a field `K` of characteristic other than `2` and `n` a natural
number. For `t ∈ K` with `Ψ₂Sq(t) ≠ 0` let `B_t = E.quadraticTwistAt t` be the quadratic twist of
`E` on which the abscissa `t` is rational, with its marked point `R_t`
(`E.quadraticTwistAtPoint`), and put `S_t = n R_t`. For `E : y² = h(x)` this is the twist
`h(t) y² = h(x)` with `R_t = (t, 1)`.

The *switch parameters* are the `t` with `Ψ₂Sq(t) ≠ 0` at which the five points
`O, R_t, -R_t, S_t, -S_t` of `B_t` are pairwise distinct (`WeierstrassCurve.switchParameterSet`).
These are the `K`-points of the open subset of the affine line over which the cyclic covers
`Y^m = f_t` of `B_t`, with `f_t` the function of divisor `(S_t) - (-S_t) - n(R_t) + n(-R_t)`, are
built. Since `R_t` is not the point at infinity, the conditions say exactly that `R_t` is killed by
none of `2n`, `n - 1` and `n + 1` (`mem_switchParameterSet_iff_nsmul_ne_zero`). The conditions
do not change under field extension (`algebraMap_mem_switchParameterSet_iff`), so for `F ⊇ K` the
switch parameters of `E⁄F` lying in `K` are those of `E`.

For `E` elliptic and `n ≥ 2` only finitely many `t` are excluded
(`finite_compl_switchParameterSet`), so over an infinite field there are infinitely many switch
parameters (`infinite_switchParameterSet`). Indeed over an algebraic closure, `R_t` becomes a point
of `E` of abscissa `t` (`quadraticTwistAtPointHom_quadraticTwistAtPoint`). If `R_t` is
killed by `N = 2n(n - 1)(n + 1) ≠ 0`, then `t` is the abscissa of a point of the finite group
`E[N]`; otherwise `t` is one of the at most three roots of `Ψ₂Sq`.

## Main definitions and results

* `WeierstrassCurve.switchParameterSet`: the switch parameters of `E` and `n`.
* `WeierstrassCurve.mem_switchParameterSet_iff_nsmul_ne_zero`: membership through the torsion of
  `R_t`.
* `WeierstrassCurve.algebraMap_mem_switchParameterSet_iff`: stability under field extension.
* `WeierstrassCurve.finite_compl_switchParameterSet`: for `E` elliptic and `n ≥ 2`, all but
  finitely many `t` are switch parameters.
* `WeierstrassCurve.infinite_switchParameterSet` and `WeierstrassCurve.nonempty_switchParameterSet`:
  over an infinite field there are infinitely many switch parameters.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 4 October 2026, §3,
  before Lemma 3.1, p. 5.
* B. V. Le Hung, *A geometric prime switch for elliptic curves over totally real and CM fields*,
  7 October 2026, §3.2, p. 6.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] (E : WeierstrassCurve K) (n : ℕ)

/-- **The switch parameters** of `E` and `n`: the `t ∈ K` with `Ψ₂Sq(t) ≠ 0` such that the five
points `O, R_t, -R_t, n R_t, -(n R_t)` of the twist `E.quadraticTwistAt t` are pairwise distinct,
where `R_t` is its marked point `E.quadraticTwistAtPoint`. For `E : y² = h(x)` the twist is
`h(t) y² = h(x)` and `R_t = (t, 1)`. -/
def switchParameterSet : Set K :=
  {t | ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
    [0, E.quadraticTwistAtPoint ht, -E.quadraticTwistAtPoint ht, n • E.quadraticTwistAtPoint ht,
      -(n • E.quadraticTwistAtPoint ht)].Nodup}

variable {E n}

/-- Unfolding `switchParameterSet`. -/
theorem mem_switchParameterSet_iff {t : K} :
    t ∈ E.switchParameterSet n ↔ ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
      [0, E.quadraticTwistAtPoint ht, -E.quadraticTwistAtPoint ht, n • E.quadraticTwistAtPoint ht,
        -(n • E.quadraticTwistAtPoint ht)].Nodup :=
  Iff.rfl

/-- In an additive group, the five elements `0, R, -R, n R, -(n R)` with `R ≠ 0` are pairwise
distinct exactly when `R` is killed by none of `2n`, `n - 1` and `n + 1`. -/
private theorem nodup_iff_nsmul_ne_zero {A : Type*} [AddCommGroup A] {R : A} (hR : R ≠ 0) :
    [0, R, -R, n • R, -(n • R)].Nodup ↔
      (2 * n) • R ≠ 0 ∧ (n - 1) • R ≠ 0 ∧ (n + 1) • R ≠ 0 := by
  rcases n with _ | m
  · simp
  have e₁ : (0 : A) = (m + 1) • R ↔ (m + 1) • R = 0 := eq_comm
  have e₂ : (0 : A) = -((m + 1) • R) ↔ (m + 1) • R = 0 := by rw [eq_comm, neg_eq_zero]
  have e₃ : R = -R ↔ 2 • R = 0 := by rw [eq_neg_iff_add_eq_zero, two_nsmul]
  have e₄ : R = (m + 1) • R ↔ m • R = 0 := by rw [succ_nsmul]; simp
  have e₅ : R = -((m + 1) • R) ↔ (m + 1 + 1) • R = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul']
  have e₆ : -R = (m + 1) • R ↔ (m + 1 + 1) • R = 0 := by rw [neg_eq_iff_eq_neg, e₅]
  have e₇ : -R = -((m + 1) • R) ↔ m • R = 0 := by rw [neg_inj, e₄]
  have e₈ : (m + 1) • R = -((m + 1) • R) ↔ (2 * (m + 1)) • R = 0 := by
    rw [eq_neg_iff_add_eq_zero, ← add_nsmul, two_mul]
  have h₁ : (m + 1) • R = 0 → (2 * (m + 1)) • R = 0 := fun h ↦ by
    rw [mul_nsmul', h, nsmul_zero]
  have h₂ : 2 • R = 0 → (2 * (m + 1)) • R = 0 := fun h ↦ by
    rw [mul_comm, mul_nsmul', h, nsmul_zero]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, Nat.add_sub_cancel, ne_eq,
    Ne.symm hR, zero_eq_neg, hR, not_false_eq_true, true_and]
  exact ⟨fun ⟨_, ⟨_, h, h'⟩, _, h''⟩ ↦ ⟨h'', h, h'⟩, fun ⟨h'', h, h'⟩ ↦
    ⟨⟨mt h₁ h'', mt h₁ h''⟩, ⟨mt h₂ h'', h, h'⟩, ⟨h', h⟩, h''⟩⟩

/-- **Membership through torsion**: `t` is a switch parameter exactly when `Ψ₂Sq(t) ≠ 0` and the
marked point `R_t` of the twist is killed by none of `2n`, `n - 1` and `n + 1`. -/
theorem mem_switchParameterSet_iff_nsmul_ne_zero {t : K} :
    t ∈ E.switchParameterSet n ↔ ∃ ht : E.Ψ₂Sq.eval t ≠ 0,
      (2 * n) • E.quadraticTwistAtPoint ht ≠ 0 ∧ (n - 1) • E.quadraticTwistAtPoint ht ≠ 0 ∧
        (n + 1) • E.quadraticTwistAtPoint ht ≠ 0 := by
  rw [mem_switchParameterSet_iff]
  exact exists_congr fun ht ↦ nodup_iff_nsmul_ne_zero (quadraticTwistAtPoint_ne_zero ht)

section BaseChange

variable {F : Type*} [Field F] [DecidableEq F] [Algebra K F]

omit [DecidableEq K] [NeZero (2 : K)] [DecidableEq F] in
private theorem eval_Ψ₂Sq_baseChange (t : K) :
    (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) = algebraMap K F (E.Ψ₂Sq.eval t) := by
  rw [WeierstrassCurve.baseChange, map_Ψ₂Sq, eval_map, eval₂_at_apply]

omit [DecidableEq K] [NeZero (2 : K)] [DecidableEq F] in
variable (E F) in
/-- `baseChange_quadraticTwistAt` stated on `map`, the codomain of `Affine.Point.mapAlong`. -/
private theorem map_quadraticTwistAt (t : K) :
    (E.quadraticTwistAt t).map (algebraMap K F) =
      (E.baseChange F).quadraticTwistAt (algebraMap K F t) :=
  E.baseChange_quadraticTwistAt t F

omit [NeZero (2 : K)] in
variable (E F) in
/-- Base change of the `K`-points of the twist at `t` to the `F`-points of the twist of `E⁄F` at
the image of `t`. -/
private noncomputable def quadraticTwistAtBaseChangeHom (t : K) :
    (E.quadraticTwistAt t).toAffine.Point →+
      ((E.baseChange F).quadraticTwistAt (algebraMap K F t)).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
      (map_quadraticTwistAt E F t)).toAddMonoidHom.comp
    (AddMonoidHom.mk' (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective)
      (Affine.Point.mapAlong_add _ _))

omit [NeZero (2 : K)] in
private theorem quadraticTwistAtBaseChangeHom_injective (t : K) :
    Function.Injective (quadraticTwistAtBaseChangeHom E F t) :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
    (map_quadraticTwistAt E F t)).injective.comp (Affine.Point.mapAlong_injective _ _)

private theorem quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint [NeZero (2 : F)] {t : K}
    (ht : E.Ψ₂Sq.eval t ≠ 0) (ht' : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0) :
    quadraticTwistAtBaseChangeHom E F t (E.quadraticTwistAtPoint ht) =
      (E.baseChange F).quadraticTwistAtPoint ht' := by
  have happly : quadraticTwistAtBaseChangeHom E F t (E.quadraticTwistAtPoint ht) =
      AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
        (map_quadraticTwistAt E F t)
        (Affine.Point.mapAlong (algebraMap K F) (algebraMap K F).injective
          (E.quadraticTwistAtPoint ht)) :=
    rfl
  rw [happly, quadraticTwistAtPoint_def, Affine.Point.mapAlong_some, AddEquiv.cast_apply,
    Affine.Point.cast_some (map_quadraticTwistAt E F t), quadraticTwistAtPoint_def,
    Affine.Point.some.injEq,
    eval_Ψ₂Sq_baseChange]
  simp only [map_mul, map_pow, map_ofNat, and_self]

/-- **Switch parameters are stable under field extension**: for a field `F` over `K`, the image of
`t` is a switch parameter of `E⁄F` exactly when `t` is one of `E`. -/
theorem algebraMap_mem_switchParameterSet_iff [NeZero (2 : F)] {t : K} :
    algebraMap K F t ∈ (E.baseChange F).switchParameterSet n ↔ t ∈ E.switchParameterSet n := by
  have hψ : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0 ↔ E.Ψ₂Sq.eval t ≠ 0 := by
    rw [eval_Ψ₂Sq_baseChange, ne_eq, map_eq_zero]
  have hR (ht : E.Ψ₂Sq.eval t ≠ 0) (ht' : (E.baseChange F).Ψ₂Sq.eval (algebraMap K F t) ≠ 0)
      (m : ℕ) :
      m • (E.baseChange F).quadraticTwistAtPoint ht' ≠ 0 ↔ m • E.quadraticTwistAtPoint ht ≠ 0 := by
    rw [← quadraticTwistAtBaseChangeHom_quadraticTwistAtPoint ht ht', ← map_nsmul,
      map_ne_zero_iff (quadraticTwistAtBaseChangeHom E F t)
        (quadraticTwistAtBaseChangeHom_injective t)]
  simp only [mem_switchParameterSet_iff_nsmul_ne_zero]
  exact ⟨fun ⟨ht', h⟩ ↦ ⟨hψ.mp ht', by simpa only [hR (hψ.mp ht') ht'] using h⟩,
    fun ⟨ht, h⟩ ↦ ⟨hψ.mpr ht, by simpa only [hR ht (hψ.mpr ht)] using h⟩⟩

end BaseChange

/-- The parameters at which the marked point is killed by a fixed positive integer `N` have
finitely many abscissas: over an algebraic closure the marked point becomes a point of `E[N]` of
abscissa `t`. -/
private theorem finite_setOf_nsmul_quadraticTwistAtPoint_eq_zero [E.IsElliptic] {N : ℕ}
    (hN : N ≠ 0) :
    {t : K | ∃ ht : E.Ψ₂Sq.eval t ≠ 0, N • E.quadraticTwistAtPoint ht = 0}.Finite := by
  classical
  have hT := (E.baseChange (AlgebraicClosure K)).finite_torsionBy (n := (N : ℤ))
    (by exact_mod_cast hN)
  refine (((Set.toFinite ((AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure K)).toAffine.Point
    (N : ℤ) : Set (E.baseChange (AlgebraicClosure K)).toAffine.Point))).image
      Affine.Point.xCoord).preimage
    (algebraMap K (AlgebraicClosure K)).injective.injOn).subset ?_
  rintro t ⟨ht, htor⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) (E.Ψ₂Sq.eval t)) two_pos
  refine ⟨E.quadraticTwistAtPointHom t ht hs (E.quadraticTwistAtPoint ht),
    AddSubgroup.torsionBy.nsmul_iff.mpr ?_, ?_⟩
  · rw [← map_nsmul, htor, map_zero]
  · rw [quadraticTwistAtPointHom_quadraticTwistAtPoint ht hs, Affine.Point.xCoord_some]

/-- **All but finitely many `t` are switch parameters**, for `E` elliptic and `n ≥ 2`. -/
theorem finite_compl_switchParameterSet [E.IsElliptic] (hn : 2 ≤ n) :
    (E.switchParameterSet n)ᶜ.Finite := by
  have hN : 2 * n * (n - 1) * (n + 1) ≠ 0 := by
    have : n - 1 ≠ 0 := by omega
    positivity
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero two_ne_zero two_ne_zero
  refine ((Polynomial.finite_setOfPred_isRoot (E.Ψ₂Sq_ne_zero h4)).union
    (finite_setOf_nsmul_quadraticTwistAtPoint_eq_zero (E := E) hN)).subset ?_
  intro t ht
  simp only [Set.mem_compl_iff, mem_switchParameterSet_iff_nsmul_ne_zero, not_exists,
    not_and_or, not_not] at ht
  by_cases hψ : E.Ψ₂Sq.eval t = 0
  · exact Or.inl hψ
  · refine Or.inr ⟨hψ, ?_⟩
    rcases ht hψ with h | h | h
    · rw [mul_assoc, mul_nsmul, h, nsmul_zero]
    · rw [mul_comm (2 * n), mul_assoc, mul_nsmul, h, nsmul_zero]
    · rw [mul_nsmul', h, nsmul_zero]

/-- **There are infinitely many switch parameters** over an infinite field, for `E` elliptic and
`n ≥ 2`. -/
theorem infinite_switchParameterSet [Infinite K] [E.IsElliptic] (hn : 2 ≤ n) :
    (E.switchParameterSet n).Infinite := by
  simpa using (finite_compl_switchParameterSet hn).infinite_compl

/-- **Switch parameters exist** over an infinite field, for `E` elliptic and `n ≥ 2`. -/
theorem nonempty_switchParameterSet [Infinite K] [E.IsElliptic] (hn : 2 ≤ n) :
    (E.switchParameterSet n).Nonempty :=
  (infinite_switchParameterSet hn).nonempty

end WeierstrassCurve
