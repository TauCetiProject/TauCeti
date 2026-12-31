/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.ChowGroup

/-!
# Powers of the first Chern class

Let `X` be a scheme locally of finite type over a field `κ` and `L` a line bundle on `X`. Iterating
`c₁(L) ∩ - : CH_{m+1}(X) →+ CH_m(X)` gives the operation

`c₁(L)^i ∩ - : CH_m(X) →+ CH_{m-i}(X)`,

which is the operation on Chow groups of the projective bundle formula and of the Segre classes
`s_i(E) ∩ α = p_* (c₁(𝒪(1))^{e+i} ∩ p^* α)` (Fulton, *Intersection Theory*, §3.1). The dimensions
`m - i` and `(m - (i + 1)) + 1` are identified by `Chow.ChowGroup.congr`.

## Main declarations

* `Chow.c1Pow κ a i`: the operation `c₁(L)^i ∩ - : CH_m(X) →+ CH_{m-i}(X)`, with `Chow.c1Pow_zero`,
  `Chow.c1Pow_succ` and `Chow.c1Pow_congr`;
* `Chow.c1Pow_c1Pow`: `c₁(L)^j ∩ (c₁(L)^i ∩ α) = c₁(L)^{i+j} ∩ α`, and `Chow.c1Pow_c1`:
  `c₁(L)^i ∩ -` commutes with `c₁(M) ∩ -`;
* `Chow.properPushforward_c1Pow`: the projection formula
  `f_* (c₁(f^* L)^i ∩ α) = c₁(L)^i ∩ f_* α` for proper `f`;
* `Chow.flatPullback_c1Pow`: the compatibility `f^* (c₁(L)^i ∩ α) = c₁(f^* L)^i ∩ f^* α` for flat
  `f` of pure relative dimension.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §§2.5 and 3.1.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (κ : Type u) [Field κ]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

/-- **Powers of the first Chern class**: the operation `c₁(L)^i ∩ - : CH_m(X) →+ CH_{m-i}(X)` of a
line bundle class on a scheme locally of finite type over a field, the `i`-fold iterate of
`Chow.c1` (Fulton, *Intersection Theory*, §2.5). -/
noncomputable def c1Pow (a : LineBundleClass X) : (i : ℕ) → {m : ℤ} →
    ChowGroup X m →+ ChowGroup X (m - i)
  | 0, _ => (ChowGroup.congr (by simp)).toAddMonoidHom
  | i + 1, m => (c1 κ (m - (i + 1 : ℕ)) a).comp
      ((ChowGroup.congr (by push_cast; ring)).toAddMonoidHom.comp (c1Pow a i (m := m)))

/-- `c₁(L)^0 ∩ -` is the identity, up to the identification of `CH_m(X)` with `CH_{m-0}(X)`. This
is not a simp lemma: `simp` rewrites the cast `((0 : ℕ) : ℤ)` in the dimension `m - 0` of its
left-hand side. -/
theorem c1Pow_zero (a : LineBundleClass X) {m : ℤ} (α : ChowGroup X m) :
    c1Pow κ a 0 α = ChowGroup.congr (by simp) α :=
  (rfl)

/-- `c₁(L)^{i+1} ∩ α = c₁(L) ∩ (c₁(L)^i ∩ α)`. -/
theorem c1Pow_succ (a : LineBundleClass X) (i : ℕ) {m : ℤ} (α : ChowGroup X m) :
    c1Pow κ a (i + 1) α =
      c1 κ (m - (i + 1 : ℕ)) a (ChowGroup.congr (by push_cast; ring) (c1Pow κ a i α)) :=
  (rfl)

/-- `c₁(L)^1 ∩ -` is `c₁(L) ∩ -`. -/
theorem c1Pow_one (a : LineBundleClass X) {m : ℤ} (α : ChowGroup X m) :
    c1Pow κ a 1 α = c1 κ (m - (1 : ℕ)) a (ChowGroup.congr (by push_cast; ring) α) := by
  rw [c1Pow_succ, c1Pow_zero, ChowGroup.congr_congr]

/-- `c₁(L)^i ∩ -` commutes with the identification `Chow.ChowGroup.congr` of Chow groups in equal
dimensions. -/
@[simp]
theorem c1Pow_congr (a : LineBundleClass X) (i : ℕ) {m m' : ℤ} (h : m = m') (α : ChowGroup X m) :
    c1Pow κ a i (ChowGroup.congr h α) = ChowGroup.congr (by rw [h]) (c1Pow κ a i α) := by
  subst h
  simp

/-- **Composition of powers of the first Chern class**:
`c₁(L)^j ∩ (c₁(L)^i ∩ α) = c₁(L)^{i+j} ∩ α`. -/
theorem c1Pow_c1Pow (a : LineBundleClass X) (i j : ℕ) {m : ℤ} (α : ChowGroup X m) :
    c1Pow κ a j (c1Pow κ a i α) = ChowGroup.congr (by push_cast; ring) (c1Pow κ a (i + j) α) := by
  -- The closing `rfl`s unfold `i + 0` to `i` and `i + (j + 1)` to `i + j + 1`, as `c1Pow_succ`
  -- needs.
  induction j with
  | zero => rw [c1Pow_zero]; rfl
  | succ j ih =>
    -- Route the identification in front of `c₁(L) ∩ -` through `CH_{(m-(i+j+1))+1}(X)`, so that
    -- `Chow.c1_congr` moves it past `c₁(L) ∩ -`.
    have h : m - (i + j : ℕ) = m - (i + j + 1 : ℕ) + 1 := by push_cast; ring
    rw [c1Pow_succ, ih, ChowGroup.congr_congr,
      ← ChowGroup.congr_congr h (by push_cast; ring), c1_congr]
    rfl

/-- `c₁(L)^i ∩ -` commutes with `c₁(M) ∩ -`: `c₁(L)^i ∩ (c₁(M) ∩ α) = c₁(M) ∩ (c₁(L)^i ∩ α)`. -/
theorem c1Pow_c1 (a b : LineBundleClass X) (i : ℕ) {m : ℤ} (α : ChowGroup X (m + 1)) :
    c1Pow κ a i (c1 κ m b α) = c1 κ (m - i) b (ChowGroup.congr (by ring) (c1Pow κ a i α)) := by
  induction i with
  | zero => rw [c1Pow_zero, c1Pow_zero, ChowGroup.congr_congr, c1_congr]
  | succ i ih =>
    rw [c1Pow_succ, c1Pow_succ, ih,
      ← c1_congr κ (k' := m - (i + 1 : ℕ) + 1) (by push_cast; ring),
      ← c1_congr κ (k' := m - (i + 1 : ℕ) + 1) (by push_cast; ring), c1_comm,
      ChowGroup.congr_congr, ChowGroup.congr_congr]

/-- **The projection formula for powers of the first Chern class**: for a proper morphism
`f : X ⟶ Y` of schemes locally of finite type over a field,
`f_* (c₁(f^* L)^i ∩ α) = c₁(L)^i ∩ f_* α` (Fulton, *Intersection Theory*, Proposition 2.5 (c)). -/
theorem properPushforward_c1Pow {Y : Scheme.{u}} [IsLocallyNoetherian Y] [Y.Over (Spec (.of κ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [f.IsOver (Spec (.of κ))] [IsProper f]
    (a : LineBundleClass Y) (i : ℕ) {m : ℤ} (α : ChowGroup X m) :
    ChowGroup.properPushforward κ f (c1Pow κ (LineBundleClass.pullback f a) i α) =
      c1Pow κ a i (ChowGroup.properPushforward κ f α) := by
  induction i with
  | zero => rw [c1Pow_zero, c1Pow_zero, ChowGroup.properPushforward_congr]
  | succ i ih =>
    rw [c1Pow_succ, c1Pow_succ, properPushforward_c1, ChowGroup.properPushforward_congr, ih]

/-- **Flat pullback of powers of the first Chern class**: for a flat morphism `f : X ⟶ Y` of pure
relative dimension `n` between schemes locally of finite type over a field,
`f^* (c₁(L)^i ∩ α) = c₁(f^* L)^i ∩ f^* α` (Fulton, *Intersection Theory*, Proposition 2.5 (d)). -/
theorem flatPullback_c1Pow {Y : Scheme.{u}} [IsLocallyNoetherian Y] [Y.Over (Spec (.of κ))]
    [LocallyOfFiniteType (Y ↘ Spec (.of κ))] (f : X ⟶ Y) [Flat f] [f.IsOver (Spec (.of κ))]
    (n : ℕ) [PureRelativeDimension n f] (a : LineBundleClass Y) (i : ℕ) {m : ℤ}
    (α : ChowGroup Y m) :
    ChowGroup.flatPullback κ f n (c1Pow κ a i α) =
      ChowGroup.congr (add_sub_right_comm m n i)
        (c1Pow κ (LineBundleClass.pullback f a) i (ChowGroup.flatPullback κ f n α)) := by
  induction i with
  | zero =>
    rw [c1Pow_zero, c1Pow_zero, ChowGroup.flatPullback_congr, ChowGroup.congr_congr]
  | succ i ih =>
    -- Route the identification in front of `c₁(f^* L) ∩ -` through `CH_{(m+n-(i+1))+1}(X)`, so
    -- that `Chow.c1_congr` moves it past `c₁(f^* L) ∩ -`.
    have h : m + n - (i + 1 : ℕ) + 1 = m - (i + 1 : ℕ) + n + 1 := by ring
    rw [c1Pow_succ, c1Pow_succ, flatPullback_c1, ChowGroup.flatPullback_congr, ih,
      ChowGroup.congr_congr, ChowGroup.congr_congr, ← ChowGroup.congr_congr _ h, c1_congr]

end TauCeti.AlgebraicGeometry.Chow
