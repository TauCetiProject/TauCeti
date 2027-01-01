/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.FiniteFactor
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.VirtualDimension
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Recurrence
import TauCeti.Data.ENat.Monoid
import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Iwahori

/-!
# Universal dimension advantage for `GL_n`

Let `X_w(b)` be the affine Deligne–Lusztig loci of `GL_(n+1)` in the Witt vector affine flag variety
over a field `k`, for `w` in the Iwahori–Weyl group. Write `ℓ` for the length and `η(w)` for the
finite factor of `w` (`RootPairing.Base.finiteFactor`). The group is split, so the Frobenius does
not occur in the finite factor. The element `w` has *dimension advantage* over `v`, written `w ⇒ v`,
if for every `b` such that `X_v(b)` is nonempty, `X_w(b)` is nonempty and

`dim X_w(b) - dim X_v(b) ≥ (ℓ(w) + ℓ(η(w)) - ℓ(v) - ℓ(η(v))) / 2`.

The right side is the difference `d_w(b) - d_v(b)` of the virtual dimensions
(`RootPairing.Base.virtualDimension_sub_virtualDimension`), so `w ⇒ v` says that `dim X_w - d_w` is
at least `dim X_v - d_v`. This relation carries lower bounds for the dimension from `v` to `w`.

The dimension is an element of `WithBot ℕ∞`, and it is `⊥` for the empty locus. In the definition
all terms are moved to the side where they occur with a positive sign, so that `⊥` is never
subtracted.

## Main definitions

* `TauCeti.ADLV.HasDimensionAdvantage`: the relation `w ⇒ v`.

## Main results

* `TauCeti.ADLV.hasDimensionAdvantage_iff_forall_ne_bot`,
  `TauCeti.ADLV.hasDimensionAdvantage_iff_forall_exists_div_two_le_sub` and
  `TauCeti.ADLV.hasDimensionAdvantage_iff_forall_exists_sub_virtualDimension_le`: the relation as an
  implication between nonempty loci, with the rational difference, and with the virtual dimension.
* `TauCeti.ADLV.HasDimensionAdvantage.refl` and `TauCeti.ADLV.HasDimensionAdvantage.trans`:
  **dimension advantage is a preorder.**
* `TauCeti.ADLV.HasDimensionAdvantage.two_mul_dimension_add_eq`: if `w ⇒ v` and `v ⇒ w`, then the
  dimensions differ by the difference of the virtual dimensions.
* `TauCeti.ADLV.hasDimensionAdvantage_of_twistedReduces`: **if `w` reduces to `v` by conjugations
  with simple reflections of the affine Weyl group that do not increase the length, and
  `ℓ(η(w)) ≤ ℓ(η(v))`, then `w ⇒ v`.** The case of one conjugation is
  `TauCeti.ADLV.hasDimensionAdvantage_self_affineSimpleReflection_mul_mul_affineSimpleReflection`.
* `TauCeti.ADLV.hasDimensionAdvantage_self_affineSimpleReflection_mul`: if `ℓ(s w s) < ℓ(w)` for a
  simple reflection `s` of the affine Weyl group, and `ℓ(η(w)) ≤ ℓ(η(s w)) + 1`, then `w ⇒ s w`.
* `TauCeti.ADLV.hasDimensionAdvantage_inr_mul_inl_mul_inr`: `x t_a y` and `y x t_a` have advantage
  over each other, if `a` is decreasing, no inversion of `y⁻¹` is orthogonal to `a`, and
  `ℓ(y x) + ℓ(y) = ℓ(x)`.
* `TauCeti.ADLV.hasDimensionAdvantage_inr_mul_mul_inl`: `u x t_a ⇒ x t_a`, if `a` is decreasing,
  `u` is a product of adjacent transpositions that do not fix `a`, and `ℓ(u x) = ℓ(u) + ℓ(x)`.
  In this case `dim X_{x t_a}(b) + ℓ(u) ≤ dim X_{u x t_a}(b)`
  (`TauCeti.ADLV.dimension_add_length_le_dimension_wittIwahoriLocus_inr_mul_mul_inl`).
* `TauCeti.ADLV.length_le_dimension_wittIwahoriLocus_inr_mul_inl`: `ℓ(u) ≤ dim X_{u t_a}(t_a)` for
  the same `a` and `u`. The left side is the virtual dimension.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §3.3.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, Corollary 2.5.3.
-/

public section

open Equiv Matrix RootPairing RootPairing.Base SemidirectProduct TauCeti.AffineGrassmannian
  TauCeti.FunctorOfPoints.Perfect TauCeti.GeneralLinear

namespace TauCeti.ADLV

universe w u

variable {n : ℕ} [DecidableEq (diagonalRootDatum.{0} (n + 1)).rationalRootSystem.Component]

/-- The Iwahori–Weyl group of `GL_(n+1)` in the coordinates `ℤ ^ (n + 1) ⋊ S_(n + 1)`. -/
local notation "𝒲" =>
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))
/-- The root datum of `GL_(n+1)`. -/
local notation "𝒫" => (diagonalRootDatum (n + 1) :
  RootDatum _ ((ULift (Fin (n + 1)) : Type) →₀ ℤ) ((ULift (Fin (n + 1)) : Type) → ℤ))
/-- The standard base. -/
local notation "Δ" => (diagonalRootBase n : RootPairing.Base 𝒫)
/-- The identification of the Iwahori–Weyl group with the group of the root datum. -/
local notation "ℰ" => (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) :
  𝒲 ≃* RootPairing.extendedAffineWeylGroup 𝒫)
/-- The length of an element of the Iwahori–Weyl group. -/
local notation "ℓ(" w ")" => RootPairing.Base.iwahoriWeylLength Δ (ℰ w)
/-- The length of the finite factor of an element of the Iwahori–Weyl group. -/
local notation "ℓη(" w ")" =>
  Set.ncard (inversions 𝒫 Δ (RootPairing.Base.finiteFactor Δ 1 (ℰ w)))
/-- The Coxeter length of a permutation. -/
local notation "len" => CoxeterSystem.length (permCoxeterSystem (n + 1))

/-! ### The relation -/

section Relation

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {k : Type u} [Field k]
  {w v z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

variable (p r k w v) in
/-- **Universal dimension advantage** `w ⇒ v` of elements of the Iwahori–Weyl group of `GL_(n+1)`,
over the field `k` and for the `r`-th power `σ` of the Frobenius. For every `b` such that `X_v(b)`
is nonempty, `X_w(b)` is nonempty and

`dim X_w(b) - dim X_v(b) ≥ (ℓ(w) + ℓ(η(w)) - ℓ(v) - ℓ(η(v))) / 2`,

where `η` is the finite factor. The definition is the inequality in `WithBot ℕ∞` without subtraction
and division. The empty locus has dimension `⊥`, so the inequality holds if `X_v(b)` is empty, and
it implies that `X_w(b)` is nonempty if `X_v(b)` is nonempty
(`TauCeti.ADLV.hasDimensionAdvantage_iff_forall_ne_bot`). -/
def HasDimensionAdvantage : Prop :=
  ∀ b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k)),
    2 * dimension (wittIwahoriLocus.{w} r b v).toFunctor + (ℓ(w) + ℓη(w) : ℕ) ≤
      2 * dimension (wittIwahoriLocus.{w} r b w).toFunctor + (ℓ(v) + ℓη(v) : ℕ)

/-- Unfolding `TauCeti.ADLV.HasDimensionAdvantage`. -/
theorem hasDimensionAdvantage_iff : HasDimensionAdvantage.{w} p r k w v ↔
    ∀ b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k)),
      2 * dimension (wittIwahoriLocus.{w} r b v).toFunctor + (ℓ(w) + ℓη(w) : ℕ) ≤
        2 * dimension (wittIwahoriLocus.{w} r b w).toFunctor + (ℓ(v) + ℓη(v) : ℕ) :=
  Iff.rfl

/-- **Dimension advantage in terms of natural numbers**: `w ⇒ v` if and only if for every `b` and
every natural number `d ≤ dim X_v(b)` there is a natural number `d' ≤ dim X_w(b)` with
`2 d + ℓ(w) + ℓ(η(w)) ≤ 2 d' + ℓ(v) + ℓ(η(v))`. -/
theorem hasDimensionAdvantage_iff_forall_exists_natCast_le :
    HasDimensionAdvantage.{w} p r k w v ↔
      ∀ (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))) (d : ℕ),
        (d : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b v).toFunctor →
          ∃ d' : ℕ, (d' : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ∧
            2 * d + (ℓ(w) + ℓη(w)) ≤ 2 * d' + (ℓ(v) + ℓη(v)) :=
  forall_congr' fun _ ↦ ENat.WithBot.natCast_mul_add_natCast_le_iff two_ne_zero

/-- **Dimension advantage as an implication**: `w ⇒ v` if and only if for every `b` such that
`X_v(b)` is nonempty, `X_w(b)` is nonempty and
`2 dim X_v(b) + ℓ(w) + ℓ(η(w)) ≤ 2 dim X_w(b) + ℓ(v) + ℓ(η(v))`. There is no condition on `X_w(b)`
if `X_v(b)` is empty. -/
theorem hasDimensionAdvantage_iff_forall_ne_bot :
    HasDimensionAdvantage.{w} p r k w v ↔
      ∀ b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k)),
        dimension (wittIwahoriLocus.{w} r b v).toFunctor ≠ ⊥ →
          dimension (wittIwahoriLocus.{w} r b w).toFunctor ≠ ⊥ ∧
            2 * dimension (wittIwahoriLocus.{w} r b v).toFunctor + (ℓ(w) + ℓη(w) : ℕ) ≤
              2 * dimension (wittIwahoriLocus.{w} r b w).toFunctor + (ℓ(v) + ℓη(v) : ℕ) := by
  refine ⟨fun h b hv ↦ ⟨fun hw ↦ ?_, h b⟩, fun h b ↦ ?_⟩
  · have hb := h b
    rw [hw, WithBot.mul_bot two_ne_zero, WithBot.bot_add, le_bot_iff, WithBot.add_eq_bot] at hb
    simp [WithBot.mul_eq_bot_iff, hv] at hb
  · by_cases hv : dimension (wittIwahoriLocus.{w} r b v).toFunctor = ⊥
    · rw [hv, WithBot.mul_bot two_ne_zero, WithBot.bot_add]
      exact bot_le
    · exact (h b hv).2

/-- **Dimension advantage in terms of the rational difference**: `w ⇒ v` if and only if for every
`b` and every natural number `d ≤ dim X_v(b)` there is a natural number `d' ≤ dim X_w(b)` with
`(ℓ(w) + ℓ(η(w)) - ℓ(v) - ℓ(η(v))) / 2 ≤ d' - d`. -/
theorem hasDimensionAdvantage_iff_forall_exists_div_two_le_sub :
    HasDimensionAdvantage.{w} p r k w v ↔
      ∀ (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))) (d : ℕ),
        (d : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b v).toFunctor →
          ∃ d' : ℕ, (d' : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ∧
            (ℓ(w) + ℓη(w) - ℓ(v) - ℓη(v) : ℚ) / 2 ≤ d' - d := by
  rw [hasDimensionAdvantage_iff_forall_exists_natCast_le]
  refine forall₃_congr fun _ d _ ↦ exists_congr fun d' ↦ and_congr_right fun _ ↦ ?_
  rw [div_le_iff₀ two_pos, ← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- **Dimension advantage in terms of the virtual dimension.** Choose an element `x b` of the
Iwahori–Weyl group for every `b`, for example a straight element representing the class of `b`. Then
`w ⇒ v` if and only if the difference of the dimension and the virtual dimension for `w` is at least
that for `v`, in the following sense: for every `b` and every natural number `d ≤ dim X_v(b)` there
is a natural number `d' ≤ dim X_w(b)` with `d - d_v(x b) ≤ d' - d_w(x b)`. The choice of `x` does
not matter, because the difference of the virtual dimensions does not depend on it. -/
theorem hasDimensionAdvantage_iff_forall_exists_sub_virtualDimension_le
    (x : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k)) →
      (𝒫).extendedAffineWeylGroup) :
    HasDimensionAdvantage.{w} p r k w v ↔
      ∀ (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))) (d : ℕ),
        (d : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b v).toFunctor →
          ∃ d' : ℕ, (d' : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ∧
            d - (Δ).virtualDimension 1 (ℰ v) (x b) ≤
              d' - (Δ).virtualDimension 1 (ℰ w) (x b) := by
  rw [hasDimensionAdvantage_iff_forall_exists_div_two_le_sub]
  refine forall₃_congr fun b d _ ↦ exists_congr fun d' ↦ and_congr_right fun _ ↦ ?_
  rw [← (Δ).virtualDimension_sub_virtualDimension 1 (ℰ w) (x b) (ℰ v)]
  constructor <;> intro h <;> linarith

namespace HasDimensionAdvantage

/-- Every element has advantage over itself, whether or not the loci are empty. -/
@[refl]
protected theorem refl (w : 𝒲) : HasDimensionAdvantage.{w} p r k w w :=
  fun _ ↦ le_rfl

/-- Dimension advantage is transitive. -/
@[trans]
protected theorem trans (hwv : HasDimensionAdvantage.{w} p r k w v)
    (hvz : HasDimensionAdvantage.{w} p r k v z) : HasDimensionAdvantage.{w} p r k w z := by
  rw [hasDimensionAdvantage_iff_forall_exists_natCast_le] at hwv hvz ⊢
  intro b d hd
  obtain ⟨d₁, hd₁, h₁⟩ := hvz b d hd
  obtain ⟨d₂, hd₂, h₂⟩ := hwv b d₁ hd₁
  exact ⟨d₂, hd₂, by omega⟩

/-- **Dimension advantage is a preorder.** It is not antisymmetric in general: different elements
can have advantage over each other (`TauCeti.ADLV.hasDimensionAdvantage_inr_mul_inl_mul_inr`). -/
instance : IsPreorder 𝒲 (HasDimensionAdvantage.{w} p r k) where
  refl := .refl
  trans _ _ _ := .trans

/-- If `w ⇒ v` and `X_w(b)` is empty, then `X_v(b)` is empty. -/
theorem dimension_eq_bot (h : HasDimensionAdvantage.{w} p r k w v)
    {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
    (hw : dimension (wittIwahoriLocus.{w} r b w).toFunctor = ⊥) :
    dimension (wittIwahoriLocus.{w} r b v).toFunctor = ⊥ := by
  by_contra hv
  exact (hasDimensionAdvantage_iff_forall_ne_bot.1 h b hv).1 hw

/-- **Mutual dimension advantage**: if `w ⇒ v` and `v ⇒ w`, then `X_w(b)` and `X_v(b)` have the same
dimension for every `b`, up to the shift by half the difference of `ℓ(w) + ℓ(η(w))` and
`ℓ(v) + ℓ(η(v))`. -/
theorem two_mul_dimension_add_eq (hwv : HasDimensionAdvantage.{w} p r k w v)
    (hvw : HasDimensionAdvantage.{w} p r k v w)
    (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))) :
    2 * dimension (wittIwahoriLocus.{w} r b w).toFunctor + (ℓ(v) + ℓη(v) : ℕ) =
      2 * dimension (wittIwahoriLocus.{w} r b v).toFunctor + (ℓ(w) + ℓη(w) : ℕ) :=
  (hvw b).antisymm (hwv b)

/-- If `w ⇒ v` and `v ⇒ w`, then `X_w(b)` is empty exactly when `X_v(b)` is empty. -/
theorem dimension_eq_bot_iff (hwv : HasDimensionAdvantage.{w} p r k w v)
    (hvw : HasDimensionAdvantage.{w} p r k v w)
    {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))} :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor = ⊥ ↔
      dimension (wittIwahoriLocus.{w} r b v).toFunctor = ⊥ :=
  ⟨hwv.dimension_eq_bot, hvw.dimension_eq_bot⟩

end HasDimensionAdvantage

/-! ### Criteria from reductions -/

/-- If `dim X_v(b) ≤ dim X_w(b)` for every `b`, and `ℓ(w) + ℓ(η(w)) ≤ ℓ(v) + ℓ(η(v))`, then
`w ⇒ v`. -/
theorem hasDimensionAdvantage_of_dimension_le
    (hdim : ∀ b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k)),
      dimension (wittIwahoriLocus.{w} r b v).toFunctor ≤
        dimension (wittIwahoriLocus.{w} r b w).toFunctor)
    (hle : ℓ(w) + ℓη(w) ≤ ℓ(v) + ℓη(v)) : HasDimensionAdvantage.{w} p r k w v := fun b ↦ by
  have := hdim b
  gcongr

/-- **Reductions and dimension advantage.** Suppose that `w` is carried to `v` by conjugations with
simple reflections of the affine Weyl group, none of which increases the length, for example because
all of them preserve it. If `ℓ(η(w)) ≤ ℓ(η(v))`, then `w ⇒ v`. -/
theorem hasDimensionAdvantage_of_twistedReduces
    (h : (MonoidHom.id _).TwistedReduces (fun w ↦ ℓ(w))
      (affineSimpleReflection n) w v)
    (hη : ℓη(w) ≤ ℓη(v)) : HasDimensionAdvantage.{w} p r k w v := by
  refine hasDimensionAdvantage_iff_forall_exists_natCast_le.2 fun b d hd ↦ ?_
  obtain ⟨d', hd', hle⟩ :=
    exists_natCast_le_dimension_wittIwahoriLocus_of_twistedReduces.{0} h hd
  exact ⟨d', hd', by omega⟩

section SimpleReflection

variable {t : Option (Fin n)}

/-- The simple reflection of the node `t`, in the Iwahori–Weyl group. -/
local notation "s" => affineSimpleReflection n t

/-- **Advantage over `s w`**: if `ℓ(s w s) < ℓ(w)` for a simple reflection `s` of the affine Weyl
group, possibly the affine one, and `ℓ(η(w)) ≤ ℓ(η(s w)) + 1`, then `w ⇒ s w`. -/
theorem hasDimensionAdvantage_self_affineSimpleReflection_mul (hw : ℓ(s * w * s) < ℓ(w))
    (hη : ℓη(w) ≤ ℓη(s * w) + 1) : HasDimensionAdvantage.{w} p r k w (s * w) := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hw
  have hℓ := iwahoriWeylLength_affineSimpleReflection_mul_eq_or.{0} hn t w
  exact hasDimensionAdvantage_iff_forall_exists_natCast_le.2 fun b d hd ↦
    ⟨d + 1, natCast_add_one_le_dimension_wittIwahoriLocus_of_lt hw (.inl hd), by omega⟩

/-- **Advantage over `s w s`**: if `ℓ(s w s) ≤ ℓ(w)` for a simple reflection `s` of the affine Weyl
group, possibly the affine one, and `ℓ(η(w)) ≤ ℓ(η(s w s))`, then `w ⇒ s w s`. -/
theorem hasDimensionAdvantage_self_affineSimpleReflection_mul_mul_affineSimpleReflection
    (hw : ℓ(s * w * s) ≤ ℓ(w)) (hη : ℓη(w) ≤ ℓη(s * w * s)) :
    HasDimensionAdvantage.{w} p r k w (s * w * s) :=
  hasDimensionAdvantage_of_twistedReduces ((MonoidHom.TwistedReduces.refl w).conj_of_mul_self_eq_one
    (affineSimpleReflection_mul_self t) hw) hη

end SimpleReflection

/-! ### Elements `x t_a y` -/

variable {a : Fin (n + 1) → Multiplicative ℤ} (ha : Antitone a)

include ha

section Rotation

variable {x y : Perm (Fin (n + 1))} (hy : ∀ i j, i < j → y⁻¹ j < y⁻¹ i → a i ≠ a j)
  (hxy : (permCoxeterSystem (n + 1)).length (y * x) + (permCoxeterSystem (n + 1)).length y =
    (permCoxeterSystem (n + 1)).length x)

include hy hxy

omit [DecidableEq (diagonalRootDatum.{0} (n + 1)).rationalRootSystem.Component] in
/-- **The dimension of the loci of `x t_a y`** is that of the loci of `y x t_a`, for a decreasing
vector `a` and permutations `x` and `y` such that no inversion of `y⁻¹` is orthogonal to `a` and
`ℓ(y x) + ℓ(y) = ℓ(x)`. The last condition holds for every `y` if `x` is the longest permutation. -/
theorem dimension_wittIwahoriLocus_inr_mul_inl_mul_inr
    (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))) :
    dimension (wittIwahoriLocus.{w} r b (inr x * inl a * inr y)).toFunctor =
      dimension (wittIwahoriLocus.{w} r b (inr (y * x) * inl a)).toFunctor := by
  classical
  -- The two elements are the products of `y⁻¹` and `y x t_a y` in the two orders.
  have hxy' : inr y⁻¹ * (inr (y * x) * inl a * inr y) = (inr x * inl a * inr y : 𝒲) := by
    simp [mul_assoc]
  have hyx : inr (y * x) * inl a * inr y * inr y⁻¹ = (inr (y * x) * inl a : 𝒲) := by simp
  have h₁ :=
    iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_add_length.{0}
      ha x hy
  have h₂ :=
    iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_add_length.{0}
      ha (y * x) hy
  have h₃ := iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl.{0} ha (y * x)
  have h₄ := iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr.{0} n y⁻¹
  rw [CoxeterSystem.length_inv] at h₄
  rw [← hxy', dimension_wittIwahoriLocus_mul_comm.{0} (by rw [hxy']; omega) (by rw [hyx]; omega),
    hyx]

/-- **`x t_a y` and `y x t_a` have advantage over each other**, for a decreasing vector `a` and
permutations `x` and `y` such that no inversion of `y⁻¹` is orthogonal to `a` and
`ℓ(y x) + ℓ(y) = ℓ(x)`. Both elements have the finite factor `y x`. -/
theorem hasDimensionAdvantage_inr_mul_inl_mul_inr :
    HasDimensionAdvantage.{w} p r k (inr x * inl a * inr y) (inr (y * x) * inl a) ∧
      HasDimensionAdvantage.{w} p r k (inr (y * x) * inl a) (inr x * inl a * inr y) := by
  have hdim := dimension_wittIwahoriLocus_inr_mul_inl_mul_inr (p := p) (r := r) (k := k)
    (x := x) ha hy hxy
  have h₁ :=
    iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_add_length.{0}
      ha x hy
  have h₂ := iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl.{0} ha (y * x)
  have h₃ :=
    ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr.{0}
      ha x hy
  have h₄ :=
    ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl.{0} ha
      (y * x) 1
  exact ⟨hasDimensionAdvantage_of_dimension_le (fun b ↦ (hdim b).ge) (by omega),
    hasDimensionAdvantage_of_dimension_le (fun b ↦ (hdim b).le) (by omega)⟩

end Rotation

/-- **Removing a simple reflection on the left**: let `a` be a decreasing vector with
`a j ≠ a (j + 1)`, and let `s` be the transposition of `j` and `j + 1`. If `ℓ(s x) = ℓ(x) + 1`, then
`s x t_a ⇒ x t_a`. -/
theorem hasDimensionAdvantage_inr_swap_mul_mul_inl {j : Fin n} (hj : a j.castSucc ≠ a j.succ)
    {x : Perm (Fin (n + 1))} (hx : len (swap j.castSucc j.succ * x) = len x + 1) :
    HasDimensionAdvantage.{w} p r k (inr (swap j.castSucc j.succ * x) * inl a) (inr x * inl a) := by
  have hmul : inr (swap j.castSucc j.succ) * (inr (swap j.castSucc j.succ * x) * inl a) =
      (inr x * inl a : 𝒲) := by
    rw [← mul_assoc, ← map_mul, swap_mul_self_mul]
  -- The only inversion of the transposition is the pair of `j` and `j + 1`.
  have hinv (i i' : Fin (n + 1)) (hi : i < i')
      (h : (swap j.castSucc j.succ)⁻¹ i' < (swap j.castSucc j.succ)⁻¹ i) : a i ≠ a i' := by
    rw [swap_inv, ← BraidGroup.transposition_eq_swap_castSucc_succ] at h
    obtain ⟨rfl, rfl⟩ := BraidGroup.eq_strand_of_transposition_lt hi h
    rwa [BraidGroup.strand_eq_castSucc, BraidGroup.strandSucc_eq_succ]
  have hs : len (swap j.castSucc j.succ) = 1 := by
    rw [← BraidGroup.transposition_eq_swap_castSucc_succ, ← permCoxeterSystem_simple,
      CoxeterSystem.length_simple]
  have h₁ :=
    iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl_mul_inr_add_length.{0}
      ha x hinv
  have h₂ :=
    iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl.{0} ha
      (swap j.castSucc j.succ * x)
  have h := hasDimensionAdvantage_self_affineSimpleReflection_mul (p := p) (r := r) (k := k)
    (t := some j) (w := inr (swap j.castSucc j.succ * x) * inl a)
  rw [affineSimpleReflection_some, hmul,
    ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl ha,
    ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl ha] at h
  exact h (by omega) hx.le

/-- **Removing a left factor.** Let `a` be a decreasing vector, and let `u` be a product of
transpositions of adjacent indices `j` and `j + 1` with `a j ≠ a (j + 1)`. If
`ℓ(u x) = ℓ(u) + ℓ(x)`, then `u x t_a ⇒ x t_a`. -/
theorem hasDimensionAdvantage_inr_mul_mul_inl {u x : Perm (Fin (n + 1))}
    (hu : u ∈ (permCoxeterSystem (n + 1)).parabolic {j : Fin n | a j.castSucc ≠ a j.succ})
    (hux : len (u * x) = len u + len x) :
    HasDimensionAdvantage.{w} p r k (inr (u * x) * inl a) (inr x * inl a) := by
  obtain ⟨l, hl, hlJ, rfl⟩ := (permCoxeterSystem _).exists_isReduced_wordProd_eq_of_mem_parabolic hu
  clear hu
  induction l with
  | nil => simpa using HasDimensionAdvantage.refl.{w} _
  | cons j l ih =>
    obtain ⟨hj, hlJ⟩ := List.forall_mem_cons.1 hlJ
    have hl' : (permCoxeterSystem (n + 1)).IsReduced l := hl.drop 1
    have hjl : len ((permCoxeterSystem (n + 1)).simple j * (permCoxeterSystem (n + 1)).wordProd l) =
        len ((permCoxeterSystem (n + 1)).simple j) +
          len ((permCoxeterSystem (n + 1)).wordProd l) := by
      rw [← CoxeterSystem.wordProd_cons, hl.eq, hl'.eq, CoxeterSystem.length_simple,
        List.length_cons, add_comm]
    rw [CoxeterSystem.wordProd_cons, mul_assoc] at hux ⊢
    obtain ⟨hlx, hjlx⟩ := ((permCoxeterSystem (n + 1)).length_mul_add_and_iff _ _ _).2 ⟨hjl, hux⟩
    rw [CoxeterSystem.length_simple, Nat.add_comm 1] at hjlx
    rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ] at hjlx ⊢
    exact (hasDimensionAdvantage_inr_swap_mul_mul_inl ha hj hjlx).trans (ih hl' hlJ hlx)

omit [DecidableEq (diagonalRootDatum.{0} (n + 1)).rationalRootSystem.Component] in
/-- **Removing a left factor lowers the dimension by at least its length.** Let `a` be a decreasing
vector, and let `u` be a product of transpositions of adjacent indices `j` and `j + 1` with
`a j ≠ a (j + 1)`. If `ℓ(u x) = ℓ(u) + ℓ(x)`, then
`dim X_{x t_a}(b) + ℓ(u) ≤ dim X_{u x t_a}(b)` for every `b`. -/
theorem dimension_add_length_le_dimension_wittIwahoriLocus_inr_mul_mul_inl
    {u x : Perm (Fin (n + 1))}
    (hu : u ∈ (permCoxeterSystem (n + 1)).parabolic {j : Fin n | a j.castSucc ≠ a j.succ})
    (hux : len (u * x) = len u + len x)
    (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))) :
    dimension (wittIwahoriLocus.{w} r b (inr x * inl a)).toFunctor + len u ≤
      dimension (wittIwahoriLocus.{w} r b (inr (u * x) * inl a)).toFunctor := by
  classical
  have h := hasDimensionAdvantage_iff_forall_exists_natCast_le.1
    (hasDimensionAdvantage_inr_mul_mul_inl (p := p) (r := r) (k := k) ha hu hux) b
  rw [iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl ha,
    iwahoriWeylLength_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl ha,
    ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl ha,
    ncard_inversions_finiteFactor_diagonalExtendedAffineWeylGroupMulEquiv_inr_mul_inl ha,
    hux] at h
  simpa only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] using
    (ENat.WithBot.natCast_mul_add_natCast_le_iff one_ne_zero (B := 0)).2 fun d hd ↦ by
      obtain ⟨d', hd', hle⟩ := h d hd
      exact ⟨d', hd', by omega⟩

omit [DecidableEq (diagonalRootDatum.{0} (n + 1)).rationalRootSystem.Component] in
/-- **A lower bound for the dimension of `X_{u t_a}(t_a)`.** Let `a` be a decreasing vector, and let
`u` be a product of transpositions of adjacent indices `j` and `j + 1` with `a j ≠ a (j + 1)`. If
`b` is `σ`-conjugate to the lift of `t_a` over an extension field `K` of `k` of characteristic `p`,
then the locus of `u t_a` for `b` has at least the dimension `ℓ(u)`, which is the virtual dimension.
If `a` is strictly decreasing, `u` is an arbitrary permutation. -/
theorem length_le_dimension_wittIwahoriLocus_inr_mul_inl {u : Perm (Fin (n + 1))}
    (hu : u ∈ (permCoxeterSystem (n + 1)).parabolic {j : Fin n | a j.castSucc ≠ a j.succ})
    {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
    (K : Type w) [Field K] [Algebra k K] [CharP K p]
    (hb : MonoidHom.TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : WittVector p K)) (p : WittVector p K)).unit (.inl a))) :
    (len u : WithBot ℕ∞) ≤ dimension (wittIwahoriLocus.{w} r b (inr u * inl a)).toFunctor := by
  have h := dimension_add_length_le_dimension_wittIwahoriLocus_inr_mul_mul_inl (r := r) ha (x := 1)
    hu (by simp) b
  rw [mul_one, map_one, one_mul] at h
  exact (le_add_of_nonneg_left
    (dimension_wittIwahoriLocus_nonneg_of_twistedConjClasses_mk_eq K hb)).trans h

end Relation

end TauCeti.ADLV
