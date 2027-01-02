/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Terminal
import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Recurrence
import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Basic
import TauCeti.NumberTheory.HeckeStacks.ADLV.FieldExtension

/-!
# The dimension of affine Deligne–Lusztig varieties through reduction paths

Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`, let `σ` be a nontrivial power of the Witt vector
Frobenius, and let `X_w(b)` be the affine Deligne–Lusztig locus in the Witt vector affine flag
variety (`TauCeti.ADLV.wittIwahoriLocus`) for an element `w` of the Iwahori–Weyl group. This file
expresses the dimension of `X_w(b)` in terms of the combinatorics of the Iwahori–Weyl group.

A reduction path (`MonoidHom.HasReductionPath`) from `w` to a terminal element `x` consists of
conjugations by simple affine reflections which preserve the length, of steps `f ↦ s f` which lower
the length by one, and of steps `f ↦ s f s⁻¹` which lower the length by two. Let `m` be the number
of steps of the second kind and `m'` the number of steps of the third kind, so that
`ℓ(w) = ℓ(x) + m + 2 m'`. By the dimension recurrence
(`TauCeti.ADLV.dimension_wittIwahoriLocus_eq_max_add_one_of_lt`) every step which lowers the length
contributes `1` to the dimension, and the formula for terminal elements gives
`dim X_x(b) = ℓ(x) - ⟨2ρ, ν_x⟩`, if `b` is `σ`-conjugate to the monomial lift `m_x`. So `dim X_w(b)`
is the maximum of the numbers

`m + m' + ℓ(x) - ⟨2ρ, ν_x⟩ = (ℓ(w) + ℓ(x) + m) / 2 - ⟨2ρ, ν_x⟩`

over all reduction paths from `w` to a terminal element `x` such that `b` and `m_x` are
`σ`-conjugate. The Newton point `ν_x` depends only on the class of `b`.

## Main results

* `TauCeti.ADLV.exists_natCast_le_dimension_wittIwahoriLocus_of_hasReductionPath`: a reduction path
  from `w` to `g` bounds the dimension of `X_w(b)` from below by that of `X_g(b)` plus the number of
  steps which lower the length.
* `TauCeti.ADLV.exists_hasReductionPath_dimension_wittIwahoriLocus_eq` and
  `TauCeti.ADLV.natCast_le_dimension_wittIwahoriLocus_iff_exists_hasReductionPath`: **the dimension
  of `X_w(b)` is the maximum above.**
* `TauCeti.ADLV.natCast_add_le_iwahoriWeylLength_of_mk_eq_of_le_dimension`: the upper
  bound `dim X_w(b) ≤ ℓ(w) - ⟨2ρ, ν_b⟩`.
* `TauCeti.ADLV.exists_dimension_wittIwahoriLocus_eq_of_hasReductionPath`: equality holds if `b` is
  `σ`-conjugate to `m_x` for the end `x` of a reduction path in which no step lowers the length by
  two.
* `TauCeti.ADLV.dimension_wittIwahoriLocus_le_iwahoriWeylLength`: `dim X_w(b) ≤ ℓ(w)`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 6.1.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §3.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, Corollary 2.5.3.
-/

public section

open Equiv Matrix MonoidHom RootPairing RootPairing.Base TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.ADLV

open AffineGrassmannian GeneralLinear ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {n r : ℕ}
  [DecidableEq (diagonalRootDatum.{0} (n + 1)).rationalRootSystem.Component]

/-- The unit `p` of `W(A)[1/p]`. -/
local notation "ϖ" A:max => IsLocalization.Away.algebraMap_isUnit
  (S := Localization.Away (p : WittVector p A)) (p : WittVector p A)
/-- The root datum of `GL_(n+1)`. -/
local notation "𝒫" => (diagonalRootDatum (n + 1) :
  RootDatum _ ((ULift (Fin (n + 1)) : Type) →₀ ℤ) ((ULift (Fin (n + 1)) : Type) → ℤ))
/-- The standard base. -/
local notation "Δ" => (diagonalRootBase n : RootPairing.Base 𝒫)
/-- The identification of the Iwahori–Weyl group with the group of the root datum. -/
local notation "ℰ" => (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) :
  PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)) ≃*
    RootPairing.extendedAffineWeylGroup 𝒫)
/-- The simple reflections of the affine Weyl group. -/
local notation "𝒮" => (fun s ↦ Subgroup.inclusion
  (RootPairing.affineWeylGroup_le_extendedAffineWeylGroup 𝒫)
    (CoxeterSystem.simple (RootPairing.Base.componentAffineWeylCoxeterSystem Δ) s))
/-- The length of an element of the Iwahori–Weyl group. -/
local notation "ℓ" => RootPairing.Base.iwahoriWeylLength Δ
/-- The pairing of `2ρ` with the dominant Newton point of an element of the Iwahori–Weyl group. -/
local notation "⟪2ρ, " x "⟫" => RootPairing.toLinearMap (RootPairing.baseChange 𝒫 ℚ)
  (twoWeylVector (RootPairing.baseChange 𝒫 ℚ) (RootPairing.Base.baseChange ℚ Δ))
  (RootPairing.Base.dominantNewtonPoint Δ (MonoidHom.id _) (ℰ x))

variable {k : Type u} [Field k] {b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k))}
  {w g x : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} {m : ℕ}

/-- The dimension recurrence for a simple affine reflection `s` which lowers the length on both
sides, in terms of the root datum. The two elements of the recurrence are `s f` and `s f s⁻¹`. -/
private theorem exists_dimension_eq_max_add_one {s : RootPairing.extendedAffineWeylGroup 𝒫}
    {f : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    (hs : ∃ t, ℰ (affineSimpleReflection n t) = s) (h : ℓ (s * ℰ f) + 1 = ℓ (ℰ f))
    (h' : ℓ (s * ℰ f * s⁻¹) + 1 = ℓ (s * ℰ f)) :
    ∃ y z, ℰ y = s * ℰ f ∧ ℰ z = s * ℰ f * s⁻¹ ∧
      dimension (wittIwahoriLocus.{w} r b f).toFunctor =
        max (dimension (wittIwahoriLocus.{w} r b y).toFunctor)
          (dimension (wittIwahoriLocus.{w} r b z).toFunctor) + 1 := by
  obtain ⟨t, rfl⟩ := hs
  rw [← map_inv, inv_affineSimpleReflection, ← map_mul, ← map_mul] at h' ⊢
  rw [← map_mul] at h
  exact ⟨_, _, rfl, rfl, dimension_wittIwahoriLocus_eq_max_add_one_of_lt (by omega)⟩

/-- **A reduction path bounds the dimension from below.** Suppose that there is a reduction path
from `w` to `g` with `m` steps `f ↦ s f`, and let `d ≤ dim X_g(b)`. Then `d' ≤ dim X_w(b)` for the
sum `d'` of `d` and the number `(ℓ(w) - ℓ(g) + m) / 2` of the steps of the path which lower the
length. -/
theorem exists_natCast_le_dimension_wittIwahoriLocus_of_hasReductionPath
    (hwg : (MonoidHom.id _).HasReductionPath ℓ 𝒮 m (ℰ w) (ℰ g)) {d : ℕ}
    (hd : d ≤ dimension (wittIwahoriLocus.{w} r b g).toFunctor) :
    ∃ d' : ℕ, d' ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ∧
      2 * d' + ℓ (ℰ g) = 2 * d + ℓ (ℰ w) + m := by
  generalize hW : ℰ w = W at hwg
  generalize hG : ℰ g = G at hwg
  induction hwg generalizing w with
  | refl =>
    obtain rfl := (ℰ).injective (hW.trans hG.symm)
    exact ⟨d, hd, rfl⟩
  | conj s h _ ih =>
    subst hW
    obtain ⟨t, ht⟩ := exists_affineSimpleReflection_eq_inclusion_simple s
    rw [id_apply, Base.inv_inclusion_simple, ← ht, ← map_mul, ← map_mul] at h ih
    rw [dimension_wittIwahoriLocus_eq_of_eq h, ← h]
    exact ih rfl hG
  | mul s h h' _ ih =>
    subst hW
    obtain ⟨y, z, hy, -, hdim⟩ := exists_dimension_eq_max_add_one (r := r) (b := b)
      (exists_affineSimpleReflection_eq_inclusion_simple s) h h'
    obtain ⟨e, he, heq⟩ := ih hy hG
    refine ⟨e + 1, ?_, by omega⟩
    rw [hdim]
    push_cast
    gcongr
    exact he.trans (le_max_left _ _)
  | conj_of_lt s h h' _ ih =>
    subst hW
    obtain ⟨y, z, -, hz, hdim⟩ := exists_dimension_eq_max_add_one (r := r) (b := b)
      (exists_affineSimpleReflection_eq_inclusion_simple s) h h'
    obtain ⟨e, he, heq⟩ := ih hz hG
    refine ⟨e + 1, ?_, by rw [id_apply] at heq h'; omega⟩
    rw [hdim]
    push_cast
    gcongr
    exact he.trans (le_max_right _ _)

section AlgClosed

variable (hr : r ≠ 0) (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
include hr

/-- **The dimension is attained by a reduction path.** Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field
`k`, let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `K` be an algebraically closed
extension field of `k`. If `X_w(b)` is not empty, then there is a reduction
path from `w` to a terminal element `x`, with `m` steps `f ↦ s f`, such that `b` and `m_x` are
`σ`-conjugate over `K` and `dim X_w(b) = (ℓ(w) + ℓ(x) + m) / 2 - ⟨2ρ, ν⟩` for the dominant Newton
point `ν` of `x`. -/
theorem exists_hasReductionPath_dimension_wittIwahoriLocus_eq
    (hw : dimension (wittIwahoriLocus.{w} r b w).toFunctor ≠ ⊥) :
    ∃ (d m : ℕ) (x : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1)))
        (Fin (n + 1))), (MonoidHom.id _).HasReductionPath ℓ 𝒮 m (ℰ w) (ℰ x) ∧
      (MonoidHom.id _).IsTwistedTerminal ℓ 𝒮 (ℰ x) ∧
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit x) ∧
      dimension (wittIwahoriLocus.{w} r b w).toFunctor = d ∧
      2 * (d + ⟪2ρ, x⟫) = ℓ (ℰ w) + ℓ (ℰ x) + m := by
  have := charP_of_dimension_ne_bot hw
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  induction hN : ℓ (ℰ w) using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    subst hN
    by_cases ht : (MonoidHom.id _).IsTwistedTerminal ℓ 𝒮 (ℰ w)
    · have hb := not_ne_iff.1 <|
        mt (dimension_wittIwahoriLocus_eq_bot_iff_of_isTwistedTerminal hr K ht).2 hw
      obtain ⟨d, hd, heq⟩ := exists_dimension_wittIwahoriLocus_eq_of_isTwistedTerminal hr K ht hb
      exact ⟨d, 0, w, .refl _, ht, hb, hd, by rw [heq]; push_cast; ring⟩
    obtain ⟨G, s, hwG, hG, h₁, h₂, hpath₁, hpath₂⟩ :=
      exists_hasReductionPath_of_not_isTwistedTerminal (Δ).iwahoriWeylLength_inclusion_simple_mul
        (fun s f ↦ by simpa using (Δ).iwahoriWeylLength_mul_inclusion_simple f s) ht
    obtain ⟨g, rfl⟩ := (ℰ).surjective G
    obtain ⟨y, z, hy, hz, hdim⟩ := exists_dimension_eq_max_add_one.{w} (r := r) (b := b)
      (f := g) (exists_affineSimpleReflection_eq_inclusion_simple s) (by omega)
      (by rw [id_apply] at h₂; omega)
    rw [← dimension_wittIwahoriLocus_eq_of_twistedReduces hwG hG.ge] at hdim
    rw [← hy] at h₁ hpath₁
    rw [id_apply, ← hz] at h₂ hpath₂
    -- The dimension is attained by one of the two branches `y = s g` and `z = s g s⁻¹`.
    obtain ⟨v, j, hwv, hj, hlt, hdv⟩ : ∃ v j, (MonoidHom.id _).HasReductionPath ℓ 𝒮 j (ℰ w) (ℰ v) ∧
        ℓ (ℰ v) + 2 = ℓ (ℰ w) + j ∧ ℓ (ℰ v) < ℓ (ℰ w) ∧
        dimension (wittIwahoriLocus.{w} r b w).toFunctor =
          dimension (wittIwahoriLocus.{w} r b v).toFunctor + 1 := by
      obtain h | h := max_choice (dimension (wittIwahoriLocus.{w} r b y).toFunctor)
        (dimension (wittIwahoriLocus.{w} r b z).toFunctor)
      · exact ⟨y, 1, hpath₁, by omega, by omega, h ▸ hdim⟩
      · exact ⟨z, 0, hpath₂, by omega, by omega, h ▸ hdim⟩
    obtain ⟨d, m, x, hvx, hx, hbx, hd, heq⟩ := ih _ hlt (fun h ↦ hw (by simp [hdv, h])) rfl
    refine ⟨d + 1, j + m, x, hwv.trans hvx, hx, hbx, by simp [hdv, hd], ?_⟩
    have hj : (ℓ (ℰ v) + 2 : ℚ) = ℓ (ℰ w) + j := mod_cast hj
    push_cast
    linear_combination heq + hj

/-- **The dimension is the maximum over the reduction paths.** Let `b ∈ GL_(n+1)(W(k)[1/p])` for a
field `k`, let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `K` be an algebraically
closed extension field of `k` of characteristic `p`. A natural number `d` is at most `dim X_w(b)` if
and only if there is a reduction path from `w` to a terminal element `x`, with `m` steps `f ↦ s f`,
such that `b` and `m_x` are `σ`-conjugate over `K` and `d ≤ (ℓ(w) + ℓ(x) + m) / 2 - ⟨2ρ, ν⟩` for the
dominant Newton point `ν` of `x`. -/
theorem natCast_le_dimension_wittIwahoriLocus_iff_exists_hasReductionPath [CharP K p]
    {d : ℕ} :
    d ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor ↔
      ∃ (m : ℕ) (x : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1)))
        (Fin (n + 1))), (MonoidHom.id _).HasReductionPath ℓ 𝒮 m (ℰ w) (ℰ x) ∧
      (MonoidHom.id _).IsTwistedTerminal ℓ 𝒮 (ℰ x) ∧
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
        .mk _ (iwahoriWeylLift (ϖ K).unit x) ∧
      2 * (d + ⟪2ρ, x⟫) ≤ ℓ (ℰ w) + ℓ (ℰ x) + m := by
  refine ⟨fun hd ↦ ?_, fun ⟨m, x, hwx, hx, hbx, hd⟩ ↦ ?_⟩
  · obtain ⟨d', m, x, hwx, hx, hbx, hd', heq⟩ :=
      exists_hasReductionPath_dimension_wittIwahoriLocus_eq hr K
        (ne_bot_of_le_ne_bot (WithBot.natCast_ne_bot d) hd)
    have : (d : ℚ) ≤ d' := by rw [hd'] at hd; exact_mod_cast hd
    exact ⟨m, x, hwx, hx, hbx, by linarith⟩
  · obtain ⟨e, he, heq⟩ := exists_dimension_wittIwahoriLocus_eq_of_isTwistedTerminal hr K hx hbx
    obtain ⟨d', hd', heq'⟩ :=
      exists_natCast_le_dimension_wittIwahoriLocus_of_hasReductionPath hwx he.ge
    have heq' : (2 * d' + ℓ (ℰ x) : ℚ) = 2 * e + ℓ (ℰ w) + m := mod_cast heq'
    have : (d : ℚ) ≤ d' := by linarith
    refine le_trans ?_ hd'
    exact_mod_cast this

end AlgClosed

section Field

variable (hr : r ≠ 0) (K : Type w) [Field K] [Algebra k K]
include hr

/-- **The upper bound for the dimension.** Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`, let `σ` be
the `r`-th power of the Frobenius, `r ≠ 0`, and let `b` be `σ`-conjugate to the monomial lift `m_x`
over some extension field `K` of `k`. Then `dim X_w(b) ≤ ℓ(w) - ⟨2ρ, ν⟩` for the dominant Newton
point `ν` of `x`. For equality see `TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.GenericClass`.
-/
theorem natCast_add_le_iwahoriWeylLength_of_mk_eq_of_le_dimension
    (hb : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit x)) {d : ℕ}
    (hd : d ≤ dimension (wittIwahoriLocus.{w} r b w).toFunctor) :
    d + ⟪2ρ, x⟫ ≤ ℓ (ℰ w) := by
  have := charP_of_dimension_ne_bot (ne_bot_of_le_ne_bot (WithBot.natCast_ne_bot d) hd)
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  have := charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have hb := twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL (AlgebraicClosure K) hb
  rw [wittMapGL_wittMapGL, wittMapGL_iwahoriWeylLift] at hb
  obtain ⟨m, y, hwy, -, hby, hd⟩ :=
    (natCast_le_dimension_wittIwahoriLocus_iff_exists_hasReductionPath hr (AlgebraicClosure K)).1 hd
  rw [← dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq_wittVector Δ (hby.symm.trans hb)]
  obtain ⟨j, hj⟩ := hwy.exists_length_add_eq
  have hj : (ℓ (ℰ y) + m + 2 * j : ℚ) = ℓ (ℰ w) := mod_cast hj
  have : (0 : ℚ) ≤ j := j.cast_nonneg
  linarith

/-- **The upper bound is attained at the end of a longest reduction path.** Let
`b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`, and let `σ` be the `r`-th power of the Frobenius,
`r ≠ 0`. Suppose that there is a reduction path from `w` to a terminal element `x` whose number `m`
of steps `f ↦ s f` is `ℓ(w) - ℓ(x)`, so that no step lowers the length by two. Let `b` be
`σ`-conjugate to the monomial lift `m_x` over some extension field `K` of `k` of characteristic `p`.
Then `dim X_w(b) = ℓ(w) - ⟨2ρ, ν⟩` for the dominant Newton point `ν` of `x`. -/
theorem exists_dimension_wittIwahoriLocus_eq_of_hasReductionPath [CharP K p]
    (hwx : (MonoidHom.id _).HasReductionPath ℓ 𝒮 m (ℰ w) (ℰ x))
    (hx : (MonoidHom.id _).IsTwistedTerminal ℓ 𝒮 (ℰ x)) (hm : ℓ (ℰ x) + m = ℓ (ℰ w))
    (hb : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit x)) :
    ∃ d : ℕ, dimension (wittIwahoriLocus.{w} r b w).toFunctor = d ∧
      (d : ℚ) = ℓ (ℰ w) - ⟪2ρ, x⟫ := by
  obtain ⟨e, he, heq⟩ := exists_dimension_wittIwahoriLocus_eq_of_isTwistedTerminal hr K hx hb
  obtain ⟨c, hc, hce⟩ := exists_natCast_le_dimension_wittIwahoriLocus_of_hasReductionPath hwx he.ge
  obtain ⟨d, -, -, -, -, -, hd, -⟩ :=
    exists_hasReductionPath_dimension_wittIwahoriLocus_eq hr (AlgebraicClosure K)
      (ne_bot_of_le_ne_bot (WithBot.natCast_ne_bot c) hc)
  have hcd : c ≤ d := by rw [hd] at hc; exact_mod_cast hc
  have hcd : (e + m : ℚ) ≤ d := by exact_mod_cast (by omega : e + m ≤ d)
  have hm : (ℓ (ℰ x) + m : ℚ) = ℓ (ℰ w) := mod_cast hm
  have hle := natCast_add_le_iwahoriWeylLength_of_mk_eq_of_le_dimension hr K hb hd.ge
  exact ⟨d, hd, by linarith⟩

end Field

/-- **The dimension of `X_w(b)` is at most the length of `w`**, for every `b ∈ GL_(n+1)(W(k)[1/p])`
over a field `k` and every nontrivial power `σ` of the Frobenius. -/
theorem dimension_wittIwahoriLocus_le_iwahoriWeylLength (hr : r ≠ 0) :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor ≤ ℓ (ℰ w) := by
  refine dimension_le_iff.2 fun y ↦ ?_
  obtain ⟨K, _, _, _, hK, Λ, -, -⟩ := y.exists_isAlgClosed_mk_eq_toENat_trdeg_eq
  have hne : dimension (wittIwahoriLocus.{w} r b w).toFunctor ≠ ⊥ := fun h ↦
    absurd (h ▸ dimension_nonneg_iff.2 ⟨_, Field.toIsField K, ⟨Λ⟩⟩) (by simp)
  obtain ⟨d, m, x, -, -, hb, hd, -⟩ :=
    exists_hasReductionPath_dimension_wittIwahoriLocus_eq hr K hne
  have h := natCast_add_le_iwahoriWeylLength_of_mk_eq_of_le_dimension hr K hb hd.ge
  have hnn := (Δ).toLinearMap_twoWeylVector_dominantNewtonPoint_nonneg (σ := .id _) (w := ℰ x)
  have hle : (d : ℚ) ≤ ℓ (ℰ w) := by linarith
  refine (dimension_le_iff.1 le_rfl y).trans (hd.trans_le ?_)
  exact_mod_cast hle

end TauCeti.ADLV
