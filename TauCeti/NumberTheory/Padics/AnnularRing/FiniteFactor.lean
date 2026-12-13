/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import TauCeti.Algebra.MonoidAlgebra.LocalRing
public import TauCeti.NumberTheory.Padics.AnnularRing.Local
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
public import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentEval
import TauCeti.Algebra.MonoidAlgebra.Exactness

/-!
# The finite factor of the annular coefficient ring

Put `q = p` for odd `p` and `q = 4` for `p = 2`, and `Δ = (ℤ/qℤ)ˣ`, the finite factor of
`ℤ_pˣ ≃ Δ × ℤ_p` (`TauCeti.padicIntUnitsEquivZModUnitsProd`). This file adjoins `Δ` to the annular
coefficient ring `H = ℤ_p⟦T, p/T⟧` (`TauCeti.AnnularRing p`) as the group ring `H[Δ]`, Mathlib's
`MonoidAlgebra (AnnularRing p) Δ`. Base change along `ℤ_p → H` identifies it with
`H ⊗_{ℤ_p} ℤ_p[Δ]`, the coefficient ring `ℤ_p⟦T, p/T⟧ ⊗ ℤ_p[Δ]` of Liu–Wan–Xiao, by Mathlib's
`MonoidAlgebra.scalarTensorEquiv`.

The ideal `(p, T) = (T)` of `H` (`TauCeti.AnnularRing.span_p_T_eq_span_T`) generates the same
ideal of `H[Δ]` (`TauCeti.AnnularRing.span_p_T_eq_span_T_monoidAlgebra`). Beyond this the two
cases of `p` behave differently:

* At `p = 2`, `Δ = (ℤ/4ℤ)ˣ = {±1}` is a `2`-group and `2` is not a unit of the local ring `H`, so
  `H[Δ]` is local (`TauCeti.AnnularRing.instIsLocalRingMonoidAlgebraTwo`). Its maximal ideal is
  `(T, U, δ - 1)` with `δ = -1` (`TauCeti.AnnularRing.maximalIdeal_monoidAlgebra_two_eq_span`):
  besides the maximal ideal `(T, U)` of `H` it contains `δ - 1`. In particular `0` and `1` are the
  only idempotents (`TauCeti.AnnularRing.isIdempotentElem_monoidAlgebra_two_iff`): the splitting
  idempotents `(1 ± δ) / 2` need `2` inverted, and `H[Δ]` is not `H × H`.
* At odd `p`, the order `p - 1` of `Δ` is a unit of `ℤ_p`, and `ℤ_p` contains the values of the
  `p - 1` characters `χ : Δ →* ℤ_pˣ`. Their idempotents `(p - 1)⁻¹ ∑_δ χ(δ)⁻¹ δ` are integral and
  split `H[Δ]` as the product of `p - 1` copies of `H`
  (`TauCeti.AnnularRing.nonempty_algEquiv_pi_monoidAlgebra_of_ne_two`); the canonical splitting is
  evaluation at the characters, `TauCeti.MonoidAlgebra.charEvalPiAlgEquiv`. So `H[Δ]` is not local
  (`TauCeti.AnnularRing.not_isLocalRing_monoidAlgebra_of_ne_two`).

## References

* R. Liu, D. Wan and L. Xiao, *The eigencurve over the boundary of weight space*, Duke Math. J.
  166 (2017), Lemma 3.15.
-/

public section

open IsLocalRing _root_.MonoidAlgebra
open scoped TensorProduct

namespace TauCeti.AnnularRing

/-- The group ring `H[Δ]` of the finite factor is the base change `H ⊗_{ℤ_p} ℤ_p[Δ]` of the group
ring `ℤ_p[Δ]`. -/
noncomputable example (p : ℕ) [Fact p.Prime] :
    AnnularRing p ⊗[ℤ_[p]] _root_.MonoidAlgebra ℤ_[p] (ZMod (p ^ padicUnitsDepth p))ˣ ≃ₐ[
      AnnularRing p] _root_.MonoidAlgebra (AnnularRing p) (ZMod (p ^ padicUnitsDepth p))ˣ :=
  _root_.MonoidAlgebra.scalarTensorEquiv ℤ_[p] (AnnularRing p)

variable {p : ℕ} [Fact p.Prime]

/-- The ideal `(p, T) = (T)` of the annular coefficient ring generates the same ideal of every
group ring `H[G]`. -/
theorem span_p_T_eq_span_T_monoidAlgebra (G : Type*) [Monoid G] :
    Ideal.span {(p : _root_.MonoidAlgebra (AnnularRing p) G),
        algebraMap (AnnularRing p) (_root_.MonoidAlgebra (AnnularRing p) G) T} =
      Ideal.span {algebraMap (AnnularRing p) (_root_.MonoidAlgebra (AnnularRing p) G) T} := by
  have h := congrArg
    (Ideal.map (algebraMap (AnnularRing p) (_root_.MonoidAlgebra (AnnularRing p) G)))
    (span_p_T_eq_span_T (p := p))
  simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast] using h

/-! ### The finite factor at `p = 2` -/

/-- At `p = 2`, the group ring `H[Δ]` of the finite factor `Δ = (ℤ/4ℤ)ˣ` over the annular
coefficient ring is local: `Δ` is a `2`-group and `2` is not a unit of the local ring `H`. -/
instance instIsLocalRingMonoidAlgebraTwo :
    IsLocalRing (_root_.MonoidAlgebra (AnnularRing 2) (ZMod (2 ^ padicUnitsDepth 2))ˣ) :=
  TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup not_isUnit_p
    (IsPGroup.of_card (n := 1) natCard_zmodUnits_two)

/-- **The maximal ideal of `H[Δ]` at `p = 2`.** For `Δ = (ℤ/4ℤ)ˣ = {±1}` with generator `δ = -1`,
the maximal ideal of the local ring `H[Δ]` is `(T, U, δ - 1)`: the elements whose augmentation lies
in the maximal ideal `(T, U)` of `H`. -/
theorem maximalIdeal_monoidAlgebra_two_eq_span :
    maximalIdeal (_root_.MonoidAlgebra (AnnularRing 2) (ZMod (2 ^ padicUnitsDepth 2))ˣ) =
      Ideal.span
        {algebraMap (AnnularRing 2) (_root_.MonoidAlgebra (AnnularRing 2) _) T,
          algebraMap (AnnularRing 2) (_root_.MonoidAlgebra (AnnularRing 2) _) U,
          single (-1) 1 - 1} := by
  have hg : Subgroup.zpowers (-1 : (ZMod (2 ^ padicUnitsDepth 2))ˣ) = ⊤ :=
    eq_top_iff.2 fun δ _ ↦ by
      rcases δ.eq_one_or_eq_neg_one_of_zmodUnits_two with rfl | rfl
      exacts [one_mem _, Subgroup.mem_zpowers _]
  rw [TauCeti.MonoidAlgebra.maximalIdeal_eq_map_sup_ker_augmentation, maximalIdeal_eq_span_T_U,
    TauCeti.MonoidAlgebra.ker_augmentation_eq_span_single_sub_one _ hg, Ideal.map_span,
    ← Ideal.span_union, Set.image_insert_eq, Set.image_singleton, Set.insert_union,
    Set.singleton_union]

/-- At `p = 2`, the only idempotents of the group ring `H[Δ]` of `Δ = (ℤ/4ℤ)ˣ` are `0` and `1`:
the idempotents `(1 ± δ) / 2` that split `H[Δ]` after inverting `2` are not integral. -/
theorem isIdempotentElem_monoidAlgebra_two_iff
    {e : _root_.MonoidAlgebra (AnnularRing 2) (ZMod (2 ^ padicUnitsDepth 2))ˣ} :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 :=
  ⟨IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing, by
    rintro (rfl | rfl)
    exacts [.zero, .one]⟩

/-! ### The finite factor at odd `p` -/

/-- **The splitting of `H[Δ]` at odd `p`.** At odd `p`, the character idempotents
`(p - 1)⁻¹ ∑_δ χ(δ)⁻¹ δ` of the characters `χ : Δ →* ℤ_pˣ` are integral, and split the group ring
`H[Δ]` as a product of `p - 1` copies of `H`. The canonical splitting is evaluation at the
characters, `TauCeti.MonoidAlgebra.charEvalPiAlgEquiv`. -/
theorem nonempty_algEquiv_pi_monoidAlgebra_of_ne_two (hp : p ≠ 2) :
    Nonempty (_root_.MonoidAlgebra (AnnularRing p) (ZMod (p ^ padicUnitsDepth p))ˣ ≃ₐ[AnnularRing p]
      (Fin (p - 1) → AnnularRing p)) := by
  have hcard : Nat.card ((ZMod (p ^ padicUnitsDepth p))ˣ →* ℤ_[p]ˣ) = p - 1 := by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, natCard_zmodUnits_of_ne_two hp]
  exact ⟨(TauCeti.MonoidAlgebra.charEvalPiAlgEquiv ℤ_[p]
    (isUnit_natCard_zmodUnits_of_ne_two hp)).trans
      (AlgEquiv.piCongrLeft (AnnularRing p) (fun _ ↦ AnnularRing p)
        (Finite.equivFinOfCardEq hcard))⟩

/-- At odd `p`, the group ring `H[Δ]` of the finite factor is not local: `Δ` has order `p - 1`, so
it is not a `p`-group. -/
theorem not_isLocalRing_monoidAlgebra_of_ne_two (hp : p ≠ 2) :
    ¬IsLocalRing (_root_.MonoidAlgebra (AnnularRing p) (ZMod (p ^ padicUnitsDepth p))ˣ) := by
  rw [TauCeti.MonoidAlgebra.isLocalRing_iff_isPGroup not_isUnit_p, IsPGroup.iff_card,
    natCard_zmodUnits_of_ne_two hp]
  rintro ⟨n, hn⟩
  have h2 := (Fact.out : p.Prime).two_le
  cases n with
  | zero => rw [pow_zero] at hn; omega
  | succ n =>
    have : p ≤ p ^ (n + 1) := Nat.le_self_pow (by omega) p
    omega

end TauCeti.AnnularRing
