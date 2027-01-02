/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.MinimalDisplacement
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.TwistedReduction
import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Recurrence
import TauCeti.NumberTheory.HeckeStacks.ADLV.FieldExtension

/-!
# The dimension of affine Deligne–Lusztig varieties of minimal length elements

Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k` of characteristic `p`, let `σ` be a nontrivial power
of the Witt vector Frobenius, and let `X_w(b)` be the affine Deligne–Lusztig locus in the Witt
vector affine flag variety (`TauCeti.ADLV.wittIwahoriLocus`). Let `w` be an element of the
Iwahori–Weyl group with monomial lift `m_w` for the uniformizer `p`. Suppose that `w` is *terminal*
(`MonoidHom.IsTwistedTerminal`): conjugations with simple affine reflections, none of which
increases the length, never make `w` shorter. For instance, `w` can be an element of minimal length
in its conjugacy class (`MonoidHom.isTwistedTerminal_of_forall_length_le`). This file proves that

`dim X_w(b) = ℓ(w) - ⟨2ρ, ν_w⟩`

for the dominant Newton point `ν_w` of `w`, if `b` is `σ`-conjugate to `m_w` over an extension field
of `k`, and that otherwise `X_w(b)` has no points over perfect fields.

Every `w` reduces to an element which moves a point of the closed fundamental alcove by its Newton
vector (`TauCeti.GeneralLinear.exists_twistedReduces_minimalDisplacement`). For such elements the
dimension is computed in `TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.MinimalDisplacement`. If
`w` is terminal, the reduction does not change the length, and conjugations with simple affine
reflections which preserve the length also preserve the dimension
(`TauCeti.ADLV.dimension_wittIwahoriLocus_eq_of_eq`).

## Main results

* `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_of_twistedReduces`: reductions which preserve the
  length do not change the dimension.
* `TauCeti.ADLV.exists_dimension_wittIwahoriLocus_eq_of_isTwistedTerminal`: **the dimension formula
  for terminal elements.**
* `TauCeti.ADLV.dimension_wittIwahoriLocus_eq_bot_iff_of_isTwistedTerminal`: for terminal `w` the
  locus `X_w(b)` is empty if and only if `b` and `m_w` are not `σ`-conjugate.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 4.8.
* X. He and S. Nie, *Minimal length elements of extended affine Weyl groups*, Compositio Math. 150
  (2014), 1903–1927.
-/

public section

open CategoryTheory Equiv Matrix MonoidHom RootPairing TauCeti.CommAlgCat
  TauCeti.FunctorOfPoints.Perfect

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
  {w g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}

/-- **Reductions which preserve the length do not change the dimension.** Suppose that `w` reduces
to `g` by conjugations with simple affine reflections, none of which increases the length, and that
`g` is not shorter than `w`. Then `dim X_w(b) = dim X_g(b)` for every `b`. -/
theorem dimension_wittIwahoriLocus_eq_of_twistedReduces
    (hwg : (MonoidHom.id _).TwistedReduces ℓ 𝒮 (ℰ w) (ℰ g)) (hle : ℓ (ℰ w) ≤ ℓ (ℰ g)) :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor =
      dimension (wittIwahoriLocus.{w} r b g).toFunctor := by
  rw [twistedReduces_iff_reflTransGen] at hwg
  generalize hG : ℰ g = G at hwg
  induction hwg generalizing g with
  | refl => rw [(ℰ).injective hG]
  | @tail y z hwy hyz ih =>
    obtain ⟨y, rfl⟩ := (ℰ).surjective y
    obtain ⟨s, rfl, hs⟩ := twistedReductionStep_iff.1 hyz
    obtain ⟨t, ht⟩ := exists_affineSimpleReflection_eq_inclusion_simple s
    have hyw := (twistedReduces_iff_reflTransGen.2 hwy).length_le
    rw [id_apply, Base.inv_inclusion_simple, ← ht, ← map_mul, ← map_mul] at hG hs
    obtain rfl := (ℰ).injective hG
    rw [ih (hle.trans hs) rfl, dimension_wittIwahoriLocus_eq_of_eq (hs.antisymm (hyw.trans hle))]

section Terminal

/-- A terminal element `w` has a reduction `g` of minimal displacement. Replacing `w` by `g` does
not change the length, the dominant Newton point, the dimensions of the loci, and the
`σ`-conjugacy class of the monomial lift. -/
private theorem exists_minimalDisplacement_of_isTwistedTerminal
    (hw : (MonoidHom.id _).IsTwistedTerminal ℓ 𝒮 (ℰ w))
    (b : GL (Fin (n + 1)) (Localization.Away (p : WittVector p k)))
    (K : Type w) [Field K] :
    ∃ g : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)),
      (∃ y ν : Fin (n + 1) → ℚ, Antitone y ∧ (∀ i j, y i - y j ≤ 1) ∧
        (∀ i, y i + (g.left (g.right i)).toAdd = y (g.right i) + ν i) ∧
        ∀ i, ν (g.right i) = ν i) ∧
      ℓ (ℰ g) = ℓ (ℰ w) ∧ ⟪2ρ, g⟫ = ⟪2ρ, w⟫ ∧
      dimension (wittIwahoriLocus.{w} r b g).toFunctor =
        dimension (wittIwahoriLocus.{w} r b w).toFunctor ∧
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (iwahoriWeylLift (ϖ K).unit g) =
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  obtain ⟨g, hwg, hg⟩ := exists_twistedReduces_minimalDisplacement w
  refine ⟨g, hg, hw.length_eq hwg, ?_,
    (dimension_wittIwahoriLocus_eq_of_twistedReduces hwg (hw.length_eq hwg).ge).symm, ?_⟩
  · rw [(Δ).dominantNewtonPoint_eq_of_twistedReduces (fun _ ↦
      Function.mk_mem_periodicPts one_pos (Function.is_periodic_id 1 _)) hwg]
  · rw [wittFrobeniusGL_def]
    exact mk_iwahoriWeylLift_eq_of_mk_eq (by simp) hwg.mk_eq_mk

variable (hr : r ≠ 0) (K : Type w) [Field K] [Algebra k K] [CharP K p]
include hr

/-- **The dimension formula for terminal elements.** Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`,
let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `w` be an element such that no
reduction of `w` is shorter than `w`, for instance an element of minimal length in its conjugacy
class. Let `b` be `σ`-conjugate to the monomial lift `m_w` over some extension field `K` of `k` of
characteristic `p`. Then `dim X_w(b) = ℓ(w) - ⟨2ρ, ν⟩` for the dominant Newton point `ν` of
`w`. -/
theorem exists_dimension_wittIwahoriLocus_eq_of_isTwistedTerminal
    (hw : (MonoidHom.id _).IsTwistedTerminal ℓ 𝒮 (ℰ w))
    (hb : TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) =
      .mk _ (iwahoriWeylLift (ϖ K).unit w)) :
    ∃ d : ℕ, dimension (wittIwahoriLocus.{w} r b w).toFunctor = d ∧
      (d : ℚ) = ℓ (ℰ w) - ⟪2ρ, w⟫ := by
  have := charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have hb := twistedConjClasses_mk_wittMapGL_eq_mk_wittMapGL (AlgebraicClosure K) hb
  rw [wittMapGL_wittMapGL, wittMapGL_iwahoriWeylLift] at hb
  obtain ⟨g, ⟨y, ν, hy, hy', hg, hν⟩, hl, hρ, hd, hc⟩ :=
    exists_minimalDisplacement_of_isTwistedTerminal hw b (AlgebraicClosure K)
  rw [← hl, ← hρ, ← hd]
  exact exists_dimension_wittIwahoriLocus_eq_of_minimalDisplacement hr hy hy' hg hν
    (AlgebraicClosure K) (hb.trans hc.symm)

/-- **Emptiness of `X_w(b)` for terminal elements.** Let `b ∈ GL_(n+1)(W(k)[1/p])` for a field `k`,
let `σ` be the `r`-th power of the Frobenius, `r ≠ 0`, and let `w` be an element such that no
reduction of `w` is shorter than `w`. Let `K` be any algebraically closed extension field of `k` of
characteristic `p`. Then `dim X_w(b) = ⊥`, that is `X_w(b)` has no points over perfect fields, if
and only if `b` and `m_w` are not `σ`-conjugate in `GL_(n+1)(W(K)[1/p])`. -/
theorem dimension_wittIwahoriLocus_eq_bot_iff_of_isTwistedTerminal [IsAlgClosed K]
    (hw : (MonoidHom.id _).IsTwistedTerminal ℓ 𝒮 (ℰ w)) :
    dimension (wittIwahoriLocus.{w} r b w).toFunctor = ⊥ ↔
      TwistedConjClasses.mk (wittFrobeniusGL p _ r K) (wittMapGL K b) ≠
        .mk _ (iwahoriWeylLift (ϖ K).unit w) := by
  obtain ⟨g, ⟨y, ν, hy, hy', hg, hν⟩, -, -, hd, hc⟩ :=
    exists_minimalDisplacement_of_isTwistedTerminal hw b K
  rw [← hd, ← hc]
  exact dimension_wittIwahoriLocus_eq_bot_iff_of_minimalDisplacement hr hy hy' hg hν K

end Terminal

end TauCeti.ADLV
