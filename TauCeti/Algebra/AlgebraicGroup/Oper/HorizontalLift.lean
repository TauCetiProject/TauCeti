/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Algebroid
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Algebroid.Basic

/-!
# The isomonodromy algebroid of an oper modulo the unipotent radical

Let `D + A` be an oper on the trivial `G`-torsor over a differential algebra `B`, and let `𝔟` and
`𝔫` be the Lie algebras of the dynamic subgroups `P_G(2ρ^∨)` and `N = U_G(2ρ^∨)` of `G`, as in
`TauCeti.Algebra.AlgebraicGroup.Oper.Algebroid`. That file studies the algebroid fibre at `A`, the
kernel of `∇_ad : (𝔤/𝔫) ⊗ B → (𝔤/𝔟) ⊗ B`, and its anchor `x ↦ -∇_ad x` with values in the
cokernel of `∇_ad : 𝔫 ⊗ B → 𝔟 ⊗ B`, the first-order deformations of the oper modulo `N`. A single
fibre carries no bracket: the bracket of two sections involves their derivatives along the base.

The fibre and its anchor are defined when no adjoint weight pairs to `-1` with `2ρ^∨`, so that
`∇_ad` maps `𝔫 ⊗ B` into `𝔟 ⊗ B`. The statements on lifts below, which mention them, assume this;
the reduction and the statements on its injectivity do not.

This file compares the fibre with the isomonodromy algebroid of `D + A`
(`Derivation.isomonodromyAlgebroid`), the Lie algebra of the pairs `(X, ∂)` of a derivation `∂` of
`B` that commutes with `D` and an element `X ∈ 𝔤 ⊗ B` with `∂A = ∇_ad X`. The gauge label of
`(X, ∂)` is `x = -X`, and its reduction is the class of `x` in `(𝔤/𝔫) ⊗ B`
(`Derivation.unipotentReduction`). For a derivation `∂` with `∂A ∈ 𝔟 ⊗ B`, for instance if the
symbol of `A` is constant:

* a class in `(𝔤/𝔫) ⊗ B` is the reduction of an element of the algebroid over `∂` exactly when `∂`
  commutes with `D`, the class lies in the algebroid fibre at `A` and its anchor is the class of
  `∂A`;
* the element is unique when no nonzero element of `𝔫 ⊗ B` is horizontal for `∇_ad`, for instance
  when `A` is an oper and `∑ᵢ fᵢ` belongs to an `sl₂`-triple whose neutral element is the
  differential of `2ρ^∨`, over a field of characteristic zero.

In the situation of the second point the reduction is injective on the whole algebroid, so the
bracket of the algebroid, with gauge label `-⁅x, y⁆ + ∂y - ∂'x`, transfers to the image of the
reduction. Here `x` and `y` are the gauge labels of elements of the algebroid, not arbitrary
representatives of their classes modulo `𝔫 ⊗ B`.

## Main definitions

* `Derivation.unipotentReduction`: the reduction of the isomonodromy algebroid modulo `𝔫 ⊗ B`.

## Main results

* `Derivation.unipotentReduction_lie`: the bracket modulo `𝔫 ⊗ B`.
* `Derivation.HasOperSymbol.mem_range_unipotentReduction_iff`: which classes lift to the algebroid.
* `Derivation.unipotentReduction_injective_iff`: the reduction is injective exactly when no nonzero
  element of `𝔫 ⊗ B` is horizontal for `∇_ad`.
* `Derivation.HasOperSymbol.existsUnique_unipotentReduction_eq`: the lift is unique in that case.
* `IsSl2Triple.unipotentReduction_injective`, `IsSl2Triple.existsUnique_unipotentReduction_eq`:
  injectivity and uniqueness of the lift for opers.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2, equations
  (4.2) and (4.3), and §4.3, Lemma 4.3.2.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.
-/

public section

open LieAlgebra TauCeti RootPairing WithConv TrivSqZeroExt DualNumber

namespace Derivation

universe u v w x

section Fibre

variable {R H : Type u} {ι : Type v} {M : Type w} {N : Type x} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {B : Type*} [CommRing B] [Algebra R B] (D : Derivation R B B)
  {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} {ψ : b.support → B}

/-- The tangent vectors over `B`, that is, `𝔤 ⊗ B`. -/
local notation "𝔤" => Derivation R H (Bialgebra.CounitAlgebra R H B)

/-- The Lie algebra `𝔟 ⊗ B` of the dynamic parabolic subgroup of `2ρ^∨`, as an `R`-module. -/
local notation "𝔟" => Submodule.restrictScalars R (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := B) (Cocharacter.parabolicDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

/-- The Lie algebra `𝔫 ⊗ B` of the dynamic unipotent subgroup of `2ρ^∨`, as an `R`-module. -/
local notation "𝔫" => Submodule.restrictScalars R (LieSubalgebra.toSubmodule
  (HopfIdeal.lieSubalgebra (B := B) (BialgHom.unipotentDefiningHopfIdeal
    (BialgHom.cocharacter π (RootPairing.twoWeylCocharacter P b)))))

variable (π P b A) in
/-- **The reduction modulo `𝔫 ⊗ B`** of the isomonodromy algebroid of `D + A`: a pair `(X, ∂)` goes
to the class of its gauge label `-X` in `(𝔤/𝔫) ⊗ B` and to `∂`. -/
noncomputable def unipotentReduction :
    isomonodromyAlgebroid D A →ₗ[R] (𝔤 ⧸ 𝔫) × Derivation R B B where
  toFun z := (Submodule.Quotient.mk (-z.val.left), z.val.right)
  map_add' z w := by simp [neg_add_rev, add_comm]
  map_smul' r z := by simp

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
@[simp]
theorem unipotentReduction_apply (z : isomonodromyAlgebroid D A) :
    unipotentReduction π P b D A z = (Submodule.Quotient.mk (-z.val.left), z.val.right) :=
  (rfl)

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- **The bracket modulo `𝔫 ⊗ B`**: if `x` and `y` are the gauge labels of `z` and `w`, then the
class of the gauge label of `⁅z, w⁆` is that of `-⁅x, y⁆ + ∂y - ∂'x`. -/
theorem unipotentReduction_lie (z w : isomonodromyAlgebroid D A) :
    unipotentReduction π P b D A ⁅z, w⁆ =
      (Submodule.Quotient.mk (-⁅-z.val.left, -w.val.left⁆ + z.val.right.tangentDeriv (-w.val.left) -
        w.val.right.tangentDeriv (-z.val.left)), ⁅z.val.right, w.val.right⁆) := by
  rw [unipotentReduction_apply, ← neg_lie_left_mk_neg_mk_neg, neg_neg, neg_neg]
  simp

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- **When the reduction modulo `𝔫 ⊗ B` is injective**: exactly when no nonzero element of `𝔫 ⊗ B`
is horizontal for the adjoint connection of `D + A`. -/
theorem unipotentReduction_injective_iff :
    Function.Injective (unipotentReduction π P b D A) ↔
      Disjoint 𝔫 (LinearMap.ker (D.adConnection A)) := by
  rw [injective_iff_map_eq_zero, Submodule.disjoint_def]
  refine ⟨fun h x hx hxA ↦ ?_, fun h z hz ↦ ?_⟩
  · have h0 := h ⟨⟨x, 0⟩, mk_zero_mem_isomonodromyAlgebroid_iff.mpr hxA⟩ <| by
      rw [unipotentReduction_apply, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, neg_mem_iff]
      exact ⟨hx, rfl⟩
    simpa using congrArg (fun z ↦ z.val.left) h0
  · rw [unipotentReduction_apply, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, neg_mem_iff] at hz
    have hz' := (mem_isomonodromyAlgebroid_iff.mp z.prop).2
    rw [hz.2, zero_tangentDeriv, LinearMap.zero_apply] at hz'
    refine Subtype.ext ?_
    rw [ZeroMemClass.coe_zero, SemiDirectSum.zero_eq_mk]
    exact SemiDirectSum.ext (h _ hz.1 hz'.symm) hz.2

variable (hodd : ∀ χ : Multiplicative M,
  DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
    Derivation.adjointWeightSpace π χ = ⊥)

/-- **Which classes lift to the isomonodromy algebroid.** Suppose that no adjoint weight pairs to
`-1` with `2ρ^∨`. Let `A` have an oper symbol and let `d` be a derivation of `B` with
`d A ∈ 𝔟 ⊗ B`. A pair of a class in `(𝔤/𝔫) ⊗ B` and `d` lifts to the isomonodromy algebroid exactly
when `d` commutes with `D` and the class belongs to the algebroid fibre at `A`, with the class of
`d A` as its anchor. -/
theorem HasOperSymbol.mem_range_unipotentReduction_iff (h : HasOperSymbol e A ψ)
    {q : 𝔤 ⧸ 𝔫} {d : Derivation R B B} (hd : d.tangentDeriv A ∈ 𝔟) :
    (q, d) ∈ LinearMap.range (unipotentReduction π P b D A) ↔
      ⁅d, D⁆ = 0 ∧ ∃ hq : q ∈ LinearMap.ker (h.quotientAdConnection D hodd),
        h.operAnchor D hodd ⟨q, hq⟩ = Submodule.Quotient.mk ⟨d.tangentDeriv A, hd⟩ := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hD, hz'⟩ := mem_isomonodromyAlgebroid_iff.mp z.prop
    rw [unipotentReduction_apply, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    refine ⟨hD, (h.mk_mem_ker_quotientAdConnection_iff D hodd).mpr ?_, ?_⟩
    · rw [map_neg, ← hz']
      exact neg_mem hd
    · rw [h.operAnchor_mk]
      exact congrArg _ (Subtype.ext (by simp [hz']))
  · rintro ⟨hD, hq, hqd⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [h.operAnchor_mk, Submodule.Quotient.eq] at hqd
    obtain ⟨n, hn⟩ := hqd
    have hn' : D.adConnection A n = -D.adConnection A x - d.tangentDeriv A := by
      simpa using congrArg Subtype.val hn
    refine ⟨⟨⟨-(x + n), d⟩, mem_isomonodromyAlgebroid_iff.mpr ⟨hD, ?_⟩⟩, ?_⟩
    · simp [hn']
    · simp [Submodule.Quotient.mk_eq_zero]

/-- **Unique horizontal lifts.** Let `A` have an oper symbol. Suppose that no adjoint weight pairs
to `-1` with `2ρ^∨` and that no nonzero element of `𝔫 ⊗ B` is horizontal for `∇_ad`. Let `d` be a
derivation of `B` that commutes with `D` and has `d A ∈ 𝔟 ⊗ B`, and let `q` be a class in the
algebroid fibre at `A` whose anchor is the class of `d A`. Then there is exactly one element of the
isomonodromy algebroid over `d` whose gauge label reduces to `q`. -/
theorem HasOperSymbol.existsUnique_unipotentReduction_eq (h : HasOperSymbol e A ψ)
    (hdisj : Disjoint 𝔫 (LinearMap.ker (D.adConnection A))) {d : Derivation R B B}
    (hD : ⁅d, D⁆ = 0) (hd : d.tangentDeriv A ∈ 𝔟)
    (q : LinearMap.ker (h.quotientAdConnection D hodd))
    (hq : h.operAnchor D hodd q = Submodule.Quotient.mk ⟨d.tangentDeriv A, hd⟩) :
    ∃! z : isomonodromyAlgebroid D A, unipotentReduction π P b D A z = (q.val, d) :=
  ((unipotentReduction_injective_iff D).mpr hdisj).existsUnique_of_mem_range <|
    (h.mem_range_unipotentReduction_iff D hodd hd).mpr ⟨hD, q.prop, hq⟩

end Fibre

section Principal

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Finite ι] {P : RootDatum ι M N} {b : P.Base}
  {B : Type*} [CommRing B] [Algebra k B] (D : Derivation k B B)
  {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}
  {e₀ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : Module.Dual k (Bialgebra.CotangentSpace k H))))
include t

/-- **Elements of the isomonodromy algebroid of an oper are determined modulo `𝔫 ⊗ B`**: a pair
`(X, ∂)` in the algebroid is determined by `∂` and the class of `X`, for an `sl₂`-triple as in
`IsSl2Triple.disjoint_ker_adConnection`. The bracket of the algebroid therefore transfers to the
image of the reduction. -/
theorem _root_.IsSl2Triple.unipotentReduction_injective (hA : IsOper e A) :
    Function.Injective (unipotentReduction π P b D A) :=
  (unipotentReduction_injective_iff D).mpr (t.disjoint_ker_adConnection D hA)

/-- **Unique horizontal lifts for opers.** Let `A` be an oper, with an `sl₂`-triple as in
`IsSl2Triple.disjoint_ker_adConnection`, and suppose that no adjoint weight pairs to `-1` with
`2ρ^∨`. Let `d` be a derivation of `B` that commutes with `D` and has `d A ∈ 𝔟 ⊗ B`, and let `q` be
a class in the algebroid fibre at `A` whose anchor is the class of `d A`. Then there is exactly one
element of the isomonodromy algebroid over `d` whose gauge label reduces to `q`. -/
theorem _root_.IsSl2Triple.existsUnique_unipotentReduction_eq {ψ : b.support → Bˣ}
    (h : HasOperSymbol e A fun i ↦ ψ i) (hodd : ∀ χ : Multiplicative M,
      DiagonalizableGroup.pairing χ (P.twoWeylCocharacter b) = -1 →
        Derivation.adjointWeightSpace π χ = ⊥) {d : Derivation k B B} (hD : ⁅d, D⁆ = 0)
    (hd : d.tangentDeriv A ∈ Submodule.restrictScalars k (LieSubalgebra.toSubmodule
      (Cocharacter.parabolicDefiningHopfIdeal
        (π.cocharacter (P.twoWeylCocharacter b))).lieSubalgebra))
    (q : LinearMap.ker (h.quotientAdConnection D hodd))
    (hq : h.operAnchor D hodd q = Submodule.Quotient.mk ⟨d.tangentDeriv A, hd⟩) :
    ∃! z : isomonodromyAlgebroid D A, unipotentReduction π P b D A z = (q.val, d) :=
  h.existsUnique_unipotentReduction_eq D hodd (t.disjoint_ker_adConnection D h.isOper) hD hd q hq

end Principal

end Derivation
