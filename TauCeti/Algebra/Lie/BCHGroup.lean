/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Free.BCH
import TauCeti.Algebra.BigOperators.Group.List
public import TauCeti.Algebra.Lie.InnerAutomorphism
public import TauCeti.Algebra.Lie.LowerCentralSeries
public import TauCeti.Algebra.Lie.Rat
public import TauCeti.Algebra.Lie.RestrictScalars
import TauCeti.LinearAlgebra.End.Exponential

/-!
# The Baker–Campbell–Hausdorff group of a nilpotent Lie algebra

Let `L` be a nilpotent Lie algebra over `ℚ`, of class at most `c`, so that
`lowerCentralSeries ℚ L L c = ⊥`. Evaluating the universal Baker–Campbell–Hausdorff element
`TauCeti.FreeLieAlgebra.bchElement c` of the free nilpotent Lie algebra on two generators at a
pair `(x, y)` gives the BCH product `TauCeti.bch x y`; it does not depend on the bound `c`. This
file proves that the BCH product is a group law on the underlying set of `L`, with identity `0`
and inverse `x ↦ -x`, and packages it as the group `TauCeti.BCHGroup L`, with the identity maps
`BCHGroup.exp : L ≃ BCHGroup L` and `BCHGroup.log` as exponential and logarithm. Lie
homomorphisms preserve the BCH product, so `BCHGroup` is a functor to groups. A Lie subalgebra is
a subgroup, a Lie ideal is a normal subgroup, and the quotient group is the BCH group of the
quotient Lie algebra. The isomorphism `BCHGroup.restrictScalarsEquiv` is induced by
`RestrictScalars.ratLieEquiv` via `BCHGroup.mapEquiv`; its naturality is expressed using
`RestrictScalars.lieHom`.

Associativity is proved universally. For any Lie algebra `L` over `ℚ`, the image of the BCH
product of two classes of `L ⧸ lowerCentralSeries c` in the truncated enveloping algebra
`U(L) ⧸ U⁺(L) ^ (c + 1)` has as exponential the product of their exponentials
(`TauCeti.exp_lowerCentralQuotientι_bch`). On the free nilpotent Lie algebra on three generators
this map is injective, which gives associativity there; evaluating the three generators at
`x`, `y` and `z` gives associativity everywhere. Through degree two, the BCH elements give
`bch x y = x + y + ½ ⁅x, y⁆` when `⁅x, y⁆` commutes with `x` and `y`, and in particular
`bch x y = x + y` when `⁅x, y⁆ = 0`; these give the identity and inverse laws, the powers
`exp (n • x) = exp x ^ n`, and the commutator formula `exp x * exp y = exp y * exp ⁅x, y⁆ * exp x`.

## Main definitions

* `TauCeti.bch`: the Baker–Campbell–Hausdorff product of a nilpotent Lie algebra over `ℚ`.
* `TauCeti.BCHGroup`: the group structure it defines on the underlying set, with
  `TauCeti.BCHGroup.exp` and `TauCeti.BCHGroup.log`.
* `TauCeti.BCHGroup.map`: the group homomorphism induced by a Lie homomorphism.
* `LieSubalgebra.bchSubgroup`: the subgroup of exponentials of a Lie subalgebra; it is normal for
  a Lie ideal (`LieIdeal.bchSubgroup_normal`).
* `LieIdeal.bchQuotientEquiv`: the quotient by the subgroup of a Lie ideal is the BCH group of the
  quotient Lie algebra.

## Main results

* `TauCeti.bch_eq_liftQ`: the BCH product is the evaluation of the BCH element of any class
  whose lower central term is killed by the evaluation.
* `LieHom.map_bch`: Lie homomorphisms preserve the BCH product.
* `TauCeti.exp_lowerCentralQuotientι_bch`: in a truncated enveloping algebra, the BCH product
  exponentiates to the product of exponentials.
* `TauCeti.bch_assoc`: the BCH product is associative.
* `TauCeti.bch_eq_of_lie_lie_eq_zero` and `TauCeti.bch_eq_add_of_lie_eq_zero`: the BCH product
  of elements whose bracket commutes with both, and of commuting elements.
* `TauCeti.bch_mem`: Lie subalgebras are closed under the BCH product.
* `TauCeti.BCHGroup.mem_map_map_iff`: the image of a subgroup cut out by a Lie subalgebra under
  the map induced by a Lie homomorphism is cut out by the image of that Lie subalgebra.
* `TauCeti.BCHGroup.exp_mul_exp_eq_exp_mul_exp_lie_mul_exp`: the commutator formula.
* `TauCeti.BCHGroup.commutatorElement_exp_exp` gives `⁅exp x, exp y⁆ = exp ⁅x, y⁆` when
  `⁅x, y⁆` commutes with both `x` and `y`.
* `TauCeti.BCHGroup.conj_exp_exp`: conjugation by `exp x` acts on logarithms by `expAd x`,
  using the associative conjugation formula `TauCeti.exp_mul_exp_mul_exp_neg_eq_exp_expAd`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer (1989), Chapter II, §6,
  no. 5, for the group defined by a nilpotent Lie algebra.
* C. Reutenauer, *Free Lie Algebras*, Oxford University Press (1993), §3.1.
* The central quotient product calculations adapt
  [Mei's CentralExtension](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Algebra/Lie/BCH/CentralExtension.lean)
  (Apache-2.0, copyright 2026 Mei contributors).
-/

public section

namespace TauCeti

section BCH

-- The canonical map into an enveloping algebra is a Lie homomorphism into its commutator Lie
-- algebra.
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔣" => _root_.FreeLieAlgebra ℚ (Fin 2)
local notation "lcs" => LieModule.lowerCentralSeries ℚ

variable {L L' : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing L'] [LieAlgebra ℚ L']

section Product

/-- Changing the class bound does not change the evaluation of the BCH element. -/
private theorem liftQ_bchElement_of_le (φ : 𝔣 →ₗ⁅ℚ⁆ L) {c d : ℕ} (hcd : c ≤ d)
    (hc : lcs 𝔣 𝔣 c ≤ φ.ker) (hd : lcs 𝔣 𝔣 d ≤ φ.ker) :
    LieIdeal.liftQ _ φ hd (FreeLieAlgebra.bchElement d) =
      LieIdeal.liftQ _ φ hc (FreeLieAlgebra.bchElement c) := by
  rw [← FreeLieAlgebra.factor_bchElement hcd, ← LieHom.comp_apply]
  congr 1
  exact LieIdeal.lieHom_qext _ fun z => by simp [LieIdeal.mkQ_apply]

variable [LieRing.IsNilpotent L]

/-- The **Baker–Campbell–Hausdorff product** in a nilpotent Lie algebra over `ℚ`: the evaluation
of the BCH element `bchElement c` at `(x, y)`, for any `c` bounding the nilpotency class. -/
noncomputable def bch (x y : L) : L :=
  LieIdeal.liftQ _ (_root_.FreeLieAlgebra.lift ℚ ![x, y])
    (LieHom.lowerCentralSeries_le_ker _ (LieModule.IsNilpotent.nilpotent ℚ L L).choose_spec)
    (FreeLieAlgebra.bchElement (LieModule.IsNilpotent.nilpotent ℚ L L).choose)

/-- The BCH product is the evaluation at `(x, y)` of the BCH element of any class `c` whose
`c`-th lower central term is killed by the evaluation map. -/
theorem bch_eq_liftQ {c : ℕ} (x y : L)
    (h : lcs 𝔣 𝔣 c ≤ (_root_.FreeLieAlgebra.lift ℚ ![x, y]).ker) :
    bch x y = LieIdeal.liftQ _ _ h (FreeLieAlgebra.bchElement c) := by
  set c₀ := (LieModule.IsNilpotent.nilpotent ℚ L L).choose
  have h₀ := LieHom.lowerCentralSeries_le_ker (_root_.FreeLieAlgebra.lift ℚ ![x, y])
    (LieModule.IsNilpotent.nilpotent ℚ L L).choose_spec
  have hmax : lcs 𝔣 𝔣 (max c c₀) ≤ (_root_.FreeLieAlgebra.lift ℚ ![x, y]).ker :=
    (LieModule.antitone_lowerCentralSeries ℚ 𝔣 𝔣 (le_max_left c c₀)).trans h
  rw [bch, ← liftQ_bchElement_of_le _ (le_max_right c c₀) h₀ hmax,
    liftQ_bchElement_of_le _ (le_max_left c c₀) h hmax]

/-- Lie homomorphisms between nilpotent Lie algebras preserve the BCH product. -/
theorem _root_.LieHom.map_bch [LieRing.IsNilpotent L'] (f : L →ₗ⁅ℚ⁆ L') (x y : L) :
    f (bch x y) = bch (f x) (f y) := by
  obtain ⟨c, hc⟩ := LieModule.IsNilpotent.nilpotent ℚ L L
  have hφ : _root_.FreeLieAlgebra.lift ℚ ![f x, f y] =
      f.comp (_root_.FreeLieAlgebra.lift ℚ ![x, y]) :=
    (FreeLieAlgebra.comp_lift_pair f x y).symm
  have h := LieHom.lowerCentralSeries_le_ker (_root_.FreeLieAlgebra.lift ℚ ![x, y]) hc
  have h' : lcs 𝔣 𝔣 c ≤ (_root_.FreeLieAlgebra.lift ℚ ![f x, f y]).ker := by
    rw [hφ, LieHom.ker_comp]
    exact h.trans (LieHom.ker_le_comap _ _)
  obtain ⟨b, hb⟩ := LieIdeal.surjective_mkQ _ (FreeLieAlgebra.bchElement c)
  rw [bch_eq_liftQ x y h, bch_eq_liftQ _ _ h', ← hb, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply,
    LieIdeal.liftQ_apply, hφ, LieHom.comp_apply]

end Product

section Enveloping

variable (L) in
/-- **The BCH product exponentiates to the product.** For a Lie algebra `L` over `ℚ`, the
exponential of the image of the BCH product of two classes in `L ⧸ lowerCentralSeries c` in the
truncated enveloping algebra `U(L) ⧸ U⁺(L) ^ (c + 1)` is the product of their exponentials. -/
theorem exp_lowerCentralQuotientι_bch (c : ℕ) (x y : L ⧸ LieModule.lowerCentralSeries ℚ L L c) :
    IsNilpotent.exp (UniversalEnvelopingAlgebra.lowerCentralQuotientι ℚ L c (bch x y)) =
      IsNilpotent.exp (UniversalEnvelopingAlgebra.lowerCentralQuotientι ℚ L c x) *
        IsNilpotent.exp (UniversalEnvelopingAlgebra.lowerCentralQuotientι ℚ L c y) := by
  obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ _ x
  obtain ⟨y, rfl⟩ := LieIdeal.surjective_mkQ _ y
  obtain ⟨b, hb⟩ := LieIdeal.surjective_mkQ _ (FreeLieAlgebra.bchElement c)
  set f := _root_.FreeLieAlgebra.lift ℚ ![x, y]
  have hf : _root_.FreeLieAlgebra.lift ℚ
      ![(LieIdeal.mkQ (lcs L L c)) x, (LieIdeal.mkQ (lcs L L c)) y] =
      (LieIdeal.mkQ (lcs L L c)).comp f :=
    (FreeLieAlgebra.comp_lift_pair _ x y).symm
  have key := FreeLieAlgebra.exp_lowerCentralQuotientι_bchElement c
  rw [← hb, LieIdeal.mkQ_apply, UniversalEnvelopingAlgebra.lowerCentralQuotientι_mk] at key
  rw [bch_eq_liftQ _ _ (LieHom.lowerCentralSeries_le_ker _
      (lowerCentralSeries_quotient_lowerCentralSeries_eq_bot ℚ L c)), hf, ← hb]
  simp only [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, LieHom.comp_apply,
    UniversalEnvelopingAlgebra.lowerCentralQuotientι_mk]
  -- Transport `key` along the map of truncated enveloping algebras induced by `f`.
  rw [← UniversalEnvelopingAlgebra.quotientMapₐ_mk_ι ℚ f (c + 1),
    ← (UniversalEnvelopingAlgebra.isNilpotent_mk_ι ℚ 𝔣 c b).map_exp, key, map_mul,
    (UniversalEnvelopingAlgebra.isNilpotent_mk_ι ℚ 𝔣 c _).map_exp,
    (UniversalEnvelopingAlgebra.isNilpotent_mk_ι ℚ 𝔣 c _).map_exp]
  simp [f]

open scoped Pointwise in
open TauCeti.UniversalEnvelopingAlgebra in
open _root_.UniversalEnvelopingAlgebra (ι lift lift_ι_apply) in
/-- The associative exponential preserves BCH products if the representation kills all
products of `c + 1` represented Lie elements.

Adapted from `Mei/Algebra/Lie/BCH/Exp.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0). -/
theorem _root_.LieHom.exp_map_bch [LieRing.IsNilpotent L]
    {A : Type*} [Ring A] [Algebra ℚ A] (f : L →ₗ⁅ℚ⁆ A) {c : ℕ}
    (hf : Set.range f ^ (c + 1) ⊆ {0}) (x y : L) :
    IsNilpotent.exp (f (bch x y)) = IsNilpotent.exp (f x) * IsNilpotent.exp (f y) := by
  let J := (HopfIdeal.augmentation ℚ (_root_.UniversalEnvelopingAlgebra ℚ L)).toIdeal
  let ρ := lift ℚ f
  have hι (v : L) : ρ (ι ℚ v) = f v := lift_ι_apply _ f v
  have hrange : ρ '' Set.range (ι ℚ : L →ₗ⁅ℚ⁆ _) = Set.range f := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hι)
  have hker : J ^ (c + 1) ≤ RingHom.ker ρ.toRingHom := by
    rw [augmentation_toIdeal_pow_eq_span_range_ι_pow, Ideal.span_le]
    intro u hu
    apply RingHom.mem_ker.mpr
    apply Set.mem_singleton_iff.mp (hf _)
    rw [← hrange, ← Set.image_pow ρ]
    exact Set.mem_image_of_mem ρ hu
  let q := Ideal.Quotient.liftₐ (J ^ (c + 1)) ρ (fun u hu => RingHom.mem_ker.mp (hker hu))
  let p := LieIdeal.mkQ (LieModule.lowerCentralSeries ℚ L L c)
  have hq (v : L) : q (lowerCentralQuotientι ℚ L c (p v)) = f v := by
    simp only [p, LieIdeal.mkQ_apply, lowerCentralQuotientι_mk]
    exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (hι v)
  have h := congrArg q (exp_lowerCentralQuotientι_bch L c (p x) (p y))
  rw [← p.map_bch] at h
  simpa only [map_mul, IsNilpotent.map_exp (isNilpotent_lowerCentralQuotientι ℚ L c _), hq]
    using h

end Enveloping

section Laws

local notation "𝔣₃" => _root_.FreeLieAlgebra ℚ (Fin 3)

/-- The BCH product is associative on a free nilpotent Lie algebra on three generators, where the
truncated enveloping algebra detects Lie elements. -/
private theorem bch_assoc_free (c : ℕ) (x y z : 𝔣₃ ⧸ LieModule.lowerCentralSeries ℚ 𝔣₃ 𝔣₃ c) :
    bch (bch x y) z = bch x (bch y z) := by
  have hnil := UniversalEnvelopingAlgebra.isNilpotent_lowerCentralQuotientι ℚ 𝔣₃ c
  apply FreeLieAlgebra.lowerCentralQuotientι_injective ℚ (Fin 3)
    (UniversalEnvelopingAlgebra.ι_injective ℚ 𝔣₃) c
  rw [← IsNilpotent.log_exp (hnil (bch (bch x y) z)),
    ← IsNilpotent.log_exp (hnil (bch x (bch y z))),
    exp_lowerCentralQuotientι_bch, exp_lowerCentralQuotientι_bch, exp_lowerCentralQuotientι_bch,
    exp_lowerCentralQuotientι_bch, mul_assoc]

/-- **Associativity of the BCH product.** -/
theorem bch_assoc [LieRing.IsNilpotent L] (x y z : L) : bch (bch x y) z = bch x (bch y z) := by
  obtain ⟨c, hc⟩ := LieModule.IsNilpotent.nilpotent ℚ L L
  -- Evaluate the associativity law of the free nilpotent Lie algebra on three generators.
  let g := LieIdeal.liftQ _ (_root_.FreeLieAlgebra.lift ℚ ![x, y, z])
    (LieHom.lowerCentralSeries_le_ker _ hc)
  have hx : g (LieSubmodule.Quotient.mk (_root_.FreeLieAlgebra.of ℚ 0)) = x := by simp [g]
  have hy : g (LieSubmodule.Quotient.mk (_root_.FreeLieAlgebra.of ℚ 1)) = y := by simp [g]
  have hz : g (LieSubmodule.Quotient.mk (_root_.FreeLieAlgebra.of ℚ 2)) = z := by simp [g]
  rw [← hx, ← hy, ← hz, ← g.map_bch, ← g.map_bch, ← g.map_bch, ← g.map_bch,
    bch_assoc_free]

/-- The BCH product of `x` and `y` is `x + y + ½ ⁅x, y⁆` when `⁅x, y⁆` commutes with `x` and
`y`. -/
theorem bch_eq_of_lie_lie_eq_zero [LieRing.IsNilpotent L] {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) : bch x y = x + y + (1 / 2 : ℚ) • ⁅x, y⁆ := by
  rw [bch_eq_liftQ x y (FreeLieAlgebra.lowerCentralSeries_two_le_ker_lift hx hy),
    FreeLieAlgebra.bchElement_two, LieIdeal.liftQ_apply]
  simp

/-- The BCH product of two commuting elements is their sum. -/
theorem bch_eq_add_of_lie_eq_zero [LieRing.IsNilpotent L] {x y : L} (h : ⁅x, y⁆ = 0) :
    bch x y = x + y := by
  rw [bch_eq_of_lie_lie_eq_zero (by rw [h, lie_zero]) (by rw [h, lie_zero]), h, smul_zero,
    add_zero]

/-- A Lie subalgebra is closed under the BCH product. -/
theorem bch_mem [LieRing.IsNilpotent L] {K : LieSubalgebra ℚ L} {x y : L} (hx : x ∈ K)
    (hy : y ∈ K) : bch x y ∈ K := by
  have : LieRing.IsNilpotent K :=
    Function.Injective.lieAlgebra_isNilpotent (f := K.incl) Subtype.val_injective
  have h := (bch (⟨x, hx⟩ : K) ⟨y, hy⟩).property
  rwa [← LieSubalgebra.coe_incl, K.incl.map_bch] at h

/-- `0` is a right identity for the BCH product. -/
@[simp]
theorem bch_zero [LieRing.IsNilpotent L] (x : L) : bch x 0 = x := by
  rw [bch_eq_add_of_lie_eq_zero (lie_zero x), add_zero]

/-- `0` is a left identity for the BCH product. -/
@[simp]
theorem zero_bch [LieRing.IsNilpotent L] (x : L) : bch 0 x = x := by
  rw [bch_eq_add_of_lie_eq_zero (zero_lie x), zero_add]

end Laws

end BCH

/-- The **Baker–Campbell–Hausdorff group** of a Lie algebra `L` over `ℚ`: a type synonym for `L`
which, when `L` is nilpotent, is a group under the BCH product `TauCeti.bch`, with identity `0`
and inverse `-x`. The identity maps `BCHGroup.exp : L ≃ BCHGroup L` and
`BCHGroup.log : BCHGroup L ≃ L` are the exponential and the logarithm. -/
@[expose] def BCHGroup (L : Type*) : Type _ := L

namespace BCHGroup

variable {L : Type*}

/-- The exponential `L ≃ BCHGroup L`, the identity on the underlying set. -/
def exp : L ≃ BCHGroup L := Equiv.refl L

/-- The logarithm `BCHGroup L ≃ L`, the identity on the underlying set. -/
def log : BCHGroup L ≃ L := Equiv.refl L

@[simp]
theorem log_exp (x : L) : log (exp x) = x := (rfl)

@[simp]
theorem exp_log (a : BCHGroup L) : exp (log a) = a := (rfl)

@[simp]
theorem exp_symm : (exp : L ≃ BCHGroup L).symm = log := (rfl)

@[simp]
theorem log_symm : (log : BCHGroup L ≃ L).symm = exp := (rfl)

section Ring

variable [LieRing L]

instance : One (BCHGroup L) := ⟨exp 0⟩

instance : Inv (BCHGroup L) := ⟨fun a => exp (-log a)⟩

@[simp]
theorem log_one : log (1 : BCHGroup L) = 0 := (rfl)

@[simp]
theorem log_inv (a : BCHGroup L) : log a⁻¹ = -log a := (rfl)

/-- The identity of the BCH group is the exponential of `0`. -/
@[simp]
theorem exp_zero : exp (0 : L) = 1 :=
  log.injective (by simp)

/-- The inverse in the BCH group is the exponential of the negative. -/
@[simp]
theorem exp_neg (x : L) : exp (-x) = (exp x)⁻¹ :=
  log.injective (by simp)

end Ring

section Group

variable [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  {L' : Type*} [LieRing L'] [LieAlgebra ℚ L']

noncomputable instance : Mul (BCHGroup L) := ⟨fun a b => exp (bch (log a) (log b))⟩

/-- The logarithm of a product is the BCH product of the logarithms. -/
@[simp]
theorem log_mul (a b : BCHGroup L) : log (a * b) = bch (log a) (log b) := (rfl)

noncomputable instance : Group (BCHGroup L) where
  mul_assoc a b c := log.injective (by simp [bch_assoc])
  one_mul a := log.injective (by simp)
  mul_one a := log.injective (by simp)
  inv_mul_cancel a := log.injective <| by
    rw [log_mul, log_inv, log_one, bch_eq_add_of_lie_eq_zero (by rw [neg_lie, lie_self, neg_zero]),
      neg_add_cancel]

/-- The product of two exponentials is the exponential of their BCH product. -/
theorem exp_mul_exp (x y : L) : exp x * exp y = exp (bch x y) :=
  log.injective (by simp)

/-- Exponentials of commuting elements multiply additively. -/
theorem exp_add_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0) : exp (x + y) = exp x * exp y := by
  rw [exp_mul_exp, bch_eq_add_of_lie_eq_zero h]

/-- The exponential of `n • x` is the `n`-th power of `exp x`. -/
@[simp]
theorem exp_nsmul (n : ℕ) (x : L) : exp (n • x) = exp x ^ n := by
  induction n with
  | zero => rw [zero_smul, exp_zero, pow_zero]
  | succ n ih =>
    rw [succ_nsmul, exp_add_of_lie_eq_zero (by rw [nsmul_lie, lie_self, smul_zero]), ih, pow_succ]

/-- The exponential of `n • x` is the `n`-th power of `exp x`, for an integer `n`. -/
@[simp]
theorem exp_zsmul (n : ℤ) (x : L) : exp (n • x) = exp x ^ n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, exp_nsmul, zpow_natCast]
  | negSucc n => rw [negSucc_zsmul, exp_neg, exp_nsmul, zpow_negSucc]

/-- The logarithm of a power is the corresponding multiple of the logarithm. -/
@[simp]
theorem log_pow (a : BCHGroup L) (n : ℕ) : log (a ^ n) = n • log a := by
  rw [← exp_log a, ← exp_nsmul, log_exp, log_exp]

/-- The logarithm of an integer power is the corresponding multiple of the logarithm. -/
@[simp]
theorem log_zpow (a : BCHGroup L) (n : ℤ) : log (a ^ n) = n • log a := by
  rw [← exp_log a, ← exp_zsmul, log_exp, log_exp]

/-- The group homomorphism `BCHGroup L →* BCHGroup L'` induced by a Lie algebra homomorphism of
nilpotent Lie algebras: the same map on the underlying sets. -/
noncomputable def map [LieRing.IsNilpotent L'] (f : L →ₗ⁅ℚ⁆ L') : BCHGroup L →* BCHGroup L' where
  toFun a := exp (f (log a))
  map_one' := congrArg exp f.map_zero
  map_mul' a b := congrArg exp (f.map_bch (log a) (log b))

@[simp]
theorem map_exp [LieRing.IsNilpotent L'] (f : L →ₗ⁅ℚ⁆ L') (x : L) :
    map f (exp x) = exp (f x) := (rfl)

@[simp]
theorem log_map [LieRing.IsNilpotent L'] (f : L →ₗ⁅ℚ⁆ L') (a : BCHGroup L) :
    log (map f a) = f (log a) := (rfl)

/-- `BCHGroup.map` sends the identity to the identity. -/
@[simp]
theorem map_id : map (LieHom.id : L →ₗ⁅ℚ⁆ L) = MonoidHom.id (BCHGroup L) := (rfl)

/-- `BCHGroup.map` respects composition of Lie homomorphisms. -/
theorem map_comp {L'' : Type*} [LieRing L''] [LieAlgebra ℚ L''] [LieRing.IsNilpotent L']
    [LieRing.IsNilpotent L''] (g : L' →ₗ⁅ℚ⁆ L'') (f : L →ₗ⁅ℚ⁆ L') :
    map (g.comp f) = (map g).comp (map f) := (rfl)

/-- A rational Lie equivalence of nilpotent Lie algebras induces a BCH group equivalence. -/
noncomputable def mapEquiv [LieRing.IsNilpotent L'] (e : L ≃ₗ⁅ℚ⁆ L') : BCHGroup L ≃* BCHGroup L' :=
  MonoidHom.toMulEquiv (map e.toLieHom) (map e.symm.toLieHom)
    (by rw [← map_comp, LieEquiv.symm_comp, map_id])
    (by rw [← map_comp, LieEquiv.comp_symm, map_id])

/-- Applying `mapEquiv` agrees with applying `map` to the underlying Lie homomorphism. -/
@[simp]
theorem mapEquiv_apply [LieRing.IsNilpotent L'] (e : L ≃ₗ⁅ℚ⁆ L') (a : BCHGroup L) :
    mapEquiv e a = map e.toLieHom a := (rfl)

/-- The inverse of `mapEquiv` is induced by the inverse Lie equivalence. -/
@[simp]
theorem mapEquiv_symm_apply [LieRing.IsNilpotent L'] (e : L ≃ₗ⁅ℚ⁆ L') (a : BCHGroup L') :
    (mapEquiv e).symm a = map e.symm.toLieHom a := (rfl)

/-- A surjective Lie homomorphism induces a surjective group homomorphism. -/
theorem map_surjective [LieRing.IsNilpotent L'] {f : L →ₗ⁅ℚ⁆ L'} (hf : Function.Surjective f) :
    Function.Surjective (map f) := fun a => by
  obtain ⟨x, hx⟩ := hf (log a)
  exact ⟨exp x, by rw [map_exp, hx, exp_log]⟩

section Conjugation

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔣" => _root_.FreeLieAlgebra ℚ (Fin 2)
local notation "Q[" c "]" => 𝔣 ⧸ LieModule.lowerCentralSeries ℚ 𝔣 𝔣 c

/-- Conjugation on the free nilpotent Lie algebra of class at most `c`, as detected in the
truncation of the enveloping algebra of the free Lie algebra. -/
private theorem conj_exp_exp_free (c : ℕ) (x y : Q[c]) :
    MulAut.conj (exp x) (exp y) =
      exp (expAd x
        (LieModule.isNilpotent_toEnd_of_isNilpotent ℚ Q[c] Q[c] x).exists_pow_apply_eq_zero y) := by
  let ι := UniversalEnvelopingAlgebra.lowerCentralQuotientι ℚ 𝔣 c
  let z := expAd (K := ℚ) x
    (LieModule.isNilpotent_toEnd_of_isNilpotent ℚ Q[c] Q[c] x).exists_pow_apply_eq_zero y
  have hn (a : Q[c]) : IsNilpotent (ι a) :=
    UniversalEnvelopingAlgebra.isNilpotent_lowerCentralQuotientι ℚ 𝔣 c a
  have hιz : ι z = expAd (K := ℚ) (ι x)
      (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) (hn x)).exists_pow_apply_eq_zero (ι y) :=
    ι.map_expAd _ _ y
  have hmul (a b : Q[c]) : IsNilpotent.exp (ι (bch a b)) =
      IsNilpotent.exp (ι a) * IsNilpotent.exp (ι b) :=
    exp_lowerCentralQuotientι_bch 𝔣 c a b
  have hconj : IsNilpotent.exp (ι (bch (bch x y) (-x))) = IsNilpotent.exp (ι z) := by
    rw [hmul, hmul, map_neg, hιz, exp_mul_exp_mul_exp_neg_eq_exp_expAd (K := ℚ) (hn x)]
  have h := congrArg IsNilpotent.log hconj
  rw [IsNilpotent.log_exp (hn _), IsNilpotent.log_exp (hn _)] at h
  have hι : Function.Injective ι := FreeLieAlgebra.lowerCentralQuotientι_injective ℚ (Fin 2)
    (UniversalEnvelopingAlgebra.ι_injective ℚ 𝔣) c
  apply log.injective
  simpa only [MulAut.conj_apply, log_mul, log_inv, log_exp] using hι h

/-- In the BCH group of a nilpotent rational Lie algebra, conjugation by `exp x` carries
`exp y` to the exponential of `exp (ad x) y`. -/
theorem conj_exp_exp (x y : L) :
    MulAut.conj (exp x) (exp y) =
      exp (expAd x
        (LieModule.isNilpotent_toEnd_of_isNilpotent ℚ L L x).exists_pow_apply_eq_zero y) := by
  obtain ⟨c, hc⟩ := LieModule.IsNilpotent.nilpotent ℚ L L
  -- Evaluate the free nilpotent Lie algebra on the two elements being conjugated.
  let g : Q[c] →ₗ⁅ℚ⁆ L := LieIdeal.liftQ _ (_root_.FreeLieAlgebra.lift ℚ ![x, y])
    (LieHom.lowerCentralSeries_le_ker _ hc)
  let x₀ : Q[c] := LieIdeal.mkQ _ (_root_.FreeLieAlgebra.of ℚ (0 : Fin 2))
  let y₀ : Q[c] := LieIdeal.mkQ _ (_root_.FreeLieAlgebra.of ℚ (1 : Fin 2))
  have hx : g x₀ = x := by
    simp only [g, x₀, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, _root_.FreeLieAlgebra.lift_of_apply,
      Matrix.cons_val_zero]
  have hy : g y₀ = y := by
    simp only [g, y₀, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, _root_.FreeLieAlgebra.lift_of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  have had := g.map_expAd (K := ℚ)
    (LieModule.isNilpotent_toEnd_of_isNilpotent ℚ Q[c] Q[c] x₀).exists_pow_apply_eq_zero
    (LieModule.isNilpotent_toEnd_of_isNilpotent ℚ L L (g x₀)).exists_pow_apply_eq_zero y₀
  have h := congrArg (map g) (conj_exp_exp_free c x₀ y₀)
  simpa only [MulAut.conj_apply, map_mul, map_inv, map_exp, had, hx, hy] using h

/-- Logarithms turn conjugation in the BCH group into the adjoint exponential.
This states the identity in the simplifier's normal form for the logarithm of a conjugate. -/
@[simp]
theorem _root_.TauCeti.bch_bch_neg_eq_expAd (x y : L) :
    bch (bch x y) (-x) =
      expAd x (LieModule.isNilpotent_toEnd_of_isNilpotent ℚ L L x).exists_pow_apply_eq_zero y := by
  simpa only [MulAut.conj_apply, log_mul, log_inv, log_exp] using
    congrArg log (conj_exp_exp x y)

end Conjugation

/-- The exponentials of commuting elements commute. -/
theorem commute_exp_of_lie_eq_zero {x y : L} (h : ⁅x, y⁆ = 0) : Commute (exp x) (exp y) := by
  rw [Commute, SemiconjBy, ← exp_add_of_lie_eq_zero h,
    ← exp_add_of_lie_eq_zero (by rw [← lie_skew, h, neg_zero]), add_comm]

/-- BCH group elements commute if their logarithms have zero Lie bracket. -/
theorem commute_of_lie_log_eq_zero {a b : BCHGroup L} (h : ⁅log a, log b⁆ = 0) :
    Commute a b := by
  simpa only [exp_log] using commute_exp_of_lie_eq_zero h

/-- In a nilpotent rational Lie algebra, BCH group elements commute precisely when their
logarithms have zero Lie bracket. -/
theorem commute_iff_lie_log_eq_zero {a b : BCHGroup L} :
    Commute a b ↔ ⁅log a, log b⁆ = 0 := by
  refine ⟨fun h => ?_, commute_of_lie_log_eq_zero⟩
  let T := LieAlgebra.ad ℚ L (log a)
  have hn : IsNilpotent T := LieModule.isNilpotent_toEnd_of_isNilpotent ℚ L L _
  have hfix : IsNilpotent.exp T (log b) = log b := by
    have hc := conj_exp_exp (log a) (log b)
    rw [MulAut.conj_apply, exp_log, exp_log, h.eq, mul_inv_cancel_right,
      expAd_apply _ hn] at hc
    exact (exp.injective ((exp_log b).trans hc)).symm
  have hz : log b ∈ LinearMap.ker (IsNilpotent.exp T - 1) := by
    simp [LinearMap.mem_ker, LinearMap.sub_apply, hfix]
  have hker : LinearMap.ker (IsNilpotent.exp T - 1) = LinearMap.ker T := by
    simpa only [pow_one] using Module.End.ker_pow_exp_sub_one T hn 1
  rw [hker] at hz
  simpa only [T, LinearMap.mem_ker, LieAlgebra.ad_apply] using hz

/-- The logarithm of a product is the sum of the logarithms when their Lie bracket vanishes. -/
theorem log_mul_of_lie_log_eq_zero {a b : BCHGroup L} (h : ⁅log a, log b⁆ = 0) :
    log (a * b) = log a + log b := by
  rw [log_mul, bch_eq_add_of_lie_eq_zero h]

/-- **The commutator formula.** If `z = ⁅x, y⁆` commutes with `x` and `y`, then
`exp x * exp y = exp y * exp z * exp x`. -/
theorem exp_mul_exp_eq_exp_mul_exp_lie_mul_exp {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0)
    (hy : ⁅y, ⁅x, y⁆⁆ = 0) : exp x * exp y = exp y * exp ⁅x, y⁆ * exp x := by
  have hyx : ⁅y + ⁅x, y⁆, x⁆ = -⁅x, y⁆ := by
    rw [add_lie, ← lie_skew y x, ← lie_skew ⁅x, y⁆ x, hx, neg_zero, add_zero]
  -- The bracket `⁅y + ⁅x, y⁆, x⁆ = -⁅x, y⁆` commutes with `y + ⁅x, y⁆` and with `x`.
  have h₁ : ⁅y + ⁅x, y⁆, ⁅y + ⁅x, y⁆, x⁆⁆ = 0 := by
    rw [hyx, lie_neg, add_lie, hy, lie_self, add_zero, neg_zero]
  have h₂ : ⁅x, ⁅y + ⁅x, y⁆, x⁆⁆ = 0 := by rw [hyx, lie_neg, hx, neg_zero]
  rw [← exp_add_of_lie_eq_zero hy, exp_mul_exp, exp_mul_exp, bch_eq_of_lie_lie_eq_zero hx hy,
    bch_eq_of_lie_lie_eq_zero h₁ h₂, hyx]
  congr 1
  module

open scoped commutatorElement in
/-- If the bracket of two elements commutes with both, the group commutator of their
exponentials is the exponential of their bracket. -/
theorem commutatorElement_exp_exp {x y : L} (hx : ⁅x, ⁅x, y⁆⁆ = 0) (hy : ⁅y, ⁅x, y⁆⁆ = 0) :
    ⁅exp x, exp y⁆ = exp ⁅x, y⁆ := by
  rw [commutatorElement_def, exp_mul_exp_eq_exp_mul_exp_lie_mul_exp hx hy,
    mul_inv_cancel_right, (commute_exp_of_lie_eq_zero hy).eq, mul_inv_cancel_right]

/-- The subgroup of the BCH group consisting of the exponentials of the elements of a Lie
subalgebra. -/
def _root_.LieSubalgebra.bchSubgroup (K : LieSubalgebra ℚ L) : Subgroup (BCHGroup L) where
  carrier := {a | log a ∈ K}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, log_mul]
    exact bch_mem ha hb
  one_mem' := by
    rw [Set.mem_ofPred_eq, log_one]
    exact K.zero_mem
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, log_inv]
    exact K.neg_mem ha

@[simp]
theorem _root_.LieSubalgebra.mem_bchSubgroup {K : LieSubalgebra ℚ L} {a : BCHGroup L} :
    a ∈ K.bchSubgroup ↔ log a ∈ K :=
  Iff.rfl

/-- The kernel of the group homomorphism induced by a Lie homomorphism is the subgroup of
exponentials of its Lie kernel. -/
theorem ker_map {L' : Type*} [LieRing L'] [LieAlgebra ℚ L'] [LieRing.IsNilpotent L']
    (f : L →ₗ⁅ℚ⁆ L') : (map f).ker = (f.ker : LieSubalgebra ℚ L).bchSubgroup := by
  ext a
  rw [MonoidHom.mem_ker, LieSubalgebra.mem_bchSubgroup, ← exp_log a, map_exp, ← exp_zero,
    Equiv.apply_eq_iff_eq, log_exp, LieIdeal.mem_toLieSubalgebra, LieHom.mem_ker]

/-- The logarithm of a product with a central left factor is the sum of the logarithms. -/
theorem log_mul_of_log_mem_center {a b : BCHGroup L} (ha : log a ∈ LieAlgebra.center ℚ L) :
    log (a * b) = log a + log b := by
  have hz := (LieModule.mem_maxTrivSubmodule ℚ L L _).mp ha (log b)
  exact log_mul_of_lie_log_eq_zero (by rw [← lie_skew, hz, neg_zero])

/-- The logarithm of a product with a central right factor is the sum of the logarithms. -/
theorem log_mul_of_right_log_mem_center {a b : BCHGroup L} (hb : log b ∈ LieAlgebra.center ℚ L) :
    log (a * b) = log a + log b :=
  log_mul_of_lie_log_eq_zero ((LieModule.mem_maxTrivSubmodule ℚ L L _).mp hb (log a))

/-- A BCH element in the kernel of a Lie homomorphism with central kernel has central logarithm. -/
theorem log_mem_center_of_mem_map_ker {L' : Type*} [LieRing L'] [LieAlgebra ℚ L']
    [LieRing.IsNilpotent L'] (f : L →ₗ⁅ℚ⁆ L') (hf : f.ker ≤ LieAlgebra.center ℚ L)
    {a : BCHGroup L} (ha : a ∈ (map f).ker) : log a ∈ LieAlgebra.center ℚ L := by
  rw [ker_map, LieSubalgebra.mem_bchSubgroup, LieIdeal.mem_toLieSubalgebra] at ha
  exact hf ha

/-- Equal images under a Lie homomorphism with central kernel give a quotient with
central logarithm. -/
theorem log_div_mem_center_of_map_eq {L' : Type*} [LieRing L'] [LieAlgebra ℚ L']
    [LieRing.IsNilpotent L'] (f : L →ₗ⁅ℚ⁆ L') (hf : f.ker ≤ LieAlgebra.center ℚ L)
    {a b : BCHGroup L} (hab : map f a = map f b) : log (a / b) ∈ LieAlgebra.center ℚ L :=
  log_mem_center_of_mem_map_ker f hf ((map f).div_mem_ker_iff.mpr hab)

/-- If a group difference has central logarithm, that logarithm is the difference of the
logarithms. -/
theorem log_div_eq_sub_of_log_mem_center {a b : BCHGroup L}
    (hab : log (a / b) ∈ LieAlgebra.center ℚ L) : log (a / b) = log a - log b :=
  eq_sub_of_add_eq (by rw [← log_mul_of_log_mem_center hab, div_mul_cancel])

/-- The logarithm of an ordered product of labels with pairwise commuting logarithms
is their sum. -/
theorem log_list_prod {α : Type*} (l : List α) (a : α → BCHGroup L)
    (ha : l.Pairwise fun j k => ⁅log (a j), log (a k)⁆ = 0) :
    log (l.map a).prod = (l.map fun j => log (a j)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.pairwise_cons.mp ha
    have hbracket : ⁅log (a j), log (l.map a).prod⁆ = 0 := by
      rw [ih hl, ← LieModule.toEnd_apply_apply ℚ L L, map_list_sum, List.map_map]
      simp only [Function.comp_def, LieModule.toEnd_apply_apply]
      rw [List.map_congr_left (g := fun _ => (0 : L)) hj]
      simp
    simp only [List.map_cons, List.prod_cons, List.sum_cons,
      log_mul_of_lie_log_eq_zero hbracket, ih hl]

/-- If corresponding group differences have central logarithms, the logarithm of the
quotient of the two ordered products is the sum of their log differences. -/
theorem log_list_prod_div_prod {α : Type*} (l : List α) (a b : α → BCHGroup L)
    (hab : ∀ j ∈ l, log (a j / b j) ∈ LieAlgebra.center ℚ L) :
    log ((l.map a).prod / (l.map b).prod) = (l.map fun j => log (a j) - log (b j)).sum := by
  let c j := a j / b j
  have hcentral j (hj : j ∈ l) (y : L) :=
    (LieModule.mem_maxTrivSubmodule ℚ L L _).mp (hab j hj) y
  have hprod : (l.map a).prod = (l.map c).prod * (l.map b).prod := by
    rw [← List.prod_map_mul_of_pairwise_commute (f := c) (g := b)
      (List.pairwise_of_forall_mem_list fun i _ j hj =>
        commute_of_lie_log_eq_zero (hcentral j hj (log (b i))))]
    simp only [c, div_mul_cancel]
  rw [hprod, mul_div_cancel_right, log_list_prod l c
    (List.pairwise_of_forall_mem_list fun i _ j hj => hcentral j hj (log (c i)))]
  exact congrArg List.sum (List.map_congr_left fun j hj =>
    log_div_eq_sub_of_log_mem_center (hab j hj))

/-- The subgroup of exponentials of a Lie ideal is the kernel of the group homomorphism induced by
the quotient map. -/
theorem ker_map_mkQ (I : LieIdeal ℚ L) :
    (map I.mkQ).ker = (I : LieSubalgebra ℚ L).bchSubgroup := by
  rw [ker_map, LieIdeal.mkQ_ker]

/-- The exponentials of a Lie ideal form a normal subgroup. -/
instance _root_.LieIdeal.bchSubgroup_normal (I : LieIdeal ℚ L) :
    (I : LieSubalgebra ℚ L).bchSubgroup.Normal :=
  ker_map_mkQ I ▸ MonoidHom.normal_ker _

/-- The commutator of the subgroups of exponentials of two Lie ideals lies in the subgroup of
exponentials of their bracket. -/
theorem _root_.LieIdeal.commutator_bchSubgroup_le (I J : LieIdeal ℚ L) :
    ⁅(I : LieSubalgebra ℚ L).bchSubgroup, (J : LieSubalgebra ℚ L).bchSubgroup⁆ ≤
      ((⁅I, J⁆ : LieIdeal ℚ L) : LieSubalgebra ℚ L).bchSubgroup := by
  rw [← ker_map_mkQ ⁅I, J⁆, Subgroup.commutator_le]
  intro a ha b hb
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute,
    ← exp_log a, ← exp_log b, map_exp, map_exp]
  apply commute_exp_of_lie_eq_zero
  rw [← LieHom.map_lie, LieIdeal.mkQ_apply, LieSubmodule.Quotient.mk_eq_zero']
  exact LieSubmodule.lie_mem_lie ha hb

/-- The quotient of the BCH group by the exponentials of a Lie ideal is the BCH group of the
quotient Lie algebra. -/
noncomputable def _root_.LieIdeal.bchQuotientEquiv (I : LieIdeal ℚ L) :
    BCHGroup L ⧸ (I : LieSubalgebra ℚ L).bchSubgroup ≃* BCHGroup (L ⧸ I) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_map_mkQ I).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse _ _
      (Function.rightInverse_surjInv (map_surjective (LieIdeal.surjective_mkQ I))))

@[simp]
theorem _root_.LieIdeal.bchQuotientEquiv_mk (I : LieIdeal ℚ L) (x : L) :
    I.bchQuotientEquiv (exp x : BCHGroup L) = exp (LieSubmodule.Quotient.mk x) := by
  -- The first isomorphism theorem sends the class of `a` to the image of `a`.
  rw [LieIdeal.bchQuotientEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk, map_exp,
    LieIdeal.mkQ_apply]

end Group

noncomputable section RestrictScalars

variable (R S : Type*) [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  [LieAlgebra ℚ (RestrictScalars R S L)]

/-- Restriction of scalars preserves the BCH group law via the carrier identification, for
any rational Lie algebra structures on the two carriers. -/
def restrictScalarsEquiv : BCHGroup L ≃* BCHGroup (RestrictScalars R S L) :=
  mapEquiv (RestrictScalars.ratLieEquiv R S L)

/-- The logarithm of the BCH comparison is the original logarithm in the restricted Lie algebra. -/
@[simp]
theorem log_restrictScalarsEquiv (a : BCHGroup L) :
    log (restrictScalarsEquiv R S a) = (RestrictScalars.addEquiv R S L).symm (log a) := by
  rw [restrictScalarsEquiv, mapEquiv_apply, log_map, LieEquiv.coe_toLieHom,
    RestrictScalars.ratLieEquiv_apply]

/-- The logarithm of the inverse BCH comparison uses the original carrier identification. -/
@[simp]
theorem log_restrictScalarsEquiv_symm (a : BCHGroup (RestrictScalars R S L)) :
    log ((restrictScalarsEquiv R S).symm a) = RestrictScalars.addEquiv R S L (log a) := by
  rw [restrictScalarsEquiv, mapEquiv_symm_apply, log_map, LieEquiv.coe_toLieHom,
    RestrictScalars.ratLieEquiv_symm_apply]

/-- The BCH comparison sends `exp x` to the exponential of the corresponding restricted element. -/
@[simp]
theorem restrictScalarsEquiv_exp (x : L) :
    restrictScalarsEquiv R S (exp x) = exp ((RestrictScalars.addEquiv R S L).symm x) := by
  rw [restrictScalarsEquiv, mapEquiv_apply, map_exp, LieEquiv.coe_toLieHom,
    RestrictScalars.ratLieEquiv_apply]

/-- The inverse BCH comparison sends `exp x` to the exponential of the corresponding original
element. -/
@[simp]
theorem restrictScalarsEquiv_symm_exp (x : RestrictScalars R S L) :
    (restrictScalarsEquiv R S).symm (exp x) = exp (RestrictScalars.addEquiv R S L x) := by
  rw [restrictScalarsEquiv, mapEquiv_symm_apply, map_exp, LieEquiv.coe_toLieHom,
    RestrictScalars.ratLieEquiv_symm_apply]

variable {S} {L' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [LieAlgebra S L] [LieRing L'] [LieAlgebra S L'] [LieAlgebra ℚ L']
  [LieRing.IsNilpotent L'] [LieAlgebra ℚ (RestrictScalars R S L')]

/-- The BCH comparison commutes with the maps induced by an `S`-linear Lie homomorphism
and by its restriction to `R`. -/
@[simp]
theorem restrictScalarsEquiv_map (f : L →ₗ⁅S⁆ L') (a : BCHGroup L) :
    restrictScalarsEquiv R S (map f.toRatLieHom a) =
      map (RestrictScalars.lieHom R f).toRatLieHom (restrictScalarsEquiv R S a) := by
  rw [restrictScalarsEquiv, restrictScalarsEquiv]
  simp only [mapEquiv_apply, ← MonoidHom.comp_apply, ← map_comp]
  apply congrArg (fun g : L →ₗ⁅ℚ⁆ RestrictScalars R S L' => map g a)
  ext x
  simp only [LieHom.comp_apply, LieHom.toRatLieHom_apply, LieEquiv.coe_toLieHom,
    RestrictScalars.ratLieEquiv_apply, RestrictScalars.lieHom_apply, AddEquiv.apply_symm_apply]
end RestrictScalars

section MapSubgroup

variable {R L L' : Type*} [CommRing R] [SMul ℚ R] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L]
  [IsScalarTower ℚ R L] [LieRing.IsNilpotent L] [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L']
  [IsScalarTower ℚ R L'] [LieRing.IsNilpotent L']

/-- If membership in `H` is detected by the logarithm lying in `K`, then membership in the image
of `H` under the BCH map induced by a Lie homomorphism `f` is detected by the logarithm lying in
the image of `K` under `f`. -/
theorem mem_map_map_iff (f : L →ₗ⁅R⁆ L') {H : Subgroup (BCHGroup L)} {K : LieSubalgebra R L}
    (hH : ∀ b, b ∈ H ↔ log b ∈ K) {a : BCHGroup L'} :
    a ∈ H.map (map (f.restrictScalars ℚ)) ↔ log a ∈ K.map f := by
  rw [Subgroup.mem_map, LieSubalgebra.mem_map]
  refine log.exists_congr fun b => ?_
  rw [hH, ← log.injective.eq_iff, log_map, LieHom.restrictScalars_apply]

end MapSubgroup

end BCHGroup

end TauCeti
