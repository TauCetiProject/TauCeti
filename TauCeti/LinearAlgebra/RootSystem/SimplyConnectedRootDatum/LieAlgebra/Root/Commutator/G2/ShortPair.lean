/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Commutator.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Commutator.G2.ShortPair
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString

/-!
# The native G₂ short-pair Chevalley relation

For short roots `α`, `β` whose sum `γ = α + β` is short, the other roots in their positive
cone are `δ = 2α + β` and `ε = α + 2β`. This file derives the three-factor Chevalley relation
from the pinned root datum and its integer structure constants, on any Kostant-stable lattice
and over every commutative value ring. The hypotheses are that `γ`, `δ` and `ε` are roots; the
lengths are not assumed. The roots need not be positive in the pinned base.

The integral coefficients are `c = N_{α,β}/2`, `d = c (N_{α,γ}/3)` and
`a = c (N_{γ,β}/3)`. The divisions take place in ℤ before scalar extension. In the product
relation the three parameters are `2cuv`, `3du²v` and `3auv²` after the initial `x_β(v)`;
in the element commutator they are `2cuv`, `3du²v` and `-3auv²`. Moving the initial `x_β(v)`
past `x_γ(2cuv)` accounts for this last sign.

## Main results

* `TauCeti.DynkinType.chevalleyRootSubgroup_mul_of_g2_short_pair`: the product relation.
* `TauCeti.DynkinType.commutatorElement_chevalleyRootSubgroup_of_g2_short_pair`: the ordered
  element-commutator formula.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 15.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2 and Theorem 5.2.2.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace TauCeti.DynkinType

open TauCeti.UniversalEnvelopingAlgebra
open scoped commutatorElement

noncomputable section

variable {ht : G2.Valid} {i j k l m : Fin G2.numRoots}

private theorem g2_short_pair_coefficients
    (hij : (G2.simplyConnectedRootDatum ht).root k =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root j)
    (hik : (G2.simplyConnectedRootDatum ht).root l =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root k)
    (hkj : (G2.simplyConnectedRootDatum ht).root m =
      (G2.simplyConnectedRootDatum ht).root k + (G2.simplyConnectedRootDatum ht).root j) :
    2 * (G2.structureConstant ht i j / 2) = G2.structureConstant ht i j ∧
      3 * (G2.structureConstant ht i k / 3) = G2.structureConstant ht i k ∧
      3 * (G2.structureConstant ht k j / 3) = G2.structureConstant ht k j := by
  obtain ⟨h₁, h₂, h₃⟩ :=
    RootPairing.chainBotCoeff_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap
    (RootPairing.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add _ hij hik)
    (RootPairing.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add _
      (hij.trans (add_comm _ _)) (hkj.trans (add_comm _ _))) hij
  have dvd (p q : Fin G2.numRoots) :=
    chainBotCoeff_add_one_dvd_structureConstant (t := G2) (ht := ht) (α := p) (β := q)
  have hd₁ := dvd i j
  have hd₂ := dvd i k
  have hd₃ := dvd k j
  rw [h₁] at hd₁
  rw [h₂] at hd₂
  rw [h₃] at hd₃
  exact ⟨Int.mul_ediv_cancel' hd₁, Int.mul_ediv_cancel' hd₂, Int.mul_ediv_cancel' hd₃⟩

private theorem g2_short_pair_vanishing_brackets
    (hij : (G2.simplyConnectedRootDatum ht).root k =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root j)
    (hik : (G2.simplyConnectedRootDatum ht).root l =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root k)
    (hkj : (G2.simplyConnectedRootDatum ht).root m =
      (G2.simplyConnectedRootDatum ht).root k + (G2.simplyConnectedRootDatum ht).root j) :
    ⁅G2.chevalleySystem ht i, G2.chevalleySystem ht l⁆ = 0 ∧
      ⁅G2.chevalleySystem ht i, G2.chevalleySystem ht m⁆ = 0 ∧
      ⁅G2.chevalleySystem ht j, G2.chevalleySystem ht l⁆ = 0 ∧
      ⁅G2.chevalleySystem ht j, G2.chevalleySystem ht m⁆ = 0 ∧
      ⁅G2.chevalleySystem ht k, G2.chevalleySystem ht l⁆ = 0 ∧
      ⁅G2.chevalleySystem ht k, G2.chevalleySystem ht m⁆ = 0 ∧
      ⁅G2.chevalleySystem ht l, G2.chevalleySystem ht m⁆ = 0 := by
  have hlie {p q : Fin G2.numRoots} := lie_chevalleySystem_eq_zero (ht := ht) (α := p) (β := q)
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    RootPairing.root_add_root_notMem_range_root_and_ne_zero_of_g2_short_pair hij hik hkj
  exact ⟨hlie h₁.1 h₁.2, hlie h₂.1 h₂.2, hlie h₃.1 h₃.2, hlie h₄.1 h₄.2, hlie h₅.1 h₅.2,
    hlie h₆.1 h₆.2, hlie h₇.1 h₇.2⟩

private theorem g2_short_pair_scaled_brackets
    (hij : (G2.simplyConnectedRootDatum ht).root k =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root j)
    (hik : (G2.simplyConnectedRootDatum ht).root l =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root k)
    (hkj : (G2.simplyConnectedRootDatum ht).root m =
      (G2.simplyConnectedRootDatum ht).root k + (G2.simplyConnectedRootDatum ht).root j) :
    let c := G2.structureConstant ht i j / 2
    let d := c * (G2.structureConstant ht i k / 3)
    let a := c * (G2.structureConstant ht k j / 3)
    ⁅G2.chevalleySystem ht i, G2.chevalleySystem ht j⁆ = (2 * c) • G2.chevalleySystem ht k ∧
      c • ⁅G2.chevalleySystem ht i, G2.chevalleySystem ht k⁆ = (3 * d) • G2.chevalleySystem ht l ∧
      c • ⁅G2.chevalleySystem ht k, G2.chevalleySystem ht j⁆ =
        (3 * a) • G2.chevalleySystem ht m := by
  obtain ⟨hc, hd, ha⟩ := g2_short_pair_coefficients hij hik hkj
  refine ⟨?_, ?_, ?_⟩
  · rw [lie_chevalleySystem_eq_structureConstant_zsmul hij, hc]
  · rw [lie_chevalleySystem_eq_structureConstant_zsmul hik, smul_smul]
    congr 1
    linear_combination -(G2.structureConstant ht i j / 2) * hd
  · rw [lie_chevalleySystem_eq_structureConstant_zsmul hkj, smul_smul]
    congr 1
    linear_combination -(G2.structureConstant ht i j / 2) * ha

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ (G2.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ z ∈ kostantForm (G2.lieBasis ht).rootGenerator (G2.lieBasis ht).h,
  ∀ v ∈ M, ρ z v ∈ M)
variable (hnil : ∀ r, IsNilpotent
  (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((G2.lieBasis ht).rootGenerator r))))

-- Match the tensor-product module to the algebra structure stored by the value ring.
attribute [local instance high] Algebra.toModule

/-- The three-factor product relation for any G₂ roots `i`, `j` such that `i+j`, `2i+j` and
`i+2j` are roots (equivalently, short roots with short sum), on every Kostant-stable lattice
over every commutative value ring. The representation is assumed to act nilpotently on the
generators `(G2.lieBasis ht).rootGenerator` (the hypothesis `hnil`); nilpotence of the operators of
all root vectors, and all bracket relations, are derived. -/
theorem chevalleyRootSubgroup_mul_of_g2_short_pair
    (hij : (G2.simplyConnectedRootDatum ht).root k =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root j)
    (hik : (G2.simplyConnectedRootDatum ht).root l =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root k)
    (hkj : (G2.simplyConnectedRootDatum ht).root m =
      (G2.simplyConnectedRootDatum ht).root k + (G2.simplyConnectedRootDatum ht).root j)
    (A : CommAlgCat ℤ) (u v : A) :
    let c := G2.structureConstant ht i j / 2
    let d := c * (G2.structureConstant ht i k / 3)
    let a := c * (G2.structureConstant ht k j / 3)
    chevalleyRootSubgroup ρ M hM hnil i A (Multiplicative.ofAdd u) *
        chevalleyRootSubgroup ρ M hM hnil j A (Multiplicative.ofAdd v) =
      chevalleyRootSubgroup ρ M hM hnil j A (Multiplicative.ofAdd v) *
        chevalleyRootSubgroup ρ M hM hnil k A (Multiplicative.ofAdd ((c : A) * (2 * u * v))) *
        chevalleyRootSubgroup ρ M hM hnil l A (Multiplicative.ofAdd ((d : A) * (3 * u ^ 2 * v))) *
        chevalleyRootSubgroup ρ M hM hnil m A (Multiplicative.ofAdd ((a : A) * (3 * u * v ^ 2))) *
        chevalleyRootSubgroup ρ M hM hnil i A (Multiplicative.ofAdd u) := by
  obtain ⟨hbrij, hbrik, hbrkj⟩ := g2_short_pair_scaled_brackets hij hik hkj
  obtain ⟨hil, him, _, hjm, hkl, hkm, hlm⟩ :=
    g2_short_pair_vanishing_brackets hij hik hkj
  refine Units.ext ?_
  simp only [Units.val_mul, chevalleyRootSubgroup_val, toAdd_ofAdd]
  exact baseChangeExp_mul_baseChangeExp_of_g2_short_pair_lie (G2.chevalleySystem ht) ρ M
    hbrij hbrik hbrkj hil him hjm hkl hkm hlm
    (isNilpotent_apply_ι_chevalleySystem ρ hnil i)
    (isNilpotent_apply_ι_chevalleySystem ρ hnil j)
    (isNilpotent_apply_ι_chevalleySystem ρ hnil k)
    (isNilpotent_apply_ι_chevalleySystem ρ hnil l)
    (isNilpotent_apply_ι_chevalleySystem ρ hnil m)
    (dividedPower_chevalleySystem_smul_mem ρ M hM hnil i)
    (dividedPower_chevalleySystem_smul_mem ρ M hM hnil j)
    (dividedPower_chevalleySystem_smul_mem ρ M hM hnil k)
    (dividedPower_chevalleySystem_smul_mem ρ M hM hnil l)
    (dividedPower_chevalleySystem_smul_mem ρ M hM hnil m) u v

/-- The Chevalley element-commutator formula for any G₂ roots `i`, `j` such that `i+j`, `2i+j` and
`i+2j` are roots (equivalently, short roots with short sum).
The factors occur at `i+j`, `2i+j`, `i+2j`, in increasing total degree. The last coefficient
has the opposite sign from the product relation with an initial `x_j(v)`. -/
theorem commutatorElement_chevalleyRootSubgroup_of_g2_short_pair
    (hij : (G2.simplyConnectedRootDatum ht).root k =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root j)
    (hik : (G2.simplyConnectedRootDatum ht).root l =
      (G2.simplyConnectedRootDatum ht).root i + (G2.simplyConnectedRootDatum ht).root k)
    (hkj : (G2.simplyConnectedRootDatum ht).root m =
      (G2.simplyConnectedRootDatum ht).root k + (G2.simplyConnectedRootDatum ht).root j)
    (A : CommAlgCat ℤ) (u v : A) :
    let c := G2.structureConstant ht i j / 2
    let d := c * (G2.structureConstant ht i k / 3)
    let a := c * (G2.structureConstant ht k j / 3)
    ⁅chevalleyRootSubgroup ρ M hM hnil i A (Multiplicative.ofAdd u),
        chevalleyRootSubgroup ρ M hM hnil j A (Multiplicative.ofAdd v)⁆ =
      chevalleyRootSubgroup ρ M hM hnil k A (Multiplicative.ofAdd ((c : A) * (2 * u * v))) *
        chevalleyRootSubgroup ρ M hM hnil l A (Multiplicative.ofAdd ((d : A) * (3 * u ^ 2 * v))) *
        chevalleyRootSubgroup ρ M hM hnil m A
          (Multiplicative.ofAdd (-(a : A) * (3 * u * v ^ 2))) := by
  let c := G2.structureConstant ht i j / 2
  let d := c * (G2.structureConstant ht i k / 3)
  let a := c * (G2.structureConstant ht k j / 3)
  let x r (s : A) := chevalleyRootSubgroup ρ M hM hnil r A (Multiplicative.ofAdd s)
  obtain ⟨_, _, hjl, hjm, _, hkm, hlm⟩ :=
    g2_short_pair_vanishing_brackets hij hik hkj
  have H (r s) (hrs : ⁅G2.chevalleySystem ht r, G2.chevalleySystem ht s⁆ = 0) (p q : A) :
      Commute (x r p) (x s q) :=
    commute_chevalleyRootSubgroup_of_lie_eq_zero ρ M hM hnil hrs A p q
  let t := (G2.structureConstant ht j k : A) * (v * ((c : A) * (2 * u * v)))
  have hswap : x j v * x k ((c : A) * (2 * u * v)) =
      x k ((c : A) * (2 * u * v)) * x m t * x j v :=
    chevalleyRootSubgroup_mul_of_add ρ M hM hnil
      (hkj.trans (add_comm _ _)) hjm hkm A v ((c : A) * (2 * u * v))
  have hprod := chevalleyRootSubgroup_mul_of_g2_short_pair ρ M hM hnil hij hik hkj A u v
  have hm : x m t * x m ((a : A) * (3 * u * v ^ 2)) =
      x m (-(a : A) * (3 * u * v ^ 2)) := by
    rw [← map_mul, ← ofAdd_add]
    congr 2
    obtain ⟨_, _, ha⟩ := g2_short_pair_coefficients hij hik hkj
    have hn : (G2.structureConstant ht j k : A) =
        -3 * (G2.structureConstant ht k j / 3 : ℤ) := by
      rw [G2.structureConstant_skew (ht := ht) k j, Int.cast_neg, ← ha, Int.cast_mul]
      simp
    dsimp [t, a]
    rw [hn, Int.cast_mul]
    ring
  calc
    ⁅x i u, x j v⁆ = MulAut.conj (x j v)
        (x k ((c : A) * (2 * u * v)) * x l ((d : A) * (3 * u ^ 2 * v)) *
          x m ((a : A) * (3 * u * v ^ 2))) := by
      rw [commutatorElement_def, hprod]
      simp [x, c, d, a, MulAut.conj_apply, mul_assoc]
    _ = (x k ((c : A) * (2 * u * v)) * x m t) *
        x l ((d : A) * (3 * u ^ 2 * v)) * x m ((a : A) * (3 * u * v ^ 2)) := by
      simp only [map_mul, MulAut.conj_apply]
      rw [hswap, (H j l hjl _ _).eq, (H j m hjm _ _).eq]
      simp only [mul_inv_cancel_right]
    _ = x k ((c : A) * (2 * u * v)) * x l ((d : A) * (3 * u ^ 2 * v)) *
        x m (-(a : A) * (3 * u * v ^ 2)) := by
      -- The long-root factors commute; combine the two parameters in the last root subgroup.
      rw [mul_assoc _ (x m t), (H l m hlm _ _).symm.eq, ← mul_assoc, mul_assoc, hm]

end

end TauCeti.DynkinType
