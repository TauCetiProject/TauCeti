/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CongruenceBCHGroup
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Exponential.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.BCH
import TauCeti.Algebra.Coalgebra.Convolution.BCH
import TauCeti.Algebra.Coalgebra.Convolution.PowerSeries
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# The Baker–Campbell–Hausdorff law for the congruence subgroups of the positive loop group

Let `G` be the affine group over a commutative ring `k` with commutative coordinate Hopf algebra
`H`, let `R` be a commutative `k`-algebra which is a `ℚ`-algebra, possibly nonreduced, and let
`N ≥ 1`. The exponential `exp_N : t ^ N 𝔤_R⟦t⟧ → K_N(R)`
(`TauCeti.HopfAlgebra.congruenceLoopExpEquiv`) is a bijection onto the congruence subgroup of loops
congruent to `1` modulo `t ^ N`. This file proves that it carries the Baker–Campbell–Hausdorff
product to the product of loops, so that it is an isomorphism of groups
`TauCeti.HopfAlgebra.congruenceLoopExpMulEquiv`, natural in `R` and compatible with the inclusions
`K_N'(R) ≤ K_N(R)`.

The identity is checked modulo each `t ^ M`. There the tangent vectors act through the nilpotent
Lie algebra `t ^ N 𝔤_R⟦t⟧ ⧸ t ^ M 𝔤_R⟦t⟧`, which maps to the convolution algebra of linear maps
`H → R⟦t⟧ ⧸ (t ^ M)`, and the finite exponential of the image of a BCH product is the product of
the exponentials (`LieHom.exp_map_bch_of_forall_mem`).

The exponential also matches the levels: `exp_N d` lies in `K_M(R)` exactly when `d` has level
`t ^ M`. So it induces isomorphisms on finite jets
`(t ^ N 𝔤_R⟦t⟧ ⧸ t ^ M 𝔤_R⟦t⟧, BCH) ≃* K_N(R) ⧸ K_M(R)`
(`TauCeti.HopfAlgebra.congruenceLoopQuotientExpMulEquiv`), which commute with the projections from
`K_N(R)` and with the transition maps in `N` and `M`; on the groups `K_N(R) ⧸ K_M(R)` these are
Mathlib's `QuotientGroup.quotientMapSubgroupOfOfLe`.

## Main definitions

* `TauCeti.HopfAlgebra.congruenceLoopExpMulEquiv`: the isomorphism `(t ^ N 𝔤_R⟦t⟧, BCH) ≃* K_N(R)`.
* `TauCeti.HopfAlgebra.congruenceLoopQuotientExpMulEquiv`: the isomorphism on finite jets.

## Main results

* `TauCeti.HopfAlgebra.congruenceLoopExpEquiv_congruenceLoopBCH`: the BCH law.
* `TauCeti.HopfAlgebra.congruenceLoopExpEquiv_neg`: the exponential of `-d` is the inverse loop.
* `TauCeti.HopfAlgebra.congruenceLoopExpEquiv_mem_congruenceSubgroup_iff`: the exponential matches
  the levels.
* `TauCeti.HopfAlgebra.coe_congruenceLoopExpMulEquiv_map`: naturality in `R` and `N`.
* `TauCeti.HopfAlgebra.ker_toQuotient_comp_congruenceLoopExpMulEquiv_symm`: the logarithm modulo
  `t ^ M` has kernel `K_M(R) ∩ K_N(R)`.
* `TauCeti.HopfAlgebra.congruenceLoopQuotientExpMulEquiv_toQuotient` and
  `TauCeti.HopfAlgebra.congruenceLoopQuotientExpMulEquiv_quotientMap`: the squares with the
  projections and with the transition maps commute.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1.
* M. Demazure and P. Gabriel, *Groupes algébriques*, Tome I, North-Holland (1970), Chapitre II,
  §6, no. 3.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer (1989), Chapter II, §6.
-/

public section

open WithConv PowerSeries Finset TensorProduct

namespace TauCeti

namespace HopfAlgebra

open _root_.TauCeti.Bialgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R] [Algebra ℚ R] {N : ℕ}

local notation "𝔩[" N "]" => congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})
local notation "𝔮[" N ", " M "]" => 𝔩[N] ⧸ LieIdeal.comap (LieIdeal.incl 𝔩[N]) 𝔩[M]
local notation "K[" N "]" => congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N})
local notation "R/t[" M "]" => R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ M}

attribute [local instance 100] LieRing.ofAssociativeRing

omit [Algebra ℚ R] in
variable (k H R) in
/-- Reduction modulo `t ^ M` of the convolution elements of the tangent vectors of level `t ^ N`, as
a homomorphism of Lie algebras over `R⟦t⟧`. -/
private noncomputable def loopReduction (N M : ℕ) :
    𝔩[N] →ₗ⁅R⟦X⟧⁆ WithConv (H →ₗ[k] R/t[M]) where
  toFun d := (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
    (Derivation.toConvLieHom (d : Derivation k H (CounitAlgebra k H R⟦X⟧)))
  map_add' d e := by simp only [LieSubmodule.coe_add, map_add]
  map_smul' b d := ofConv_injective (LinearMap.ext fun h => by
    rw [LieSubmodule.coe_smul, map_smul]
    simp only [AlgHom.convPostcomp_apply_ofConv, ofConv_smul, LinearMap.comp_apply,
      LinearMap.smul_apply, AlgHom.toLinearMap_apply, RingHom.id_apply]
    rw [Ideal.Quotient.mkₐ_eq_mk, ← Ideal.Quotient.mkₐ_eq_mk R⟦X⟧, map_smul])
  map_lie' {d e} := by
    simp only [LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, map_sub, map_mul]

omit [Algebra ℚ R] in
/-- `loopReduction` in the form in which the reduction of the exponential is stated. -/
private theorem loopReduction_apply (N M : ℕ) (d : 𝔩[N]) :
    loopReduction k H R N M d = (Ideal.Quotient.mkₐ k (Ideal.span {(X : R⟦X⟧) ^ M})).convPostcomp
      (toConv ((CounitAlgebra.algEquivSelf k H R⟦X⟧).toLinearMap ∘ₗ
        ((d : Derivation k H (CounitAlgebra k H R⟦X⟧)) : H →ₗ[k] CounitAlgebra k H R⟦X⟧))) := by
  -- After rewriting to `toConvLieHom` the right-hand side is the definition of `loopReduction`.
  rw [← Derivation.toConvLieHom_apply]
  rfl

omit [Algebra ℚ R] in
/-- The reduction modulo `t ^ M` vanishes exactly on the tangent vectors of level `t ^ M`. -/
private theorem loopReduction_eq_zero_iff {N M : ℕ} {d : 𝔩[N]} :
    loopReduction k H R N M d = 0 ↔ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ∈ 𝔩[M] := by
  rw [loopReduction_apply, Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff,
    mem_congruenceTangent_iff_toConv]

/-- **The Baker–Campbell–Hausdorff law.** The exponential `exp_N : t ^ N 𝔤_R⟦t⟧ → K_N(R)` takes the
BCH product to the product of loops. -/
theorem congruenceLoopExpEquiv_congruenceLoopBCH [NeZero N] (d e : 𝔩[N]) :
    (congruenceLoopExpEquiv k H R (NeZero.ne N) (congruenceLoopBCH d e) :
        WithConv (H →ₐ[k] R⟦X⟧)) =
      congruenceLoopExpEquiv k H R (NeZero.ne N) d *
        congruenceLoopExpEquiv k H R (NeZero.ne N) e := by
  refine toConv_toLinearMap_injective
    (WithConv.eq_of_forall_convPostcomp_mkₐ_eq iInf_span_X_pow_eq_bot fun M => ?_)
  simp only [AlgHom.toLinearMap_convMul, map_mul, convPostcomp_mkₐ_congruenceLoopExpEquiv_apply]
  -- The reduction factors through the nilpotent quotient `𝔮[N, M]`, where the BCH product is `bch`.
  have hker : LieIdeal.comap (LieIdeal.incl 𝔩[N]) 𝔩[M] ≤ (loopReduction k H R N M).ker :=
    fun x hx => LieHom.mem_ker.2 (loopReduction_eq_zero_iff.2 (by
      rwa [LieIdeal.mem_comap, LieIdeal.incl_apply] at hx))
  have h := (LieIdeal.liftQ _ _ hker).toRatLieHom.exp_map_bch_of_forall_mem
    (isNilpotent_map_mk_span_X_pow (NeZero.ne N) M) (fun x a => by
    obtain ⟨x, rfl⟩ := LieIdeal.surjective_mkQ _ x
    rw [LieHom.toRatLieHom_apply, LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, loopReduction_apply]
    exact Ideal.mem_map_of_mem _ (mem_congruenceTangent_iff_toConv.1 x.property a))
    (LieSubmodule.Quotient.mk d) (LieSubmodule.Quotient.mk e)
  simpa only [← mk_congruenceLoopBCH, LieHom.toRatLieHom_apply, LieIdeal.liftQ_apply,
    loopReduction_apply] using h

/-- **The exponential matches the levels.** The exponential of a tangent vector `d` lies in `K_M(R)`
exactly when `d` has level `t ^ M`. -/
theorem congruenceLoopExpEquiv_mem_congruenceSubgroup_iff (hN : N ≠ 0) {M : ℕ} (d : 𝔩[N]) :
    (congruenceLoopExpEquiv k H R hN d : WithConv (H →ₐ[k] R⟦X⟧)) ∈ K[M] ↔
      (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ∈ 𝔩[M] := by
  rw [mem_congruenceSubgroup_iff_toLinearMap_sub_one,
    ← Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff, map_sub, map_one, sub_eq_zero,
    convPostcomp_mkₐ_congruenceLoopExpEquiv_apply, ← loopReduction_apply,
    ← loopReduction_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => by rw [h, IsNilpotent.exp_zero]⟩
  have hnil : IsNilpotent (loopReduction k H R N M d) := by
    rw [loopReduction_apply]
    exact isNilpotent_convPostcomp_mkₐ (fun a => (dvd_pow_self X hN).trans
      (Ideal.mem_span_singleton.1 (mem_congruenceTangent_iff_toConv.1 d.property a))) M
  have hlog := congrArg IsNilpotent.log h
  rwa [IsNilpotent.log_exp hnil, IsNilpotent.log_one] at hlog

variable [NeZero N]

variable (k H R N) in
/-- **The exponential isomorphism of the congruence subgroup.** For `N ≠ 0` and a commutative
`ℚ`-algebra `R`, the exponential is an isomorphism of groups from `t ^ N 𝔤_R⟦t⟧`, with the
Baker–Campbell–Hausdorff law, onto the congruence subgroup `K_N(R)` of the positive loop group. -/
noncomputable def congruenceLoopExpMulEquiv : CongruenceBCHGroup k H R N ≃* K[N] where
  toEquiv := CongruenceBCHGroup.log.trans (congruenceLoopExpEquiv k H R (NeZero.ne N))
  map_mul' a b := Subtype.ext <| by
    simpa only [Equiv.toFun_as_coe, Equiv.trans_apply, CongruenceBCHGroup.log_mul,
      Subgroup.coe_mul] using congruenceLoopExpEquiv_congruenceLoopBCH (CongruenceBCHGroup.log a)
        (CongruenceBCHGroup.log b)

/-- The underlying map of `congruenceLoopExpMulEquiv` is the exponential of tangent vectors. -/
@[simp]
theorem congruenceLoopExpMulEquiv_apply (a : CongruenceBCHGroup k H R N) :
    congruenceLoopExpMulEquiv k H R N a =
      congruenceLoopExpEquiv k H R (NeZero.ne N) (CongruenceBCHGroup.log a) :=
  (rfl)

/-- The inverse of `congruenceLoopExpMulEquiv` is the logarithm of loops. -/
@[simp]
theorem congruenceLoopExpMulEquiv_symm_apply (g : K[N]) :
    (congruenceLoopExpMulEquiv k H R N).symm g =
      CongruenceBCHGroup.exp ((congruenceLoopExpEquiv k H R (NeZero.ne N)).symm g) :=
  (MulEquiv.symm_apply_eq _).2 (by simp)

/-- **Naturality in the coefficients and the level.** The exponential isomorphisms commute with a
change of coefficients `f : R → S` and with the inclusions of levels for `N ≤ N'`. -/
theorem coe_congruenceLoopExpMulEquiv_map {S : Type*} [CommRing S] [Algebra k S] [Algebra ℚ S]
    {N' : ℕ} [NeZero N'] (f : R →ₐ[k] S) (h : N ≤ N') (a : CongruenceBCHGroup k H R N') :
    (congruenceLoopExpMulEquiv k H S N (CongruenceBCHGroup.map f h a) :
        WithConv (H →ₐ[k] S⟦X⟧)) =
      AlgHom.mapValue (PowerSeries.mapAlgHom f)
        (congruenceLoopExpMulEquiv k H R N' a : WithConv (H →ₐ[k] R⟦X⟧)) := by
  rw [congruenceLoopExpMulEquiv_apply, congruenceLoopExpMulEquiv_apply,
    mapValue_congruenceLoopExpEquiv, congruenceLoopExpEquiv_apply_of_le (NeZero.ne N) h]
  congr 3
  exact Subtype.ext (CongruenceBCHGroup.coe_log_map f h a)

/-- **Compatibility in `N`.** The exponential isomorphisms commute with the inclusions
`t ^ N' 𝔤_R⟦t⟧ ⊆ t ^ N 𝔤_R⟦t⟧` and `K_N'(R) ≤ K_N(R)`, for `N ≤ N'`. -/
theorem coe_congruenceLoopExpMulEquiv_map_id {N' : ℕ} [NeZero N'] (h : N ≤ N')
    (a : CongruenceBCHGroup k H R N') :
    (congruenceLoopExpMulEquiv k H R N (CongruenceBCHGroup.map (AlgHom.id k R) h a) :
        WithConv (H →ₐ[k] R⟦X⟧)) = congruenceLoopExpMulEquiv k H R N' a := by
  rw [congruenceLoopExpMulEquiv_apply, congruenceLoopExpMulEquiv_apply,
    congruenceLoopExpEquiv_apply_of_le (NeZero.ne N) h]
  congr 3
  exact Subtype.ext (CongruenceBCHGroup.coe_log_map_id h a)

/-- The exponential of `-d` is the inverse of the loop `exp d`. -/
@[simp]
theorem congruenceLoopExpEquiv_neg (d : 𝔩[N]) :
    congruenceLoopExpEquiv k H R (NeZero.ne N) (-d) =
      (congruenceLoopExpEquiv k H R (NeZero.ne N) d)⁻¹ := by
  simpa using map_inv (congruenceLoopExpMulEquiv k H R N) (CongruenceBCHGroup.exp d)

/-- The logarithm of a loop in `K_N(R)` has level `t ^ M` exactly when the loop lies in `K_M(R)`:
the kernel of the logarithm followed by the projection to the finite jets is `K_M(R) ∩ K_N(R)`, as a
subgroup of `K_N(R)`. -/
theorem ker_toQuotient_comp_congruenceLoopExpMulEquiv_symm (M : ℕ) :
    ((CongruenceBCHGroup.toQuotient M).comp
      (congruenceLoopExpMulEquiv k H R N).symm.toMonoidHom).ker = (K[M]).subgroupOf K[N] := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    CongruenceBCHGroup.mem_ker_toQuotient,
    ← congruenceLoopExpEquiv_mem_congruenceSubgroup_iff (NeZero.ne N)]
  simp [Subgroup.mem_subgroupOf]

variable (k H R N) in
/-- **The exponential isomorphism on finite jets.** For `N ≠ 0` and every `M`, the exponential
induces an isomorphism from the BCH group of the nilpotent Lie algebra `t ^ N 𝔤_R⟦t⟧ ⧸ t ^ M 𝔤_R⟦t⟧`
onto `K_N(R) ⧸ K_M(R)`; for `M ≤ N` both sides are trivial. -/
noncomputable def congruenceLoopQuotientExpMulEquiv (M : ℕ) :
    BCHGroup 𝔮[N, M] ≃* K[N] ⧸ (K[M]).subgroupOf K[N] :=
  (QuotientGroup.liftEquiv (φ := (CongruenceBCHGroup.toQuotient M).comp
      (congruenceLoopExpMulEquiv k H R N).symm.toMonoidHom) _
    ((CongruenceBCHGroup.toQuotient_surjective M).comp (MulEquiv.surjective _))
    (ker_toQuotient_comp_congruenceLoopExpMulEquiv_symm M).symm).symm

/-- The exponential isomorphisms commute with the projections to the finite jets. -/
@[simp]
theorem congruenceLoopQuotientExpMulEquiv_toQuotient (M : ℕ) (a : CongruenceBCHGroup k H R N) :
    congruenceLoopQuotientExpMulEquiv k H R N M (CongruenceBCHGroup.toQuotient M a) =
      (congruenceLoopExpMulEquiv k H R N a : K[N] ⧸ (K[M]).subgroupOf K[N]) := by
  rw [congruenceLoopQuotientExpMulEquiv, MulEquiv.symm_apply_eq, QuotientGroup.liftEquiv_coe]
  simp

/-- The inverse of the isomorphism on finite jets sends the class of a loop to the class of its
logarithm. -/
@[simp]
theorem congruenceLoopQuotientExpMulEquiv_symm_mk (M : ℕ) (g : K[N]) :
    (congruenceLoopQuotientExpMulEquiv k H R N M).symm (g : K[N] ⧸ (K[M]).subgroupOf K[N]) =
      CongruenceBCHGroup.toQuotient M ((congruenceLoopExpMulEquiv k H R N).symm g) := by
  rw [MulEquiv.symm_apply_eq, congruenceLoopQuotientExpMulEquiv_toQuotient,
    MulEquiv.apply_symm_apply]

/-- **The transition squares.** The exponential isomorphisms on finite jets commute with the
transition maps for `N ≤ N'` and `M ≤ M'`. -/
theorem congruenceLoopQuotientExpMulEquiv_quotientMap {N' : ℕ} [NeZero N'] {M M' : ℕ} (hN : N ≤ N')
    (hM : M ≤ M') (b : BCHGroup 𝔮[N', M']) :
    congruenceLoopQuotientExpMulEquiv k H R N M (CongruenceBCHGroup.quotientMap hN hM b) =
      QuotientGroup.quotientMapSubgroupOfOfLe (congruenceSubgroup_span_X_pow_antitone k H R hM)
        (congruenceSubgroup_span_X_pow_antitone k H R hN)
        (congruenceLoopQuotientExpMulEquiv k H R N' M' b) := by
  obtain ⟨a, rfl⟩ := CongruenceBCHGroup.toQuotient_surjective M' b
  rw [CongruenceBCHGroup.quotientMap_toQuotient, congruenceLoopQuotientExpMulEquiv_toQuotient,
    congruenceLoopQuotientExpMulEquiv_toQuotient,
    QuotientGroup.quotientMapSubgroupOfOfLe_mk]
  congr 1
  exact Subtype.ext (by rw [coe_congruenceLoopExpMulEquiv_map_id, Subgroup.coe_inclusion])

end HopfAlgebra

end TauCeti
