/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Congruence
public import TauCeti.Algebra.Lie.Free.BCH.Evaluation
public import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.AdicSum

/-!
# The Baker–Campbell–Hausdorff group of tangent vectors of level `t ^ N`

Let `G` be an affine monoid over a commutative ring `k` with commutative coordinate bialgebra `H`,
let `R` be a commutative `k`-algebra which is a `ℚ`-algebra, and let `N ≥ 1`. The tangent vectors
`t ^ N 𝔤_R⟦t⟧` at the identity of `G(R⟦t⟧)` with values in `(t ^ N)`
(`TauCeti.Bialgebra.congruenceTangent`) form a Lie algebra over `R⟦t⟧`. It is not nilpotent in
general, but its quotient by the tangent vectors of level `t ^ M` is, because brackets multiply
levels. The degree-`n` term of the Baker–Campbell–Hausdorff series of two elements has values in
`(t ^ (N n))`, so the series converges `t`-adically. Its sum is the **BCH product**
`TauCeti.Bialgebra.congruenceLoopBCH`. Modulo each `t ^ M` it is the BCH product of the nilpotent
quotient (`TauCeti.Bialgebra.mk_congruenceLoopBCH`), and a tangent vector is determined by its
classes modulo all `t ^ M`, so the group laws follow from those of nilpotent Lie algebras.

The resulting group is `TauCeti.CongruenceBCHGroup k H R N`, a type synonym for `t ^ N 𝔤_R⟦t⟧`. It
is functorial in `R` and `N` (`TauCeti.CongruenceBCHGroup.map`), and it maps onto the BCH groups of
its nilpotent quotients (`TauCeti.CongruenceBCHGroup.toQuotient`), compatibly with the transition
maps between them (`TauCeti.CongruenceBCHGroup.quotientMap_toQuotient`). When `H` is a Hopf algebra
the exponential identifies it with the congruence subgroup `K_N(R)` of the positive loop group; see
`TauCeti.Algebra.AlgebraicGroup.LoopGroup.Exponential.BCH`.

## Main definitions

* `TauCeti.Bialgebra.congruenceLoopBCH`: the `t`-adic sum of the BCH series.
* `TauCeti.CongruenceBCHGroup`: the group `t ^ N 𝔤_R⟦t⟧` under the BCH product.
* `TauCeti.CongruenceBCHGroup.toQuotient`: the projection to the BCH group of
  `t ^ N 𝔤_R⟦t⟧ ⧸ t ^ M 𝔤_R⟦t⟧`.
* `TauCeti.CongruenceBCHGroup.map`, `TauCeti.CongruenceBCHGroup.quotientMap`: the homomorphisms
  induced by a change of coefficients and by a change of levels.

## Main results

* `TauCeti.Bialgebra.coeff_algEquivSelf_congruenceLoopBCH_apply`: each coefficient of the BCH
  product is that of a finite partial sum of the series.
* `TauCeti.Bialgebra.congruenceLoopBCH_sub_sum_mem`: the partial sums converge to it.
* `TauCeti.Bialgebra.mk_congruenceLoopBCH`: its class modulo `t ^ M`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer (1989), Chapter II, §6, for
  the Baker–Campbell–Hausdorff series and the group law it defines.
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.1.
-/

public section

open WithConv PowerSeries Finset TensorProduct

namespace TauCeti

namespace Bialgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing R]
  [Algebra k R]

local notation "𝔩[" N "]" => congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})
local notation "𝔮[" N ", " M "]" => 𝔩[N] ⧸ LieIdeal.comap (LieIdeal.incl 𝔩[N]) 𝔩[M]

/-- A tangent vector has level `t ^ N` exactly when its values are divisible by `t ^ N`. -/
theorem mem_congruenceTangent_span_X_pow_iff {N : ℕ} {d : Derivation k H (CounitAlgebra k H R⟦X⟧)} :
    d ∈ 𝔩[N] ↔ ∀ h, X ^ N ∣ CounitAlgebra.algEquivSelf k H R⟦X⟧ (d h) := by
  simp only [mem_congruenceTangent_iff, Ideal.mem_span_singleton]

/-- The levels `t ^ N` decrease with `N`. -/
theorem congruenceTangent_span_X_pow_antitone : Antitone fun N : ℕ => 𝔩[N] :=
  fun _ _ h => congruenceTangent_mono (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X h))

/-- The `n`-fold bracket by a tangent vector of level `t ^ N` takes every tangent vector to one of
level `t ^ (N n)`. -/
theorem ad_pow_apply_mem_congruenceTangent_span_X_pow {N M n : ℕ} (hM : M ≤ N * n) (d : 𝔩[N])
    (e : Derivation k H (CounitAlgebra k H R⟦X⟧)) :
    (LieAlgebra.ad k _ (d : Derivation k H (CounitAlgebra k H R⟦X⟧)) ^ n) e ∈ 𝔩[M] := by
  have h := ad_pow_apply_mem_congruenceTangent (J := ⊤) (e := e) d.property (by simp) n
  rw [Ideal.mul_top, Ideal.span_singleton_pow, ← pow_mul] at h
  exact congruenceTangent_span_X_pow_antitone hM h

/-- The tangent vectors of level `t ^ N` modulo those of level `t ^ M` form a nilpotent Lie algebra
if `N ≠ 0`. -/
instance isNilpotent_congruenceTangent_span_X_pow_quotient (N M : ℕ) [NeZero N] :
    LieRing.IsNilpotent 𝔮[N, M] :=
  isNilpotent_congruenceTangent_quotient (span_X_pow_pow_le (NeZero.ne N) M)

/-- Two tangent vectors of level `t ^ N` have the same class modulo level `t ^ M` exactly when their
difference has level `t ^ M`. -/
private theorem mk_eq_mk_iff {N M : ℕ} {d e : 𝔩[N]} :
    (LieSubmodule.Quotient.mk d : 𝔮[N, M]) = LieSubmodule.Quotient.mk e ↔
      ((d - e : 𝔩[N]) : Derivation k H (CounitAlgebra k H R⟦X⟧)) ∈ 𝔩[M] := by
  simp only [← LieIdeal.mkQ_apply]
  rw [← sub_eq_zero, ← map_sub, LieIdeal.mkQ_eq_zero, LieIdeal.mem_comap, LieIdeal.incl_apply]

/-- A tangent vector of level `t ^ N` is determined by its classes modulo all levels `t ^ M`. -/
theorem congruenceTangent_eq_of_forall_mk_eq {N : ℕ} {d e : 𝔩[N]}
    (h : ∀ M, (LieSubmodule.Quotient.mk d : 𝔮[N, M]) = LieSubmodule.Quotient.mk e) : d = e := by
  refine Subtype.ext (sub_eq_zero.1 (Derivation.ext fun a =>
    (CounitAlgebra.algEquivSelf k H R⟦X⟧).injective (PowerSeries.ext fun m => ?_)))
  have hm : ((d - e : 𝔩[N]) : Derivation k H (CounitAlgebra k H R⟦X⟧)) ∈ 𝔩[m + 1] :=
    mk_eq_mk_iff.1 (h (m + 1))
  rw [LieSubmodule.coe_sub] at hm
  rw [zero_apply, map_zero, map_zero]
  exact X_pow_dvd_iff.1 (mem_congruenceTangent_span_X_pow_iff.1 hm a) m m.lt_succ_self

variable [Algebra ℚ R] {N : ℕ}

/-- The degree-`n` term of the BCH series on `t ^ N 𝔤_R⟦t⟧` has values in `(t ^ (N n))`. -/
theorem X_pow_dvd_algEquivSelf_bchSeriesTerm_apply (d e : 𝔩[N]) (n : ℕ) (h : H) :
    X ^ (N * n) ∣ CounitAlgebra.algEquivSelf k H R⟦X⟧
      (((bchSeriesTerm d e n : 𝔩[N]) : Derivation k H (CounitAlgebra k H R⟦X⟧)) h) := by
  cases n with
  | zero =>
    rw [mul_zero, pow_zero]
    exact one_dvd _
  | succ n =>
    have := coe_mem_congruenceTangent_pow_of_mem_lowerCentralSeries
      (bchSeriesTerm_succ_mem_lowerCentralSeries d e n)
    rw [Ideal.span_singleton_pow, ← pow_mul] at this
    exact mem_congruenceTangent_span_X_pow_iff.1 this h

omit [Algebra ℚ R] in
/-- The convolution element of a finite sum of tangent vectors of level `t ^ N` is the sum of the
convolution elements. -/
private theorem ofConv_toConvLieHom_sum_apply {ι : Type*} (s : Finset ι) (d : ι → 𝔩[N]) (h : H) :
    (Derivation.toConvLieHom
        ((∑ i ∈ s, d i : 𝔩[N]) : Derivation k H (CounitAlgebra k H R⟦X⟧))).ofConv h =
      ∑ i ∈ s, (Derivation.toConvLieHom
        (d i : Derivation k H (CounitAlgebra k H R⟦X⟧))).ofConv h := by
  rw [AddSubmonoidClass.coe_finsetSum, map_sum, ofConv_sum, LinearMap.sum_apply]

/-- The `t`-adic sum of the BCH series, as a linear map `H → R⟦t⟧`. -/
private noncomputable def bchAdicSum (d e : 𝔩[N]) : WithConv (H →ₗ[k] R⟦X⟧) :=
  toConv <| adicSum fun n => (Derivation.toConvLieHom
    ((bchSeriesTerm d e n : 𝔩[N]) : Derivation k H (CounitAlgebra k H R⟦X⟧))).ofConv

/-- The `m`-th coefficient of the `t`-adic sum is that of the partial sum up to degree `m`. -/
private theorem coeff_bchAdicSum_apply (d e : 𝔩[N]) (m : ℕ) (h : H) :
    coeff m ((bchAdicSum d e).ofConv h) = coeff m (CounitAlgebra.algEquivSelf k H R⟦X⟧
      (((∑ n ∈ range (m + 1), bchSeriesTerm d e n : 𝔩[N]) :
        Derivation k H (CounitAlgebra k H R⟦X⟧)) h)) := by
  rw [bchAdicSum, ofConv_toConv, coeff_adicSum_apply, ← Derivation.ofConv_toConvLieHom_apply,
    ofConv_toConvLieHom_sum_apply]

/-- The Leibniz rule holds in each coefficient, where the `t`-adic sum is a finite sum of tangent
vectors. -/
private theorem toConv_bchAdicSum_comp_mul' (d e : 𝔩[N]) :
    toConv ((bchAdicSum d e).ofConv ∘ₗ LinearMap.mul' k H) =
      mulTensor 1 (bchAdicSum d e) + mulTensor (bchAdicSum d e) 1 := by
  refine ofConv_injective (TensorProduct.ext' fun a b => PowerSeries.ext fun m => ?_)
  have h := congrArg (fun F => coeff m (F.ofConv (a ⊗ₜ[k] b)))
    ((∑ n ∈ range (m + 1), bchSeriesTerm d e n : 𝔩[N]) :
      Derivation k H (CounitAlgebra k H R⟦X⟧)).toConv_algEquivSelf_comp_comp_mul'
  -- The counit has values in `k`, so multiplying by it acts on each coefficient separately.
  simpa only [LinearMap.comp_apply, LinearMap.mul'_apply, ofConv_add, LinearMap.add_apply,
    mulTensor_apply_tmul, LinearMap.convOne_apply, map_add, PowerSeries.algebraMap_apply,
    coeff_C_mul, coeff_mul_C, coeff_bchAdicSum_apply, AlgEquiv.toLinearMap_apply,
    Derivation.coeFn_coe] using h

/-- The **Baker–Campbell–Hausdorff product** on the tangent vectors `t ^ N 𝔤_R⟦t⟧` of level `t ^ N`:
the `t`-adic sum `d + e + ½ ⁅d, e⁆ + ⋯` of the BCH series `TauCeti.bchSeriesTerm d e`. The `m`-th
coefficient is taken from the partial sum up to degree `m`; for `N ≠ 0` the partial sums converge to
this value (`TauCeti.Bialgebra.congruenceLoopBCH_sub_sum_mem`). -/
noncomputable def congruenceLoopBCH (d e : 𝔩[N]) : 𝔩[N] :=
  ⟨Derivation.ofConvLeibniz (bchAdicSum d e) (toConv_bchAdicSum_comp_mul' d e),
    mem_congruenceTangent_span_X_pow_iff.2 fun h => X_pow_dvd_iff.2 fun m hm => by
      rw [Derivation.ofConvLeibniz_apply, AlgEquiv.apply_symm_apply, coeff_bchAdicSum_apply]
      exact X_pow_dvd_iff.1 (mem_congruenceTangent_span_X_pow_iff.1 (Subtype.property _) h) m hm⟩

/-- The convolution element of the BCH product is the `t`-adic sum of the series. -/
private theorem toConvLieHom_congruenceLoopBCH (d e : 𝔩[N]) :
    Derivation.toConvLieHom (congruenceLoopBCH d e : Derivation k H (CounitAlgebra k H R⟦X⟧)) =
      bchAdicSum d e := by
  rw [Derivation.toConvLieHom_apply, congruenceLoopBCH,
    Derivation.toConv_algEquivSelf_comp_ofConvLeibniz]

/-- **The BCH series.** The `m`-th coefficient of the BCH product is that of the partial sum of the
series up to degree `m`. -/
theorem coeff_algEquivSelf_congruenceLoopBCH_apply (d e : 𝔩[N]) (m : ℕ) (h : H) :
    coeff m (CounitAlgebra.algEquivSelf k H R⟦X⟧
      ((congruenceLoopBCH d e : Derivation k H (CounitAlgebra k H R⟦X⟧)) h)) =
      coeff m (CounitAlgebra.algEquivSelf k H R⟦X⟧
        (((∑ n ∈ range (m + 1), bchSeriesTerm d e n : 𝔩[N]) :
          Derivation k H (CounitAlgebra k H R⟦X⟧)) h)) := by
  rw [← coeff_bchAdicSum_apply, congruenceLoopBCH, Derivation.ofConvLeibniz_apply,
    AlgEquiv.apply_symm_apply]

/-- **Convergence of the BCH series.** For `N ≠ 0`, the BCH product agrees with the sum of the terms
of degree less than `M` of the BCH series modulo `t ^ M`. -/
theorem congruenceLoopBCH_sub_sum_mem [NeZero N] (d e : 𝔩[N]) (M : ℕ) :
    ((congruenceLoopBCH d e - ∑ n ∈ range M, bchSeriesTerm d e n : 𝔩[N]) :
      Derivation k H (CounitAlgebra k H R⟦X⟧)) ∈ 𝔩[M] := by
  refine mem_congruenceTangent_span_X_pow_iff.2 fun h => ?_
  have hterm (n : ℕ) (h : H) : X ^ n ∣ (Derivation.toConvLieHom
      ((bchSeriesTerm d e n : 𝔩[N]) : Derivation k H (CounitAlgebra k H R⟦X⟧))).ofConv h := by
    rw [Derivation.ofConv_toConvLieHom_apply]
    exact (pow_dvd_pow X (Nat.le_mul_of_pos_left n (NeZero.pos N))).trans
      (X_pow_dvd_algEquivSelf_bchSeriesTerm_apply d e n h)
  rw [← Derivation.ofConv_toConvLieHom_apply, LieSubmodule.coe_sub, map_sub, ofConv_sub,
    LinearMap.sub_apply, ofConv_toConvLieHom_sum_apply, toConvLieHom_congruenceLoopBCH, bchAdicSum,
    ofConv_toConv]
  exact X_pow_dvd_adicSum_apply_sub hterm M h

/-- **Reduction of the BCH product.** The class of the BCH product modulo level `t ^ M` is the BCH
product of the classes in the nilpotent Lie algebra `t ^ N 𝔤_R⟦t⟧ ⧸ t ^ M 𝔤_R⟦t⟧`. -/
theorem mk_congruenceLoopBCH [NeZero N] (M : ℕ) (d e : 𝔩[N]) :
    (LieSubmodule.Quotient.mk (congruenceLoopBCH d e) : 𝔮[N, M]) =
      bch (LieSubmodule.Quotient.mk d) (LieSubmodule.Quotient.mk e) := by
  -- Modulo `t ^ M` the quotient has class at most `M`, so both sides are the sum of the terms of
  -- degree at most `M`.
  rw [bch_eq_sum_bchSeriesTerm
    (lowerCentralSeries_congruenceTangent_quotient_eq_bot (span_X_pow_pow_le (NeZero.ne N) M))]
  have hsum : ∑ n ∈ range (M + 1), bchSeriesTerm (LieSubmodule.Quotient.mk d : 𝔮[N, M])
      (LieSubmodule.Quotient.mk e) n =
        LieSubmodule.Quotient.mk (∑ n ∈ range (M + 1), bchSeriesTerm d e n) := by
    simp only [← LieIdeal.mkQ_apply, map_sum, LieHom.map_bchSeriesTerm]
  rw [hsum]
  exact mk_eq_mk_iff.2 (congruenceTangent_span_X_pow_antitone M.le_succ
    (congruenceLoopBCH_sub_sum_mem d e (M + 1)))

/-- The BCH product is associative. -/
theorem congruenceLoopBCH_assoc [NeZero N] (d e f : 𝔩[N]) :
    congruenceLoopBCH (congruenceLoopBCH d e) f = congruenceLoopBCH d (congruenceLoopBCH e f) :=
  congruenceTangent_eq_of_forall_mk_eq fun M => by simp only [mk_congruenceLoopBCH, bch_assoc]

/-- For commuting tangent vectors the BCH product is the sum. -/
theorem congruenceLoopBCH_eq_add_of_lie_eq_zero [NeZero N] {d e : 𝔩[N]} (h : ⁅d, e⁆ = 0) :
    congruenceLoopBCH d e = d + e :=
  congruenceTangent_eq_of_forall_mk_eq fun M => by
    rw [mk_congruenceLoopBCH, bch_eq_add_of_lie_eq_zero] <;>
      simp only [← LieIdeal.mkQ_apply, ← LieHom.map_lie, h, map_zero, map_add]

/-- `0` is a right identity for the BCH product. -/
@[simp]
theorem congruenceLoopBCH_zero [NeZero N] (d : 𝔩[N]) : congruenceLoopBCH d 0 = d := by
  rw [congruenceLoopBCH_eq_add_of_lie_eq_zero (lie_zero d), add_zero]

/-- `0` is a left identity for the BCH product. -/
@[simp]
theorem zero_congruenceLoopBCH [NeZero N] (d : 𝔩[N]) : congruenceLoopBCH 0 d = d := by
  rw [congruenceLoopBCH_eq_add_of_lie_eq_zero (zero_lie d), zero_add]

/-- `-d` is the inverse of `d` for the BCH product. -/
@[simp]
theorem neg_congruenceLoopBCH_cancel (d : 𝔩[N]) : congruenceLoopBCH (-d) d = 0 := by
  -- Every term of the series vanishes, so no convergence is needed.
  refine Subtype.ext (Derivation.ext fun a =>
    (CounitAlgebra.algEquivSelf k H R⟦X⟧).injective (PowerSeries.ext fun m => ?_))
  rw [coeff_algEquivSelf_congruenceLoopBCH_apply, sum_eq_zero fun n _ => bchSeriesTerm_neg_self d n]

end Bialgebra

section Group

open _root_.TauCeti.Bialgebra

variable (k H R : Type*) [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing R]
  [Algebra k R]

/-- The **Baker–Campbell–Hausdorff group** of level `t ^ N`: a type synonym for the tangent vectors
`t ^ N 𝔤_R⟦t⟧` of level `t ^ N`, which for `N ≠ 0` and a `ℚ`-algebra `R` is a group under the BCH
product `TauCeti.Bialgebra.congruenceLoopBCH`, with identity `0` and inverse `d ↦ -d`. It is
separate from `TauCeti.BCHGroup`, whose group law is defined for nilpotent Lie algebras only. -/
@[expose] def CongruenceBCHGroup (N : ℕ) : Type _ :=
  congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})

end Group

namespace CongruenceBCHGroup

open _root_.TauCeti.Bialgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing R]
  [Algebra k R] {N : ℕ}

local notation "𝔩[" N "]" => congruenceTangent k H (Ideal.span {(X : R⟦X⟧) ^ N})
local notation "𝔮[" N ", " M "]" => 𝔩[N] ⧸ LieIdeal.comap (LieIdeal.incl 𝔩[N]) 𝔩[M]

/-- The exponential `t ^ N 𝔤_R⟦t⟧ ≃ CongruenceBCHGroup k H R N`, the identity on the underlying
set. -/
def exp : 𝔩[N] ≃ CongruenceBCHGroup k H R N := Equiv.refl _

/-- The logarithm `CongruenceBCHGroup k H R N ≃ t ^ N 𝔤_R⟦t⟧`, the identity on the underlying
set. -/
def log : CongruenceBCHGroup k H R N ≃ 𝔩[N] := Equiv.refl _

/-- The logarithm of an exponential. -/
@[simp]
theorem log_exp (d : 𝔩[N]) : log (exp d) = d := (rfl)

/-- The exponential of a logarithm. -/
@[simp]
theorem exp_log (a : CongruenceBCHGroup k H R N) : exp (log a) = a := (rfl)

/-- The inverse of the exponential is the logarithm. -/
@[simp]
theorem exp_symm : (exp : 𝔩[N] ≃ CongruenceBCHGroup k H R N).symm = log := (rfl)

/-- The inverse of the logarithm is the exponential. -/
@[simp]
theorem log_symm : (log : CongruenceBCHGroup k H R N ≃ 𝔩[N]).symm = exp := (rfl)

noncomputable instance : One (CongruenceBCHGroup k H R N) := ⟨exp 0⟩

noncomputable instance : Inv (CongruenceBCHGroup k H R N) := ⟨fun a => exp (-log a)⟩

/-- The logarithm of the identity is `0`. -/
@[simp]
theorem log_one : log (1 : CongruenceBCHGroup k H R N) = 0 := (rfl)

/-- The logarithm of an inverse is the negative of the logarithm. -/
@[simp]
theorem log_inv (a : CongruenceBCHGroup k H R N) : log a⁻¹ = -log a := (rfl)

/-- The exponential of `0` is the identity. -/
@[simp]
theorem exp_zero : exp (0 : 𝔩[N]) = 1 := (rfl)

/-- The exponential of the negative is the inverse. -/
@[simp]
theorem exp_neg (d : 𝔩[N]) : exp (-d) = (exp d)⁻¹ := (rfl)

variable [Algebra ℚ R]

noncomputable instance : Mul (CongruenceBCHGroup k H R N) :=
  ⟨fun a b => exp (congruenceLoopBCH (log a) (log b))⟩

/-- The logarithm of a product is the BCH product of the logarithms. -/
@[simp]
theorem log_mul (a b : CongruenceBCHGroup k H R N) :
    log (a * b) = congruenceLoopBCH (log a) (log b) := (rfl)

/-- The product of two exponentials is the exponential of the BCH product. -/
theorem exp_mul_exp (d e : 𝔩[N]) : exp d * exp e = exp (congruenceLoopBCH d e) := (rfl)

variable [NeZero N]

noncomputable instance : Group (CongruenceBCHGroup k H R N) where
  mul_assoc a b c := log.injective (by simp [congruenceLoopBCH_assoc])
  one_mul a := log.injective (by simp)
  mul_one a := log.injective (by simp)
  inv_mul_cancel a := log.injective (by simp)

/-- The projection from the BCH group of level `t ^ N` onto the BCH group of the nilpotent quotient
`t ^ N 𝔤_R⟦t⟧ ⧸ t ^ M 𝔤_R⟦t⟧`. -/
noncomputable def toQuotient (M : ℕ) : CongruenceBCHGroup k H R N →* BCHGroup 𝔮[N, M] where
  toFun a := BCHGroup.exp (LieSubmodule.Quotient.mk (log a))
  map_one' := by simp only [log_one, ← LieIdeal.mkQ_apply, map_zero, BCHGroup.exp_zero]
  map_mul' a b := by rw [log_mul, mk_congruenceLoopBCH, BCHGroup.exp_mul_exp]

/-- The projection `toQuotient M` takes the class of the logarithm modulo level `t ^ M`. -/
@[simp]
theorem log_toQuotient (M : ℕ) (a : CongruenceBCHGroup k H R N) :
    BCHGroup.log (toQuotient M a) = LieSubmodule.Quotient.mk (log a) := by
  rw [toQuotient, MonoidHom.coe_mk, OneHom.coe_mk, BCHGroup.log_exp]

/-- The projection to the BCH group of the quotient modulo level `t ^ M` is surjective. -/
theorem toQuotient_surjective (M : ℕ) :
    Function.Surjective (toQuotient M : CongruenceBCHGroup k H R N →* BCHGroup 𝔮[N, M]) := by
  intro b
  obtain ⟨d, hd⟩ := LieIdeal.surjective_mkQ _ (BCHGroup.log b)
  exact ⟨exp d, BCHGroup.log.injective (by rw [log_toQuotient, log_exp, ← hd, LieIdeal.mkQ_apply])⟩

/-- The kernel of `toQuotient M` consists of the elements whose logarithm has level `t ^ M`. -/
theorem mem_ker_toQuotient {M : ℕ} {a : CongruenceBCHGroup k H R N} :
    a ∈ (toQuotient M : _ →* BCHGroup 𝔮[N, M]).ker ↔
      (log a : Derivation k H (CounitAlgebra k H R⟦X⟧)) ∈ 𝔩[M] := by
  rw [MonoidHom.mem_ker, ← BCHGroup.log.injective.eq_iff, log_toQuotient, BCHGroup.log_one,
    LieSubmodule.Quotient.mk_eq_zero', LieIdeal.mem_comap, LieIdeal.incl_apply]

section Map

variable {S : Type*} [CommRing S] [Algebra k S] [Algebra ℚ S] {N' : ℕ}

omit [NeZero N] in
/-- **Naturality of the BCH product.** A change of coefficients `R → S`, followed by the inclusion
of level `t ^ N'` into level `t ^ N` for `N ≤ N'`, preserves the BCH product. -/
theorem _root_.TauCeti.Bialgebra.congruenceTangentMap_congruenceLoopBCH (f : R →ₐ[k] S)
    (h : N ≤ N') (d e : 𝔩[N']) :
    congruenceTangentMap (PowerSeries.mapAlgHom f) (span_X_pow_le_comap_mapAlgHom f h)
        (congruenceLoopBCH d e) =
      congruenceLoopBCH
        (congruenceTangentMap (PowerSeries.mapAlgHom f) (span_X_pow_le_comap_mapAlgHom f h) d)
        (congruenceTangentMap (PowerSeries.mapAlgHom f) (span_X_pow_le_comap_mapAlgHom f h) e) := by
  refine Subtype.ext (Derivation.ext fun a =>
    (CounitAlgebra.algEquivSelf k H S⟦X⟧).injective (PowerSeries.ext fun m => ?_))
  rw [coeff_algEquivSelf_congruenceLoopBCH_apply]
  simp only [← LieHom.map_bchSeriesTerm, ← map_sum]
  simp only [coe_congruenceTangentMap_apply, Derivation.mapValue_apply,
    CounitAlgebra.algEquivSelf_map, PowerSeries.mapAlgHom_apply, coeff_map,
    coeff_algEquivSelf_congruenceLoopBCH_apply]

/-- The homomorphism of BCH groups induced by a change of coefficients `f : R → S` and the inclusion
of level `t ^ N'` into level `t ^ N`, for `N ≤ N'`. -/
noncomputable def map [NeZero N'] (f : R →ₐ[k] S) (h : N ≤ N') :
    CongruenceBCHGroup k H R N' →* CongruenceBCHGroup k H S N where
  toFun a := exp (congruenceTangentMap (PowerSeries.mapAlgHom f)
    (span_X_pow_le_comap_mapAlgHom f h) (log a))
  map_one' := by rw [log_one, map_zero, exp_zero]
  map_mul' a b := by rw [log_mul, congruenceTangentMap_congruenceLoopBCH f h, exp_mul_exp]

/-- `map f h` applies `f` to the coefficients of the values of a tangent vector. -/
@[simp]
theorem coe_log_map [NeZero N'] (f : R →ₐ[k] S) (h : N ≤ N') (a : CongruenceBCHGroup k H R N') :
    (log (map f h a) : Derivation k H (CounitAlgebra k H S⟦X⟧)) =
      Derivation.mapValue (PowerSeries.mapAlgHom f) (log a) := by
  rw [map, MonoidHom.coe_mk, OneHom.coe_mk, log_exp, coe_congruenceTangentMap_apply]

/-- With unchanged coefficients, `map (AlgHom.id k R) h` is the inclusion of the tangent vectors of
level `t ^ N'` into those of level `t ^ N`. -/
theorem coe_log_map_id [NeZero N'] (h : N ≤ N') (a : CongruenceBCHGroup k H R N') :
    (log (map (AlgHom.id k R) h a) : Derivation k H (CounitAlgebra k H R⟦X⟧)) = log a := by
  rw [coe_log_map, PowerSeries.mapAlgHom_id, Derivation.mapValue_id, LinearMap.id_apply]

/-- `map` sends the identity to the identity. -/
@[simp]
theorem map_id : map (AlgHom.id k R) (le_refl N) = MonoidHom.id (CongruenceBCHGroup k H R N) :=
  MonoidHom.ext fun a => log.injective (Subtype.ext (coe_log_map_id le_rfl a))

/-- `map` respects composition of coefficient maps and of inclusions of levels. -/
theorem map_comp {T : Type*} [CommRing T] [Algebra k T] [Algebra ℚ T] {N'' : ℕ} [NeZero N']
    [NeZero N''] (g : S →ₐ[k] T) (f : R →ₐ[k] S) (h : N ≤ N') (h' : N' ≤ N'') :
    (map g h).comp (map f h') =
      (map (g.comp f) (h.trans h') : CongruenceBCHGroup k H R N'' →* _) := by
  refine MonoidHom.ext fun a => log.injective (Subtype.ext ?_)
  rw [MonoidHom.comp_apply, coe_log_map, coe_log_map, coe_log_map, PowerSeries.mapAlgHom_comp,
    Derivation.mapValue_comp, LinearMap.comp_apply]

/-- The transition homomorphism from the BCH group of `t ^ N' 𝔤_R⟦t⟧ ⧸ t ^ M' 𝔤_R⟦t⟧` to that of
`t ^ N 𝔤_R⟦t⟧ ⧸ t ^ M 𝔤_R⟦t⟧`, for `N ≤ N'` and `M ≤ M'`. -/
noncomputable def quotientMap [NeZero N'] {M M' : ℕ} (hN : N ≤ N') (hM : M ≤ M') :
    BCHGroup 𝔮[N', M'] →* BCHGroup 𝔮[N, M] :=
  BCHGroup.map (LieIdeal.mapQ (𝔩[M'].comap 𝔩[N'].incl) (𝔩[M].comap 𝔩[N].incl)
    (LieIdeal.inclusion (congruenceTangent_span_X_pow_antitone hN))
    (LieIdeal.comap_incl_le_comap_inclusion (congruenceTangent_span_X_pow_antitone hN)
      (congruenceTangent_span_X_pow_antitone hM))).toRatLieHom

/-- On logarithms, `quotientMap hN hM` is the map of quotients induced by the inclusion of level
`t ^ N'` into level `t ^ N`. -/
@[simp]
theorem log_quotientMap [NeZero N'] {M M' : ℕ} (hN : N ≤ N') (hM : M ≤ M')
    (b : BCHGroup 𝔮[N', M']) :
    BCHGroup.log (quotientMap hN hM b) =
      LieIdeal.mapQ (𝔩[M'].comap 𝔩[N'].incl) (𝔩[M].comap 𝔩[N].incl)
        (LieIdeal.inclusion (congruenceTangent_span_X_pow_antitone hN))
        (LieIdeal.comap_incl_le_comap_inclusion (congruenceTangent_span_X_pow_antitone hN)
          (congruenceTangent_span_X_pow_antitone hM)) (BCHGroup.log b) := by
  rw [quotientMap, BCHGroup.log_map, LieHom.toRatLieHom_apply]

/-- The projections to the quotients commute with the transition homomorphisms. -/
@[simp]
theorem quotientMap_toQuotient [NeZero N'] {M M' : ℕ} (hN : N ≤ N') (hM : M ≤ M')
    (a : CongruenceBCHGroup k H R N') :
    quotientMap hN hM (toQuotient M' a) = toQuotient M (map (AlgHom.id k R) hN a) := by
  refine BCHGroup.log.injective ?_
  rw [log_quotientMap, log_toQuotient, log_toQuotient, LieIdeal.mapQ_apply]
  congr 1
  exact Subtype.ext (by rw [coe_log_map_id, LieIdeal.coe_inclusion])

/-- `quotientMap` sends the identity to the identity. -/
@[simp]
theorem quotientMap_id (M : ℕ) :
    quotientMap (le_refl N) (le_refl M) = MonoidHom.id (BCHGroup 𝔮[N, M]) := by
  refine MonoidHom.ext fun b => ?_
  obtain ⟨a, rfl⟩ := toQuotient_surjective M b
  rw [quotientMap_toQuotient, map_id, MonoidHom.id_apply, MonoidHom.id_apply]

/-- `quotientMap` respects composition of the changes of levels. -/
theorem quotientMap_comp {N'' : ℕ} [NeZero N'] [NeZero N''] {M M' M'' : ℕ} (hN : N ≤ N')
    (hM : M ≤ M') (hN' : N' ≤ N'') (hM' : M' ≤ M'') :
    (quotientMap hN hM).comp (quotientMap hN' hM') =
      (quotientMap (hN.trans hN') (hM.trans hM') : BCHGroup 𝔮[N'', M''] →* BCHGroup 𝔮[N, M]) := by
  refine MonoidHom.ext fun b => ?_
  obtain ⟨a, rfl⟩ := toQuotient_surjective M'' b
  rw [MonoidHom.comp_apply, quotientMap_toQuotient, quotientMap_toQuotient, quotientMap_toQuotient,
    ← MonoidHom.comp_apply (map _ hN), map_comp, AlgHom.id_comp]

end Map

end CongruenceBCHGroup

end TauCeti
