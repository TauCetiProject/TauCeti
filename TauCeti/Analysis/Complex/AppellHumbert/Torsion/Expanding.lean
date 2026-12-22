/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.ThetaIdentity
public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.MultiplicativeNorm
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# The multiplicative theta norm from expanding multiplications

Let `(F, B, β)` be a Hermitian action of a commutative ring `R` with involution on the complex
torus `V ⧸ L` (`TauCeti.IsHermitianAction`), with `V` finite-dimensional and `L` a full lattice,
and let `v` be a valuation of `ℂ` and `p` a prime with `v p < 1`. This file proves that `L` has a
multiplicative theta norm at `v` (`TauCeti.AppellHumbertData.HasMultiplicativeThetaNorm`) when
there are enough multiplications `F c` that divide a power of `p`, are prime to their conjugates
and expand arbitrarily.

* **The constant `1` from the determinant**
  (`TauCeti.IsHermitianAction.hasShiftBound_one_of_valuation_det_eq_one`). Let `c` be coprime to
  `star c`, with `F (c - star c)` injective, `F c` and `F (star c)` trivial on `L^⊥ ⧸ L`, and
  `v (det F (star c)) = 1`. Then every torsion point `w` with `F c w ∈ L` and `p ^ n • w ∈ L` has
  the constant `1` in every degree `A` such that `B - A` has a positive Riemann form. By the theta
  identity (`TauCeti.IsHermitianAction.exists_pow_eight_eq_and_averagedPullback_eq_smul`) the
  averaged pull-back along `c` acts as a scalar `μ` with `μ ^ 8 = det F (star c) ^ 8`, so
  `v μ = 1`, and `TauCeti.IsHermitianAction.hasShiftBound_one_of_averagedPullback_eq_smul` applies.
* **Expanding multiplications**
  (`TauCeti.IsHermitianAction.hasMultiplicativeThetaNorm_of_expanding`). Let `R` be a domain of
  characteristic zero, free and finite over `ℤ`, and let `n`, prime to `p`, map `L^⊥` into `L`.
  If arbitrarily close to `0` there are right inverses of multiplications `F c` by non-units `c`
  that are coprime to `star c`, divide a power of `p` and have `v (det F (star c)) = 1`, then `L`
  has a multiplicative theta norm at `v`. For a degree `A`, choose `i ≡ n` modulo `p` with
  `i • B - A` positive. Then `c` is a unit modulo `n i`, so `c ^ m ≡ 1` modulo `n i` for some
  `m > 0`, and `F (c ^ m)` and `F (star c ^ m)` are trivial on the dual lattice of `i • B`. The
  first result for the action with form `i • B` and the element `c ^ m` gives the constant `1` in
  degree `A` on the kernel of `c`, and
  `TauCeti.IsHermitianAction.hasMultiplicativeThetaNorm_of_frequently_hasShiftBound` concludes.

## Main declarations

* `TauCeti.IsHermitianAction.hasShiftBound_one_of_valuation_det_eq_one`: the constant `1` on the
  torsion points of `p`-power order killed by `c`.
* `TauCeti.IsHermitianAction.hasMultiplicativeThetaNorm_of_expanding`: the multiplicative theta
  norm from expanding multiplications.

## Provenance

Adapted from `New.ThetaTori.hasMultiplicativeNorm_of_expanding` and
`New.ThetaTori.IsHermitianAction.hasShiftBound_one_of_ker` in
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (lineage: grh-lean,
https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Here `c ≠ star c` in the first result is replaced by the injectivity of `F (c - star c)`, and the
second result asks `R` to be free over `ℤ`, which gives the finiteness of `R ⧸ (n i)` and the
injectivity of `F a` for `a ≠ 0`.
-/

public section

noncomputable section

open Complex Function TauCeti.AppellHumbertData
open scoped NNReal

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] {v : Valuation ℂ ℝ≥0}

/-- **The constant `1` on the kernel of `c` from the determinant.** Let `V ⧸ L` be a complex torus
with a Hermitian action of a commutative ring `R` with involution, `v` a valuation of `ℂ`, and
`c ∈ R` coprime to `star c`, with `F (c - star c)` injective, `F c` and `F (star c)` trivial on
`L^⊥ ⧸ L`, `F (star c)` invertible (represented by `e`) and `v (det F (star c)) = 1`. Let `p` be a
prime with `v p < 1`, and `A` a form such that `B - A` has a positive Riemann form. Then every
torsion point `w` with `F c w ∈ L` and `p ^ n • w ∈ L` has the constant `1` in degree `A`. -/
theorem hasShiftBound_one_of_valuation_det_eq_one {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x)
    (hc_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F c a - a ∈ L)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    (hκ : Injective (F (c - star c))) (hcop : IsCoprime c (star c))
    (hdet : v (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) = 1) {p n : ℕ} (hp : p.Prime)
    (hvp : v p < 1) {A : V →L[ℝ] V →L[ℂ] ℂ} (h_pos : (B - A).HasPositiveRiemannForm)
    {w : L.torsionPoints} (hcw : F c w ∈ L) (hpw : p ^ n • (w : V) ∈ L) :
    HasShiftBound L v A w 1 := by
  obtain ⟨μ, hμ8, hμ⟩ :=
    h.exists_pow_eight_eq_and_averagedPullback_eq_smul he hc_dual hstar_dual hκ hcop
  have hvμ : v μ = 1 := by
    have h8 := congrArg v hμ8
    rw [map_pow, map_pow, hdet, one_pow] at h8
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h8
  exact h.hasShiftBound_one_of_averagedPullback_eq_smul he hμ hvμ hcop hp hvp h_pos hcw hpw

omit [StarRing R] h [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- In a domain integral over `ℤ`, a nonzero `a` divides a nonzero integer `m`, so `F a` is
injective, as `F m` is multiplication by `m`. -/
private theorem injective_map_of_ne_zero [IsDomain R] [Algebra.IsIntegral ℤ R] {a : R}
    (ha : a ≠ 0) : Injective (F a) := by
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem ha (Ideal.mem_span_singleton_self a)
      (Algebra.IsIntegral.isIntegral (R := ℤ) a))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hm)
  refine (injective_iff_map_eq_zero (F a)).mpr fun x hx ↦ ?_
  have hmx : (m : ℂ) • x = 0 := by
    have := congrArg (F r) hx
    rwa [← mul_apply_eq_comp, ← map_mul, hr, algebraMap_int_eq, eq_intCast, map_intCast,
      intCast_apply_eq_smul, map_zero, ← Int.cast_smul_eq_zsmul ℂ] at this
  exact (smul_eq_zero.mp hmx).resolve_left (by exact_mod_cast hm0)

omit [StarRing R] h [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- In a domain free and finite over `ℤ`, an element `c` coprime to a nonzero `a` has a positive
power `c ^ m ≡ 1` modulo `a`, as `c` is a unit of the finite ring `R ⧸ (a)`. -/
private theorem exists_pow_dvd_sub_one [IsDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]
    {a c : R} (ha : a ≠ 0) (hca : IsCoprime c a) : ∃ m, 0 < m ∧ a ∣ c ^ m - 1 := by
  have : Finite (R ⧸ Ideal.span {a}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using ha)
  have h_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {a}) c) :=
    (hca.map _).isUnit_of_dvd (by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact dvd_zero _)
  obtain ⟨m, hm_pos, h_pow⟩ := (isOfFinOrder_of_finite h_unit.unit).exists_pow_eq_one
  refine ⟨m, hm_pos, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  simpa [map_pow, Units.ext_iff] using h_pow

omit [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- If `n` maps the dual lattice of `B` into `L` and `n i` divides `u - 1`, then `F u` is trivial
on the dual lattice of `i • B` modulo `L`. -/
private theorem map_sub_mem_of_dvd_sub_one {n i : ℕ} (hi : i ≠ 0)
    (h_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, n • a ∈ L) {u : R}
    (hu : ((n * i : ℕ) : R) ∣ u - 1) {a : V}
    (ha : a ∈ (h.nsmul hi).appellHumbertData.riemannForm.dualSubmodule L) : F u a - a ∈ L := by
  obtain ⟨t, ht⟩ := hu
  have hia : i • a ∈ h.appellHumbertData.riemannForm.dualSubmodule L := by
    rw [LinearMap.BilinForm.mem_dualSubmodule] at ha ⊢
    intro y hy
    convert ha y hy using 1
    simp [riemannForm_appellHumbertData_apply, map_nsmul, nsmul_eq_mul, ← mul_sub, mul_div_assoc]
  have h_eq : F u a - a = F t (n • i • a) := by
    rw [smul_comm n i]
    simp [eq_add_of_sub_eq ht, mul_apply_eq_comp, map_nsmul]
  rw [h_eq]
  exact h.map_mem t (h_dual _ hia)

/-- **The multiplicative theta norm from expanding multiplications.** Let `R` be a domain of
characteristic zero, free and finite over `ℤ`, acting on the complex torus `V ⧸ L` by a Hermitian
action, and let `v` be a valuation of `ℂ`. Let `p` be a prime with `v p < 1` and `n` an integer
prime to `p` that maps the dual lattice `L^⊥` into `L`. Suppose that arbitrarily close to `0`
there are right inverses `e` of multiplications `F c` by elements `c ∈ R` that are not units, are
coprime to `star c`, divide a power of `p` and have `v (det F (star c)) = 1`. Then `L` has a
multiplicative theta norm at `v`: for sizes `φ`, `ψ` of any degrees,
`sup (φ ψ) = sup φ · sup ψ`. -/
theorem hasMultiplicativeThetaNorm_of_expanding [IsDomain R] [CharZero R] [Module.Free ℤ R]
    [Module.Finite ℤ R] {n p : ℕ} (hn : ¬p ∣ n)
    (h_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, n • a ∈ L)
    (hp : p.Prime) (hvp : v p < 1)
    (h_expand : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ (c : R) (k : ℕ), (∀ x, F c (e x) = x) ∧
      ¬IsUnit c ∧ IsCoprime c (star c) ∧ c ∣ p ^ k ∧
      v (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) = 1) :
    HasMultiplicativeThetaNorm L v := by
  refine h.hasMultiplicativeThetaNorm_of_frequently_hasShiftBound
    (h_expand.mono fun e ⟨c, k, hce, hnu, hcop, hdvd, hdet⟩ ↦ ⟨c, hce, fun A y hy ↦ ?_⟩)
  obtain ⟨i, hi, hi0, h_pos⟩ : ∃ i : ℕ, i ≡ n [MOD p] ∧ i ≠ 0 ∧
      (i • B - A).HasPositiveRiemannForm :=
    ((Nat.frequently_modEq hp.ne_zero n).and_eventually
      (h.hasPositiveRiemannForm.eventually_nsmul_sub A)).exists
  -- `n i` is prime to `p`, hence to `c`, so `c ^ (j + 1) ≡ 1` modulo `n i` for some `j`
  have hpi : ¬p ∣ n * i := hp.not_dvd_mul hn (mt (hi.dvd_iff dvd_rfl).mp hn)
  have hcop_ni : IsCoprime c ((n * i : ℕ) : R) := by
    have := (Nat.Coprime.pow_left k ((hp.coprime_iff_not_dvd).mpr hpi)).cast (R := R)
    rw [Nat.cast_pow] at this
    exact this.of_isCoprime_of_dvd_left hdvd
  have hni0 : ((n * i : ℕ) : R) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
    exact_mod_cast mul_ne_zero this hi0
  obtain ⟨m, hm_pos, h_pow⟩ := exists_pow_dvd_sub_one hni0 hcop_ni
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hm_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero (isCoprime_self.mp (by simpa using hcop : IsCoprime (0 : R) 0))
  have hcop' : IsCoprime (c ^ (j + 1)) (star (c ^ (j + 1))) := by rw [star_pow]; exact hcop.pow
  -- a non-unit prime to its conjugate differs from it
  have hne : c ^ (j + 1) ≠ star (c ^ (j + 1)) := fun h_eq ↦
    hnu ((isUnit_pow_iff (Nat.succ_ne_zero j)).mp (hcop'.isUnit_of_dvd (by rw [← h_eq])))
  have hinj : Injective (F (star (c ^ (j + 1)))) :=
    injective_map_of_ne_zero (star_ne_zero.mpr (pow_ne_zero _ hc0))
  let e' : V ≃L[ℂ] V := (LinearEquiv.ofBijective (F (star (c ^ (j + 1))) : V →ₗ[ℂ] V)
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (F (star (c ^ (j + 1))) : V →ₗ[ℂ] V))).mp
      hinj⟩).toContinuousLinearEquiv
  have h_dvd_star : ((n * i : ℕ) : R) ∣ star (c ^ (j + 1)) - 1 := by
    simpa [starRingEnd_apply, star_pow] using map_dvd (starRingEnd R) h_pow
  have hcw : F (c ^ (j + 1)) y ∈ L := by
    rw [pow_succ, map_mul, mul_apply_eq_comp]
    exact h.map_mem _ hy
  have hpw : p ^ k • (y : V) ∈ L := by
    obtain ⟨r, hr⟩ := hdvd
    have hr' := h.map_mem r hy
    rwa [← mul_apply_eq_comp, ← map_mul, mul_comm, ← hr, ← Nat.cast_pow, map_natCast,
      natCast_apply_eq_smul] at hr'
  -- `e'` is `F (star (c ^ (j + 1)))` as a map by construction, so `e' x = F _ x` holds by `rfl`.
  exact (h.nsmul hi0).hasShiftBound_one_of_valuation_det_eq_one (e := e') (fun x ↦ rfl)
    (fun a ha ↦ h.map_sub_mem_of_dvd_sub_one hi0 h_dual h_pow ha)
    (fun a ha ↦ h.map_sub_mem_of_dvd_sub_one hi0 h_dual h_dvd_star ha)
    (injective_map_of_ne_zero (sub_ne_zero.mpr hne)) hcop' (by simp [star_pow, hdet]) hp hvp
    h_pos hcw hpw

end TauCeti.IsHermitianAction
