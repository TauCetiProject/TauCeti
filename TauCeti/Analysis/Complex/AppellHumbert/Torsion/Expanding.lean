/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction.ThetaIdentity
public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.MultiplicativeNorm
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Order.Filter.AtTopBot.ModEq
import TauCeti.RingTheory.Algebraic.IntegerDivisors
import TauCeti.RingTheory.Ideal.Quotient.Coprime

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
  (`TauCeti.IsHermitianAction.hasMultiplicativeThetaNorm_of_expanding`). Let `R` be a domain,
  free and finite over `ℤ`, and let `n`, prime to `p`, map `L^⊥` into `L`.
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

/-- **One multiplication of `hasMultiplicativeThetaNorm_of_expanding`.** Let `R` be a domain
algebraic over `ℤ`, let `c ∈ R` be a non-unit coprime to `star c`, dividing `p ^ k`, with
`v (det F (star c)) = 1`, and let `n i ∣ c ^ (j + 1) - 1`, where `n` maps the dual lattice of `B`
into `L`. If `i • B - A` has a positive Riemann form, then every torsion point `y` with `F c y ∈ L`
has the constant `1` in degree `A`. -/
private theorem hasShiftBound_one_of_dvd_pow_sub_one [IsDomain R] [Algebra.IsAlgebraic ℤ R]
    {n i p k j : ℕ} (hi0 : i ≠ 0)
    (h_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, n • a ∈ L)
    (hp : p.Prime) (hvp : v p < 1) {c : R} (hnu : ¬IsUnit c) (hcop : IsCoprime c (star c))
    (hdvd : c ∣ p ^ k) (hdet : v (LinearMap.det (F (star c) : V →ₗ[ℂ] V)) = 1)
    (h_pow : ((n * i : ℕ) : R) ∣ c ^ (j + 1) - 1) {A : V →L[ℝ] V →L[ℂ] ℂ}
    (h_pos : (i • B - A).HasPositiveRiemannForm) {y : L.torsionPoints} (hy : F c y ∈ L) :
    HasShiftBound L v A y 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact not_isCoprime_zero_zero (by simpa using hcop)
  -- nonzero elements of `R` act injectively, as they divide nonzero integers
  have hF {a : R} (ha : a ≠ 0) : Injective (F a) := by
    have : HasUniqueDiv V := .of_isTorsionFree ℂ V
    simpa using (ContinuousLinearMap.toLinearMapRingHom.comp F)
      |>.injective_apply_of_mem_nonZeroDivisors (Algebra.IsAlgebraic.isAlgebraic a)
        (mem_nonZeroDivisors_of_ne_zero ha)
  have hcop' : IsCoprime (c ^ (j + 1)) (star (c ^ (j + 1))) := by rw [star_pow]; exact hcop.pow
  -- a non-unit prime to its conjugate differs from it
  have hne : c ^ (j + 1) ≠ star (c ^ (j + 1)) := fun h_eq ↦
    hnu ((isUnit_pow_iff (Nat.succ_ne_zero j)).mp (hcop'.isUnit_of_dvd (by rw [← h_eq])))
  have hinj : Injective (F (star (c ^ (j + 1)))) :=
    hF (star_ne_zero.mpr (pow_ne_zero _ hc0))
  let e' : V ≃L[ℂ] V :=
    (LinearEquiv.ofInjectiveEndo (F (star (c ^ (j + 1))) : V →ₗ[ℂ] V) hinj).toContinuousLinearEquiv
  have h_dvd_star : ((n * i : ℕ) : R) ∣ star (c ^ (j + 1)) - 1 := by
    simpa [starRingEnd_apply, star_pow] using map_dvd (starRingEnd R) h_pow
  have hcw : F (c ^ (j + 1)) y ∈ L := by
    rw [pow_succ, map_mul, mul_apply_eq_comp]
    exact h.map_mem _ hy
  have hpw : p ^ k • (y : V) ∈ L := by
    obtain ⟨r, hr⟩ := hdvd
    -- `p ^ k • y = F (c r) y = F r (F c y)`
    have hr' : ((p ^ k : ℕ) : R) = r * c := by rw [Nat.cast_pow, hr, mul_comm]
    have hpk : F r (F c y) = p ^ k • (y : V) := by
      rw [← mul_apply_eq_comp, ← map_mul, ← hr', map_natCast, natCast_apply_eq_smul]
    exact hpk ▸ h.map_mem r hy
  exact (h.nsmul hi0).hasShiftBound_one_of_valuation_det_eq_one (e := e')
    (fun x ↦ by
      simp only [e', LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_ofInjectiveEndo,
        ContinuousLinearMap.coe_coe])
    (fun a ha ↦ h.map_sub_mem_of_dvd_sub_one hi0 h_dual h_pow ha)
    (fun a ha ↦ h.map_sub_mem_of_dvd_sub_one hi0 h_dual h_dvd_star ha)
    (hF (sub_ne_zero.mpr hne)) hcop' (by simp [star_pow, hdet]) hp hvp
    h_pos hcw hpw

/-- **The multiplicative theta norm from expanding multiplications.** Let `R` be a domain,
free and finite over `ℤ`, acting on the complex torus `V ⧸ L` by a Hermitian
action, and let `v` be a valuation of `ℂ`. Let `p` be a prime with `v p < 1` and `n` an integer
prime to `p` that maps the dual lattice `L^⊥` into `L`. Suppose that arbitrarily close to `0`
there are right inverses `e` of multiplications `F c` by elements `c ∈ R` that are not units, are
coprime to `star c`, divide a power of `p` and have `v (det F (star c)) = 1`. Then `L` has a
multiplicative theta norm at `v`: for sizes `φ`, `ψ` of any degrees,
`sup (φ ψ) = sup φ · sup ψ`. -/
theorem hasMultiplicativeThetaNorm_of_expanding [IsDomain R] [Module.Free ℤ R]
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
  have : CharZero R := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ R)
  have hni0 : ((n * i : ℕ) : R) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
    exact_mod_cast mul_ne_zero this hi0
  have : Finite (R ⧸ Ideal.span {((n * i : ℕ) : R)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using hni0)
  obtain ⟨m, hm_pos, h_pow⟩ :=
    (Ideal.exists_pow_sub_one_mem_iff_sup_eq_top isMulTorsion_of_finite).2
      (Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff _ _).2 hcop_ni))
  rw [Ideal.mem_span_singleton] at h_pow
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hm_pos
  exact h.hasShiftBound_one_of_dvd_pow_sub_one hi0 h_dual hp hvp hnu hcop hdvd hdet h_pow h_pos hy

end TauCeti.IsHermitianAction
