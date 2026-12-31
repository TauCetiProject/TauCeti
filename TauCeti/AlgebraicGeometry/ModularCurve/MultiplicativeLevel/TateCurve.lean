/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Laurent
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Diamond
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Restrict
public import TauCeti.RingTheory.LaurentSeries.PeriodQuotient
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.RingTheory.LaurentSeries.AutomaticContinuity

/-!
# Multiplicative markings of the Tate curve

Let `L` be a field and `M ≥ 1`. Over `L⸨X⸩` consider the Tate curve with parameter `q = X ^ M`,
uniformized by `𝔾_m / q^ℤ`. A unit `u` of `L⸨X⸩` whose class modulo `q^ℤ` has order `N` gives a
point of exact order `N`. For a primitive section `ξ` of `μ_N`, the marked curve
`TauCeti.tateMarkedCurve` is this Tate curve with the closed immersion `μ_N ↪ E_q[N]` which carries
`ξ` to the point of `u`.

These are the marked Tate curves at the cusps of the modular curve of level `Γ₁(N)`. With `M = N`,
so that `X = q ^ (1 / N)`, and `ξ` the section of a primitive `N`-th root of unity `ζ` of `L`, the
parameters `u = ζ ^ d X ^ c` with `gcd (c, d, N) = 1` give the level structures
`ζ ↦ ζ ^ d q ^ (c / N)`, one or more for every cusp. The canonical embedding `μ_N ⊆ 𝔾_m`, for which
`u = ζ`, is defined for `M = 1`.

## Main declarations

* `TauCeti.tateMarkedCurve`, `TauCeti.tateMarkedCurve_def`: the marked Tate curve, and its
  description by the point of `u`.
* `TauCeti.tateMarkedCurve_curve`: its curve is the Tate curve over `L⸨q⸩`, base changed along
  `q ↦ X ^ M`.
* `TauCeti.specialize_tateMarkedCurve_curve`: the values of integral polynomials in the coefficients
  of the curve.
* `TauCeti.exists_tateMarkedCurve_eq_ofPoint`: the coordinates of the marked point.
* `TauCeti.map_tateMarkedCurve_of_map_unitX_pow_eq`: compatibility with the homomorphisms which
  carry `X ^ M` to `X ^ M'`. Special cases are `TauCeti.map_tateMarkedCurve`, for extensions of the
  coefficient field, and `TauCeti.map_expand_tateMarkedCurve`, for the substitutions `X ↦ X ^ n`.
* `TauCeti.tateMarkedCurve_eq_of_eq_pow`: the effect of changing the primitive section.
* `TauCeti.units_smul_tateMarkedCurve`: the diamond of `d` raises the parameter to the power `d`.
* `TauCeti.cuspTateMarkedCurve`, `TauCeti.cuspTateMarkedCurve_congr`: the marked Tate curve at the
  cusp of a matrix in `SL₂(ℤ)`, which depends only on the bottom row modulo `N`.
* `TauCeti.cuspTateMarkedCurve_mul_left`, `TauCeti.cuspTateMarkedCurve_neg`,
  `TauCeti.map_rescale_cuspTateMarkedCurve`: the marked Tate curves at the cusps of `g γ` for
  `g ∈ Γ₀(N)`, of `-γ` and of `γ T ^ n`.
* `TauCeti.map_expand_tateMarkedCurve_eq_cuspTateMarkedCurve`: the marked Tate curve at a cusp is
  defined over the Laurent series in the parameter `q ^ (1 / w)` of the cusp.
* `TauCeti.canonicalTateMarkedCurveOfRoot`: the Tate curve with the canonical marking `μ_N ⊆ 𝔾_m`,
  over a field which contains a primitive `N`-th root of unity.
* `TauCeti.map_expand_canonicalTateMarkedCurveOfRoot`: the substitution `X ↦ X ^ N` carries it to
  the marked Tate curve at the cusp of the identity matrix.
* `TauCeti.map_cuspTateMarkedCurve`, `TauCeti.map_canonicalTateMarkedCurveOfRoot`: an embedding `σ`
  of coefficient fields carries these curves for `ζ` to those for `σ ζ`.
* `TauCeti.exists_tateMarkedCurve_eq_map`: every marked Tate curve with `q = X ^ N` is the extension
  of the one at a cusp.
* `TauCeti.restrict_tateMarkedCurve`, `TauCeti.restrict_cuspTateMarkedCurve`: the restriction of the
  marking from `μ_{N m}` to `μ_N`. At a cusp it is the curve of level `N` at the same cusp, up to
  the substitution `X ↦ X ^ m`.
* `TauCeti.tateCuspParameter`: the parameter `ζ ^ d X ^ b`.
* `TauCeti.orderOf_mk_tateCuspParameter_eq_iff`: for `M c = N b`, it has order `N` modulo `X ^ M`
  exactly when `gcd (c, d)` is prime to `N`.
* `TauCeti.exists_mk_eq_tateCuspParameter`: modulo `X ^ N`, every unit of order `N` is a parameter
  `ζ ^ d X ^ c` with `c` and `d` coprime.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), §2.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry WeierstrassCurve
open TauCeti.AlgebraicGeometry TauCeti.GroupScheme TauCeti.LaurentSeries
open CongruenceSubgroup
open scoped LaurentSeries PowerSeries MatrixGroups

universe u

namespace TauCeti

section Order

variable {L : Type*} [CommRing L]

/-- The unit `ζ ^ d X ^ b` of `L⸨X⸩`, for a unit `ζ` of `L`. -/
noncomputable def tateCuspParameter (ζ : Lˣ) (d b : ℤ) : L⸨X⸩ˣ :=
  Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) (ζ ^ d) * unitX ^ b

/-- The defining formula of the parameter. -/
theorem tateCuspParameter_def (ζ : Lˣ) (d b : ℤ) : tateCuspParameter ζ d b =
    Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) (ζ ^ d) * unitX ^ b := (rfl)

/-- The integral powers of the parameters. -/
theorem tateCuspParameter_zpow (ζ : Lˣ) (d b n : ℤ) :
    tateCuspParameter ζ d b ^ n = tateCuspParameter ζ (d * n) (b * n) := by
  simp only [tateCuspParameter_def, mul_zpow, zpow_mul, map_zpow]

/-- The powers of the parameters. -/
theorem tateCuspParameter_pow (ζ : Lˣ) (d b : ℤ) (n : ℕ) :
    tateCuspParameter ζ d b ^ n = tateCuspParameter ζ (d * n) (b * n) := by
  rw [← zpow_natCast, tateCuspParameter_zpow]

/-- The parameter with exponents `0` is `1`. -/
@[simp]
theorem tateCuspParameter_zero_zero (ζ : Lˣ) : tateCuspParameter ζ 0 0 = 1 := by
  simp only [tateCuspParameter_def, zpow_zero, map_one, mul_one]

/-- The products of the parameters. -/
theorem tateCuspParameter_mul (ζ : Lˣ) (d b d' b' : ℤ) :
    tateCuspParameter ζ d b * tateCuspParameter ζ d' b' =
      tateCuspParameter ζ (d + d') (b + b') := by
  simp only [tateCuspParameter_def, zpow_add, map_mul, mul_mul_mul_comm]

/-- The inverses of the parameters. -/
theorem tateCuspParameter_inv (ζ : Lˣ) (d b : ℤ) :
    (tateCuspParameter ζ d b)⁻¹ = tateCuspParameter ζ (-d) (-b) := by
  rw [inv_eq_iff_mul_eq_one, tateCuspParameter_mul, add_neg_cancel, add_neg_cancel,
    tateCuspParameter_zero_zero]

/-- Change of the coefficient ring on the parameters. -/
@[simp]
theorem map_tateCuspParameter {L' : Type*} [CommRing L'] (σ : L →+* L') (ζ : Lˣ) (d b : ℤ) :
    Units.map ((HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩) : L⸨X⸩ →* L'⸨X⸩)
      (tateCuspParameter ζ d b) =
      tateCuspParameter (Units.map (σ : L →* L') ζ) d b := by
  have hζ : Units.map ((HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩) : L⸨X⸩ →* L'⸨X⸩)
      (Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) ζ) =
        Units.map (algebraMap L' L'⸨X⸩ : L' →* L'⸨X⸩) (Units.map (σ : L →* L') ζ) :=
    Units.ext (by simp [algebraMap_eq_C])
  simp only [tateCuspParameter_def, map_mul, map_zpow, hζ, map_mapRingHom_unitX]

/-- The substitution `X ↦ X ^ n` on the parameters. -/
@[simp]
theorem map_expand_tateCuspParameter (n : ℕ+) (ζ : Lˣ) (d b : ℤ) :
    Units.map (_root_.LaurentSeries.expand L n : L⸨X⸩ →* L⸨X⸩) (tateCuspParameter ζ d b) =
      tateCuspParameter ζ d (n * b) := by
  have hζ : Units.map (_root_.LaurentSeries.expand L n : L⸨X⸩ →* L⸨X⸩)
      (Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) ζ) =
        Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) ζ :=
    Units.ext ((_root_.LaurentSeries.expand L n).commutes ζ)
  simp only [tateCuspParameter_def, map_mul, map_zpow, hζ,
    _root_.LaurentSeries.map_expand_unitX, zpow_mul, zpow_natCast]

/-- The substitution `X ↦ ζ ^ n X` on the parameters. -/
theorem map_rescale_tateCuspParameter (ζ : Lˣ) (n d b : ℤ) :
    Units.map (rescale (ζ ^ n) : L⸨X⸩ →* L⸨X⸩) (tateCuspParameter ζ d b) =
      tateCuspParameter ζ (d + n * b) b := by
  rw [tateCuspParameter_def, tateCuspParameter_def, zpow_add, zpow_mul]
  generalize ζ ^ n = η
  have hX : Units.map (rescale η : L⸨X⸩ →* L⸨X⸩) unitX =
      Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) η * unitX :=
    Units.ext (by simp [algebraMap_eq_C, HahnSeries.C_apply])
  have hC (a : Lˣ) : Units.map (rescale η : L⸨X⸩ →* L⸨X⸩)
      (Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) a) =
        Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) a :=
    Units.ext (by simp [algebraMap_eq_C])
  simp only [map_mul, map_zpow, hX, hC, mul_zpow, mul_assoc]

/-- The order of `ζ ^ d X ^ b` modulo the powers of `X ^ M`, through its multiples. -/
private theorem orderOf_mk_tateCuspParameter_dvd_iff {N M : ℕ} [NeZero N]
    (hM : M ≠ 0) {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ N) {b c d : ℤ} (h : M * c = N * b) (n : ℕ) :
    orderOf (tateCuspParameter ζ d b : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) ∣ n ↔
      N ∣ Int.gcd c d * n := by
  cases subsingleton_or_nontrivial L
  · obtain rfl : N = 1 := Nat.dvd_one.mp (hζ.dvd_of_pow_eq_one 1 (Subsingleton.elim _ _))
    simp [Units.ext (Subsingleton.elim _ _ : (tateCuspParameter ζ d b : L⸨X⸩) = (1 : L⸨X⸩ˣ))]
  have hb : (M : ℤ) ∣ b * n ↔ (N : ℤ) ∣ c * n := by
    rw [← mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℤ) ≠ 0), ← mul_assoc,
      ← h, mul_comm (N : ℤ), mul_assoc, mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hM)]
  rw [QuotientGroup.orderOf_mk_dvd_iff_pow_mem, tateCuspParameter_pow, tateCuspParameter_def,
    map_algebraMap_mul_unitX_zpow_mem_zpowers_iff, hζ.zpow_eq_one_iff_dvd, hb, and_comm,
    ← Int.dvd_coe_gcd_iff, Int.gcd_mul_right, Int.natAbs_natCast, Int.natCast_dvd_natCast]

/-- **The order of the parameter of a cusp.** Let `ζ` be a primitive `N`-th root of unity with
`N ≠ 0`, and let `M ≠ 0` and `M c = N b`. Then `ζ ^ d X ^ b` has order `N` modulo the powers of
`X ^ M` exactly when `gcd (c, d)` is prime to `N`. -/
theorem orderOf_mk_tateCuspParameter_eq_iff {N M : ℕ} [NeZero N] (hM : M ≠ 0) {ζ : Lˣ}
    (hζ : IsPrimitiveRoot ζ N) {b c d : ℤ} (h : M * c = N * b) :
    orderOf (tateCuspParameter ζ d b : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N ↔
      Nat.Coprime (Int.gcd c d) N := by
  have hord : orderOf (tateCuspParameter ζ d b : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) =
      N / N.gcd (Int.gcd c d) := by
    rw [← ZMod.addOrderOf_coe _ (NeZero.ne N)]
    refine Nat.dvd_right_iff_eq.mp fun n ↦ ?_
    rw [orderOf_mk_tateCuspParameter_dvd_iff hM hζ h, addOrderOf_dvd_iff_nsmul_eq_zero,
      nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, mul_comm]
  rw [hord, Nat.div_eq_self, or_iff_right (NeZero.ne N), Nat.gcd_comm, Nat.Coprime]

/-- For a primitive `N`-th root of unity `ζ`, the bottom row `(c, d)` of a matrix in `SL₂(ℤ)` and
`M c = N b`, the parameter `ζ ^ d X ^ b` has order `N` modulo the powers of `X ^ M`. -/
theorem orderOf_mk_tateCuspParameter_row {N M : ℕ} [NeZero N] [NeZero M] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (γ : SL(2, ℤ)) {b : ℤ} (hb : M * γ 1 0 = N * b) :
    orderOf (tateCuspParameter (L := L) hζ.toRootsOfUnity (γ 1 1) b :
      L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N :=
  (orderOf_mk_tateCuspParameter_eq_iff (NeZero.ne M) (IsPrimitiveRoot.coe_units_iff.mp hζ)
    hb).mpr (by
      rw [Int.isCoprime_iff_gcd_eq_one.mp (Matrix.SpecialLinearGroup.isCoprime_row γ 1)]
      exact Nat.coprime_one_left N)

/-- For a primitive `N`-th root of unity `ζ`, the parameter `ζ` has order `N` modulo the powers of
`X`. -/
theorem orderOf_mk_tateCuspParameter_one_zero {N : ℕ} [NeZero N] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) :
    orderOf (tateCuspParameter (L := L) hζ.toRootsOfUnity 1 0 :
      L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ 1 : L⸨X⸩ˣ)) = N := by
  simpa using orderOf_mk_tateCuspParameter_row hζ 1 (M := 1) (b := 0) (by simp)

/-- Let `ζ ^ N = 1`. The parameters `ζ ^ d X ^ b` and `ζ ^ d' X ^ b'` have the same class modulo the
powers of `X ^ M` if `d ≡ d'` modulo `N` and `b ≡ b'` modulo `M`. -/
theorem mk_tateCuspParameter_eq_of_intCast_eq {N M : ℕ} {ζ : Lˣ} (hζ : ζ ^ N = 1)
    {d d' b b' : ℤ} (hd : (d : ZMod N) = d') (hb : (b : ZMod M) = b') :
    (tateCuspParameter ζ d b : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) =
      tateCuspParameter ζ d' b' := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hd
  cases subsingleton_or_nontrivial L
  · exact congrArg _ (Units.ext (Subsingleton.elim _ _))
  rw [QuotientGroup.eq, tateCuspParameter_inv, tateCuspParameter_mul, neg_add_eq_sub,
    neg_add_eq_sub, tateCuspParameter_def, map_algebraMap_mul_unitX_zpow_mem_zpowers_iff, hm,
    zpow_mul, zpow_natCast, hζ, one_zpow]
  exact ⟨rfl, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hb⟩

/-- **The parameters of the cusps.** Let `ζ` be a primitive `N`-th root of unity in a domain `L`.
Modulo the powers of `X ^ N`, every unit of `L⸨X⸩` of order `N` is `ζ ^ d X ^ c` for the bottom row
`(c, d)` of some matrix in `SL₂(ℤ)`. -/
theorem exists_mk_eq_tateCuspParameter [IsDomain L] {N : ℕ} [NeZero N] {ζ : Lˣ}
    (hζ : IsPrimitiveRoot ζ N) {u : L⸨X⸩ˣ}
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N) :
    ∃ γ : SL(2, ℤ), (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) =
      tateCuspParameter ζ (γ 1 1) (γ 1 0) := by
  -- modulo the powers of `X`, the class of `u` is that of a root of unity in `L`
  have huN : u ^ N ∈ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ) :=
    (QuotientGroup.orderOf_mk_dvd_iff_pow_mem _ _ _).mp hu.dvd
  have hpow : (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX : L⸨X⸩ˣ)) ^ N = 1 :=
    (QuotientGroup.eq_one_iff (u ^ N)).mpr
      (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers _) N) huN)
  obtain ⟨η, hη, -⟩ :=
    (unitX.pow_eq_one_iff_existsUnique_rootsOfUnity_periodQuotientConstants_eq N
      (by simp [isCoprime_one_right]) _).mp hpow
  rw [Units.periodQuotientConstants_apply, QuotientGroup.eq, Subgroup.mem_zpowers_iff] at hη
  obtain ⟨a, ha⟩ := hη
  obtain ⟨i, hi⟩ := hζ.zpowers_eq.ge η.property
  obtain rfl : u = tateCuspParameter ζ i a := by
    rw [tateCuspParameter_def, ha]
    simp [← hi]
  obtain ⟨γ, hγ₀, hγ₁⟩ := (Matrix.SpecialLinearGroup.exists_SL2_row_intCast_eq_iff 1).mpr
    ((orderOf_mk_tateCuspParameter_eq_iff (NeZero.ne N) hζ rfl).mp hu)
  exact ⟨γ, mk_tateCuspParameter_eq_of_intCast_eq hζ.pow_eq_one hγ₁.symm hγ₀.symm⟩

end Order

variable {L : Type u} [Field L] {N : ℕ} [NeZero N]
  {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X}

open scoped Classical in
/-- **The marked Tate curve** over `L⸨X⸩` with parameter `q = X ^ M`: its marking carries the
primitive section `ξ` of `μ_N` to the point of `u ∈ 𝔾_m / q^ℤ`, a class of order `N`. -/
noncomputable def tateMarkedCurve (hξ : IsPrimitiveSection ξ) (M : ℕ) [NeZero M] (u : L⸨X⸩ˣ)
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N) :
    MuMarkedWeierstrassCurve L⸨X⸩ N :=
  letI := xAdicNormedField L
  letI := xAdicNormedField_completeSpace (K := L)
  letI := xAdicNormedField_isUltrametricDist (K := L)
  MuMarkedWeierstrassCurve.ofPoint hξ
    ⟨⟨tateCurveAt (unitX ^ M) (xAdicNormedField_norm_unitX_pow_lt_one M),
      tateUniformization _ _ u⟩, mk_tateUniformization_mem_exactOrder _ _ hu⟩

open scoped Classical in
/-- The defining formula of the marked Tate curve: it is the marked curve given by the primitive
section `ξ` and the point of `u` on the Tate curve with parameter `X ^ M`. -/
theorem tateMarkedCurve_def (hξ : IsPrimitiveSection ξ) (M : ℕ) [NeZero M] {u : L⸨X⸩ˣ}
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N) :
    letI := xAdicNormedField L
    letI := xAdicNormedField_completeSpace (K := L)
    letI := xAdicNormedField_isUltrametricDist (K := L)
    tateMarkedCurve hξ M u hu =
      MuMarkedWeierstrassCurve.ofPoint hξ
        ⟨⟨tateCurveAt (unitX ^ M) (xAdicNormedField_norm_unitX_pow_lt_one M),
          tateUniformization _ _ u⟩, mk_tateUniformization_mem_exactOrder _ _ hu⟩ := (rfl)

variable (hξ : IsPrimitiveSection ξ) (M : ℕ) [NeZero M] {u : L⸨X⸩ˣ}
  (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N)

/-- The marked Tate curve only depends on the class of `u` modulo the powers of `q = X ^ M`. -/
theorem tateMarkedCurve_congr {u' : L⸨X⸩ˣ}
    (h : (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = u') :
    tateMarkedCurve hξ M u hu = tateMarkedCurve hξ M u' (h ▸ hu) := by
  simp only [tateMarkedCurve_def, h]

open scoped MonObj in
/-- **Change of the primitive section.** The marking which carries `ξ'` to the point of `u'` carries
`ξ' ^ j` to the point of `u' ^ j`. -/
theorem tateMarkedCurve_eq_of_eq_pow {ξ' : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X}
    (hξ' : IsPrimitiveSection ξ') {j : ℕ} (hj : ξ = ξ' ^ j) {u' : L⸨X⸩ˣ}
    (hu' : orderOf (u' : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N)
    (h : (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = (u' ^ j : L⸨X⸩ˣ)) :
    tateMarkedCurve hξ M u hu = tateMarkedCurve hξ' M u' hu' := by
  classical
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  refine MuMarkedWeierstrassCurve.ofPoint_eq_of_eq_pow hξ' hξ hj _ _ ?_
  rw [h, QuotientGroup.mk_pow]
  exact tateUniformization_pow _ _ _ _

open scoped MonObj in
/-- **Restriction of the marking of a marked Tate curve.** If the marking by `μ_{N m}` carries `ξ`
to the point of `u`, and the primitive section `ξ'` of `μ_N` is the power `ξ ^ m`, then the
restriction of the marking to `μ_N` carries `ξ'` to the point of `u ^ m`. -/
theorem restrict_tateMarkedCurve {m : ℕ} [NeZero m]
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) (N * m)).X} (hξ : IsPrimitiveSection ξ)
    {ξ' : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ' : IsPrimitiveSection ξ')
    (hξξ' : ξ' ≫ (muInclusion _ (dvd_mul_right N m)).hom.hom = ξ ^ m) {u : L⸨X⸩ˣ}
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N * m) :
    (tateMarkedCurve hξ M u hu).restrict (dvd_mul_right N m) =
      tateMarkedCurve hξ' M (u ^ m) (by
        rw [QuotientGroup.mk_pow, orderOf_pow_of_dvd (NeZero.ne m) (hu ▸ dvd_mul_left m N), hu,
          Nat.mul_div_cancel _ (NeZero.pos m)]) := by
  classical
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  rw [tateMarkedCurve_def, tateMarkedCurve_def, MuMarkedWeierstrassCurve.restrict_ofPoint hξ hξ'
    hξξ']
  refine congrArg _ (Subtype.ext ?_)
  simp only [PointedWeierstrassCurve.val_nsmulExactOrder_apply, QuotientGroup.mk_pow,
    tateUniformization_pow]

/-- **The diamonds on the marked Tate curves.** The diamond of a unit `d` modulo `N` raises the
parameter `u` to the power `n`, for every integer `n` in the class `d`. -/
theorem units_smul_tateMarkedCurve (d : (ZMod N)ˣ) {n : ℤ} (hn : (n : ZMod N) = d) {u' : L⸨X⸩ˣ}
    (hu' : orderOf (u' : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N)
    (h : (u' : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = (u ^ n : L⸨X⸩ˣ)) :
    d • tateMarkedCurve hξ M u hu = tateMarkedCurve hξ M u' hu' := by
  classical
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  rw [tateMarkedCurve_def, tateMarkedCurve_def, ← MuMarkedWeierstrassCurve.ofPoint_units_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [PointedWeierstrassCurve.val_units_smul_of_intCast_eq _ _ hn]
  refine congrArg _ ?_
  rw [h, QuotientGroup.mk_zpow]
  exact (tateUniformization_zpow _ _ _ _).symm

/-- The curve underlying the marked Tate curve is the Tate curve with parameter `X ^ M`, for the
`X`-adic norm. -/
theorem tateMarkedCurve_curve_eq_tateCurveAt :
    letI := xAdicNormedField L
    letI := xAdicNormedField_completeSpace (K := L)
    letI := xAdicNormedField_isUltrametricDist (K := L)
    (tateMarkedCurve hξ M u hu).curve =
      tateCurveAt (unitX ^ M) (xAdicNormedField_norm_unitX_pow_lt_one M) := by
  classical
  rw [tateMarkedCurve_def, MuMarkedWeierstrassCurve.ofPoint_curve]

/-- The curve underlying the marked Tate curve is the Tate curve `Tate(q)` over `L⸨q⸩`, base changed
along `q ↦ X ^ M`. -/
@[simp]
theorem tateMarkedCurve_curve : (tateMarkedCurve hξ M u hu).curve =
    (tateCurveLaurent L).map
      (_root_.LaurentSeries.expand L M.toPNat' : L⸨X⸩ →+* L⸨X⸩) := by
  classical
  have h : Units.map ((_root_.LaurentSeries.expand L M.toPNat' : L⸨X⸩ →+* L⸨X⸩) :
      L⸨X⸩ →* L⸨X⸩) unitX = unitX ^ M := by
    simp [PNat.toPNat'_coe (NeZero.pos M)]
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  rw [← tateCurveAt_unitX L xAdicNormedField_norm_unitX_lt_one,
    map_tateCurveAt_of_continuous _ (_root_.LaurentSeries.continuous_expand _) _ _
      (h ▸ xAdicNormedField_norm_unitX_pow_lt_one M)]
  rw [tateMarkedCurve_curve_eq_tateCurveAt]
  congr 1
  exact h.symm

/-- A polynomial with integral coefficients in the coefficients of the curve has the value
`p(Tate(X ^ M))` at the marked Tate curve with `q = X ^ M`. -/
theorem specialize_tateMarkedCurve_curve (p : MvPolynomial Coeff ℤ) :
    (tateMarkedCurve hξ M u hu).curve.specialize p = _root_.LaurentSeries.expand L M.toPNat'
      ((PowerSeries.map (Int.castRingHom L) (tateCurve.specialize p) : L⟦X⟧) : L⸨X⸩) := by
  rw [tateMarkedCurve_curve, tateCurveLaurent_eq_map]
  simp only [specialize_map, RingHom.comp_apply, RingHom.coe_coe]

open scoped Classical in
/-- **The marked point of the marked Tate curve** at level `N ≠ 1` is the affine point whose
coordinates are the Tate coordinates of `u`. -/
theorem exists_tateMarkedCurve_eq_ofPoint (hN : N ≠ 1) :
    letI := xAdicNormedField L
    letI := xAdicNormedField_completeSpace (K := L)
    letI := xAdicNormedField_isUltrametricDist (K := L)
    ∃ (h : (tateCurveAt (unitX ^ M) (xAdicNormedField_norm_unitX_pow_lt_one (K := L)
        M)).toAffine.Nonsingular (tateUniformizationX (unitX ^ M) u)
          (tateUniformizationY (unitX ^ M) u)) (hP : _),
      tateMarkedCurve hξ M u hu = MuMarkedWeierstrassCurve.ofPoint hξ ⟨⟨_, .some _ _ h⟩, hP⟩ := by
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  have hu' : u ∉ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ) := fun h ↦ hN <| by
    rw [← hu, (QuotientGroup.eq_one_iff u).mpr h, orderOf_one]
  have hP := mk_tateUniformization_mem_exactOrder (unitX ^ M : L⸨X⸩ˣ)
    (xAdicNormedField_norm_unitX_pow_lt_one M) hu
  have hpt := tateUniformization_mk_of_notMem_zpowers (unitX ^ M : L⸨X⸩ˣ) u
    (xAdicNormedField_norm_unitX_pow_lt_one M) hu'
  have h := Affine.equation_iff_nonsingular.mp
    (equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers _ u
      (xAdicNormedField_norm_unitX_pow_lt_one M) hu')
  have he : (⟨_, tateUniformization _ _ u⟩ : PointedWeierstrassCurve L⸨X⸩) = ⟨_, .some _ _ h⟩ :=
    congrArg (PointedWeierstrassCurve.mk _) hpt
  exact ⟨h, he ▸ hP, congrArg (MuMarkedWeierstrassCurve.ofPoint hξ) (Subtype.ext he)⟩

section Map

variable {L' : Type u} [Field L']

/-- **Base change of the marked Tate curve.** A ring homomorphism `φ : L⸨X⸩ → L'⸨X⸩` with
`φ (X ^ M) = X ^ M'` carries the marked Tate curve with `q = X ^ M`, section `ξ` and parameter `u`
to the one with `q = X ^ M'`, the pullback of `ξ` along `φ` and parameter `φ u`. -/
theorem map_tateMarkedCurve_of_map_unitX_pow_eq {φ : L⸨X⸩ →+* L'⸨X⸩}
    {M' : ℕ} [NeZero M'] (hX : Units.map (φ : L⸨X⸩ →* L'⸨X⸩) (unitX ^ M) = unitX ^ M')
    {ξ' : 𝟙_ (Over (Spec (.of L'⸨X⸩))) ⟶ (mu (Spec (.of L'⸨X⸩)) N).X} (hξ' : IsPrimitiveSection ξ')
    (hσ : muSectionPullback N (Spec.map (CommRingCat.ofHom φ)) ξ = ξ') :
    (tateMarkedCurve hξ M u hu).map φ =
      tateMarkedCurve hξ' M' (Units.map (φ : L⸨X⸩ →* L'⸨X⸩) u)
        ((orderOf_mk_tateParameter_map φ φ.injective hX u).trans hu) := by
  have hφ : Continuous φ := by
    refine continuous_of_zero_lt_orderTop_map_X ?_
    have hX₀ : φ (HahnSeries.single 1 1) ≠ 0 := by simp
    have h := congrArg (fun x : L'⸨X⸩ˣ ↦ HahnSeries.order (x : L'⸨X⸩)) hX
    simp only [map_pow, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass, val_unitX,
      HahnSeries.order_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul, mul_one] at h
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hX₀]
    exact_mod_cast pos_of_mul_pos_right (h ▸ Nat.cast_pos.mpr (NeZero.pos M')) (Nat.cast_nonneg M)
  classical
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  let _ := xAdicNormedField L'
  let _ := xAdicNormedField_completeSpace (K := L')
  let _ := xAdicNormedField_isUltrametricDist (K := L')
  have hq := xAdicNormedField_norm_unitX_pow_lt_one (K := L) M
  have hq' := xAdicNormedField_norm_unitX_pow_lt_one (K := L') M'
  have hW : (tateCurveAt (unitX ^ M) hq).map φ = tateCurveAt (unitX ^ M') hq' := by
    rw [map_tateCurveAt_of_continuous _ hφ _ hq (by exact hX ▸ hq')]
    simp only [hX]
  obtain rfl | hN := eq_or_ne N 1
  · exact MuMarkedWeierstrassCurve.eq_of_curve_eq (by
      simpa only [MuMarkedWeierstrassCurve.map_curve, tateMarkedCurve_curve_eq_tateCurveAt]
        using hW)
  obtain ⟨h, hP, he⟩ := exists_tateMarkedCurve_eq_ofPoint hξ M hu hN
  obtain ⟨h', hP', he'⟩ := exists_tateMarkedCurve_eq_ofPoint hξ' M'
    ((orderOf_mk_tateParameter_map φ φ.injective hX u).trans hu) hN
  rw [he, he']
  refine MuMarkedWeierstrassCurve.map_ofPoint_some hξ' hξ h hP _ hσ hW ?_ ?_ h' hP'
  · rw [map_tateUniformizationX _ hφ _ _ hq]
    exact congrArg (tateUniformizationX · _) hX
  · rw [map_tateUniformizationY _ hφ _ _ hq]
    exact congrArg (tateUniformizationY · _) hX

/-- **Extension of the coefficient field.** An embedding `σ : L → L'` carries the marked Tate curve
with parameter `u` to the one with parameter `σ u`. -/
theorem map_tateMarkedCurve (σ : L →+* L')
    {ξ' : 𝟙_ (Over (Spec (.of L'⸨X⸩))) ⟶ (mu (Spec (.of L'⸨X⸩)) N).X}
    (hξ' : IsPrimitiveSection ξ')
    (hσ : muSectionPullback N (Spec.map (CommRingCat.ofHom
      (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩))) ξ = ξ') :
    (tateMarkedCurve hξ M u hu).map (HahnSeries.mapRingHom σ) =
      tateMarkedCurve hξ' M
        (Units.map ((HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩) : L⸨X⸩ →* L'⸨X⸩) u)
        ((orderOf_mk_tateParameter_map _ (RingHom.injective _) (by simp) u).trans hu) :=
  map_tateMarkedCurve_of_map_unitX_pow_eq hξ M hu (by simp) hξ' hσ

/-- **The substitution `X ↦ X ^ n`** carries the marked Tate curve with `q = X ^ M` and parameter
`u` to the one with `q = X ^ (n * M)` and the image of `u` as its parameter. -/
theorem map_expand_tateMarkedCurve (n : ℕ+) {M' : ℕ} [NeZero M'] (hM : n * M = M')
    {ξ' : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ' : IsPrimitiveSection ξ')
    (hn : muSectionPullback N (Spec.map (CommRingCat.ofHom
      (_root_.LaurentSeries.expand L n : L⸨X⸩ →+* L⸨X⸩))) ξ = ξ') :
    (tateMarkedCurve hξ M u hu).map (_root_.LaurentSeries.expand L n : L⸨X⸩ →+* L⸨X⸩) =
      tateMarkedCurve hξ' M'
        (Units.map ((_root_.LaurentSeries.expand L n : L⸨X⸩ →+* L⸨X⸩) : L⸨X⸩ →* L⸨X⸩) u)
        ((orderOf_mk_tateParameter_map _ (RingHom.injective _) (by simp [← hM, pow_mul]) u).trans
          hu) :=
  map_tateMarkedCurve_of_map_unitX_pow_eq hξ M hu (by simp [← hM, pow_mul]) hξ' hn

end Map

/-! ### The Tate curves at the cusps and the canonical marking -/

section Cusp

variable {ζ ζ' : L} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot ζ' N)

/-- **The marked Tate curve at a cusp.** For a primitive `N`-th root of unity `ζ` of `L` and
`γ ∈ SL₂(ℤ)` with bottom row `(c, d)`, this is the Tate curve over `L⸨X⸩` with parameter `q = X ^ N`
and the marking which carries `ζ` to the point of `ζ ^ d X ^ c = ζ ^ d q ^ (c / N)`. -/
noncomputable def cuspTateMarkedCurve (γ : SL(2, ℤ)) : MuMarkedWeierstrassCurve L⸨X⸩ N :=
  tateMarkedCurve (hζ.isPrimitiveSection.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap L L⸨X⸩)))) N _
    (orderOf_mk_tateCuspParameter_row hζ γ rfl)

/-- The defining formula of the marked Tate curve at a cusp. -/
theorem cuspTateMarkedCurve_def (γ : SL(2, ℤ)) : cuspTateMarkedCurve hζ γ =
    tateMarkedCurve (hζ.isPrimitiveSection.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap L L⸨X⸩)))) N _
      (orderOf_mk_tateCuspParameter_row hζ γ rfl) := (rfl)

/-- The curve underlying the marked Tate curve at a cusp is `Tate(q)`, base changed along
`q ↦ X ^ N`. -/
@[simp]
theorem cuspTateMarkedCurve_curve (γ : SL(2, ℤ)) : (cuspTateMarkedCurve hζ γ).curve =
    (tateCurveLaurent L).map (_root_.LaurentSeries.expand L N.toPNat' : L⸨X⸩ →+* L⸨X⸩) := by
  rw [cuspTateMarkedCurve_def, tateMarkedCurve_curve]

/-- The marked Tate curve at the cusp of `γ` depends only on the bottom row of `γ` modulo `N`. So
there are only finitely many of them. -/
theorem cuspTateMarkedCurve_congr {γ γ' : SL(2, ℤ)} (hc : ((γ 1 0 : ℤ) : ZMod N) = γ' 1 0)
    (hd : ((γ 1 1 : ℤ) : ZMod N) = γ' 1 1) :
    cuspTateMarkedCurve hζ γ = cuspTateMarkedCurve hζ γ' := by
  rw [cuspTateMarkedCurve_def, cuspTateMarkedCurve_def]
  exact tateMarkedCurve_congr _ N _
    (mk_tateCuspParameter_eq_of_intCast_eq (IsPrimitiveRoot.coe_units_iff.mp hζ).pow_eq_one hd hc)

/-- **The action of `Γ₀(N)` on the cusps.** Multiplying `γ` on the left by an element of `Γ₀(N)`
with lower right entry `d` changes the marked Tate curve at the cusp of `γ` by the diamond of
`d`. -/
theorem cuspTateMarkedCurve_mul_left (g : Gamma0 N) (γ : SL(2, ℤ)) :
    cuspTateMarkedCurve hζ (g * γ) = (Gamma0Map N).toHomUnits g • cuspTateMarkedCurve hζ γ := by
  have hg : ((g.val 1 0 : ℤ) : ZMod N) = 0 := g.property
  rw [cuspTateMarkedCurve_def, cuspTateMarkedCurve_def]
  refine (units_smul_tateMarkedCurve _ N _ _ (n := g.val 1 1)
    (by rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply]) _ ?_).symm
  rw [tateCuspParameter_zpow]
  refine mk_tateCuspParameter_eq_of_intCast_eq (IsPrimitiveRoot.coe_units_iff.mp hζ).pow_eq_one
    ?_ ?_ <;>
  simp [Matrix.mul_apply, Fin.sum_univ_two, hg, mul_comm]

/-- The marked Tate curve at the cusp of `γ` does not change when `γ` is multiplied on the left by
an element of `Γ₁(N)`. -/
theorem cuspTateMarkedCurve_mul_left_of_mem_Gamma1 {g : SL(2, ℤ)} (hg : g ∈ Gamma1 N)
    (γ : SL(2, ℤ)) : cuspTateMarkedCurve hζ (g * γ) = cuspTateMarkedCurve hζ γ := by
  have h := cuspTateMarkedCurve_mul_left hζ ⟨g, Gamma1_le_Gamma0 N hg⟩ γ
  rwa [(mem_Gamma1_iff_toHomUnits_eq_one _).mp hg, one_smul] at h

/-- **Negation of the representative of a cusp** composes the marking with `[-1]`. -/
@[simp]
theorem cuspTateMarkedCurve_neg (γ : SL(2, ℤ)) :
    cuspTateMarkedCurve hζ (-γ) = (-1 : (ZMod N)ˣ) • cuspTateMarkedCurve hζ γ := by
  have h := cuspTateMarkedCurve_mul_left hζ (Gamma0.negOne N) γ
  rwa [Gamma0Map_toHomUnits_negOne, Gamma0.coe_negOne, neg_one_mul] at h

/-- **The Tate curve with the canonical marking** `μ_N ⊆ 𝔾_m`: the Tate curve over `L⸨X⸩` with
parameter `q = X` and the marking which carries a primitive `N`-th root of unity `ζ` of `L` to its
own class in `𝔾_m / q^ℤ`. It does not depend on `ζ`
(`TauCeti.canonicalTateMarkedCurveOfRoot_eq_canonicalTateMarkedCurveOfRoot`).

This is the canonical marking only over a field which contains a primitive `N`-th root of unity.
The embedding `μ_N ⊆ 𝔾_m` exists over every field, but is not constructed here. -/
noncomputable def canonicalTateMarkedCurveOfRoot : MuMarkedWeierstrassCurve L⸨X⸩ N :=
  tateMarkedCurve (hζ.isPrimitiveSection.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap L L⸨X⸩)))) 1 _
    (orderOf_mk_tateCuspParameter_one_zero hζ)

/-- The defining formula of the Tate curve with the canonical marking. -/
theorem canonicalTateMarkedCurveOfRoot_def : canonicalTateMarkedCurveOfRoot hζ =
    tateMarkedCurve (hζ.isPrimitiveSection.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap L L⸨X⸩)))) 1 _
      (orderOf_mk_tateCuspParameter_one_zero hζ) := (rfl)

/-- The curve underlying the Tate curve with the canonical marking is `Tate(q)`. -/
@[simp]
theorem canonicalTateMarkedCurveOfRoot_curve :
    (canonicalTateMarkedCurveOfRoot hζ).curve = tateCurveLaurent L := by
  rw [canonicalTateMarkedCurveOfRoot_def, tateMarkedCurve_curve_eq_tateCurveAt,
    ← tateCurveAt_unitX L xAdicNormedField_norm_unitX_lt_one]
  simp only [pow_one]

open scoped MonObj in
/-- The canonical marking of the Tate curve does not depend on the choice of the primitive root of
unity. -/
theorem canonicalTateMarkedCurveOfRoot_eq_canonicalTateMarkedCurveOfRoot :
    canonicalTateMarkedCurveOfRoot hζ' = canonicalTateMarkedCurveOfRoot hζ := by
  obtain ⟨j, -, -, hj⟩ := hζ.isPrimitiveRoot_iff.mp hζ'
  have hroot : hζ'.toRootsOfUnity = hζ.toRootsOfUnity ^ j :=
    Subtype.ext (Units.ext (by simp [hj]))
  refine tateMarkedCurve_eq_of_eq_pow _ _ _ _ (j := j) (by rw [hroot, map_pow, map_pow]) _ ?_
  rw [tateCuspParameter_pow, hroot]
  simp only [tateCuspParameter_def, Subgroup.coe_pow, zpow_one, one_mul, zero_mul, zpow_natCast]

section Map

variable {L' : Type u} [Field L'] (σ : L →+* L')

open scoped MonObj in
/-- An embedding of coefficient fields carries the constant section of `ζ` over `L⸨X⸩` to that of
`σ ζ` over `L'⸨X⸩`. -/
private theorem muSectionPullback_mapRingHom_muSectionPullback_algebraMap :
    muSectionPullback N (Spec.map (CommRingCat.ofHom
        (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩)))
      (muSectionPullback N (Spec.map (CommRingCat.ofHom (algebraMap L L⸨X⸩)))
        ((muPointsMulEquiv L N).symm hζ.toRootsOfUnity)) =
      muSectionPullback N (Spec.map (CommRingCat.ofHom (algebraMap L' L'⸨X⸩)))
        ((muPointsMulEquiv L' N).symm (hζ.map_of_injective σ.injective).toRootsOfUnity) := by
  have hσ : (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩).comp (algebraMap L L⸨X⸩) =
      (algebraMap L' L'⸨X⸩).comp σ := by
    ext1
    simp [algebraMap_eq_C]
  rw [muSectionPullback_muPointsMulEquiv_symm, muSectionPullback_muPointsMulEquiv_symm,
    muSectionPullback_muPointsMulEquiv_symm]
  congr 1
  exact Subtype.ext (Units.ext (by simpa using congr($hσ ζ)))

/-- **Extension of the coefficient field** for the marked Tate curves at the cusps: an embedding
`σ : L → L'` carries the one at the cusp of `γ` for `ζ` to the one at the cusp of `γ` for `σ ζ`. -/
@[simp]
theorem map_cuspTateMarkedCurve (γ : SL(2, ℤ)) :
    (cuspTateMarkedCurve hζ γ).map (HahnSeries.mapRingHom σ) =
      cuspTateMarkedCurve (hζ.map_of_injective σ.injective) γ := by
  rw [cuspTateMarkedCurve_def, cuspTateMarkedCurve_def, map_tateMarkedCurve _ N _ σ
    ((hζ.map_of_injective σ.injective).isPrimitiveSection.pullback _)
    (muSectionPullback_mapRingHom_muSectionPullback_algebraMap hζ σ)]
  exact tateMarkedCurve_congr _ N _ (by rw [map_tateCuspParameter]; congr; ext; simp)

/-- **Extension of the coefficient field** for the Tate curve with the canonical marking. -/
@[simp]
theorem map_canonicalTateMarkedCurveOfRoot :
    (canonicalTateMarkedCurveOfRoot hζ).map (HahnSeries.mapRingHom σ) =
      canonicalTateMarkedCurveOfRoot (hζ.map_of_injective σ.injective) := by
  rw [canonicalTateMarkedCurveOfRoot_def, canonicalTateMarkedCurveOfRoot_def,
    map_tateMarkedCurve _ 1 _ σ
      ((hζ.map_of_injective σ.injective).isPrimitiveSection.pullback _)
      (muSectionPullback_mapRingHom_muSectionPullback_algebraMap hζ σ)]
  exact tateMarkedCurve_congr _ 1 _ (by rw [map_tateCuspParameter]; congr; ext; simp)

end Map

/-- **Translations at a cusp.** The substitution `X ↦ ζ ^ n X`, which fixes `q = X ^ N`, carries the
marked Tate curve at the cusp of `γ` to the one for the representative `γ T ^ n` of the same
cusp. -/
theorem map_rescale_cuspTateMarkedCurve (γ : SL(2, ℤ)) (n : ℤ) :
    (cuspTateMarkedCurve hζ γ).map
      (rescale ((hζ.toRootsOfUnity : Lˣ) ^ n) : L⸨X⸩ →+* L⸨X⸩) =
        cuspTateMarkedCurve hζ (γ * ModularGroup.T ^ n) := by
  have hφ (d b : ℤ) : Units.map
      ((rescale ((hζ.toRootsOfUnity : Lˣ) ^ n) : L⸨X⸩ →+* L⸨X⸩) : L⸨X⸩ →* L⸨X⸩)
        (tateCuspParameter (hζ.toRootsOfUnity : Lˣ) d b) =
      tateCuspParameter (hζ.toRootsOfUnity : Lˣ) (d + n * b) b :=
    (Units.ext (by simp)).trans (map_rescale_tateCuspParameter _ n d b)
  have hN : (unitX ^ N : L⸨X⸩ˣ) = tateCuspParameter (hζ.toRootsOfUnity : Lˣ) 0 N := by
    simp [tateCuspParameter_def]
  have hζN : (hζ.toRootsOfUnity : Lˣ) ^ N = 1 := hζ.toRootsOfUnity.property
  have hX : Units.map ((rescale ((hζ.toRootsOfUnity : Lˣ) ^ n) : L⸨X⸩ →+* L⸨X⸩) :
      L⸨X⸩ →* L⸨X⸩) (unitX ^ N) = unitX ^ N := by
    rw [hN, hφ]
    simp only [tateCuspParameter_def, zero_add, mul_comm n, zpow_mul, zpow_natCast, hζN, one_zpow,
      zpow_zero]
  -- `rescale` is linear for the coefficientwise scalars, which are not by definition those of the
  -- algebra structure of `L⸨X⸩`
  let φ : L⸨X⸩ →ₐ[L] L⸨X⸩ :=
    { toRingHom := (rescale ((hζ.toRootsOfUnity : Lˣ) ^ n) : L⸨X⸩ →+* L⸨X⸩)
      commutes' := fun a ↦ by simp [algebraMap_eq_C, -map_zpow] }
  rw [cuspTateMarkedCurve_def, cuspTateMarkedCurve_def]
  refine (map_tateMarkedCurve_of_map_unitX_pow_eq _ N _ hX (hζ.isPrimitiveSection.pullback _)
    (muSectionPullback_algebraMap _ φ)).trans (tateMarkedCurve_congr _ N _ ?_)
  rw [hφ, ModularGroup.mul_T_zpow_apply_apply_zero, ModularGroup.mul_T_zpow_apply_apply_one,
    add_comm, mul_comm n]

/-- **The parameter of a cusp.** Let `n M = N` and let `n` divide the lower left entry `c` of `γ`.
The marked Tate curve at the cusp of `γ` comes, by the substitution `X ↦ X ^ n`, from the Tate curve
with `q = X ^ M` and the marking `ζ ↦ ζ ^ d X ^ (c / n)`. For `n = gcd (c, N)` this is a curve over
the Laurent series in `q ^ (1 / w)`, where `w = N / gcd (c, N)`. -/
theorem map_expand_tateMarkedCurve_eq_cuspTateMarkedCurve {n : ℕ+} {M : ℕ} [NeZero M]
    (hM : n * M = N) {γ : SL(2, ℤ)} {b : ℤ} (hb : γ 1 0 = n * b) :
    (tateMarkedCurve (hζ.isPrimitiveSection.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap L L⸨X⸩)))) M _
      (orderOf_mk_tateCuspParameter_row hζ γ (M := M) (b := b)
        (by rw [hb, ← hM]; push_cast; ring))).map
        (_root_.LaurentSeries.expand L n : L⸨X⸩ →+* L⸨X⸩) = cuspTateMarkedCurve hζ γ := by
  rw [cuspTateMarkedCurve_def]
  refine (map_expand_tateMarkedCurve _ M _ n (M' := N) hM (hζ.isPrimitiveSection.pullback _)
    (muSectionPullback_algebraMap _ (_root_.LaurentSeries.expand L n))).trans
      (tateMarkedCurve_congr _ N _ ?_)
  simp [hb]

/-- **The canonical marking and the cusp `i∞`.** The substitution `X ↦ X ^ N` carries the Tate curve
with the canonical marking to the marked Tate curve at the cusp of the identity matrix. -/
theorem map_expand_canonicalTateMarkedCurveOfRoot :
    (canonicalTateMarkedCurveOfRoot hζ).map
      (_root_.LaurentSeries.expand L N.toPNat' : L⸨X⸩ →+* L⸨X⸩) = cuspTateMarkedCurve hζ 1 := by
  rw [canonicalTateMarkedCurveOfRoot_def,
    ← map_expand_tateMarkedCurve_eq_cuspTateMarkedCurve hζ (n := N.toPNat') (M := 1) (b := 0)
      (by simp [PNat.toPNat'_coe (NeZero.pos N)]) (by simp)]
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]

/-- **The cusps of level `N * m` over those of level `N`.** Let `ζ` be a primitive `N m`-th root of
unity. The marked Tate curve of level `N * m` at the cusp of `γ` has the parameter `q = X ^ (N m)`.
Its restriction to level `N` is the marked Tate curve of level `N` at the cusp of `γ` for the root
`ζ ^ m`, whose parameter is `q = X ^ N`, after the substitution `X ↦ X ^ m`. -/
theorem restrict_cuspTateMarkedCurve {m : ℕ} [NeZero m] {ζ : L} (hζ : IsPrimitiveRoot ζ (N * m))
    {ζ' : L} (hζ' : IsPrimitiveRoot ζ' N) (h : ζ' = ζ ^ m) (γ : SL(2, ℤ)) :
    (cuspTateMarkedCurve hζ γ).restrict (dvd_mul_right N m) =
      (cuspTateMarkedCurve hζ' γ).map
        (_root_.LaurentSeries.expand L m.toPNat' : L⸨X⸩ →+* L⸨X⸩) := by
  have hm : (m.toPNat' : ℕ) = m := PNat.toPNat'_coe (NeZero.pos m)
  have hroot : (hζ'.toRootsOfUnity : Lˣ) = (hζ.toRootsOfUnity : Lˣ) ^ m :=
    Units.ext (by simp [h])
  have hξ' := hζ'.isPrimitiveSection.pullback (Spec.map (CommRingCat.ofHom (algebraMap L L⸨X⸩)))
  rw [cuspTateMarkedCurve_def, cuspTateMarkedCurve_def,
    map_expand_tateMarkedCurve _ N _ m.toPNat' (M' := N * m) (by rw [hm, mul_comm]) hξ'
      (muSectionPullback_algebraMap _ (_root_.LaurentSeries.expand L m.toPNat')),
    restrict_tateMarkedCurve (N * m) _ hξ' ?_]
  · refine tateMarkedCurve_congr _ _ _ (congrArg _ ?_)
    refine (tateCuspParameter_pow _ _ _ _).trans (.trans ?_
      (map_expand_tateCuspParameter m.toPNat' _ _ _).symm)
    simp only [tateCuspParameter_def, hroot, hm, ← zpow_natCast, ← zpow_mul, mul_comm (m : ℤ)]
  · rw [muSectionPullback_muPointsMulEquiv_symm, muSectionPullback_muPointsMulEquiv_symm]
    exact muPointsMulEquiv_symm_comp_muInclusion_eq_pow _ _ _ (Units.ext (by simp [h]))

end Cusp

/-- **All marked Tate curves come from the cusps.** Let `ζ` be a primitive `N`-th root of unity in
`K` and let `σ : K → L` be an embedding of fields. Every marked Tate curve with `q = X ^ N` over
`L⸨X⸩`, for any primitive section and any parameter of order `N`, is the extension along `σ` of the
one over `K⸨X⸩` at the cusp of some `γ ∈ SL₂(ℤ)`, which carries `ζ` to `ζ ^ d X ^ c` for the bottom
row `(c, d)` of `γ`. -/
theorem exists_tateMarkedCurve_eq_map {K L : Type u} [Field K] [Field L] (σ : K →+* L)
    {N : ℕ} [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
    {u : L⸨X⸩ˣ} (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N) :
    ∃ γ : SL(2, ℤ), tateMarkedCurve hξ N u hu =
      (cuspTateMarkedCurve hζ γ).map (HahnSeries.mapRingHom σ) := by
  have hσζ := hζ.map_of_injective σ.injective
  -- the constant section of `σ ζ` over `L⸨X⸩`, of which `ξ` is the `j`-th power
  have hξ' := hσζ.isPrimitiveSection.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap L L⸨X⸩)))
  obtain ⟨j, hj, hpow⟩ := hξ'.exists_eq_pow hξ
  -- the class of `u` is the `j`-th power of a class of order `N`
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime (hu.symm ▸ hj)
  rw [pow_right_comm] at hm
  have hu' : orderOf ((u ^ m : L⸨X⸩ˣ) : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N := by
    refine (Nat.dvd_antisymm ?_ ?_).trans hu
    · exact QuotientGroup.mk_pow (Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) u m ▸ orderOf_pow_dvd m
    · rw [QuotientGroup.mk_pow]
      nth_rw 1 [← hm]
      exact orderOf_pow_dvd j
  -- which is the class of the parameter of a cusp
  obtain ⟨γ, hγ⟩ := exists_mk_eq_tateCuspParameter (ζ := hσζ.toRootsOfUnity)
    (IsPrimitiveRoot.coe_units_iff.mp hσζ) hu'
  refine ⟨γ, ?_⟩
  rw [map_cuspTateMarkedCurve, cuspTateMarkedCurve_def,
    tateMarkedCurve_eq_of_eq_pow hξ N hu hξ' hpow hu' (by simp only [QuotientGroup.mk_pow, hm])]
  exact tateMarkedCurve_congr hξ' N hu' hγ

end TauCeti
