/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Laurent
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass
public import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed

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

* `TauCeti.tateMarkedCurve`: the marked Tate curve.
* `TauCeti.tateMarkedCurve_curve`: its curve is the Tate curve over `L⸨q⸩`, base changed along
  `q ↦ X ^ M`.
* `TauCeti.exists_tateMarkedCurve_eq_ofPoint`: the coordinates of the marked point.
* `TauCeti.map_tateMarkedCurve`: compatibility with extensions of the coefficient field.
* `TauCeti.tateMarkedCurve_pow`: the effect of changing the primitive section.
* `TauCeti.exists_tateMarkedCurve_eq_map`: every marked Tate curve with `q = X ^ N` is the extension
  of one with parameter `ζ ^ d X ^ c`.
* `TauCeti.tateCuspParameter`: the parameter `ζ ^ d X ^ b`.
* `TauCeti.orderOf_mk_tateCuspParameter`: it has order `N` modulo `X ^ M` when `M c = N b` with `c`
  and `d` coprime.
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
open scoped LaurentSeries PowerSeries MatrixGroups

universe u

namespace TauCeti

section Order

variable {L : Type*} [Field L]

/-- A monomial `a X ^ n` is a power of `X ^ M` exactly when `a = 1` and `M ∣ n`. -/
private theorem map_mul_unitX_zpow_mem_zpowers_iff {M : ℕ} {a : Lˣ} {n : ℤ} :
    Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) a * unitX ^ n ∈
      Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ) ↔ a = 1 ∧ (M : ℤ) ∣ n := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [← zpow_natCast, ← zpow_mul, Units.ext_iff, val_unitX_zpow, Units.val_mul, val_unitX_zpow,
      Units.coe_map, MonoidHom.coe_ofClass, algebraMap_eq_C, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one] at hk
    have hn : (M : ℤ) * k = n := by
      by_contra hne
      have := congrArg (fun f ↦ HahnSeries.coeff f (M * k)) hk
      simp [HahnSeries.coeff_single_of_ne hne] at this
    subst hn
    exact ⟨Units.ext (HahnSeries.single_injective _ hk).symm, dvd_mul_right _ _⟩
  · rintro ⟨rfl, k, rfl⟩
    exact ⟨k, by rw [map_one, one_mul, ← zpow_natCast, ← zpow_mul]⟩

/-- The unit `ζ ^ d X ^ b` of `L⸨X⸩`, for a unit `ζ` of `L`. -/
noncomputable def tateCuspParameter (ζ : Lˣ) (d b : ℤ) : L⸨X⸩ˣ :=
  Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) (ζ ^ d) * unitX ^ b

/-- The defining formula of the parameter. -/
theorem tateCuspParameter_def (ζ : Lˣ) (d b : ℤ) : tateCuspParameter ζ d b =
    Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) (ζ ^ d) * unitX ^ b := (rfl)

/-- Extension of the coefficient field on the parameters. -/
theorem map_tateCuspParameter {L' : Type*} [Field L'] (σ : L →+* L') (ζ : Lˣ) (d b : ℤ) :
    Units.map (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩).toMonoidHom (tateCuspParameter ζ d b) =
      tateCuspParameter (Units.map σ.toMonoidHom ζ) d b := by
  have hζ : Units.map (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩).toMonoidHom
      (Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) ζ) =
        Units.map (algebraMap L' L'⸨X⸩ : L' →* L'⸨X⸩) (Units.map σ.toMonoidHom ζ) :=
    Units.ext (by simp [algebraMap_eq_C])
  have hX : Units.map (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩).toMonoidHom unitX = unitX :=
    Units.ext (by simp)
  simp only [tateCuspParameter_def, map_mul, map_zpow, hζ, hX]

/-- The powers of `ζ ^ d X ^ b` which are trivial modulo the powers of `X ^ M`. -/
private theorem mk_tateCuspParameter_pow_eq_one_iff {N M : ℕ} {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ N)
    {d b : ℤ} (n : ℕ) :
    (tateCuspParameter ζ d b : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) ^ n = 1 ↔
      (N : ℤ) ∣ d * n ∧ (M : ℤ) ∣ b * n := by
  rw [tateCuspParameter_def, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mul_pow, ← map_pow,
    ← zpow_natCast (ζ ^ d), ← zpow_natCast (unitX ^ b), ← zpow_mul, ← zpow_mul,
    map_mul_unitX_zpow_mem_zpowers_iff, hζ.zpow_eq_one_iff_dvd]

/-- **The order of the parameter of a cusp.** Let `ζ` be a primitive `N`-th root of unity, let `c`
and `d` be coprime, and let `M c = N b`. Then `ζ ^ d X ^ b` has order `N` modulo the powers of
`X ^ M`. -/
theorem orderOf_mk_tateCuspParameter {N M : ℕ} (hM : M ≠ 0) {ζ : Lˣ}
    (hζ : IsPrimitiveRoot ζ N) {b c d : ℤ} (hcd : IsCoprime c d) (h : M * c = N * b) :
    orderOf (tateCuspParameter ζ d b : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N := by
  have key := mk_tateCuspParameter_pow_eq_one_iff (M := M) hζ (d := d) (b := b)
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key N).mpr ⟨⟨d, mul_comm _ _⟩,
    ⟨c, by rw [mul_comm b, h]⟩⟩)) ?_
  obtain ⟨hd, e, he⟩ := (key _).mp (pow_orderOf_eq_one _)
  set n := orderOf (tateCuspParameter ζ d b : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ))
  have hc : (N : ℤ) ∣ c * n :=
    ⟨e, mul_left_cancel₀ (show (M : ℤ) ≠ 0 by exact_mod_cast hM) (by
      rw [← mul_assoc, h, mul_assoc, he]; ring)⟩
  obtain ⟨x, y, hxy⟩ := hcd
  have := (hc.mul_left x).add (hd.mul_left y)
  rw [← mul_assoc, ← mul_assoc, ← add_mul, hxy, one_mul] at this
  exact_mod_cast this

/-- For a primitive `N`-th root of unity `ζ` and the bottom row `(c, d)` of a matrix in `SL₂(ℤ)`,
the parameter `ζ ^ d X ^ c` has order `N` modulo the powers of `X ^ N`. -/
theorem orderOf_mk_tateCuspParameter_row {N : ℕ} [NeZero N] {ζ : L} (hζ : IsPrimitiveRoot ζ N)
    (γ : SL(2, ℤ)) : orderOf (tateCuspParameter (L := L) hζ.toRootsOfUnity (γ 1 1) (γ 1 0) :
      L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N :=
  orderOf_mk_tateCuspParameter (NeZero.ne N) (IsPrimitiveRoot.coe_units_iff.mp hζ)
    (Matrix.SpecialLinearGroup.isCoprime_row γ 1) rfl

/-- The parameters `ζ ^ d X ^ b` and `ζ ^ d' X ^ b'` have the same class modulo the powers of
`X ^ N` if `d ≡ d'` and `b ≡ b'` modulo `N`. -/
theorem mk_tateCuspParameter_eq_of_intCast_eq {N : ℕ} {ζ : Lˣ} (hζ : ζ ^ N = 1) {d d' b b' : ℤ}
    (hd : (d : ZMod N) = d') (hb : (b : ZMod N) = b') :
    (tateCuspParameter ζ d b : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) =
      tateCuspParameter ζ d' b' := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hd
  have h : (tateCuspParameter ζ d b)⁻¹ * tateCuspParameter ζ d' b' =
      Units.map (algebraMap L L⸨X⸩ : L →* L⸨X⸩) (ζ ^ (d' - d)) * unitX ^ (b' - b) := by
    simp only [tateCuspParameter_def, zpow_sub, map_mul, map_inv, mul_inv]
    ac_rfl
  rw [QuotientGroup.eq, h, map_mul_unitX_zpow_mem_zpowers_iff, hm, zpow_mul, zpow_natCast, hζ,
    one_zpow]
  exact ⟨rfl, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hb⟩

/-- **The parameters of the cusps.** Let `ζ` be a primitive `N`-th root of unity in `L`. Modulo the
powers of `X ^ N`, every unit of `L⸨X⸩` of order `N` is `ζ ^ d X ^ c` for the bottom row `(c, d)` of
some matrix in `SL₂(ℤ)`. -/
theorem exists_mk_eq_tateCuspParameter {N : ℕ} [NeZero N] {ζ : Lˣ} (hζ : IsPrimitiveRoot ζ N)
    {u : L⸨X⸩ˣ} (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N) :
    ∃ γ : SL(2, ℤ), (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) =
      tateCuspParameter ζ (γ 1 1) (γ 1 0) := by
  -- `u ^ N = X ^ (N a)`, so `u X ^ (-a)` is a root of unity, which is constant
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff (u ^ N)).mp
    (by rw [QuotientGroup.mk_pow, ← hu, pow_orderOf_eq_one]))
  have hroot : (u / unitX ^ a) ^ N = 1 := by
    rw [div_pow, ← ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm, div_self']
  obtain ⟨η, hη⟩ := TauCeti.exists_rootsOfUnity_algebraMap_eq (R := L)
    (w := ((u / unitX ^ a : L⸨X⸩ˣ) : L⸨X⸩)) (by simpa using congrArg Units.val hroot)
  obtain ⟨i, hi⟩ := hζ.zpowers_eq.ge η.property
  obtain rfl : u = tateCuspParameter ζ i a := by
    rw [tateCuspParameter_def, ← div_eq_iff_eq_mul]
    exact Units.ext (hη.symm.trans (by simp [← hi]))
  -- `a` and `i` generate the unit ideal modulo `N`, since the order is not a proper divisor of `N`
  have hcop : IsCoprime (a : ZMod N) (i : ZMod N) := by
    have hg : IsCoprime ((Int.gcd a i : ℕ) : ℤ) N := by
      rw [Nat.isCoprime_iff_coprime]
      obtain ⟨n, hn⟩ := Nat.gcd_dvd_right (Int.gcd a i) N
      have hdvd (x : ℤ) (hx : ((Int.gcd a i : ℕ) : ℤ) ∣ x) : (N : ℤ) ∣ x * n := by
        obtain ⟨y, hy⟩ := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ N)).trans hx
        exact ⟨y, by rw [hy, congrArg (Nat.cast (R := ℤ)) hn]; push_cast; ring⟩
      have hle : N ∣ n := hu ▸ orderOf_dvd_of_pow_eq_one
        ((mk_tateCuspParameter_pow_eq_one_iff hζ n).mpr
          ⟨hdvd i (Int.gcd_dvd_right ..), hdvd a (Int.gcd_dvd_left ..)⟩)
      have hnN : n = N := Nat.dvd_antisymm (hn ▸ dvd_mul_left _ _) hle
      exact Nat.eq_of_mul_eq_mul_right (NeZero.pos N) (by rw [one_mul]; exact hnN ▸ hn.symm)
    obtain ⟨p, q, hpq⟩ := hg
    refine ⟨p * Int.gcdA a i, p * Int.gcdB a i, ?_⟩
    have := congrArg (Int.cast (R := ZMod N)) hpq
    rw [Int.gcd_eq_gcd_ab] at this
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, add_zero] at this
    linear_combination this
  obtain ⟨g, hg₀, hg₁⟩ := hcop.exists_SL2_row 1
  obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective g
  exact ⟨γ, mk_tateCuspParameter_eq_of_intCast_eq hζ.pow_eq_one (by simpa using hg₁.symm)
    (by simpa using hg₀.symm)⟩

end Order

variable {L : Type u} [Field L] {N : ℕ} [NeZero N]
  {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X}

/-- The parameter `X ^ M` lies in the open unit ball of the `X`-adic norm. -/
theorem xAdicNormedField_norm_unitX_pow_lt_one (M : ℕ) [NeZero M] :
    letI := xAdicNormedField L
    ‖((unitX ^ M : L⸨X⸩ˣ) : L⸨X⸩)‖ < 1 := by
  let _ := xAdicNormedField L
  rw [Units.val_pow_eq_pow_val, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) xAdicNormedField_norm_unitX_lt_one (NeZero.ne M)

omit [NeZero N] in
open scoped Classical in
/-- The point of a parameter of order `N` has exact order `N` on the Tate curve. -/
private theorem mk_tateUniformization_mem_exactOrder (M : ℕ) [NeZero M] {u : L⸨X⸩ˣ}
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N) :
    letI := xAdicNormedField L
    letI := xAdicNormedField_completeSpace (K := L)
    letI := xAdicNormedField_isUltrametricDist (K := L)
    (⟨tateCurveAt (unitX ^ M) (xAdicNormedField_norm_unitX_pow_lt_one M),
      tateUniformization _ _ u⟩ : PointedWeierstrassCurve L⸨X⸩) ∈
        PointedWeierstrassCurve.exactOrder L⸨X⸩ N := by
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  exact (PointedWeierstrassCurve.mem_exactOrder_iff _).mpr
    ⟨isElliptic_tateCurveAt _ _, (addOrderOf_tateUniformization _ _ _).trans hu⟩

open scoped Classical in
/-- **The marked Tate curve** over `L⸨X⸩` with parameter `q = X ^ M`: its marking carries the
primitive section `ξ` of `μ_N` to the point of `u ∈ 𝔾_m / q^ℤ`, a class of order `N`. -/
noncomputable def tateMarkedCurve (hξ : IsPrimitiveSection ξ) (M : ℕ) [NeZero M] (u : L⸨X⸩ˣ)
    (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N) :
    MuMarkedWeierstrassCurve L⸨X⸩ N :=
  MuMarkedWeierstrassCurve.ofPoint hξ ⟨_, mk_tateUniformization_mem_exactOrder M hu⟩

variable (hξ : IsPrimitiveSection ξ) (M : ℕ) [NeZero M] {u : L⸨X⸩ˣ}
  (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N)

/-- The marked Tate curve only depends on the class of `u` modulo the powers of `q = X ^ M`. -/
theorem tateMarkedCurve_congr {u' : L⸨X⸩ˣ}
    (h : (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = u') :
    tateMarkedCurve hξ M u hu = tateMarkedCurve hξ M u' (h ▸ hu) := by
  simp only [tateMarkedCurve, h]

open scoped MonObj in
/-- **Change of the primitive section.** The marking which carries `ξ'` to the point of `u'` carries
`ξ' ^ j` to the point of `u' ^ j`. -/
theorem tateMarkedCurve_pow {ξ' : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X}
    (hξ' : IsPrimitiveSection ξ') {j : ℕ} (hj : ξ = ξ' ^ j) {u' : L⸨X⸩ˣ}
    (hu' : orderOf (u' : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = N)
    (h : (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) = (u' ^ j : L⸨X⸩ˣ)) :
    tateMarkedCurve hξ M u hu = tateMarkedCurve hξ' M u' hu' := by
  classical
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  refine MuMarkedWeierstrassCurve.ofPoint_pow hξ' hξ hj _ _ ?_
  rw [h, QuotientGroup.mk_pow]
  exact tateUniformization_pow _ _ _ _

/-- The curve underlying the marked Tate curve is the Tate curve with parameter `X ^ M`, for the
`X`-adic norm. -/
theorem tateMarkedCurve_curve_eq_tateCurveAt :
    letI := xAdicNormedField L
    letI := xAdicNormedField_completeSpace (K := L)
    letI := xAdicNormedField_isUltrametricDist (K := L)
    (tateMarkedCurve hξ M u hu).curve =
      tateCurveAt (unitX ^ M) (xAdicNormedField_norm_unitX_pow_lt_one M) := by
  classical
  rw [tateMarkedCurve, MuMarkedWeierstrassCurve.ofPoint_curve]

/-- The curve underlying the marked Tate curve is the Tate curve `Tate(q)` over `L⸨q⸩`, base changed
along `q ↦ X ^ M`. -/
theorem tateMarkedCurve_curve : (tateMarkedCurve hξ M u hu).curve =
    (tateCurveLaurent L).map
      (_root_.LaurentSeries.expand L (M.toPNat (NeZero.pos M)) : L⸨X⸩ →+* L⸨X⸩) := by
  classical
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  have h : Units.map (_root_.LaurentSeries.expand L (M.toPNat (NeZero.pos M)) :
      L⸨X⸩ →+* L⸨X⸩).toMonoidHom unitX = unitX ^ M := Units.ext <| by
    simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_coe,
      val_unitX, _root_.LaurentSeries.expand_single, Units.val_pow_eq_pow_val,
      HahnSeries.single_pow, one_pow]
    simp [Nat.toPNat]
  rw [← tateCurveAt_unitX L xAdicNormedField_norm_unitX_lt_one,
    map_tateCurveAt_of_continuous _ (_root_.LaurentSeries.continuous_expand _) _ _
      (h ▸ xAdicNormedField_norm_unitX_pow_lt_one M)]
  rw [tateMarkedCurve_curve_eq_tateCurveAt]
  congr 1
  exact h.symm

open scoped Classical in
/-- **The marked point of the marked Tate curve** at level `N ≠ 1` is the affine point whose
coordinates are the Tate coordinates of `u`. -/
theorem exists_tateMarkedCurve_eq_ofPoint (hN : N ≠ 1) :
    letI := xAdicNormedField L
    letI := xAdicNormedField_completeSpace (K := L)
    letI := xAdicNormedField_isUltrametricDist (K := L)
    ∃ (h : (tateCurveAt (unitX ^ M) (xAdicNormedField_norm_unitX_pow_lt_one (L := L)
        M)).toAffine.Nonsingular (tateUniformizationX (unitX ^ M) u)
          (tateUniformizationY (unitX ^ M) u)) (hP : _),
      tateMarkedCurve hξ M u hu = MuMarkedWeierstrassCurve.ofPoint hξ ⟨⟨_, .some _ _ h⟩, hP⟩ := by
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  have hu' : u ∉ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ) := fun h ↦ hN <| by
    rw [← hu, (QuotientGroup.eq_one_iff u).mpr h, orderOf_one]
  have hP := mk_tateUniformization_mem_exactOrder M hu
  have hpt := tateUniformization_mk_of_notMem_zpowers (unitX ^ M : L⸨X⸩ˣ) u
    (xAdicNormedField_norm_unitX_pow_lt_one M) hu'
  have h := Affine.equation_iff_nonsingular.mp
    (equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers _ u
      (xAdicNormedField_norm_unitX_pow_lt_one M) hu')
  have he : (⟨_, tateUniformization _ _ u⟩ : PointedWeierstrassCurve L⸨X⸩) = ⟨_, .some _ _ h⟩ :=
    congrArg (PointedWeierstrassCurve.mk _) hpt
  exact ⟨h, he ▸ hP, congrArg (MuMarkedWeierstrassCurve.ofPoint hξ) (Subtype.ext he)⟩

section Map

variable {L' : Type u} [Field L'] (σ : L →+* L')

omit [NeZero N] [NeZero M] hu in
/-- Extending the coefficient field preserves the order of a parameter. -/
theorem orderOf_mk_map_mapRingHom : orderOf (QuotientGroup.mk
    (Units.map (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩).toMonoidHom u) :
      L'⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L'⸨X⸩ˣ)) =
    orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ M : L⸨X⸩ˣ)) := by
  have hX : Units.map (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩).toMonoidHom (unitX ^ M) =
      unitX ^ M := by
    rw [map_pow]
    exact congrArg (· ^ M) (Units.ext (by simp))
  refine orderOf_eq_orderOf_iff.mpr fun n ↦ ?_
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    QuotientGroup.eq_one_iff, ← hX, ← map_pow, ← MonoidHom.map_zpowers]
  exact Subgroup.mem_map_iff_mem (Units.map_injective
    (HahnSeries.mapRingHom_injective σ.injective))

/-- **Extension of the coefficient field.** An embedding `σ : L → L'` carries the marked Tate curve
with parameter `u` to the one with parameter `σ u`. -/
theorem map_tateMarkedCurve {ξ' : 𝟙_ (Over (Spec (.of L'⸨X⸩))) ⟶ (mu (Spec (.of L'⸨X⸩)) N).X}
    (hξ' : IsPrimitiveSection ξ')
    (hσ : muSectionPullback N (Spec.map (CommRingCat.ofHom
      (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩))) ξ = ξ') :
    (tateMarkedCurve hξ M u hu).map (HahnSeries.mapRingHom σ) =
      tateMarkedCurve hξ' M (Units.map (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩).toMonoidHom u)
        ((orderOf_mk_map_mapRingHom M σ).trans hu) := by
  classical
  let _ := xAdicNormedField L
  let _ := xAdicNormedField_completeSpace (K := L)
  let _ := xAdicNormedField_isUltrametricDist (K := L)
  let _ := xAdicNormedField L'
  let _ := xAdicNormedField_completeSpace (K := L')
  let _ := xAdicNormedField_isUltrametricDist (K := L')
  have hX : Units.map (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩).toMonoidHom (unitX ^ M) =
      unitX ^ M := by
    rw [map_pow]
    exact congrArg (· ^ M) (Units.ext (by simp))
  have hcont := _root_.TauCeti.LaurentSeries.continuous_mapRingHom σ
  have hq := xAdicNormedField_norm_unitX_pow_lt_one (L := L) M
  have hq' := xAdicNormedField_norm_unitX_pow_lt_one (L := L') M
  have hW : (tateCurveAt (unitX ^ M) hq).map (HahnSeries.mapRingHom σ : L⸨X⸩ →+* L'⸨X⸩) =
      tateCurveAt (unitX ^ M) hq' := by
    rw [map_tateCurveAt_of_continuous _ hcont _ hq (by exact hX ▸ hq')]
    congr 1
  obtain rfl | hN := eq_or_ne N 1
  · exact MuMarkedWeierstrassCurve.eq_of_curve_eq (by simpa [tateMarkedCurve] using hW)
  obtain ⟨h, hP, he⟩ := exists_tateMarkedCurve_eq_ofPoint hξ M hu hN
  obtain ⟨h', hP', he'⟩ := exists_tateMarkedCurve_eq_ofPoint hξ' M
    ((orderOf_mk_map_mapRingHom M σ).trans hu) hN
  rw [he, he']
  refine MuMarkedWeierstrassCurve.map_ofPoint_some hξ' hξ h hP _ hσ hW ?_ ?_ h' hP'
  · rw [map_tateUniformizationX _ hcont _ _ hq]
    exact congrArg (tateUniformizationX · _) hX
  · rw [map_tateUniformizationY _ hcont _ _ hq]
    exact congrArg (tateUniformizationY · _) hX

end Map

/-- **All marked Tate curves come from the cusps.** Let `ζ` be a primitive `N`-th root of unity in
`K` and let `σ : K → L` be an embedding of fields. Every marked Tate curve with `q = X ^ N` over
`L⸨X⸩`, for any primitive section and any parameter of order `N`, is the extension along `σ` of the
one over `K⸨X⸩` which carries `ζ` to `ζ ^ d X ^ c`, for the bottom row `(c, d)` of some matrix in
`SL₂(ℤ)`. -/
theorem exists_tateMarkedCurve_eq_map {K L : Type u} [Field K] [Field L] (σ : K →+* L)
    {N : ℕ} [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    {ξ : 𝟙_ (Over (Spec (.of L⸨X⸩))) ⟶ (mu (Spec (.of L⸨X⸩)) N).X} (hξ : IsPrimitiveSection ξ)
    {u : L⸨X⸩ˣ} (hu : orderOf (u : L⸨X⸩ˣ ⧸ Subgroup.zpowers (unitX ^ N : L⸨X⸩ˣ)) = N) :
    ∃ γ : SL(2, ℤ), tateMarkedCurve hξ N u hu =
      (tateMarkedCurve (hζ.isPrimitiveSection.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap K K⸨X⸩)))) N
        _ (orderOf_mk_tateCuspParameter_row hζ γ)).map (HahnSeries.mapRingHom σ) := by
  have hζ' : IsPrimitiveRoot (hζ.toRootsOfUnity : Kˣ) N := IsPrimitiveRoot.coe_units_iff.mp hζ
  -- the constant section over `L⸨X⸩`, of which `ξ` is the `j`-th power
  have hξ' := (hζ.isPrimitiveSection.pullback
    (Spec.map (CommRingCat.ofHom (algebraMap K K⸨X⸩)))).pullback
      (Spec.map (CommRingCat.ofHom (HahnSeries.mapRingHom σ : K⸨X⸩ →+* L⸨X⸩)))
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
  obtain ⟨γ, hγ⟩ := exists_mk_eq_tateCuspParameter
    (hζ'.map_of_injective (Units.map_injective (f := σ.toMonoidHom) σ.injective)) hu'
  refine ⟨γ, ?_⟩
  rw [map_tateMarkedCurve _ N _ σ hξ' rfl,
    tateMarkedCurve_pow hξ N hu hξ' hpow hu' (by simp only [QuotientGroup.mk_pow, hm])]
  exact tateMarkedCurve_congr hξ' N hu' (by rw [hγ, map_tateCuspParameter])

end TauCeti
