/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.NumberTheory.ModularForms.Adelization.Height
public import TauCeti.NumberTheory.ModularForms.Adelization.Nebentypus
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.PolynomialGrowth
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Congruence
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Moderate growth of the adelization and holomorphy at the cusps

Let `J` be an open subgroup of `GL₂(𝔸_f)` over `ℚ` whose determinants contain `Ô^×`, let
`η : J → ℂ^×` be a character with open kernel, and let `φ` be an adelic lift, in weight `k`, of a
holomorphic function `f` on the upper half-plane. Then `φ` has moderate growth, for the height
`TauCeti.AdelicGL2.height` on `GL₂(𝔸)`, exactly when `f` is bounded at every cusp of
`Γ_J = GL₂(ℚ)^+ ∩ J`, that is, when `f ∣[k] g` is bounded at `i∞` whenever `g • ∞` is a cusp.

The condition at the cusps concerns the slash transforms of `f`. It does not say that
`y^{k/2} |f(z)|`, which is `|φ|`, is bounded: that fails for Eisenstein series of positive weight.

**From the cusps to the height.** Write `x = γ g u` with `u ∈ GL₂(Ô)` and with `g • i` in the
fundamental domain of `SL₂(ℤ)`. Since `J` meets `GL₂(Ô)` in a subgroup of finite index, `φ(x)` is,
up to one of finitely many constant factors, one of finitely many translates of `f` evaluated at
`g • i`, so it is `O(Im (g • i)^{|k|/2})`; and `Im (g • i) ≤ H(x)²`.

**From the height to the cusps.** The height is right invariant under `GL₂(Ô)`, which contains the
diagonal image of `SL₂(ℤ)`. So moderate growth of `φ` bounds `f ∣[k] δ` on a vertical strip by a
power of `Im z`, uniformly in `δ ∈ SL₂(ℤ)`. Replacing `δ` by `δ Tᵐ` gives the same bound on every
translate of the strip, and a holomorphic function with such a bound is bounded at `i∞` by the
Phragmén–Lindelöf principle. This direction needs no hypothesis on `J` or `η`.

## Main results

* `TauCeti.AdelicGL2.IsAdelicLift.hasModerateGrowth_iff`: an adelic lift of a holomorphic function
  has moderate growth exactly when the function is bounded at the cusps.
* `TauCeti.AdelicGL2.IsAdelicLift.hasModerateGrowth`,
  `TauCeti.AdelicGL2.IsAdelicLift.isBoundedAtImInfty_slash`: the two implications.
* `TauCeti.AdelicGL2.IsAdelicLift.hasModerateGrowth_iff_forall_slash`: the same, with the cusps
  represented by `SL₂(ℤ)`.
* `TauCeti.AdelicGL2.hasModerateGrowth_adelize_of_modularForm_Gamma1`: the adelization of a modular
  form for `Γ₁(N)` has moderate growth.

## References

* J. Getz, [*An introduction to automorphic
  representations*](https://sites.math.duke.edu/~jgetz/aut_reps.pdf),
  §6.4, Lemma 6.19 and Remark 6.20, for the adelization.
-/

public noncomputable section

open Asymptotics CongruenceSubgroup Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm OnePoint

namespace TauCeti

namespace AdelicGL2

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {k : ℤ} {f : ℍ → ℂ}
  {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}

/-- The diagonal image of `SL₂(ℤ)` in `GL₂(𝔸_f)` lies in `GL₂(Ô)`. -/
private theorem map_mapGL_mem_range_integralGL (δ : SL(2, ℤ)) :
    GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ) ∈
      (integralGL ℚ (Fin 2) (R := ℤ)).range := by
  have hint : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ) =
      GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) δ.toGL := by
    ext i j
    simp [mapGL_coe_matrix]
  rw [hint, ← principalLevel_top]
  exact map_algebraMap_mem_principalLevel fun _ _ ↦ Submodule.mem_top

/-- The kernel of `η`, as a subgroup of `GL₂(𝔸_f)`, is open. -/
private theorem isOpen_map_ker (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hη : IsOpen (η.ker : Set J)) :
    IsOpen ((η.ker.map J.subtype : Subgroup _) : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) := by
  rw [Subgroup.coe_map]
  exact hJ.isOpenMap_subtypeVal _ hη

/-- If `f ∣[k] δ` is bounded at `i∞` for `δ ∈ SL₂(ℤ)`, then so is `f ∣[k] q` for `q ∈ GL₂(ℚ)`. -/
private theorem isBoundedAtImInfty_slash_rat
    (H : ∀ δ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)))
    (q : GL (Fin 2) ℚ) :
    IsBoundedAtImInfty (f ∣[k] GeneralLinearGroup.map (algebraMap ℚ ℝ) q) := by
  obtain ⟨δ, hδ⟩ := OnePoint.exists_mem_SL2 ℤ (q • (∞ : OnePoint ℚ))
  have ht : ((mapGL ℚ δ)⁻¹ * q) 1 0 = 0 :=
    OnePoint.smul_infty_eq_self_iff.mp (by rw [mul_smul, ← hδ, inv_smul_smul])
  have hq : GeneralLinearGroup.map (algebraMap ℚ ℝ) q =
      mapGL ℝ δ * GeneralLinearGroup.map (algebraMap ℚ ℝ) ((mapGL ℚ δ)⁻¹ * q) := by
    rw [← map_mapGL (S := ℚ) (T := ℝ), ← map_mul, mul_inv_cancel_left]
  rw [hq, SlashAction.slash_mul]
  exact IsBoundedAtImInfty.slash k (by rw [GeneralLinearGroup.map_apply, ht, map_zero]) (H δ)

/-! ### From the cusps to the height -/

/-- For a fixed `u ∈ GL₂(𝔸_f)`, the values `φ(g u)` with `g • i` in the fundamental domain are
`O(Im (g • i)^{|k|/2})`. -/
private theorem exists_bound_mul_ofFinite
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det)
    (hf : Continuous f) (h : IsAdelicLift J η k f φ)
    (hb : ∀ q : GL (Fin 2) ℚ,
      IsBoundedAtImInfty (f ∣[k] GeneralLinearGroup.map (algebraMap ℚ ℝ) q))
    (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ∃ C : ℝ, ∀ g : GL (Fin 2) ℝ, 0 < g.det.val → g • UpperHalfPlane.I ∈ ModularGroup.fd →
      ‖φ (ofReal g * ofFinite u)‖ ≤ C * (g • UpperHalfPlane.I).im ^ (|(k : ℝ)| / 2) := by
  obtain ⟨q, hq, j, hj, rfl⟩ := AdelicExamples.GL2.exists_glpos_mul_eq hJ hdet u
  set F := unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ) q⁻¹) f with hF
  have hq' : 0 < (q⁻¹).det.val := (mem_glpos _).mp (inv_mem hq)
  have hQdet : 0 < (GeneralLinearGroup.map (algebraMap ℚ ℝ) q⁻¹).det.val := by
    rw [GeneralLinearGroup.val_det_map, eq_ratCast]
    exact_mod_cast hq'
  -- `φ(g u) = η(j) (F |ᵤ g)(i)`.
  have hu : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) q⁻¹ *
      (GeneralLinearGroup.map (algebraMap ℚ _) q * j) = j := by
    rw [map_inv, inv_mul_cancel_left]
  have hFb : F =O[atImInfty] fun _ ↦ (1 : ℝ) := by
    rw [hF, unitarySlash_def]
    exact Filter.BoundedAtFilter.smul _ (hb q⁻¹)
  have hO : (fun τ : ℍ ↦ τ.im ^ ((k : ℝ) / 2) * ‖F τ‖) =O[atImInfty]
      fun τ ↦ τ.im ^ (|(k : ℝ)| / 2) := by
    have h1 : (fun τ : ℍ ↦ τ.im ^ ((k : ℝ) / 2)) =O[atImInfty]
        fun τ ↦ τ.im ^ (|(k : ℝ)| / 2) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [(atImInfty_mem {τ : ℍ | 1 ≤ τ.im}).mpr ⟨1, fun _ hτ ↦ hτ⟩] with τ hτ
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _)]
      exact Real.rpow_le_rpow_of_exponent_le hτ (by linarith [le_abs_self (k : ℝ)])
    exact (h1.mul hFb.norm_left).congr_right fun τ ↦ mul_one _
  have hcont : Continuous fun τ : ℍ ↦ τ.im ^ ((k : ℝ) / 2) * ‖F τ‖ :=
    (continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero).mul
      (continuous_unitarySlash k hQdet hf).norm
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_fundamental_domain_of_isBigO hcont hO
  refine ⟨‖(η ⟨_, hu.symm ▸ hj⟩ : ℂ)‖ * C, fun g hg hgD ↦ ?_⟩
  rw [h.apply_ofReal_mul_ofFinite hq' hg (hu.symm ▸ hj), norm_mul,
    norm_unitarySlash_apply_I k hg, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (hC _ hgD)) (norm_nonneg _)

/-- The bound of `exists_bound_mul_ofFinite`, uniformly in `u ∈ GL₂(Ô)`. -/
private theorem exists_bound_mul_ofFinite_of_mem_range_integralGL
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : Continuous f) (h : IsAdelicLift J η k f φ)
    (hb : ∀ q : GL (Fin 2) ℚ,
      IsBoundedAtImInfty (f ∣[k] GeneralLinearGroup.map (algebraMap ℚ ℝ) q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range, ∀ g : GL (Fin 2) ℝ,
      0 < g.det.val → g • UpperHalfPlane.I ∈ ModularGroup.fd →
        ‖φ (ofReal g * ofFinite u)‖ ≤ C * (g • UpperHalfPlane.I).im ^ (|(k : ℝ)| / 2) := by
  set K := (integralGL ℚ (Fin 2) (R := ℤ)).range
  set J' : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) := η.ker.map J.subtype
  have hK : IsCompact (K : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) := by
    have hK' := isCompact_principalLevel ℚ (Fin 2) (⊤ : Ideal ℤ)
    rwa [principalLevel_top] at hK'
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Finite (K ⧸ J'.subgroupOf K) := Subgroup.quotient_finite_of_isOpen _
    (Subgroup.subgroupOf_isOpen K J' (isOpen_map_ker hJ hη))
  have := Fintype.ofFinite (K ⧸ J'.subgroupOf K)
  choose C hC using exists_bound_mul_ofFinite hJ hdet hf h hb
  refine ⟨∑ c : K ⧸ J'.subgroupOf K, |C (c.out : K)|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun u hu g hg hgD ↦ ?_⟩
  -- Replace `u` by the representative of its class.
  set c : K ⧸ J'.subgroupOf K := QuotientGroup.mk ⟨u, hu⟩
  have hmem : (c.out)⁻¹ * ⟨u, hu⟩ ∈ J'.subgroupOf K := QuotientGroup.eq.1 (QuotientGroup.out_eq' c)
  obtain ⟨j, hj, hju⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hmem)
  have hju' : (j : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) = ((c.out : K) : GL (Fin 2) _)⁻¹ * u := hju
  have hu' : φ (ofReal g * ofFinite u) = φ (ofReal g * ofFinite (c.out : K)) := by
    have hmul : ofReal g * ofFinite u =
        ofReal g * ofFinite (c.out : K) * ofFinite (j : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) := by
      rw [hju', mul_assoc, ← map_mul, mul_inv_cancel_left]
    rw [hmul, h.mul_ofFinite, MonoidHom.mem_ker.1 hj, Units.val_one, one_mul]
  rw [hu']
  refine (hC _ g hg hgD).trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le _))
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun c : K ⧸ J'.subgroupOf K ↦ |C (c.out : K)|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ c))

/-- **Boundedness at the cusps gives moderate growth.** If `f` is continuous and `f ∣[k] δ` is
bounded at `i∞` for every `δ ∈ SL₂(ℤ)`, then an adelic lift of `f` has moderate growth. -/
theorem IsAdelicLift.hasModerateGrowth
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : Continuous f) (h : IsAdelicLift J η k f φ)
    (H : ∀ δ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ))) :
    HasModerateGrowth height φ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_mul_ofFinite_of_mem_range_integralGL hJ hdet hη
    hf h (isBoundedAtImInfty_slash_rat H)
  refine hasModerateGrowth_iff.mpr ⟨2 * (|(k : ℝ)| / 2), by positivity, C, hC0, fun x ↦ ?_⟩
  obtain ⟨γ, g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq
    (isOpenEmbedding_integralGL ℚ (Fin 2) (R := ℤ)).isOpen_range
    (map_det_range_integralGL ℚ (Fin 2)).ge x
  -- Move `g • i` into the fundamental domain.
  obtain ⟨δ, hδ⟩ := ModularGroup.exists_smul_mem_fd (g • UpperHalfPlane.I)
  set δf := GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ) with hδf
  have hδK : δf ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range := map_mapGL_mem_range_integralGL δ
  have hx : ofRat γ * ofReal g * ofFinite u =
      ofRat (γ * (mapGL ℚ δ)⁻¹) * ofReal (mapGL ℝ δ * g) * ofFinite (δf * u) :=
    glEquiv.injective (by simp [hδf, mul_assoc])
  have hg' : 0 < (mapGL ℝ δ * g).det.val := by simpa using hg
  have hgD : (mapGL ℝ δ * g) • UpperHalfPlane.I ∈ ModularGroup.fd := by
    rw [mul_smul, mapGL_smul]
    exact hδ
  have hle := im_smul_I_le_height_sq (γ * (mapGL ℚ δ)⁻¹) hg' (mul_mem hδK u.property)
  rw [hx]
  calc ‖φ (ofRat (γ * (mapGL ℚ δ)⁻¹) * ofReal (mapGL ℝ δ * g) * ofFinite (δf * u))‖
      = ‖φ (ofReal (mapGL ℝ δ * g) * ofFinite (δf * u))‖ := by rw [mul_assoc, h.ofRat_mul]
    _ ≤ C * ((mapGL ℝ δ * g) • UpperHalfPlane.I).im ^ (|(k : ℝ)| / 2) :=
      hC _ (mul_mem hδK u.property) _ hg' hgD
    _ ≤ C * (height (ofRat (γ * (mapGL ℚ δ)⁻¹) * ofReal (mapGL ℝ δ * g) *
          ofFinite (δf * u)) ^ 2) ^ (|(k : ℝ)| / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (UpperHalfPlane.im_pos _).le hle (by positivity)) hC0
    _ = _ := by rw [Real.rpow_mul (height_pos _).le, Real.rpow_two]

/-! ### From the height to the cusps -/

/-- The values of `f ∣[k] δ`, for `δ ∈ SL₂(ℤ)`, through an adelic lift. -/
private theorem IsAdelicLift.norm_slash_mapGL (h : IsAdelicLift J η k f φ) (δ : SL(2, ℤ)) (τ : ℍ) :
    √τ.im ^ k * ‖(f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) τ‖ =
      ‖φ (ofReal (mapGL ℝ τ.toSL2R) * ofFinite
        (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ))⁻¹)‖ := by
  have hmem := (mul_inv_cancel (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
    (mapGL ℚ δ))).symm ▸ one_mem J
  have hη : η ⟨_, hmem⟩ = 1 := by
    rw [← map_one η]
    exact congrArg η (Subtype.ext (mul_inv_cancel _))
  rw [h.apply_ofReal_mul_ofFinite (by simp) (by simp) hmem, hη, unitarySlash_toSL2R_apply_I,
    map_mapGL, unitarySlash_mapGL, Units.val_one, one_mul, norm_mul, norm_zpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Moderate growth of `φ` bounds `f ∣[k] δ` on a vertical strip, uniformly in `δ ∈ SL₂(ℤ)`: the
height is right invariant under `SL₂(ℤ)`, embedded at the finite places. -/
private theorem IsAdelicLift.exists_norm_slash_le (h : IsAdelicLift J η k f φ)
    (hφ : HasModerateGrowth height φ) :
    ∃ (A : ℝ) (n : ℕ), ∀ (δ : SL(2, ℤ)) (τ : ℍ), |τ.re| ≤ 1 → 1 ≤ τ.im →
      ‖(f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) τ‖ ≤ A * τ.im ^ n := by
  obtain ⟨C, m, hC⟩ := (HasModerateGrowth.iff_nat one_le_height).mp hφ
  refine ⟨|C| * 6 ^ m, k.natAbs + m, fun δ τ hre hτ ↦ ?_⟩
  have hr : 1 ≤ √τ.im := Real.one_le_sqrt.mpr hτ
  have hr0 : 0 < √τ.im := one_pos.trans_le hr
  have hrτ : √τ.im ≤ τ.im := Real.sqrt_le_iff.mpr ⟨τ.im_pos.le, by nlinarith⟩
  have hbound : √τ.im ^ k * ‖(f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) τ‖ ≤ |C| * (6 * τ.im) ^ m := by
    rw [h.norm_slash_mapGL]
    refine (hC _).trans (mul_le_mul (le_abs_self C) ?_ (pow_nonneg (height_pos _).le m)
      (abs_nonneg C))
    rw [height_mul_ofFinite _ (inv_mem (map_mapGL_mem_range_integralGL δ))]
    refine pow_le_pow_left₀ (height_pos _).le ((le_self_pow₀ (one_le_height _) two_ne_zero).trans
      ((height_ofReal_toSL2R_sq_le hre hτ).trans_eq ?_)) m
    norm_num
  have hinv : √τ.im ^ (-k) ≤ τ.im ^ k.natAbs :=
    calc √τ.im ^ (-k) ≤ √τ.im ^ (k.natAbs : ℤ) := zpow_le_zpow_right₀ hr (by omega)
      _ = √τ.im ^ k.natAbs := zpow_natCast _ _
      _ ≤ τ.im ^ k.natAbs := pow_le_pow_left₀ hr0.le hrτ _
  calc ‖(f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) τ‖
      = √τ.im ^ (-k) * (√τ.im ^ k * ‖(f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) τ‖) := by
        rw [← mul_assoc, ← zpow_add₀ hr0.ne', neg_add_cancel, zpow_zero, one_mul]
    _ ≤ τ.im ^ k.natAbs * (|C| * (6 * τ.im) ^ m) :=
      mul_le_mul hinv hbound (by positivity) (pow_nonneg τ.im_pos.le _)
    _ = |C| * 6 ^ m * τ.im ^ (k.natAbs + m) := by
      rw [pow_add, mul_pow]
      ring

/-- **Moderate growth gives boundedness at the cusps.** If `f` is holomorphic and an adelic lift of
`f` has moderate growth, then `f ∣[k] δ` is bounded at `i∞` for every `δ ∈ SL₂(ℤ)`. Nothing is
assumed on the level or its character. -/
theorem IsAdelicLift.isBoundedAtImInfty_slash (hf : MDiff f) (h : IsAdelicLift J η k f φ)
    (hφ : HasModerateGrowth height φ) (δ : SL(2, ℤ)) :
    IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) := by
  obtain ⟨A, n, hA⟩ := h.exists_norm_slash_le hφ
  refine UpperHalfPlane.isBoundedAtImInfty_of_norm_le_mul_im_pow (hf.slash k _) (A := A) (B := 1)
    (n := n) fun τ hτ ↦ ?_
  -- Translate `τ` into the strip: `(f ∣[k] δ)(τ) = (f ∣[k] δ Tᵐ)(τ - m)`.
  set m := ⌊τ.re⌋
  set τ₀ : ℍ := (-(m : ℝ)) +ᵥ τ with hτ₀
  have him : τ₀.im = τ.im := vadd_im _ _
  have hre : |τ₀.re| ≤ 1 := by
    rw [hτ₀, vadd_re, neg_add_eq_sub, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have hval : (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) τ =
      (f ∣[k] (mapGL ℝ (δ * ModularGroup.T ^ m) : GL (Fin 2) ℝ)) τ₀ := by
    rw [map_mul, SlashAction.slash_mul, ← coe_GL_eq_mapGL (ModularGroup.T ^ m),
      ← ModularForm.SL_slash, ModularForm.slash_T_zpow_apply, hτ₀, vadd_vadd, add_neg_cancel,
      zero_vadd]
  rw [hval, ← him]
  exact hA _ _ hre (him ▸ hτ)

/-! ### The equivalence -/

/-- **Moderate growth and holomorphy at the cusps**, with the cusps represented by `SL₂(ℤ)`: an
adelic lift of a holomorphic function `f` has moderate growth exactly when `f ∣[k] δ` is bounded at
`i∞` for every `δ ∈ SL₂(ℤ)`. -/
theorem IsAdelicLift.hasModerateGrowth_iff_forall_slash
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) (h : IsAdelicLift J η k f φ) :
    HasModerateGrowth height φ ↔
      ∀ δ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) :=
  ⟨h.isBoundedAtImInfty_slash hf, h.hasModerateGrowth hJ hdet hη hf.continuous⟩

/-- **Moderate growth and holomorphy at the cusps**: an adelic lift of a holomorphic function `f`
has moderate growth exactly when `f` is bounded, in weight `k`, at every cusp of the rational
intersection `Γ_J = GL₂(ℚ)^+ ∩ J`. -/
theorem IsAdelicLift.hasModerateGrowth_iff
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) (h : IsAdelicLift J η k f φ) :
    HasModerateGrowth height φ ↔
      ∀ c : OnePoint ℝ, IsCusp c (AdelicExamples.GL2.componentGroupReal J 1) →
        c.IsBoundedAt f k := by
  rw [h.hasModerateGrowth_iff_forall_slash hJ hdet hη hf]
  simp only [AdelicExamples.GL2.isCusp_componentGroupReal_iff hJ, isCusp_SL2Z_iff']
  constructor
  · rintro H _ ⟨δ, rfl⟩
    exact (OnePoint.isBoundedAt_iff rfl).mpr (H δ)
  · exact fun H δ ↦ (OnePoint.isBoundedAt_iff rfl).mp (H _ ⟨δ, rfl⟩)

/-! ### Levels `K₀(N)` and `K₁(N)` -/

section Level

variable {N : ℕ} [NeZero N]

/-- The kernel of the level character of `K₀(N)` is open: it contains `K₁(N)`. -/
theorem isOpen_ker_levelCharacter (χ : (ZMod N)ˣ →* ℂˣ) :
    IsOpen ((levelCharacter N χ).ker : Set (level0 ℚ (Ideal.span {(N : ℤ)}))) := by
  have hle : (level1 ℚ (Ideal.span {(N : ℤ)})).subgroupOf (level0 ℚ (Ideal.span {(N : ℤ)})) ≤
      (levelCharacter N χ).ker := fun u hu ↦
    MonoidHom.mem_ker.2 (levelCharacter_eq_one_of_mem_level1 N χ (Subgroup.mem_subgroupOf.1 hu))
  exact Subgroup.isOpen_mono hle (Subgroup.subgroupOf_isOpen _ _
    (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))))

/-- **Level `K₀(N)` with nebentypus `χ`**: an adelic lift of a holomorphic function `f` has moderate
growth exactly when `f` is bounded at every cusp of `Γ₀(N)`. -/
theorem IsAdelicLift.hasModerateGrowth_level0_iff {χ : (ZMod N)ˣ →* ℂˣ} (hf : MDiff f)
    (h : IsAdelicLift (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f φ) :
    HasModerateGrowth height φ ↔
      ∀ c : OnePoint ℝ, IsCusp c ((Gamma0 N).map (mapGL ℝ)) → c.IsBoundedAt f k := by
  rw [h.hasModerateGrowth_iff
    (isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    (map_det_level0 ℚ _).ge
    (isOpen_ker_levelCharacter χ) hf, AdelicExamples.GL2.componentGroupReal_level0]

/-- **Level `K₁(N)`**: an adelic lift of a holomorphic function `f`, for the trivial character, has
moderate growth exactly when `f` is bounded at every cusp of `Γ₁(N)`. -/
theorem IsAdelicLift.hasModerateGrowth_level1_iff (hf : MDiff f)
    (h : IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ) :
    HasModerateGrowth height φ ↔
      ∀ c : OnePoint ℝ, IsCusp c ((Gamma1 N).map (mapGL ℝ)) → c.IsBoundedAt f k := by
  rw [h.hasModerateGrowth_iff
    (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    (map_det_level1 ℚ _).ge
    (by simp [MonoidHom.ker_one]) hf, AdelicExamples.GL2.componentGroupReal_level1]

/-- The adelization of a modular form of weight `k` for `Γ₁(N)` has moderate growth. -/
theorem hasModerateGrowth_adelize_of_modularForm_Gamma1 {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F ((Gamma1 N).map (mapGL ℝ)) k] (f : F) :
    HasModerateGrowth height (adelize (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f) :=
  ((isAdelicLift_slashInvariantForm_Gamma1 f).hasModerateGrowth_level1_iff
    (ModularFormClass.holo f)).mpr fun _ hc ↦ ModularFormClass.bdd_at_cusps f hc

end Level

end AdelicGL2

end TauCeti
