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
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodicGrowth
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Congruence
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Moderate growth of the adelization and holomorphy at the cusps

Let `J` be a compact open subgroup of `GL₂(𝔸_f)` over `ℚ` whose determinants contain `Ô^×`, let
`η : J → ℂ^×` be a character with open kernel, and let `φ` be an adelic lift, in weight `k`, of a
holomorphic function `f` on the upper half-plane. Then `φ` has moderate growth, for the height
`TauCeti.AdelicGL2.height` on `GL₂(𝔸)`, exactly when `f` is bounded at every cusp of
`Γ_J = GL₂(ℚ)^+ ∩ J`, that is, when `f ∣[k] g` is bounded at `i∞` whenever `g • ∞` is a cusp.

The condition at the cusps concerns the slash transforms of `f`. It does not say that
`y^{k/2} |f(z)|`, which is `|φ|`, is bounded: that fails for Eisenstein series of positive weight.

**From the cusps to the height.** Write `x = γ g u` with `u ∈ GL₂(Ô)` and with `g • i` in the
fundamental domain of `SL₂(ℤ)`. Since `J` meets `GL₂(Ô)` in a subgroup of finite index, `φ(x)` is,
up to a factor of absolute value `1`, one of finitely many translates of `f` evaluated at `g • i`,
so it is `O(Im (g • i)^{|k|/2})`; and `Im (g • i) ≤ H(x)²`.

**From the height to the cusps.** For `δ ∈ SL₂(ℤ)`, moderate growth of `φ` bounds `f ∣[k] δ` by a
power of `Im z` on vertical strips. A holomorphic periodic function with such a bound is bounded at
`i∞`.

## Main results

* `TauCeti.AdelicGL2.IsAdelicLift.hasModerateGrowth_iff`: an adelic lift of a holomorphic function
  has moderate growth exactly when the function is bounded at the cusps.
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

/-- A character with open kernel of a compact group has absolute value `1`: it has finite order. -/
private theorem norm_eq_one_of_isOpen_ker
    (hJc : IsCompact (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (hη : IsOpen (η.ker : Set J))
    (u : J) : ‖(η u : ℂ)‖ = 1 := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJc
  have : Finite (J ⧸ η.ker) := Subgroup.quotient_finite_of_isOpen _ hη
  obtain ⟨n, hn, -, hu⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := η.ker)) u
  refine Complex.norm_eq_one_of_pow_eq_one (n := n) ?_ hn.ne'
  rw [← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.mem_ker.1 hu, Units.val_one]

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
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : ∀ u : J, ‖(η u : ℂ)‖ = 1)
    (hf : Continuous f) (h : IsAdelicLift J η k f φ)
    (hb : ∀ q : GL (Fin 2) ℚ,
      IsBoundedAtImInfty (f ∣[k] GeneralLinearGroup.map (algebraMap ℚ ℝ) q))
    (u : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :
    ∃ C : ℝ, ∀ g : GL (Fin 2) ℝ, 0 < g.det.val → g • UpperHalfPlane.I ∈ ModularGroup.fd →
      ‖φ (ofReal g * ofFinite u)‖ ≤ C * (g • UpperHalfPlane.I).im ^ (|(k : ℝ)| / 2) := by
  obtain ⟨q, hq, j, hj, rfl⟩ := AdelicExamples.GL2.exists_glpos_mul_eq hJ hdet u
  set Q := GeneralLinearGroup.map (algebraMap ℚ ℝ) q⁻¹ with hQ
  have hQdet : 0 < Q.det.val := by
    rw [hQ, GeneralLinearGroup.val_det_map, eq_ratCast, Rat.cast_pos, map_inv,
      Units.val_inv_eq_inv_val, inv_pos]
    exact (mem_glpos _).mp hq
  set F := unitarySlash k Q f with hF
  -- `φ(g u) = η(j) (F |ᵤ g)(i)`.
  have hφ {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
      ‖φ (ofReal g * ofFinite (GeneralLinearGroup.map (algebraMap ℚ _) q * j))‖ =
        (g • UpperHalfPlane.I).im ^ ((k : ℝ) / 2) * ‖F (g • UpperHalfPlane.I)‖ := by
    have key : ofReal g * ofFinite (GeneralLinearGroup.map (algebraMap ℚ _) q * j) =
        ofRat q * ofReal (Q * g) * ofFinite ((⟨j, hj⟩ : J) : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) :=
      glEquiv.injective (by simp [hQ])
    have hdet' : 0 < (Q * g).det.val := by
      rw [map_mul, Units.val_mul]
      exact mul_pos hQdet hg
    rw [key, h.apply_mul q hdet', norm_mul, hη, one_mul, unitarySlash_mul,
      norm_unitarySlash_apply_I k hg]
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
  refine ⟨C, fun g hg hgD ↦ ?_⟩
  rw [hφ hg]
  exact (Real.le_norm_self _).trans (hC _ hgD)

/-- The bound of `exists_bound_mul_ofFinite`, uniformly in `u ∈ GL₂(Ô)`. -/
private theorem exists_bound_mul_ofFinite_of_mem_range_integralGL
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hη1 : ∀ u : J, ‖(η u : ℂ)‖ = 1) (hf : Continuous f) (h : IsAdelicLift J η k f φ)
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
  choose C hC using exists_bound_mul_ofFinite hJ hdet hη1 hf h hb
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
    (hJc : IsCompact (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : Continuous f) (h : IsAdelicLift J η k f φ)
    (H : ∀ δ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ))) :
    HasModerateGrowth height φ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_mul_ofFinite_of_mem_range_integralGL hJ hdet hη
    (norm_eq_one_of_isOpen_ker hJc hη) hf h (isBoundedAtImInfty_slash_rat H)
  refine hasModerateGrowth_iff.mpr ⟨2 * (|(k : ℝ)| / 2), by positivity, C, hC0, fun x ↦ ?_⟩
  obtain ⟨γ, g, u, hg, rfl⟩ := exists_ofRat_mul_ofReal_mul_ofFinite_eq
    (isOpenEmbedding_integralGL ℚ (Fin 2) (R := ℤ)).isOpen_range
    (map_det_range_integralGL ℚ (Fin 2)).ge x
  -- Move `g • i` into the fundamental domain.
  obtain ⟨δ, hδ⟩ := ModularGroup.exists_smul_mem_fd (g • UpperHalfPlane.I)
  set δf := GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ) with hδf
  have hδK : δf ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range := by
    have hint : δf = GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) δ.toGL := by
      ext i j
      simp [hδf, mapGL_coe_matrix]
    rw [hint, ← principalLevel_top]
    exact map_algebraMap_mem_principalLevel fun _ _ ↦ Submodule.mem_top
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

/-- The slash transforms by `SL₂(ℤ)` of a function of level `J` are periodic, if the character of
`J` has open kernel. -/
private theorem exists_periodic_slash (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hη : IsOpen (η.ker : Set J)) (hf : f ∈ levelFunctions J η k) (δ : SL(2, ℤ)) :
    ∃ n : ℕ, 0 < n ∧
      Function.Periodic ((f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) ∘ ofComplex) (n : ℝ) := by
  -- A power of the conjugate of `T` by `δ` lies in the kernel of `η`.
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero
    (AdelicExamples.GL2.relIndex_componentGroup_range_mapGL_ne_zero (g := 1)
      (isOpen_map_ker hJ hη)) (a := mapGL ℚ (δ * ModularGroup.T * δ⁻¹)) ⟨_, rfl⟩
  refine ⟨n, hn, ?_⟩
  obtain ⟨hpos, hker⟩ := AdelicExamples.GL2.mem_componentGroup_iff.1 hmem.1
  rw [inv_one, one_mul, mul_one] at hker
  obtain ⟨j, hj, hja⟩ := Subgroup.mem_map.1 hker
  have hinv : unitarySlash k (GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (mapGL ℚ (δ * ModularGroup.T * δ⁻¹) ^ n)) f = f := by
    have hJmem : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))
        (mapGL ℚ (δ * ModularGroup.T * δ⁻¹) ^ n) ∈ J := hja ▸ j.property
    have hj' : (⟨_, hJmem⟩ : J) = j := Subtype.ext hja.symm
    rw [mem_levelFunctions_iff.mp hf _ hpos hJmem, hj', MonoidHom.mem_ker.1 hj, Units.val_one,
      inv_one, one_smul]
  have hreal : GeneralLinearGroup.map (algebraMap ℚ ℝ)
      (mapGL ℚ (δ * ModularGroup.T * δ⁻¹) ^ n) * mapGL ℝ δ =
        mapGL ℝ δ * mapGL ℝ (ModularGroup.T ^ n) := by
    rw [← map_pow (mapGL ℚ), map_mapGL, ← map_mul, ← map_mul, conj_pow, inv_mul_cancel_right]
  set F := f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) with hFdef
  have hF : unitarySlash k (mapGL ℝ (ModularGroup.T ^ n)) F = F := by
    rw [hFdef, ← unitarySlash_mapGL, ← unitarySlash_mul, ← hreal, unitarySlash_mul, hinv]
  have hT : ((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (n : ℤ); 0, 1] := by
    rw [← zpow_natCast, ModularGroup.coe_T_zpow]
  refine periodic_comp_ofComplex fun τ ↦ ?_
  have hden : denom (mapGL ℝ (ModularGroup.T ^ n)) τ = 1 := by
    rw [denom, mapGL_coe_matrix, map_apply_coe, hT]
    simp
  have hsmul : mapGL ℝ (ModularGroup.T ^ n) • τ = (n : ℝ) +ᵥ τ := by
    rw [mapGL_smul, ← zpow_natCast]
    ext
    rw [ModularGroup.coe_T_zpow_smul_eq, coe_vadd]
    push_cast
    ring
  have hτ := congrFun hF τ
  rw [unitarySlash_apply_of_det_pos k (by simp), hden, hsmul, det_mapGL, Units.val_one,
    Real.one_rpow, Complex.ofReal_one, _root_.one_zpow, one_mul, one_mul] at hτ
  exact hτ

/-- **Moderate growth gives boundedness at the cusps.** If `f` is holomorphic and an adelic lift of
`f` has moderate growth, then `f ∣[k] δ` is bounded at `i∞` for every `δ ∈ SL₂(ℤ)`. -/
theorem IsAdelicLift.isBoundedAtImInfty_slash
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) (h : IsAdelicLift J η k f φ) (hφ : HasModerateGrowth height φ) (δ : SL(2, ℤ)) :
    IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) := by
  obtain ⟨n, hn, hper⟩ := exists_periodic_slash hJ hη h.mem_levelFunctions δ
  obtain ⟨C, m, hC⟩ := (HasModerateGrowth.iff_nat one_le_height).mp hφ
  set F := f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ) with hF
  set v := (GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) (mapGL ℚ δ))⁻¹ with hv
  -- The values of `F` through `φ`.
  have hval (τ : ℍ) : ((√τ.im : ℝ) : ℂ) ^ k * F τ =
      φ (ofReal (mapGL ℝ τ.toSL2R) * ofFinite v) := by
    have key : ofReal (mapGL ℝ δ * mapGL ℝ τ.toSL2R) =
        ofRat (mapGL ℚ δ) * (ofReal (mapGL ℝ τ.toSL2R) * ofFinite v) :=
      glEquiv.injective (by simp [hv])
    rw [← unitarySlash_toSL2R_apply_I, hF, ← unitarySlash_mapGL, ← unitarySlash_mul,
      ← h.apply_ofReal_eq_unitarySlash (by simp), key, h.ofRat_mul]
  set D : ℝ := 2 * ((n : ℝ) ^ 2 + 2)
  have hv0 := (height_pos (ofFinite v)).le
  refine UpperHalfPlane.isBoundedAtImInfty_of_periodic_of_strip_bound (hf.slash k _)
    (Nat.cast_pos.mpr hn) hper (A := |C| * (D * height (ofFinite v)) ^ m) (C := 1)
    (n := k.natAbs + m) fun τ h0 h1 hτ ↦ ?_
  have hr : 1 ≤ √τ.im := Real.one_le_sqrt.mpr hτ
  have hr0 : 0 < √τ.im := one_pos.trans_le hr
  have hrτ : √τ.im ≤ τ.im := Real.sqrt_le_iff.mpr ⟨τ.im_pos.le, by nlinarith⟩
  have hH : height (ofReal (mapGL ℝ τ.toSL2R)) ≤ D * τ.im :=
    (le_self_pow₀ (one_le_height _) two_ne_zero).trans
      (height_ofReal_toSL2R_sq_le (B := n) (by rwa [abs_of_nonneg h0]) hτ)
  have hbound : √τ.im ^ k * ‖F τ‖ ≤ |C| * (D * height (ofFinite v)) ^ m * τ.im ^ m := by
    have hnorm : √τ.im ^ k * ‖F τ‖ = ‖φ (ofReal (mapGL ℝ τ.toSL2R) * ofFinite v)‖ := by
      rw [← hval, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have hmul : height (ofReal (mapGL ℝ τ.toSL2R) * ofFinite v) ≤
        D * height (ofFinite v) * τ.im :=
      calc _ ≤ height (ofReal (mapGL ℝ τ.toSL2R)) * height (ofFinite v) := height_mul_le _ _
        _ ≤ D * τ.im * height (ofFinite v) := mul_le_mul_of_nonneg_right hH hv0
        _ = _ := by ring
    calc √τ.im ^ k * ‖F τ‖ ≤ C * height (ofReal (mapGL ℝ τ.toSL2R) * ofFinite v) ^ m :=
          hnorm ▸ hC _
      _ ≤ |C| * height (ofReal (mapGL ℝ τ.toSL2R) * ofFinite v) ^ m :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (height_pos _).le m)
      _ ≤ |C| * (D * height (ofFinite v) * τ.im) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos _).le hmul m) (abs_nonneg C)
      _ = _ := by rw [mul_pow (D * height (ofFinite v)) τ.im m, ← mul_assoc]
  have hinv : √τ.im ^ (-k) ≤ τ.im ^ k.natAbs := by
    calc √τ.im ^ (-k) ≤ √τ.im ^ (k.natAbs : ℤ) := zpow_le_zpow_right₀ hr (by omega)
      _ = √τ.im ^ k.natAbs := zpow_natCast _ _
      _ ≤ τ.im ^ k.natAbs := pow_le_pow_left₀ hr0.le hrτ _
  calc ‖F τ‖ = √τ.im ^ (-k) * (√τ.im ^ k * ‖F τ‖) := by
        rw [← mul_assoc, ← zpow_add₀ hr0.ne', neg_add_cancel, zpow_zero, one_mul]
    _ ≤ τ.im ^ k.natAbs * (|C| * (D * height (ofFinite v)) ^ m * τ.im ^ m) :=
      mul_le_mul hinv hbound (by positivity) (pow_nonneg τ.im_pos.le _)
    _ = |C| * (D * height (ofFinite v)) ^ m * τ.im ^ (k.natAbs + m) := by
      rw [pow_add]
      ring

/-! ### The equivalence -/

/-- **Moderate growth and holomorphy at the cusps**, with the cusps represented by `SL₂(ℤ)`: an
adelic lift of a holomorphic function `f` has moderate growth exactly when `f ∣[k] δ` is bounded at
`i∞` for every `δ ∈ SL₂(ℤ)`. -/
theorem IsAdelicLift.hasModerateGrowth_iff_forall_slash
    (hJc : IsCompact (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) (h : IsAdelicLift J η k f φ) :
    HasModerateGrowth height φ ↔
      ∀ δ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] (mapGL ℝ δ : GL (Fin 2) ℝ)) :=
  ⟨h.isBoundedAtImInfty_slash hJ hη hf, h.hasModerateGrowth hJc hJ hdet hη hf.continuous⟩

/-- **Moderate growth and holomorphy at the cusps**: an adelic lift of a holomorphic function `f`
has moderate growth exactly when `f` is bounded, in weight `k`, at every cusp of the rational
intersection `Γ_J = GL₂(ℚ)^+ ∩ J`. -/
theorem IsAdelicLift.hasModerateGrowth_iff
    (hJc : IsCompact (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
    (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hη : IsOpen (η.ker : Set J))
    (hf : MDiff f) (h : IsAdelicLift J η k f φ) :
    HasModerateGrowth height φ ↔
      ∀ c : OnePoint ℝ, IsCusp c (AdelicExamples.GL2.componentGroupReal J 1) →
        c.IsBoundedAt f k := by
  have := AdelicExamples.GL2.isArithmetic_componentGroupReal (g := 1) hJc hJ
  rw [h.hasModerateGrowth_iff_forall_slash hJc hJ hdet hη hf]
  constructor
  · intro H c hc
    obtain ⟨δ, rfl⟩ :=
      isCusp_SL2Z_iff'.mp ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)
    exact (OnePoint.isBoundedAt_iff (g := mapGL ℝ δ) rfl).mpr (H δ)
  · intro H δ
    exact (OnePoint.isBoundedAt_iff (g := mapGL ℝ δ) rfl).mp (H _
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr (isCusp_SL2Z_iff'.mpr ⟨δ, rfl⟩)))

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
  rw [h.hasModerateGrowth_iff (isCompact_level0 ℚ _)
    (isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))) (map_det_level0 ℚ _).ge
    (isOpen_ker_levelCharacter χ) hf, AdelicExamples.GL2.componentGroupReal_level0]

/-- **Level `K₁(N)`**: an adelic lift of a holomorphic function `f`, for the trivial character, has
moderate growth exactly when `f` is bounded at every cusp of `Γ₁(N)`. -/
theorem IsAdelicLift.hasModerateGrowth_level1_iff (hf : MDiff f)
    (h : IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k f φ) :
    HasModerateGrowth height φ ↔
      ∀ c : OnePoint ℝ, IsCusp c ((Gamma1 N).map (mapGL ℝ)) → c.IsBoundedAt f k := by
  rw [h.hasModerateGrowth_iff (isCompact_level1 ℚ _)
    (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))) (map_det_level1 ℚ _).ge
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
