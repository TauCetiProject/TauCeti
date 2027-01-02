/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Haar
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson.Pi
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.LatticeSum
import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# The theta function of a function on `𝔸_K^ι`

Let `K` be a number field with adeles `𝔸` and `ι` a finite type. The theta function of
`f : 𝔸^ι → ℂ` is the function `θ_f (a) = ∑_{ξ ∈ K^ι ∖ {0}} f (a ξ)` of an idele `a`. Since `K^×`
permutes `K^ι ∖ {0}`, it is a function on the idele class group. For a type `ι` with one element
it is the theta function `adelicTheta` of Tate's thesis (`adelePiTheta_eq_adelicTheta`).

For `f ∈ S(𝔸^ι)` and every real `α > #ι` there is `C` with
`∑_{ξ ≠ 0} |f (a ξ)| ≤ C |a| ^ (-α)` for all ideles `a`
(`exists_forall_tsum_norm_comp_smul_algebraMap_le`): modulo `K^×` an idele is `2_∞ ^ k e` with `e`
in a compact set, for which the sum is bounded by
`exists_summable_forall_norm_comp_linearEquiv_twoInf_zpow_smul_le`. So `θ_f` decays faster than
every power of `|a|` as `|a| → ∞` and grows at most like `|a| ^ (-#ι - ε)` as `|a| → 0`. It follows
that the Mellin integral of `θ_f` against a quasi-character of absolute value `|a| ^ σ` converges
absolutely for `σ > #ι` (`integrable_mul_adelePiTheta`).

## Main definitions

* `TauCeti.GlobalNumberFields.adelePiTheta`: the theta function `θ_f` on the idele class group.

## Main results

* `TauCeti.GlobalNumberFields.adelePiTheta_comp_smul`,
  `TauCeti.GlobalNumberFields.adelePiTheta_comp_vecMul_map`: scaling `f` by an idele translates
  `θ_f`, and `θ_f` is unchanged when `f` is composed with an element of `GL_ι(K)`;
  `TauCeti.GlobalNumberFields.adelePiTheta_comp_equiv`: nor does it depend on the labelling of the
  coordinates.
* `TauCeti.GlobalNumberFields.exists_forall_tsum_norm_comp_smul_algebraMap_le`: the bound above, and
  `TauCeti.GlobalNumberFields.exists_forall_tsum_norm_comp_linearEquiv_smul_algebraMap_le`: the
  same for `∑_{ξ ≠ 0} |f (T (a ξ))|`, uniformly in `T` from a compact family of linear
  automorphisms of `𝔸^ι`.
* `TauCeti.GlobalNumberFields.adelePiTheta_add`: `θ_{f + g} = θ_f + θ_g` for `f, g ∈ S(𝔸^ι)`.
* `TauCeti.GlobalNumberFields.continuous_adelePiTheta`: `θ_f` is continuous for `f ∈ S(𝔸^ι)`.
* `TauCeti.GlobalNumberFields.tsum_comp_smul_algebraMap`: dilated Poisson summation on `𝔸^ι`.
* `TauCeti.GlobalNumberFields.adelePiTheta_riemannRoch`: the Riemann–Roch theorem, which relates
  `θ_f (c)` and `θ_{𝓕 f} (c⁻¹)`.
* `TauCeti.GlobalNumberFields.integrable_mul_adelePiTheta`: absolute convergence of the Mellin
  integral of `θ_f`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
-/

public section

noncomputable section

open Matrix MeasureTheory Module NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-! ### Definition and symmetries -/

/-- Multiplying the argument by a principal idele permutes `K^ι ∖ {0}`, so the sum over `K^ι ∖ {0}`
of `f (a ξ)` depends only on the idele class of `a`. -/
private theorem tsum_comp_smul_eq_of_leftRel (f : (ι → 𝔸[K]) → ℂ) {a b : IdeleGroup (𝓞 K) K}
    (h : a⁻¹ * b ∈ IdeleGroup.principalSubgroup (𝓞 K) K) :
    ∑' ξ : {ξ : ι → K // ξ ≠ 0}, f (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)) =
      ∑' ξ : {ξ : ι → K // ξ ≠ 0}, f (b • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)) := by
  obtain ⟨γ, hγ⟩ := h
  have hb : b = a * IdeleGroup.unitEmbedding (𝓞 K) K γ := by rw [hγ, mul_inv_cancel_left]
  let e : {ξ : ι → K // ξ ≠ 0} ≃ {ξ : ι → K // ξ ≠ 0} :=
    (MulAction.toPerm γ).subtypeEquiv fun ξ ↦ (smul_ne_zero_iff_ne γ).symm
  rw [← e.tsum_eq]
  refine tsum_congr fun ξ ↦ congrArg f (funext fun i ↦ ?_)
  have he : (e ξ).val = γ • ξ.val :=
    congrArg Subtype.val (Equiv.subtypeEquiv_apply (MulAction.toPerm γ) _ ξ)
  simp only [he, hb, Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mul,
    IdeleGroup.val_unitEmbedding_apply, map_mul, mul_assoc]

variable (K) in
/-- **The theta function** of a function `f` on `𝔸_K^ι`: on the class of an idele `a`,
`θ_f (a) = ∑_{ξ ∈ K^ι ∖ {0}} f (a ξ)` (`adelePiTheta_mk`). It is well defined on the idele class
group because multiplication by `γ ∈ K^×` permutes `K^ι ∖ {0}`. -/
def adelePiTheta (f : (ι → 𝔸[K]) → ℂ) : IdeleClassGroup (𝓞 K) K → ℂ :=
  Quotient.lift (fun a : IdeleGroup (𝓞 K) K ↦
      ∑' ξ : {ξ : ι → K // ξ ≠ 0}, f (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)))
    fun _ _ h ↦ tsum_comp_smul_eq_of_leftRel f (QuotientGroup.leftRel_apply.1 h)

/-- The theta function at the class of an idele `a` is `∑_{ξ ∈ K^ι ∖ {0}} f (a ξ)`. -/
@[simp]
theorem adelePiTheta_mk (f : (ι → 𝔸[K]) → ℂ) (a : IdeleGroup (𝓞 K) K) :
    adelePiTheta K f a =
      ∑' ξ : {ξ : ι → K // ξ ≠ 0}, f (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)) :=
  (rfl)

/-- The theta function of the zero function is `0`. The zero function is written `fun _ ↦ 0`, the
form in which `simp` leaves `x ↦ Φ (x g)` for `Φ = 0`. -/
@[simp]
theorem adelePiTheta_zero : adelePiTheta K (fun _ : ι → 𝔸[K] ↦ (0 : ℂ)) = 0 := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H a => simp

/-- For empty `ι` the theta function is `0`, since `K^ι ∖ {0}` is empty. -/
@[simp]
theorem adelePiTheta_of_isEmpty [IsEmpty ι] (f : (ι → 𝔸[K]) → ℂ) : adelePiTheta K f = 0 := by
  have : IsEmpty {ξ : ι → K // ξ ≠ 0} := ⟨fun ξ ↦ ξ.property (Subsingleton.elim _ _)⟩
  ext c
  induction c using QuotientGroup.induction_on with
  | H a => simp

/-- The theta function is homogeneous: `θ_{r f} = r θ_f`. -/
theorem adelePiTheta_const_mul (r : ℂ) (f : (ι → 𝔸[K]) → ℂ) (c : IdeleClassGroup (𝓞 K) K) :
    adelePiTheta K (fun x ↦ r * f x) c = r * adelePiTheta K f c := by
  induction c using QuotientGroup.induction_on with
  | H a => simp only [adelePiTheta_mk, tsum_mul_left]

/-- Scaling the argument of `f` by an idele `z` translates the theta function by the class
of `z`. -/
theorem adelePiTheta_comp_smul (f : (ι → 𝔸[K]) → ℂ) (z : IdeleGroup (𝓞 K) K)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelePiTheta K (fun x ↦ f (z • x)) c = adelePiTheta K f (z * c) := by
  induction c using QuotientGroup.induction_on with
  | H a => simp only [← QuotientGroup.mk_mul, adelePiTheta_mk, mul_smul]

/-- The theta functions of `f` and of `x ↦ f (-x)` agree. -/
@[simp]
theorem adelePiTheta_comp_neg (f : (ι → 𝔸[K]) → ℂ) :
    adelePiTheta K (fun x ↦ f (-x)) = adelePiTheta K f := by
  -- `-1` is a principal idele, so its class is trivial
  have hu : IdeleGroup.unitEmbedding (𝓞 K) K (-1) = -1 := Units.ext (by simp)
  have h1 : ((-1 : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨-1, hu⟩
  ext c
  have h := adelePiTheta_comp_smul f (-1) c
  rw [h1, one_mul c] at h
  simpa using h

/-- For a type `ι` with one element, the theta function on `𝔸^ι` is the theta function
`adelicTheta` on `𝔸`. -/
theorem adelePiTheta_eq_adelicTheta [Unique ι] (f : (ι → 𝔸[K]) → ℂ) :
    adelePiTheta K f = adelicTheta K fun x ↦ f fun _ ↦ x := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H a =>
    let e : Kˣ ≃ {ξ : ι → K // ξ ≠ 0} := unitsEquivNeZero.trans
      ((Equiv.funUnique ι K).symm.subtypeEquiv fun x ↦ by simp [funext_iff])
    have he (u : Kˣ) (i : ι) : (e u).val i = u := by simp [e]
    simp only [adelePiTheta_mk, adelicTheta_mk, ← e.tsum_eq, he, Pi.smul_def, Units.smul_def,
      smul_eq_mul]

/-- The theta function is unchanged when the coordinates are relabelled along `e : ι ≃ κ`. -/
theorem adelePiTheta_comp_equiv {κ : Type*} (e : ι ≃ κ) (f : (ι → 𝔸[K]) → ℂ) :
    adelePiTheta K (fun x : κ → 𝔸[K] ↦ f (x ∘ e)) = adelePiTheta K f := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H a =>
    let E : {ξ : κ → K // ξ ≠ 0} ≃ {ξ : ι → K // ξ ≠ 0} :=
      (e.arrowCongr (Equiv.refl K)).symm.subtypeEquiv fun ξ ↦ by
        simp [funext_iff, e.symm.forall_congr_left]
    rw [adelePiTheta_mk, adelePiTheta_mk, ← E.tsum_eq]
    rfl

/-- The theta function is unchanged when `f` is composed with right multiplication by an element of
`GL_ι(K)`, which permutes `K^ι ∖ {0}`. -/
theorem adelePiTheta_comp_vecMul_map [Fintype ι] [DecidableEq ι] (f : (ι → 𝔸[K]) → ℂ)
    (γ : GL ι K) :
    adelePiTheta K (fun x ↦ f (x ᵥ* (γ.map (algebraMap K 𝔸[K]) : Matrix ι ι 𝔸[K]))) =
      adelePiTheta K f := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H a =>
    let T : (ι → K) ≃ₗ[K] (ι → K) :=
      Matrix.toLinearEquivRight'OfInv (Units.inv_mul γ) (Units.mul_inv γ)
    have hT (x : ι → K) : T x = x ᵥ* (γ : Matrix ι ι K) := by
      ext j
      rw [toLinearEquivRight'OfInv_apply, toLinearMapRight'_apply]
    let e : {ξ : ι → K // ξ ≠ 0} ≃ {ξ : ι → K // ξ ≠ 0} :=
      T.toEquiv.subtypeEquiv fun ξ ↦ T.map_ne_zero_iff.symm
    rw [adelePiTheta_mk, adelePiTheta_mk]
    refine Eq.trans (tsum_congr fun ξ ↦ congrArg f (funext fun i ↦ ?_))
      (e.tsum_eq fun ξ ↦ f (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)))
    have he : (e ξ).val = ξ.val ᵥ* (γ : Matrix ι ι K) :=
      (congrArg Subtype.val (Equiv.subtypeEquiv_apply T.toEquiv _ ξ)).trans (hT ξ.val)
    have hmap : algebraMap K 𝔸[K] ((e ξ).val i) =
        ((fun j ↦ algebraMap K 𝔸[K] (ξ.val j)) ᵥ*
          (γ.map (algebraMap K 𝔸[K]) : Matrix ι ι 𝔸[K])) i := by
      rw [he, RingHom.map_vecMul, GeneralLinearGroup.val_map_apply, Function.comp_def]
    simp only [Units.smul_def, smul_vecMul, Pi.smul_apply, hmap]

/-! ### Growth, continuity and integrability -/

section Bound

/-- For the idele `a = 2_∞ ^ k e γ` with `γ ∈ K^×` one has `|a| = 2 ^ (d k) |e|`, `d = [K : ℚ]`, so
the factor `(2 ^ k) ^ (-d α)` is `|e| ^ α |a| ^ (-α)`. -/
private theorem two_zpow_rpow_neg_eq (k : ℤ) (e : IdeleGroup (𝓞 K) K) (γ : Kˣ) (α : ℝ) :
    ((2 : ℝ) ^ k) ^ (-(finrank ℚ K * α)) = ((ideleNorm e : ℝ≥0) : ℝ) ^ α *
      ((ideleNorm (twoInf K ^ k * e * IdeleGroup.unitEmbedding (𝓞 K) K γ) : ℝ≥0) : ℝ) ^ (-α) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have he0 := coe_ideleNorm_pos e
  have hcomm : ((2 : ℝ) ^ finrank ℚ K) ^ k = ((2 : ℝ) ^ k) ^ finrank ℚ K := by
    simpa only [zpow_natCast] using zpow_comm (2 : ℝ) (finrank ℚ K) k
  have ha : ((ideleNorm (twoInf K ^ k * e * IdeleGroup.unitEmbedding (𝓞 K) K γ) : ℝ≥0) : ℝ) =
      ((2 : ℝ) ^ k) ^ finrank ℚ K * ((ideleNorm e : ℝ≥0) : ℝ) := by
    simp only [map_mul, ideleNorm_unitEmbedding, mul_one, Units.val_mul, NNReal.coe_mul,
      coe_ideleNorm_twoInf_zpow, hcomm]
  have hpow : (((2 : ℝ) ^ k) ^ finrank ℚ K) ^ (-α) = ((2 : ℝ) ^ k) ^ (-(finrank ℚ K * α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le, mul_neg]
  have hcancel : ((ideleNorm e : ℝ≥0) : ℝ) ^ α * ((ideleNorm e : ℝ≥0) : ℝ) ^ (-α) = 1 := by
    rw [← Real.rpow_add he0, add_neg_cancel, Real.rpow_zero]
  rw [ha, Real.mul_rpow (by positivity) he0.le, hpow, mul_left_comm, hcancel, mul_one]

variable [Fintype ι]

/-- **Growth of theta series, uniformly in a family of linear automorphisms.** Let `f ∈ S(𝔸^ι)`, let
`α > #ι` be real, and let `T p` be linear automorphisms of `𝔸^ι` whose inverses depend continuously
on `p`. For a compact set `S` of parameters there is `C` such that for every `p ∈ S` and every idele
`a` the series `∑_{ξ ∈ K^ι ∖ {0}} |f (T p (a ξ))|` converges and is at most `C |a| ^ (-α)`. -/
theorem exists_forall_tsum_norm_comp_linearEquiv_smul_algebraMap_le {X : Type*}
    [TopologicalSpace X] (T : X → (ι → 𝔸[K]) ≃ₗ[𝔸[K]] (ι → 𝔸[K]))
    (hT : ∀ y, Continuous fun p ↦ (T p).symm y) {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) {α : ℝ} (hα : Fintype.card ι < α) {S : Set X}
    (hS : IsCompact S) :
    ∃ C : ℝ, ∀ p ∈ S, ∀ a : IdeleGroup (𝓞 K) K,
      Summable (fun ξ : {ξ : ι → K // ξ ≠ 0} ↦
        ‖f (T p (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)))‖) ∧
      ∑' ξ : {ξ : ι → K // ξ ≠ 0}, ‖f (T p (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)))‖ ≤
        C * ((ideleNorm a : ℝ≥0) : ℝ) ^ (-α) := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  obtain ⟨E, hE, hEa⟩ := exists_isCompact_forall_exists_twoInf_zpow_mul_eq (K := K)
  obtain ⟨u, hu, hu0, hfu⟩ := exists_summable_forall_norm_comp_linearEquiv_twoInf_zpow_smul_le
    (fun q : X × IdeleGroup (𝓞 K) K ↦ (LinearEquiv.smulOfUnit q.2).trans (T q.1))
    (fun y ↦ (Units.continuous_val.comp continuous_snd.inv).smul ((hT y).comp continuous_fst))
    hf (hS.prod hE) (r := finrank ℚ K * α) (by
      push_cast
      gcongr)
  obtain ⟨B, hB⟩ := hE.exists_bound_of_continuousOn
    (f := fun e ↦ ((ideleNorm e : ℝ≥0) : ℝ) ^ α)
    (continuous_coe_ideleNorm.rpow_const fun e ↦ .inl (coe_ideleNorm_pos e).ne').continuousOn
  refine ⟨B * ∑' ξ, u ξ, fun p hp a ↦ ?_⟩
  obtain ⟨k, e, γ, he, rfl⟩ := hEa a
  set a := twoInf K ^ k * e * IdeleGroup.unitEmbedding (𝓞 K) K γ
  have hnorm := two_zpow_rpow_neg_eq k e γ α
  let ε : {ξ : ι → K // ξ ≠ 0} → ι → K := fun ξ ↦ γ • ξ.val
  have hε : Function.Injective ε := (MulAction.injective γ).comp Subtype.val_injective
  have hle (ξ : {ξ : ι → K // ξ ≠ 0}) :
      ‖f (T p (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)))‖ ≤
        B * ((ideleNorm a : ℝ≥0) : ℝ) ^ (-α) * u (ε ξ) := by
    have h := hfu (ε ξ) ((smul_ne_zero_iff_ne γ).2 ξ.property) (p, e) ⟨hp, he⟩ k
    rw [hnorm] at h
    have hv : LinearEquiv.smulOfUnit e (twoInf K ^ k • fun i ↦ algebraMap K 𝔸[K] (ε ξ i)) =
        a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i) := by
      ext1 i
      simp only [ε, a, LinearEquiv.smulOfUnit_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
        Units.val_mul, IdeleGroup.val_unitEmbedding_apply, map_mul]
      ring
    rw [LinearEquiv.trans_apply, hv] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hB e he)) ?_) (hu0 _))
    exact Real.rpow_nonneg (coe_ideleNorm_pos a).le _
  have hsum := (hu.comp_injective hε).mul_left (B * ((ideleNorm a : ℝ≥0) : ℝ) ^ (-α))
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum
  refine ⟨hs, (hs.tsum_le_tsum hle hsum).trans ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB e he)
  rw [tsum_mul_left, mul_right_comm]
  gcongr
  exact (hu.comp_injective hε).tsum_le_tsum_of_inj ε hε (fun _ _ ↦ hu0 _) (fun _ ↦ le_rfl) hu

/-- **Growth of theta series.** For `f ∈ S(𝔸^ι)` and a real `α > #ι` there is `C` such that for
every idele `a` the series `∑_{ξ ∈ K^ι ∖ {0}} |f (a ξ)|` converges and is at most
`C |a| ^ (-α)`. -/
theorem exists_forall_tsum_norm_comp_smul_algebraMap_le {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) {α : ℝ} (hα : Fintype.card ι < α) :
    ∃ C : ℝ, ∀ a : IdeleGroup (𝓞 K) K,
      Summable (fun ξ : {ξ : ι → K // ξ ≠ 0} ↦ ‖f (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i))‖) ∧
      ∑' ξ : {ξ : ι → K // ξ ≠ 0}, ‖f (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i))‖ ≤
        C * ((ideleNorm a : ℝ≥0) : ℝ) ^ (-α) :=
  have ⟨C, hC⟩ := exists_forall_tsum_norm_comp_linearEquiv_smul_algebraMap_le
    (fun _ : Unit ↦ LinearEquiv.refl 𝔸[K] (ι → 𝔸[K])) (fun _ ↦ continuous_const) hf hα
    isCompact_univ
  ⟨C, fun a ↦ hC () trivial a⟩

/-- For `f ∈ S(𝔸^ι)` and an idele `a`, the function `ξ ↦ f (a ξ)` is summable over
`K^ι ∖ {0}`. -/
theorem summable_comp_smul_algebraMap {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (a : IdeleGroup (𝓞 K) K) :
    Summable fun ξ : {ξ : ι → K // ξ ≠ 0} ↦ f (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i)) :=
  have ⟨_, hC⟩ := exists_forall_tsum_norm_comp_smul_algebraMap_le hf (lt_add_one _)
  (hC a).1.of_norm

/-- The theta function is additive on `S(𝔸^ι)`: `θ_{f + g} = θ_f + θ_g`. -/
theorem adelePiTheta_add {f g : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (hg : g ∈ adelePiSchwartzBruhat K ι) :
    adelePiTheta K (f + g) = adelePiTheta K f + adelePiTheta K g := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H a =>
    simp only [Pi.add_apply, adelePiTheta_mk]
    exact (summable_comp_smul_algebraMap hf a).tsum_add (summable_comp_smul_algebraMap hg a)

/-- For `f ∈ S(𝔸^ι)` and an idele `a`, `∑_{ξ ∈ K^ι} f (a ξ) = f (0) + θ_f (a)`. -/
theorem tsum_comp_smul_algebraMap_eq_add_adelePiTheta {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) (a : IdeleGroup (𝓞 K) K) :
    ∑' ξ : ι → K, f (a • fun i ↦ algebraMap K 𝔸[K] (ξ i)) = f 0 + adelePiTheta K f a := by
  have hs := summable_algebraMap_of_mem_adelePiSchwartzBruhat
    (comp_smul_mem_adelePiSchwartzBruhat a hf)
  have h0 : (a • fun _ : ι ↦ algebraMap K 𝔸[K] 0) = 0 := by
    ext1 i
    simp
  have he := (Equiv.subtypeEquivRight fun _ : ι → K ↦ Set.mem_compl_singleton_iff).tsum_eq
    fun ξ : {ξ : ι → K // ξ ≠ 0} ↦ f (a • fun i ↦ algebraMap K 𝔸[K] (ξ.val i))
  rw [← hs.tsum_subtype_add_tsum_subtype_compl {(0 : ι → K)}, adelePiTheta_mk, ← he,
    tsum_singleton (0 : ι → K) fun ξ ↦ f (a • fun i ↦ algebraMap K 𝔸[K] (ξ i))]
  simp only [Pi.zero_apply, h0, Equiv.subtypeEquivRight_apply_coe]

/-- **Dilated Poisson summation on `𝔸_K^ι`.** For `f ∈ S(𝔸^ι)`, its self-dual transform `𝓕 f` and
an idele `a`, `∑_{ξ ∈ K^ι} f (a ξ) = |a| ^ (-#ι) ∑_{ξ ∈ K^ι} 𝓕 f (a⁻¹ ξ)`. -/
theorem tsum_comp_smul_algebraMap {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (a : IdeleGroup (𝓞 K) K) :
    ∑' ξ : ι → K, f (a • fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
      ((((ideleNorm a : ℝ≥0) : ℝ) : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑' ξ : ι → K, adelePiFourier K ι f (a⁻¹ • fun i ↦ algebraMap K 𝔸[K] (ξ i)) := by
  rw [← tsum_adelePiFourier_algebraMap (comp_smul_mem_adelePiSchwartzBruhat a hf),
    ← tsum_mul_left]
  simp only [adelePiFourier_comp_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

/-- **The Riemann–Roch theorem for theta functions on `𝔸_K^ι`.** For `f ∈ S(𝔸^ι)`, its self-dual
transform `𝓕 f` and an idele class `c`,
`θ_f (c) = ‖c‖ ^ (-#ι) (𝓕 f (0) + θ_{𝓕 f} (c⁻¹)) - f (0)`. -/
theorem adelePiTheta_riemannRoch {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (c : IdeleClassGroup (𝓞 K) K) :
    adelePiTheta K f c = ((((ideleClassNorm c : ℝ≥0) : ℝ) : ℂ) ^ Fintype.card ι)⁻¹ *
      (adelePiFourier K ι f 0 + adelePiTheta K (adelePiFourier K ι f) c⁻¹) - f 0 := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [ideleClassNorm_mk, ← QuotientGroup.mk_inv, ← tsum_comp_smul_algebraMap_eq_add_adelePiTheta
      (adelePiFourier_mem_adelePiSchwartzBruhat hf), ← tsum_comp_smul_algebraMap hf,
      tsum_comp_smul_algebraMap_eq_add_adelePiTheta hf, add_sub_cancel_left]

/-- A continuous function on `𝔸^ι` which is dominated by a Schwartz–Bruhat function has a continuous
theta function. -/
theorem continuous_adelePiTheta_of_norm_le {f F : (ι → 𝔸[K]) → ℂ} (hf : Continuous f)
    (hF : F ∈ adelePiSchwartzBruhat K ι) (hfF : ∀ x, ‖f x‖ ≤ ‖F x‖) :
    Continuous (adelePiTheta K f) := by
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_iff_continuousAt.2
    fun a ↦ ?_)
  obtain ⟨S, hS, haS⟩ := exists_compact_mem_nhds a
  obtain ⟨u, hu, hFu⟩ := exists_summable_forall_norm_comp_linearEquiv_add_algebraMap_le
    (fun a : IdeleGroup (𝓞 K) K ↦ LinearEquiv.smulOfUnit a)
    LinearEquiv.continuous_smulOfUnit_symm_apply hF (hS.prod (isCompact_singleton (x := 0)))
  simp only [Function.comp_def, adelePiTheta_mk]
  refine ContinuousOn.continuousAt (continuousOn_tsum (fun ξ ↦ Continuous.continuousOn ?_)
    (hu.comp_injective Subtype.val_injective) fun ξ b hb ↦ (hfF _).trans ?_) haS
  · exact hf.comp (Units.continuous_val.smul continuous_const)
  · simpa [LinearEquiv.smulOfUnit_apply, Units.smul_def] using hFu ξ.val (b, 0) ⟨hb, rfl⟩

/-- **The theta function of `f ∈ S(𝔸^ι)` is continuous** on the idele class group. -/
theorem continuous_adelePiTheta {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) :
    Continuous (adelePiTheta K f) :=
  continuous_adelePiTheta_of_norm_le (continuous_of_mem_adelePiSchwartzBruhat hf) hf fun _ ↦ le_rfl

variable [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [BorelSpace (IdeleClassGroup (𝓞 K) K)]

/-- The Mellin integral of `integrable_mul_adelePiTheta` converges absolutely for every continuous
function dominated by a Schwartz–Bruhat function. -/
theorem integrable_mul_adelePiTheta_of_norm_le {f F : (ι → 𝔸[K]) → ℂ} (hf : Continuous f)
    (hF : F ∈ adelePiSchwartzBruhat K ι) (hfF : ∀ x, ‖f x‖ ≤ ‖F x‖)
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {χ : HeckeCharacter K}
    (hχ : Fintype.card ι < χ.shift) :
    Integrable (fun c ↦ (χ c : ℂ) * adelePiTheta K f c) ν := by
  obtain ⟨α, hα, hαχ⟩ := exists_between hχ
  have hbound {β : ℝ} (hβ : Fintype.card ι < β) : ∃ C : ℝ, ∀ c,
      ‖(χ c : ℂ) * adelePiTheta K f c‖ ≤
        C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (χ.shift - β) := by
    obtain ⟨C, hC⟩ := exists_forall_tsum_norm_comp_smul_algebraMap_le hF hβ
    refine ⟨C, fun c ↦ ?_⟩
    have hc := coe_ideleClassNorm_pos c
    suffices h : ‖adelePiTheta K f c‖ ≤ C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-β) by
      calc ‖(χ c : ℂ) * adelePiTheta K f c‖
          = ((ideleClassNorm c : ℝ≥0) : ℝ) ^ χ.shift * ‖adelePiTheta K f c‖ := by
            rw [norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift]
        _ ≤ ((ideleClassNorm c : ℝ≥0) : ℝ) ^ χ.shift *
              (C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (-β)) := by gcongr
        _ = C * ((ideleClassNorm c : ℝ≥0) : ℝ) ^ (χ.shift - β) := by
            rw [mul_left_comm, ← Real.rpow_add hc, ← sub_eq_add_neg]
    induction c using QuotientGroup.induction_on with
    | H a =>
      have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ hfF _) (hC a).1
      rw [adelePiTheta_mk, ideleClassNorm_mk]
      exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum (fun _ ↦ hfF _) (hC a).1).trans
        (hC a).2)
  obtain ⟨C, hC⟩ := hbound hα
  obtain ⟨C', hC'⟩ := hbound (hχ.trans (lt_add_one _))
  refine ((ν.integrable_min_ideleClassNorm_rpow (a := χ.shift - (χ.shift + 1)) (by linarith)
    (sub_pos.2 hαχ)).const_mul (max C C')).mono'
    ((Units.continuous_val.comp χ.continuous).mul
      (continuous_adelePiTheta_of_norm_le hf hF hfF)).aestronglyMeasurable (.of_forall fun c ↦ ?_)
  have hc := coe_ideleClassNorm_pos c
  rw [mul_min_of_nonneg _ _ ?_]
  · refine le_min ((hC' c).trans ?_) ((hC c).trans ?_) <;> gcongr
    exacts [le_max_right _ _, le_max_left _ _]
  · have h := (norm_nonneg _).trans (hC c)
    exact le_max_of_le_left (nonneg_of_mul_nonneg_left h (by positivity))

/-- **Absolute convergence of the Mellin integral of a theta function.** For `f ∈ S(𝔸^ι)` and a
quasi-character `χ` of the idele class group with `|χ (c)| = ‖c‖ ^ σ`, `σ > #ι`, the function
`χ θ_f` is integrable for every Haar measure. -/
theorem integrable_mul_adelePiTheta {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {χ : HeckeCharacter K}
    (hχ : Fintype.card ι < χ.shift) :
    Integrable (fun c ↦ (χ c : ℂ) * adelePiTheta K f c) ν :=
  integrable_mul_adelePiTheta_of_norm_le (continuous_of_mem_adelePiSchwartzBruhat hf) hf
    (fun _ ↦ le_rfl) ν hχ

end Bound

end TauCeti.GlobalNumberFields
