/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.Configuration.Basic
public import TauCeti.Topology.Algebra.ConstMulAction
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Homotopy.Equiv
import TauCeti.Algebra.AddCircle
import TauCeti.Geometry.Manifold.Instances.AddCircle

/-!
# Configurations modulo shifts and translations

Let `ℓ > 0` and let `0 < p < q` be coprime. The shift of the index `σ` and the translation `d` by
`ℓ` act on the space `D_{p,q}` of configurations of type `(p, q)`
(`TauCeti.birkhoffConfigurations`). The orbits of the group `Γ` they generate
(`TauCeti.configurationGroup`) are the inscribed closed polygons without a marked first vertex. This
file proves:

* `Γ` is infinite cyclic (`TauCeti.nonempty_configurationGroup_mulEquiv`);
* `Γ` acts freely (`TauCeti.isCancelSMul_configurationGroup`) and properly discontinuously
  (`TauCeti.properlyDiscontinuousSMul_configurationGroup`) on `D_{p,q}`;
* the quotient `D_{p,q}/Γ` is homotopy equivalent to a circle
  (`TauCeti.ConfigurationQuotient.nonempty_homotopyEquiv_circle`).

The tool is the mean `(s 0 + ⋯ + s (q - 1)) / q` of a configuration (`TauCeti.configurationMean`):
`σ` adds `p ℓ / q` to it and `d` adds `ℓ`, so a generator of `Γ` adds `ℓ / q`. It therefore descends
to a map from `D_{p,q}/Γ` to the circle of length `ℓ / q` (`TauCeti.ConfigurationQuotient.mean`),
with a section sending `c` to the class of the configuration with equal gaps and mean `c`
(`TauCeti.ConfigurationQuotient.ofMean`, `TauCeti.ConfigurationQuotient.mean_comp_ofMean`). The
deformation of `D_{p,q}/Γ` onto a circle moves each configuration in a straight line to the one with
equal gaps and the same mean.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

noncomputable section

open Set Filter Topology
open scoped unitInterval ContinuousMap

namespace TauCeti

variable {ℓ : ℝ} {p q : ℕ} {s : ℤ → ℝ}

/-! ### The mean of a configuration -/

/-- The mean `(s 0 + ⋯ + s (q - 1)) / q` of a sequence. -/
def configurationMean (q : ℕ) (s : ℤ → ℝ) : ℝ := (∑ j ∈ Finset.range q, s j) / q

theorem configurationMean_def (q : ℕ) (s : ℤ → ℝ) :
    configurationMean q s = (∑ j ∈ Finset.range q, s j) / q :=
  (rfl)

theorem continuous_configurationMean : Continuous (configurationMean q) := by
  unfold configurationMean
  fun_prop

/-- Shifting the index by `m` and translating by `n ℓ` adds `(m p + n q) ℓ / q` to the mean of a
configuration of type `(p, q)`. -/
theorem configurationMean_configurationShift (hs : s ∈ quasiPeriodicSequences ℓ p q) (m n : ℤ) :
    configurationMean q (configurationShift ℓ m n s) =
      configurationMean q s + (m * p + n * q : ℤ) * (ℓ / q) := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp [configurationMean_def]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have htrans (s : ℤ → ℝ) : configurationMean q (configurationShift ℓ 0 n s) =
      configurationMean q s + n * ℓ := by
    simp only [configurationMean_def, configurationShift_apply, add_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hstep (s : ℤ → ℝ) (hs : s ∈ quasiPeriodicSequences ℓ p q) :
      configurationMean q (configurationShift ℓ 1 0 s) = configurationMean q s + p * ℓ / q := by
    have h := sum_range_sub_of_mem_quasiPeriodicSequences hs
    rw [Finset.sum_sub_distrib] at h
    simp only [configurationMean_def, configurationShift_apply, Int.cast_zero, zero_mul, add_zero]
    rw [← add_div]
    congr 1
    linarith
  have h := htrans (configurationShift ℓ m 0 s)
  rw [configurationShift_configurationShift, zero_add, add_zero,
    apply_configurationShift_eq_add_zsmul (f := configurationMean q) hstep hs, zsmul_eq_mul] at h
  rw [h]
  push_cast
  field_simp
  ring

/-- For coprime `p` and `q`, a configuration of type `(p, q)` is isolated among its shifts and
translates: one of them whose mean differs from that of `s` by less than `ℓ / q` is `s` itself. -/
theorem configurationShift_eq_self_of_abs_configurationMean_sub_lt (hℓ : 0 < ℓ) (hq : 0 < q)
    (hc : p.Coprime q) (hs : s ∈ quasiPeriodicSequences ℓ p q) {m n : ℤ}
    (h : |configurationMean q (configurationShift ℓ m n s) - configurationMean q s| < ℓ / q) :
    configurationShift ℓ m n s = s := by
  have hℓq : 0 < ℓ / q := div_pos hℓ (by exact_mod_cast hq)
  rw [configurationMean_configurationShift hs, add_sub_cancel_left, abs_mul, abs_of_pos hℓq,
    mul_lt_iff_lt_one_left hℓq] at h
  exact configurationShift_eq_self_of_mul_add_mul_eq_zero hq hc hs
    (Int.abs_lt_one_iff.1 (by exact_mod_cast h))

/-- The configuration with equal gaps and mean `c`. -/
def meanConfiguration (ℓ : ℝ) (p q : ℕ) (c : ℝ) : ℤ → ℝ :=
  equalGapConfiguration ℓ p q (c - configurationMean q (equalGapConfiguration ℓ p q 0))

theorem meanConfiguration_def (c : ℝ) :
    meanConfiguration ℓ p q c =
      equalGapConfiguration ℓ p q (c - configurationMean q (equalGapConfiguration ℓ p q 0)) :=
  (rfl)

/-- For `0 < p < q` the configuration with equal gaps and mean `c` lies in `D_{p,q}`. -/
theorem meanConfiguration_mem_birkhoffConfigurations (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q)
    (c : ℝ) :
    meanConfiguration ℓ p q c ∈ birkhoffConfigurations ℓ p q := by
  rw [meanConfiguration_def]
  exact equalGapConfiguration_mem_birkhoffConfigurations hℓ hp hpq _

/-- For `q ≥ 1` the mean of `meanConfiguration ℓ p q c` is `c`. -/
theorem configurationMean_meanConfiguration (hq : 0 < q) (c : ℝ) :
    configurationMean q (meanConfiguration ℓ p q c) = c := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h (c : ℝ) : configurationMean q (equalGapConfiguration ℓ p q c) =
      c + configurationMean q (equalGapConfiguration ℓ p q 0) := by
    simp only [configurationMean_def, equalGapConfiguration_apply, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_add, add_div]
    rw [mul_div_cancel_left₀ _ hq']
  rw [meanConfiguration, h, sub_add_cancel]

theorem configurationShift_meanConfiguration (hq : 0 < q) (m n : ℤ) (c : ℝ) :
    configurationShift ℓ m n (meanConfiguration ℓ p q c) =
      meanConfiguration ℓ p q (c + (m * p + n * q : ℤ) * (ℓ / q)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  ext j
  simp only [meanConfiguration, configurationShift_apply, equalGapConfiguration_apply]
  push_cast
  field_simp
  ring

theorem continuous_meanConfiguration : Continuous (meanConfiguration ℓ p q) := by
  refine continuous_pi fun j => ?_
  simp only [meanConfiguration, equalGapConfiguration_apply]
  fun_prop

/-! ### The group generated by the shift and the translation -/

/-- The homeomorphism of `D_{p,q}` shifting the index by `m` and translating by `n ℓ`. -/
def configurationShiftHomeomorph (ℓ : ℝ) (p q : ℕ) (m n : ℤ) :
    birkhoffConfigurations ℓ p q ≃ₜ birkhoffConfigurations ℓ p q where
  toFun s := ⟨configurationShift ℓ m n s,
    configurationShift_mem_birkhoffConfigurations m n s.property⟩
  invFun s := ⟨configurationShift ℓ (-m) (-n) s,
    configurationShift_mem_birkhoffConfigurations (-m) (-n) s.property⟩
  left_inv s := Subtype.ext (by simp)
  right_inv s := Subtype.ext (by simp)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    simp only [configurationShift_apply]
    exact ((continuous_apply _).comp continuous_subtypeVal).add_const _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    simp only [configurationShift_apply]
    exact ((continuous_apply _).comp continuous_subtypeVal).add_const _

@[simp]
theorem coe_configurationShiftHomeomorph_apply (m n : ℤ) (s : birkhoffConfigurations ℓ p q) :
    (configurationShiftHomeomorph ℓ p q m n s : ℤ → ℝ) = configurationShift ℓ m n s :=
  (rfl)

@[simp]
theorem configurationShiftHomeomorph_mul (m n m' n' : ℤ) :
    configurationShiftHomeomorph ℓ p q m n * configurationShiftHomeomorph ℓ p q m' n' =
      configurationShiftHomeomorph ℓ p q (m + m') (n + n') :=
  Homeomorph.ext fun s => Subtype.ext (configurationShift_configurationShift m n m' n' s)

@[simp]
theorem configurationShiftHomeomorph_zero_zero : configurationShiftHomeomorph ℓ p q 0 0 = 1 :=
  Homeomorph.ext fun s => Subtype.ext (configurationShift_zero_zero (s : ℤ → ℝ))

theorem configurationShiftHomeomorph_zpow (m n i : ℤ) :
    configurationShiftHomeomorph ℓ p q m n ^ i =
      configurationShiftHomeomorph ℓ p q (i * m) (i * n) := by
  induction i using Int.induction_on with
  | zero => rw [zpow_zero, zero_mul, zero_mul, configurationShiftHomeomorph_zero_zero]
  | succ i ih => rw [zpow_add_one, ih, configurationShiftHomeomorph_mul, add_mul, add_mul,
      one_mul, one_mul]
  | pred i ih =>
    rw [zpow_sub_one, ih, mul_inv_eq_iff_eq_mul, configurationShiftHomeomorph_mul]
    congr 1 <;> ring

/-- The group `Γ = ⟨σ, d⟩` of homeomorphisms of `D_{p,q}` generated by the shift of the index `σ`
and the translation `d` by `ℓ`. -/
def configurationGroup (ℓ : ℝ) (p q : ℕ) :
    Subgroup (birkhoffConfigurations ℓ p q ≃ₜ birkhoffConfigurations ℓ p q) :=
  Subgroup.closure {configurationShiftHomeomorph ℓ p q 1 0, configurationShiftHomeomorph ℓ p q 0 1}

/-- The elements of `Γ` are the shifts by `m` followed by the translations by `n ℓ`. -/
theorem mem_configurationGroup_iff
    {γ : birkhoffConfigurations ℓ p q ≃ₜ birkhoffConfigurations ℓ p q} :
    γ ∈ configurationGroup ℓ p q ↔ ∃ m n : ℤ, γ = configurationShiftHomeomorph ℓ p q m n := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, rfl⟩
      · exact ⟨0, 1, rfl⟩
    | one => exact ⟨0, 0, configurationShiftHomeomorph_zero_zero.symm⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, n, rfl⟩ := hx
      obtain ⟨m', n', rfl⟩ := hy
      exact ⟨_, _, configurationShiftHomeomorph_mul m n m' n'⟩
    | inv x _ hx =>
      obtain ⟨m, n, rfl⟩ := hx
      refine ⟨-m, -n, inv_eq_of_mul_eq_one_right ?_⟩
      rw [configurationShiftHomeomorph_mul, add_neg_cancel, add_neg_cancel,
        configurationShiftHomeomorph_zero_zero]
  · rintro ⟨m, n, rfl⟩
    have h : configurationShiftHomeomorph ℓ p q m n =
        configurationShiftHomeomorph ℓ p q 1 0 ^ m *
          configurationShiftHomeomorph ℓ p q 0 1 ^ n := by
      rw [configurationShiftHomeomorph_zpow, configurationShiftHomeomorph_zpow,
        configurationShiftHomeomorph_mul]
      simp
    rw [h]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) m)
      (zpow_mem (Subgroup.subset_closure (by simp)) n)

/-- An element of `Γ` acts on `D_{p,q}` as the homeomorphism it is. -/
@[simp]
theorem configurationGroup_smul_def (γ : configurationGroup ℓ p q)
    (s : birkhoffConfigurations ℓ p q) :
    γ • s = (γ : birkhoffConfigurations ℓ p q ≃ₜ birkhoffConfigurations ℓ p q) s := by
  rw [Subgroup.smul_def, Homeomorph.smul_def]

/-- **`σ^q = d^p`** in `Γ`. -/
theorem configurationShiftHomeomorph_one_zero_pow :
    configurationShiftHomeomorph ℓ p q 1 0 ^ q = configurationShiftHomeomorph ℓ p q 0 1 ^ p := by
  rw [← zpow_natCast, ← zpow_natCast, configurationShiftHomeomorph_zpow,
    configurationShiftHomeomorph_zpow, mul_one, mul_zero, mul_one, mul_zero]
  exact Homeomorph.ext fun s => Subtype.ext
    (configurationShift_natCast_zero_eq_configurationShift_zero_natCast
      (mem_birkhoffConfigurations.1 s.property).1)

/-- For coprime `p` and `q`, an element of `Γ` is determined by the amount it adds to the mean. -/
theorem configurationShiftHomeomorph_eq_of_mul_add_mul_eq (hq : 0 < q)
    (hc : p.Coprime q) {m n m' n' : ℤ} (h : m * p + n * q = m' * p + n' * q) :
    configurationShiftHomeomorph ℓ p q m n = configurationShiftHomeomorph ℓ p q m' n' := by
  refine Homeomorph.ext fun s => Subtype.ext ?_
  have hs := configurationShift_eq_self_of_mul_add_mul_eq_zero hq hc
    (mem_birkhoffConfigurations.1 s.property).1 (m := m - m') (n := n - n') (by linarith)
  rw [coe_configurationShiftHomeomorph_apply, coe_configurationShiftHomeomorph_apply]
  conv_rhs => rw [← hs, configurationShift_configurationShift, add_sub_cancel, add_sub_cancel]

/-- For coprime `p` and `q`, `Γ` is generated by an element adding `ℓ / q` to the mean. -/
theorem exists_configurationGroup_generator (hq : 0 < q) (hc : p.Coprime q) :
    ∃ g ∈ configurationGroup ℓ p q, (∀ γ ∈ configurationGroup ℓ p q, ∃ i : ℤ, γ = g ^ i) ∧
      ∀ (i : ℤ) (s : birkhoffConfigurations ℓ p q),
        configurationMean q ((g ^ i) s : ℤ → ℝ) = configurationMean q s + i * (ℓ / q) := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
  refine ⟨configurationShiftHomeomorph ℓ p q a b, mem_configurationGroup_iff.2 ⟨a, b, rfl⟩,
    fun γ hγ => ?_, fun i s => ?_⟩
  · obtain ⟨m, n, rfl⟩ := mem_configurationGroup_iff.1 hγ
    refine ⟨m * p + n * q, ?_⟩
    rw [configurationShiftHomeomorph_zpow]
    refine configurationShiftHomeomorph_eq_of_mul_add_mul_eq hq hc ?_
    rw [mul_assoc, mul_assoc, ← mul_add, hab, mul_one]
  · rw [configurationShiftHomeomorph_zpow, coe_configurationShiftHomeomorph_apply,
      configurationMean_configurationShift (mem_birkhoffConfigurations.1 s.property).1,
      mul_assoc, mul_assoc, ← mul_add, hab, mul_one]

/-- The powers of a homeomorphism adding `ℓ / q` to the mean act freely. -/
private theorem eq_of_zpow_apply_eq_zpow_apply (hℓ : ℓ ≠ 0) (hq : 0 < q)
    {g : birkhoffConfigurations ℓ p q ≃ₜ birkhoffConfigurations ℓ p q}
    (hmean : ∀ (i : ℤ) (s : birkhoffConfigurations ℓ p q),
      configurationMean q ((g ^ i) s : ℤ → ℝ) = configurationMean q s + i * (ℓ / q))
    {i j : ℤ} {s : birkhoffConfigurations ℓ p q} (h : (g ^ i) s = (g ^ j) s) : i = j := by
  have hℓq : ℓ / q ≠ 0 := div_ne_zero hℓ (by exact_mod_cast hq.ne')
  have hs := hmean i s
  rw [h, hmean, add_right_inj, mul_left_inj' hℓq, Int.cast_inj] at hs
  exact hs.symm

/-- **`Γ` is infinite cyclic**, for `0 < p < q` coprime. -/
theorem nonempty_configurationGroup_mulEquiv (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) : Nonempty (configurationGroup ℓ p q ≃* Multiplicative ℤ) := by
  have hq := hp.trans hpq
  obtain ⟨g, hg, hgen, hmean⟩ := exists_configurationGroup_generator hq hc
  refine ⟨(MulEquiv.ofBijective (zpowersHom (configurationGroup ℓ p q) ⟨g, hg⟩) ⟨?_, ?_⟩).symm⟩
  · intro i j hij
    have h : g ^ i.toAdd = g ^ j.toAdd := by
      simpa using congrArg Subtype.val hij
    exact Multiplicative.toAdd.injective (eq_of_zpow_apply_eq_zpow_apply hℓ.ne' hq hmean
      (s := ⟨_, equalGapConfiguration_mem_birkhoffConfigurations hℓ hp hpq 0⟩) (by rw [h]))
  · rintro ⟨γ, hγ⟩
    obtain ⟨i, rfl⟩ := hgen γ hγ
    exact ⟨Multiplicative.ofAdd i, Subtype.ext (by simp)⟩

/-- **`Γ` acts freely** on `D_{p,q}`, for coprime `p` and `q`. -/
theorem isCancelSMul_configurationGroup (hℓ : ℓ ≠ 0) (hq : 0 < q) (hc : p.Coprime q) :
    IsCancelSMul (configurationGroup ℓ p q) (birkhoffConfigurations ℓ p q) where
  right_cancel' := by
    rintro ⟨γ, hγ⟩ ⟨γ', hγ'⟩ s h
    obtain ⟨g, -, hgen, hmean⟩ := exists_configurationGroup_generator hq hc
    obtain ⟨i, rfl⟩ := hgen γ hγ
    obtain ⟨j, rfl⟩ := hgen γ' hγ'
    have h' : (g ^ i) s = (g ^ j) s := by simpa only [configurationGroup_smul_def] using h
    exact Subtype.ext (congrArg (g ^ ·) (eq_of_zpow_apply_eq_zpow_apply hℓ hq hmean h'))

/-- **`Γ` acts properly discontinuously** on `D_{p,q}`, for coprime `p` and `q`. -/
theorem properlyDiscontinuousSMul_configurationGroup (hℓ : 0 < ℓ) (hq : 0 < q)
    (hc : p.Coprime q) :
    ProperlyDiscontinuousSMul (configurationGroup ℓ p q) (birkhoffConfigurations ℓ p q) := by
  obtain ⟨g, -, hgen, hmean⟩ := exists_configurationGroup_generator (ℓ := ℓ) hq hc
  have : Fact (0 < ℓ / q) := ⟨div_pos hℓ (by exact_mod_cast hq)⟩
  -- An element `γ = g ^ i γ` of `Γ` adds `i γ` times `ℓ / q` to the mean. So the mean is
  -- equivariant for the action of `ℤ` on `ℝ` by translations by multiples of `ℓ / q`, which is
  -- properly discontinuous.
  choose i hi using fun γ : configurationGroup ℓ p q => hgen γ γ.property
  refine MulActionHom.properlyDiscontinuousSMul (φ := fun γ => Multiplicative.ofAdd (i γ))
    (fun γ γ' h => Subtype.ext ?_)
    ⟨fun s => PeriodLine.ofReal (ℓ / q) (configurationMean q s), fun γ s => ?_⟩
    ((PeriodLine.continuous_ofReal _).comp
      (continuous_configurationMean.comp continuous_subtypeVal))
  · rw [hi γ, hi γ', Multiplicative.ofAdd.injective h]
  · rw [PeriodLine.smul_ofReal, configurationGroup_smul_def, hi γ, hmean, toAdd_ofAdd,
      zsmul_eq_mul]

/-! ### The quotient is homotopy equivalent to a circle -/

/-- The space `D_{p,q}/Γ` of configurations of type `(p, q)` modulo shifts and translations. -/
abbrev ConfigurationQuotient (ℓ : ℝ) (p q : ℕ) : Type :=
  MulAction.orbitRel.Quotient (configurationGroup ℓ p q) (birkhoffConfigurations ℓ p q)

/-- The class of a configuration modulo shifts and translations. -/
def ConfigurationQuotient.mk (s : birkhoffConfigurations ℓ p q) : ConfigurationQuotient ℓ p q :=
  Quotient.mk _ s

theorem ConfigurationQuotient.mk_def (s : birkhoffConfigurations ℓ p q) :
    mk s = Quotient.mk _ s :=
  (rfl)

/-- To prove a statement about every class of configurations, it suffices to prove it for the class
of each configuration. -/
@[elab_as_elim]
theorem ConfigurationQuotient.induction_on {motive : ConfigurationQuotient ℓ p q → Prop}
    (x : ConfigurationQuotient ℓ p q) (mk : ∀ s : birkhoffConfigurations ℓ p q, motive (mk s)) :
    motive x :=
  Quotient.inductionOn x mk

theorem ConfigurationQuotient.mk_eq_mk_iff {s s' : birkhoffConfigurations ℓ p q} :
    mk s = mk s' ↔ ∃ m n : ℤ, (s : ℤ → ℝ) = configurationShift ℓ m n s' := by
  rw [mk_def, mk_def, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨γ, hγ⟩, rfl⟩
    obtain ⟨m, n, rfl⟩ := mem_configurationGroup_iff.1 hγ
    exact ⟨m, n, by
      rw [configurationGroup_smul_def, coe_configurationShiftHomeomorph_apply]⟩
  · rintro ⟨m, n, h⟩
    refine ⟨⟨_, mem_configurationGroup_iff.2 ⟨m, n, rfl⟩⟩, Subtype.ext ?_⟩
    rw [configurationGroup_smul_def, coe_configurationShiftHomeomorph_apply, h]

theorem ConfigurationQuotient.isOpenQuotientMap_mk :
    IsOpenQuotientMap (mk : birkhoffConfigurations ℓ p q → ConfigurationQuotient ℓ p q) :=
  MulAction.isOpenQuotientMap_quotientMk

namespace ConfigurationQuotient

/-- The mean of a class of configurations, in the circle of length `ℓ / q`. -/
def mean : C(ConfigurationQuotient ℓ p q, AddCircle (ℓ / q)) where
  toFun := Quotient.lift (fun s => ((configurationMean q s : ℝ) : AddCircle (ℓ / q)))
    fun s s' h => by
      obtain ⟨m, n, h⟩ := mk_eq_mk_iff.1 (Quotient.sound h)
      rw [h, configurationMean_configurationShift (mem_birkhoffConfigurations.1 s'.property).1,
        AddCircle.coe_add_int_mul_period]
  continuous_toFun := isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    ((AddCircle.continuous_mk' _).comp
      (continuous_configurationMean.comp continuous_subtypeVal))

/-- The mean of the class of a configuration is its mean modulo `ℓ / q`. -/
@[simp]
theorem mean_mk (s : birkhoffConfigurations ℓ p q) :
    mean (mk s) = (configurationMean q s : AddCircle (ℓ / q)) :=
  (rfl)

/-- The configuration with equal gaps and mean `c`, as a point of `D_{p,q}`. -/
private def equalGap (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) (c : ℝ) :
    birkhoffConfigurations ℓ p q :=
  ⟨meanConfiguration ℓ p q c, meanConfiguration_mem_birkhoffConfigurations hℓ hp hpq c⟩

private theorem periodic_mk_equalGap (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) : Function.Periodic (fun c => mk (equalGap hℓ hp hpq c)) (ℓ / q) := by
  intro c
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
  refine mk_eq_mk_iff.2 ⟨a, b, ?_⟩
  rw [equalGap, equalGap, configurationShift_meanConfiguration (hp.trans hpq), hab, Int.cast_one,
    one_mul]

/-- The class of the configurations with equal gaps and a given mean modulo `ℓ / q`. -/
def ofMean (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) :
    C(AddCircle (ℓ / q), ConfigurationQuotient ℓ p q) where
  toFun := (periodic_mk_equalGap hℓ hp hpq hc).lift
  continuous_toFun := QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    ((continuous_congr fun c => ((periodic_mk_equalGap hℓ hp hpq hc).lift_coe c).symm).1
      (isOpenQuotientMap_mk.continuous.comp (continuous_meanConfiguration.subtype_mk _)))

/-- The image of `c` modulo `ℓ / q` is the class of the configuration with equal gaps and
mean `c`. -/
@[simp]
theorem ofMean_coe (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) (c : ℝ) :
    ofMean hℓ hp hpq hc (c : AddCircle (ℓ / q)) =
      mk ⟨meanConfiguration ℓ p q c, meanConfiguration_mem_birkhoffConfigurations hℓ hp hpq c⟩ :=
  (periodic_mk_equalGap hℓ hp hpq hc).lift_coe c

/-- `ofMean` is a section of `mean`: the configurations with equal gaps and mean `c` have mean
`c`. -/
theorem mean_comp_ofMean (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q) :
    mean.comp (ofMean hℓ hp hpq hc) = .id _ := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [ContinuousMap.comp_apply, ofMean_coe, mean_mk,
      configurationMean_meanConfiguration (hp.trans hpq) c, ContinuousMap.id_apply]

/-- The point at time `t` of the segment from a configuration to the one with equal gaps and the
same mean. -/
private def straighten (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) (t : I)
    (s : birkhoffConfigurations ℓ p q) : birkhoffConfigurations ℓ p q :=
  ⟨AffineMap.lineMap (s : ℤ → ℝ) (meanConfiguration ℓ p q (configurationMean q s)) (t : ℝ), by
    rcases t.property.1.eq_or_lt with h | h
    · rw [← h, AffineMap.lineMap_apply_zero]
      exact s.property
    · exact lineMap_mem_birkhoffConfigurations
        (birkhoffConfigurations_subset_closedBirkhoffConfigurations s.property)
        (meanConfiguration_mem_birkhoffConfigurations hℓ hp hpq _) ⟨h, t.property.2⟩⟩

private theorem coe_straighten (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) (t : I)
    (s : birkhoffConfigurations ℓ p q) :
    (straighten hℓ hp hpq t s : ℤ → ℝ) =
      AffineMap.lineMap (s : ℤ → ℝ) (meanConfiguration ℓ p q (configurationMean q s)) (t : ℝ) :=
  (rfl)

private theorem continuous_straighten (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) :
    Continuous fun x : I × birkhoffConfigurations ℓ p q => straighten hℓ hp hpq x.1 x.2 := by
  refine Continuous.subtype_mk ?_ _
  have h₁ : Continuous fun x : I × birkhoffConfigurations ℓ p q => (x.2 : ℤ → ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  exact h₁.lineMap (continuous_meanConfiguration.comp (continuous_configurationMean.comp h₁))
    (continuous_subtypeVal.comp continuous_fst)

private theorem mk_straighten_eq (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) (t : I)
    {s s' : birkhoffConfigurations ℓ p q} (h : mk s = mk s') :
    mk (straighten hℓ hp hpq t s) = mk (straighten hℓ hp hpq t s') := by
  obtain ⟨m, n, h⟩ := mk_eq_mk_iff.1 h
  refine mk_eq_mk_iff.2 ⟨m, n, ?_⟩
  simp only [straighten]
  rw [h, configurationMean_configurationShift (mem_birkhoffConfigurations.1 s'.property).1,
    ← configurationShift_meanConfiguration (hp.trans hpq)]
  ext j
  simp [AffineMap.lineMap_apply]
  ring

private theorem ofMean_comp_mean_homotopic_id (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) :
    ((ofMean hℓ hp hpq hc).comp mean).Homotopic (.id _) := by
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun x => Quotient.lift (fun s => mk (straighten hℓ hp hpq x.1 s))
      (fun s s' h => mk_straighten_eq hℓ hp hpq x.1 (Quotient.sound h)) x.2
    continuous_toFun :=
      (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).isQuotientMap.continuous_iff.2
        (isOpenQuotientMap_mk.continuous.comp (continuous_straighten hℓ hp hpq))
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩
  -- On a class `mk s`, `Quotient.lift` computes to the class of the straightened configuration.
  · induction x using ConfigurationQuotient.induction_on with | mk s => ?_
    refine congrArg mk (Subtype.ext ?_)
    rw [coe_straighten, Set.Icc.coe_zero, AffineMap.lineMap_apply_zero]
  · induction x using ConfigurationQuotient.induction_on with | mk s => ?_
    rw [ContinuousMap.comp_apply, mean_mk, ofMean_coe]
    refine congrArg mk (Subtype.ext ?_)
    rw [coe_straighten, Set.Icc.coe_one, AffineMap.lineMap_apply_one]

/-- **`D_{p,q}/Γ` is homotopy equivalent to a circle**, for `0 < p < q` coprime. -/
theorem nonempty_homotopyEquiv_circle (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q)
    (hc : p.Coprime q) : Nonempty (ConfigurationQuotient ℓ p q ≃ₕ Circle) := by
  have hq := hp.trans hpq
  have hℓq : ℓ / q ≠ 0 := div_ne_zero hℓ.ne' (by exact_mod_cast hq.ne')
  refine ⟨ContinuousMap.HomotopyEquiv.trans ⟨mean, ofMean hℓ hp hpq hc,
    ofMean_comp_mean_homotopic_id hℓ hp hpq hc, ?_⟩
    (AddCircle.homeomorphCircle hℓq).toHomotopyEquiv⟩
  rw [mean_comp_ofMean]

end ConfigurationQuotient

end TauCeti
