/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Derivation.Gauge.Basic
public import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.PowerSeries.DifferentialEquation
import TauCeti.RingTheory.PowerSeries.Jet.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Horizontal reductions of a connection on the formal disc

Let `𝔤` be a Lie algebra over a commutative `ℚ`-algebra `K`, let `𝔫` be a Lie subalgebra that is
finite and projective as a module, and let `𝔭` be a complementary submodule. Let `R` be a
commutative `K`-algebra. We consider the connections `d/dX + a` with `a ∈ R⟦X⟧ ⊗ 𝔤`, and the gauge
transformations by the exponentials of the elements of `R⟦X⟧ ⊗ 𝔫`, which are assumed to be
`ad`-nilpotent.

If `𝔭` is the Lie algebra of a subgroup `P` of a group `G`, and `𝔫` is that of a unipotent subgroup
`N`, then a gauge transformation by an element of `N` with values in `R⟦X⟧` carries the connection
into `d/dX + 𝔭` exactly when it gives a reduction to `P` that is preserved by the connection. A
connection on the formal disc can be trivialized, so such a reduction is determined by its value at
`X = 0`, and every value occurs. The main theorem is the algebraic form of this statement: **for
every `a` and every `x₀ ∈ R ⊗ 𝔫` there is exactly one `x ∈ R⟦X⟧ ⊗ 𝔫` with `x(0) = x₀` such that the
gauge transformation by `exp x` carries `d/dX + a` into `d/dX + 𝔭`**. No group is needed, and `𝔭`
need not be a subalgebra.

For the proof, let `π` be the projection of `𝔤` to `𝔫` along `𝔭`. The condition on `x` is
`∑ₙ (ad x)ⁿ x′ / (n + 1)! = π(exp(ad x) a)`. The operator applied to `x′` is unipotent, so this is
an equation `x′ = Φ(x)`. The construction of `Φ` is natural in the coefficient algebra. Comparison
with the coefficient algebra `R⟦X⟧ / (Xⁿ)` shows that `Φ` respects congruences modulo `Xⁿ`, and the
theorem on formal differential equations applies.

## Main results

* `TauCeti.existsUnique_mem_baseChange_expGauge_mem_of_isCompl`: existence and uniqueness of the
  gauge transformation with a given value at `X = 0`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §8.2.1, for the horizontal reductions of an oper to the opposite Borel subgroup.
-/

public section

open Finset LieAlgebra TensorProduct
open scoped PowerSeries

namespace TauCeti

variable {K 𝔤 : Type*} [CommRing K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  {𝔫 : LieSubalgebra K 𝔤} {𝔭 : Submodule K 𝔤}

/-! ### The series `(exp T - 1) / T` -/

section Series

variable (K) [Algebra ℚ K]

/-- The power series `∑ₙ Tⁿ / (n + 1)! = (exp T - 1) / T`. -/
private noncomputable def expSubOneDiv : K⟦X⟧ :=
  .mk fun n ↦ algebraMap ℚ K ((n + 1).factorial : ℚ)⁻¹

private theorem isUnit_expSubOneDiv : IsUnit (expSubOneDiv K) :=
  PowerSeries.isUnit_iff_constantCoeff.2 <| by
    simp [expSubOneDiv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

variable {K} {L : Type*} [LieRing L] [LieAlgebra K L]

/-- The contribution of the derivation to the exponential gauge transformation. -/
private theorem expGauge_eq_zero_expGauge_sub (D : LieDerivation K L L) {x : L} {N : ℕ}
    (hx : ad K L x ^ N = 0) (A : L) :
    D.expGauge x A = (0 : LieDerivation K L L).expGauge x A -
      PowerSeries.aevalOfPowEqZero (ad K L x) hx (expSubOneDiv K) (D x) := by
  rw [D.expGauge_eq_sum hx, LieDerivation.expGauge_eq_sum _ hx, PowerSeries.aevalOfPowEqZero_apply,
    PowerSeries.aeval_trunc, LinearMap.sum_apply]
  simp only [expSubOneDiv, PowerSeries.coeff_mk, LieDerivation.coe_zero, Pi.zero_apply, sub_zero,
    map_sub, smul_sub, sum_sub_distrib, LinearMap.smul_apply]
  abel

omit [Algebra ℚ K] in
/-- Evaluation of a power series at `ad x` commutes with homomorphisms of Lie algebras. -/
private theorem map_aevalOfPowEqZero_ad {L' : Type*} [LieRing L'] [LieAlgebra K L']
    (g : L →ₗ⁅K⁆ L') {x : L} {N : ℕ} (hx : ad K L x ^ N = 0) (hx' : ad K L' (g x) ^ N = 0)
    (φ : K⟦X⟧) (y : L) :
    g (PowerSeries.aevalOfPowEqZero (ad K L x) hx φ y) =
      PowerSeries.aevalOfPowEqZero (ad K L' (g x)) hx' φ (g y) := by
  rw [PowerSeries.aevalOfPowEqZero_apply, PowerSeries.aevalOfPowEqZero_apply,
    PowerSeries.aeval_trunc, PowerSeries.aeval_trunc]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, LieHom.map_ad_pow]

end Series

/-! ### The inclusion of `C ⊗ 𝔫` and the projection to it -/

section Complement

variable {C C' : Type*} [CommRing C] [Algebra K C] [CommRing C'] [Algebra K C']

variable (𝔫 C) in
/-- The homomorphism from `C ⊗ 𝔫` to `C ⊗ 𝔤`. -/
private noncomputable abbrev inclC : C ⊗[K] 𝔫 →ₗ⁅K⁆ C ⊗[K] 𝔤 :=
  ExtendScalars.map (AlgHom.id K C) 𝔫.incl

variable (C) in
/-- The projection of `C ⊗ 𝔤` to `C ⊗ 𝔫` along `C ⊗ 𝔭`. -/
private noncomputable def projC (h : IsCompl 𝔫.toSubmodule 𝔭) : C ⊗[K] 𝔤 →ₗ[C] C ⊗[K] 𝔫 :=
  (𝔫.toSubmodule.projectionOnto 𝔭 h).baseChange C

/-- `ExtendScalars.map` is the tensor product of the underlying linear maps, by definition. -/
private theorem inclC_apply (z : C ⊗[K] 𝔫) :
    inclC 𝔫 C z = (𝔫.incl : 𝔫 →ₗ[K] 𝔤).baseChange C z :=
  rfl

private theorem inclC_injective (h : IsCompl 𝔫.toSubmodule 𝔭) :
    Function.Injective (inclC 𝔫 C) :=
  -- By `inclC_apply` this map is the extension of the inclusion of the submodule.
  𝔫.toSubmodule.baseChange_subtype_injective_of_isComplemented (A := C) ⟨𝔭, h⟩

private theorem projC_eq_zero_iff (h : IsCompl 𝔫.toSubmodule 𝔭) {x : C ⊗[K] 𝔤} :
    projC C h x = 0 ↔ x ∈ 𝔭.baseChange C := by
  rw [projC, ← LinearMap.mem_ker, LinearMap.ker_baseChange_of_surjective _ _
    (Submodule.projectionOnto_surjective h), Submodule.ker_projectionOnto]

/-- `Submodule.baseChange` is defined as the range of the map extending the inclusion. -/
private theorem mem_baseChange_iff_exists_inclC {x : C ⊗[K] 𝔤} :
    x ∈ 𝔫.toSubmodule.baseChange C ↔ ∃ z, inclC 𝔫 C z = x :=
  Iff.rfl

private theorem isNilpotent_ad_of_inclC (h : IsCompl 𝔫.toSubmodule 𝔭) {z : C ⊗[K] 𝔫}
    (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) : IsNilpotent (ad K _ z) :=
  (inclC 𝔫 C).isNilpotent_ad_of_injective (inclC_injective h) hz

private theorem map_inclC (g : C →ₐ[K] C') (z : C ⊗[K] 𝔫) :
    ExtendScalars.map g LieHom.id (inclC 𝔫 C z) =
      inclC 𝔫 C' (ExtendScalars.map g LieHom.id z) := by
  simp only [inclC_apply, ExtendScalars.map_id_apply, LinearMap.rTensor_baseChange]

private theorem isNilpotent_ad_inclC_map (g : C →ₐ[K] C') {z : C ⊗[K] 𝔫}
    (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) :
    IsNilpotent (ad K _ (inclC 𝔫 C' (ExtendScalars.map g LieHom.id z))) := by
  rw [← map_inclC]
  simpa using ExtendScalars.isNilpotent_ad_smul_map g hz 1

/-! ### The equation of the horizontal reductions -/

variable [Algebra ℚ K]

/-- The equation `∑ₙ (ad z)ⁿ w / (n + 1)! = π(exp(ad z) a)` for `w`, where `π` is the projection to
`C ⊗ 𝔫` along `C ⊗ 𝔭`. The exponential gauge transformation by `z` carries `δ + a` into
`δ + C ⊗ 𝔭` exactly when `w = δ z` is a solution. -/
private def IsSolution (h : IsCompl 𝔫.toSubmodule 𝔭) (a : C ⊗[K] 𝔤) (z w : C ⊗[K] 𝔫) : Prop :=
  ∀ N (hN : ad K _ z ^ N = 0), PowerSeries.aevalOfPowEqZero (ad K _ z) hN (expSubOneDiv K) w =
    projC C h ((0 : LieDerivation K _ _).expGauge (inclC 𝔫 C z) a)

private theorem isSolution_iff (h : IsCompl 𝔫.toSubmodule 𝔭) {a : C ⊗[K] 𝔤} {z w : C ⊗[K] 𝔫}
    {N : ℕ} (hN : ad K _ z ^ N = 0) :
    IsSolution h a z w ↔ PowerSeries.aevalOfPowEqZero (ad K _ z) hN (expSubOneDiv K) w =
      projC C h ((0 : LieDerivation K _ _).expGauge (inclC 𝔫 C z) a) :=
  ⟨fun hw ↦ hw N hN, fun hw N' hN' ↦ by rw [← hw, PowerSeries.aevalOfPowEqZero_congr hN' hN]⟩

private theorem existsUnique_isSolution (h : IsCompl 𝔫.toSubmodule 𝔭) (a : C ⊗[K] 𝔤)
    {z : C ⊗[K] 𝔫} (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) : ∃! w, IsSolution h a z w := by
  obtain ⟨N, hN⟩ := isNilpotent_ad_of_inclC h hz
  simp only [isSolution_iff h hN]
  exact ((Module.End.isUnit_iff _).1
    ((isUnit_expSubOneDiv K).map (PowerSeries.aevalOfPowEqZero _ hN))).existsUnique _

private theorem expGauge_inclC_mem_iff (h : IsCompl 𝔫.toSubmodule 𝔭) (δ : Derivation K C C)
    {a : C ⊗[K] 𝔤} {z : C ⊗[K] 𝔫} (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) :
    (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (inclC 𝔫 C z) a ∈ 𝔭.baseChange C ↔
      IsSolution h a z (Lie.Derivation.ofDerivation 𝔫 δ z) := by
  obtain ⟨M, hM⟩ := isNilpotent_ad_of_inclC h hz
  obtain ⟨N, hN⟩ := hz
  replace hM := pow_eq_zero_of_le (le_max_left M N) hM
  replace hN := pow_eq_zero_of_le (le_max_right M N) hN
  have hproj (w : C ⊗[K] 𝔫) : projC C h (inclC 𝔫 C w) = w :=
    Submodule.baseChange_projectionOnto_baseChange_subtype h w
  rw [isSolution_iff h hM, ← projC_eq_zero_iff h,
    expGauge_eq_zero_expGauge_sub _ hN, map_sub,
    Lie.Derivation.ofDerivation_map (d := δ) _ (by simp),
    ← map_aevalOfPowEqZero_ad _ hM,
    hproj, sub_eq_zero, eq_comm]

/-- The equation is natural in the coefficient algebra. -/
private theorem IsSolution.map {h : IsCompl 𝔫.toSubmodule 𝔭} {a : C ⊗[K] 𝔤} {z w : C ⊗[K] 𝔫}
    (hw : IsSolution h a z w) (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) (g : C →ₐ[K] C') :
    IsSolution h (ExtendScalars.map g LieHom.id a) (ExtendScalars.map g LieHom.id z)
      (ExtendScalars.map g LieHom.id w) := by
  have hz' := isNilpotent_ad_inclC_map g hz
  obtain ⟨N, hN⟩ := isNilpotent_ad_of_inclC h hz
  obtain ⟨N', hN'⟩ := isNilpotent_ad_of_inclC h hz'
  rw [isSolution_iff h (pow_eq_zero_of_le (le_max_right N N') hN'),
    ← map_aevalOfPowEqZero_ad _ (pow_eq_zero_of_le (le_max_left N N') hN), hw, projC, projC,
    ExtendScalars.map_id_apply, LinearMap.rTensor_baseChange, ← ExtendScalars.map_id_apply,
    LieHom.map_expGauge _ (D' := 0) (by simp) hz (by rwa [map_inclC]), map_inclC]

end Complement

/-! ### Coordinates -/

section Coordinates

variable {ι : Type*} (c : ι → Module.Dual K 𝔫) (m : ι → 𝔫) {C C' : Type*} [CommRing C]
  [Algebra K C] [CommRing C'] [Algebra K C']

variable (C) in
/-- The combination of a family of elements of `𝔫` with coefficients in `C`. -/
private noncomputable abbrev combC [Fintype ι] (y : ι → C) : C ⊗[K] 𝔫 :=
  ∑ i, y i ⊗ₜ m i

private theorem rTensor_combC [Fintype ι] (φ : C →ₗ[K] C') (y : ι → C) :
    φ.rTensor 𝔫 (combC m C y) = combC m C' fun i ↦ φ (y i) := by
  simp

variable [Algebra ℚ K] {R : Type*} [CommRing R] [Algebra K R]

/-- The solution `w` of the equation for `z` depends modulo `Xⁿ` only on `z` modulo `Xⁿ`. -/
private theorem IsSolution.X_pow_dvd_tensorComponent_sub [Fintype ι] {h : IsCompl 𝔫.toSubmodule 𝔭}
    {a : R⟦X⟧ ⊗[K] 𝔤} {y y' : ι → R⟦X⟧} {w w' : R⟦X⟧ ⊗[K] 𝔫}
    (hw : IsSolution h a (combC m _ y) w) (hw' : IsSolution h a (combC m _ y') w')
    (hy : IsNilpotent (ad K _ (inclC 𝔫 _ (combC m _ y))))
    (hy' : IsNilpotent (ad K _ (inclC 𝔫 _ (combC m _ y')))) {n : ℕ}
    (hyy' : ∀ i, PowerSeries.X ^ n ∣ y i - y' i) (i : ι) :
    PowerSeries.X ^ n ∣ LinearMap.tensorComponent (c i) w - LinearMap.tensorComponent (c i) w' := by
  let π := Ideal.Quotient.mkₐ K (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n})
  have hπ (u v : R⟦X⟧) : π u = π v ↔ PowerSeries.X ^ n ∣ u - v := by
    simp only [π, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_span_singleton_eq_iff_dvd]
  have hmap : ExtendScalars.map π LieHom.id (combC m _ y) =
      ExtendScalars.map π LieHom.id (combC m _ y') := by
    simp only [ExtendScalars.map_id_apply, rTensor_combC, AlgHom.toLinearMap_apply,
      fun i ↦ (hπ _ _).2 (hyy' i)]
  have hww' : ExtendScalars.map π LieHom.id w = ExtendScalars.map π LieHom.id w' :=
    (existsUnique_isSolution h _ (isNilpotent_ad_inclC_map π hy)).unique (hw.map hy π)
      (hmap ▸ hw'.map hy' π)
  rw [ExtendScalars.map_id_apply, ExtendScalars.map_id_apply] at hww'
  simpa only [LinearMap.tensorComponent_rTensor, AlgHom.toLinearMap_apply, hπ] using
    congrArg (LinearMap.tensorComponent (c i)) hww'

end Coordinates

/-- **Horizontal reductions of a connection on the formal disc.** Let `𝔫` be a Lie subalgebra of
`𝔤`, finite and projective as a module, let `𝔭` be a complementary submodule, and suppose that the
elements of `R⟦X⟧ ⊗ 𝔫` are `ad`-nilpotent. Then for every connection `d/dX + a` and every
`x₀ ∈ R ⊗ 𝔫` there is exactly one `x ∈ R⟦X⟧ ⊗ 𝔫` with `x(0) = x₀` such that the gauge
transformation by `exp x` carries `d/dX + a` into `d/dX + R⟦X⟧ ⊗ 𝔭`. -/
theorem existsUnique_mem_baseChange_expGauge_mem_of_isCompl [Algebra ℚ K] [Module.Finite K 𝔫]
    [Module.Projective K 𝔫] (h : IsCompl 𝔫.toSubmodule 𝔭) {R : Type*} [CommRing R] [Algebra K R]
    (hnil : ∀ x ∈ 𝔫.toSubmodule.baseChange R⟦X⟧, IsNilpotent (ad K (R⟦X⟧ ⊗[K] 𝔤) x))
    (a : R⟦X⟧ ⊗[K] 𝔤) {x₀ : R ⊗[K] 𝔤} (hx₀ : x₀ ∈ 𝔫.toSubmodule.baseChange R) :
    ∃! x, x ∈ 𝔫.toSubmodule.baseChange R⟦X⟧ ∧
      ExtendScalars.map (PowerSeries.constantCoeffAlgHom K) LieHom.id x = x₀ ∧
      (Lie.Derivation.ofDerivation 𝔤 (PowerSeries.derivative.restrictScalars K)).expGauge x a ∈
        𝔭.baseChange R⟦X⟧ := by
  let := Algebra.compHom R (algebraMap ℚ K)
  let δ : Derivation K R⟦X⟧ R⟦X⟧ := PowerSeries.derivative.restrictScalars K
  let ε : R⟦X⟧ →ₐ[K] R := PowerSeries.constantCoeffAlgHom K
  have hε (f : R⟦X⟧) : ε.toLinearMap f = PowerSeries.constantCoeff f :=
    PowerSeries.constantCoeffAlgHom_apply f
  have hδ (f : R⟦X⟧) : δ.toLinearMap f = PowerSeries.derivative f := by
    rw [Derivation.coeFn_coe, Derivation.restrictScalars_apply]
  obtain ⟨z₀, rfl⟩ := mem_baseChange_iff_exists_inclC.1 hx₀
  have hnil (z : R⟦X⟧ ⊗[K] 𝔫) := hnil _ (mem_baseChange_iff_exists_inclC.2 ⟨z, rfl⟩)
  -- The conditions on `x = inclC z` are the equation `δ z = Φ z` and an initial value.
  choose Φ hΦ hΦu using fun z ↦ existsUnique_isSolution h a (hnil z)
  have hiff (z : R⟦X⟧ ⊗[K] 𝔫) : (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (inclC 𝔫 _ z) a ∈
      𝔭.baseChange R⟦X⟧ ↔ δ.toLinearMap.rTensor 𝔫 z = Φ z := by
    rw [expGauge_inclC_mem_iff h _ (hnil z), Lie.Derivation.ofDerivation_apply]
    exact ⟨hΦu z _, fun hz ↦ hz ▸ hΦ z⟩
  have h₀ (z : R⟦X⟧ ⊗[K] 𝔫) : ExtendScalars.map ε LieHom.id (inclC 𝔫 _ z) = inclC 𝔫 _ z₀ ↔
      ε.toLinearMap.rTensor 𝔫 z = z₀ := by
    rw [map_inclC, (inclC_injective h).eq_iff, ExtendScalars.map_id_apply]
  -- Solve the equation in the coordinates of a dual basis.
  obtain ⟨n, m, c, hcm⟩ := exists_sum_dual_smul_eq (R := K) (M := 𝔫)
  obtain ⟨y, ⟨hy₀, hy⟩, huniq⟩ := PowerSeries.existsUnique_forall_derivative_eq_of_X_pow_dvd
    (fun y i ↦ LinearMap.tensorComponent (c i) (Φ (combC m _ y)))
    (fun i ↦ LinearMap.tensorComponent (c i) z₀) fun _ _ hyy' ↦
      (hΦ _).X_pow_dvd_tensorComponent_sub c m (hΦ _) (hnil _) (hnil _) hyy'
  refine ⟨inclC 𝔫 _ (combC m _ y), ⟨mem_baseChange_iff_exists_inclC.2 ⟨_, rfl⟩, (h₀ _).2 ?_,
    (hiff _).2 ?_⟩, ?_⟩
  · simp only [rTensor_combC, hε, hy₀]
    exact LinearMap.sum_tensorComponent_tmul m c hcm z₀
  · simp only [rTensor_combC, hδ, hy]
    exact LinearMap.sum_tensorComponent_tmul m c hcm _
  · rintro x ⟨hx, hx₀, hxa⟩
    obtain ⟨z, rfl⟩ := mem_baseChange_iff_exists_inclC.1 hx
    have hz : combC m _ (fun i ↦ LinearMap.tensorComponent (c i) z) = z :=
      LinearMap.sum_tensorComponent_tmul m c hcm z
    rw [← huniq (fun i ↦ LinearMap.tensorComponent (c i) z) ⟨fun i ↦ ?_, fun i ↦ ?_⟩, hz]
    · rw [← (h₀ z).1 hx₀, LinearMap.tensorComponent_rTensor, hε]
    · rw [hz, ← (hiff z).1 hxa, LinearMap.tensorComponent_rTensor, hδ]

end TauCeti
