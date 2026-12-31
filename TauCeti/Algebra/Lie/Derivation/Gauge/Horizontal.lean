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
import TauCeti.LinearAlgebra.Projection.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.PowerSeries.DifferentialSystem.Module
import TauCeti.RingTheory.PowerSeries.Exp.Basic
import TauCeti.RingTheory.PowerSeries.Jet.Basic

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
theorem on formal differential equations with values in a module applies.

## Main results

* `IsCompl.existsUnique_mem_baseChange_expGauge_mem`: existence and uniqueness of the gauge
  transformation with a given value at `X = 0`.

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

/-- The linear map underlying `𝔫.incl` is by definition the inclusion of the submodule. -/
private theorem inclC_eq_baseChange_subtype (z : C ⊗[K] 𝔫) :
    inclC 𝔫 C z = 𝔫.toSubmodule.subtype.baseChange C z :=
  LieHom.extendScalars_map_algHomId_eq_baseChange C 𝔫.incl z

private theorem inclC_injective (h : IsCompl 𝔫.toSubmodule 𝔭) :
    Function.Injective (inclC 𝔫 C) := by
  rw [funext inclC_eq_baseChange_subtype]
  exact 𝔫.toSubmodule.baseChange_subtype_injective_of_isComplemented ⟨𝔭, h⟩

private theorem mem_baseChange_iff_exists_inclC {x : C ⊗[K] 𝔤} :
    x ∈ 𝔫.toSubmodule.baseChange C ↔ ∃ z, inclC 𝔫 C z = x := by
  rw [Submodule.baseChange, LinearMap.mem_range]
  exact exists_congr fun z ↦ by rw [inclC_eq_baseChange_subtype]

private theorem isNilpotent_ad_of_inclC (h : IsCompl 𝔫.toSubmodule 𝔭) {z : C ⊗[K] 𝔫}
    (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) : IsNilpotent (ad K _ z) :=
  (inclC 𝔫 C).isNilpotent_ad_of_injective (inclC_injective h) hz

private theorem map_inclC (g : C →ₐ[K] C') (z : C ⊗[K] 𝔫) :
    ExtendScalars.map g LieHom.id (inclC 𝔫 C z) =
      inclC 𝔫 C' (ExtendScalars.map g LieHom.id z) := by
  simp only [LieHom.extendScalars_map_algHomId_eq_baseChange,
    ExtendScalars.map_lieHomId_eq_rTensor, LinearMap.rTensor_baseChange]

private theorem map_projC (h : IsCompl 𝔫.toSubmodule 𝔭) (g : C →ₐ[K] C') (x : C ⊗[K] 𝔤) :
    ExtendScalars.map g LieHom.id (projC C h x) =
      projC C' h (ExtendScalars.map g LieHom.id x) := by
  simp only [projC, ExtendScalars.map_lieHomId_eq_rTensor, LinearMap.rTensor_baseChange]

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
  ∀ N (hN : ad K _ z ^ N = 0),
    PowerSeries.aevalOfPowEqZero (ad K _ z) hN (PowerSeries.expSubOneDivX K) w =
      projC C h ((0 : LieDerivation K _ _).expGauge (inclC 𝔫 C z) a)

private theorem isSolution_iff (h : IsCompl 𝔫.toSubmodule 𝔭) {a : C ⊗[K] 𝔤} {z w : C ⊗[K] 𝔫}
    {N : ℕ} (hN : ad K _ z ^ N = 0) :
    IsSolution h a z w ↔
      PowerSeries.aevalOfPowEqZero (ad K _ z) hN (PowerSeries.expSubOneDivX K) w =
        projC C h ((0 : LieDerivation K _ _).expGauge (inclC 𝔫 C z) a) :=
  ⟨fun hw ↦ hw N hN, fun hw N' hN' ↦ by rw [← hw, PowerSeries.aevalOfPowEqZero_congr hN' hN]⟩

private theorem existsUnique_isSolution (h : IsCompl 𝔫.toSubmodule 𝔭) (a : C ⊗[K] 𝔤)
    {z : C ⊗[K] 𝔫} (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) : ∃! w, IsSolution h a z w := by
  obtain ⟨N, hN⟩ := isNilpotent_ad_of_inclC h hz
  simp only [isSolution_iff h hN]
  exact ((Module.End.isUnit_iff _).1
    (PowerSeries.isUnit_expSubOneDivX.map (PowerSeries.aevalOfPowEqZero _ hN))).existsUnique _

private theorem expGauge_inclC_mem_iff (h : IsCompl 𝔫.toSubmodule 𝔭) (δ : Derivation K C C)
    {a : C ⊗[K] 𝔤} {z : C ⊗[K] 𝔫} (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) :
    (Lie.Derivation.ofDerivation 𝔤 δ).expGauge (inclC 𝔫 C z) a ∈ 𝔭.baseChange C ↔
      IsSolution h a z (Lie.Derivation.ofDerivation 𝔫 δ z) := by
  obtain ⟨M, hM⟩ := isNilpotent_ad_of_inclC h hz
  obtain ⟨N, hN⟩ := hz
  have hproj (w : C ⊗[K] 𝔫) : projC C h (inclC 𝔫 C w) = w := by
    rw [inclC_eq_baseChange_subtype, projC, Submodule.baseChange_projectionOnto_baseChange_subtype]
  rw [isSolution_iff h hM, ← Submodule.baseChange_projectionOnto_eq_zero_iff h, ← projC,
    LieDerivation.expGauge_eq_zero_expGauge_sub _ hN, map_sub,
    Lie.Derivation.ofDerivation_map (d := δ) _ (by simp),
    ← LieHom.map_aevalOfPowEqZero_ad _ hM, hproj, sub_eq_zero, eq_comm]

/-- The equation is natural in the coefficient algebra. -/
private theorem IsSolution.map {h : IsCompl 𝔫.toSubmodule 𝔭} {a : C ⊗[K] 𝔤} {z w : C ⊗[K] 𝔫}
    (hw : IsSolution h a z w) (hz : IsNilpotent (ad K _ (inclC 𝔫 C z))) (g : C →ₐ[K] C') :
    IsSolution h (ExtendScalars.map g LieHom.id a) (ExtendScalars.map g LieHom.id z)
      (ExtendScalars.map g LieHom.id w) := by
  have hz' := isNilpotent_ad_inclC_map g hz
  obtain ⟨N, hN⟩ := isNilpotent_ad_of_inclC h hz
  obtain ⟨N', hN'⟩ := isNilpotent_ad_of_inclC h hz'
  rw [isSolution_iff h hN', ← LieHom.map_aevalOfPowEqZero_ad _ hN, hw, map_projC,
    LieHom.map_expGauge _ (D' := 0) (by simp) hz (by rwa [map_inclC]), map_inclC]

end Complement

/-! ### Congruences modulo powers of the variable -/

/-- The solution `w` of the equation for `z` depends modulo `Xⁿ` only on `z` modulo `Xⁿ`. -/
private theorem IsSolution.exists_sub_eq_X_pow_smul [Algebra ℚ K] {R : Type*} [CommRing R]
    [Algebra K R] {h : IsCompl 𝔫.toSubmodule 𝔭} {a : R⟦X⟧ ⊗[K] 𝔤} {n : ℕ}
    {z u w w' : R⟦X⟧ ⊗[K] 𝔫} (hw : IsSolution h a z w)
    (hw' : IsSolution h a (z + (PowerSeries.X ^ n : R⟦X⟧) • u) w')
    (hz : IsNilpotent (ad K _ (inclC 𝔫 _ z)))
    (hz' : IsNilpotent (ad K _ (inclC 𝔫 _ (z + (PowerSeries.X ^ n : R⟦X⟧) • u)))) :
    ∃ v, w' - w = (PowerSeries.X ^ n : R⟦X⟧) • v := by
  let π := Ideal.Quotient.mkₐ K (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n})
  -- The kernel of the reduction modulo `Xⁿ` consists of the multiples of `Xⁿ`.
  have hex : Function.Exact (Algebra.lsmul K K R⟦X⟧ (PowerSeries.X ^ n : R⟦X⟧)) π.toLinearMap :=
    fun f ↦ by
      simp only [π, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', Algebra.lsmul_coe, smul_eq_mul,
        mul_comm, Set.mem_range]
  have hker (t : R⟦X⟧ ⊗[K] 𝔫) : ExtendScalars.map π LieHom.id t = 0 ↔
      ∃ v, (PowerSeries.X ^ n : R⟦X⟧) • v = t := by
    simp only [ExtendScalars.map_lieHomId_eq_rTensor, AlgebraTensorModule.smul_eq_lsmul_rTensor]
    exact rTensor_exact 𝔫 hex Ideal.Quotient.mk_surjective t
  have hmap : ExtendScalars.map π LieHom.id (z + (PowerSeries.X ^ n : R⟦X⟧) • u) =
      ExtendScalars.map π LieHom.id z := by
    rw [map_add, (hker _).2 ⟨u, rfl⟩, add_zero]
  obtain ⟨v, hv⟩ := (hker (w' - w)).1 <| by
    rw [map_sub, sub_eq_zero]
    exact (existsUnique_isSolution h _ (isNilpotent_ad_inclC_map π hz)).unique
      (hmap ▸ hw'.map hz' π) (hw.map hz π)
  exact ⟨v, hv.symm⟩

/-- **Horizontal reductions of a connection on the formal disc.** Let `𝔫` be a Lie subalgebra of
`𝔤`, finite and projective as a module, let `𝔭` be a complementary submodule, and suppose that the
elements of `R⟦X⟧ ⊗ 𝔫` are `ad`-nilpotent. Then for every connection `d/dX + a` and every
`x₀ ∈ R ⊗ 𝔫` there is exactly one `x ∈ R⟦X⟧ ⊗ 𝔫` with `x(0) = x₀` such that the gauge
transformation by `exp x` carries `d/dX + a` into `d/dX + R⟦X⟧ ⊗ 𝔭`. -/
theorem _root_.IsCompl.existsUnique_mem_baseChange_expGauge_mem [Algebra ℚ K] [Module.Finite K 𝔫]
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
    rw [map_inclC, (inclC_injective h).eq_iff, ExtendScalars.map_lieHomId_eq_rTensor]
  obtain ⟨z, ⟨hz₀, hz⟩, huniq⟩ := PowerSeries.existsUnique_rTensor_derivative_eq (Φ := Φ) z₀
    fun _ _ _ _ _ ↦ (hΦ _).exists_sub_eq_X_pow_smul (hΦ _) (hnil _) (hnil _)
  refine ⟨inclC 𝔫 _ z,
    ⟨mem_baseChange_iff_exists_inclC.2 ⟨z, rfl⟩, (h₀ z).2 hz₀, (hiff z).2 hz⟩, ?_⟩
  rintro x ⟨hx, hx₀, hxa⟩
  obtain ⟨w, rfl⟩ := mem_baseChange_iff_exists_inclC.1 hx
  rw [huniq w ⟨(h₀ w).1 hx₀, (hiff w).1 hxa⟩]

end TauCeti
