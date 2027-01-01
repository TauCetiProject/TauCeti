/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Subalgebra.WeylDiscriminant
public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Integral.LocalHomeomorph
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.WeylIntegration.Local
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The Weyl integration formula over a nonarchimedean local field

Let `A` be a finite-dimensional algebra over a nonarchimedean local field `K`, with the module
topology. Let `E` be a commutative subalgebra, `T` the group of the units of `E`, and
`D(t) = det (1 - Ad(t)⁻¹ | A ⧸ E)` the Weyl discriminant of `t ∈ T`. For Haar measures on `Aˣ` and
`T` and a measurable function `f ≥ 0` on `Aˣ`, this file proves

`∫_T |D(t)| ∫_{T ∖ Aˣ} f(x⁻¹ t x) dx dt = #(N(T) ⧸ T) ∫_R f(y) dy`,

where `R` is the set of the conjugates of the `t ∈ T` with `D(t) ≠ 0`. This is the contribution of
one torus to the Weyl integration formula. For `A = M₂(K)` and `E` a quadratic field extension of
`K`, or `E` the diagonal matrices, it is the formula for an elliptic or for the split torus of
`GL₂(K)`, and for `A` a quaternion division algebra it is the formula for a torus of `Aˣ`. The same
statement covers both, so orbital integrals on `GL₂(K)` and on `Aˣ` can be compared.

There is no hypothesis on `E` beyond commutativity: if `D` vanishes identically, both sides are
zero. Nor does `Aˣ` have to be unimodular, or `K` to have characteristic zero.

For the proof, let `P : A → E` be a projection that is linear over `E`. By
`Subalgebra.exists_isLocalHomeomorph_conj_prod`, the map `(x, t) ↦ (x⁻¹ t x, P (x g))` is a local
homeomorphism with Jacobian `|D(t)|` where `P (x g)` is a unit. The group `Aˣ` is a countable
disjoint union of sets on each of which this holds for some `g`, and which are invariant under `T`.
On each of them the quotient by `T` is expressed by an orbit cutoff, and the formula follows by
integration along the fibres of the map, which are described by the cosets of `T` in `N(T)`.

## Main definitions

* `Subalgebra.regularConjugates`: the set `R`.

## Main results

* `Subalgebra.isOpen_regularConjugates`: the set `R` is open.
* `Subalgebra.isOpen_units_subgroupOf_normalizer`: if `D` does not vanish identically, `T` is open
  in its normalizer.
* `Subalgebra.lintegral_weylDiscriminant_mul_lintegral_orbitalMeasure`: the Weyl integration
  formula.

## References

* R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, §7,
  for the formula on the Lie algebra.
-/

public section

open MeasureTheory Measure Set Topology TauCeti
open scoped ENNReal NNReal

namespace Subalgebra

section Algebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The **regular set** of the torus `T` of the units of `E`: the elements of `Aˣ` that are
conjugate to an element of `T` with nonzero Weyl discriminant. -/
def regularConjugates (E : Subalgebra K A) : Set Aˣ :=
  {y | ∃ t : E.toSubmonoid.units, E.weylDiscriminant t ≠ 0 ∧ IsConj (t : Aˣ) y}

/-- An element is regular for `T` if it is `x⁻¹ t x` for some `x` and some `t ∈ T` with nonzero
discriminant. -/
theorem mem_regularConjugates {E : Subalgebra K A} {y : Aˣ} :
    y ∈ E.regularConjugates ↔
      ∃ t : E.toSubmonoid.units, E.weylDiscriminant t ≠ 0 ∧ ∃ x : Aˣ, x⁻¹ * t * x = y := by
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ isConj_iff.trans ?_
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x⁻¹, by rw [inv_inv, hx]⟩, fun ⟨x, hx⟩ ↦ ⟨x⁻¹, by rw [inv_inv, hx]⟩⟩

/-- The units of a commutative subalgebra form a commutative group. -/
instance isMulCommutative_units (E : Subalgebra K A) [IsMulCommutative E] :
    IsMulCommutative E.toSubmonoid.units :=
  .of_setLike_mul_comm fun _ ha _ hb ↦ Units.ext (setLike_mul_comm (s := E) ha.1 hb.1)

/-- If `E` is commutative, `T` is contained in the centralizer of each of its elements. -/
theorem units_le_centralizer (E : Subalgebra K A) [IsMulCommutative E]
    (t : E.toSubmonoid.units) : E.toSubmonoid.units ≤ Subgroup.centralizer {(t : Aˣ)} :=
  fun _ hx ↦ Subgroup.mem_centralizer_singleton_iff.2 (setLike_mul_comm hx t.property)

end Algebra

variable {K A : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Ring A] [Algebra K A] [FiniteDimensional K A]
  [TopologicalSpace A] [IsModuleTopology K A]
  {E : Subalgebra K A} [IsMulCommutative E]

omit [IsMulCommutative E] in
private theorem isOpen_setOf_isUnit : IsOpen {e : E | IsUnit e} := by
  have : IsModuleTopology K E := inferInstanceAs (IsModuleTopology K E.toSubmodule)
  exact (IsModuleTopology.isOpenUnits K E).isOpenEmbedding_unitsVal.isOpen_range

/-- If the Weyl discriminant does not vanish identically, the torus `T` is open in its normalizer.
-/
theorem isOpen_units_subgroupOf_normalizer {t : E.toSubmonoid.units}
    (ht : E.weylDiscriminant t ≠ 0) :
    IsOpen (E.toSubmonoid.units.subgroupOf
      (Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ)) :
        Set (Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ))) := by
  obtain ⟨P, hP, hPl, hPr⟩ := E.exists_bimodule_projection ht
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing K A
  have : IsModuleTopology K E := inferInstanceAs (IsModuleTopology K E.toSubmodule)
  have : ContinuousAdd E := IsModuleTopology.toContinuousAdd K E
  have : ContinuousSMul K E := IsModuleTopology.toContinuousSMul K E
  have hPc : Continuous P := IsModuleTopology.continuous_of_linearMap P
  -- An element `n` of the normalizer lies in `T` if `P n` is a unit.
  let N := Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ)
  have hsub : {n : N | IsUnit (P (n : Aˣ).val)} ⊆ E.toSubmonoid.units.subgroupOf N := by
    intro n hn
    let t' : E.toSubmonoid.units := ⟨n * t * (n : Aˣ)⁻¹,
      (Subgroup.mem_normalizer_iff.1 n.property t).1 t.property⟩
    have hnt : (n : Aˣ).val * (t : Aˣ).val = (t' : Aˣ).val * (n : Aˣ).val := by
      rw [← Units.val_mul, ← Units.val_mul]
      simp [t']
    have h1 := hPr (n : Aˣ) ⟨(t : Aˣ), E.val_mem_of_units t⟩
    have h2 := hPl ⟨(t' : Aˣ), E.val_mem_of_units t'⟩ (n : Aˣ)
    have h3 : (⟨(t : Aˣ), E.val_mem_of_units t⟩ : E) = ⟨(t' : Aˣ), E.val_mem_of_units t'⟩ := by
      refine hn.mul_left_cancel ((h1.symm.trans ((congrArg P hnt).trans h2)).trans ?_)
      exact Subtype.ext (setLike_mul_comm (s := E) (Subtype.property _) (Subtype.property _))
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_units_iff_val_mem]
    refine E.mem_of_commute_of_weylDiscriminant_ne_zero ht ?_
    exact (congrArg (fun e : E ↦ (e : A) * (n : Aˣ).val) h3).trans hnt.symm
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset ?_ hsub)
  refine (isOpen_setOf_isUnit.preimage (hPc.comp
    (Units.continuous_val.comp continuous_subtypeVal))).mem_nhds ?_
  simpa using (hP 1).symm ▸ isUnit_one

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] [IsMulCommutative E] in
/-- The torus `T` is closed in `Aˣ`. -/
theorem isClosed_units [IsTopologicalRing K] [T2Space K] :
    IsClosed (E.toSubmonoid.units : Set Aˣ) := by
  have : T2Space A := ModuleTopology.t2Space (Module.finBasis K A)
  have : ContinuousAdd A := IsModuleTopology.toContinuousAdd K A
  have : ContinuousSMul K A := IsModuleTopology.toContinuousSMul K A
  obtain ⟨S, hS⟩ := E.toSubmodule.exists_isCompl
  have h : (E.toSubmonoid.units : Set Aˣ) =
      {x : Aˣ | E.toSubmodule.projection S hS (x : A) = (x : A)} := by
    ext x
    rw [SetLike.mem_coe, E.mem_units_iff_val_mem, mem_ofPred_eq]
    exact (Submodule.projection_eq_self_iff hS _).symm
  rw [h]
  exact isClosed_eq ((IsModuleTopology.continuous_of_linearMap _).comp Units.continuous_val)
    Units.continuous_val

section Fibre

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {E : Subalgebra K A}

private theorem coe_projection_smul_mul {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) (s : E.toSubmonoid.units) (x : Aˣ) (g : A) :
    P ((s • x : Aˣ) * g) = (⟨(s : Aˣ), E.val_mem_of_units s⟩ : E) * P (x * g) := by
  rw [Subgroup.smul_def, smul_eq_mul, Units.val_mul, mul_assoc, ← hPl]

/-- A coset `c` of `T` in `N(T)` is determined by the orbit of `c⁻¹ x` under `T`. -/
private theorem eq_of_smul_out_inv_mul_eq {c c' : E.WeylGroup} {s s' : E.toSubmonoid.units}
    {x : Aˣ} (h : s • ((c.out : Aˣ)⁻¹ * x) = s' • ((c'.out : Aˣ)⁻¹ * x)) : c = c' := by
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  convert (s⁻¹ * s').property using 1
  simp only [Subgroup.smul_def, smul_eq_mul, ← mul_assoc] at h
  have h2 := mul_right_cancel h
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [← mul_inv_eq_iff_eq_mul.2 h2.symm]
  group

variable [FiniteDimensional K A] [IsMulCommutative E]

/-- If `x` and `x₁` conjugate elements of `T` to the same element, and one of them is regular, then
the orbit of `x` under `T` is that of `c⁻¹ x₁` for a coset `c` of `T` in `N(T)`. -/
private theorem exists_out_inv_mul_eq_smul {t t₁ : E.toSubmonoid.units}
    (ht₁ : E.weylDiscriminant t₁ ≠ 0) {x x₁ : Aˣ} (h : x⁻¹ * t * x = x₁⁻¹ * t₁ * x₁) :
    ∃ (c : E.WeylGroup) (s : E.toSubmonoid.units), (c.out : Aˣ)⁻¹ * x₁ = s • x := by
  have hn : x * x₁⁻¹ ∈ Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ) := by
    refine E.mem_normalizer_units_of_weylDiscriminant_ne_zero (t' := t) ht₁ ?_
    calc x * x₁⁻¹ * t₁ * (x * x₁⁻¹)⁻¹ = x * (x₁⁻¹ * t₁ * x₁) * x⁻¹ := by group
      _ = x * (x⁻¹ * t * x) * x⁻¹ := by rw [h]
      _ = _ := by group
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (E.toSubmonoid.units.subgroupOf
    (Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ))) (⟨x * x₁⁻¹, hn⟩⁻¹)
  refine ⟨QuotientGroup.mk (⟨x * x₁⁻¹, hn⟩⁻¹), ⟨s, s.property⟩⁻¹, ?_⟩
  simp only [hs, Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- The sum of a function of `x` over the fibre of `Θ(x, t) = (x⁻¹ t x, P (x g))` is a sum over the
Weyl group. The point of the fibre over `(x₁⁻¹ t₁ x₁, p)` that belongs to a coset `c` is the one in
the orbit of `c⁻¹ x₁` under `T` at which `P (x g) = p`. -/
private theorem tsum_fiber_eq {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) {g : A}
    {Θ : {p : Aˣ × E.toSubmonoid.units | IsUnit (P (p.1 * g)) ∧ E.weylDiscriminant p.2 ≠ 0} →
      Aˣ × E.toSubmonoid.units}
    (hΘ : ∀ p, (Θ p).1 = p.val.1⁻¹ * p.val.2 * p.val.1 ∧ ((Θ p).2 : Aˣ).val = P (p.val.1 * g))
    {C : Set Aˣ} (hC : ∀ (s : E.toSubmonoid.units) (x : Aˣ), s • x ∈ C ↔ x ∈ C)
    {u : Aˣ → E.toSubmonoid.units} (hu : ∀ x ∈ C, (u x : Aˣ).val = P (x * g)) (β : Aˣ → ℝ≥0∞)
    {t₁ : E.toSubmonoid.units} (ht₁ : E.weylDiscriminant t₁ ≠ 0) (x₁ : Aˣ)
    (p : E.toSubmonoid.units) :
    ∑' z : Θ ⁻¹' {(x₁⁻¹ * t₁ * x₁, p)}, C.indicator β z.val.val.1 =
      ∑' c : E.WeylGroup,
        C.indicator (fun x ↦ β ((p * (u x)⁻¹) • x)) ((c.out : Aˣ)⁻¹ * x₁) := by
  set N := Subgroup.normalizer (E.toSubmonoid.units : Set Aˣ)
  let m (c : E.WeylGroup) : Aˣ := (c.out : Aˣ)⁻¹ * x₁
  let τ (c : E.WeylGroup) : E.toSubmonoid.units := p * (u (m c))⁻¹
  have hmem (c : E.WeylGroup) : (τ c : Aˣ) * (c.out : Aˣ)⁻¹ ∈ N :=
    N.mul_mem (Subgroup.le_normalizer (τ c).property) (N.inv_mem c.out.property)
  let t (c : E.WeylGroup) : E.toSubmonoid.units :=
    ⟨((τ c : Aˣ) * (c.out : Aˣ)⁻¹) * t₁ * ((τ c : Aˣ) * (c.out : Aˣ)⁻¹)⁻¹,
      (Subgroup.mem_normalizer_iff.1 (hmem c) t₁).1 t₁.property⟩
  have hP (s : E.toSubmonoid.units) (x : Aˣ) :
      (P ((s • x : Aˣ) * g) : A) = (s : Aˣ).val * P (x * g) :=
    congrArg Subtype.val (coe_projection_smul_mul hPl s x g)
  have hmu (c) (hc : m c ∈ C) : (P ((τ c • m c : Aˣ) * g) : A) = (p : Aˣ) := by
    rw [hP, ← hu _ hc, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_right]
  -- A point `(x, t)` of the fibre is determined by `x`.
  have hext {z z' : Θ ⁻¹' {(x₁⁻¹ * t₁ * x₁, p)}} (h : z.val.val.1 = z'.val.val.1) : z = z' := by
    have h1 := (hΘ z.val).1.symm.trans
      ((congrArg Prod.fst (z.property.trans z'.property.symm)).trans (hΘ z'.val).1)
    rw [h] at h1
    exact Subtype.ext (Subtype.ext (Prod.ext h (Subtype.ext
      (mul_left_cancel (mul_right_cancel h1)))))
  let j (c : m ⁻¹' C) : Θ ⁻¹' {(x₁⁻¹ * t₁ * x₁, p)} :=
    ⟨⟨(τ c • m c, t c), by
      refine ⟨?_, E.weylDiscriminant_conj_ne_zero ht₁ rfl⟩
      rw [show P ((τ c • m c : Aˣ) * g) = ⟨(p : Aˣ), E.val_mem_of_units p⟩ from
        Subtype.ext (hmu c c.property)]
      exact E.isUnit_mk_of_units p⟩, by
      refine Prod.ext ((hΘ _).1.trans ?_)
        (Subtype.ext (Units.ext ((hΘ _).2.trans (hmu c c.property))))
      simp only [m, Subgroup.smul_def, smul_eq_mul, t]
      group⟩
  have hj : Function.Injective j := fun c c' h ↦
    Subtype.ext (eq_of_smul_out_inv_mul_eq (congrArg (fun z ↦ z.val.val.1) h))
  have hsupp : Function.support (fun z : Θ ⁻¹' {(x₁⁻¹ * t₁ * x₁, p)} ↦
      C.indicator β z.val.val.1) ⊆ range j := by
    intro z hz
    obtain ⟨c, s, hc⟩ := exists_out_inv_mul_eq_smul ht₁
      ((hΘ z.val).1.symm.trans (congrArg Prod.fst z.property))
    have hmC : m c ∈ C := (congrArg (· ∈ C) hc).mpr ((hC _ _).2 (mem_of_indicator_ne_zero hz))
    have hus : u (m c) = s * p := Subtype.ext (Units.ext <| (hu _ hmC).trans <| by
      rw [show m c = s • z.val.val.1 from hc, hP, ← (hΘ z.val).2, z.property, Subgroup.coe_mul,
        Units.val_mul])
    refine ⟨⟨c, hmC⟩, hext ?_⟩
    calc (p * (u (m c))⁻¹) • m c = (p * (s * p)⁻¹) • s • z.val.val.1 := by rw [hus, ← hc]
      _ = z.val.val.1 := by rw [smul_smul]; simp
  rw [← hj.tsum_eq hsupp, ← tsum_congr fun c ↦ ?_, tsum_subtype (m ⁻¹' C) fun c ↦ β (τ c • m c)]
  · rfl
  · exact (indicator_of_mem ((hC _ _).2 c.property) β).symm

end Fibre

private theorem topologicalProperties (K A : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [TopologicalSpace A] [IsModuleTopology K A] :
    IsTopologicalRing A ∧ T2Space A ∧ LocallyCompactSpace A ∧ SecondCountableTopology A :=
  ⟨IsModuleTopology.isTopologicalRing K A, ModuleTopology.t2Space (Module.finBasis K A),
    ModuleTopology.locallyCompactSpace (Module.finBasis K A),
    ModuleTopology.secondCountableTopology (Module.finBasis K A)⟩

/-- The regular set of a torus is open. -/
theorem isOpen_regularConjugates : IsOpen E.regularConjugates := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨t, ht, x, rfl⟩ := mem_regularConjugates.1 hy
  obtain ⟨P, hP, hPl, -⟩ := E.exists_bimodule_projection ht
  obtain ⟨_, _, _, _⟩ := topologicalProperties K A
  have : LocallyCompactSpace E.toSubmonoid.units := isClosed_units.locallyCompactSpace
  borelize Aˣ
  obtain ⟨Θ, hΘ, hloc, -⟩ := exists_isLocalHomeomorph_conj_prod hPl x⁻¹.val
    ((haar : Measure Aˣ).prod (haar : Measure E.toSubmonoid.units))
  have hopen := (isOpenMap_fst.comp hloc.isOpenMap).isOpen_range
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨⟨(x, t), ?_, ht⟩, (hΘ _).1⟩) ?_
  · rw [Units.mul_inv]
    exact (hP 1).symm ▸ isUnit_one
  · rintro _ ⟨z, rfl⟩
    exact mem_regularConjugates.2 ⟨z.val.2, z.property.2, z.val.1, (hΘ z).1.symm⟩

omit [IsMulCommutative E] in
/-- There is a countable partition of `Aˣ` into measurable sets, invariant under `T`, on each of
which `P (x g)` is a unit for some `g`. -/
private theorem exists_partition [MeasurableSpace Aˣ] [BorelSpace Aˣ] {P : A →ₗ[K] E}
    (hP : ∀ e : E, P e = e) (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) :
    ∃ (C : ℕ → Set Aˣ) (g : ℕ → A), (∀ n, MeasurableSet (C n)) ∧
      (∀ n (s : E.toSubmonoid.units) (x : Aˣ), s • x ∈ C n ↔ x ∈ C n) ∧
      (∀ n, ∀ x ∈ C n, IsUnit (P (x * g n))) ∧
      ∀ (F : Aˣ → ℝ≥0∞) (x : Aˣ), ∑' n, (C n).indicator F x = F x := by
  obtain ⟨_, _, _, _⟩ := topologicalProperties K A
  let V (g : Aˣ) : Set Aˣ := {x | IsUnit (P (x * g))}
  have hV (g : Aˣ) : IsOpen (V g) :=
    isOpen_setOf_isUnit.preimage ((IsModuleTopology.continuous_of_linearMap
      (P ∘ₗ LinearMap.mulRight K g.val)).comp Units.continuous_val)
  obtain ⟨g, hg⟩ := isLindelof_univ.indexed_countable_subcover V hV fun x _ ↦
    mem_iUnion.2 ⟨x⁻¹, by
      rw [mem_ofPred_eq, Units.mul_inv]
      exact (hP 1).symm ▸ isUnit_one⟩
  have hVs (g : Aˣ) (s : E.toSubmonoid.units) (x : Aˣ) : s • x ∈ V g ↔ x ∈ V g := by
    obtain ⟨v, hv⟩ := E.isUnit_mk_of_units s
    rw [mem_ofPred_eq, coe_projection_smul_mul hPl, ← hv, Units.isUnit_units_mul]
    rfl
  refine ⟨disjointed fun n ↦ V (g n), fun n ↦ g n,
    MeasurableSet.disjointed fun n ↦ (hV _).measurableSet, fun n s x ↦ ?_,
    fun n x hx ↦ disjointed_subset _ n hx, fun F x ↦ ?_⟩
  · simp only [disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff, hVs]
  · obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_disjointed (f := fun n ↦ V (g n))).symm ▸
      hg (mem_univ x))
    rw [tsum_eq_single n fun m hm ↦ indicator_of_notMem (fun hx ↦
      (disjoint_disjointed (fun n ↦ V (g n)) hm).le_bot ⟨hx, hn⟩) F, indicator_of_mem hn]

section Formula

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] (μ : Measure Aˣ) [μ.IsHaarMeasure]
  (ν : Measure E.toSubmonoid.units) [ν.IsHaarMeasure]

omit [BorelSpace Aˣ] [ν.IsHaarMeasure] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [FiniteDimensional K A] [TopologicalSpace A]
  [IsModuleTopology K A] in
private theorem isMulRightInvariant_units [ν.IsMulLeftInvariant] : ν.IsMulRightInvariant :=
  ⟨fun t ↦ by simpa only [mul_comm'] using map_mul_left_eq_self ν t⟩

omit [IsMulCommutative E] in
private theorem measurable_mul_conj_mul {f b : Aˣ → ℝ≥0∞} (hf : Measurable f) (hb : Measurable b) :
    Measurable fun q : Aˣ × E.toSubmonoid.units ↦
      (normalizedAbsoluteValue K (E.weylDiscriminant q.2) : ℝ≥0) *
        (f (q.1⁻¹ * q.2 * q.1) * b q.1) := by
  obtain ⟨_, _, _, _⟩ := topologicalProperties K A
  have hδ := E.continuous_normalizedAbsoluteValue_weylDiscriminant.measurable.coe_nnreal_ennreal
  have hconj : Measurable fun q : Aˣ × E.toSubmonoid.units ↦ q.1⁻¹ * (q.2 : Aˣ) * q.1 :=
    (by fun_prop : Continuous _).measurable
  exact (hδ.comp measurable_snd).mul ((hf.comp hconj).mul (hb.comp measurable_fst))

/-- The left-hand side of the Weyl integration formula as an integral over `Aˣ × T`. -/
private theorem lintegral_mul_lintegral_orbitalMeasure_eq
    (hβ : Measurable (ν.orbitCutoff : Aˣ → ℝ≥0∞)) {f : Aˣ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t : E.toSubmonoid.units, (normalizedAbsoluteValue K (E.weylDiscriminant t) : ℝ≥0) *
        ∫⁻ y, f y ∂μ.orbitalMeasure ν (E.units_le_centralizer t) ∂ν =
      ∫⁻ q : Aˣ × E.toSubmonoid.units, (normalizedAbsoluteValue K (E.weylDiscriminant q.2) : ℝ≥0) *
        (f (q.1⁻¹ * q.2 * q.1) * ν.orbitCutoff q.1) ∂μ.prod ν := by
  obtain ⟨_, _, _, _⟩ := topologicalProperties K A
  have : LocallyCompactSpace E.toSubmonoid.units := isClosed_units.locallyCompactSpace
  rw [lintegral_prod_symm' _ (measurable_mul_conj_mul hf hβ)]
  refine lintegral_congr fun t ↦ ?_
  have hft : Measurable fun x : Aˣ ↦ f (x⁻¹ * t * x) :=
    hf.comp (by fun_prop : Continuous _).measurable
  rw [lintegral_orbitalMeasure _ _ _ hf.aemeasurable, cutoffMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ hβ hft, ← lintegral_const_mul _ (hβ.mul hft)]
  simp only [Pi.mul_apply, mul_comm (ν.orbitCutoff _)]

/-- The Weyl integration formula for the part of `Aˣ × T` that lies over a `T`-invariant set `C` on
which `P (x g)` is a unit, with the quotient `T ∖ Aˣ` expressed by the cutoff `β`. -/
private theorem exists_lintegral_eq_of_isUnit {P : A →ₗ[K] E}
    (hPl : ∀ (e : E) (a : A), P (e * a) = e * P a) {g : A}
    [Countable E.WeylGroup]
    {β : Aˣ → ℝ≥0∞} (hβ : IsOrbitCutoff ν β) {C : Set Aˣ} (hCm : MeasurableSet C)
    (hC : ∀ (s : E.toSubmonoid.units) (x : Aˣ), s • x ∈ C ↔ x ∈ C)
    (hCg : ∀ x ∈ C, IsUnit (P (x * g))) {f : Aˣ → ℝ≥0∞} (hf : Measurable f) :
    ∃ H : Aˣ → ℝ≥0∞, Measurable H ∧
      ∫⁻ q : Aˣ × E.toSubmonoid.units, (normalizedAbsoluteValue K (E.weylDiscriminant q.2) : ℝ≥0) *
        (f (q.1⁻¹ * q.2 * q.1) * C.indicator β q.1) ∂μ.prod ν = ∫⁻ y, H y ∂μ ∧
      (∀ y ∉ E.regularConjugates, H y = 0) ∧
      ∀ (t : E.toSubmonoid.units) (x : Aˣ), E.weylDiscriminant t ≠ 0 →
        H (x⁻¹ * t * x) = f (x⁻¹ * t * x) *
          ∑' c : E.WeylGroup,
          C.indicator 1 ((c.out : Aˣ)⁻¹ * x) := by
  obtain ⟨_, _, _, _⟩ := topologicalProperties K A
  have : LocallyCompactSpace E.toSubmonoid.units := isClosed_units.locallyCompactSpace
  have := isMulRightInvariant_units ν
  obtain ⟨Θ, hΘ, hloc, hform⟩ := exists_isLocalHomeomorph_conj_prod hPl g (μ.prod ν)
  let G (q : Aˣ × E.toSubmonoid.units) : ℝ≥0∞ := f (q.1⁻¹ * q.2 * q.1) * C.indicator β q.1
  have hG : Measurable G := by
    refine (hf.comp ?_).mul ((hβ.measurable.indicator hCm).comp measurable_fst)
    exact (by fun_prop : Continuous fun q : Aˣ × E.toSubmonoid.units ↦ q.1⁻¹ * q.2 * q.1).measurable
  have hsum := hloc.measurable_tsum_fiber (hG.comp measurable_subtypeVal)
  refine ⟨fun y ↦ ∫⁻ p, ∑' z : Θ ⁻¹' {(y, p)}, G z.val ∂ν, hsum.lintegral_prod_right', ?_,
    fun y hy ↦ ?_, fun t x ht ↦ ?_⟩
  · refine Eq.trans ?_ ((hform G hG).trans (lintegral_prod _ hsum.aemeasurable))
    refine (setLIntegral_eq_of_support_subset fun q hq ↦ ?_).symm
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hq
    refine ⟨hCg _ (mem_of_indicator_ne_zero (mul_ne_zero_iff.1 h2).2), fun h0 ↦ h1 ?_⟩
    simp [h0]
  · have hempty (p) : IsEmpty (Θ ⁻¹' {(y, p)}) := ⟨fun z ↦ hy (mem_regularConjugates.2
      ⟨z.val.val.2, z.val.property.2, z.val.val.1,
        (hΘ z.val).1.symm.trans (congrArg Prod.fst z.property)⟩)⟩
    simp
  · choose! u hu using fun x hx ↦ E.exists_units_val_eq_of_isUnit (hCg x hx)
    have hG' (p) (z : Θ ⁻¹' {(x⁻¹ * t * x, p)}) :
        G z.val = f (x⁻¹ * t * x) * C.indicator β z.val.val.1 :=
      congrArg (fun v ↦ f v * C.indicator β z.val.val.1)
        ((hΘ z.val).1.symm.trans (congrArg Prod.fst z.property))
    simp only [hG', ENNReal.tsum_mul_left, tsum_fiber_eq hPl hΘ hC hu β ht x]
    have hmeas (c : Aˣ) : Measurable fun p : E.toSubmonoid.units ↦
        C.indicator (fun x ↦ β ((p * (u x)⁻¹) • x)) c := by
      by_cases hc : c ∈ C
      · simp only [indicator_of_mem hc]
        exact hβ.measurable.comp (by fun_prop)
      · simp only [indicator_of_notMem hc, measurable_const]
    rw [lintegral_const_mul _ (.tsum fun c ↦ hmeas _),
      lintegral_tsum fun c ↦ (hmeas _).aemeasurable]
    congr 2 with c
    by_cases hc : (c.out : Aˣ)⁻¹ * x ∈ C
    · simp only [indicator_of_mem hc, Pi.one_apply]
      rw [lintegral_mul_right_eq_self (fun p : E.toSubmonoid.units ↦ β (p • ((c.out : Aˣ)⁻¹ * x))),
        hβ.lintegral_smul]
    · simp only [indicator_of_notMem hc, lintegral_zero]

/-- **The Weyl integration formula** for the group `T` of the units of a commutative subalgebra `E`
of a finite-dimensional algebra `A` over a nonarchimedean local field. For measurable `f ≥ 0`, the
integral over `T` of `|D(t)|` times the orbital integral of `f` at `t` is the integral of `f` over
the regular conjugates of `T`, multiplied by the order of the Weyl group `N(T) ⧸ T`. The measure on
`T ∖ Aˣ` in the orbital integral is the quotient of the Haar measures `μ` and `ν`. If `D` vanishes
identically, both sides are zero, also when the Weyl group is infinite. -/
theorem lintegral_weylDiscriminant_mul_lintegral_orbitalMeasure {f : Aˣ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t : E.toSubmonoid.units, (normalizedAbsoluteValue K (E.weylDiscriminant t) : ℝ≥0) *
        ∫⁻ y, f y ∂μ.orbitalMeasure ν (E.units_le_centralizer t) ∂ν =
      ENat.card E.WeylGroup *
          ∫⁻ y in E.regularConjugates, f y ∂μ := by
  by_cases hD : ∃ t : E.toSubmonoid.units, E.weylDiscriminant t ≠ 0
  swap
  · push Not at hD
    have hR : E.regularConjugates = ∅ :=
      eq_empty_of_forall_notMem fun y ⟨t, ht, _⟩ ↦ ht (hD t)
    simp [hD, hR]
  obtain ⟨t₀, ht₀⟩ := hD
  obtain ⟨P, hP, hPl, -⟩ := E.exists_bimodule_projection ht₀
  obtain ⟨_, _, _, _⟩ := topologicalProperties K A
  have : IsClosed (E.toSubmonoid.units : Set Aˣ) := isClosed_units
  have : LocallyCompactSpace E.toSubmonoid.units := this.locallyCompactSpace
  have := isMulRightInvariant_units ν
  have : HasOrbitCutoff ν Aˣ := MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed ν
  have := QuotientGroup.countable_of_isOpen (isOpen_units_subgroupOf_normalizer ht₀)
  have hβ := isOrbitCutoff_orbitCutoff (X := Aˣ) ν
  set β : Aˣ → ℝ≥0∞ := ν.orbitCutoff
  obtain ⟨C, g, hCm, hC, hCg, hCu⟩ := exists_partition hP hPl
  choose H hHm hHeq hH0 hH using fun n ↦
    exists_lintegral_eq_of_isUnit μ ν hPl hβ (hCm n) (hC n) (hCg n) hf
  have hsum (y : Aˣ) : ∑' n, H n y = E.regularConjugates.indicator (fun y ↦
      ENat.card E.WeylGroup *
          f y) y := by
    by_cases hy : y ∈ E.regularConjugates
    · rw [indicator_of_mem hy]
      obtain ⟨t, ht, x, rfl⟩ := mem_regularConjugates.1 hy
      simp only [fun n ↦ hH n t x ht]
      rw [ENNReal.tsum_mul_left, tsum_comm]
      simp only [hCu, Pi.one_apply, ENNReal.tsum_one]
      rw [mul_comm]
    · rw [indicator_of_notMem hy]
      simp only [fun n ↦ hH0 n y hy, tsum_zero]
  calc _ = ∫⁻ q : Aˣ × E.toSubmonoid.units,
        (normalizedAbsoluteValue K (E.weylDiscriminant q.2) : ℝ≥0) *
          (f (q.1⁻¹ * q.2 * q.1) * β q.1) ∂μ.prod ν := by
        exact lintegral_mul_lintegral_orbitalMeasure_eq μ ν hβ.measurable hf
    _ = ∑' n, ∫⁻ q : Aˣ × E.toSubmonoid.units,
        (normalizedAbsoluteValue K (E.weylDiscriminant q.2) : ℝ≥0) *
          (f (q.1⁻¹ * q.2 * q.1) * (C n).indicator β q.1) ∂μ.prod ν := by
        rw [← lintegral_tsum fun n ↦ (measurable_mul_conj_mul hf
          (hβ.measurable.indicator (hCm n))).aemeasurable]
        simp only [ENNReal.tsum_mul_left, hCu]
    _ = ∫⁻ y, ∑' n, H n y ∂μ := by
        rw [lintegral_tsum fun n ↦ (hHm n).aemeasurable]
        exact tsum_congr hHeq
    _ = _ := by
        simp only [hsum]
        rw [lintegral_indicator isOpen_regularConjugates.measurableSet, lintegral_const_mul _ hf]

end Formula

end Subalgebra
