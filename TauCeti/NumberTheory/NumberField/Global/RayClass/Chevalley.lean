/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Local
import TauCeti.Algebra.Group.PowerClassGroup.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
import TauCeti.NumberTheory.NumberField.LocalGlobal.Powers
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.Saturation
import TauCeti.Analysis.Normed.Field.Powers
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Chevalley's congruence theorem away from finitely many places

Every finite-index subgroup of a finitely generated subgroup of a number field's multiplicative
group contains the elements congruent to one modulo a purely finite modulus. Its support can
avoid any prescribed finite set, so the congruence leaves those local components unrestricted.

* `Subgroup.chevalley_power_congruence` detects powers in the subgroup itself.
* `Subgroup.exists_congruenceSubgroup_subgroupOf_le_of_finiteIndex` gives the finite-index form.

We follow C. Chevalley, *Deux théorèmes d'arithmétique*, J. Math. Soc. Japan **3** (1951),
Théorème 1. As in `NumberField.Units.exists_isOpen_levelUnits_le`, we use
`NumberField.pow_torsionOrder_mem_range_powMonoidHom` and separate the resulting roots of unity
by an auxiliary congruence. Here we impose all local tests outside the excluded set and use
`Subgroup.FG.exists_pow_mem_of_pow_mem` to descend roots to the given subgroup.
-/

public section

open IsDedekindDomain TauCeti.GlobalNumberFields Topology
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace Subgroup

/-- A single purely finite modulus avoiding `T` forces every element of `E` congruent to one
to be an `N`-th power locally at every finite place outside `T`. -/
private theorem exists_modulus_forall_local_pow (E : Subgroup Kˣ) [Group.FG E]
    {N : ℕ} (hN : N ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ m : Modulus K, m.infinitePart = ∅ ∧ Disjoint m.support T ∧
      ∀ x : E, IsCongrOne m (x : Kˣ) → ∀ v ∉ T,
        Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom (x : Kˣ) ∈
          (powMonoidHom N : (v.adicCompletion K)ˣ →* _).range := by
  classical
  let P := (powMonoidHom N : E →* E).range
  have : P.FiniteIndex := finiteIndex_range_powMonoidHom_of_fg E hN
  have : Finite (E ⧸ P) := finite_quotient_of_finiteIndex
  let L (v : HeightOneSpectrum (𝓞 K)) : Subgroup E :=
    (powMonoidHom N : (v.adicCompletion K)ˣ →* _).range.comap
      ((Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom).comp E.subtype)
  have hL (v) : P ≤ L v := by
    simpa only [TauCeti.powerSubgroup_eq_range_powMonoidHom] using
      TauCeti.powerSubgroup_le_comap N
        ((Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom).comp E.subtype)
  -- Choose one witness place for each failing power class and impose a congruence there.
  let B := {q : E ⧸ P // ∃ x : E, QuotientGroup.mk x = q ∧ ∃ v ∉ T, x ∉ L v}
  suffices ∀ s : Finset B, ∃ m : Modulus K, m.infinitePart = ∅ ∧ Disjoint m.support T ∧
      ∀ q ∈ s, ∀ x : E, QuotientGroup.mk x = q.val → ¬ IsCongrOne m (x : Kˣ) by
    obtain ⟨m, hm, hd, h⟩ := this Set.univ.toFinite.toFinset
    exact ⟨m, hm, hd, fun x hx v hv ↦ by
      by_contra hn
      exact h ⟨_, x, rfl, v, hv, hn⟩ (by simp) x rfl hx⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Modulus.one K, by simp⟩
  | @insert q s _ ih =>
    obtain ⟨x, hx, v, hv, hbad⟩ := q.property
    obtain ⟨m, hm, hd, h⟩ := ih
    have hN' : (N : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr hN
    obtain ⟨a, ha, hs, hloc⟩ := v.exists_modulus_forall_mem_of_mem_nhds
      ((TauCeti.isOpen_range_powMonoidHom_units hN').mem_nhds (one_mem _))
    refine ⟨a * m, by simp [ha, hm], by simp [hs, hv, hd], fun r hr y hy hy' ↦ ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · have hxy := hL v (QuotientGroup.eq.mp (hx.trans hy.symm))
      exact hbad ((L v).inv_mem_iff.mp ((L v).mul_mem_cancel_right
        (hloc _ (hy'.mono (a.dvd_mul_right m))) |>.mp hxy))
    · exact h r hr y hy (hy'.mono (m.dvd_mul_left a))

end Subgroup

namespace Finset

/-- An auxiliary modulus away from the excluded places separates the roots of unity of
order dividing `w` from one. -/
private theorem exists_modulus_eq_one_of_pow_eq_one (T : Finset (HeightOneSpectrum (𝓞 K)))
    (w : ℕ) [NeZero w] :
    ∃ m : Modulus K, m.infinitePart = ∅ ∧ Disjoint m.support T ∧
      ∀ x : Kˣ, IsCongrOne m x → x ^ w = 1 → x = 1 := by
  obtain ⟨v, hv⟩ := T.exists_notMem
  let j := Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom
  have hj : Function.Injective j :=
    Units.map_injective (algebraMap K (v.adicCompletion K)).injective
  have hf : (j '' (rootsOfUnity w K : Set Kˣ)).Finite :=
    (Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity w K))).image j
  obtain ⟨U, hU, h1⟩ := nhds_inter_eq_singleton_of_mem_discrete hf.isDiscrete
    (show 1 ∈ j '' (rootsOfUnity w K : Set Kˣ) from ⟨1, one_mem _, map_one j⟩)
  obtain ⟨m, hm, hs, h⟩ := v.exists_modulus_forall_mem_of_mem_nhds hU
  refine ⟨m, hm, by simp [hs, hv], fun x hx hw ↦ hj ?_⟩
  rw [map_one, ← Set.mem_singleton_iff, ← h1]
  exact ⟨h x hx, x, (mem_rootsOfUnity w x).mpr hw, rfl⟩

end Finset

namespace Subgroup

open NumberField.Units

/-- **Chevalley's power congruence theorem.** In a finitely generated subgroup `E` of the
multiplicative group of a number field, a congruence away from any prescribed finite set of
finite places forces an element to be an `n`-th power in `E`. -/
theorem chevalley_power_congruence (E : Subgroup Kˣ) [Group.FG E]
    (n : ℕ) (hn : 0 < n) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ m : Modulus K, m.infinitePart = ∅ ∧ Disjoint m.support T ∧
      ∀ x : E, IsCongrOne m (x : Kˣ) → ∃ y : E, y ^ n = x := by
  classical
  have hE := (Group.fg_iff_subgroup_fg E).mp inferInstance
  obtain ⟨u, hu, hroot⟩ := FG.exists_pow_mem_of_pow_mem (𝓞 K) hE
  let w := torsionOrder K
  have hw : w ≠ 0 := torsionOrder_ne_zero K
  have : NeZero w := ⟨hw⟩
  obtain ⟨a, ha, had, hsep⟩ := T.exists_modulus_eq_one_of_pow_eq_one w
  let C := (congruenceSubgroup a).subgroupOf (primeToSubgroup a)
  let N := u * C.index * n * w
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero hu (FiniteIndex.index_ne_zero (H := C))) hn.ne') hw
  have : NeZero N := ⟨hN⟩
  obtain ⟨m, hm, hmd, hloc⟩ := exists_modulus_forall_local_pow E hN T
  refine ⟨a * m, by simp [ha, hm], by simp [had, hmd], fun x hx ↦ ?_⟩
  have hxa := hx.mono (a.dvd_mul_right m)
  obtain ⟨z, hz⟩ := NumberField.pow_torsionOrder_mem_range_powMonoidHom (n := N) T.finite_toSet
    (x := (x : Kˣ)) (hloc x (hx.mono (m.dvd_mul_left a)))
  rw [powMonoidHom_apply] at hz
  -- Saturation puts z ^ u in E. Since z ^ N is a unit at the auxiliary prime, so is z.
  have hzu := hroot z N hN (hz.symm ▸ E.pow_mem x.property w)
  have hza : z ∈ primeToSubgroup a := by
    refine (Set.pow_mem_unit_iff _ K hN).mp ?_
    rw [hz]
    exact pow_mem (congruenceSubgroup_le_primeToSubgroup a (mem_congruenceSubgroup.mpr hxa)) _
  let y : E := ⟨z ^ u, hzu⟩ ^ C.index
  have hy : (y : Kˣ) ∈ congruenceSubgroup a := by
    simpa only [y, Subgroup.coe_pow, C, Subgroup.relIndex] using
      (congruenceSubgroup a).pow_relIndex_mem (pow_mem hza u)
  -- The discrepancy is a w-th root of unity congruent to one at the auxiliary prime.
  have hdiv : IsCongrOne a ((y : Kˣ) ^ n / x) :=
    mem_congruenceSubgroup.mp (div_mem (pow_mem hy n) (mem_congruenceSubgroup.mpr hxa))
  refine ⟨y, Subtype.ext (div_eq_one.mp (hsep _ hdiv ?_))⟩
  rw [div_pow, div_eq_one]
  simpa only [N, y, pow_mul, Subgroup.coe_pow] using hz

/-- **Chevalley's congruence theorem.** Every finite-index subgroup `H` of a finitely generated
subgroup `E ≤ Kˣ` contains the elements of `E` congruent to one modulo a purely finite modulus
supported away from `T`. -/
theorem exists_congruenceSubgroup_subgroupOf_le_of_finiteIndex {E : Subgroup Kˣ} [Group.FG E]
    (H : Subgroup E) [H.FiniteIndex] (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ m : Modulus K, m.infinitePart = ∅ ∧ Disjoint m.support T ∧
      (congruenceSubgroup m).subgroupOf E ≤ H := by
  have : Finite (E ⧸ H) := finite_quotient_of_finiteIndex
  obtain ⟨m, hm, hd, h⟩ := E.chevalley_power_congruence (Monoid.exponent (E ⧸ H))
    (Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := E ⧸ H))) T
  refine ⟨m, hm, hd, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := h x (mem_congruenceSubgroup.mp hx)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact Monoid.pow_exponent_eq_one _

end Subgroup
