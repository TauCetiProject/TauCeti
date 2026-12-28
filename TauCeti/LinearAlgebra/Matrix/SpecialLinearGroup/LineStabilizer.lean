/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Stabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ToLin
import TauCeti.LinearAlgebra.Projectivization.Reduction
import TauCeti.NumberTheory.NumberField.Units.SUnit.IntegralClosure
import TauCeti.RepresentationTheory.LinearCharacter.Extension
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Stabilizers of lines in `SL(2, A)` are finitely generated

Let `A` be a domain with fraction field `K`, of the form `A = R[1/s]` for a commutative ring `R`
that is finitely generated as an additive group. Then the stabilizer in `SL(2, A)` of each line in
`K²` is finitely generated. When `A` is not a principal ideal domain, the vectors of `A²` on the
line need not form a free module, and the stabilizer need not be conjugate to the group of upper
triangular matrices.

Choose `v = (x, y) ∈ A²` on the line, with `x ≠ 0`. A matrix `g` in the stabilizer multiplies `v` by
a unit of the integral closure of `A` in `K`, and these units form a finitely generated group by
Dirichlet's theorem for `S`-units. The kernel of this character, the group of matrices fixing `v`,
is identified with an ideal `I` of `A` by the upper right entry. The group `I` is not finitely
generated in general: for `A = ℤ[1/p]` it is isomorphic to `ℤ[1/p]`. It is however contained in a
finitely generated subgroup of the stabilizer. Some power `c = s ^ m`, `m > 0`, is
congruent to `1` modulo `x`, and then `v` is an eigenvector with eigenvalue `c` of a lower
triangular matrix `h`. Conjugation by `h` acts on `I` as multiplication by `c ^ 2`, so `h` and
finitely many elements of `I` generate a group containing `I`.

## Main results

* `Matrix.SpecialLinearGroup.isMulFG_comap_stabilizer`: stabilizers of lines in `SL(2, A)` are
  finitely generated.
-/

public section

open MulAction
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace Matrix.SpecialLinearGroup

section Unipotent

variable {A : Type*} [CommRing A] [NoZeroDivisors A] {v : Fin 2 → A}

/-- The upper right entries of the matrices in `H` that fix a vector `(x, y)` with `x ≠ 0` form an
additive group. -/
private def fixedEntryAddSubgroup (hv : v 0 ≠ 0) (H : Subgroup SL(2, A)) : AddSubgroup A where
  carrier := {b | ∃ g ∈ H, g • v = v ∧ g 0 1 = b}
  zero_mem' := ⟨1, H.one_mem, one_smul _ _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, hgH, hg, rfl⟩ ⟨k, hkH, hk, rfl⟩
    exact ⟨g * k, mul_mem hgH hkH, by rw [mul_smul, hk, hg],
      mul_apply_zero_one_of_smul_eq_self (fun h ↦ hv (congrFun h 0)) hg hk⟩
  neg_mem' := by
    rintro _ ⟨g, hgH, hg, rfl⟩
    exact ⟨g⁻¹, inv_mem hgH, inv_smul_eq_iff.2 hg.symm, inv_apply_zero_one g⟩

private theorem mem_fixedEntryAddSubgroup {hv : v 0 ≠ 0} {H : Subgroup SL(2, A)} {b : A} :
    b ∈ fixedEntryAddSubgroup hv H ↔ ∃ g ∈ H, g • v = v ∧ g 0 1 = b :=
  Iff.rfl

/-- The upper right entries of all the matrices of `SL(2, A)` fixing a vector `(x, y)` with `x ≠ 0`
form an ideal. -/
private def fixedEntryIdeal (hv : v 0 ≠ 0) : Ideal A where
  __ := fixedEntryAddSubgroup hv ⊤
  smul_mem' := by
    rintro r _ ⟨g, -, hg, rfl⟩
    -- the matrix `1 + r (g - 1)`
    have ht := trace_eq_two_of_smul_eq_self (fun h ↦ hv (congrFun h 0)) hg
    rw [trace_fin_two] at ht
    have hd := g.det_coe
    rw [det_fin_two] at hd
    have h₀ := (smul_fin_two_apply g v 0).symm.trans (congrFun hg 0)
    have h₁ := (smul_fin_two_apply g v 1).symm.trans (congrFun hg 1)
    let k : SL(2, A) := ⟨!![1 + r * (g 0 0 - 1), r * g 0 1; r * g 1 0, 1 + r * (g 1 1 - 1)], by
      rw [det_fin_two_of]
      linear_combination (r - r ^ 2) * ht + r ^ 2 * hd⟩
    refine ⟨k, Subgroup.mem_top _, funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩, by simp [k]⟩
    · rw [smul_fin_two_apply]
      simp only [k, of_apply, cons_val_zero, cons_val_one]
      linear_combination r * h₀
    · rw [smul_fin_two_apply]
      simp only [k, of_apply, cons_val_zero, cons_val_one]
      linear_combination r * h₁

private theorem mem_fixedEntryIdeal {hv : v 0 ≠ 0} {b : A} :
    b ∈ fixedEntryIdeal hv ↔ ∃ g : SL(2, A), g • v = v ∧ g 0 1 = b :=
  -- membership in the ideal is membership in the additive group it extends
  (mem_fixedEntryAddSubgroup (hv := hv) (H := ⊤)).trans (by simp)

end Unipotent

section Torus

variable {A : Type*} [CommRing A]

/-- If a unit `c` is congruent to `1` modulo `x`, then `(x, y)` is an eigenvector, with eigenvalue
`c`, of a lower triangular matrix of determinant one. -/
private theorem exists_smul_eq_units_smul {v : Fin 2 → A} {c : Aˣ} (hc : v 0 ∣ (c : A) - 1) :
    ∃ h : SL(2, A), h • v = c • v ∧ h 0 1 = 0 ∧ h 0 0 = c := by
  obtain ⟨e, he⟩ := hc
  have hcc : (c : A) * ↑c⁻¹ = 1 := c.mul_inv
  let h : SL(2, A) := ⟨!![(c : A), 0; ↑c⁻¹ * (c + 1) * e * v 1, ↑c⁻¹], by
    rw [det_fin_two_of]; linear_combination hcc⟩
  refine ⟨h, funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩, by simp [h], by simp [h]⟩
  · rw [smul_fin_two_apply]
    simp [h, Units.smul_def]
  · rw [smul_fin_two_apply]
    simp only [h, of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, Units.smul_def,
      smul_eq_mul]
    linear_combination -(↑c⁻¹ * (c + 1) * v 1 : A) * he + (c * v 1 : A) * hcc

/-- Let `h ∈ H` be lower triangular with eigenvector `v` and upper left entry the eigenvalue `c`.
The upper right entries of the matrices in `H` fixing `v` are stable under division by `c ^ 2`. -/
private theorem mem_fixedEntryAddSubgroup_of_sq_mul_mem [NoZeroDivisors A] {v : Fin 2 → A}
    (hv : v 0 ≠ 0) {H : Subgroup SL(2, A)} {h : SL(2, A)} (hH : h ∈ H) {c : Aˣ}
    (hhv : h • v = c • v) (h₀₁ : h 0 1 = 0) (h₀₀ : h 0 0 = c) {a : A}
    (ha : (c : A) ^ 2 * a ∈ fixedEntryAddSubgroup hv H) : a ∈ fixedEntryAddSubgroup hv H := by
  obtain ⟨g, hgH, hg, hga⟩ := mem_fixedEntryAddSubgroup.1 ha
  refine mem_fixedEntryAddSubgroup.2 ⟨h⁻¹ * g * h, mul_mem (mul_mem (inv_mem hH) hgH) hH, ?_, (c ^ 2).isUnit.mul_left_cancel ?_⟩
  · rw [mul_smul, mul_smul, hhv, smul_comm g, hg, ← hhv, inv_smul_smul]
  · have hdet := fin_two_mul_sub_mul_eq_one h
    rw [h₀₁, zero_mul, sub_zero] at hdet
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, inv_apply_zero_zero,
      inv_apply_zero_one, h₀₁, Units.val_pow_eq_pow_val, ← h₀₀] at hga ⊢
    linear_combination (h 0 0 * h 1 1 + 1) * g 0 1 * hdet + hga

end Torus

section FinitelyGenerated

variable {A : Type*} [CommRing A] [IsDomain A] {v : Fin 2 → A}

variable (R : Type*) [CommRing R] [Algebra R A] (s : R) [IsLocalization.Away s A]

omit [IsDomain A] in
/-- An additive subgroup of `A = R[1/s]` that contains `R b` and is stable under division by
`(s ^ m) ^ 2`, for some `m > 0`, contains `A b`. -/
private theorem mul_mem_of_forall_smul_mem {W : AddSubgroup A} {m : ℕ} (hm : 0 < m)
    (hW : ∀ a, (algebraMap R A s ^ m) ^ 2 * a ∈ W → a ∈ W) {b : A} (hb : ∀ r : R, r • b ∈ W)
    (a : A) : a * b ∈ W := by
  have hpow (n : ℕ) : ∀ a, ((algebraMap R A s ^ m) ^ 2) ^ n * a ∈ W → a ∈ W := by
    induction n with
    | zero => simp
    | succ n ih => exact fun a ha ↦ hW a (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj s a
  refine hpow n _ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hm
  convert hb (s ^ (n * (2 * k + 1)) * r) using 1
  rw [Algebra.smul_def, map_mul, map_pow, ← hr]
  ring

include R s in
/-- Let `A = R[1/s]` with `R` finitely generated as an additive group, and let `v = (x, y)` be a
vector of `A²` with `x ≠ 0`. Some finitely generated group of matrices of `SL(2, A)` with
eigenvector `v` contains every matrix fixing `v`. -/
private theorem exists_isMulFG_subgroup [IsAddFG R] (hv : v 0 ≠ 0) :
    ∃ H : Subgroup SL(2, A), IsMulFG H ∧
      H ≤ (Representation.ofDistribMulAction A SL(2, A) (Fin 2 → A)).eigenSubgroup v ∧
      ∀ g : SL(2, A), g • v = v → g ∈ H := by
  have : Ring.HasFiniteQuotients A := .of_isLocalization_of_isAddFG A (Submonoid.powers s)
  have hs := IsLocalization.Away.algebraMap_isUnit (S := A) s
  obtain ⟨m, hm, hdvd⟩ := Ring.HasFiniteQuotients.exists_dvd_pow_sub_one hv
    (isCoprime_one_left.of_isCoprime_of_dvd_left hs.dvd)
  obtain ⟨h, hhv, hh₀₁, hh₀₀⟩ := exists_smul_eq_units_smul (c := (hs.pow m).unit) hdvd
  obtain ⟨T, hT⟩ := (fixedEntryIdeal hv).fg_of_isNoetherianRing
  obtain ⟨S, hS⟩ := AddGroup.exists_of_isAddFG R
  have hTI (r : R) {b : A} (hb : b ∈ T) : r • b ∈ fixedEntryIdeal hv :=
    Submodule.smul_of_tower_mem _ r (hT ▸ Submodule.subset_span hb)
  -- `f b` is a matrix fixing `v` with upper right entry `b`
  choose! f hfv hfb using fun b (hb : b ∈ fixedEntryIdeal hv) ↦ mem_fixedEntryIdeal.1 hb
  let E : Set SL(2, A) := insert h (f '' Set.image2 (fun (r : R) b ↦ r • b) S T)
  have : Finite E :=
    (((S.finite_toSet.image2 _ T.finite_toSet).image f).insert h).to_subtype
  let W := fixedEntryAddSubgroup hv (Subgroup.closure E)
  have hR {b : A} (hb : b ∈ T) (r : R) : r • b ∈ W := by
    have hr : r ∈ AddSubgroup.closure (S : Set R) := hS ▸ AddSubgroup.mem_top r
    induction hr using AddSubgroup.closure_induction with
    | mem r hr =>
      exact mem_fixedEntryAddSubgroup.2 ⟨f (r • b), Subgroup.subset_closure (Set.mem_insert_of_mem _
        ⟨_, Set.mem_image2_of_mem hr hb, rfl⟩), hfv _ (hTI r hb), hfb _ (hTI r hb)⟩
    | zero => simp
    | add r r' _ _ hr hr' => rw [add_smul]; exact add_mem hr hr'
    | neg r _ hr => rw [neg_smul]; exact neg_mem hr
  have hW : ∀ b ∈ fixedEntryIdeal hv, b ∈ W := fun b hb ↦ by
    rw [← hT] at hb
    induction hb using Submodule.closure_induction with
    | zero => exact zero_mem W
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul_mem a b hb =>
      exact mul_mem_of_forall_smul_mem R s hm (fun _ ↦ mem_fixedEntryAddSubgroup_of_sq_mul_mem hv
        (Subgroup.subset_closure (Set.mem_insert _ _)) hhv hh₀₁ hh₀₀) (hR hb) a
  refine ⟨.closure E, inferInstance, (Subgroup.closure_le _).2 ?_, fun g hg ↦ ?_⟩
  · rintro _ (rfl | ⟨_, ⟨r, -, b, hb, rfl⟩, rfl⟩)
    · exact (Representation.mem_eigenSubgroup_iff _).2 ⟨_, by
        rw [Representation.ofDistribMulAction_apply_apply, hhv, Units.smul_def]⟩
    · exact Representation.mem_eigenSubgroup_of_apply_eq _ (by
        rw [Representation.ofDistribMulAction_apply_apply, hfv _ (hTI r hb)])
  · obtain ⟨k, hkH, hk, hkg⟩ := mem_fixedEntryAddSubgroup.1 (hW _ (mem_fixedEntryIdeal.2 ⟨g, hg, rfl⟩))
    exact eq_of_smul_eq_self_of_apply_zero_one_eq hv hk hg hkg ▸ hkH

end FinitelyGenerated

section Line

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- The representation of `SL(2, A)` on `K²`. -/
private noncomputable abbrev vecRep (A K : Type*) [CommRing A] [Field K] [Algebra A K] :
    Representation K SL(2, A) (Fin 2 → K) :=
  (Representation.ofDistribMulAction K SL(2, K) (Fin 2 → K)).comp
    (SpecialLinearGroup.map (algebraMap A K))

omit [IsFractionRing A K] in
private theorem vecRep_apply (g : SL(2, A)) (w : Fin 2 → K) :
    vecRep A K g w = SpecialLinearGroup.map (algebraMap A K) g • w := by
  rw [MonoidHom.comp_apply, Representation.ofDistribMulAction_apply_apply]

omit [IsFractionRing A K] in
/-- A matrix preserves the line through `w` exactly when `w` is an eigenvector. -/
private theorem comap_stabilizer_mk_eq_eigenSubgroup {w : Fin 2 → K} (hw : w ≠ 0) :
    (stabilizer SL(2, K) (Projectivization.mk K w hw)).comap
      (SpecialLinearGroup.map (algebraMap A K)) = (vecRep A K).eigenSubgroup w := by
  ext g
  rw [Subgroup.mem_comap, mem_stabilizer_iff, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff', Representation.mem_eigenSubgroup_iff_exists_smul]
  simp only [vecRep_apply, eq_comm]

omit [IsFractionRing A K] in
/-- The eigenvalues of a matrix of `SL(2, A)` are integral over `A`. -/
private theorem isIntegral_of_vecRep_apply {w : Fin 2 → K} (hw : w ≠ 0) {g : SL(2, A)} {c : K}
    (h : vecRep A K g w = c • w) : IsIntegral A c := by
  refine isIntegral_of_hasEigenvalue_map (M := g.val)
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hw⟩)
  rwa [vecRep_apply, SpecialLinearGroup.smul_def, map_apply_coe, smul_eq_mulVec] at h

variable {R : Type*} [CommRing R] [IsAddFG R] [Algebra R A] (s : R) [IsLocalization.Away s A]

include s in
/-- The case of a line through `(x, y)` with `x ≠ 0` of
`Matrix.SpecialLinearGroup.isMulFG_comap_stabilizer`. -/
private theorem isMulFG_comap_stabilizer_mk {v : Fin 2 → A} (h0 : v 0 ≠ 0)
    (hv : algebraMap A K ∘ v ≠ 0) :
    IsMulFG ((stabilizer SL(2, K) (Projectivization.mk K _ hv)).comap
      (SpecialLinearGroup.map (algebraMap A K))) := by
  have : IsDomain A := IsDomain.of_faithfulSMul A K
  obtain ⟨H, hH, hHv, hvH⟩ := exists_isMulFG_subgroup R s h0
  rw [comap_stabilizer_mk_eq_eigenSubgroup]
  set P := (vecRep A K).eigenSubgroup (algebraMap A K ∘ v)
  have hHP : H ≤ P := fun g hg ↦ by
    obtain ⟨c, hc⟩ := (Representation.mem_eigenSubgroup_iff _).1 (hHv hg)
    rw [Representation.ofDistribMulAction_apply_apply] at hc
    refine (Representation.mem_eigenSubgroup_iff_exists_smul _).2 ⟨algebraMap A K c, ?_⟩
    rw [vecRep_apply, map_smul_comp, hc]
    ext i
    simp
  -- the eigenvalue of `v`, a character with values in the units of the integral closure
  let χ : P →* Kˣ := (vecRep A K).eigenCharacter (smul_left_injective K hv)
  have hχ (g : P) : (χ g : K) • (algebraMap A K ∘ v) = vecRep A K g (algebraMap A K ∘ v) :=
    Representation.eigenCharacter_apply_smul _ _ g
  have hint (g : P) : (χ g : K) ∈ (integralClosure A K).toSubmonoid :=
    isIntegral_of_vecRep_apply hv (hχ g).symm
  let U : Subgroup Kˣ := (integralClosure A K).toSubmonoid.units
  have : IsMulFG (integralClosure A K)ˣ := IsLocalization.Away.isMulFG_units_integralClosure s
  have : IsMulFG U := .of_surjective
    (integralClosure A K).toSubmonoid.unitsEquivUnitsType.symm (MulEquiv.surjective _)
  have hU : χ.range ≤ U := by
    rintro _ ⟨g, rfl⟩
    exact (Submonoid.mem_units_iff _ _).2 ⟨hint g, by simpa only [map_inv] using hint g⁻¹⟩
  have : IsMulFG χ.range := .of_injective (Subgroup.inclusion hU) (Subgroup.inclusion_injective hU)
  have : IsMulFG (H.subgroupOf P) :=
    .of_surjective (Subgroup.subgroupOfEquivOfLe hHP).symm (MulEquiv.surjective _)
  refine IsMulFG.of_ker_le (H := H.subgroupOf P) χ fun g hg ↦ Subgroup.mem_subgroupOf.2 (hvH _ ?_)
  have hg1 : χ g = 1 := MonoidHom.mem_ker.1 hg
  refine (IsFractionRing.injective A K).comp_left ?_
  simpa only [hg1, Units.val_one, one_smul, vecRep_apply, map_smul_comp] using (hχ g).symm

include s in
/-- **Stabilizers of lines in `SL(2, A)` are finitely generated**, for a domain `A = R[1/s]` with
fraction field `K`, where `R` is a commutative ring that is finitely generated as an additive group.
Here the line is a point of `ℙ(K²)`, on which `SL(2, A)` acts through `SL(2, K)`. For instance, `A`
can be a ring of `S`-integers of a number field, with `S` finite. -/
theorem isMulFG_comap_stabilizer (x : ℙ K (Fin 2 → K)) :
    IsMulFG ((stabilizer SL(2, K) x).comap (SpecialLinearGroup.map (algebraMap A K))) := by
  have : IsDomain A := IsDomain.of_faithfulSMul A K
  obtain ⟨v, hv, rfl⟩ := Projectivization.exists_mk_algebraMap_comp_eq A x
  by_cases h0 : v 0 = 0
  · -- `SL(2, A)` acts on `ℙ(K²)`, and a transvection moves `(0, y)` to `(y, y)`
    let _ : MulAction SL(2, A) (ℙ K (Fin 2 → K)) :=
      .compHom _ (SpecialLinearGroup.map (algebraMap A K))
    have hstab (x : ℙ K (Fin 2 → K)) :
        (stabilizer SL(2, K) x).comap (SpecialLinearGroup.map (algebraMap A K)) =
          stabilizer SL(2, A) x :=
      TauCeti.MulAction.comap_stabilizer_eq_of_injOn (Set.injOn_id .univ) (fun _ ↦ Set.mem_univ _)
        fun _ ↦ compHom_smul_def _ _ _
    let γ : SL(2, A) := transvection zero_ne_one 1
    have hγv : (γ • v) 0 = v 1 := by
      simp [γ, SpecialLinearGroup.smul_def, transvection_coe, add_mulVec, single_mulVec_eq, h0]
    have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    have hw : algebraMap A K ∘ (γ • v) ≠ 0 := by
      rw [← map_smul_comp]; exact (smul_ne_zero_iff_ne _).2 hv
    have hx : Projectivization.mk K _ hw = γ • Projectivization.mk K _ hv := by
      simp only [compHom_smul_def, Projectivization.smul_mk, map_smul_comp]
    have := isMulFG_comap_stabilizer_mk s (by rwa [hγv]) hw
    rw [hstab] at this ⊢
    exact .of_surjective (stabilizerEquivStabilizer hx).symm (MulEquiv.surjective _)
  · exact isMulFG_comap_stabilizer_mk s h0 hv

end Line

end Matrix.SpecialLinearGroup
