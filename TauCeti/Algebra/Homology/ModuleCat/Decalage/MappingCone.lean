/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.Algebra.Homology.ModuleCat.MappingCone
public import TauCeti.Algebra.Homology.ModuleCat.QuotSMulTop

/-!
# Principal décalage of a map with annihilated mapping cone

Let `R` be a commutative ring, `f ∈ R`, and `φ : C ⟶ D` a map of `ℤ`-graded cochain complexes of
`R`-modules on whose terms multiplication by `f` is injective. If `φ` is a quasi-isomorphism, so is
the map `E_f(φ)` of principal décalages. This file proves that `E_f(φ)` is a quasi-isomorphism
also for some maps `φ` that are only quasi-isomorphisms up to the torsion for an ideal `J`
containing `f`. This lets one pass from almost quasi-isomorphisms to quasi-isomorphisms, as for
`Lη_μ` over `A_inf` with `J` the ideal `W(m^♭)`.

## Main results

* `CochainComplex.injective_homologyMap_moduleCatQuotSMulTopMap`: `φ` is injective on
  `Hⁿ(- / f)` if the ideal `J` annihilates the cohomology of the mapping cone of `φ` in degrees
  `n - 1` and `n` and kills no nonzero element of `Hⁿ(C / f)`.
* `CochainComplex.quasiIsoAt_principalDecalageMap_of_injective`: `E_f(φ)` is a quasi-isomorphism
  in degree `n` if, in the degrees `n - 1` and `n`, `f` kills the cohomology of the mapping cone of
  `φ` and `φ` is injective on the cohomology modulo `f`.
* `CochainComplex.quasiIso_principalDecalageMap_of_le_annihilator`: `E_f(φ)` is a
  quasi-isomorphism if the ideal `J` contains `f`, annihilates the cohomology of the mapping cone
  of `φ` and kills no nonzero element of the cohomology of `C / f`.

## References

* K. Česnavičius, T. Koshikawa, *The `A_inf`-cohomology in the semistable case*, Compositio Math.
  155 (2019), arXiv:1710.06145, Lemma 3.18.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe v u

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{v} R) ℤ} {f : R}

/-- If `φ` is injective on `Hⁿ(- / f)`, a cocycle modulo `f` whose image is a coboundary modulo
`f` is a coboundary modulo `f`. -/
private lemma exists_eq_d_add_smul (φ : C ⟶ D) {m n : ℤ} (hmn : m + 1 = n)
    (hφ : Function.Injective (homologyMap (moduleCatQuotSMulTopMap f φ) n))
    {c : C.X n} {y : C.X (n + 1)} (hc : C.d n (n + 1) c = f • y) {p : D.X m} {q : D.X n}
    (hp : φ.f n c = D.d m n p + f • q) :
    ∃ (a : C.X m) (b : C.X n), c = C.d m n a + f • b := by
  have hm : (ComplexShape.up ℤ).prev n = m := by simp [← hmn]
  let z := (C.moduleCatQuotSMulTop f).moduleCatCyclesMk ((C.moduleCatToQuotSMulTop f).f n c)
    (n + 1) (CochainComplex.next ℤ n) (by simp [hc])
  have hz : (C.moduleCatQuotSMulTop f).homologyπ n z = 0 := by
    refine hφ ?_
    rw [map_zero, moduleCat_homologyMap_homologyπ,
      moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hm]
    refine ⟨(D.moduleCatToQuotSMulTop f).f m p, ?_⟩
    simp [z, hp]
  obtain ⟨t, ht⟩ := (moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hm z).1 hz
  obtain ⟨a, rfl⟩ := C.moduleCatToQuotSMulTop_f_surjective f m t
  rw [iCycles_moduleCatCyclesMk, moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, eq_comm,
    moduleCatToQuotSMulTop_f_apply_eq_iff] at ht
  obtain ⟨b, hb⟩ := ht
  exact ⟨a, b, by rw [hb]; abel⟩

/-- Let `J` be an ideal that annihilates the cohomology of the mapping cone of `φ : C ⟶ D` in
degrees `n - 1` and `n`. If no nonzero element of `Hⁿ(C / f)` is killed by `J`, then `φ` is
injective on `Hⁿ(- / f)`. -/
lemma injective_homologyMap_moduleCatQuotSMulTopMap (hC : ∀ n, IsSMulRegular (C.X n) f)
    (hD : ∀ n, IsSMulRegular (D.X n) f) (φ : C ⟶ D) (J : Ideal R) {m n : ℤ}
    (hmn : m + 1 = n) (hm : J ≤ Module.annihilator R ((mappingCone φ).homology m))
    (hn : J ≤ Module.annihilator R ((mappingCone φ).homology n))
    (hJ : Submodule.torsionBySet R ((C.moduleCatQuotSMulTop f).homology n) J = ⊥) :
    Function.Injective (homologyMap (moduleCatQuotSMulTopMap f φ) n) := by
  have hprev : (ComplexShape.up ℤ).prev n = m := by simp [← hmn]
  have hJ0 (x : (C.moduleCatQuotSMulTop f).homology n) (hx : ∀ j ∈ J, j • x = 0) : x = 0 := by
    rw [← Submodule.mem_bot R, ← hJ, Submodule.mem_torsionBySet_iff]
    exact fun j ↦ hx j j.property
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ hJ0 x fun j hj ↦ hJ0 _ fun j' hj' ↦ ?_
  obtain ⟨z, rfl⟩ := moduleCat_homologyπ_surjective _ n x
  obtain ⟨w, hw, t, ht⟩ := C.exists_moduleCatToQuotSMulTop_eq_iCycles (n + 1) z
  rw [moduleCat_homologyMap_homologyπ,
    moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hprev] at hx
  obtain ⟨p, hp⟩ := hx
  obtain ⟨p, rfl⟩ := D.moduleCatToQuotSMulTop_f_surjective f _ p
  rw [moduleCat_iCycles_cyclesMap_apply, ← hw, moduleCatQuotSMulTopMap_f_apply,
    moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply,
    moduleCatToQuotSMulTop_f_apply_eq_iff] at hp
  obtain ⟨q, hq⟩ := hp
  have hdt : C.d (n + 1) (n + 1 + 1) t = 0 := hC _ (by
    simp only [← map_smul, ht, d_comp_d_apply, smul_zero])
  have hφt : φ.f (n + 1) t = D.d n (n + 1) (-q) := hD _ (by
    simp only [← map_smul, ht, smul_neg, hq, ← φ.comm_apply]
    simp [d_comp_d_apply])
  obtain ⟨c, v, hc, hv⟩ := (forall_smul_homology_mappingCone_eq_zero_iff φ j hmn rfl).1
    (Module.mem_annihilator.1 (hn hj)) t (-q) hdt hφt
  obtain ⟨b, -, hb, -⟩ := (forall_smul_homology_mappingCone_eq_zero_iff φ j'
    (sub_add_cancel m 1) hmn).1 (Module.mem_annihilator.1 (hm hj'))
      (j • w - f • c) (j • p - f • v)
      (by simp only [map_sub, map_smul, ← ht, hc, smul_comm j f, sub_self])
      (by
        have hw' : φ.f n w = D.d m n p - f • q := by rw [hq]; abel
        simp only [map_sub, map_smul, hv, hw', smul_sub, smul_add, smul_neg, smul_comm j f]
        abel)
  rw [← map_smul, ← map_smul,
    moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hprev]
  refine ⟨(C.moduleCatToQuotSMulTop f).f _ b, ?_⟩
  rw [moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, hb]
  simp [hw]

variable (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)

include hC in
/-- If `f` kills `Hᵐ(mappingCone φ)` and `φ` is injective on `Hᵐ(- / f)`, then `φ` is injective on
cohomology in the next degree. -/
private lemma injective_homologyMap_of_smul_eq_zero (φ : C ⟶ D) {m n : ℤ} (hmn : m + 1 = n)
    (hcone : ∀ x : (mappingCone φ).homology m, f • x = 0)
    (hφ : Function.Injective (homologyMap (moduleCatQuotSMulTopMap f φ) m)) :
    Function.Injective (homologyMap φ n) := by
  subst hmn
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective _ x
  have hm : (ComplexShape.up ℤ).prev (m + 1) = m := by simp
  rw [moduleCat_homologyMap_homologyπ, moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hm,
    moduleCat_iCycles_cyclesMap_apply] at hx
  obtain ⟨w, hw⟩ := hx
  obtain ⟨c, v, hc, hv⟩ := (forall_smul_homology_mappingCone_eq_zero_iff φ f
    (sub_add_cancel m 1) rfl).1 hcone _ w (C.moduleCat_d_iCycles_apply _ _ z) hw.symm
  obtain ⟨a, b, rfl⟩ := exists_eq_d_add_smul φ (sub_add_cancel m 1) hφ hc (hv.trans (add_comm _ _))
  rw [moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hm]
  exact ⟨b, hC _ (by simpa [d_comp_d_apply] using hc)⟩

/-- If `f` kills the cohomology of the mapping cone of `φ : C ⟶ D` in degrees `n - 1` and `n`, and
`φ` is injective on `Hⁿ⁻¹(- / f)` and `Hⁿ(- / f)`, then `E_f(φ)` is a quasi-isomorphism in
degree `n`. -/
theorem quasiIsoAt_principalDecalageMap_of_injective (φ : C ⟶ D) {m n : ℤ} (hmn : m + 1 = n)
    (hm : ∀ x : (mappingCone φ).homology m, f • x = 0)
    (hn : ∀ x : (mappingCone φ).homology n, f • x = 0)
    (hφm : Function.Injective (homologyMap (moduleCatQuotSMulTopMap f φ) m))
    (hφn : Function.Injective (homologyMap (moduleCatQuotSMulTopMap f φ) n)) :
    QuasiIsoAt (principalDecalageMap hC hD φ) n := by
  have hprev : (ComplexShape.up ℤ).prev n = m := by simp [← hmn]
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := C.homologyToPrincipalDecalage_surjective hC n x
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply,
      homologyToPrincipalDecalage_apply_eq_zero_iff, ← map_smul] at hx
    rw [homologyToPrincipalDecalage_apply_eq_zero_iff]
    exact injective_homologyMap_of_smul_eq_zero hC φ hmn hm hφm (hx.trans (map_zero _).symm)
  · obtain ⟨y, rfl⟩ := D.homologyToPrincipalDecalage_surjective hD n y
    obtain ⟨z, rfl⟩ := D.moduleCat_homologyπ_surjective n y
    obtain ⟨c, v, hc, hv⟩ := (forall_smul_homology_mappingCone_eq_zero_iff φ f hmn rfl).1 hn 0
      (D.iCycles n z) (map_zero _) (by simp [D.moduleCat_d_iCycles_apply])
    rw [smul_zero] at hc
    obtain ⟨a, b, rfl⟩ := exists_eq_d_add_smul φ hmn hφn (hc.trans (smul_zero f).symm)
      (hv.trans (add_comm _ _))
    have hb : C.d n (n + 1) b = 0 := hC _ (by simpa [d_comp_d_apply] using hc)
    refine ⟨C.homologyToPrincipalDecalage f hC n
      (C.homologyπ n (C.moduleCatCyclesMk b (n + 1) (CochainComplex.next ℤ n) hb)), ?_⟩
    rw [← homologyMap_comp_homologyToPrincipalDecalage_apply, ← sub_eq_zero, ← map_sub,
      homologyToPrincipalDecalage_apply_eq_zero_iff, moduleCat_homologyMap_homologyπ, ← map_sub,
      ← map_smul, moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hprev]
    refine ⟨v - φ.f m a, ?_⟩
    have hv' : D.d m n (φ.f m a) + f • φ.f n b = f • D.iCycles n z + D.d m n v := by
      rw [φ.comm_apply, ← map_smul, ← map_add, hv]
    simp only [map_sub, map_smul, moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk,
      smul_sub]
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← hv', add_comm]

/-- Let `J` be an ideal containing `f` that annihilates the cohomology of the mapping cone of
`φ : C ⟶ D`. If no nonzero element of the cohomology of `C / f` is killed by `J`, then
`E_f(φ)` is a quasi-isomorphism. -/
theorem quasiIso_principalDecalageMap_of_le_annihilator (φ : C ⟶ D) (J : Ideal R) (hf : f ∈ J)
    (hφ : ∀ n, J ≤ Module.annihilator R ((mappingCone φ).homology n))
    (hJ : ∀ n, Submodule.torsionBySet R ((C.moduleCatQuotSMulTop f).homology n) J = ⊥) :
    QuasiIso (principalDecalageMap hC hD φ) where
  quasiIsoAt n :=
    have hinj n := injective_homologyMap_moduleCatQuotSMulTopMap hC hD φ J (sub_add_cancel n 1)
      (hφ _) (hφ _) (hJ n)
    have hcone n := Module.mem_annihilator.1 (hφ n hf)
    quasiIsoAt_principalDecalageMap_of_injective hC hD φ (sub_add_cancel n 1) (hcone _) (hcone _)
      (hinj _) (hinj _)

end CochainComplex
