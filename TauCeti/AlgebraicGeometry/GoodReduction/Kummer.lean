/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Kummer
public import TauCeti.AlgebraicGeometry.GoodReduction.AbelianVariety
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Kernel
import TauCeti.AlgebraicGeometry.GoodReduction.Inertia
import TauCeti.AlgebraicGeometry.GoodReduction.TorsionPoints
import TauCeti.GroupTheory.Index.CommutingKernel

/-!
# The local Kummer condition at good reduction

Let `L` be a nonarchimedean local field, `A` an abelian variety over a subfield `K` of `L` whose
base change to `L` has good reduction, and `φ : A ⟶ B` a homomorphism that divides `[n]` for an
integer `n` that is nonzero in the residue field of `L`, for instance an isogeny whose degree is
nonzero there. Then the local Kummer condition of `φ` at `L`, the kernel of
`H¹(G_L, A(Lˢ)[φ]) → H¹(G_L, A(Lˢ))`, is the group of unramified classes.

One inclusion is `AbelianVariety.localKummerCondition_le_unramifiedH1`. For the other, let `z` be a
cocycle that vanishes on inertia, and `σ` a Frobenius element. It suffices to write `z(σ)` as
`σ P - P`, for a point `P` in `A(Lˢ)` that is killed by a power of `n`: inertia fixes such a point,
and a cocycle is determined by its values on `σ` and on inertia. The group of points killed by a
power of `n` is divisible by `n`, and `σ - 1` has finite kernel on it, since only finitely many
points of `A` over `L` are killed by a power of `n`. So `σ - 1` is surjective on it, by counting.
The theorem of Lang on the reduction of `A` is not needed.

## Main results

* `AbelianVariety.finite_setOf_smul_eq_self_and_zsmul_eq_zero`: only finitely many points in
  `A(Lˢ)` are fixed by `G_L` and killed by an integer that is nonzero in the residue field.
* `AbelianVariety.exists_smul_sub_eq_of_pow_zsmul_eq_zero`: a Frobenius element minus the identity
  is surjective on the points of `A(Lˢ)` killed by a power of `n`.
* `AbelianVariety.localKummerCondition_eq_unramifiedH1`: the local Kummer condition is the group of
  unramified classes.
* `AbelianVariety.range_kummerMap_eq_unramifiedH1`: the image of the local Kummer map is the group
  of unramified classes.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {L : Type u} [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] {n : ℤ}

/-- **Finiteness of rational torsion prime to the residue characteristic.** Let `A` be an abelian
variety over `K` whose base change to a nonarchimedean local field `L` has good reduction. Only
finitely many points in `A(Lˢ)` are fixed by `G_L` and killed by an integer that is nonzero in the
residue field of `L`. -/
theorem finite_setOf_smul_eq_self_and_zsmul_eq_zero (h : (A.baseChange L).HasGoodModel 𝒪[L]) :
    {P : A.PointCoeff L | (∀ g : AbsoluteGaloisGroup L, g • P = P) ∧
      ∃ m : ℤ, (m : 𝓀[L]) ≠ 0 ∧ m • P = 0}.Finite := by
  have hfin := h.finite_setOf_isUnit_zsmul_eq_zero 𝒪[L] (M := L)
  refine (hfin.image fun Q ↦ PointCoeff.baseChangeEquiv A L
    ((A.baseChange L).basePointCoeff L Q)).subset ?_
  rintro P ⟨hP, m, hm, hmP⟩
  obtain ⟨P, rfl⟩ := (PointCoeff.baseChangeEquiv A L).surjective P
  obtain ⟨Q, rfl⟩ := mem_H0_pointCoeff_iff.1 <| (FixedPoints.mem_addSubgroup _ _ _).2 fun g ↦
    (PointCoeff.baseChangeEquiv A L).injective ((PointCoeff.baseChangeEquiv_smul g P).trans (hP g))
  have hm' : IsUnit (m : 𝒪[L]) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rwa [map_intCast])
  refine ⟨Q, ⟨m, hm', basePointCoeff_injective
    ((PointCoeff.baseChangeEquiv A L).injective ?_)⟩, rfl⟩
  rw [map_zsmul, map_zsmul, hmP, map_zero, map_zero]

/-- Inertia fixes the points of `A(Lˢ)` that are killed by a power of `n`, at good reduction and for
`n` nonzero in the residue field. -/
private theorem smul_eq_self_of_pow_zsmul_eq_zero (h : (A.baseChange L).HasGoodModel 𝒪[L])
    (hn : (n : 𝓀[L]) ≠ 0) {τ : AbsoluteGaloisGroup L} (hτ : τ ∈ separableClosureInertiaSubgroup L)
    {P : A.PointCoeff L} {i : ℕ} (hP : n ^ i • P = 0) : τ • P = P :=
  smul_eq_self_of_mem_separableClosureInertiaSubgroup h (n := n ^ i)
    (by rw [Int.cast_pow]; exact pow_ne_zero i hn) hτ (by rw [smul_comm, hP, smul_zero])

/-- **Frobenius minus the identity is surjective on torsion prime to the residue characteristic.**
Let `A` be an abelian variety over `K` whose base change to a nonarchimedean local field `L` has
good reduction, `n` an integer that is nonzero in the residue field of `L`, and `σ` an arithmetic
Frobenius lift. Every point in `A(Lˢ)` that is killed by a power of `n` is of the form `σ P - P` for
a point `P` that is killed by a power of `n`. -/
theorem exists_smul_sub_eq_of_pow_zsmul_eq_zero (h : (A.baseChange L).HasGoodModel 𝒪[L])
    (hn : (n : 𝓀[L]) ≠ 0) {σ : Field.absoluteGaloisGroup L} (hσ : IsArithFrobeniusLift L σ)
    {Q : A.PointCoeff L} {j : ℕ} (hQ : n ^ j • Q = 0) :
    ∃ P : A.PointCoeff L, (∃ i : ℕ, n ^ i • P = 0) ∧
      absoluteGaloisGroupRestrictEquiv L σ • P - P = Q := by
  have hnL : (n : L) ≠ 0 := by
    have hn' : IsUnit (n : 𝒪[L]) :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rwa [map_intCast])
    simpa only [map_intCast] using (hn'.map (algebraMap 𝒪[L] L)).ne_zero
  have hnK : (n : K) ≠ 0 := fun h0 ↦ hnL (by rw [← map_intCast (algebraMap K L), h0, map_zero])
  have hn0 : n ≠ 0 := by rintro rfl; exact hnK Int.cast_zero
  have := A.etale_mulBy_of_intCast_ne_zero hnK
  -- a point killed by a power of `n` and fixed by `σ` is fixed by inertia, hence by `G_L`
  have hfix {P : A.PointCoeff L} {i : ℕ} (hP : n ^ i • P = 0)
      (hσP : absoluteGaloisGroupRestrictEquiv L σ • P = P) (g : AbsoluteGaloisGroup L) :
      g • P = P := by
    have hle := Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.2 hσP)
      fun τ hτ ↦ smul_eq_self_of_pow_zsmul_eq_zero h hn hτ hP)
      (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen _ P))
    rw [hσ.topologicalClosure_zpowers_sup_separableClosureInertiaSubgroup] at hle
    exact MulAction.mem_stabilizer_iff.1 (hle (Subgroup.mem_top g))
  have := finite_kerCoeff_of_comp_eq_mulBy L (pow_ne_zero j hn0)
    (Category.comp_id (mulBy A (n ^ j)))
  refine AddMonoidHom.exists_apply_eq_of_pow_zsmul_eq_zero (fun P ↦ ?_)
    (DistribSMul.toAddMonoidHom _ (absoluteGaloisGroupRestrictEquiv L σ) - .id _)
    ((finite_setOf_smul_eq_self_and_zsmul_eq_zero h).subset fun P ⟨hP, i, hi⟩ ↦
      ⟨hfix hi ?_, n ^ i, by rw [Int.cast_pow]; exact pow_ne_zero i hn, hi⟩) ?_ hQ
  · obtain ⟨Q, hQ⟩ := pointCoeffMap_surjective L (mulBy A n) P
    exact ⟨Q, (pointCoeffMap_mulBy n Q).symm.trans hQ⟩
  · rwa [sub_apply, DistribSMul.toAddMonoidHom_apply, AddMonoidHom.id_apply,
      sub_eq_zero] at hP
  · refine (Set.toFinite (Set.range fun P : KerCoeff L (mulBy A (n ^ j)) ↦
      (P : A.PointCoeff L))).subset fun P hP ↦ ⟨⟨P, ?_⟩, rfl⟩
    exact (pointCoeffMap_mulBy _ P).trans hP

variable {φ : A ⟶ B} {ψ : B ⟶ A}

/-- **At good reduction, away from the residue characteristic, the local Kummer condition is the
group of unramified classes.** Let `φ ≫ ψ = [n]` with `n` nonzero in the residue field of the
nonarchimedean local field `L`, and let the base change of `A` to `L` have good reduction. A class
of `H¹(G_L, A(Lˢ)[φ])` vanishes in `H¹(G_L, A(Lˢ))` exactly when it is unramified. -/
theorem localKummerCondition_eq_unramifiedH1 (h : (A.baseChange L).HasGoodModel 𝒪[L])
    (hn : (n : 𝓀[L]) ≠ 0) (hφ : φ ≫ ψ = mulBy A n) :
    localKummerCondition L φ = unramifiedH1 L (KerCoeff L φ) := by
  refine le_antisymm (localKummerCondition_le_unramifiedH1 h hn hφ) fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H z => ?_
  -- inertia acts trivially on `A(Lˢ)[φ]`, so `z` vanishes on it
  rw [mem_unramifiedH1_iff, Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self _ fun τ ↦
    smul_kerCoeff_eq_self_of_mem_separableClosureInertiaSubgroup h hn hφ τ.property] at hx
  -- write the value of `z` at a Frobenius lift `σ` as `σ P - P`
  let f := (pointCoeffMap L φ).kerSubtype
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift L
  obtain ⟨P, ⟨i, hi⟩, hP⟩ := exists_smul_sub_eq_of_pow_zsmul_eq_zero (j := 1) h hn hσ
    (Q := f (z.val (absoluteGaloisGroupRestrictEquiv L σ))) <| by
      rw [pow_one, DistribMulActionHom.kerSubtype_apply]
      exact zsmul_coe_kerCoeff_eq_zero hφ _
  -- then `z` is the coboundary of `P`, since inertia fixes `P`
  let w := cocyclesMap1 _ _ _ _ (ContinuousMonoidHom.id _) (f : KerCoeff L φ →+ A.PointCoeff L)
    continuous_of_discreteTopology (fun g m ↦ map_smul f g m) z
  refine mem_localKummerCondition_iff.2 <| (explicitCoeff1_eq_zero_iff _ _ f _ z).2 ⟨P, fun g ↦
    (apply_eq_smul_sub_of_isArithFrobeniusLift w hσ (fun τ hτ ↦ ?_) ?_ g).symm.trans
      (cocyclesMap1_apply ..)⟩
  · rw [smul_eq_self_of_pow_zsmul_eq_zero h hn hτ hi, sub_self]
    exact (cocyclesMap1_apply ..).trans ((congrArg f (hx ⟨τ, hτ⟩)).trans (map_zero f))
  · exact (cocyclesMap1_apply ..).trans hP.symm

/-- **At good reduction, away from the residue characteristic, the image of the local Kummer map is
the group of unramified classes.** Let `φ ≫ ψ = [n]` with `n` nonzero in the residue field of the
nonarchimedean local field `L`, let `φ` be étale, and let the base change of `A` to `L` have good
reduction. The Kummer classes of the points of `B` over `L` are the unramified classes in
`H¹(G_L, A(Lˢ)[φ])`. -/
theorem range_kummerMap_eq_unramifiedH1 [Etale (Hom.toSchemeHom φ)]
    (h : (A.baseChange L).HasGoodModel 𝒪[L]) (hn : (n : 𝓀[L]) ≠ 0) (hφ : φ ≫ ψ = mulBy A n) :
    (kummerMap L φ).range = unramifiedH1 L (KerCoeff L φ) := by
  rw [range_kummerMap, localKummerCondition_eq_unramifiedH1 h hn hφ]

end TauCeti.AlgebraicGeometry.AbelianVariety
