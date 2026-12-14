/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Image
public import TauCeti.NumberTheory.RamificationInertia.Galois
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
import TauCeti.RingTheory.RamificationInertia.Bijective
import TauCeti.RingTheory.RamificationInertia.Inertia

/-!
# Decomposition and inertia groups against open subgroups of `G_F`

Let `F` be a number field, `G_F` its absolute Galois group, `O` the integral closure of `𝓞 F` in
`F^alg` and `Q` a prime of `O` above the prime `v = Q ∩ 𝓞 F`. An open subgroup `U ≤ G_F` is the
fixing subgroup of its fixed field `L`, a finite extension of `F`, and `Q` lies over the prime
`u = Q ∩ 𝓞 L` of `L` (`Q.comap (ringOfIntegersToIntegralClosure L)`). This file measures the
decomposition group `D_Q` and the inertia group `I_Q` against `U`:

* `[D_Q : D_Q ∩ U] = e(u/v) * f(u/v)`;
* `[I_Q : I_Q ∩ U] = e(u/v)`, so `I_Q ≤ U` exactly when `u` is unramified over `v`;
* `D_Q ≤ U` exactly when `e(u/v) = f(u/v) = 1`; then the residue fields at `u` and `v` have the
  same number of elements;
* `D_Q ≤ U` as soon as `U` contains `I_Q` and an arithmetic Frobenius at `Q`; this last statement
  holds for every closed subgroup and is
  `TauCeti.GaloisRep.decompositionGroup_le_of_inertiaGroup_le`, next to the description of `D_Q`
  by a Frobenius and `I_Q`.

The proofs pass to the Galois closure `E` of `L/F`: restriction `G_F → Gal(E/F)` carries `U` to
the Galois group of `E/L`, maps `D_Q` and `I_Q` onto the decomposition and inertia groups of
`Q ∩ 𝓞 E` (`TauCeti.GaloisRep.map_decompositionGroup_restrictNormalHom`,
`TauCeti.GaloisRep.map_inertiaGroup_restrictNormalHom`), and the finite formulas
`Ideal.relIndex_stabilizer_eq_ramificationIdx_mul_inertiaDeg` and
`Ideal.relIndex_inertia_eq_ramificationIdx` then apply to the tower `𝓞 F ⊆ 𝓞 L ⊆ 𝓞 E`.

## Main results

* `TauCeti.GaloisRep.relIndex_decompositionGroup_eq_ramificationIdx_mul_inertiaDeg`:
  `[D_Q : D_Q ∩ U] = e(u/v) * f(u/v)`.
* `TauCeti.GaloisRep.relIndex_inertiaGroup_eq_ramificationIdx`: `[I_Q : I_Q ∩ U] = e(u/v)`.
* `TauCeti.GaloisRep.inertiaGroup_le_iff_ramificationIdx_eq_one`: `I_Q ≤ U ↔ e(u/v) = 1`.
* `TauCeti.GaloisRep.decompositionGroup_le_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one`:
  `D_Q ≤ U ↔ e(u/v) = 1 ∧ f(u/v) = 1`.
* `TauCeti.GaloisRep.natCard_quotient_eq_of_decompositionGroup_le`: if `D_Q ≤ U`, then
  `q_u = q_v`.

## Provenance

The statements correspond to `New.IsPlaceOver.ramification_in_tower`,
`New.IsPlaceOver.relIndex_decompGroup_eq` and `New.IsPlaceOver.decompGroup_le` in `grh-lean`
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
file `grh/src/Lib/ClassField/Places/DecompositionCompletion.lean`), there stated for valuation
rings of `F^alg` and proved through local Galois theory of decomposition fields. Here they are
stated for primes of `O`, the ramification and inertia statements are sharpened to equivalences,
and the proofs go through finite Galois quotients instead.
-/

public section

noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- For intermediate fields `L ≤ E` of `F^alg / F`, the prime of `L`, viewed in `E` through
`IntermediateField.restrict`, below the prime `Q ∩ 𝓞 E` is the transport of `Q ∩ 𝓞 L`. -/
private theorem under_comap_eq_map_comap {L E : IntermediateField F (AlgebraicClosure F)}
    (hLE : L ≤ E) (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) :
    (Q.comap (ringOfIntegersToIntegralClosure E : 𝓞 E →+* _)).under
        (𝓞 (IntermediateField.restrict hLE)) =
      (Q.comap (ringOfIntegersToIntegralClosure L : 𝓞 L →+* _)).map
        (RingOfIntegers.mapAlgEquiv (IntermediateField.restrictAlgEquiv hLE) : 𝓞 L →+* _) := by
  let φ : 𝓞 L ≃ₐ[𝓞 F] 𝓞 (IntermediateField.restrict hLE) :=
    RingOfIntegers.mapAlgEquiv (IntermediateField.restrictAlgEquiv hLE)
  have hφ : ((Q.comap (ringOfIntegersToIntegralClosure E : 𝓞 E →+* _)).under
      (𝓞 (IntermediateField.restrict hLE))).comap (φ : 𝓞 L →+* _) =
        Q.comap (ringOfIntegersToIntegralClosure L : 𝓞 L →+* _) := by
    ext x
    simp only [Ideal.mem_comap, Ideal.under, RingHom.coe_coe]
    convert Iff.rfl using 3
    exact Subtype.ext (by simp only [coe_ringOfIntegersToIntegralClosure]; rfl)
  rw [← hφ]
  exact (Ideal.map_comap_of_surjective (φ : 𝓞 L →+* 𝓞 (IntermediateField.restrict hLE))
    φ.surjective _).symm

/-- The fixed field of an open subgroup of `G_F` is finite over `F`. -/
private theorem finiteDimensional_fixedField [PerfectField F]
    {U : Subgroup (Field.absoluteGaloisGroup F)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup F))) :
    FiniteDimensional F (IntermediateField.fixedField U) := by
  set L := IntermediateField.fixedField U
  have hUL : L.fixingSubgroup = U :=
    TauCeti.fixingSubgroup_fixedField (Subgroup.isClosed_of_isOpen U hU)
  exact (L.isOpen_fixingSubgroup_iff_of_le_separableClosure (le_separableClosure F _ L)).1
    (hUL ▸ hU)

variable [NumberField F]

/-- Restriction to the Galois closure `E` of the fixed field `L` of an open subgroup `U ≤ G_F`
identifies `U` with the preimage of `Gal(E/L)`, so the index in a subgroup `K` of `G_F` of its
intersection with `U` is the index in `K|_E` of its intersection with `Gal(E/L)`. -/
private theorem exists_relIndex_eq_relIndex_map {U : Subgroup (Field.absoluteGaloisGroup F)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup F))) :
    ∃ (E : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F E)
      (_ : IsGalois F E) (hLE : IntermediateField.fixedField U ≤ E),
      ∀ K : Subgroup (Field.absoluteGaloisGroup F),
        U.relIndex K =
          (fixingSubgroup (E ≃ₐ[F] E) (IntermediateField.restrict hLE : Set E)).relIndex
            (K.map (AlgEquiv.restrictNormalHom E)) := by
  set L := IntermediateField.fixedField U
  have hUL : L.fixingSubgroup = U :=
    TauCeti.fixingSubgroup_fixedField (Subgroup.isClosed_of_isOpen U hU)
  have := finiteDimensional_fixedField hU
  set E := IntermediateField.normalClosure F L (AlgebraicClosure F)
  have hLE : L ≤ E := IntermediateField.le_normalClosure L
  have : IsGalois F E := {}
  refine ⟨E, inferInstance, inferInstance, hLE, fun K ↦ ?_⟩
  let r : Field.absoluteGaloisGroup F →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  have hUr : U = (fixingSubgroup (E ≃ₐ[F] E) (IntermediateField.restrict hLE : Set E)).comap r := by
    ext σ
    refine (SetLike.ext_iff.1 hUL σ).symm.trans ⟨fun h ↦ Subgroup.mem_comap.2 <|
      mem_fixingSubgroup_iff _ |>.2 fun y hy ↦ Subtype.ext ?_,
      fun h ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_⟩
    · rw [AlgEquiv.smul_def]
      exact (AlgEquiv.restrictNormal_apply E σ y).trans
        ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h _
          ((IntermediateField.mem_restrict hLE y).1 hy))
    · have := congrArg Subtype.val ((mem_fixingSubgroup_iff _).1 (Subgroup.mem_comap.1 h)
        ⟨x, hLE hx⟩ ((IntermediateField.mem_restrict hLE _).2 hx))
      rw [AlgEquiv.smul_def] at this
      exact (AlgEquiv.restrictNormal_apply E σ _).symm.trans this
  have h := Subgroup.relIndex_comap
    (H := fixingSubgroup (E ≃ₐ[F] E) (IntermediateField.restrict hLE : Set E)) r K
  rw [← hUr] at h
  exact h

variable {U : Subgroup (Field.absoluteGaloisGroup F)}
  (hU : IsOpen (U : Set (Field.absoluteGaloisGroup F)))
  (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) [Q.IsPrime]
include hU

/-- **Decomposition groups against an open subgroup.** For an open subgroup `U ≤ G_F` with fixed
field `L` and a prime `Q` of `O` above the prime `u = Q ∩ 𝓞 L` of `L`, the decomposition group
`D_Q` meets `U` with index `[D_Q : D_Q ∩ U] = e(u/v) * f(u/v)`, where `v = Q ∩ 𝓞 F`. -/
theorem relIndex_decompositionGroup_eq_ramificationIdx_mul_inertiaDeg :
    U.relIndex (decompositionGroup F Q) =
      (Q.comap (ringOfIntegersToIntegralClosure (IntermediateField.fixedField U) :
          𝓞 (IntermediateField.fixedField U) →+* _)).ramificationIdx
          (𝓞 F) *
        (Q.comap (ringOfIntegersToIntegralClosure (IntermediateField.fixedField U) :
          𝓞 (IntermediateField.fixedField U) →+* _)).inertiaDeg
          (𝓞 F) := by
  obtain ⟨E, _, _, hLE, h⟩ := exists_relIndex_eq_relIndex_map hU
  have : NumberField E := .of_module_finite F E
  have : NumberField (IntermediateField.restrict hLE) := .of_module_finite F _
  have : IsGaloisGroup (fixingSubgroup (E ≃ₐ[F] E) (IntermediateField.restrict hLE : Set E))
      (𝓞 (IntermediateField.restrict hLE)) (𝓞 E) :=
    .of_isFractionRing _ _ _ (IntermediateField.restrict hLE) E
  rw [h, map_decompositionGroup_restrictNormalHom,
    Ideal.relIndex_stabilizer_eq_ramificationIdx_mul_inertiaDeg (A := 𝓞 F)
      (B := 𝓞 (IntermediateField.restrict hLE)) (G := E ≃ₐ[F] E),
    under_comap_eq_map_comap]
  exact congrArg₂ (· * ·) (Ideal.ramificationIdx_map_algEquiv _ _)
    (Ideal.inertiaDeg_map_algEquiv _ _)

/-- **Inertia groups against an open subgroup.** For an open subgroup `U ≤ G_F` with fixed field
`L` and a prime `Q` of `O` above the prime `u = Q ∩ 𝓞 L` of `L`, the inertia group `I_Q` meets
`U` with index `[I_Q : I_Q ∩ U] = e(u/v)`, where `v = Q ∩ 𝓞 F`. -/
theorem relIndex_inertiaGroup_eq_ramificationIdx :
    U.relIndex (inertiaGroup F Q) =
      (Q.comap (ringOfIntegersToIntegralClosure (IntermediateField.fixedField U) :
          𝓞 (IntermediateField.fixedField U) →+* _)).ramificationIdx
        (𝓞 F) := by
  obtain ⟨E, _, _, hLE, h⟩ := exists_relIndex_eq_relIndex_map hU
  have : NumberField E := .of_module_finite F E
  have : NumberField (IntermediateField.restrict hLE) := .of_module_finite F _
  have : IsGaloisGroup (fixingSubgroup (E ≃ₐ[F] E) (IntermediateField.restrict hLE : Set E))
      (𝓞 (IntermediateField.restrict hLE)) (𝓞 E) :=
    .of_isFractionRing _ _ _ (IntermediateField.restrict hLE) E
  rw [h, map_inertiaGroup_restrictNormalHom,
    Ideal.relIndex_inertia_eq_ramificationIdx (A := 𝓞 F) (B := 𝓞 (IntermediateField.restrict hLE))
      (G := E ≃ₐ[F] E)]
  exact (congrArg (fun P ↦ P.ramificationIdx (𝓞 F)) (under_comap_eq_map_comap hLE Q)).trans
    (Ideal.ramificationIdx_map_algEquiv _ _)

/-- **Inertia in an open subgroup.** The inertia group `I_Q` lies in an open subgroup `U ≤ G_F`
exactly when the prime `u = Q ∩ 𝓞 L` of the fixed field `L` of `U` is unramified over `𝓞 F`, in
the sense `e(u/v) = 1`. -/
theorem inertiaGroup_le_iff_ramificationIdx_eq_one :
    inertiaGroup F Q ≤ U ↔
      (Q.comap (ringOfIntegersToIntegralClosure (IntermediateField.fixedField U) :
          𝓞 (IntermediateField.fixedField U) →+* _)).ramificationIdx
        (𝓞 F) = 1 := by
  rw [← relIndex_inertiaGroup_eq_ramificationIdx hU, Subgroup.relIndex_eq_one]

/-- **Decomposition in an open subgroup.** The decomposition group `D_Q` lies in an open subgroup
`U ≤ G_F` exactly when the prime `u = Q ∩ 𝓞 L` of the fixed field `L` of `U` has ramification
index and inertia degree `1` over `𝓞 F`. -/
theorem decompositionGroup_le_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one :
    decompositionGroup F Q ≤ U ↔
      (Q.comap (ringOfIntegersToIntegralClosure (IntermediateField.fixedField U) :
          𝓞 (IntermediateField.fixedField U) →+* _)).ramificationIdx
          (𝓞 F) = 1 ∧
        (Q.comap (ringOfIntegersToIntegralClosure (IntermediateField.fixedField U) :
          𝓞 (IntermediateField.fixedField U) →+* _)).inertiaDeg
          (𝓞 F) = 1 := by
  rw [← mul_eq_one, ← relIndex_decompositionGroup_eq_ramificationIdx_mul_inertiaDeg hU,
    Subgroup.relIndex_eq_one]

/-- **Residue fields under a decomposition group.** If the decomposition group at a nonzero prime
`Q` of `O` lies in an open subgroup `U ≤ G_F` with fixed field `L`, then the residue fields of `L`
at `u = Q ∩ 𝓞 L` and of `F` at `v = Q ∩ 𝓞 F` have the same number of elements: `q_u = q_v`. -/
theorem natCard_quotient_eq_of_decompositionGroup_le (hQ : Q ≠ ⊥)
    (hD : decompositionGroup F Q ≤ U) :
    Nat.card (𝓞 (IntermediateField.fixedField U) ⧸
        Q.comap (ringOfIntegersToIntegralClosure (IntermediateField.fixedField U) :
          𝓞 (IntermediateField.fixedField U) →+* _)) =
      Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) := by
  set L := IntermediateField.fixedField U
  have := finiteDimensional_fixedField hU
  have : NumberField L := .of_module_finite F L
  set u := Q.comap (ringOfIntegersToIntegralClosure L : 𝓞 L →+* _) with hu_def
  have hf := ((decompositionGroup_le_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one hU Q).1 hD).2
  have hv : Q.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hQ
  have : u.LiesOver (Q.under (𝓞 F)) := ⟨by
    ext x
    simp only [hu_def, Ideal.under, Ideal.mem_comap, RingHom.coe_coe, AlgHom.commutes]⟩
  have hu : u ≠ ⊥ := fun h ↦ hv <| by
    rw [Ideal.over_def u (Q.under (𝓞 F)), h, Ideal.under_bot]
  have : Finite (𝓞 L ⧸ u) := Ideal.finiteQuotientOfFreeOfNeBot u hu
  have h := Ideal.cardQuot_pow_inertiaDeg_of_finite (Q.under (𝓞 F)) u
  rw [hf, pow_one, Submodule.cardQuot_apply, Submodule.cardQuot_apply] at h
  exact h.symm

end TauCeti.GaloisRep
