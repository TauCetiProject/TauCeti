/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Cycle.Basic

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Induction
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Quotient.Prod
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Splittings and the saturation index of a null cycle

* `TauCeti.IntegralLattice.NullCycle.saturationIndex_sq_dvd`: `s² ∣ n` for any primitive null
  cycle in an integral lattice.
* `TauCeti.IntegralLattice.NullCycle.Splitting.saturationIndex_eq_relIndex`: `s` equals the
  relative index of `M ∩ Eₑ` in its saturation inside `Eₑ`.
* `TauCeti.IntegralLattice.cycle_classes_independent_and_saturation_index_sq_dvd`: standalone
  theorem for `LinearIndependent ℤ D ∧ s² ∣ n` in a unimodular lattice.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981).
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560.
-/

public section

open Finset Module Submodule
open scoped TensorProduct

namespace TauCeti

namespace IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

namespace NullCycle

variable {L : IntegralLattice V} {n : ℕ} [NeZero n] (C : NullCycle L n)

/-! ## Splitting vector `e` and orthogonal complement `Eₑ` -/

/-- A splitting vector `e ∈ L` for a null cycle `C`, satisfying `δ · e = 1`. -/
@[ext]
structure Splitting (C : NullCycle L n) where
  /-- The splitting vector `e ∈ L`. -/
  e : L
  /-- The normalization `δ · e = 1`. -/
  integralForm_delta_e : L.integralForm C.delta e = 1

attribute [simp] Splitting.integralForm_delta_e

/-- Every null cycle in a unimodular lattice admits a splitting vector `e ∈ L` with
`δ · e = 1`. -/
theorem exists_splitting (hL : L.IsUnimodular) : Nonempty C.Splitting := by
  obtain ⟨e, he⟩ := hL.exists_integralForm_eq_one C.isPrimitive_delta
  exact ⟨⟨e, he⟩⟩

namespace Splitting

variable {C : NullCycle L n} (S : C.Splitting)

/-- Normalization `e · δ = 1` of a splitting vector. -/
@[simp]
theorem integralForm_e_delta : L.integralForm S.e C.delta = 1 :=
  (L.isSymm_integralForm.eq _ _).trans S.integralForm_delta_e

/-- The orthogonal complement `Eₑ = (ℤe + ℤδ)^⊥` inside `L`. -/
noncomputable def perp : Submodule ℤ L :=
  L.integralForm.orthogonal (Submodule.span ℤ {C.delta, S.e})

/-- `Splitting.perp` is the orthogonal complement of `ℤδ + ℤe` under `L.integralForm`. -/
theorem perp_def : S.perp = L.integralForm.orthogonal (Submodule.span ℤ {C.delta, S.e}) := (rfl)

@[simp]
theorem mem_perp_iff {x : L} :
    x ∈ S.perp ↔ L.integralForm C.delta x = 0 ∧ L.integralForm S.e x = 0 :=
  LinearMap.BilinForm.mem_orthogonal_span_pair_iff

theorem perp_le_deltaOrth : S.perp ≤ C.deltaOrth :=
  fun _ hx ↦ C.mem_deltaOrth_iff.mpr (S.mem_perp_iff.mp hx).1

/-- The plane `ℤδ + ℤe` is complementary to its orthogonal complement `Eₑ`. -/
theorem isCompl_span_pair_perp : IsCompl (Submodule.span ℤ {C.delta, S.e}) S.perp :=
  L.isCompl_span_pair_orthogonal C.integralForm_delta_delta S.integralForm_delta_e

/-- The canonical projection `L → Eₑ` along `ℤe + ℤδ`. -/
noncomputable def projPerp : L →ₗ[ℤ] S.perp :=
  S.perp.projectionOnto (Submodule.span ℤ {C.delta, S.e}) S.isCompl_span_pair_perp.symm

/-- `Splitting.projPerp` is the projection onto `Eₑ` along the complementary plane `ℤδ + ℤe`. -/
theorem projPerp_def :
    S.projPerp =
      S.perp.projectionOnto (Submodule.span ℤ {C.delta, S.e}) S.isCompl_span_pair_perp.symm :=
  (rfl)

theorem coe_projPerp (x : L) :
    (S.projPerp x : L) = x - L.integralForm C.delta x • S.e -
      (L.integralForm S.e x - L.integralNorm S.e * L.integralForm C.delta x) • C.delta :=
  L.coe_projectionOnto_orthogonal_span_pair C.integralForm_delta_delta S.integralForm_delta_e x

/-- Decomposition of any vector `x ∈ L` along `e`, `δ`, and `Eₑ`. -/
theorem eq_add_projPerp (x : L) :
    x = L.integralForm C.delta x • S.e +
      (L.integralForm S.e x - L.integralNorm S.e * L.integralForm C.delta x) • C.delta +
      S.projPerp x := by
  rw [S.coe_projPerp]; abel

@[simp]
theorem projPerp_of_mem_perp (y : S.perp) : S.projPerp y = y :=
  Submodule.projectionOnto_apply_left S.isCompl_span_pair_perp.symm y

theorem projPerp_of_mem_deltaOrth (x : C.deltaOrth) :
    (S.projPerp x : L) = x - L.integralForm S.e x • C.delta := by
  simp only [S.coe_projPerp, C.mem_deltaOrth_iff.mp x.property, zero_smul, sub_zero, mul_zero]

@[simp]
theorem projPerp_delta : S.projPerp C.delta = 0 :=
  Submodule.projectionOnto_apply_of_mem_right S.isCompl_span_pair_perp.symm
    (subset_span (by simp))

@[simp]
theorem projPerp_e : S.projPerp S.e = 0 :=
  Submodule.projectionOnto_apply_of_mem_right S.isCompl_span_pair_perp.symm
    (subset_span (by simp))

theorem isUnimodular_restrict_perp (hL : L.IsUnimodular) : (L.restrict S.perp).IsUnimodular :=
  L.isUnimodular_restrict_orthogonal_span_pair C.integralForm_delta_delta S.integralForm_delta_e hL

/-- The canonical isometry from the radical quotient `ambientQuot` of `δ^⊥` onto `Eₑ` induced by
a splitting `e · δ = 1` when `L` is nondegenerate. -/
noncomputable def ambientIsometry [L.IsNondegenerate] :
    Isometry C.ambientQuot (L.restrict S.perp) :=
  L.isotropicRadicalQuotientIsometry C.integralForm_delta_delta S.integralForm_delta_e

@[simp]
theorem ambientIsometry_carrierEquiv_symm_apply [L.IsNondegenerate] (y : S.perp) :
    (S.ambientIsometry).carrierEquiv.symm (L.restrictCarrierEquiv S.perp y) =
      C.toAmbientQuot ⟨y, S.perp_le_deltaOrth y.property⟩ := by
  rw [toAmbientQuot_def]
  exact L.isotropicRadicalQuotientIsometry_carrierEquiv_symm_apply
    C.integralForm_delta_delta S.integralForm_delta_e y

@[simp]
theorem ambientIsometry_carrierEquiv_toAmbientQuot [L.IsNondegenerate] (x : C.deltaOrth) :
    (S.ambientIsometry).carrierEquiv (C.toAmbientQuot x) =
      L.restrictCarrierEquiv S.perp (S.projPerp x) := by
  rw [toAmbientQuot_def, projPerp_def]
  exact L.isotropicRadicalQuotientIsometry_carrierEquiv_apply
    C.integralForm_delta_delta S.integralForm_delta_e x

/-- The intersection `M₀ = M ∩ Eₑ` inside `Eₑ`. -/
noncomputable def spanPerp : Submodule ℤ S.perp :=
  C.span.comap S.perp.subtype

/-- `Splitting.spanPerp` is the preimage of `C.span` in `S.perp`. -/
theorem spanPerp_def : S.spanPerp = C.span.comap S.perp.subtype := (rfl)

@[simp]
theorem mem_spanPerp_iff {x : S.perp} : x ∈ S.spanPerp ↔ (x : L) ∈ C.span :=
  Iff.rfl

/-- Projecting a vector of the cycle span `M` onto `Eₑ` lands in `M₀ = M ∩ Eₑ`. -/
theorem projPerp_mem_spanPerp {u : L} (hu : u ∈ C.span) : S.projPerp u ∈ S.spanPerp := by
  rw [mem_spanPerp_iff, S.projPerp_of_mem_deltaOrth ⟨u, C.span_le_deltaOrth hu⟩]
  exact sub_mem hu (smul_mem _ _ C.delta_mem_span)

private theorem mem_span_delta_iff_of_mem_span_pair {z : L}
    (hz : z ∈ Submodule.span ℤ {C.delta, S.e}) :
    L.integralForm C.delta z = 0 ↔ z ∈ ℤ ∙ C.delta := by
  constructor
  · intro hfz
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz
    have hb0 : b = 0 := by
      have := congrArg (L.integralForm C.delta) hab
      simpa [hfz] using this
    exact Submodule.mem_span_singleton.mpr ⟨a, by simpa [hb0] using hab⟩
  · intro hzd
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hzd
    simp [← ha]

private noncomputable def planeDeltaMap : Submodule.span ℤ {C.delta, S.e} →ₗ[ℤ] ℤ :=
  (L.integralForm C.delta).comp (Submodule.span ℤ {C.delta, S.e}).subtype

private theorem planeDeltaMap_apply (z : Submodule.span ℤ {C.delta, S.e}) :
    S.planeDeltaMap z = L.integralForm C.delta z := rfl

private theorem planeDeltaMap_surjective : Function.Surjective S.planeDeltaMap :=
  fun a ↦ ⟨a • ⟨S.e, subset_span (by simp)⟩, by simp [planeDeltaMap_apply]⟩

private noncomputable def planeDeltaEquiv :
    (Submodule.span ℤ {C.delta, S.e} ⧸
      (ℤ ∙ (⟨C.delta, subset_span (by simp)⟩ : Submodule.span ℤ {C.delta, S.e}))) ≃ₗ[ℤ] ℤ :=
  let P := Submodule.span ℤ {C.delta, S.e}
  let d : P := ⟨C.delta, subset_span (by simp)⟩
  have hker : LinearMap.ker S.planeDeltaMap = ℤ ∙ d := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, S.planeDeltaMap_apply,
      S.mem_span_delta_iff_of_mem_span_pair hz]
    simp only [Submodule.mem_span_singleton, Subtype.ext_iff, Submodule.coe_smul]
    -- The subtype element d has underlying vector C.delta by construction.
    rfl
  (Submodule.quotEquivOfEq (ℤ ∙ d) (LinearMap.ker S.planeDeltaMap) hker.symm).trans
    (S.planeDeltaMap.quotKerEquivOfSurjective S.planeDeltaMap_surjective)

private theorem planeDeltaEquiv_mk (z : Submodule.span ℤ {C.delta, S.e}) :
    S.planeDeltaEquiv (Submodule.Quotient.mk z) = L.integralForm C.delta z := by
  dsimp only [planeDeltaEquiv]
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rw [LinearMap.quotKerEquivOfSurjective_apply_mk, planeDeltaMap_apply]

private theorem span_map_prodEquivOfIsCompl_symm :
    let P := Submodule.span ℤ {C.delta, S.e}
    let e : (S.perp × P) ≃ₗ[ℤ] L :=
      Submodule.prodEquivOfIsCompl S.perp P S.isCompl_span_pair_perp.symm
    C.span.map e.symm.toLinearMap =
      S.spanPerp.prod (ℤ ∙ (⟨C.delta, subset_span (by simp)⟩ : P)) := by
  intro P e
  ext ⟨y, z⟩
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_prod, mem_spanPerp_iff,
    Submodule.mem_span_singleton]
  have he : (e (y, z) : L) = (y : L) + (z : L) :=
    Submodule.coe_prodEquivOfIsCompl' S.perp P S.isCompl_span_pair_perp.symm (y, z)
  rw [he]
  constructor
  · intro hyz
    have hfz : L.integralForm C.delta (z : L) = 0 := by
      have hy0 : L.integralForm C.delta (y : L) = 0 := (S.mem_perp_iff.mp y.property).1
      have hyz0 := C.mem_deltaOrth_iff.mp (C.span_le_deltaOrth hyz)
      rwa [map_add, hy0, zero_add] at hyz0
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      ((S.mem_span_delta_iff_of_mem_span_pair z.property).mp hfz)
    refine ⟨?_, a, Subtype.ext ha⟩
    have hy : (y : L) = ((y : L) + (z : L)) - a • C.delta := by rw [← ha]; abel
    rw [hy]
    exact sub_mem hyz (smul_mem _ _ C.delta_mem_span)
  · rintro ⟨hy, a, ha⟩
    have hza : (z : L) = a • C.delta := congrArg Subtype.val ha.symm
    rw [hza]
    exact add_mem hy (smul_mem _ _ C.delta_mem_span)

/-- The splitting decomposes `L / M` as `(Eₑ / M₀) × ℤ`. -/
noncomputable def quotEquivProd : (L ⧸ C.span) ≃ₗ[ℤ] (S.perp ⧸ S.spanPerp) × ℤ :=
  let P := Submodule.span ℤ {C.delta, S.e}
  let e : (S.perp × P) ≃ₗ[ℤ] L :=
    Submodule.prodEquivOfIsCompl S.perp P S.isCompl_span_pair_perp.symm
  ((Submodule.Quotient.equiv C.span _ e.symm S.span_map_prodEquivOfIsCompl_symm).trans
    (Submodule.quotientProdEquiv S.spanPerp _)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℤ _) S.planeDeltaEquiv)

@[simp]
theorem quotEquivProd_mk (x : L) :
    S.quotEquivProd (Submodule.Quotient.mk x) =
      (S.spanPerp.mkQ (S.projPerp x), L.integralForm C.delta x) := by
  let P := Submodule.span ℤ {C.delta, S.e}
  let e : (S.perp × P) ≃ₗ[ℤ] L :=
    Submodule.prodEquivOfIsCompl S.perp P S.isCompl_span_pair_perp.symm
  have h1 : (e.symm x).1 = S.projPerp x := by
    simpa only [e, P, projPerp] using
      congrArg Prod.fst (Submodule.prodEquivOfIsCompl_symm_apply S.isCompl_span_pair_perp.symm x)
  have h2 : L.integralForm C.delta (e.symm x).2 = L.integralForm C.delta x := by
    have hx : (x : L) = ((e.symm x).1 : L) + ((e.symm x).2 : L) := by
      rw [← Submodule.coe_prodEquivOfIsCompl' S.perp P S.isCompl_span_pair_perp.symm (e.symm x)]
      exact (e.apply_symm_apply x).symm
    have hy0 : L.integralForm C.delta ((e.symm x).1 : L) = 0 :=
      (S.mem_perp_iff.mp (e.symm x).1.property).1
    conv_rhs => rw [hx, map_add, hy0, zero_add]
  dsimp only [quotEquivProd]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap, Submodule.quotientProdEquiv_apply_mk,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, h1]
  refine Prod.ext (Submodule.mkQ_apply _ _).symm ?_
  rw [planeDeltaEquiv_mk]
  exact h2

@[simp]
theorem quotEquivProd_symm_apply (y : S.perp) (a : ℤ) :
    S.quotEquivProd.symm (Submodule.Quotient.mk y, a) =
      Submodule.Quotient.mk ((y : L) + a • S.e) := by
  apply S.quotEquivProd.injective
  rw [S.quotEquivProd.apply_symm_apply, S.quotEquivProd_mk]
  ext
  · simp [S.projPerp_of_mem_perp]
  · simp [(S.mem_perp_iff.mp y.property).1]

/-- The torsion submodule of `L / M` is isomorphic to that of `Eₑ / M₀`. -/
noncomputable def torsionQuotEquiv :
    Submodule.torsion ℤ (L ⧸ C.span) ≃ₗ[ℤ] Submodule.torsion ℤ (S.perp ⧸ S.spanPerp) :=
  S.quotEquivProd.torsionEquivOfProdRight

/-- `torsionQuotEquiv` takes a torsion class in `L / M` to the first component of
`quotEquivProd`. -/
@[simp]
theorem coe_torsionQuotEquiv_apply (x : Submodule.torsion ℤ (L ⧸ C.span)) :
    (S.torsionQuotEquiv x : S.perp ⧸ S.spanPerp) = (S.quotEquivProd x).1 :=
  LinearEquiv.coe_torsionEquivOfProdRight_apply S.quotEquivProd x

/-- The inverse of `torsionQuotEquiv` embeds a torsion class of `Eₑ / M₀` into `L / M` via
`quotEquivProd.symm (y, 0)`. -/
@[simp]
theorem coe_torsionQuotEquiv_symm_apply (y : Submodule.torsion ℤ (S.perp ⧸ S.spanPerp)) :
    (S.torsionQuotEquiv.symm y : L ⧸ C.span) = S.quotEquivProd.symm (y, 0) :=
  LinearEquiv.coe_torsionEquivOfProdRight_symm_apply S.quotEquivProd y

/-- The saturation index `s = |(L / M)_tors|` equals `|(Eₑ / M₀)_tors|`. -/
theorem saturationIndex_eq :
    C.saturationIndex = Nat.card (Submodule.torsion ℤ (S.perp ⧸ S.spanPerp)) :=
  C.saturationIndex_def.trans (Nat.card_congr S.torsionQuotEquiv.toEquiv)

/-- The saturation index `s = |(L / M)_tors|` equals the relative index of `M₀ = M ∩ Eₑ` in its
saturation inside `Eₑ`. -/
theorem saturationIndex_eq_relIndex :
    C.saturationIndex =
      S.spanPerp.toAddSubgroup.relIndex
        (Submodule.saturation (nonZeroDivisors ℤ) S.spanPerp).toAddSubgroup := by
  rw [S.saturationIndex_eq, ← Submodule.cardQuot_comap_subtype, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Submodule.saturationQuotEquivTorsion' S.spanPerp
    (nonZeroDivisors ℤ)).toEquiv).symm

/-- The canonical isometry `M / ℤδ ≅ M₀ = M ∩ Eₑ`. -/
noncomputable def spanPerpIsometry :
    Isometry C.spanQuot (L.restrict (S.spanPerp.map S.perp.subtype)) :=
  restrictRadicalQuotientIsometry (Submodule.map_le_iff_le_comap.mpr le_rfl)
    (L.isCompl_comap_ker_restrictRadicalQuotientMap C.delta_mem_span
      (by simpa only [toSpanQuot_def] using C.toSpanQuot_eq_zero_iff)
      (S.spanPerp.map S.perp.subtype) (L.integralForm S.e)
      S.integralForm_e_delta (fun _ ⟨y, _, hyx⟩ ↦ hyx ▸ (S.mem_perp_iff.mp y.property).2)
      (fun u ↦ ⟨S.projPerp u, S.projPerp_mem_spanPerp u.property,
        S.projPerp_of_mem_deltaOrth ⟨u, C.span_le_deltaOrth u.property⟩⟩))

@[simp]
theorem spanPerpIsometry_carrierEquiv_symm_apply (y : S.spanPerp) :
    S.spanPerpIsometry.carrierEquiv.symm
        (L.restrictCarrierEquiv (S.spanPerp.map S.perp.subtype)
          ⟨(y : L), Submodule.mem_map_of_mem y.property⟩) =
      C.toSpanQuot ⟨(y : L), S.mem_spanPerp_iff.mp y.property⟩ := by
  rw [spanPerpIsometry, restrictRadicalQuotientIsometry_carrierEquiv_symm_apply, toSpanQuot_def]
  exact congrArg _ (Subtype.ext (Submodule.coe_inclusion _ _))

@[simp]
theorem spanPerpIsometry_carrierEquiv_toSpanQuot (u : C.span) :
    S.spanPerpIsometry.carrierEquiv (C.toSpanQuot u) =
      L.restrictCarrierEquiv (S.spanPerp.map S.perp.subtype)
        ⟨(S.projPerp u : L), S.projPerp u, S.projPerp_mem_spanPerp u.property, rfl⟩ := by
  have hu_span : (S.projPerp u : L) ∈ C.span := S.projPerp_mem_spanPerp u.property
  apply S.spanPerpIsometry.carrierEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hsymm := S.spanPerpIsometry_carrierEquiv_symm_apply
    ⟨S.projPerp u, hu_span⟩
  rw [hsymm]
  have huv : (⟨(S.projPerp u : L), hu_span⟩ : C.span) =
      u - L.integralForm S.e u • ⟨C.delta, C.delta_mem_span⟩ :=
    Subtype.ext (S.projPerp_of_mem_deltaOrth ⟨u, C.span_le_deltaOrth u.property⟩)
  rw [huv, map_sub, map_zsmul, C.toSpanQuot_delta, smul_zero, sub_zero]

end Splitting

/-- **The radical quotient `ambientQuot` of `δ^⊥` is unimodular when `L` is unimodular.** -/
theorem ambientQuot_isUnimodular (hL : L.IsUnimodular) : C.ambientQuot.IsUnimodular :=
  L.isUnimodular_radicalQuotient_restrict_orthogonal hL C.integralForm_delta_delta
    C.isPrimitive_delta

/-- **The radical quotient `ambientQuot` of `δ^⊥` is even whenever `L` has even norm on `δ^⊥`.** -/
theorem ambientQuot_isEven (heven : ∀ x : C.deltaOrth, Even (L.integralNorm x)) :
    C.ambientQuot.IsEven :=
  ((isEven_restrict_iff L C.deltaOrth).mpr heven).radicalQuotient

/-- When `L` is nondegenerate, the kernel of `δ^⊥ → ambientQuot` is `ℤδ` (so `ambientQuot`
identifies with `δ^⊥ / ℤδ`). -/
@[simp]
theorem toAmbientQuot_eq_zero_iff [L.IsNondegenerate] (x : C.deltaOrth) :
    C.toAmbientQuot x = 0 ↔ (x : L) ∈ ℤ ∙ C.delta := by
  rw [toAmbientQuot_def]
  exact L.restrictRadicalQuotientMap_orthogonal_eq_zero_iff C.isPrimitive_delta x

private theorem card_torsion_inf_ker_eq (φ : L →ₗ[ℤ] ℤ) (hφ : φ C.delta = 1) :
    Nat.card (Submodule.torsion ℤ (L ⧸ (C.span ⊓ LinearMap.ker φ))) = C.saturationIndex := by
  let g : L →ₗ[ℤ] (L ⧸ C.span) × ℤ := C.span.mkQ.prod φ
  have hker : LinearMap.ker g = C.span ⊓ LinearMap.ker φ := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ]
  have hsurj : Function.Surjective g := by
    rintro ⟨q, a⟩
    obtain ⟨x, rfl⟩ := C.span.mkQ_surjective q
    refine ⟨x + (a - φ x) • C.delta, Prod.ext ?_ ?_⟩
    · simp [g, (Submodule.Quotient.mk_eq_zero C.span).mpr (smul_mem _ _ C.delta_mem_span)]
    · simp [g, hφ]
  let e : (L ⧸ (C.span ⊓ LinearMap.ker φ)) ≃ₗ[ℤ] (L ⧸ C.span) × ℤ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)
  exact (Nat.card_congr e.torsionEquivOfProdRight.toEquiv).trans C.saturationIndex_def.symm

private theorem discriminant_restrict_inf_ker_eq (φ : L →ₗ[ℤ] ℤ) (hφ : φ C.delta = 1) :
    (L.restrict (C.span ⊓ LinearMap.ker φ)).discriminant = n := by
  have hP := L.isCompl_comap_ker_restrictRadicalQuotientMap C.delta_mem_span
      (by simpa only [toSpanQuot_def] using C.toSpanQuot_eq_zero_iff)
      (C.span ⊓ LinearMap.ker φ) φ hφ inf_le_right
    fun u ↦ ⟨sub_mem u.property (smul_mem _ _ C.delta_mem_span), by simp [hφ]⟩
  rw [← (restrictRadicalQuotientIsometry inf_le_left hP).discriminant_eq, C.discriminant_spanQuot]

/-- For any primitive null cycle, the square of the saturation index divides the cycle length. -/
theorem saturationIndex_sq_dvd : C.saturationIndex ^ 2 ∣ n := by
  obtain ⟨φ, hφ⟩ := isPrimitive_def.mp C.isPrimitive_delta
  have hcard := C.card_torsion_inf_ker_eq φ hφ
  have hdisc := C.discriminant_restrict_inf_ker_eq φ hφ
  have hdvd := card_torsion_sq_dvd_discriminant_restrict L (C.span ⊓ LinearMap.ker φ)
  rwa [hcard, hdisc] at hdvd

/-- For any primitive null cycle, the saturation index divides the cycle length. -/
theorem saturationIndex_dvd : C.saturationIndex ∣ n :=
  dvd_trans (dvd_pow_self _ (by norm_num)) C.saturationIndex_sq_dvd

end NullCycle

/-- **Linear independence and `s² ∣ n` for a primitive null cycle in a unimodular lattice.** -/
theorem cycle_classes_independent_and_saturation_index_sq_dvd
    (L : IntegralLattice V) (_hL : L.IsUnimodular)
    (n : ℕ) [NeZero n] (D : ZMod n → L)
    (hD : ∀ i j, L (D i) (D j) = (-2 : ℚ) * (if i = j then 1 else 0)
      + (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (hprim : ∀ (k : ℤ) (y : L), (∑ i, D i) = k • y → IsUnit k) :
    let M := Submodule.span ℤ (Set.range D)
    let s := Nat.card (Submodule.torsion ℤ (L ⧸ M))
    LinearIndependent ℤ D ∧ s ^ 2 ∣ n :=
  let C := NullCycle.ofFormEq L n D hD hprim
  have hC : (C : ZMod n → L) = D := funext (NullCycle.ofFormEq_apply _ _ _)
  ⟨hC ▸ C.linearIndependent, by
    rw [← hC, ← C.span_def, ← C.saturationIndex_def]
    exact C.saturationIndex_sq_dvd⟩

/-- Nontrivial `1`-cycle witness in the hyperbolic plane `U`. -/
noncomputable def hyperbolicPlaneNullCycleOne : NullCycle hyperbolicPlane 1 where
  toFun _ := hyperbolicPlaneBasis 0
  integralForm_toFun i j := by
    have h0 := congrFun (congrFun gramMatrix_hyperbolicPlaneBasis 0) 0
    simp only [gramMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero] at h0
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Subsingleton.elim (0 + 1 : ZMod 1) 0, Subsingleton.elim (0 - 1 : ZMod 1) 0]; simp [h0]
  isPrimitive_sum := by simpa using hyperbolicPlaneBasis.isPrimitive 0

/-- The single component of the hyperbolic plane cycle is its first basis vector. -/
@[simp]
theorem hyperbolicPlaneNullCycleOne_apply (i : ZMod 1) :
    hyperbolicPlaneNullCycleOne i = hyperbolicPlaneBasis 0 :=
  (rfl)

end IntegralLattice

end TauCeti
