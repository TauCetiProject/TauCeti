/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.IntegralLattice.Index
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Orthogonal complements and saturation of integral sublattices

For an integral lattice `L` and a submodule `S ≤ L`, the rational span of the orthogonal
complement `S^⊥` inside `L` equals the rational orthogonal complement of `ℚ ⊗ S`. When `L` is
nondegenerate:

* `L.restrict S^⊥` is nondegenerate if and only if `L.restrict S` is nondegenerate;
* the double orthogonal `S^⊥⊥` is the saturation of `S` in `L`, i.e., the set of vectors
  `w ∈ L` such that `k • w ∈ S` for some nonzero integer `k`;
* the quotient `S^⊥⊥ / S` identifies with the torsion submodule `Tor(L / S)`;
* for any finite-index sublattice `N ≤ S`,
  `disc(L.restrict S) * [S : N]² = disc(L.restrict N)`, specializing to
  `disc(L.restrict S^⊥⊥) * #Tor(L / S)² = disc(L.restrict S)`.

## Main results

* `TauCeti.IntegralLattice.range_restrictMap_orthogonal`: rational span of `S^⊥` equals `(ℚ ⊗ S)^⊥`.
* `TauCeti.IntegralLattice.isNondegenerate_restrict_orthogonal_iff`: `S^⊥` is nondegenerate iff
  `S` is nondegenerate.
* `TauCeti.IntegralLattice.disjoint_orthogonal_of_restrict_isNondegenerate`: a nondegenerate
  sublattice is disjoint from its orthogonal complement.
* `TauCeti.IntegralLattice.mem_orthogonal_orthogonal_iff`: `w ∈ S^⊥⊥ ↔ ∃ k ≠ 0, k • w ∈ S`.
* `TauCeti.IntegralLattice.natCard_orthogonal_orthogonal_quotient_eq_natCard_torsion`:
  `#(S^⊥⊥ / S) = #Tor(L / S)`.
* `TauCeti.IntegralLattice.discriminant_restrict_mul_natCard_quotient_sq`:
  `disc(S) * [S : N]² = disc(N)` for a finite-index sublattice `N ≤ S`.
* `TauCeti.IntegralLattice.discriminant_restrict_orthogonal_orthogonal_mul_sq`:
  `disc(S^⊥⊥) * #(S^⊥⊥ / S)² = disc(S)`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4–1.5.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The rational image of `S^⊥` equals the orthogonal complement of the rational image of `S`. -/
theorem range_restrictMap_orthogonal (L : IntegralLattice V) (S : Submodule ℤ L) :
    LinearMap.range (L.restrictMap (L.integralForm.orthogonal S)) =
      L.form.orthogonal (LinearMap.range (L.restrictMap S)) := by
  apply le_antisymm
  · rw [L.range_restrictMap, L.range_restrictMap, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span]
    rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.subtype_apply, Submodule.subtype_apply, ← L.integralForm_cast y x,
      hx y hy, Int.cast_zero]
  · intro v hv
    obtain ⟨k, hk, hkv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ
      L.carrier Submodule.IsFullLattice.span_eq_top v
    have hkvR : (⟨(k : ℤ) • v, hkv⟩ : L) ∈ L.integralForm.orthogonal S := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro m hm
      apply Int.cast_injective (α := ℚ)
      have hcoe : ((⟨(k : ℤ) • v, hkv⟩ : L) : V) = (k : ℚ) • v :=
        (Int.cast_smul_eq_zsmul ℚ k v).symm
      rw [L.integralForm_cast, Int.cast_zero, hcoe, map_smul, smul_eq_mul]
      have hm_range : (m.val : V) ∈ LinearMap.range (L.restrictMap S) :=
        ⟨1 ⊗ₜ[ℤ] ⟨m, hm⟩, by simp [restrictMap_tmul]⟩
      rw [LinearMap.BilinForm.mem_orthogonal_iff.mp hv (m.val : V) hm_range, mul_zero]
    refine ⟨(k : ℚ)⁻¹ ⊗ₜ[ℤ] ⟨⟨(k : ℤ) • v, hkv⟩, hkvR⟩, ?_⟩
    rw [restrictMap_tmul, Submodule.coe_mk, ← Int.cast_smul_eq_zsmul ℚ,
      inv_smul_smul₀ (Int.cast_ne_zero.mpr hk)]

/-- The restriction of `L.form` to `LinearMap.range (L.restrictMap S)` is nondegenerate if and
only if `L.restrict S` is nondegenerate. -/
theorem nondegenerate_form_restrict_range_restrictMap_iff (L : IntegralLattice V)
    (S : Submodule ℤ L) :
    (L.form.restrict (LinearMap.range (L.restrictMap S))).Nondegenerate ↔
      (L.restrict S).IsNondegenerate := by
  have hleft : (L.form.restrict (LinearMap.range (L.restrictMap S))).SeparatingLeft ↔
      (L.restrict S).form.SeparatingLeft := by
    constructor
    · intro h a ha
      refine L.restrictMap_injective S ?_
      rw [map_zero]
      have h0 : (⟨L.restrictMap S a, ⟨a, rfl⟩⟩ : LinearMap.range (L.restrictMap S)) = 0 :=
        h _ fun w ↦ by
          obtain ⟨b, hb⟩ := w.property
          simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
          rw [← hb, L.form_restrictMap]
          exact ha b
      exact congrArg Subtype.val h0
    · intro h ⟨_, a, rfl⟩ ha
      have ha0 : a = 0 := h a fun b ↦ by
        have hb := ha ⟨L.restrictMap S b, LinearMap.mem_range_self _ b⟩
        simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at hb
        rw [L.form_restrictMap] at hb
        exact hb
      have h0 : L.restrictMap S a = 0 := by rw [ha0, map_zero]
      exact Subtype.ext h0
  exact ⟨fun h ↦ ⟨⟨hleft.mp h.1, fun y hy ↦ hleft.mp h.1 y fun x ↦
      ((L.restrict S).isSymm.eq y x).trans (hy x)⟩⟩,
    fun h ↦ ⟨hleft.mpr h.nondegenerate.1, fun y hy ↦ hleft.mpr h.nondegenerate.1 y fun x ↦
      (L.isSymm.restrict _ |>.eq y x).trans (hy x)⟩⟩

/-- When `L` is nondegenerate, `S^⊥` has nondegenerate restriction if and only if `S` does. -/
theorem isNondegenerate_restrict_orthogonal_iff (L : IntegralLattice V) [L.IsNondegenerate]
    (S : Submodule ℤ L) :
    (L.restrict (L.integralForm.orthogonal S)).IsNondegenerate ↔
      (L.restrict S).IsNondegenerate := by
  have := L.finiteDimensional
  rw [← L.nondegenerate_form_restrict_range_restrictMap_iff (L.integralForm.orthogonal S),
    L.range_restrictMap_orthogonal S,
    L.form.restrict_orthogonal_nondegenerate_iff L.form_nondegenerate L.isSymm.isRefl,
    L.nondegenerate_form_restrict_range_restrictMap_iff S]

/-- A sublattice with nondegenerate restriction is disjoint from its orthogonal complement. -/
theorem disjoint_orthogonal_of_restrict_isNondegenerate (L : IntegralLattice V)
    (S : Submodule ℤ L) [(L.restrict S).IsNondegenerate] :
    Disjoint S (L.integralForm.orthogonal S) := by
  rw [Submodule.disjoint_def]
  intro w hwS hwO
  have hnd := (nondegenerate_integralForm_iff (L.restrict S)).mpr
    (L.restrict S).form_nondegenerate
  have hw0 : L.restrictCarrierEquiv S ⟨w, hwS⟩ = 0 := hnd.1 _ fun y ↦ by
    obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv S).surjective y
    rw [integralForm_restrictCarrierEquiv]
    exact (L.isSymm_integralForm.eq w y'.val).trans (hwO y'.val y'.property)
  exact Subtype.ext_iff.mp ((L.restrictCarrierEquiv S).map_eq_zero_iff.mp hw0)

/-- In a nondegenerate lattice, the double orthogonal `S^⊥⊥` is the saturation of `S`: a vector
`w ∈ L` lies in `S^⊥⊥` if and only if some nonzero integer multiple of `w` lies in `S`. -/
theorem mem_orthogonal_orthogonal_iff (L : IntegralLattice V) [L.IsNondegenerate]
    (S : Submodule ℤ L) (w : L) :
    w ∈ L.integralForm.orthogonal (L.integralForm.orthogonal S) ↔
      ∃ k : ℤ, k ≠ 0 ∧ k • w ∈ S := by
  have := L.finiteDimensional
  constructor
  · intro hw
    have hw_orth : (w : V) ∈ L.form.orthogonal
        (LinearMap.range (L.restrictMap (L.integralForm.orthogonal S))) := by
      rw [L.range_restrictMap, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span]
      rintro _ ⟨r, hr, rfl⟩
      rw [Submodule.subtype_apply, ← L.integralForm_cast r w, hw r hr, Int.cast_zero]
    rw [L.range_restrictMap_orthogonal S,
      L.form.orthogonal_orthogonal L.form_nondegenerate L.isSymm.isRefl,
      LinearMap.mem_range] at hw_orth
    obtain ⟨b, hb⟩ := hw_orth
    obtain ⟨k, hk, m, hm⟩ := L.exists_ne_zero_smul_restrictMap_eq S b
    have hkw : k • w = m.val := Subtype.ext <| by
      rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℚ k (w : V), ← hb, hm]
    exact ⟨k, hk, hkw.symm ▸ m.property⟩
  · rintro ⟨k, hk, hkm⟩ r hr
    have hmul : k * L.integralForm r w = 0 := by
      rw [← smul_eq_mul, ← map_zsmul, L.isSymm_integralForm.eq, hr (k • w) hkm]
    exact (mul_eq_zero.mp hmul).resolve_left hk

/-- Under the inclusion `S^⊥⊥ → L`, the quotient `S^⊥⊥ / S` maps onto `Tor(L / S)`. -/
theorem range_mapQ_subtype_orthogonal_orthogonal (L : IntegralLattice V) [L.IsNondegenerate]
    (S : Submodule ℤ L) :
    LinearMap.range (Submodule.mapQ
        (S.submoduleOf (L.integralForm.orthogonal (L.integralForm.orthogonal S))) S
        (L.integralForm.orthogonal (L.integralForm.orthogonal S)).subtype
        (fun _ hz ↦ hz)) =
      Submodule.torsion ℤ (L ⧸ S) := by
  ext y
  induction y using Submodule.Quotient.induction_on with | H y =>
  rw [LinearMap.mem_range, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨x, hx⟩
    induction x using Submodule.Quotient.induction_on with | H x =>
    obtain ⟨k, hk, hkm⟩ := (L.mem_orthogonal_orthogonal_iff S x.val).mp x.property
    -- `Submodule.submoduleOf` is definitionally `Submodule.comap _`, which `mapQ_apply` unfolds.
    have hx' : Submodule.Quotient.mk (x : L) = Submodule.Quotient.mk y := hx
    refine ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, ?_⟩
    rw [← hx', Submonoid.smul_def, ← Submodule.Quotient.mk_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hkm
  · rintro ⟨⟨k, hk⟩, hky⟩
    have hyk : k • y ∈ S := by
      rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul] at hky
      exact (Submodule.Quotient.mk_eq_zero _).mp hky
    have hy_sat : y ∈ L.integralForm.orthogonal (L.integralForm.orthogonal S) :=
      (L.mem_orthogonal_orthogonal_iff S y).mpr ⟨k, nonZeroDivisors.ne_zero hk, hyk⟩
    exact ⟨Submodule.Quotient.mk ⟨y, hy_sat⟩, rfl⟩

/-- The saturation index `[S^⊥⊥ : S]` equals `#Tor(L / S)`. -/
theorem natCard_orthogonal_orthogonal_quotient_eq_natCard_torsion (L : IntegralLattice V)
    [L.IsNondegenerate] (S : Submodule ℤ L) :
    Nat.card (L.integralForm.orthogonal (L.integralForm.orthogonal S) ⧸
        S.submoduleOf (L.integralForm.orthogonal (L.integralForm.orthogonal S))) =
      Nat.card (Submodule.torsion ℤ (L ⧸ S)) := by
  let satQ := Submodule.mapQ
    (S.submoduleOf (L.integralForm.orthogonal (L.integralForm.orthogonal S))) S
    (L.integralForm.orthogonal (L.integralForm.orthogonal S)).subtype (fun _ hz ↦ hz)
  have hsatQ_inj : Function.Injective satQ :=
    (Submodule.mapQ_injective_iff _ _
      (L.integralForm.orthogonal (L.integralForm.orthogonal S)).subtype
      (fun _ hz ↦ hz)).mpr le_rfl
  exact (Nat.card_congr (LinearEquiv.ofInjective satQ hsatQ_inj).toEquiv).trans
    (congrArg (fun T : Submodule ℤ (L ⧸ S) ↦ Nat.card T)
      (L.range_mapQ_subtype_orthogonal_orthogonal S))

private noncomputable def restrictSubmoduleEmb (L : IntegralLattice V) (S : Submodule ℤ L) :
    S →ₗ[ℤ] ℚ ⊗[ℤ] S :=
  (L.restrict S).carrier.subtype.comp (L.restrictCarrierEquiv S).toLinearMap

private theorem injective_restrictSubmoduleEmb (L : IntegralLattice V) (S : Submodule ℤ L) :
    Function.Injective (L.restrictSubmoduleEmb S) :=
  Subtype.val_injective.comp (L.restrictCarrierEquiv S).injective

private theorem isFullLattice_map_restrictSubmoduleEmb (L : IntegralLattice V)
    {N S : Submodule ℤ L} (htor : ∀ s ∈ S, ∃ k : ℤ, k ≠ 0 ∧ k • s ∈ N) :
    ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ := by
  let Lsat := L.restrict S
  let Nemb := (N.submoduleOf S).map (L.restrictSubmoduleEmb S)
  have hspan : Submodule.span ℚ (Nemb : Set (ℚ ⊗[ℤ] S)) = ⊤ := by
    rw [eq_top_iff']
    intro x
    obtain ⟨k, hk, hkx⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ
      Lsat.carrier Submodule.IsFullLattice.span_eq_top x
    obtain ⟨w, hw⟩ := (mem_restrict_carrier_iff _ _ _).mp hkx
    obtain ⟨l, hl, hlw⟩ := htor w.val w.property
    have heq : ((l * k : ℤ) : ℚ) • x =
        L.restrictSubmoduleEmb S ⟨l • w.val, S.smul_mem l w.property⟩ := by
      rw [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul ℚ k x, ← hw, Int.cast_smul_eq_zsmul ℚ l]
      dsimp only [restrictSubmoduleEmb, Lsat, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [Submodule.coe_subtype, coe_restrictCarrierEquiv_apply]
      exact (TensorProduct.tmul_smul l (1 : ℚ) w).symm
    rw [← Submodule.smul_mem_iff (Submodule.span ℚ (Nemb : Set (ℚ ⊗[ℤ] S)))
      ((Int.cast_ne_zero (α := ℚ)).mpr (mul_ne_zero hl hk)), heq]
    exact Submodule.subset_span (Submodule.mem_map_of_mem hlw)
  exact { toIsLattice := Submodule.IsLattice.of_fg ℚ ((_root_.IsNoetherian.noetherian _).map _)
          span_eq_top := hspan }

private noncomputable def restrictSubmoduleEquiv (L : IntegralLattice V) {N S : Submodule ℤ L}
    (hNS : N ≤ S) [((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ]
    (hN_le : (N.submoduleOf S).map (L.restrictSubmoduleEmb S) ≤ (L.restrict S).carrier) :
    L.restrict N ≃ₗ[ℤ]
      ((L.restrict S).restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)) hN_le) :=
  ((L.restrictCarrierEquiv N).symm.trans (Submodule.submoduleOfEquivOfLe hNS).symm).trans
    ((Submodule.equivMapOfInjective (L.restrictSubmoduleEmb S)
        (L.injective_restrictSubmoduleEmb S) (N.submoduleOf S)).trans
      (LinearEquiv.ofEq _ _
        (restrictFull_carrier (L.restrict S) _ hN_le).symm))

private theorem coe_restrictSubmoduleEquiv_apply (L : IntegralLattice V) {N S : Submodule ℤ L}
    (hNS : N ≤ S) [((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ]
    (hN_le : (N.submoduleOf S).map (L.restrictSubmoduleEmb S) ≤ (L.restrict S).carrier) (z : N) :
    ((L.restrictSubmoduleEquiv hNS hN_le (L.restrictCarrierEquiv N z) :
        (L.restrict S).restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)) hN_le) :
        ℚ ⊗[ℤ] S) =
      (L.restrictCarrierEquiv S) ⟨z.val, hNS z.property⟩ := by
  dsimp only [restrictSubmoduleEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply, restrictSubmoduleEmb, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
  congr 2

private noncomputable def isometry_restrictSubmoduleEquiv (L : IntegralLattice V)
    {N S : Submodule ℤ L} (hNS : N ≤ S)
    [((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ]
    (hN_le : (N.submoduleOf S).map (L.restrictSubmoduleEmb S) ≤ (L.restrict S).carrier) :
    Isometry (L.restrict N)
      ((L.restrict S).restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)) hN_le) := by
  let Lsat := L.restrict S
  let Lsub := Lsat.restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)) hN_le
  refine Isometry.ofCarrierEquiv (L.restrictSubmoduleEquiv hNS hN_le) fun a b ↦ ?_
  obtain ⟨a', rfl⟩ := (L.restrictCarrierEquiv N).surjective a
  obtain ⟨b', rfl⟩ := (L.restrictCarrierEquiv N).surjective b
  apply Int.cast_injective (α := ℚ)
  have h1 := Lsub.integralForm_cast
    (L.restrictSubmoduleEquiv hNS hN_le (L.restrictCarrierEquiv N a'))
    (L.restrictSubmoduleEquiv hNS hN_le (L.restrictCarrierEquiv N b'))
  rw [restrictFull_form, L.coe_restrictSubmoduleEquiv_apply hNS hN_le a',
    L.coe_restrictSubmoduleEquiv_apply hNS hN_le b'] at h1
  have h2 := Lsat.integralForm_cast
    (L.restrictCarrierEquiv S ⟨a'.val, hNS a'.property⟩)
    (L.restrictCarrierEquiv S ⟨b'.val, hNS b'.property⟩)
  rw [h1, ← h2, integralForm_restrictCarrierEquiv, integralForm_restrictCarrierEquiv]

/-- For a finite-index sublattice `N ≤ S`, `disc(L.restrict S) * [S : N]² = disc(L.restrict N)`. -/
theorem discriminant_restrict_mul_natCard_quotient_sq (L : IntegralLattice V) {N S : Submodule ℤ L}
    (hNS : N ≤ S) (htor : ∀ s ∈ S, ∃ k : ℤ, k ≠ 0 ∧ k • s ∈ N) :
    (L.restrict S).discriminant * (Nat.card (S ⧸ N.submoduleOf S)) ^ 2 =
      (L.restrict N).discriminant := by
  let Lsat := L.restrict S
  let Nemb := (N.submoduleOf S).map (L.restrictSubmoduleEmb S)
  have hN_le : Nemb ≤ Lsat.carrier := by rintro _ ⟨x, _, rfl⟩; exact Subtype.property _
  have : Nemb.IsFullLattice ℚ := L.isFullLattice_map_restrictSubmoduleEmb htor
  let Lsub := Lsat.restrictFull Nemb hN_le
  have hdisc := Lsub.discriminant_eq_mul_relIndex_sq Lsat (restrictFull_form Lsat Nemb hN_le)
    ((restrictFull_carrier Lsat Nemb hN_le).symm ▸ hN_le)
  have hidx : Lsub.carrier.toAddSubgroup.relIndex Lsat.carrier.toAddSubgroup =
      Nat.card (S ⧸ N.submoduleOf S) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    let e_sat := (L.restrictCarrierEquiv S).symm
    have hmap : (Lsub.carrier.submoduleOf Lsat.carrier).map e_sat.toLinearMap =
        N.submoduleOf S := by
      ext z
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyN : (y : ℚ ⊗[ℤ] S) ∈ Nemb := by
          simpa [Lsub, restrictFull_carrier] using Submodule.mem_comap.mp hy
        obtain ⟨w, hw, hyw⟩ := hyN
        have hwy : e_sat y = w := (L.restrictCarrierEquiv S).injective <| by
          rw [LinearEquiv.apply_symm_apply]
          exact Subtype.ext (Eq.symm (hyw : _ = y.val))
        exact hwy ▸ hw
      · exact fun hz ↦ ⟨L.restrictCarrierEquiv S z,
          Submodule.mem_comap.mpr (by rw [restrictFull_carrier]; exact ⟨z, hz, rfl⟩),
          LinearEquiv.symm_apply_apply _ z⟩
    exact Nat.card_congr (Submodule.Quotient.equiv _ _ e_sat hmap).toEquiv
  rw [← (L.isometry_restrictSubmoduleEquiv hNS hN_le).discriminant_eq, hidx] at hdisc
  exact hdisc.symm

/-- For any sublattice `N` of a nondegenerate lattice `L`,
`disc(L.restrict N^⊥⊥) * #(N^⊥⊥ / N)² = disc(L.restrict N)`. -/
theorem discriminant_restrict_orthogonal_orthogonal_mul_sq (L : IntegralLattice V)
    [L.IsNondegenerate] (N : Submodule ℤ L) :
    (L.restrict (L.integralForm.orthogonal (L.integralForm.orthogonal N))).discriminant *
        (Nat.card (L.integralForm.orthogonal (L.integralForm.orthogonal N) ⧸
          N.submoduleOf (L.integralForm.orthogonal (L.integralForm.orthogonal N)))) ^ 2 =
      (L.restrict N).discriminant :=
  L.discriminant_restrict_mul_natCard_quotient_sq
    (L.integralForm.le_orthogonal_orthogonal L.isSymm_integralForm.isRefl)
    fun _ hs ↦ (L.mem_orthogonal_orthogonal_iff N _).mp hs

end TauCeti.IntegralLattice
