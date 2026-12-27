/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Quotient.WeakClosure
public import TauCeti.Analysis.Normed.Operator.LinearIsometry
public import TauCeti.Analysis.VonNeumannAlgebra.Factor
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.Algebra.TemperleyLieb.Quotient.Factor
import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.VonNeumannAlgebra
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.VonNeumannAlgebra.Corner
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The first-strand shift on the Jones von Neumann algebra

The first-strand shift preserves the Jones trace and induces an isometry of its GNS space.
Compression to the range of this isometry identifies the shifted weak closure with the full
weak closure. This identifies the traces of the two rows and transfers factoriality at the
discrete Jones parameters.

## References

* (V). F. R. Jones and (V). S. Sunder, *Introduction to Subfactors*, §§5.1–5.3, 5.7.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open ContinuousLinearMap VonNeumannAlgebra

namespace TauCeti.TemperleyLieb.IsMarkovTrace

variable {δ : ℝ}
  {tr : ∀ n : ℕ, TemperleyLieb ℂ (δ : ℂ) n →ₗ[ℂ] ℂ}
  (htr : IsMarkovTrace ℂ (δ : ℂ) tr) [Fact (δ ∈ jonesLoopParameters)]

private theorem norm_toGNS_jonesShift (a : htr.JonesAlgebra) :
    ‖htr.jonesTrace.toGNS (htr.jonesShift a)‖ = ‖htr.jonesTrace.toGNS a‖ := by
  have h := htr.jonesTrace.toPositiveLinearMap.norm_toGNS_sq (htr.jonesShift a)
  have htrace : htr.jonesTrace.toPositiveLinearMap (star (htr.jonesShift a) * htr.jonesShift a) =
      htr.jonesTrace.toPositiveLinearMap (star a * a) := by
    -- The positive map and its continuous version act identically on elements.
    change htr.jonesTrace (star (htr.jonesShift a) * htr.jonesShift a) =
      htr.jonesTrace (star a * a)
    rw [← StarHomClass.map_star htr.jonesShift, ← map_mul htr.jonesShift,
      htr.jonesTrace_jonesShift]
  rw [htrace, ← htr.jonesTrace.toPositiveLinearMap.norm_toGNS_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

local notation "Ω" => htr.jonesTrace.toPositiveLinearMap.gnsVector

/-- The isometry of the Jones trace Hilbert space that sends the class of an element to
the class of its first-strand shift. -/
def jonesShiftIsometry : htr.jonesTrace.GNS →ₗᵢ[ℂ] htr.jonesTrace.GNS :=
  (htr.jonesTrace.toGNS.toLinearMap.comp htr.jonesShift.toLinearMap).extendOfIsometry
    htr.jonesTrace.toPositiveLinearMap.denseRange_toGNS (htr.norm_toGNS_jonesShift)

/-- On GNS classes the shift isometry acts by the first-strand shift. -/
@[simp↓]
theorem jonesShiftIsometry_toGNS (a : htr.JonesAlgebra) :
    htr.jonesShiftIsometry (htr.jonesTrace.toGNS a) =
      htr.jonesTrace.toGNS (htr.jonesShift a) :=
  LinearMap.extendOfIsometry_eq _ _ _ a

/-- The shift isometry fixes the canonical Jones trace vector. -/
@[simp]
theorem jonesShiftIsometry_gnsVector : htr.jonesShiftIsometry Ω = Ω := by
  rw [PositiveLinearMap.gnsVector_eq_toGNS_one]
  rw [htr.jonesShiftIsometry_toGNS, _root_.map_one htr.jonesShift]

/-- The shift isometry intertwines the original GNS representation with its shift. -/
theorem jonesShiftIsometry_intertwines (a : htr.JonesAlgebra) (ξ : htr.jonesTrace.GNS) :
    htr.jonesShiftIsometry (htr.jonesTrace.gnsStarAlgHom a ξ) =
      htr.jonesTrace.gnsStarAlgHom (htr.jonesShift a) (htr.jonesShiftIsometry ξ) := by
  refine htr.jonesTrace.toPositiveLinearMap.denseRange_toGNS.induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) ξ
  rintro _ ⟨b, rfl⟩
  let τ := htr.jonesTrace.toPositiveLinearMap
  have h (x y : htr.JonesAlgebra) : τ.gnsStarAlgHom x (τ.toGNS y) = τ.toGNS (x * y) :=
    τ.gnsNonUnitalStarAlgHom_apply_toGNS x y
  rw [h a b, htr.jonesShiftIsometry_toGNS, htr.jonesShiftIsometry_toGNS,
    h (htr.jonesShift a) (htr.jonesShift b), map_mul]

open ContinuousLinearMapWOT

local notation "H" => htr.jonesTrace.GNS
local notation "V" => htr.jonesShiftIsometry
local notation "π₀" => htr.jonesTrace.gnsStarAlgHom
local notation "M" => htr.jonesTrace.toPositiveLinearMap.gnsVonNeumannAlgebra
local notation "N" => htr.jonesShiftClosure

/-- The range of the shift isometry reduces the shifted weak closure. -/
theorem jonesShiftIsometry_starProjection_mem_commutant :
    (LinearMap.range (V).toLinearMap).starProjection ∈ (N).commutant := by
  let ρ := (π₀).comp htr.jonesShift
  rw [htr.jonesShiftClosure_def, ← StarAlgHom.coe_range, ← SetLike.mem_coe,
    coe_commutant_adjoin_of_star_subset (StarMemClass.star_coe_eq ρ.range).subset]
  rw [Set.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  refine (NonUnitalStarAlgHom.commute_starProjection_of_forall_apply_mem
    (π := ρ.toNonUnitalStarAlgHom) ?_ a).symm.eq
  rintro b _ ⟨ξ, rfl⟩
  exact ⟨π₀ b ξ, htr.jonesShiftIsometry_intertwines b ξ⟩

private def jonesShiftCompression :
    (N).toStarSubalgebra →⋆ₐ[ℂ] (htr.jonesTrace.GNS →L[ℂ] htr.jonesTrace.GNS) :=
  (V).equivRange.symm.conjStarAlgEquiv.toStarAlgHom.comp
    ((N).inducedHom _ htr.jonesShiftIsometry_starProjection_mem_commutant)

private theorem jonesShiftIsometry_compression_apply (x : (N).toStarSubalgebra)
    (ξ : htr.jonesTrace.GNS) :
    V (htr.jonesShiftCompression x ξ) = (x : H →L[ℂ] H) (V ξ) := by
  let e := (V).equivRange
  let T := (N).inducedHom _ htr.jonesShiftIsometry_starProjection_mem_commutant x
  have hconj : htr.jonesShiftCompression x ξ = e.symm (T (e ξ)) :=
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply e.symm T ξ
  calc
    _ = V (e.symm (T (e ξ))) := congrArg V hconj
    _ = (T (e ξ) : H) := congrArg Subtype.val (e.apply_symm_apply _)
    _ = _ := coe_inducedHom_apply_apply _ x (e ξ)

private theorem jonesShiftCompression_gnsStarAlgHom (a : htr.JonesAlgebra) :
    htr.jonesShiftCompression ⟨π₀ (htr.jonesShift a),
      htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩ = π₀ a := by
  ext ξ
  apply (V).injective
  exact (htr.jonesShiftIsometry_compression_apply _ ξ).trans
    (htr.jonesShiftIsometry_intertwines a ξ).symm

private theorem jonesShiftCompression_injective : Function.Injective htr.jonesShiftCompression := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hsep := htr.jonesTrace.isSeparating_gnsNonUnitalVector htr.jonesTrace_mul_comm
  rw [PositiveContinuousLinearMap.gnsNonUnitalVector_eq_gnsVector] at hsep
  have h := htr.jonesShiftIsometry_compression_apply x Ω
  rw [hx, _root_.zero_apply, map_zero, jonesShiftIsometry_gnsVector] at h
  exact Subtype.ext (hsep.eq_zero (htr.jonesShiftClosure_le_gnsVonNeumannAlgebra x.property) h.symm)

-- Weak operator continuity extends the compression identity on the represented Jones algebra.
private theorem jonesShiftCompression_mem (x : (N).toStarSubalgebra) :
    htr.jonesShiftCompression x ∈ (M : Set (H →L[ℂ] H)) := by
  let L := (V).toContinuousLinearMap
  let C : (htr.jonesTrace.GNS →WOT[ℂ] htr.jonesTrace.GNS) → _ := fun t ↦
    (ofCLM L.adjoint).comp (t.comp (ofCLM L))
  have hC : Continuous C := (continuous_postcomp _).comp (continuous_precomp _)
  have hcomp (x : (N).toStarSubalgebra) : C (ofCLM (x : H →L[ℂ] H)) =
      ofCLM (htr.jonesShiftCompression x) := by
    apply ContinuousLinearMapWOT.ext
    intro ξ
    simp only [C, ContinuousLinearMapWOT.comp_apply, ofCLM_apply]
    have h := htr.jonesShiftIsometry_compression_apply x ξ
    have hL : L.adjoint ∘L L = ContinuousLinearMap.id ℂ H := (V).adjoint_comp_self
    exact (congrArg L.adjoint h.symm).trans
      (DFunLike.congr_fun hL (htr.jonesShiftCompression x ξ))
  have hclosed : IsClosed (C ⁻¹' (ofCLM '' (M : Set _))) := (M).isClosed_image_ofCLM.preimage hC
  have hg : ofCLM '' Set.range ((π₀).comp htr.jonesShift) ⊆
      C ⁻¹' (ofCLM '' (M : Set _)) := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [Set.mem_preimage, StarAlgHom.comp_apply,
      hcomp ⟨_, htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩,
      jonesShiftCompression_gnsStarAlgHom]
    exact ⟨π₀ a, htr.jonesTrace.gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a, rfl⟩
  have hclosure : ofCLM '' (N : Set _) =
      closure (ofCLM '' Set.range ((π₀).comp htr.jonesShift)) := by
    rw [htr.jonesShiftClosure_def, image_ofCLM_adjoin_eq_closure, ← StarAlgHom.coe_range,
      StarAlgebra.adjoin_eq]
  have hxW : ofCLM (x : H →L[ℂ] H) ∈ closure
      (ofCLM '' Set.range ((π₀).comp htr.jonesShift)) := by
    rw [← hclosure]
    exact Set.mem_image_of_mem _ x.property
  obtain ⟨z, hz, hz_eq⟩ := closure_minimal hg hclosed hxW
  rw [hcomp x] at hz_eq
  exact ofCLM_injective hz_eq ▸ hz

private theorem jonesShiftCompression_range :
    (htr.jonesShiftCompression.range : Set (htr.jonesTrace.GNS →L[ℂ] htr.jonesTrace.GNS)) =
      (M : Set _) := by
  let N₀ := mapLinearIsometryEquiv (V).equivRange.symm
    ((N).induced _ htr.jonesShiftIsometry_starProjection_mem_commutant)
  have hrange : (N₀ : Set (H →L[ℂ] H)) = (htr.jonesShiftCompression.range : Set _) := by
    rw [coe_mapLinearIsometryEquiv]
    have hi : ((N).induced _ htr.jonesShiftIsometry_starProjection_mem_commutant :
        Set ((V).range →L[ℂ] (V).range)) =
        Set.range ((N).inducedHom _ htr.jonesShiftIsometry_starProjection_mem_commutant) := by
      ext T
      rw [SetLike.mem_coe, mem_induced_iff, Set.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, inducedHom_apply _ _⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.property, (inducedHom_apply _ _).symm⟩
    rw [hi, ← Set.range_comp]
    exact rfl
  rw [← hrange]
  refine congrArg SetLike.coe (le_antisymm (fun y hy ↦ ?_) ?_)
  · obtain ⟨x, hx⟩ := (show y ∈ (htr.jonesShiftCompression.range : Set _) from
      hrange ▸ (show y ∈ (N₀ : Set _) from hy))
    exact (show htr.jonesShiftCompression x = y from hx) ▸ htr.jonesShiftCompression_mem x
  · rw [PositiveLinearMap.gnsVonNeumannAlgebra_eq_adjoin_range_gnsStarAlgHom, adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [hrange]
    exact ⟨⟨_, htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩,
      htr.jonesShiftCompression_gnsStarAlgHom a⟩

/-- The first-strand shift extends to an isomorphism from the full Jones von Neumann algebra
onto the shifted weak closure. Its inverse is compression along the shift isometry. -/
def jonesShiftClosureEquiv : (M).toStarSubalgebra ≃⋆ₐ[ℂ] (N).toStarSubalgebra := by
  let f : (N).toStarSubalgebra →⋆ₐ[ℂ] (M).toStarSubalgebra :=
    htr.jonesShiftCompression.codRestrict (M).toStarSubalgebra htr.jonesShiftCompression_mem
  refine (StarAlgEquiv.ofBijective (R := ℂ) (A := (N).toStarSubalgebra)
    (B := (M).toStarSubalgebra) f ⟨?_, ?_⟩).symm
  · intro x y h
    exact htr.jonesShiftCompression_injective (congrArg Subtype.val h)
  · intro y
    have hy : (y : H →L[ℂ] H) ∈ (htr.jonesShiftCompression.range : Set _) := by
      rw [htr.jonesShiftCompression_range]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩

/-- The extended shift intertwines the action of the two von Neumann algebras
on the range of the shift isometry. -/
theorem jonesShiftClosureEquiv_apply_apply (x : (M).toStarSubalgebra) (ξ : htr.jonesTrace.GNS) :
    ((htr.jonesShiftClosureEquiv x : (N).toStarSubalgebra) : H →L[ℂ] H) (V ξ) =
      V ((x : H →L[ℂ] H) ξ) := by
  have h : htr.jonesShiftCompression (htr.jonesShiftClosureEquiv x) = (x : H →L[ℂ] H) :=
    congrArg Subtype.val (htr.jonesShiftClosureEquiv.symm_apply_apply x)
  rw [← htr.jonesShiftIsometry_compression_apply, h]

/-- On represented elements of the Jones C⋆-algebra, the extension agrees with the
first-strand shift. -/
@[simp↓]
theorem jonesShiftClosureEquiv_gnsStarAlgHom (a : htr.JonesAlgebra) :
    htr.jonesShiftClosureEquiv
        ⟨π₀ a, htr.jonesTrace.gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ =
      ⟨π₀ (htr.jonesShift a), htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩ := by
  have h := (htr.jonesShiftClosureEquiv).apply_symm_apply
    ⟨π₀ (htr.jonesShift a), htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩
  have ha : htr.jonesShiftClosureEquiv.symm
        ⟨π₀ (htr.jonesShift a), htr.gnsStarAlgHom_jonesShift_mem_jonesShiftClosure a⟩ =
      (⟨π₀ a, htr.jonesTrace.gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ :
        (M).toStarSubalgebra) :=
    Subtype.ext (htr.jonesShiftCompression_gnsStarAlgHom a)
  exact (congrArg (fun z : (M).toStarSubalgebra ↦ htr.jonesShiftClosureEquiv z) ha).symm.trans h

/-- The extended shift preserves the common vector trace of the two rows. -/
theorem inner_gnsVector_jonesShiftClosureEquiv (x : (M).toStarSubalgebra) :
    ⟪Ω, ((htr.jonesShiftClosureEquiv x : (N).toStarSubalgebra) : H →L[ℂ] H) Ω⟫_ℂ =
      htr.jonesTrace.toPositiveLinearMap.gnsVectorState x := by
  calc
    _ = ⟪V Ω, ((htr.jonesShiftClosureEquiv x : (N).toStarSubalgebra) : H →L[ℂ] H)
        (V Ω)⟫_ℂ := by
      rw [htr.jonesShiftIsometry_gnsVector]
    _ = _ := by
      rw [htr.jonesShiftClosureEquiv_apply_apply, LinearIsometry.inner_map_map,
        PositiveLinearMap.gnsVectorState_apply]

/-- At each discrete Jones parameter the shifted weak closure is a factor. -/
theorem isFactor_jonesShiftClosure {m : ℕ} (hm : 2 ≤ m)
    (hmδ : δ = 2 * Real.cos (Real.pi / m)) : (N).IsFactor := by
  let E := htr.jonesShiftClosureEquiv
  have hM := htr.isFactor_gnsVonNeumannAlgebra_jonesTrace hm hmδ
  refine (isFactor_def _).2 ⟨hM.one_ne_zero, fun y hy hy' ↦ ?_⟩
  let x := E.symm ⟨y, hy⟩
  have hx : (x : H →L[ℂ] H) ∈ (M).commutant := mem_commutant_iff.mpr fun z hz ↦ by
    have h := mem_commutant_iff.mp hy' (E ⟨z, hz⟩ : H →L[ℂ] H) (E ⟨z, hz⟩).property
    have hSub : E ⟨z, hz⟩ * (⟨y, hy⟩ : (N).toStarSubalgebra) =
        ⟨y, hy⟩ * E ⟨z, hz⟩ := Subtype.ext h
    have he := congrArg (fun a : (N).toStarSubalgebra ↦ E.symm a) hSub
    rw [map_mul, map_mul, StarAlgEquiv.symm_apply_apply] at he
    simpa only [MulMemClass.coe_mul] using congrArg (fun t : (M).toStarSubalgebra ↦
      (t : H →L[ℂ] H)) he
  obtain ⟨c, hc⟩ := hM.exists_eq_smul_one x.property hx
  have hScalar : x = c • (1 : (M).toStarSubalgebra) := Subtype.ext hc
  refine ⟨c, ?_⟩
  have he := congrArg (fun a : (M).toStarSubalgebra ↦ E a) hScalar
  have hc' : E (c • (1 : (M).toStarSubalgebra)) = c • (1 : (N).toStarSubalgebra) := by
    simpa only [Algebra.algebraMap_eq_smul_one, StarAlgEquiv.coe_toAlgEquiv] using
      E.toAlgEquiv.commutes c
  rw [show E x = ⟨y, hy⟩ from E.apply_symm_apply _, hc'] at he
  exact congrArg (fun a : (N).toStarSubalgebra ↦ (a : H →L[ℂ] H)) he

end TauCeti.TemperleyLieb.IsMarkovTrace
