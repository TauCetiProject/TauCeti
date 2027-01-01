/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.GNS.VonNeumannAlgebra
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
import TauCeti.Analysis.CStarAlgebra.GNS.Unitization.VonNeumannAlgebra
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.VonNeumannAlgebra.Corner
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Endomorphisms preserving a positive trace in the GNS representation

An endomorphism preserving a positive functional induces an isometry of its GNS space.
If the functional is tracial, compression along this isometry identifies the weak closure
of the represented image with the full GNS von Neumann algebra and preserves the vector trace.
The separating-vector property of the GNS trace gives injectivity of the compression.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open ContinuousLinearMap VonNeumannAlgebra

namespace PositiveContinuousLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : A →P[ℂ] ℂ) (θ : A →⋆ₐ[ℂ] A) (hθ : ∀ a, τ (θ a) = τ a)

local notation "f" => τ.toPositiveLinearMap
local notation "H" => τ.GNS
local notation "Ω" => PositiveLinearMap.gnsVector f
local notation "π₀" => PositiveLinearMap.gnsStarAlgHom f
local notation "M" => PositiveLinearMap.gnsVonNeumannAlgebra f
local notation "N" => (adjoin (Set.range (StarAlgHom.comp π₀ θ)))

private theorem mem_endomorphismClosure (a : A) : π₀ (θ a) ∈ N :=
  subset_adjoin _ ⟨a, rfl⟩

private theorem endomorphismClosure_le : (N) ≤ M := by
  rw [adjoin_le_iff]
  rintro _ ⟨a, rfl⟩
  rw [StarAlgHom.comp_apply, PositiveLinearMap.gnsStarAlgHom_apply]
  exact (f).gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra (θ a)

include hθ in
private theorem norm_toGNS_endomorphism (a : A) : ‖(f).toGNS (θ a)‖ = ‖(f).toGNS a‖ := by
  let ρ := (π₀).comp θ
  have horbit (b : A) : ρ b Ω = (f).toGNS (θ b) := by
    rw [StarAlgHom.comp_apply, PositiveLinearMap.gnsStarAlgHom_apply,
      PositiveLinearMap.toGNS_apply]
    exact (f).gnsNonUnitalStarAlgHom_apply_gnsVector (θ b)
  have hf (b : A) : ⟪Ω, ρ b Ω⟫_ℂ = (f) b := by
    rw [horbit, PositiveLinearMap.toGNS_apply, PositiveLinearMap.inner_gnsVector_coe]
    exact hθ b
  rw [← horbit, (f).norm_apply_eq_norm_toGNS ρ Ω hf]

/-- The isometry of the GNS Hilbert space that sends an algebra class to the class of its
image under an endomorphism preserving the functional. -/
def gnsEndomorphismIsometry : H →ₗᵢ[ℂ] H :=
  ((f).toGNS.toLinearMap.comp θ.toLinearMap).extendOfIsometry
    (f).denseRange_toGNS (norm_toGNS_endomorphism τ θ hθ)

/-- On GNS classes the isometry acts by the given endomorphism. -/
@[simp↓]
theorem gnsEndomorphismIsometry_toGNS (a : A) :
    τ.gnsEndomorphismIsometry θ hθ ((f).toGNS a) =
      (f).toGNS (θ a) :=
  LinearMap.extendOfIsometry_eq _ _ _ a

/-- On a class from the dense pre-GNS space, the isometry applies the endomorphism to its
representative. -/
@[simp]
theorem gnsEndomorphismIsometry_apply_coe (a : A) :
    τ.gnsEndomorphismIsometry θ hθ ((f).toPreGNS a : H) = ((f).toPreGNS (θ a) : H) := by
  simpa only [PositiveLinearMap.toGNS_apply] using τ.gnsEndomorphismIsometry_toGNS θ hθ a

/-- The isometry fixes the canonical GNS vector. -/
@[simp]
theorem gnsEndomorphismIsometry_gnsVector : τ.gnsEndomorphismIsometry θ hθ Ω = Ω := by
  rw [PositiveLinearMap.gnsVector_eq_toGNS_one]
  rw [τ.gnsEndomorphismIsometry_toGNS θ hθ, _root_.map_one θ]

/-- The isometry intertwines the GNS representation with its composition with the endomorphism. -/
-- Rewrite before `gnsStarAlgHom_apply` replaces the unital representation in the argument.
@[simp↓]
theorem gnsEndomorphismIsometry_intertwines (a : A) (ξ : H) :
    τ.gnsEndomorphismIsometry θ hθ ((f).gnsStarAlgHom a ξ) =
      (f).gnsStarAlgHom (θ a) (τ.gnsEndomorphismIsometry θ hθ ξ) := by
  refine (f).denseRange_toGNS.induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) ξ
  rintro _ ⟨b, rfl⟩
  have h (x y : A) : π₀ x ((f).toGNS y) = (f).toGNS (x * y) := by
    rw [PositiveLinearMap.gnsStarAlgHom_apply]
    exact (f).gnsNonUnitalStarAlgHom_apply_toGNS x y
  rw [h a b, gnsEndomorphismIsometry_toGNS, gnsEndomorphismIsometry_toGNS, h, map_mul]

open ContinuousLinearMapWOT

local notation "V" => (gnsEndomorphismIsometry τ θ hθ)

-- The range of the isometry reduces the weak closure of the represented image.
private theorem gnsEndomorphismIsometry_starProjection_mem_commutant :
    (LinearMap.range (V).toLinearMap).starProjection ∈ (N).commutant := by
  let ρ := (π₀).comp θ
  rw [← StarAlgHom.coe_range, ← SetLike.mem_coe,
    coe_commutant_adjoin_of_star_subset (StarMemClass.star_coe_eq ρ.range).subset]
  rw [Set.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  refine (NonUnitalStarAlgHom.commute_starProjection_of_forall_apply_mem
    (π := ρ.toNonUnitalStarAlgHom) ?_ a).symm.eq
  rintro b _ ⟨ξ, rfl⟩
  exact ⟨π₀ b ξ, τ.gnsEndomorphismIsometry_intertwines θ hθ b ξ⟩

private theorem mapsTo_gnsEndomorphismIsometry_range (x : (N).toStarSubalgebra) :
    Set.MapsTo ((N).toStarSubalgebra.subtype x) (Set.range V) (Set.range V) := by
  rintro _ ⟨ξ, rfl⟩
  exact Submodule.apply_mem_of_commute_starProjection
    (mem_commutant_iff.1 (gnsEndomorphismIsometry_starProjection_mem_commutant τ θ hθ)
      _ x.property).symm (show V ξ ∈ LinearMap.range (V).toLinearMap from ⟨ξ, rfl⟩)

private def gnsEndomorphismCompression :
    (N).toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (N).toStarSubalgebra.subtype.compression V (mapsTo_gnsEndomorphismIsometry_range τ θ hθ)

private theorem gnsEndomorphismCompression_gnsStarAlgHom (a : A) :
    τ.gnsEndomorphismCompression θ hθ ⟨π₀ (θ a),
      mem_endomorphismClosure τ θ a⟩ = π₀ a := by
  ext ξ
  apply (V).injective
  rw [gnsEndomorphismCompression, StarAlgHom.apply_compression_apply,
    StarSubalgebra.subtype_apply, gnsEndomorphismIsometry_intertwines]

variable (htrace : ∀ a b, τ (a * b) = τ (b * a))

include htrace in
private theorem gnsEndomorphismCompression_injective :
    Function.Injective (τ.gnsEndomorphismCompression θ hθ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hsep := τ.isSeparating_gnsNonUnitalVector htrace
  rw [PositiveContinuousLinearMap.gnsNonUnitalVector_eq_gnsVector] at hsep
  have h := StarAlgHom.apply_compression_apply (N).toStarSubalgebra.subtype V
    (mapsTo_gnsEndomorphismIsometry_range τ θ hθ) x Ω
  rw [← gnsEndomorphismCompression.eq_def τ θ hθ] at h
  rw [hx, _root_.zero_apply, map_zero, gnsEndomorphismIsometry_gnsVector] at h
  exact Subtype.ext (hsep.eq_zero (endomorphismClosure_le τ θ x.property) h.symm)

-- Weak operator continuity extends the compression identity from the represented image.
private theorem gnsEndomorphismCompression_mem (x : (N).toStarSubalgebra) :
    τ.gnsEndomorphismCompression θ hθ x ∈ (M : Set (H →L[ℂ] H)) := by
  let L := (V).toContinuousLinearMap
  let C : (H →WOT[ℂ] H) → _ := fun t ↦
    (ofCLM L.adjoint).comp (t.comp (ofCLM L))
  have hC : Continuous C := (continuous_postcomp _).comp (continuous_precomp _)
  have hcomp (x : (N).toStarSubalgebra) : C (ofCLM (x : H →L[ℂ] H)) =
      ofCLM (τ.gnsEndomorphismCompression θ hθ x) := by
    apply ContinuousLinearMapWOT.ext
    intro ξ
    simp only [C, L, ContinuousLinearMapWOT.comp_apply, ContinuousLinearMapWOT.ofCLM_apply,
      gnsEndomorphismCompression, StarAlgHom.compression_apply, StarSubalgebra.subtype_apply,
      ContinuousLinearMap.compression_apply, LinearIsometry.coe_toContinuousLinearMap]
  have hg : Set.MapsTo C (ofCLM '' Set.range ((π₀).comp θ)) (ofCLM '' (M : Set _)) := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [StarAlgHom.comp_apply, hcomp ⟨_, mem_endomorphismClosure τ θ a⟩,
      gnsEndomorphismCompression_gnsStarAlgHom]
    apply Set.mem_image_of_mem
    rw [PositiveLinearMap.gnsStarAlgHom_apply]
    exact (f).gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a
  have hclosure : ofCLM '' (N : Set _) =
      closure (ofCLM '' Set.range ((π₀).comp θ)) := by
    rw [image_ofCLM_adjoin_eq_closure, ← StarAlgHom.coe_range,
      StarAlgebra.adjoin_eq]
  have hxW : ofCLM (x : H →L[ℂ] H) ∈ closure
      (ofCLM '' Set.range ((π₀).comp θ)) := by
    rw [← hclosure]
    exact Set.mem_image_of_mem _ x.property
  have hx := hg.closure_left hC (M).isClosed_image_ofCLM hxW
  rwa [hcomp x, ofCLM_injective.mem_set_image] at hx

private theorem gnsEndomorphismCompression_range :
    ((τ.gnsEndomorphismCompression θ hθ).range : Set (H →L[ℂ] H)) =
      (M : Set _) := by
  let e := (V).equivRange
  let hU := gnsEndomorphismIsometry_starProjection_mem_commutant τ θ hθ
  let T := (N).inducedHom _ hU
  have hcompression : τ.gnsEndomorphismCompression θ hθ =
      e.symm.conjStarAlgEquiv.toStarAlgHom.comp T := by
    ext x ξ
    apply (V).injective
    rw [gnsEndomorphismCompression, StarAlgHom.apply_compression_apply,
      StarSubalgebra.subtype_apply, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm]
    rw [← (V).equivRange_apply_coe (e.symm (T x (e ξ)))]
    rw [LinearIsometryEquiv.apply_symm_apply, coe_inducedHom_apply_apply,
      LinearIsometry.equivRange_apply_coe]
  let N₀ := mapLinearIsometryEquiv e.symm ((N).induced _ hU)
  have hrange : (N₀ : Set (H →L[ℂ] H)) = ((τ.gnsEndomorphismCompression θ hθ).range : Set _) := by
    rw [coe_mapLinearIsometryEquiv, ← coe_toStarSubalgebra, toStarSubalgebra_induced,
      StarAlgHom.coe_range, ← Set.range_comp, StarAlgHom.coe_range, hcompression]
    exact congrArg Set.range (StarAlgHom.coe_comp e.symm.conjStarAlgEquiv.toStarAlgHom T).symm
  rw [← hrange]
  refine congrArg SetLike.coe (le_antisymm (fun y hy ↦ ?_) ?_)
  · rw [← SetLike.mem_coe, hrange, StarAlgHom.coe_range] at hy
    obtain ⟨x, rfl⟩ := hy
    exact gnsEndomorphismCompression_mem τ θ hθ x
  · rw [PositiveLinearMap.gnsVonNeumannAlgebra_eq_adjoin_range_gnsStarAlgHom, adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [hrange, StarAlgHom.coe_range]
    exact ⟨⟨_, mem_endomorphismClosure τ θ a⟩, gnsEndomorphismCompression_gnsStarAlgHom τ θ hθ a⟩

include htrace in
private theorem bijective_gnsEndomorphismCompression :
    Function.Bijective ((τ.gnsEndomorphismCompression θ hθ).codRestrict (M).toStarSubalgebra
      (gnsEndomorphismCompression_mem τ θ hθ)) :=
  ⟨(StarAlgHom.injective_codRestrict _ _ _).2 (gnsEndomorphismCompression_injective τ θ hθ htrace),
    (Set.surjective_codRestrict (gnsEndomorphismCompression_mem τ θ hθ)).2
      ((StarAlgHom.coe_range _).symm.trans (gnsEndomorphismCompression_range τ θ hθ))⟩

/-- An endomorphism preserving a positive trace extends to a star algebra equivalence from
the GNS von Neumann algebra to the weak closure of the represented image. Its inverse is
compression along the induced GNS isometry. -/
def gnsEndomorphismClosureEquiv : (M).toStarSubalgebra ≃⋆ₐ[ℂ] (N).toStarSubalgebra :=
  (StarAlgEquiv.ofBijective
    ((τ.gnsEndomorphismCompression θ hθ).codRestrict (M).toStarSubalgebra
      (gnsEndomorphismCompression_mem τ θ hθ))
    (bijective_gnsEndomorphismCompression τ θ hθ htrace)).symm

private theorem coe_gnsEndomorphismClosureEquiv_symm (x : (N).toStarSubalgebra) :
    ((τ.gnsEndomorphismClosureEquiv θ hθ htrace).symm x : H →L[ℂ] H) =
      τ.gnsEndomorphismCompression θ hθ x := by
  rw [gnsEndomorphismClosureEquiv, StarAlgEquiv.symm_symm, StarAlgEquiv.ofBijective_apply,
    StarAlgHom.coe_codRestrict]

/-- The inverse equivalence acts by compressing with the isometry and its adjoint. -/
theorem gnsEndomorphismClosureEquiv_symm_apply_apply (x : (N).toStarSubalgebra) (ξ : H) :
    ((τ.gnsEndomorphismClosureEquiv θ hθ htrace).symm x : H →L[ℂ] H) ξ =
      (V).toContinuousLinearMap.adjoint ((x : H →L[ℂ] H) (V ξ)) := by
  rw [coe_gnsEndomorphismClosureEquiv_symm, gnsEndomorphismCompression,
    StarAlgHom.compression_apply, StarSubalgebra.subtype_apply,
    ContinuousLinearMap.compression_apply, LinearIsometry.coe_toContinuousLinearMap]

/-- The extended endomorphism intertwines the actions on the range of the GNS isometry. -/
theorem gnsEndomorphismClosureEquiv_apply_apply (x : (M).toStarSubalgebra) (ξ : H) :
    ((τ.gnsEndomorphismClosureEquiv θ hθ htrace x : (N).toStarSubalgebra) : H →L[ℂ] H) (V ξ) =
      V ((x : H →L[ℂ] H) ξ) := by
  have h := StarAlgHom.apply_compression_apply (N).toStarSubalgebra.subtype V
    (mapsTo_gnsEndomorphismIsometry_range τ θ hθ)
    (τ.gnsEndomorphismClosureEquiv θ hθ htrace x) ξ
  rw [← gnsEndomorphismCompression.eq_def τ θ hθ] at h
  rw [← coe_gnsEndomorphismClosureEquiv_symm τ θ hθ htrace, StarAlgEquiv.symm_apply_apply,
    StarSubalgebra.subtype_apply] at h
  exact h.symm

/-- On represented elements in the image, the inverse equivalence recovers the original
represented elements. -/
@[simp↓]
theorem gnsEndomorphismClosureEquiv_symm_gnsStarAlgHom (a : A) :
    (τ.gnsEndomorphismClosureEquiv θ hθ htrace).symm
        ⟨π₀ (θ a), subset_adjoin _ ⟨a, rfl⟩⟩ =
      ⟨π₀ a, by
        rw [PositiveLinearMap.gnsStarAlgHom_apply]
        exact (f).gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ := by
  apply Subtype.ext
  rw [coe_gnsEndomorphismClosureEquiv_symm]
  exact gnsEndomorphismCompression_gnsStarAlgHom τ θ hθ a

/-- On represented elements, the equivalence agrees with the given endomorphism. -/
@[simp↓]
theorem gnsEndomorphismClosureEquiv_gnsStarAlgHom (a : A) :
    τ.gnsEndomorphismClosureEquiv θ hθ htrace
        ⟨π₀ a, by
          rw [PositiveLinearMap.gnsStarAlgHom_apply]
          exact (f).gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ =
      ⟨π₀ (θ a), subset_adjoin _ ⟨a, rfl⟩⟩ :=
  (τ.gnsEndomorphismClosureEquiv θ hθ htrace).eq_symm_apply.mp
    (τ.gnsEndomorphismClosureEquiv_symm_gnsStarAlgHom θ hθ htrace a).symm

/-- The equivalence preserves the vector trace given by the canonical GNS vector. -/
theorem inner_gnsVector_gnsEndomorphismClosureEquiv (x : (M).toStarSubalgebra) :
    ⟪Ω, ((τ.gnsEndomorphismClosureEquiv θ hθ htrace x : (N).toStarSubalgebra) : H →L[ℂ] H) Ω⟫_ℂ =
      (f).gnsVectorState x := by
  calc
    _ = ⟪V Ω, ((τ.gnsEndomorphismClosureEquiv θ hθ htrace x : (N).toStarSubalgebra) : H →L[ℂ] H)
        (V Ω)⟫_ℂ := by rw [gnsEndomorphismIsometry_gnsVector]
    _ = _ := by
      rw [gnsEndomorphismClosureEquiv_apply_apply, LinearIsometry.inner_map_map,
        PositiveLinearMap.gnsVectorState_apply]

end PositiveContinuousLinearMap
