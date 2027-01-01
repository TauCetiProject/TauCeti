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
# Homomorphisms intertwining positive functionals in the GNS representation

A unital star homomorphism intertwining two positive functionals induces an isometry from
the source GNS space to the target GNS space. If the target functional is tracial,
compression along this isometry identifies the weak closure of the represented image
with the source GNS von Neumann algebra. The identification preserves the canonical
vector functionals. The target GNS vector is separating, which gives injectivity of compression.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open ContinuousLinearMap VonNeumannAlgebra

namespace PositiveContinuousLinearMap

variable {A B : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : A →P[ℂ] ℂ) (σ : B →P[ℂ] ℂ) (θ : A →⋆ₐ[ℂ] B) (hθ : ∀ a, σ (θ a) = τ a)

local notation "f" => τ.toPositiveLinearMap
local notation "g" => σ.toPositiveLinearMap
local notation "H" => τ.GNS
local notation "K" => σ.GNS
local notation "Ω" => PositiveLinearMap.gnsVector f
local notation "Ω₁" => PositiveLinearMap.gnsVector g
local notation "π₀" => PositiveLinearMap.gnsStarAlgHom f
local notation "π₁" => PositiveLinearMap.gnsStarAlgHom g
local notation "M" => PositiveLinearMap.gnsVonNeumannAlgebra f
local notation "N" => (adjoin (Set.range (StarAlgHom.comp π₁ θ)))

omit [PartialOrder A] [StarOrderedRing A] in
private theorem mem_homClosure (a : A) : π₁ (θ a) ∈ N :=
  subset_adjoin _ ⟨a, rfl⟩

omit [PartialOrder A] [StarOrderedRing A] in
private theorem homClosure_le : (N) ≤ PositiveLinearMap.gnsVonNeumannAlgebra g := by
  rw [adjoin_le_iff]
  rintro _ ⟨a, rfl⟩
  rw [StarAlgHom.comp_apply, PositiveLinearMap.gnsStarAlgHom_apply]
  exact (g).gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra (θ a)

include hθ in
private theorem norm_toGNS_hom (a : A) : ‖(g).toGNS (θ a)‖ = ‖(f).toGNS a‖ := by
  let ρ := (π₁).comp θ
  have horbit (b : A) : ρ b Ω₁ = (g).toGNS (θ b) := by
    rw [StarAlgHom.comp_apply, PositiveLinearMap.gnsStarAlgHom_apply,
      PositiveLinearMap.toGNS_apply]
    exact (g).gnsNonUnitalStarAlgHom_apply_gnsVector (θ b)
  have hf (b : A) : ⟪Ω₁, ρ b Ω₁⟫_ℂ = (f) b := by
    rw [horbit, PositiveLinearMap.toGNS_apply, PositiveLinearMap.inner_gnsVector_coe]
    exact hθ b
  rw [← horbit, (f).norm_apply_eq_norm_toGNS ρ Ω₁ hf]

/-- The isometry between GNS Hilbert spaces that sends an algebra class to the class of its
image under a star homomorphism intertwining the functionals. -/
def gnsHomIsometry : H →ₗᵢ[ℂ] K :=
  ((g).toGNS.toLinearMap.comp θ.toLinearMap).extendOfIsometry
    (f).denseRange_toGNS (norm_toGNS_hom τ σ θ hθ)

/-- On GNS classes the isometry acts by the given homomorphism. -/
@[simp↓]
theorem gnsHomIsometry_toGNS (a : A) :
    τ.gnsHomIsometry σ θ hθ ((f).toGNS a) =
      (g).toGNS (θ a) :=
  LinearMap.extendOfIsometry_eq _ _ _ a

/-- On a class from the dense pre-GNS space, the isometry applies the homomorphism to its
representative. -/
@[simp]
theorem gnsHomIsometry_apply_coe (a : A) :
    τ.gnsHomIsometry σ θ hθ ((f).toPreGNS a : H) = ((g).toPreGNS (θ a) : K) := by
  simpa only [PositiveLinearMap.toGNS_apply] using τ.gnsHomIsometry_toGNS σ θ hθ a

/-- The isometry sends the source GNS vector to the target GNS vector. -/
@[simp]
theorem gnsHomIsometry_gnsVector : τ.gnsHomIsometry σ θ hθ Ω = Ω₁ := by
  simp only [PositiveLinearMap.gnsVector_eq_toGNS_one, gnsHomIsometry_toGNS, _root_.map_one θ]

/-- The isometry intertwines the source GNS representation with the pullback of the target
GNS representation along the homomorphism. -/
-- Rewrite before `gnsStarAlgHom_apply` replaces the unital representation in the argument.
@[simp↓]
theorem gnsHomIsometry_intertwines (a : A) (ξ : H) :
    τ.gnsHomIsometry σ θ hθ ((f).gnsStarAlgHom a ξ) =
      (g).gnsStarAlgHom (θ a) (τ.gnsHomIsometry σ θ hθ ξ) := by
  refine (f).denseRange_toGNS.induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) ξ
  rintro _ ⟨b, rfl⟩
  have h (x y : A) : π₀ x ((f).toGNS y) = (f).toGNS (x * y) := by
    rw [PositiveLinearMap.gnsStarAlgHom_apply]
    exact (f).gnsNonUnitalStarAlgHom_apply_toGNS x y
  rw [h a b, gnsHomIsometry_toGNS, gnsHomIsometry_toGNS, map_mul,
    PositiveLinearMap.gnsStarAlgHom_apply]
  exact ((g).gnsNonUnitalStarAlgHom_apply_toGNS (θ a) (θ b)).symm

open ContinuousLinearMapWOT

local notation "V" => (gnsHomIsometry τ σ θ hθ)

-- The range of the isometry reduces the weak closure of the represented image.
private theorem gnsHomIsometry_starProjection_mem_commutant :
    (LinearMap.range (V).toLinearMap).starProjection ∈ (N).commutant := by
  let ρ := (π₁).comp θ
  rw [← StarAlgHom.coe_range, ← SetLike.mem_coe,
    coe_commutant_adjoin_of_star_subset (StarMemClass.star_coe_eq ρ.range).subset]
  rw [Set.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  refine (NonUnitalStarAlgHom.commute_starProjection_of_forall_apply_mem
    (π := ρ.toNonUnitalStarAlgHom) ?_ a).symm.eq
  rintro b _ ⟨ξ, rfl⟩
  exact ⟨π₀ b ξ, τ.gnsHomIsometry_intertwines σ θ hθ b ξ⟩

private theorem mapsTo_gnsHomIsometry_range (x : (N).toStarSubalgebra) :
    Set.MapsTo ((N).toStarSubalgebra.subtype x) (Set.range V) (Set.range V) := by
  rintro _ ⟨ξ, rfl⟩
  exact Submodule.apply_mem_of_commute_starProjection
    (mem_commutant_iff.1 (gnsHomIsometry_starProjection_mem_commutant τ σ θ hθ)
      _ x.property).symm (show V ξ ∈ LinearMap.range (V).toLinearMap from ⟨ξ, rfl⟩)

private def gnsHomCompression :
    (N).toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (N).toStarSubalgebra.subtype.compression V (mapsTo_gnsHomIsometry_range τ σ θ hθ)

private theorem gnsHomCompression_gnsStarAlgHom (a : A) :
    τ.gnsHomCompression σ θ hθ ⟨π₁ (θ a),
      mem_homClosure σ θ a⟩ = π₀ a := by
  ext ξ
  apply (V).injective
  rw [gnsHomCompression, StarAlgHom.apply_compression_apply,
    StarSubalgebra.subtype_apply, gnsHomIsometry_intertwines]

variable (htrace : ∀ a b, σ (a * b) = σ (b * a))

include htrace in
private theorem gnsHomCompression_injective :
    Function.Injective (τ.gnsHomCompression σ θ hθ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have hsep := σ.isSeparating_gnsNonUnitalVector htrace
  rw [PositiveContinuousLinearMap.gnsNonUnitalVector_eq_gnsVector] at hsep
  have h := StarAlgHom.apply_compression_apply (N).toStarSubalgebra.subtype V
    (mapsTo_gnsHomIsometry_range τ σ θ hθ) x Ω
  rw [← gnsHomCompression.eq_def τ σ θ hθ] at h
  rw [hx, _root_.zero_apply, map_zero, gnsHomIsometry_gnsVector] at h
  exact Subtype.ext (hsep.eq_zero (homClosure_le σ θ x.property) h.symm)

-- Weak operator continuity extends the compression identity from the represented image.
private theorem gnsHomCompression_mem (x : (N).toStarSubalgebra) :
    τ.gnsHomCompression σ θ hθ x ∈ (M : Set (H →L[ℂ] H)) := by
  let L := (V).toContinuousLinearMap
  let C : (K →WOT[ℂ] K) → _ := fun t ↦
    (ofCLM L.adjoint).comp (t.comp (ofCLM L))
  have hC : Continuous C := (continuous_postcomp _).comp (continuous_precomp _)
  have hcomp (x : (N).toStarSubalgebra) : C (ofCLM (x : K →L[ℂ] K)) =
      ofCLM (τ.gnsHomCompression σ θ hθ x) := by
    apply ContinuousLinearMapWOT.ext
    intro ξ
    simp only [C, L, ContinuousLinearMapWOT.comp_apply, ContinuousLinearMapWOT.ofCLM_apply,
      gnsHomCompression, StarAlgHom.compression_apply, StarSubalgebra.subtype_apply,
      ContinuousLinearMap.compression_apply, LinearIsometry.coe_toContinuousLinearMap]
  have hg : Set.MapsTo C (ofCLM '' Set.range ((π₁).comp θ)) (ofCLM '' (M : Set _)) := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    rw [StarAlgHom.comp_apply, hcomp ⟨_, mem_homClosure σ θ a⟩,
      gnsHomCompression_gnsStarAlgHom]
    apply Set.mem_image_of_mem
    rw [PositiveLinearMap.gnsStarAlgHom_apply]
    exact (f).gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a
  have hclosure : ofCLM '' (N : Set _) =
      closure (ofCLM '' Set.range ((π₁).comp θ)) := by
    rw [image_ofCLM_adjoin_eq_closure, ← StarAlgHom.coe_range,
      StarAlgebra.adjoin_eq]
  have hxW : ofCLM (x : K →L[ℂ] K) ∈ closure
      (ofCLM '' Set.range ((π₁).comp θ)) := by
    rw [← hclosure]
    exact Set.mem_image_of_mem _ x.property
  have hx := hg.closure_left hC (M).isClosed_image_ofCLM hxW
  rwa [hcomp x, ofCLM_injective.mem_set_image] at hx

private theorem gnsHomCompression_range :
    ((τ.gnsHomCompression σ θ hθ).range : Set (H →L[ℂ] H)) =
      (M : Set _) := by
  let e := (V).equivRange
  let hU := gnsHomIsometry_starProjection_mem_commutant τ σ θ hθ
  let T := (N).inducedHom _ hU
  have hcompression : τ.gnsHomCompression σ θ hθ =
      e.symm.conjStarAlgEquiv.toStarAlgHom.comp T := by
    ext x ξ
    apply (V).injective
    rw [gnsHomCompression, StarAlgHom.apply_compression_apply,
      StarSubalgebra.subtype_apply, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm]
    rw [← (V).equivRange_apply_coe (e.symm (T x (e ξ)))]
    rw [LinearIsometryEquiv.apply_symm_apply, coe_inducedHom_apply_apply,
      LinearIsometry.equivRange_apply_coe]
  let N₀ := mapLinearIsometryEquiv e.symm ((N).induced _ hU)
  have hrange : (N₀ : Set (H →L[ℂ] H)) = ((τ.gnsHomCompression σ θ hθ).range : Set _) := by
    rw [coe_mapLinearIsometryEquiv, ← coe_toStarSubalgebra, toStarSubalgebra_induced,
      StarAlgHom.coe_range, ← Set.range_comp, StarAlgHom.coe_range, hcompression]
    exact congrArg Set.range (StarAlgHom.coe_comp e.symm.conjStarAlgEquiv.toStarAlgHom T).symm
  rw [← hrange]
  refine congrArg SetLike.coe (le_antisymm (fun y hy ↦ ?_) ?_)
  · rw [← SetLike.mem_coe, hrange, StarAlgHom.coe_range] at hy
    obtain ⟨x, rfl⟩ := hy
    exact gnsHomCompression_mem τ σ θ hθ x
  · rw [PositiveLinearMap.gnsVonNeumannAlgebra_eq_adjoin_range_gnsStarAlgHom, adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [hrange, StarAlgHom.coe_range]
    exact ⟨⟨_, mem_homClosure σ θ a⟩, gnsHomCompression_gnsStarAlgHom τ σ θ hθ a⟩

include htrace in
private theorem bijective_gnsHomCompression :
    Function.Bijective ((τ.gnsHomCompression σ θ hθ).codRestrict (M).toStarSubalgebra
      (gnsHomCompression_mem τ σ θ hθ)) :=
  ⟨(StarAlgHom.injective_codRestrict _ _ _).2 (gnsHomCompression_injective τ σ θ hθ htrace),
    (Set.surjective_codRestrict (gnsHomCompression_mem τ σ θ hθ)).2
      ((StarAlgHom.coe_range _).symm.trans (gnsHomCompression_range τ σ θ hθ))⟩

/-- A star homomorphism intertwining positive functionals, with a tracial target functional,
extends to a star algebra equivalence from the source GNS von Neumann algebra to the weak
closure of the represented image. Its inverse compresses along the induced GNS isometry. -/
def gnsHomClosureEquiv : (M).toStarSubalgebra ≃⋆ₐ[ℂ] (N).toStarSubalgebra :=
  (StarAlgEquiv.ofBijective
    ((τ.gnsHomCompression σ θ hθ).codRestrict (M).toStarSubalgebra
      (gnsHomCompression_mem τ σ θ hθ))
    (bijective_gnsHomCompression τ σ θ hθ htrace)).symm

private theorem coe_gnsHomClosureEquiv_symm (x : (N).toStarSubalgebra) :
    ((τ.gnsHomClosureEquiv σ θ hθ htrace).symm x : H →L[ℂ] H) =
      τ.gnsHomCompression σ θ hθ x := by
  rw [gnsHomClosureEquiv, StarAlgEquiv.symm_symm, StarAlgEquiv.ofBijective_apply,
    StarAlgHom.coe_codRestrict]

/-- The inverse equivalence acts by compressing with the isometry and its adjoint. -/
theorem gnsHomClosureEquiv_symm_apply_apply (x : (N).toStarSubalgebra) (ξ : H) :
    ((τ.gnsHomClosureEquiv σ θ hθ htrace).symm x : H →L[ℂ] H) ξ =
      (V).toContinuousLinearMap.adjoint ((x : K →L[ℂ] K) (V ξ)) := by
  rw [coe_gnsHomClosureEquiv_symm, gnsHomCompression,
    StarAlgHom.compression_apply, StarSubalgebra.subtype_apply,
    ContinuousLinearMap.compression_apply, LinearIsometry.coe_toContinuousLinearMap]

/-- The extended homomorphism intertwines the actions on the range of the GNS isometry. -/
theorem gnsHomClosureEquiv_apply_apply (x : (M).toStarSubalgebra) (ξ : H) :
    (τ.gnsHomClosureEquiv σ θ hθ htrace x : K →L[ℂ] K) (V ξ) =
      V ((x : H →L[ℂ] H) ξ) := by
  have h := StarAlgHom.apply_compression_apply (N).toStarSubalgebra.subtype V
    (mapsTo_gnsHomIsometry_range τ σ θ hθ)
    (τ.gnsHomClosureEquiv σ θ hθ htrace x) ξ
  rw [← gnsHomCompression.eq_def τ σ θ hθ] at h
  rw [← coe_gnsHomClosureEquiv_symm τ σ θ hθ htrace, StarAlgEquiv.symm_apply_apply,
    StarSubalgebra.subtype_apply] at h
  exact h.symm

/-- On represented elements in the image, the inverse equivalence recovers the original
represented elements. -/
@[simp↓]
theorem gnsHomClosureEquiv_symm_gnsStarAlgHom (a : A) :
    (τ.gnsHomClosureEquiv σ θ hθ htrace).symm
        ⟨π₁ (θ a), subset_adjoin _ ⟨a, rfl⟩⟩ =
      ⟨π₀ a, by
        rw [PositiveLinearMap.gnsStarAlgHom_apply]
        exact (f).gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ := by
  apply Subtype.ext
  rw [coe_gnsHomClosureEquiv_symm]
  exact gnsHomCompression_gnsStarAlgHom τ σ θ hθ a

/-- On represented elements, the equivalence agrees with the given homomorphism. -/
@[simp↓]
theorem gnsHomClosureEquiv_gnsStarAlgHom (a : A) :
    τ.gnsHomClosureEquiv σ θ hθ htrace
        ⟨π₀ a, by
          rw [PositiveLinearMap.gnsStarAlgHom_apply]
          exact (f).gnsNonUnitalStarAlgHom_mem_gnsVonNeumannAlgebra a⟩ =
      ⟨π₁ (θ a), subset_adjoin _ ⟨a, rfl⟩⟩ :=
  (τ.gnsHomClosureEquiv σ θ hθ htrace).eq_symm_apply.mp
    (τ.gnsHomClosureEquiv_symm_gnsStarAlgHom σ θ hθ htrace a).symm

/-- The equivalence preserves the functionals given by the source and target GNS vectors. -/
theorem inner_gnsVector_gnsHomClosureEquiv (x : (M).toStarSubalgebra) :
    ⟪Ω₁, (τ.gnsHomClosureEquiv σ θ hθ htrace x : K →L[ℂ] K) Ω₁⟫_ℂ =
      (f).gnsVectorState x := by
  calc
    _ = ⟪V Ω, (τ.gnsHomClosureEquiv σ θ hθ htrace x : K →L[ℂ] K) (V Ω)⟫_ℂ := by
      rw [gnsHomIsometry_gnsVector]
    _ = _ := by
      rw [gnsHomClosureEquiv_apply_apply, LinearIsometry.inner_map_map,
        PositiveLinearMap.gnsVectorState_apply]

end PositiveContinuousLinearMap
