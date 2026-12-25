/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.Cone.Homotopy
public import TauCeti.Analysis.CStarAlgebra.Pullback
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Mapping cones of `⋆`-homomorphisms of C⋆-algebras

For a `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] B` of non-unital complex C⋆-algebras, the mapping cone
`TauCeti.CStarMappingCone φ` is the pullback C⋆-algebra
`C_φ = {(a, f) ∈ A × CStarCone B | φ a = f 1}` of `φ` and the cone quotient map
`CStarCone.evalOne` (Blackadar, *Operator Algebras*, II.5.5.10). It inherits the coordinates, the
universal property and the kernel identification of `TauCeti.CStarPullback`.

## Main declarations

* `TauCeti.CStarMappingCone`: the mapping cone, as `CStarPullback φ CStarCone.evalOne`.
* `TauCeti.CStarMappingCone.map`, `map_id`, `map_comp`: functoriality for commuting squares.
* `TauCeti.CStarMappingCone.inr`, `mem_range_inr_iff`, `exact_inr_fstHom`, `equivKerFstHom`: the
  extension `0 → CStarSuspension B → C_φ → A → 0`, with inclusion `g ↦ (0, g)` and projection
  `(a, f) ↦ a`, natural in commuting squares (`map_comp_inr`). Surjectivity of the projection and
  the quotient `C_φ ⧸ ker fstHom ≅ A` are
  `CStarPullback.fstHom_surjective φ CStarCone.evalOne_surjective` and
  `CStarPullback.quotientKerFstHomEquiv φ CStarCone.evalOne_surjective` (with `_mk`).
* `TauCeti.CStarMappingCone.inl`, `inl_injective`, `exact_inl_sndHom`: the inclusion
  `J → C_φ`, `a ↦ (ι a, 0)`, for `ι : J → A` with `φ ∘ ι = 0`; when `ι` is the inclusion of the
  kernel of `φ`, its image is the kernel of `C_φ → CStarCone B`.
* `TauCeti.CStarMappingCone.sectionCLM`, `sectionCP`: the isometric completely positive section
  `a ↦ (a, t ↦ t • φ a)` of the projection, and `sectionCLM_map_mul_eq_iff`: it is multiplicative
  on a pair `(a, b)` exactly when `φ (a * b) = 0`.
* `TauCeti.CStarMappingCone.idEquivCone`, `isContractibleCStarAlgebra_id`: `C_id ≅ CStarCone A`
  is contractible.
* `TauCeti.CStarMappingCone.zeroEquivProd`, `not_isContractibleCStarAlgebra_zero`,
  `isEmpty_starHomotopyEquiv_id_zero`: `C_0 ≅ A × CStarSuspension B`, which is not contractible
  for nontrivial unital `A`, so `C_id` and `C_0` differ already for `A = B = ℂ`.

The construction follows the mapping cone of the Tau Ceti contributors in
https://github.com/TauCetiProject/TauCeti/pull/41355 (paths, cones, suspensions, mapping cones and
homotopies of C⋆-algebras), rebuilt on `TauCeti.CStarPullback`.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.10–II.5.5.11.
-/

public section

noncomputable section

open Set unitInterval
open scoped CStarAlgebra ZeroAtInfty

namespace TauCeti

/-- The mapping cone `C_φ = {(a, f) ∈ A × CStarCone B | φ a = f 1}` of a `⋆`-homomorphism
`φ : A →⋆ₙₐ[ℂ] B`: the pullback of `φ` and the cone quotient map `CStarCone.evalOne`. -/
abbrev CStarMappingCone {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) : Type _ :=
  CStarPullback φ (CStarCone.evalOne (A := B))

namespace CStarMappingCone

section Basic

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {φ : A →⋆ₙₐ[ℂ] B}

/-- The defining equation `φ a = f 1` of an element `(a, f)` of the mapping cone. -/
theorem apply_fst_eq (x : CStarMappingCone φ) : φ x.fst = x.snd 1 :=
  x.condition.trans (CStarCone.evalOne_apply _)

end Basic

section Map

variable {A B C D E F : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra F]

/-- The `⋆`-homomorphism of mapping cones `(a, f) ↦ (α a, β ∘ f)` induced by a commuting square
`ψ ∘ α = β ∘ φ`. -/
def map {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] D)
    (h : ψ.comp α = β.comp φ) : CStarMappingCone φ →⋆ₙₐ[ℂ] CStarMappingCone ψ :=
  CStarPullback.map α (CStarCone.map β) β h (CStarCone.evalOne_comp_map β)

@[simp] theorem fst_map_apply {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C)
    (β : B →⋆ₙₐ[ℂ] D) (h : ψ.comp α = β.comp φ) (x : CStarMappingCone φ) :
    (map α β h x).fst = α x.fst := by
  simp [map]

@[simp] theorem snd_map_apply {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C)
    (β : B →⋆ₙₐ[ℂ] D) (h : ψ.comp α = β.comp φ) (x : CStarMappingCone φ) :
    (map α β h x).snd = CStarCone.map β x.snd := by
  simp [map]

@[simp] theorem fstHom_comp_map {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C)
    (β : B →⋆ₙₐ[ℂ] D) (h : ψ.comp α = β.comp φ) :
    (CStarPullback.fstHom ψ CStarCone.evalOne).comp (map α β h) =
      α.comp (CStarPullback.fstHom φ CStarCone.evalOne) := by
  simp [map]

@[simp] theorem sndHom_comp_map {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C)
    (β : B →⋆ₙₐ[ℂ] D) (h : ψ.comp α = β.comp φ) :
    (CStarPullback.sndHom ψ CStarCone.evalOne).comp (map α β h) =
      (CStarCone.map β).comp (CStarPullback.sndHom φ CStarCone.evalOne) := by
  simp [map]

@[simp] theorem map_id (φ : A →⋆ₙₐ[ℂ] B) :
    map (φ := φ) (.id ℂ A) (.id ℂ B) rfl = .id ℂ (CStarMappingCone φ) := by
  ext x : 1
  exact CStarPullback.ext (by simp [map]) (by simp [map])

theorem map_comp {φ : A →⋆ₙₐ[ℂ] B} {ψ : C →⋆ₙₐ[ℂ] D} {χ : E →⋆ₙₐ[ℂ] F}
    (α₁ : A →⋆ₙₐ[ℂ] C) (β₁ : B →⋆ₙₐ[ℂ] D) (α₂ : C →⋆ₙₐ[ℂ] E) (β₂ : D →⋆ₙₐ[ℂ] F)
    (h₁ : ψ.comp α₁ = β₁.comp φ) (h₂ : χ.comp α₂ = β₂.comp ψ) :
    map (α₂.comp α₁) (β₂.comp β₁)
        (NonUnitalStarAlgHom.ext fun a =>
          (DFunLike.congr_fun h₂ (α₁ a)).trans (congrArg β₂ (DFunLike.congr_fun h₁ a))) =
      (map α₂ β₂ h₂).comp (map α₁ β₁ h₁) := by
  ext x : 1
  exact CStarPullback.ext (by simp [map]) (by simp [map, CStarCone.map_comp])

end Map

section Extension

variable {A B C D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]

variable (φ : A →⋆ₙₐ[ℂ] B)

/-- The inclusion `g ↦ (0, g)` of the suspension `CStarSuspension B` into the mapping cone, where
`g` is viewed in `CStarCone B` through `CStarSuspension.toCone`. -/
def inr : CStarSuspension B →⋆ₙₐ[ℂ] CStarMappingCone φ :=
  (CStarPullback.inr φ CStarCone.evalOne).comp
    CStarSuspension.equivKerEvalOne.toNonUnitalStarAlgHom

@[simp] theorem fst_inr_apply (g : CStarSuspension B) : (inr φ g).fst = 0 := by
  simp [inr]

@[simp] theorem snd_inr_apply (g : CStarSuspension B) :
    (inr φ g).snd = CStarSuspension.toCone g := by
  simp [inr]

@[simp] theorem fstHom_comp_inr : (CStarPullback.fstHom φ CStarCone.evalOne).comp (inr φ) = 0 := by
  ext g
  simp

theorem inr_injective : Function.Injective (inr φ) :=
  (CStarPullback.inr_injective φ _).comp CStarSuspension.equivKerEvalOne.injective

theorem isometry_inr : Isometry (inr φ) :=
  NonUnitalStarAlgHom.isometry (inr φ) (inr_injective φ)

/-- The kernel of the projection of the mapping cone onto `A` is the range of `inr`. -/
theorem mem_range_inr_iff {x : CStarMappingCone φ} : x ∈ range (inr φ) ↔ x.fst = 0 :=
  ⟨fun ⟨g, hg⟩ => hg ▸ fst_inr_apply φ g, fun hx =>
    let ⟨b, hb⟩ := (CStarPullback.mem_range_inr_iff φ _).mpr hx
    let ⟨g, hg⟩ := CStarSuspension.equivKerEvalOne.surjective b
    ⟨g, (congrArg _ hg).trans hb⟩⟩

/-- The extension `0 → SB → C_φ → A → 0` is exact in the middle. -/
theorem exact_inr_fstHom :
    Function.Exact (inr φ) (CStarPullback.fstHom φ CStarCone.evalOne) :=
  fun x => by rw [mem_range_inr_iff]; simp

/-- The suspension `CStarSuspension B` is `⋆`-isomorphic to the kernel of the projection of the
mapping cone onto `A`, through `inr`. -/
def equivKerFstHom :
    CStarSuspension B ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (CStarPullback.fstHom φ CStarCone.evalOne) :=
  CStarSuspension.equivKerEvalOne.trans (CStarPullback.equivKerFstHom φ CStarCone.evalOne)

@[simp] theorem coe_equivKerFstHom_apply (g : CStarSuspension B) :
    (equivKerFstHom φ g : CStarMappingCone φ) = inr φ g := by
  simp [equivKerFstHom, inr]

@[simp] theorem equivKerFstHom_symm_apply
    (x : TwoSidedIdeal.ker (CStarPullback.fstHom φ CStarCone.evalOne)) (t : Ioo (0 : ℝ) 1) :
    (equivKerFstHom φ).symm x t =
      (x : CStarMappingCone φ).snd (Set.inclusion Ioo_subset_Ioc_self t) := by
  simp [equivKerFstHom]

/-- Naturality of `inr` for a commuting square `ψ ∘ α = β ∘ φ`. -/
theorem map_comp_inr {ψ : C →⋆ₙₐ[ℂ] D} (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] D)
    (h : ψ.comp α = β.comp φ) :
    (map α β h).comp (inr φ) = (inr ψ).comp (CStarSuspension.map β) := by
  ext g : 1
  refine CStarPullback.ext (by simp) ?_
  simpa using DFunLike.congr_fun (CStarSuspension.toCone_comp_map β).symm g

section Inl

variable {φ} {J : Type*} [NonUnitalCStarAlgebra J] (ι : J →⋆ₙₐ[ℂ] A) (h : φ.comp ι = 0)

/-- The `⋆`-homomorphism `a ↦ (ι a, 0)` into the mapping cone of `φ` given by a `⋆`-homomorphism
`ι : J →⋆ₙₐ[ℂ] A` with `φ ∘ ι = 0`, for instance the inclusion of the kernel of `φ`. -/
def inl : J →⋆ₙₐ[ℂ] CStarMappingCone φ :=
  CStarPullback.lift φ CStarCone.evalOne ι 0 (h.trans (NonUnitalStarAlgHom.ext fun _ ↦ by simp))

@[simp] theorem fst_inl_apply (a : J) : (inl ι h a).fst = ι a := by simp [inl]

@[simp] theorem snd_inl_apply (a : J) : (inl ι h a).snd = 0 := by simp [inl]

@[simp] theorem fstHom_comp_inl : (CStarPullback.fstHom φ CStarCone.evalOne).comp (inl ι h) = ι :=
  NonUnitalStarAlgHom.ext fun _ ↦ by simp

@[simp] theorem sndHom_comp_inl : (CStarPullback.sndHom φ CStarCone.evalOne).comp (inl ι h) = 0 :=
  NonUnitalStarAlgHom.ext fun _ ↦ by simp

variable {ι} in
theorem inl_injective (hι : Function.Injective ι) : Function.Injective (inl ι h) := fun a b hab ↦
  hι (by simpa using congrArg CStarPullback.fst hab)

variable {ι} in
/-- If `ι` has image the kernel of `φ`, the image of `inl` is the kernel of the projection of the
mapping cone onto the cone `CStarCone B`. -/
theorem exact_inl_sndHom (hι : Function.Exact ι φ) :
    Function.Exact (inl ι h) (CStarPullback.sndHom φ CStarCone.evalOne) := fun x ↦ by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (hι x.fst).1 (by rw [x.condition, ← CStarPullback.sndHom_apply, hx, map_zero])
    exact ⟨a, CStarPullback.ext (by simpa using ha) (by simpa using hx.symm)⟩
  · rintro ⟨a, rfl⟩
    simp

end Inl

/-- The norm of `(a, t ↦ t • φ a)` in the mapping cone is the norm of `a`. -/
private theorem norm_mk_linear (a : A) :
    ‖CStarPullback.mk φ CStarCone.evalOne a (CStarCone.linear (φ a))
      (CStarCone.evalOne_linear (φ a)).symm‖ = ‖a‖ := by
  rw [CStarPullback.norm_eq, CStarPullback.fst_mk, CStarPullback.snd_mk, CStarCone.norm_linear]
  exact max_eq_left (NonUnitalStarAlgHom.norm_apply_le φ a)

/-- The cone section `a ↦ (a, t ↦ t • φ a)` of the projection of the mapping cone onto `A`, as an
isometric continuous linear map. -/
def sectionCLM : A →L[ℂ] CStarMappingCone φ :=
  let f : A →ₗ[ℂ] CStarMappingCone φ :=
    { toFun a := CStarPullback.mk φ CStarCone.evalOne a (CStarCone.linear (φ a))
        (CStarCone.evalOne_linear (φ a)).symm
      map_add' a b := CStarPullback.ext (by simp) (by ext t; simp [smul_add])
      map_smul' c a := CStarPullback.ext (by simp) (by ext t; simp [smul_comm (t : ℝ) c]) }
  { f with cont := (AddMonoidHomClass.isometry_of_norm f (norm_mk_linear φ)).continuous }

@[simp] theorem fst_sectionCLM_apply (a : A) : (sectionCLM φ a).fst = a := by
  simp [sectionCLM]

@[simp] theorem snd_sectionCLM_apply (a : A) :
    (sectionCLM φ a).snd = CStarCone.linear (φ a) := by
  simp [sectionCLM]

@[simp] theorem norm_sectionCLM_apply (a : A) : ‖sectionCLM φ a‖ = ‖a‖ :=
  norm_mk_linear φ a

theorem isometry_sectionCLM : Isometry (sectionCLM φ) :=
  AddMonoidHomClass.isometry_of_norm (sectionCLM φ) (norm_sectionCLM_apply φ)

theorem norm_sectionCLM_le_one : ‖sectionCLM φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by simp

/-- The square-root cone element `t ↦ √t • b`, used to write the image of `star R * R` under the
section as `star S * S`. -/
private def sqrtCone (b : B) : CStarCone B :=
  CStarCone.ofUnitIntervalMap
    ⟨fun t : I => Real.sqrt (t : ℝ) • b,
      (Real.continuous_sqrt.comp continuous_subtypeVal).smul continuous_const⟩
    (by simp)

private theorem sqrtCone_apply (b : B) (t : Ioc (0 : ℝ) 1) :
    sqrtCone b t = Real.sqrt (t : ℝ) • b := by
  simp [sqrtCone]

private theorem evalOne_sqrtCone (b : B) : CStarCone.evalOne (sqrtCone b) = b := by
  simp [sqrtCone_apply]

private theorem star_sqrtCone_mul_sqrtCone_apply (b₁ b₂ : B) (t : Ioc (0 : ℝ) 1) :
    star (sqrtCone b₁ t) * sqrtCone b₂ t = (t : ℝ) • (star b₁ * b₂) := by
  simp [sqrtCone_apply, smul_mul_smul_comm, Real.mul_self_sqrt t.property.1.le]

/-- The element `(a, t ↦ √t • φ a)` of the mapping cone. -/
private def sqrtSection (a : A) : CStarMappingCone φ :=
  CStarPullback.mk φ CStarCone.evalOne a (sqrtCone (φ a)) (evalOne_sqrtCone _).symm

@[simp] private theorem fst_sqrtSection (a : A) : (sqrtSection φ a).fst = a :=
  CStarPullback.fst_mk _ _ _

@[simp] private theorem snd_sqrtSection (a : A) : (sqrtSection φ a).snd = sqrtCone (φ a) :=
  CStarPullback.snd_mk _ _ _

private theorem map_star_mul_self_sectionCLM {k : ℕ} (R : CStarMatrix (Fin k) (Fin k) A) :
    (star R * R).map (sectionCLM φ).toLinearMap =
      star (R.map (sqrtSection φ)) * R.map (sqrtSection φ) := by
  ext i j : 1
  refine CStarPullback.ext ?_ ?_
  · simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]
  · ext t
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, star_sqrtCone_mul_sqrtCone_apply,
      map_star]

/-- The cone section `a ↦ (a, t ↦ t • φ a)` as a completely positive map. It is contractive, in
fact isometric (`norm_sectionCLM_apply`). -/
def sectionCP [PartialOrder A] [StarOrderedRing A] : A →CP CStarMappingCone φ where
  toLinearMap := (sectionCLM φ).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    exact (map_star_mul_self_sectionCLM φ R).symm ▸ star_mul_self_nonneg _

@[simp] theorem sectionCP_apply [PartialOrder A] [StarOrderedRing A] (a : A) :
    sectionCP φ a = sectionCLM φ a :=
  (rfl)

/-- The cone section preserves the product of `a` and `b` if and only if `φ (a * b) = 0`, since
`(t • φ a) * (t • φ b) = t² • φ (a * b)`; in particular it is not multiplicative unless `φ`
vanishes on products. -/
theorem sectionCLM_map_mul_eq_iff (a b : A) :
    sectionCLM φ (a * b) = sectionCLM φ a * sectionCLM φ b ↔ φ (a * b) = 0 := by
  constructor
  · intro h
    let half : Ioc (0 : ℝ) 1 := ⟨2⁻¹, by norm_num, by norm_num⟩
    have hhalf : (2⁻¹ : ℝ) • φ (a * b) = ((2⁻¹ : ℝ) * (2⁻¹ : ℝ)) • φ (a * b) := by
      simpa [half, smul_mul_smul_comm, ← map_mul] using
        DFunLike.congr_fun (congrArg CStarPullback.snd h) half
    have hsub : ((2⁻¹ : ℝ) - (2⁻¹ : ℝ) * (2⁻¹ : ℝ)) • φ (a * b) = 0 := by
      rw [sub_smul, hhalf, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  · intro hab
    refine CStarPullback.ext (by simp) ?_
    ext t
    simp [hab, smul_mul_smul_comm, ← map_mul]

end Extension

section SpecialCases

variable (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The mapping cone of the identity is the cone: `C_id ≃⋆ₐ CStarCone A`, `(a, f) ↦ f`. -/
def idEquivCone : CStarMappingCone (.id ℂ A) ≃⋆ₐ[ℂ] CStarCone A where
  toFun := CStarPullback.snd
  invFun f := CStarPullback.mk (.id ℂ A) CStarCone.evalOne (CStarCone.evalOne f) f rfl
  left_inv x := CStarPullback.ext (by simpa using x.condition.symm) (by simp)
  right_inv _ := by simp
  map_mul' _ _ := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  map_star' _ := by simp

@[simp] theorem idEquivCone_apply (x : CStarMappingCone (.id ℂ A)) : idEquivCone A x = x.snd := by
  simp [idEquivCone]

@[simp] theorem fst_idEquivCone_symm_apply (f : CStarCone A) :
    ((idEquivCone A).symm f).fst = f 1 := by
  simp [idEquivCone]

@[simp] theorem snd_idEquivCone_symm_apply (f : CStarCone A) :
    ((idEquivCone A).symm f).snd = f := by
  simp [idEquivCone]

/-- The mapping cone of the identity is contractible. -/
theorem isContractibleCStarAlgebra_id :
    IsContractibleCStarAlgebra (CStarMappingCone (.id ℂ A)) :=
  (IsContractibleCStarAlgebra.iff_of_starAlgEquiv (idEquivCone A)).mpr
    (CStarCone.isContractibleCStarAlgebra A)

/-- The mapping cone of the zero map splits: `C_0 ≃⋆ₐ A × CStarSuspension B`. -/
def zeroEquivProd : CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B) ≃⋆ₐ[ℂ] A × CStarSuspension B where
  toFun x := (x.fst, CStarSuspension.ofCone x.snd (by
    rw [← apply_fst_eq]
    simp))
  invFun p := CStarPullback.mk 0 CStarCone.evalOne p.1 (CStarSuspension.toCone p.2) (by simp)
  left_inv x := CStarPullback.ext (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)
  map_mul' _ _ := Prod.ext (by simp) (by ext t; simp)
  map_add' _ _ := Prod.ext (by simp) (by ext t; simp)
  map_smul' _ _ := Prod.ext (by simp) (by ext t; simp)
  map_star' _ := Prod.ext (by simp) (by ext t; simp)

@[simp] theorem fst_zeroEquivProd_apply (x : CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) :
    (zeroEquivProd A B x).1 = x.fst := by
  simp [zeroEquivProd]

@[simp] theorem snd_zeroEquivProd_apply (x : CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B))
    (t : Ioo (0 : ℝ) 1) :
    (zeroEquivProd A B x).2 t = x.snd (Set.inclusion Ioo_subset_Ioc_self t) := by
  simp [zeroEquivProd]

@[simp] theorem fst_zeroEquivProd_symm_apply (p : A × CStarSuspension B) :
    ((zeroEquivProd A B).symm p).fst = p.1 := by
  simp [zeroEquivProd]

@[simp] theorem snd_zeroEquivProd_symm_apply (p : A × CStarSuspension B) :
    ((zeroEquivProd A B).symm p).snd = CStarSuspension.toCone p.2 := by
  simp [zeroEquivProd]

/-- The mapping cone of the zero map is contractible if and only if `A` and `CStarSuspension B`
are. -/
theorem isContractibleCStarAlgebra_zero_iff :
    IsContractibleCStarAlgebra (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) ↔
      IsContractibleCStarAlgebra A ∧ IsContractibleCStarAlgebra (CStarSuspension B) :=
  (IsContractibleCStarAlgebra.iff_of_starAlgEquiv (zeroEquivProd A B)).trans
    (IsContractibleCStarAlgebra.prod_iff A (CStarSuspension B))

/-- For a nontrivial unital C⋆-algebra `A`, the mapping cone of the zero map `A → B` is not
contractible. -/
theorem not_isContractibleCStarAlgebra_zero (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    ¬IsContractibleCStarAlgebra (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B)) := fun h =>
  IsContractibleCStarAlgebra.not_of_unital_of_nontrivial
    ((isContractibleCStarAlgebra_zero_iff A B).mp h).1

/-- For a nontrivial unital C⋆-algebra `A`, the mapping cones of the identity of `A` and of the
zero map `A → B` are not homotopy equivalent; for instance when `A = B = ℂ`. -/
theorem isEmpty_starHomotopyEquiv_id_zero (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    IsEmpty (StarHomotopyEquiv (CStarMappingCone (.id ℂ A))
      (CStarMappingCone (0 : A →⋆ₙₐ[ℂ] B))) :=
  ⟨fun e => not_isContractibleCStarAlgebra_zero B A
    ((IsContractibleCStarAlgebra.iff_of_starHomotopyEquiv e).mp
      (isContractibleCStarAlgebra_id A))⟩

end SpecialCases

end CStarMappingCone

end TauCeti
