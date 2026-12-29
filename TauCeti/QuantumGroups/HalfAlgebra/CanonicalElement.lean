/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.Casimir
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Separation

/-!
# The canonical element of Lusztig's form

Let `f` be the half algebra of a symmetric braiding `χ` over a field, with Lusztig's form `B` whose
generator norms `cᵢ = B(θᵢ, θᵢ)` are nonzero. The form is nondegenerate on each multidegree
component `f_ν`, which is finite-dimensional, so it has a canonical element

`Θ_ν = ∑_b b* ⊗ b ∈ f_ν ⊗ f_ν`,

where `b` runs over a basis of `f_ν` and `b*` over the dual basis: it is the Casimir
`LinearMap.casimir` of the form on `f_ν`. Lusztig's quasi-`R`-matrix is the image of these
elements in the two halves of the quantum group, for the generator norms `-(qᵢ - qᵢ⁻¹)⁻¹`; for
Lusztig's own norms `(1 - qᵢ⁻²)⁻¹` its component of degree `ν` also carries a sign and a power of
the parameter. The quantum Casimir is also built from the `Θ_ν`.

## Main definitions

* `TauCeti.halfCanonicalElement χ hχ c hc ν`: the canonical element `Θ_ν`.

## Main results

* `TauCeti.halfCanonicalElement_def`: `Θ_ν` is the image in `f ⊗ f` of the Casimir of the form on
  `f_ν`.
* `TauCeti.halfCanonicalElement_mem_range`: `Θ_ν` lies in `f_ν ⊗ f_ν`.
* `TauCeti.halfCanonicalElement_eq_sum`: `Θ_ν` is computed by every basis of `f_ν`.
* `TauCeti.map_halfCanonicalElement_mem_range`: the image of `Θ_ν` under a pair of algebra maps
  lies in the tensor product of two submodules that contain the images of `f_ν`.
* `TauCeti.lid_rTensor_halfCanonicalElement`: contracting the first factor with `x` gives the
  degree-`ν` component of `x`.
* `TauCeti.comm_halfCanonicalElement`: `Θ_ν` is symmetric.
* `TauCeti.rTensor_halfCanonicalElement_eq_lTensor`: an endomorphism of the first factor can be
  moved to the second through its adjoint.
* `TauCeti.rTensor_halfRemove_halfCanonicalElement` and
  `TauCeti.rTensor_halfRemoveRight_halfCanonicalElement`: the skew derivatives of the first factor
  are multiplications by generators on the second,
  `cᵢ (Lᵢ ⊗ 1) Θ_(ν + αᵢ) = (1 ⊗ θᵢ ·) Θ_ν` and `cᵢ (Rᵢ ⊗ 1) Θ_(ν + αᵢ) = (1 ⊗ · θᵢ) Θ_ν`.
  The versions ending in `_eq_zero` treat the degrees in which `αᵢ` does not occur.
* `TauCeti.lTensor_halfRemove_halfCanonicalElement` and
  `TauCeti.lTensor_halfRemoveRight_halfCanonicalElement`: the same with the two factors exchanged.
* `TauCeti.rTensor_halfScale_halfCanonicalElement` and
  `TauCeti.lTensor_halfScale_halfCanonicalElement`: a diagonal scaling of one factor.
* `TauCeti.rTensor_halfAugmentation_halfCanonicalElement_eq_zero` and
  `TauCeti.lTensor_halfAugmentation_halfCanonicalElement_eq_zero`: the augmentation kills each
  factor of `Θ_ν` for `ν ≠ 0`.
* `TauCeti.halfCanonicalElement_single`: `Θ_(αᵢ) = cᵢ⁻¹ θᵢ ⊗ θᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §4.1 and §6.1.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*, §4,
  arXiv:1506.00826.
-/

public section

noncomputable section

namespace TauCeti

open TensorProduct

variable {K I : Type*} [Field K] [DecidableEq I]
  (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i) (c : I → K) (hc : ∀ i, IsUnit (c i))

local notation "B" => halfPairingWithNorms χ hχ c
local notation "V" => halfGradedPiece χ hχ
local notation "π" => GradedAlgebra.proj (halfGradedPiece χ hχ)

/-- The canonical element `Θ_ν = ∑_b b* ⊗ b` of the form with generator norms `c` on the
multidegree component `ν`: the Casimir of the form on `f_ν`, in `f ⊗ f`. -/
def halfCanonicalElement (ν : I →₀ ℕ) : Half χ hχ ⊗[K] Half χ hχ :=
  haveI := isPerfPair_halfPairingWithNorms_restrict χ hχ hc ν
  TensorProduct.map (V ν).subtype (V ν).subtype ((B).restrict (V ν)).casimir

/-- The canonical element `Θ_ν` is the image in `f ⊗ f` of the Casimir of the form on `f_ν`. -/
theorem halfCanonicalElement_def (ν : I →₀ ℕ) :
    halfCanonicalElement χ hχ c hc ν =
      haveI := isPerfPair_halfPairingWithNorms_restrict χ hχ hc ν
      TensorProduct.map (V ν).subtype (V ν).subtype ((B).restrict (V ν)).casimir :=
  (rfl)

variable {χ hχ c}

variable (χ hχ c) in
/-- The canonical element `Θ_ν` lies in `f_ν ⊗ f_ν`. -/
theorem halfCanonicalElement_mem_range (ν : I →₀ ℕ) :
    halfCanonicalElement χ hχ c hc ν ∈
      LinearMap.range (TensorProduct.map (V ν).subtype (V ν).subtype) := by
  rw [halfCanonicalElement]
  exact LinearMap.mem_range_self _ _

/-- Pairing an element with the multidegree component `ν` sees only its own component there. -/
private theorem apply_eq_restrict_decompose (ν : I →₀ ℕ) (x : Half χ hχ) (y : V ν) :
    B x y = (B).restrict (V ν) (DirectSum.decompose (V) x ν) y := by
  have h := (B).apply_decompose_left_eq_apply_decompose_right (V)
    (fun _ _ h _ hx _ hy =>
      halfPairingWithNorms_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ c h hx hy) ν x y
  rw [DirectSum.decompose_of_mem_same _ y.property] at h
  simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using h.symm

/-- **The reproducing property.** Contracting the first factor of `Θ_ν` with `x` gives the
degree-`ν` component of `x`. -/
@[simp]
theorem lid_rTensor_halfCanonicalElement (ν : I →₀ ℕ) (x : Half χ hχ) :
    TensorProduct.lid K _ ((B x).rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν)) =
      π ν x := by
  have := isPerfPair_halfPairingWithNorms_restrict χ hχ hc ν
  have h : B x ∘ₗ (V ν).subtype = (B).restrict (V ν) (DirectSum.decompose (V) x ν) :=
    LinearMap.ext (apply_eq_restrict_decompose ν x)
  rw [halfCanonicalElement, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
    ← LinearMap.lTensor_rTensor_comm, LinearMap.lid_lTensor_apply, ← LinearMap.rTensor_comp_apply,
    h, LinearMap.lid_rTensor_casimir]
  simp only [GradedAlgebra.proj_apply, Submodule.subtype_apply]

include hc in
/-- Two tensors with the same contractions of the first factor are equal. -/
private theorem eq_of_forall_lid_rTensor_eq {s t : Half χ hχ ⊗[K] Half χ hχ}
    (h : ∀ x, TensorProduct.lid K _ ((B x).rTensor (Half χ hχ) s) =
      TensorProduct.lid K _ ((B x).rTensor (Half χ hχ) t)) : s = t := by
  rw [← sub_eq_zero]
  refine tensor_eq_zero_of_forall_rTensor_eq_zero (fun x => B x)
    (halfPairingWithNorms_nondegenerate χ hχ c hc).2 _ fun x => ?_
  rw [map_sub, sub_eq_zero]
  exact (TensorProduct.lid K _).injective (h x)

/-- The reproducing property characterizes `Θ_ν`. -/
theorem eq_halfCanonicalElement_iff {ν : I →₀ ℕ} {t : Half χ hχ ⊗[K] Half χ hχ} :
    t = halfCanonicalElement χ hχ c hc ν ↔
      ∀ x, TensorProduct.lid K _ ((B x).rTensor (Half χ hχ) t) = π ν x :=
  ⟨by rintro rfl; simp, fun h => eq_of_forall_lid_rTensor_eq hc fun x => by simp [h]⟩

/-- The canonical element is computed by every basis of the multidegree component. -/
theorem halfCanonicalElement_eq_sum {ν : I →₀ ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ K (V ν)) :
    halfCanonicalElement χ hχ c hc ν =
      ∑ i, (((B).restrict (V ν)).dualBasis
        (halfPairingWithNorms_restrict_nondegenerate χ hχ c hc ν) b i : Half χ hχ) ⊗ₜ[K]
          (b i : Half χ hχ) := by
  have := isPerfPair_halfPairingWithNorms_restrict χ hχ hc ν
  have h := (((B).restrict (V ν)).sum_tmul_eq_casimir_iff b
    (((B).restrict (V ν)).dualBasis (halfPairingWithNorms_restrict_nondegenerate χ hχ c hc ν) b)
    b).mpr fun i j => LinearMap.BilinForm.apply_dualBasis_right _
      ((isSymm_halfPairingWithNorms χ hχ c).restrict (V ν)) b i j
  rw [halfCanonicalElement, ← h, map_sum]
  simp only [TensorProduct.map_tmul, Submodule.subtype_apply]

/-- If `a` and `b` map the elements of degree `ν` of the half algebra into `S` and `T`, then the
image of the canonical element of degree `ν` under `a ⊗ b` lies in `S ⊗ T`. -/
theorem map_halfCanonicalElement_mem_range {A A' : Type*} [Semiring A] [Algebra K A] [Semiring A']
    [Algebra K A'] (a : Half χ hχ →ₐ[K] A) (b : Half χ hχ →ₐ[K] A') {ν : I →₀ ℕ}
    {S : Submodule K A} {T : Submodule K A'} (ha : ∀ z ∈ V ν, a z ∈ S) (hb : ∀ z ∈ V ν, b z ∈ T) :
    Algebra.TensorProduct.map a b (halfCanonicalElement χ hχ c hc ν) ∈
      LinearMap.range (TensorProduct.map S.subtype T.subtype) := by
  obtain ⟨t, ht⟩ := halfCanonicalElement_mem_range χ hχ c hc ν
  refine ⟨TensorProduct.map (a.toLinearMap.restrict ha) (b.toLinearMap.restrict hb) t, ?_⟩
  simp only [← ht, ← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq, TensorProduct.map_map]
  exact congr(TensorProduct.map $(LinearMap.subtype_comp_restrict (f := a.toLinearMap) ha)
    $(LinearMap.subtype_comp_restrict (f := b.toLinearMap) hb) t)

/-- In degree zero the canonical element is `1 ⊗ 1`. -/
@[simp]
theorem halfCanonicalElement_zero : halfCanonicalElement χ hχ c hc 0 = 1 ⊗ₜ[K] 1 := by
  refine ((eq_halfCanonicalElement_iff hc).mpr fun x => ?_).symm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    ((halfGradedPiece_zero χ hχ).le (DirectSum.decompose (V) x 0).property)
  have h := apply_eq_restrict_decompose (c := c) 0 x ⟨1, SetLike.one_mem_graded _⟩
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, ← hr] at h
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h, GradedAlgebra.proj_apply, ← hr]
  simp

/-- The canonical element is symmetric. -/
@[simp]
theorem comm_halfCanonicalElement (ν : I →₀ ℕ) :
    TensorProduct.comm K _ _ (halfCanonicalElement χ hχ c hc ν) =
      halfCanonicalElement χ hχ c hc ν := by
  have := isPerfPair_halfPairingWithNorms_restrict χ hχ hc ν
  have hflip : LinearMap.flip ((B).restrict (V ν)) = (B).restrict (V ν) :=
    LinearMap.ext₂ fun x y => ((isSymm_halfPairingWithNorms χ hχ c).restrict (V ν)).eq y x
  -- `rw [hflip]` fails under `casimir`, because its `IsPerfPair` instance depends on the form.
  have h (r : LinearMap.BilinForm K (V ν)) [r.IsPerfPair] (hr : r = (B).restrict (V ν)) :
      r.casimir = ((B).restrict (V ν)).casimir := by subst hr; rfl
  rw [halfCanonicalElement, ← TensorProduct.map_comm, ← LinearMap.casimir_flip, h _ hflip]

/-- A linear map on the second factor of `Θ_ν` is the interchange of the same map on the first. -/
theorem lTensor_halfCanonicalElement {M : Type*} [AddCommMonoid M] [Module K M]
    (g : Half χ hχ →ₗ[K] M) (ν : I →₀ ℕ) :
    g.lTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) =
      TensorProduct.comm K _ _ (g.rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν)) := by
  conv_lhs => rw [← comm_halfCanonicalElement]
  exact LinearMap.lTensor_comm g _

/-- **Adjoint maps on the two factors.** If `F` is adjoint to `G` for the form, and the
degree-`μ` component of `F x` is `H` applied to the degree-`ν` component of `x`, then
`(G ⊗ 1) Θ_μ = (1 ⊗ H) Θ_ν`. -/
theorem rTensor_halfCanonicalElement_eq_lTensor {μ ν : I →₀ ℕ} {F G H : Module.End K (Half χ hχ)}
    (hadj : ∀ x y, B (F x) y = B x (G y)) (hproj : ∀ x, π μ (F x) = H (π ν x)) :
    G.rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc μ) =
      H.lTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) := by
  refine eq_of_forall_lid_rTensor_eq hc fun x => ?_
  have h : B x ∘ₗ G = B (F x) := LinearMap.ext fun y => (hadj x y).symm
  rw [← LinearMap.rTensor_comp_apply, h, lid_rTensor_halfCanonicalElement, hproj,
    ← LinearMap.lTensor_rTensor_comm, LinearMap.lid_lTensor_apply,
    lid_rTensor_halfCanonicalElement]

/-- **The left skew derivative on the first factor is left multiplication on the second**:
`cᵢ (Lᵢ ⊗ 1) Θ_(ν + αᵢ) = (1 ⊗ θᵢ ·) Θ_ν`. -/
theorem rTensor_halfRemove_halfCanonicalElement (ν : I →₀ ℕ) (i : I) :
    c i • (halfRemove χ hχ i).toLinearMap.rTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc (ν + Finsupp.single i 1)) =
      (LinearMap.mulLeft K (halfGenerator χ hχ i)).lTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc ν) := by
  rw [← LinearMap.smul_apply, ← LinearMap.rTensor_smul]
  exact rTensor_halfCanonicalElement_eq_lTensor hc (F := LinearMap.mulLeft K (halfGenerator χ hχ i))
    (fun x y => by simp) fun x => proj_halfGenerator_mul χ hχ ν i x

/-- **The right skew derivative on the first factor is right multiplication on the second**:
`cᵢ (Rᵢ ⊗ 1) Θ_(ν + αᵢ) = (1 ⊗ · θᵢ) Θ_ν`. -/
theorem rTensor_halfRemoveRight_halfCanonicalElement (ν : I →₀ ℕ) (i : I) :
    c i • (halfRemoveRight χ hχ i).rTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc (ν + Finsupp.single i 1)) =
      (LinearMap.mulRight K (halfGenerator χ hχ i)).lTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc ν) := by
  rw [← LinearMap.smul_apply, ← LinearMap.rTensor_smul]
  exact rTensor_halfCanonicalElement_eq_lTensor hc
    (F := LinearMap.mulRight K (halfGenerator χ hχ i))
    (fun x y => by simp [halfPairingWithNorms_mul_generator_left])
    fun x => proj_mul_halfGenerator χ hχ ν i x

/-- The left skew derivative on the second factor is left multiplication on the first:
`cᵢ (1 ⊗ Lᵢ) Θ_(ν + αᵢ) = (θᵢ · ⊗ 1) Θ_ν`. -/
theorem lTensor_halfRemove_halfCanonicalElement (ν : I →₀ ℕ) (i : I) :
    c i • (halfRemove χ hχ i).toLinearMap.lTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc (ν + Finsupp.single i 1)) =
      (LinearMap.mulLeft K (halfGenerator χ hχ i)).rTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc ν) := by
  rw [lTensor_halfCanonicalElement, ← map_smul, rTensor_halfRemove_halfCanonicalElement,
    lTensor_halfCanonicalElement, TensorProduct.comm_comm]

/-- The right skew derivative on the second factor is right multiplication on the first:
`cᵢ (1 ⊗ Rᵢ) Θ_(ν + αᵢ) = (· θᵢ ⊗ 1) Θ_ν`. -/
theorem lTensor_halfRemoveRight_halfCanonicalElement (ν : I →₀ ℕ) (i : I) :
    c i • (halfRemoveRight χ hχ i).lTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc (ν + Finsupp.single i 1)) =
      (LinearMap.mulRight K (halfGenerator χ hχ i)).rTensor (Half χ hχ)
        (halfCanonicalElement χ hχ c hc ν) := by
  rw [lTensor_halfCanonicalElement, ← map_smul, rTensor_halfRemoveRight_halfCanonicalElement,
    lTensor_halfCanonicalElement, TensorProduct.comm_comm]

/-- The left skew derivative `Lᵢ` kills the first factor of `Θ_ν` when `αᵢ` does not occur in
`ν`. -/
@[simp]
theorem rTensor_halfRemove_halfCanonicalElement_eq_zero {ν : I →₀ ℕ} {i : I} (hν : ν i = 0) :
    (halfRemove χ hχ i).toLinearMap.rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) = 0 := by
  refine (hc i).smul_left_cancel.mp ?_
  rw [smul_zero, ← LinearMap.smul_apply, ← LinearMap.rTensor_smul,
    rTensor_halfCanonicalElement_eq_lTensor hc (ν := ν) (H := 0)
      (F := LinearMap.mulLeft K (halfGenerator χ hχ i)) (fun x y => by simp)
      fun x => proj_halfGenerator_mul_eq_zero χ hχ hν x]
  simp

/-- The right skew derivative `Rᵢ` kills the first factor of `Θ_ν` when `αᵢ` does not occur in
`ν`. -/
@[simp]
theorem rTensor_halfRemoveRight_halfCanonicalElement_eq_zero {ν : I →₀ ℕ} {i : I}
    (hν : ν i = 0) :
    (halfRemoveRight χ hχ i).rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) = 0 := by
  refine (hc i).smul_left_cancel.mp ?_
  rw [smul_zero, ← LinearMap.smul_apply, ← LinearMap.rTensor_smul,
    rTensor_halfCanonicalElement_eq_lTensor hc (ν := ν) (H := 0)
      (F := LinearMap.mulRight K (halfGenerator χ hχ i))
      (fun x y => by simp [halfPairingWithNorms_mul_generator_left])
      fun x => proj_mul_halfGenerator_eq_zero χ hχ hν x]
  simp

/-- The left skew derivative `Lᵢ` kills the second factor of `Θ_ν` when `αᵢ` does not occur in
`ν`. -/
@[simp]
theorem lTensor_halfRemove_halfCanonicalElement_eq_zero {ν : I →₀ ℕ} {i : I} (hν : ν i = 0) :
    (halfRemove χ hχ i).toLinearMap.lTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) = 0 := by
  rw [lTensor_halfCanonicalElement, rTensor_halfRemove_halfCanonicalElement_eq_zero hc hν, map_zero]

/-- The right skew derivative `Rᵢ` kills the second factor of `Θ_ν` when `αᵢ` does not occur in
`ν`. -/
@[simp]
theorem lTensor_halfRemoveRight_halfCanonicalElement_eq_zero {ν : I →₀ ℕ} {i : I}
    (hν : ν i = 0) :
    (halfRemoveRight χ hχ i).lTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) = 0 := by
  rw [lTensor_halfCanonicalElement, rTensor_halfRemoveRight_halfCanonicalElement_eq_zero hc hν,
    map_zero]

/-- **A diagonal scaling of the first factor** multiplies `Θ_ν` by `∏ᵢ dᵢ^(νᵢ)`. -/
@[simp]
theorem rTensor_halfScale_halfCanonicalElement (d : I → K) (ν : I →₀ ℕ) :
    (halfScale χ hχ d).toLinearMap.rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) =
      (ν.prod fun i n => d i ^ n) • halfCanonicalElement χ hχ c hc ν := by
  classical
  rw [halfCanonicalElement_eq_sum hc (Module.finBasis K (V ν)), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    halfScale_eq_smul_of_mem_halfGradedPiece χ hχ d (Subtype.property _), TensorProduct.smul_tmul']

/-- A diagonal scaling of the second factor multiplies `Θ_ν` by `∏ᵢ dᵢ^(νᵢ)`. -/
@[simp]
theorem lTensor_halfScale_halfCanonicalElement (d : I → K) (ν : I →₀ ℕ) :
    (halfScale χ hχ d).toLinearMap.lTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) =
      (ν.prod fun i n => d i ^ n) • halfCanonicalElement χ hχ c hc ν := by
  rw [lTensor_halfCanonicalElement, rTensor_halfScale_halfCanonicalElement, map_smul,
    comm_halfCanonicalElement]

/-- The augmentation kills the first factor of `Θ_ν` for `ν ≠ 0`. -/
@[simp]
theorem rTensor_halfAugmentation_halfCanonicalElement_eq_zero {ν : I →₀ ℕ} (hν : ν ≠ 0) :
    (halfAugmentation χ hχ).toLinearMap.rTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) =
      0 := by
  classical
  rw [halfCanonicalElement_eq_sum hc (Module.finBasis K (V ν)), map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    simp [halfAugmentation_eq_zero_of_mem _ _ hν (Subtype.property _)]

/-- The augmentation kills the second factor of `Θ_ν` for `ν ≠ 0`. -/
@[simp]
theorem lTensor_halfAugmentation_halfCanonicalElement_eq_zero {ν : I →₀ ℕ} (hν : ν ≠ 0) :
    (halfAugmentation χ hχ).toLinearMap.lTensor (Half χ hχ) (halfCanonicalElement χ hχ c hc ν) =
      0 := by
  rw [lTensor_halfCanonicalElement, rTensor_halfAugmentation_halfCanonicalElement_eq_zero hc hν,
    map_zero]

/-- In degree `αᵢ` the canonical element is `cᵢ⁻¹ θᵢ ⊗ θᵢ`. -/
@[simp]
theorem halfCanonicalElement_single (i : I) :
    halfCanonicalElement χ hχ c hc (Finsupp.single i 1) =
      (c i)⁻¹ • (halfGenerator χ hχ i ⊗ₜ[K] halfGenerator χ hχ i) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_rTensor_halfRemove_eq_zero (fun j => ?_) ?_
  · rw [map_sub, sub_eq_zero]
    by_cases hij : j = i
    · subst hij
      have h := rTensor_halfRemove_halfCanonicalElement (χ := χ) (hχ := hχ) hc 0 j
      rw [zero_add, halfCanonicalElement_zero] at h
      rw [(eq_inv_smul_iff₀ (hc j).ne_zero).2 h]
      simp
    · rw [rTensor_halfRemove_halfCanonicalElement_eq_zero hc (Finsupp.single_eq_of_ne hij)]
      simp [hij]
  · rw [map_sub, rTensor_halfAugmentation_halfCanonicalElement_eq_zero hc (by simp)]
    simp

end TauCeti
