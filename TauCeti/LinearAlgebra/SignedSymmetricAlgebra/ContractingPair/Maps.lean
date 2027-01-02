/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Polynomial

/-!
# Changing the labels of a Koszul–Tate pair

Applying a linear map to both copies of the labels preserves the antifield number,
the differential and the normalized homotopy. In symmetric and exterior coordinates
the induced algebra map is the usual tensor product of the two functorial maps.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open SignedSym
open scoped TensorProduct

variable {R V W U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U] (f : V →ₗ[R] W)

local notation "G" => grading R V
local notation "G'" => grading R W
local notation "T" => SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V
local notation "T'" => SymmetricAlgebra R W ⊗[R] ExteriorAlgebra R W

/-- Applying the same map to both copies of the label module preserves the pair grading. -/
theorem isHomogeneous_prodMap :
    LinearMap.IsHomogeneous (f.prodMap f) (grading R V).piece (grading R W).piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun p x hx ↦ ?_
  rw [mem_grading_iff] at hx
  rw [add_zero, mem_grading_iff]
  exact ⟨fun h ↦ by simp [hx.1 h], fun h ↦ by simp [hx.2 h]⟩

/-- Change the labels of both the even and odd generators by the same linear map. -/
def pairMap : SignedSym G →ₐ[R] SignedSym G' :=
  SignedSym.map G G' (f.prodMap f) (isHomogeneous_prodMap f)

theorem pairMap_def : pairMap f = SignedSym.map G G' (f.prodMap f) (isHomogeneous_prodMap f) :=
  (rfl)

@[simp] theorem pairMap_id : pairMap (LinearMap.id : V →ₗ[R] V) = AlgHom.id R (SignedSym G) := by
  apply SignedSym.hom_ext G
  rintro ⟨x, y⟩
  simp [pairMap]

/-- Relabelling in two steps is relabelling by the composite. -/
@[simp] theorem pairMap_comp_pairMap (g : W →ₗ[R] U) :
    (pairMap g).comp (pairMap f) = pairMap (g.comp f) := by
  apply SignedSym.hom_ext G
  rintro ⟨x, y⟩
  simp [pairMap]

theorem pairMap_pairMap (g : W →ₗ[R] U) (a : SignedSym G) :
    pairMap g (pairMap f a) = pairMap (g.comp f) a := by
  rw [← AlgHom.comp_apply, pairMap_comp_pairMap]

/-- Relabelling preserves the antifield number in the signed algebra. -/
theorem pairMap_mem_signedSymPiece {p : ℤ} {a : SignedSym G} (ha : a ∈ signedSymPiece G p) :
    pairMap f a ∈ signedSymPiece G' p := by
  rw [pairMap, ← gradedMap_apply]
  exact Graded.map_mem _ ha

@[simp] theorem pairMap_c (x : V) : pairMap f (c R V x) = c R W (f x) := by
  simp [pairMap, c_apply]

@[simp] theorem pairMap_z (x : V) : pairMap f (z R V x) = z R W (f x) := by
  simp [pairMap, z_apply]

/-- Relabelling in the signed algebra commutes with the pair differential. -/
theorem differential_pairMap (a : SignedSym G) :
    differential R W (pairMap f a) = pairMap f (differential R V a) := by
  rw [differential_eq_endDerivation, differential_eq_endDerivation]
  exact endDerivation_map (isHomogeneous_lower R V) (isHomogeneous_lower R W)
    (isHomogeneous_prodMap f) (fun x ↦ by simp) a

/-- The normalized homotopy in the signed algebra is natural in the labels. -/
theorem homotopy_pairMap [Algebra ℚ R] (a : SignedSym G) :
    homotopy R W (pairMap f a) = pairMap f (homotopy R V a) := by
  rw [homotopy_eq_radialHomotopy, homotopy_eq_radialHomotopy]
  exact radialHomotopy_map (isHomogeneous_raise R V) (isHomogeneous_raise R W)
    (isHomogeneous_prodMap f) (fun x ↦ by simp) a

/-- The tensor product of the induced maps of the symmetric and exterior algebras. -/
def tensorMap : T →ₐ[R] T' :=
  Algebra.TensorProduct.map (SymmetricAlgebra.map R f) (ExteriorAlgebra.map f)

@[simp] theorem tensorMap_tmul (x : SymmetricAlgebra R V) (y : ExteriorAlgebra R V) :
    tensorMap f (x ⊗ₜ[R] y) = SymmetricAlgebra.map R f x ⊗ₜ[R] ExteriorAlgebra.map f y :=
  (rfl)

@[simp] theorem tensorMap_id : tensorMap (LinearMap.id : V →ₗ[R] V) = AlgHom.id R T := by
  simp [tensorMap]

@[simp] theorem tensorMap_comp_tensorMap (g : W →ₗ[R] U) :
    (tensorMap g).comp (tensorMap f) = tensorMap (g.comp f) := by
  rw [tensorMap, tensorMap, ← Algebra.TensorProduct.map_comp,
    SymmetricAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, tensorMap]

theorem tensorMap_tensorMap (g : W →ₗ[R] U) (a : T) :
    tensorMap g (tensorMap f a) = tensorMap (g.comp f) a := by
  rw [← AlgHom.comp_apply, tensorMap_comp_tensorMap]

variable [Invertible (2 : R)]

/-- The comparison with the tensor product is natural in the label module. -/
@[simp] theorem tensorMap_tensorEquiv (a : SignedSym G) :
    tensorMap f (tensorEquiv R V a) = tensorEquiv R W (pairMap f a) := by
  have h : (tensorMap f).comp (tensorEquiv R V).toAlgHom =
      (tensorEquiv R W).toAlgHom.comp (pairMap f) := by
    apply SignedSym.hom_ext G
    rintro ⟨x, y⟩
    have hxy : generator G (x, y) = c R V x + z R V y := by
      rw [c_apply, z_apply, ← map_add]
      simp
    rw [hxy]
    simp
  exact DFunLike.congr_fun h a

/-- Changing the label module preserves antifield number in tensor coordinates. -/
theorem tensorMap_mem_tensorPiece {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    tensorMap f a ∈ tensorPiece R W p := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [tensorMap_tensorEquiv, tensorEquiv_mem_tensorPiece_iff]
  exact pairMap_mem_signedSymPiece f ha

/-- The tensor differential commutes with changes of labels. -/
@[simp] theorem tensorDifferential_tensorMap (a : T) :
    tensorDifferential R W (tensorMap f a) = tensorMap f (tensorDifferential R V a) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  simp [differential_pairMap]

/-- The normalized tensor homotopy commutes with changes of labels. -/
@[simp] theorem tensorHomotopy_tensorMap [Algebra ℚ R] (a : T) :
    tensorHomotopy R W (tensorMap f a) = tensorMap f (tensorHomotopy R V a) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  simp [homotopy_pairMap]

end TauCeti.KoszulTate
