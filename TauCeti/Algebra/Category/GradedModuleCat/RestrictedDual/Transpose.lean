/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Functor

/-!
# Transposing balanced pairings between graded modules

An equivariant graded pairing into the ground ring can be read in either variable.
Transposition again has finite degree support because each vector does.

Adapted from the unpublished `RestrictedDualTranspose.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace AlgHom

open TauCeti TauCeti.GradedModuleCat CategoryTheory
universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (hℬ : ⨆ i, ℬ i = ⊤)
    (d : A →ₐ[k] Bᵐᵒᵖ) (hd : ∀ i (a : A), a ∈ 𝒜 i → (d a).unop ∈ ℬ i)
    (h𝒜 : ⨆ i, 𝒜 i = ⊤)
    (inv : ∀ a, (e (d a).unop).unop = a)
    {M : GradedModuleCat.{max u v} 𝒜} {N : GradedModuleCat.{max u v} ℬ}

private def transposeValues (g : N ⟶ restrictedDual e he hℬ M) : M →ₗ[k] Module.Dual k N :=
  ((restrictedDualEval e he hℬ M).comp (g.hom.restrictScalars k)).flip

private theorem transpose_piece (g : N ⟶ restrictedDual e he hℬ M) {p : ℤ} {m : M}
    (hm : m ∈ M.grading.piece p) : transposeValues e he hℬ g m ∈ N.grading.homPiece k p := by
  rw [InternalGrading.mem_homPiece_iff]
  intro j n hn hj
  exact (mem_restrictedDual_piece_iff e he hℬ M j (g.hom n)).1 (map_mem g hn) p m hm (by omega)

private theorem transpose_mem (g : N ⟶ restrictedDual e he hℬ M) (m : M) :
    transposeValues e he hℬ g m ∈ restrictedDualCarrier N := by
  induction m using DirectSum.Decomposition.inductionOn M.grading.piece with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | homogeneous x =>
    exact mem_restrictedDualCarrier_of_homogeneous (transpose_piece e he hℬ g x.prop)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

private def transposeLinear (g : N ⟶ restrictedDual e he hℬ M) :
    M →ₗ[k] restrictedDual d hd h𝒜 N :=
  (restrictedDualRealize d hd h𝒜 N).symm.toLinearMap ∘ₗ
    (transposeValues e he hℬ g).codRestrict (restrictedDualCarrier N) (transpose_mem e he hℬ g)

private theorem restrictedDualEval_transposeLinear (g : N ⟶ restrictedDual e he hℬ M) (m : M) :
    restrictedDualEval d hd h𝒜 N (transposeLinear e he hℬ d hd h𝒜 g m) =
      transposeValues e he hℬ g m := by
  simp [transposeLinear]

/-- Transpose an equivariant graded pairing with opposed coefficient actions. -/
def restrictedTranspose (g : N ⟶ restrictedDual e he hℬ M) : M ⟶ restrictedDual d hd h𝒜 N :=
  ofHom {
    toAddHom := (transposeLinear e he hℬ d hd h𝒜 g).toAddHom
    map_smul' a m := restrictedDual_ext fun n ↦ by
      dsimp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, RingHom.id_apply]
      rw [restrictedDualEval_smul d hd h𝒜 N, restrictedDualEval_transposeLinear e he hℬ d hd h𝒜,
        restrictedDualEval_transposeLinear e he hℬ d hd h𝒜]
      simp [transposeValues, inv] }
    (LinearMap.isHomogeneous_def.mpr fun p m hm ↦ by
      rw [add_zero, mem_restrictedDual_piece_iff, ← InternalGrading.mem_homPiece_iff]
      simpa only [LinearMap.coe_mk, LinearMap.coe_toAddHom, restrictedDualEval_transposeLinear]
        using transpose_piece e he hℬ g hm)

/-- Transposition exchanges the arguments of the ground-valued pairing. -/
@[simp] theorem restrictedDualEval_transpose (g : N ⟶ restrictedDual e he hℬ M) (m : M) (n : N) :
    restrictedDualEval d hd h𝒜 N ((restrictedTranspose e he hℬ d hd h𝒜 inv g).hom m) n =
      restrictedDualEval e he hℬ M (g.hom n) m := by
  simp [restrictedTranspose, restrictedDualEval_transposeLinear, transposeValues]

/-- Precomposition of a pairing becomes postcomposition by the dual map. -/
theorem restrictedTranspose_comp {P : GradedModuleCat.{max u v} ℬ} (f : P ⟶ N)
    (g : N ⟶ restrictedDual e he hℬ M) :
    restrictedTranspose e he hℬ d hd h𝒜 inv (f ≫ g) =
      restrictedTranspose e he hℬ d hd h𝒜 inv g ≫ restrictedDualMap d hd h𝒜 f :=
  hom_ext <| LinearMap.ext fun m ↦ restrictedDual_ext fun n ↦ by simp

/-- Postcomposition by a dual map becomes precomposition by the original map. -/
theorem restrictedTranspose_comp_restrictedDualMap {P : GradedModuleCat.{max u v} 𝒜}
    (g : N ⟶ restrictedDual e he hℬ M) (f : P ⟶ M) :
    restrictedTranspose e he hℬ d hd h𝒜 inv (g ≫ restrictedDualMap e he hℬ f) =
      f ≫ restrictedTranspose e he hℬ d hd h𝒜 inv g :=
  hom_ext <| LinearMap.ext fun m ↦ restrictedDual_ext fun n ↦ by simp

/-- Transposing a sum of pairings gives the sum of their transposes. -/
@[simp] theorem restrictedTranspose_add (g h : N ⟶ restrictedDual e he hℬ M) :
    restrictedTranspose e he hℬ d hd h𝒜 inv (g + h) =
      restrictedTranspose e he hℬ d hd h𝒜 inv g + restrictedTranspose e he hℬ d hd h𝒜 inv h :=
  hom_ext <| LinearMap.ext fun m ↦ restrictedDual_ext fun n ↦ by simp

/-- Transposing the zero pairing gives the zero pairing. -/
@[simp] theorem restrictedTranspose_zero :
    restrictedTranspose e he hℬ d hd h𝒜 inv (0 : N ⟶ restrictedDual e he hℬ M) = 0 :=
  hom_ext <| LinearMap.ext fun m ↦ restrictedDual_ext fun n ↦ by simp

/-- Transposing twice with mutually inverse actions recovers the original pairing. -/
@[simp] theorem restrictedTranspose_restrictedTranspose
    (inv' : ∀ b, (d (e b).unop).unop = b) (g : N ⟶ restrictedDual e he hℬ M) :
    restrictedTranspose d hd h𝒜 e he hℬ inv' (restrictedTranspose e he hℬ d hd h𝒜 inv g) = g :=
  hom_ext <| LinearMap.ext fun n ↦ restrictedDual_ext fun m ↦ by simp

end AlgHom
