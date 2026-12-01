/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Bound

/-!
# Lengths in the Euclidean dual of a Hermitian lattice

The Gram matrix of a definite adelic frame is positive definite at every complex embedding.
In trace-normalized coordinates the Euclidean dual of a Hermitian lattice consequently has a
lower bound on its nonzero lengths in terms of the discriminant and the integral dual index.
This is the input on the dual side of Euclidean transference for finding short independent
vectors in the original lattice.

The discriminant and index bound is transported from
`LinearMap.finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_trace_apply_self`.
-/

public noncomputable section

open Matrix NumberField NumberField.IsCMField
open scoped ComplexOrder RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- The Hermitian pairing of the rational Gram matrix, conjugate-linear in its first argument. -/
def gramForm {s : ι → ℤˣ} (V : FramedHermitianSpace E s) :
    (ι → E) →ₛₗ[((complexConj E).restrictScalars ℚ).toRingHom] (ι → E) →ₗ[E] E :=
  Matrix.toLinearMapₛₗ₂' E ((complexConj E).restrictScalars ℚ).toRingHom (RingHom.id E) V.gram

/-- The Gram pairing in rational coordinates. -/
@[simp] theorem gramForm_apply {s : ι → ℤˣ} (V : FramedHermitianSpace E s) (x y : ι → E) :
    V.gramForm x y = star x ⬝ᵥ (V.gram *ᵥ y) := by
  have hconj (a : E) : ((complexConj E).restrictScalars ℚ).toRingHom a = star a := (rfl)
  simp only [gramForm, Matrix.toLinearMapₛₗ₂'_apply, dotProduct, mulVec, Finset.mul_sum,
    hconj, RingHom.id_apply, smul_eq_mul, Pi.star_apply, mul_comm, mul_left_comm]

/-- The Hermitian dual over the ring of integers, with respect to the rational Gram pairing. -/
def gramDual {s : ι → ℤˣ} (V : FramedHermitianSpace E s) (L : Submodule (𝓞 E) (ι → E)) :
    Submodule (𝓞 E) (ι → E) :=
  V.gramForm.dualSubmodule (fun a ↦ Submodule.mem_one.mpr ⟨ringOfIntegersComplexConj E a, rfl⟩) L

/-- Membership of the Hermitian dual is integrality of all Gram pairings against the lattice. -/
@[simp] theorem mem_gramDual_iff {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (L : Submodule (𝓞 E) (ι → E)) (x : ι → E) :
    x ∈ V.gramDual L ↔ ∀ y ∈ L, V.gramForm x y ∈ (algebraMap (𝓞 E) E).range := by
  rw [gramDual, LinearMap.mem_dualSubmodule]
  simp only [Submodule.mem_one, RingHom.mem_range]

variable (V : FramedHermitianSpace E (1 : ι → ℤˣ))

/-- A definite adelic frame has positive definite Gram matrix at every complex embedding. -/
theorem posDef_map_gram (φ : E →+* ℂ) : (V.gram.map φ).PosDef := by
  let w := InfinitePlace.mk φ
  let f : InfiniteAdeleRing E →+* ℂ :=
    (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
  have hf (a : InfiniteAdeleRing E) : f (star a) = star (f a) :=
    InfiniteAdeleRing.extensionEmbedding_star_apply a w
  have hw : f.comp (algebraMap E (InfiniteAdeleRing E)) = w.embedding := by
    ext x
    -- Expose the completion coordinate so the lemmas on diagonal embeddings apply.
    change InfinitePlace.Completion.extensionEmbedding w
      ((algebraMap E (InfiniteAdeleRing E) x) w) = w.embedding x
    rw [InfiniteAdeleRing.algebraMap_apply, InfinitePlace.Completion.extensionEmbedding_coe]
    rfl
  let A := (V.frame.1 : Matrix ι ι (InfiniteAdeleRing E))
  have hA : star A * V.gram.map (algebraMap E (InfiniteAdeleRing E)) * A = 1 := by
    simpa [A] using V.star_mul_gram_mul_fst
  have heq : star (A.map f) * V.gram.map w.embedding * A.map f = 1 := by
    have h := congrArg (Matrix.map · f) hA
    simpa only [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, hw,
      Matrix.map_one f (map_zero f) (map_one f), star_eq_conjTranspose,
      Matrix.conjTranspose_map f hf] using h
  have hpos : (V.gram.map w.embedding).PosDef := by
    apply (V.frame.1.isUnit.map f.mapMatrix).posDef_star_left_conjugate_iff.mp
    simpa only [RingHom.mapMatrix_apply, A, heq] using (Matrix.PosDef.one :
      (1 : Matrix ι ι ℂ).PosDef)
  -- The conjugate embedding transposes the Hermitian matrix, preserving positivity.
  rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding w) with h | h
  · exact h ▸ hpos
  · rw [← h]
    convert hpos.transpose using 1
    ext i j
    simpa only [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      ComplexEmbedding.conjugate, RingHom.star_apply] using
        congrFun (congrFun hpos.isHermitian.eq j) i

/-- The discriminant–index bound on squared length in the Euclidean dual of the image of `L`
under the trace coordinates. The index is `[L∨ : L ∩ L∨]`, where `L∨` is the Hermitian dual
of `L`. For an infinite index the left side is zero. The real dual vector need not be
supplied as the image of a rational vector. -/
theorem finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_norm_sq_of_mem_dual
    (L : Submodule (𝓞 E) (ι → E)) (hL : Submodule.span ℚ (L : Set (ι → E)) = ⊤)
    {u : EuclideanSpace ℂ (ι × InfinitePlace E)} (hu₀ : u ≠ 0)
    (hu : u ∈ ZLattice.dual ((L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ))) :
    (Module.finrank ℚ E : ℝ) * ((NumberField.discr E).natAbs ^ 2 *
        (L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup) : ℝ) ^
      (-(Module.finrank ℚ E : ℝ)⁻¹) ≤ ‖u‖ ^ 2 := by
  rw [V.dual_map_traceCoords (L.restrictScalars ℤ) hL] at hu
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
  have hx₀ : x ≠ 0 := by
    intro h
    exact hu₀ (by simp [h])
  have htrace (y : ι → E) (hy : y ∈ L) :
      Algebra.trace ℚ E (V.gramForm x y) ∈ (algebraMap ℤ ℚ).range := by
    simpa only [V.gramForm_apply, ← V.traceForm_apply, Submodule.mem_one, RingHom.mem_range] using
      ((LinearMap.BilinForm.mem_dualSubmodule V.traceForm).mp hx y hy)
  have hpos (φ : E →+* ℂ) : 0 < φ (V.gramForm x x) := by
    have hne : (φ ∘ x) ≠ 0 := fun h ↦ hx₀ (funext fun i ↦
      φ.injective ((congrFun h i).trans (map_zero φ).symm))
    have hstar : φ ∘ star x = star (φ ∘ x) := funext fun i ↦ by
      simp [Function.comp_apply, star_eq_complexConj, complexEmbedding_complexConj]
    have hmul : φ ∘ (V.gram *ᵥ x) = V.gram.map φ *ᵥ (φ ∘ x) :=
      funext fun i ↦ φ.map_mulVec V.gram x i
    rw [V.gramForm_apply, RingHom.map_dotProduct, hstar, hmul]
    exact (V.posDef_map_gram φ).dotProduct_mulVec_pos hne
  have hne : V.gramForm x x ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact fun h ↦ (hpos w.embedding).ne' ((congrArg w.embedding h).trans (map_zero _))
  have hσ (a : 𝓞 E) :
      ((complexConj E).restrictScalars ℚ).toRingHom (algebraMap (𝓞 E) E a) ∈
        (1 : Submodule (𝓞 E) E) :=
    Submodule.mem_one.mpr ⟨ringOfIntegersComplexConj E a, rfl⟩
  have h := LinearMap.finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_trace_apply_self
    (σ := (complexConj E).restrictScalars ℚ) (V.gramForm) hσ L hne
    (fun φ ↦ (hpos φ).le) htrace
  have hnorm : (Algebra.trace ℚ E (V.gramForm x x) : ℝ) = ‖V.traceCoords x‖ ^ 2 := by
    rw [V.gramForm_apply, ← V.inner_traceCoords, real_inner_self_eq_norm_sq]
  simpa only [gramDual, LinearMap.restrictScalars_apply] using h.trans_eq hnorm

end TauCeti.FramedHermitianSpace
