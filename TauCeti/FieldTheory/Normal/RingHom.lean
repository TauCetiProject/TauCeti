/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
import TauCeti.FieldTheory.Galois.Restriction

/-!
# Embeddings of a normal extension with varying ground embedding

A choice of prolongation of each embedding of the ground field identifies the embeddings of
the normal extension with pairs consisting of a ground embedding and an automorphism.
Precomposing a field embedding by an automorphism multiplies its second coordinate on
the right. Precomposing the chosen prolongation instead multiplies the second coordinate
on the left by the inverse automorphism.

In particular this describes complex embeddings of the algebraic closure of a number field.
If a weight attached to a label transforms by the inverse Galois action, the equivalence
allows the weights to be specified at one prolongation per ground embedding.
-/

public section

noncomputable section

namespace Normal

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L]
  (j : (K →+* Ω) → L →+* Ω) (hj : ∀ τ, (j τ).comp (algebraMap K L) = τ)

include hj in
private theorem restrict_comp_aut (τ : K →+* Ω) (g : L ≃ₐ[K] L) :
    ((j τ).comp (g : L →+* L)).comp (algebraMap K L) = τ := by
  ext x
  exact (congrArg (j τ) (g.commutes x)).trans (DFunLike.congr_fun (hj τ) x)

private theorem aut_mul_toRingHom (g h : L ≃ₐ[K] L) :
    ((g * h : L ≃ₐ[K] L) : L →+* L) = (g : L →+* L).comp h :=
  AlgEquiv.toRingHom_trans h g

variable [Normal K L]

/-- With one prolongation per ground embedding, record both the restriction of a field
embedding and the automorphism which recovers it from the chosen prolongation. -/
def ringHomEquivProd (j : (K →+* Ω) → L →+* Ω)
    (hj : ∀ τ, (j τ).comp (algebraMap K L) = τ) :
    (L →+* Ω) ≃ (K →+* Ω) × (L ≃ₐ[K] L) :=
  (Equiv.ofBijective (fun p : (K →+* Ω) × (L ≃ₐ[K] L) ↦ (j p.1).comp (p.2 : L →+* L)) (by
    constructor
    · rintro ⟨τ, g⟩ ⟨σ, h⟩ e
      have he : τ = σ := (restrict_comp_aut j hj τ g).symm.trans
        ((congrArg (fun φ : L →+* Ω ↦ φ.comp (algebraMap K L)) e).trans
          (restrict_comp_aut j hj σ h))
      subst σ
      exact Prod.ext rfl (AlgEquiv.ext fun x ↦ (j τ).injective (DFunLike.congr_fun e x))
    · intro σ
      let τ := σ.comp (algebraMap K L)
      let := τ.toAlgebra
      let f : L →ₐ[K] Ω := { toRingHom := j τ, commutes' := DFunLike.congr_fun (hj τ) }
      let g : L →ₐ[K] Ω := { toRingHom := σ, commutes' := fun _ ↦ rfl }
      obtain ⟨a, ha⟩ := f.exists_comp_eq_of_normal g
      exact ⟨(τ, a), RingHom.ext fun x ↦ DFunLike.congr_fun ha x⟩)).symm

@[simp]
theorem ringHomEquivProd_symm_apply (p : (K →+* Ω) × (L ≃ₐ[K] L)) :
    (ringHomEquivProd j hj).symm p = (j p.1).comp (p.2 : L →+* L) :=
  (rfl)

@[simp]
theorem ringHomEquivProd_apply_fst (σ : L →+* Ω) :
    (ringHomEquivProd j hj σ).1 = σ.comp (algebraMap K L) := by
  obtain ⟨p, rfl⟩ := (ringHomEquivProd j hj).symm.surjective σ
  rw [Equiv.apply_symm_apply, ringHomEquivProd_symm_apply, restrict_comp_aut j hj]

@[simp]
theorem ringHomEquivProd_apply_of_section (τ : K →+* Ω) :
    ringHomEquivProd j hj (j τ) = (τ, 1) := by
  rw [← Equiv.eq_symm_apply, ringHomEquivProd_symm_apply]
  exact RingHom.ext fun x ↦ (congrArg (j τ) (AlgEquiv.one_apply (R := K) x)).symm

/-- Precomposing a label by an automorphism multiplies the second coordinate on the right. -/
@[simp]
theorem ringHomEquivProd_comp (σ : L →+* Ω) (g : L ≃ₐ[K] L) :
    ringHomEquivProd j hj (σ.comp (g : L →+* L)) =
      ((ringHomEquivProd j hj σ).1, (ringHomEquivProd j hj σ).2 * g) := by
  obtain ⟨p, rfl⟩ := (ringHomEquivProd j hj).symm.surjective σ
  rw [← Equiv.eq_symm_apply, Equiv.apply_symm_apply, ringHomEquivProd_symm_apply,
    ringHomEquivProd_symm_apply, aut_mul_toRingHom, RingHom.comp_assoc]

/-- Recover the embedding from the section and its second coordinate. -/
@[simp]
theorem comp_ringHomEquivProd_apply_snd (σ : L →+* Ω) :
    (j (σ.comp (algebraMap K L))).comp ((ringHomEquivProd j hj σ).2 : L →+* L) = σ := by
  have e := (ringHomEquivProd j hj).symm_apply_apply σ
  rwa [ringHomEquivProd_symm_apply, ringHomEquivProd_apply_fst] at e

@[simp]
theorem ringHomEquivProd_apply_snd_apply (σ : L →+* Ω) (x : L) :
    j (σ.comp (algebraMap K L)) ((ringHomEquivProd j hj σ).2 x) = σ x :=
  DFunLike.congr_fun (comp_ringHomEquivProd_apply_snd j hj σ) x

/-- Changing the chosen prolongations by `h` multiplies the second coordinate on the left
by the inverse of the automorphism at the restricted embedding. -/
theorem ringHomEquivProd_change_section
    (j' : (K →+* Ω) → L →+* Ω) (hj' : ∀ τ, (j' τ).comp (algebraMap K L) = τ)
    (h : (K →+* Ω) → L ≃ₐ[K] L) (he : ∀ τ, j' τ = (j τ).comp (h τ : L →+* L))
    (σ : L →+* Ω) :
    ringHomEquivProd j' hj' σ = ((ringHomEquivProd j hj σ).1,
      (h (σ.comp (algebraMap K L)))⁻¹ * (ringHomEquivProd j hj σ).2) := by
  rw [← Equiv.eq_symm_apply, ringHomEquivProd_symm_apply, ringHomEquivProd_apply_fst, he]
  rw [RingHom.comp_assoc, ← aut_mul_toRingHom, mul_inv_cancel_left]
  exact (comp_ringHomEquivProd_apply_snd j hj σ).symm

end Normal
