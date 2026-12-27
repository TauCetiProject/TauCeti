/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.RingTheory.AlgebraTower
import TauCeti.Algebra.Algebra.Equiv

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

namespace TauCeti.Normal

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Normal K L]
  (j : (K →+* Ω) → L →+* Ω) (hj : ∀ τ, (j τ).comp (algebraMap K L) = τ)

/-- With one prolongation per ground embedding, record both the restriction of a field
embedding and the automorphism which recovers it from the chosen prolongation. -/
def ringHomEquivProd :
    (L →+* Ω) ≃ (K →+* Ω) × (L ≃ₐ[K] L) :=
  -- Restrict over ℤ to keep the ground embedding variable, then identify its fibre using j.
  (RingHom.equivIntAlgHom L Ω).trans <|
    (algHomEquivSigma (B := K)).trans <|
      (Equiv.sigmaEquivProdOfEquiv fun τ : K →ₐ[ℤ] Ω ↦
        letI : Algebra K Ω := τ.toRingHom.toAlgebra
        letI : Algebra L Ω := (j τ.toRingHom).toAlgebra
        letI : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' (hj τ.toRingHom).symm
        _root_.Normal.algHomEquivAut K Ω L).trans
          (Equiv.prodCongr (RingHom.equivIntAlgHom K Ω).symm (Equiv.refl _))

@[simp]
theorem ringHomEquivProd_symm_apply (p : (K →+* Ω) × (L ≃ₐ[K] L)) :
    (ringHomEquivProd j hj).symm p = (j p.1).comp (p.2 : L →+* L) :=
  (rfl)

@[simp]
theorem ringHomEquivProd_apply_fst (σ : L →+* Ω) :
    (ringHomEquivProd j hj σ).1 = σ.comp (algebraMap K L) :=
  (rfl)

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
    ringHomEquivProd_symm_apply, AlgEquiv.toRingHom_mul, RingHom.comp_assoc]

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

/-- If the two choices of prolongation at the restriction of `σ` differ by precomposition
with `g`, the second coordinate of `σ` is multiplied on the left by `g⁻¹`. -/
theorem ringHomEquivProd_change_section (σ : L →+* Ω)
    (j' : (K →+* Ω) → L →+* Ω) (hj' : ∀ τ, (j' τ).comp (algebraMap K L) = τ)
    (g : L ≃ₐ[K] L)
    (he : j' (σ.comp (algebraMap K L)) = (j (σ.comp (algebraMap K L))).comp (g : L →+* L)) :
    ringHomEquivProd j' hj' σ =
      ((ringHomEquivProd j hj σ).1, g⁻¹ * (ringHomEquivProd j hj σ).2) := by
  rw [← Equiv.eq_symm_apply, ringHomEquivProd_symm_apply, ringHomEquivProd_apply_fst, he]
  rw [RingHom.comp_assoc, ← AlgEquiv.toRingHom_mul, mul_inv_cancel_left]
  exact (comp_ringHomEquivProd_apply_snd j hj σ).symm

end TauCeti.Normal
