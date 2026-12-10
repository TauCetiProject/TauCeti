/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc

/-!
# Wedging with a form along a derivation pairing

Let `σ : 𝔨 → End G`, `σ₁ : 𝔨 → End F₁` and `σ₂ : 𝔨 → End F₂` be continuous bilinear actions of a
coefficient space `𝔨`, and `μ : F₁ × F₂ → G` a continuous bilinear pairing for which every `σ a`
acts as a derivation:

`σ a (μ u w) = μ (σ₁ a u) w + μ u (σ₂ a w)`.

Then wedging with a `𝔨`-valued alternating map `α` of degree `j` acts as a derivation of degree
`j` of the paired wedge (`ContinuousAlternatingMap.pairedWedge_pairedWedge_of_derivation`):

`σ (α ∧ μ (φ ∧ ψ)) = μ (σ₁ (α ∧ φ) ∧ ψ) + (-1) ^ (j k) μ (φ ∧ σ₂ (α ∧ ψ))`

for a `k`-form `φ`, the three wedges being compared after reindexing their degrees
`j + (k + l) = (j + k) + l = k + (j + l)`. For the adjoint action `σ = σ₁ = σ₂ = μ = [·, ·]` of a
Lie algebra the hypothesis is the Jacobi identity, and for an `ad`-invariant real pairing `B` with
`σ = 0` it is the invariance `B ([a, u], w) + B (u, [a, w]) = 0`. These are the bracket terms of
the graded Leibniz rules of a covariant exterior derivative `d_A = d + [A ∧ ·]`.

The proof reassociates each of the three triple wedges into the form `(α ∧ φ) ∧ ψ`, along pairings
with values in `F₂ →L[ℝ] G`, using `ContinuousAlternatingMap.pairedWedge_assoc`; the middle term
first moves `α` past `φ` by the flip law. The derivation hypothesis then says that the three
pairings of `α` and `φ` add up.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural operations in differential geometry*, Springer
  (1993), §11.13.
-/

public section

noncomputable section

namespace ContinuousAlternatingMap

variable {E 𝔨 F₁ F₂ G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [SeminormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G] {j k l : ℕ}

/-- A paired wedge `μ (X ∧ ψ)` is the evaluation wedge of `μ ∘ X` and `ψ`. -/
private theorem pairedWedge_eq_pairedWedge_id_comp (μ : F₁ →L[ℝ] F₂ →L[ℝ] G)
    (X : E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂) :
    pairedWedge μ μ.continuous₂ X ψ =
      pairedWedge (ContinuousLinearMap.id ℝ (F₂ →L[ℝ] G))
        (ContinuousLinearMap.id ℝ (F₂ →L[ℝ] G)).continuous₂
        (μ.compContinuousAlternatingMap X) ψ := by
  have h := compContinuousAlternatingMap_pairedWedge μ μ.continuous₂
    (ContinuousLinearMap.id ℝ (F₂ →L[ℝ] G)) (ContinuousLinearMap.id ℝ (F₂ →L[ℝ] G)).continuous₂
    μ (ContinuousLinearMap.id ℝ F₂) (ContinuousLinearMap.id ℝ G) (fun _ _ ↦ rfl) X ψ
  rwa [ContinuousLinearMap.id_compContinuousAlternatingMap,
    ContinuousLinearMap.id_compContinuousAlternatingMap] at h

/-- **Wedging along a derivation pairing is a graded derivation.** If every `σ a` acts on the
pairing `μ` as a derivation, `σ a (μ u w) = μ (σ₁ a u) w + μ u (σ₂ a w)`, then for alternating
maps `α`, `φ`, `ψ` of degrees `j`, `k`, `l`,
`σ (α ∧ μ (φ ∧ ψ)) = μ (σ₁ (α ∧ φ) ∧ ψ) + (-1) ^ (j k) μ (φ ∧ σ₂ (α ∧ ψ))`, the wedges on the right
evaluated on the arguments reindexed to their degrees `(j + k) + l` and `k + (j + l)`. -/
theorem pairedWedge_pairedWedge_of_derivation (σ : 𝔨 →L[ℝ] G →L[ℝ] G)
    (σ₁ : 𝔨 →L[ℝ] F₁ →L[ℝ] F₁) (σ₂ : 𝔨 →L[ℝ] F₂ →L[ℝ] F₂) (μ : F₁ →L[ℝ] F₂ →L[ℝ] G)
    (h : ∀ a u w, σ a (μ u w) = μ (σ₁ a u) w + μ u (σ₂ a w))
    (α : E [⋀^Fin j]→L[ℝ] 𝔨) (φ : E [⋀^Fin k]→L[ℝ] F₁) (ψ : E [⋀^Fin l]→L[ℝ] F₂)
    (v : Fin (j + (k + l)) → E) :
    pairedWedge σ σ.continuous₂ α (pairedWedge μ μ.continuous₂ φ ψ) v =
      pairedWedge μ μ.continuous₂ (pairedWedge σ₁ σ₁.continuous₂ α φ) ψ
          (v ∘ Fin.cast (Nat.add_assoc j k l)) +
        (-1 : ℝ) ^ (j * k) • pairedWedge μ μ.continuous₂ φ (pairedWedge σ₂ σ₂.continuous₂ α ψ)
          (v ∘ Fin.cast (show k + (j + l) = j + (k + l) by omega)) := by
  -- The three pairings of `α` and `φ`, with values in `F₂ →L[ℝ] G`, and the evaluation `ev`.
  set ev := ContinuousLinearMap.id ℝ (F₂ →L[ℝ] G)
  set P : 𝔨 →L[ℝ] F₁ →L[ℝ] F₂ →L[ℝ] G :=
    (ContinuousLinearMap.compL ℝ F₂ G G).bilinearComp σ μ
  set P₁ : 𝔨 →L[ℝ] F₁ →L[ℝ] F₂ →L[ℝ] G := (ContinuousLinearMap.postcomp F₁ μ).comp σ₁
  set R : 𝔨 →L[ℝ] F₁ →L[ℝ] F₂ →L[ℝ] G :=
    (ContinuousLinearMap.compL ℝ F₂ F₂ G).flip.bilinearComp σ₂ μ
  have hP : P = P₁ + R := by
    ext a u w
    simp [P, P₁, R, h]
  -- The left side is `ev ((α ∧_P φ) ∧ ψ)`.
  have h₀ := pairedWedge_assoc P ev μ σ P.continuous₂ ev.continuous₂ μ.continuous₂
    σ.continuous₂ (fun a u w ↦ rfl) α φ ψ (v ∘ Fin.cast (Nat.add_assoc j k l))
  -- The first term on the right is `ev ((α ∧_P₁ φ) ∧ ψ)`.
  have h₁ : pairedWedge μ μ.continuous₂ (pairedWedge σ₁ σ₁.continuous₂ α φ) ψ =
      pairedWedge ev ev.continuous₂ (pairedWedge P₁ P₁.continuous₂ α φ) ψ := by
    rw [pairedWedge_eq_pairedWedge_id_comp, ← pairedWedge_postcomp]
  -- The second term on the right is `ev ((φ ∧_R' α) ∧ ψ)` for the transpose `R'` of `R`.
  have h₂ := pairedWedge_assoc R.flip ev σ₂ μ R.flip.continuous₂ ev.continuous₂ σ₂.continuous₂
    μ.continuous₂ (fun u a w ↦ rfl) φ α ψ (v ∘ Fin.cast (by omega))
  -- Moving `α` past `φ` turns it into `(-1) ^ (j k) ev ((α ∧_R φ) ∧ ψ)`.
  have h₃ := pairedWedge_apply_of_left_eq_smul_cast ev ev.continuous₂ (Nat.add_comm j k)
    ((-1 : ℝ) ^ (k * j))
    (fun w ↦ pairedWedge_flip_of_forall_apply_eq R.flip R.flip.continuous₂ R R.continuous₂
      (fun _ _ ↦ rfl) φ α w) ψ (v ∘ Fin.cast (by omega))
  have hPsum : pairedWedge P P.continuous₂ α φ =
      pairedWedge P₁ P₁.continuous₂ α φ + pairedWedge R R.continuous₂ α φ := by
    rw [hP]
    exact pairedWedge_add_pairing P₁ R P₁.continuous₂ R.continuous₂ α φ
  rw [hPsum, pairedWedge_add_left, _root_.add_apply] at h₀
  simp only [Function.comp_def, Fin.cast_cast, Fin.cast_eq_self] at h₀ h₂ h₃ ⊢
  rw [← h₀, h₁, ← h₂, h₃, smul_smul, mul_comm k j, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

end ContinuousAlternatingMap
