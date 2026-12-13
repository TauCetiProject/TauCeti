/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Restricting a diffeomorphism to embedded submanifolds

Let `F : M → N` be a `C^n` diffeomorphism, and let `s ⊆ M` and `t ⊆ N` carry manifold structures
for which the inclusions `s → M` and `t → N` are `C^n` smooth embeddings. If `F` maps `s` onto `t`,
in the sense that `x ∈ s ↔ F x ∈ t` for every `x`, then `F` restricts to a `C^n` diffeomorphism
`s → t` (`Diffeomorph.subtypeOfIsSmoothEmbedding`), the analogue of Mathlib's
`Homeomorph.subtype`. For open subsets carrying the restricted charts this is
`Diffeomorph.subtype`. Both the restriction and its inverse are smooth because a map into a
smoothly embedded manifold is smooth exactly when its composite with the embedding is
(`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`). For the same reason, a smoothly embedded subset
`u ⊆ M × N` which is the product of smoothly embedded subsets `s ⊆ M` and `t ⊆ N`, in the sense
that `z ∈ u ↔ z.1 ∈ s ∧ z.2 ∈ t`, is diffeomorphic to `s × t` by `z ↦ (z.1, z.2)`
(`Diffeomorph.subtypeProdOfIsSmoothEmbedding`), the analogue of Mathlib's `Homeomorph.Set.prod`,
whatever the manifold structures of `u`, `s` and `t`.

The restriction is compatible with forms: if `F` pulls a smooth form `τ` back to `σ`, then the
restriction pulls the restriction of `τ` to `t` back to the restriction of `σ` to `s`
(`Diffeomorph.mpullback_subtypeOfIsSmoothEmbedding_mpullback_subtype_val`). This is how
restricted forms on embedded submanifolds, such as the symplectic forms on the parts `M^K_d` of the
fixed locus of a group action, are transported along diffeomorphisms. Likewise the diffeomorphism
`u ≃ s × t` identifies the pullback to `s × t` along a projection of the restriction of a form to
`s` or `t` with the restriction to `u` of its pullback along that projection
(`Diffeomorph.mpullback_subtypeProdOfIsSmoothEmbedding_mpullback_fst_mpullback_subtype_val`,
`Diffeomorph.mpullback_subtypeProdOfIsSmoothEmbedding_mpullback_snd_mpullback_subtype_val`), so it
carries the restriction of a product form to the product of the restrictions.

## Main definitions

* `Diffeomorph.subtypeOfIsSmoothEmbedding F hs ht h`: the restriction of `F` to a diffeomorphism
  `s ≃ t`.
* `Diffeomorph.subtypeProdOfIsSmoothEmbedding hu hs ht h`: the diffeomorphism `u ≃ s × t` of an
  embedded product.

## Main results

* `Diffeomorph.subtypeOfIsSmoothEmbedding_apply_coe`,
  `Diffeomorph.subtypeOfIsSmoothEmbedding_symm_apply_coe`: the restriction and its inverse act as
  `F` and `F.symm`.
* `Diffeomorph.mpullback_subtypeOfIsSmoothEmbedding_mpullback_subtype_val`: the restriction
  transports restricted forms.
* `Diffeomorph.subtypeProdOfIsSmoothEmbedding_apply_fst_coe`,
  `Diffeomorph.subtypeProdOfIsSmoothEmbedding_apply_snd_coe`,
  `Diffeomorph.subtypeProdOfIsSmoothEmbedding_symm_apply_coe`: the diffeomorphism `u ≃ s × t`
  and its inverse act by `z ↦ (z.1, z.2)` and `(x, y) ↦ (x, y)`.
* `Diffeomorph.subtype_val_comp_fst_comp_subtypeProdOfIsSmoothEmbedding`,
  `Diffeomorph.subtype_val_comp_snd_comp_subtypeProdOfIsSmoothEmbedding`: read through the
  inclusions, it is the pair of projections.
* `Diffeomorph.mpullback_subtypeProdOfIsSmoothEmbedding_mpullback_fst_mpullback_subtype_val`,
  `Diffeomorph.mpullback_subtypeProdOfIsSmoothEmbedding_mpullback_snd_mpullback_subtype_val`: it
  transports restricted forms pulled back from a factor.
-/

public section

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F₀ G}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F₁ G'}
  {n : WithTop ℕ∞} {s : Set M} {t : Set N} [ChartedSpace G s] [ChartedSpace G' t]

/-- The restriction of a `C^n` diffeomorphism `F : M → N` to a `C^n` diffeomorphism between
smoothly embedded subsets `s ⊆ M` and `t ⊆ N`, when `F` maps `s` onto `t`. -/
def subtypeOfIsSmoothEmbedding (F : M ≃ₘ^n⟮I, I'⟯ N)
    (hs : IsSmoothEmbedding J I n (Subtype.val : s → M))
    (ht : IsSmoothEmbedding J' I' n (Subtype.val : t → N)) (h : ∀ x, x ∈ s ↔ F x ∈ t) :
    s ≃ₘ^n⟮J, J'⟯ t where
  toEquiv := F.toEquiv.subtypeEquiv h
  contMDiff_toFun := ht.contMDiff_iff_comp.2 (F.contMDiff.comp hs.contMDiff)
  contMDiff_invFun := hs.contMDiff_iff_comp.2 (F.symm.contMDiff.comp ht.contMDiff)

variable (F : M ≃ₘ^n⟮I, I'⟯ N) (hs : IsSmoothEmbedding J I n (Subtype.val : s → M))
  (ht : IsSmoothEmbedding J' I' n (Subtype.val : t → N)) (h : ∀ x, x ∈ s ↔ F x ∈ t)

/-- The restriction evaluates as the diffeomorphism. -/
@[simp]
theorem subtypeOfIsSmoothEmbedding_apply_coe (x : s) :
    (F.subtypeOfIsSmoothEmbedding hs ht h x : N) = F x :=
  (rfl)

/-- The inverse of the restriction evaluates as the inverse diffeomorphism. -/
@[simp]
theorem subtypeOfIsSmoothEmbedding_symm_apply_coe (y : t) :
    ((F.subtypeOfIsSmoothEmbedding hs ht h).symm y : M) = F.symm y :=
  (rfl)

/-- The restriction is `F` read through the inclusions: `ι_t ∘ F|_s = F ∘ ι_s`. -/
theorem subtype_val_comp_subtypeOfIsSmoothEmbedding :
    Subtype.val ∘ F.subtypeOfIsSmoothEmbedding hs ht h = F ∘ Subtype.val :=
  (rfl)


section Prod

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {G₂ : Type*} [TopologicalSpace G₂] {J₂ : ModelWithCorners 𝕜 F₂ G₂}
  {u : Set (M × N)} [ChartedSpace G₂ u]

/-- **Embedded products.** If a smoothly embedded subset `u ⊆ M × N` is the product of smoothly
embedded subsets `s ⊆ M` and `t ⊆ N`, in the sense that `z ∈ u ↔ z.1 ∈ s ∧ z.2 ∈ t`, then
`z ↦ (z.1, z.2)` is a `C^n` diffeomorphism `u ≃ s × t`, for any manifold structures on `u`, `s`
and `t` making the inclusions `C^n` smooth embeddings. -/
def subtypeProdOfIsSmoothEmbedding
    (hu : IsSmoothEmbedding J₂ (I.prod I') n (Subtype.val : u → M × N))
    (hs : IsSmoothEmbedding J I n (Subtype.val : s → M))
    (ht : IsSmoothEmbedding J' I' n (Subtype.val : t → N)) (h : ∀ z, z ∈ u ↔ z.1 ∈ s ∧ z.2 ∈ t) :
    u ≃ₘ^n⟮J₂, J.prod J'⟯ s × t where
  toEquiv := (Equiv.subtypeEquivRight h).trans
    (Equiv.subtypeProdEquivProd (p := fun x ↦ x ∈ s) (q := fun y ↦ y ∈ t))
  contMDiff_toFun := (hs.contMDiff_iff_comp.2 (contMDiff_fst.comp hu.contMDiff)).prodMk
    (ht.contMDiff_iff_comp.2 (contMDiff_snd.comp hu.contMDiff))
  contMDiff_invFun := hu.contMDiff_iff_comp.2
    ((hs.contMDiff.comp contMDiff_fst).prodMk (ht.contMDiff.comp contMDiff_snd))

variable (hu : IsSmoothEmbedding J₂ (I.prod I') n (Subtype.val : u → M × N))
  (hs : IsSmoothEmbedding J I n (Subtype.val : s → M))
  (ht : IsSmoothEmbedding J' I' n (Subtype.val : t → N)) (h : ∀ z, z ∈ u ↔ z.1 ∈ s ∧ z.2 ∈ t)

/-- The first component of the diffeomorphism of an embedded product is the first coordinate. -/
@[simp]
theorem subtypeProdOfIsSmoothEmbedding_apply_fst_coe (z : u) :
    ((subtypeProdOfIsSmoothEmbedding hu hs ht h z).1 : M) = (z : M × N).1 :=
  (rfl)

/-- The second component of the diffeomorphism of an embedded product is the second
coordinate. -/
@[simp]
theorem subtypeProdOfIsSmoothEmbedding_apply_snd_coe (z : u) :
    ((subtypeProdOfIsSmoothEmbedding hu hs ht h z).2 : N) = (z : M × N).2 :=
  (rfl)

/-- The inverse of the diffeomorphism of an embedded product pairs the two points. -/
@[simp]
theorem subtypeProdOfIsSmoothEmbedding_symm_apply_coe (w : s × t) :
    ((subtypeProdOfIsSmoothEmbedding hu hs ht h).symm w : M × N) = ((w.1 : M), (w.2 : N)) :=
  (rfl)

/-- The diffeomorphism of an embedded product followed by the first factor is the first projection
read through the inclusions: `ι_s ∘ pr₁ ∘ e = pr₁ ∘ ι_u`. -/
theorem subtype_val_comp_fst_comp_subtypeProdOfIsSmoothEmbedding :
    Subtype.val ∘ Prod.fst ∘ subtypeProdOfIsSmoothEmbedding hu hs ht h = Prod.fst ∘ Subtype.val :=
  (rfl)

/-- The diffeomorphism of an embedded product followed by the second factor is the second
projection read through the inclusions: `ι_t ∘ pr₂ ∘ e = pr₂ ∘ ι_u`. -/
theorem subtype_val_comp_snd_comp_subtypeProdOfIsSmoothEmbedding :
    Subtype.val ∘ Prod.snd ∘ subtypeProdOfIsSmoothEmbedding hu hs ht h = Prod.snd ∘ Subtype.val :=
  (rfl)

end Prod

end Diffeomorph

namespace Diffeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F₀ G}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F₁ G'}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
  {s : Set M} {t : Set N} [ChartedSpace G s] [ChartedSpace G' t]
  [IsManifold J ∞ s] [IsManifold J' ∞ t]

/-- **Restricted diffeomorphisms transport restricted forms.** If a diffeomorphism `F` maps the
embedded submanifold `s` onto the embedded submanifold `t` and pulls the smooth form `τ` back to
`σ`, then its restriction `s → t` pulls the restriction of `τ` to `t` back to the restriction of
`σ` to `s`. -/
theorem mpullback_subtypeOfIsSmoothEmbedding_mpullback_subtype_val (F : M ≃ₘ⟮I, I'⟯ N)
    (hs : IsSmoothEmbedding J I ∞ (Subtype.val : s → M))
    (ht : IsSmoothEmbedding J' I' ∞ (Subtype.val : t → N)) (h : ∀ x, x ∈ s ↔ F x ∈ t)
    {σ : SmoothForm I M V k} {τ : SmoothForm I' N V k}
    (hFσ : SmoothForm.mpullback F F.contMDiff τ = σ) :
    SmoothForm.mpullback (F.subtypeOfIsSmoothEmbedding hs ht h)
        (F.subtypeOfIsSmoothEmbedding hs ht h).contMDiff
        (SmoothForm.mpullback Subtype.val ht.contMDiff τ) =
      SmoothForm.mpullback Subtype.val hs.contMDiff σ := by
  rw [← hFσ]
  exact SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _
    (F.subtype_val_comp_subtypeOfIsSmoothEmbedding hs ht h) τ


section Prod

variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {G₂ : Type*} [TopologicalSpace G₂] {J₂ : ModelWithCorners ℝ F₂ G₂}
  {u : Set (M × N)} [ChartedSpace G₂ u] [IsManifold J₂ ∞ u]
  (hu : IsSmoothEmbedding J₂ (I.prod I') ∞ (Subtype.val : u → M × N))
  (hs : IsSmoothEmbedding J I ∞ (Subtype.val : s → M))
  (ht : IsSmoothEmbedding J' I' ∞ (Subtype.val : t → N)) (h : ∀ z, z ∈ u ↔ z.1 ∈ s ∧ z.2 ∈ t)

/-- **Embedded products transport forms on the first factor.** The diffeomorphism `u ≃ s × t` of
an embedded product pulls the pullback along the first projection of the restriction to `s` of a
form `σ` on `M` back to the restriction to `u` of the pullback of `σ` along the first
projection. -/
theorem mpullback_subtypeProdOfIsSmoothEmbedding_mpullback_fst_mpullback_subtype_val
    (σ : SmoothForm I M V k) :
    SmoothForm.mpullback (subtypeProdOfIsSmoothEmbedding hu hs ht h)
        (subtypeProdOfIsSmoothEmbedding hu hs ht h).contMDiff
        (SmoothForm.mpullback Prod.fst contMDiff_fst
          (SmoothForm.mpullback Subtype.val hs.contMDiff σ)) =
      SmoothForm.mpullback Subtype.val hu.contMDiff
        (SmoothForm.mpullback Prod.fst contMDiff_fst σ) := by
  rw [SmoothForm.mpullback_mpullback Prod.fst Subtype.val contMDiff_fst hs.contMDiff]
  exact SmoothForm.mpullback_mpullback_of_comp_eq
    (subtypeProdOfIsSmoothEmbedding hu hs ht h).contMDiff
    (hs.contMDiff.comp contMDiff_fst) hu.contMDiff contMDiff_fst
    (subtype_val_comp_fst_comp_subtypeProdOfIsSmoothEmbedding hu hs ht h) σ

/-- **Embedded products transport forms on the second factor.** The diffeomorphism `u ≃ s × t` of
an embedded product pulls the pullback along the second projection of the restriction to `t` of a
form `τ` on `N` back to the restriction to `u` of the pullback of `τ` along the second
projection. -/
theorem mpullback_subtypeProdOfIsSmoothEmbedding_mpullback_snd_mpullback_subtype_val
    (τ : SmoothForm I' N V k) :
    SmoothForm.mpullback (subtypeProdOfIsSmoothEmbedding hu hs ht h)
        (subtypeProdOfIsSmoothEmbedding hu hs ht h).contMDiff
        (SmoothForm.mpullback Prod.snd contMDiff_snd
          (SmoothForm.mpullback Subtype.val ht.contMDiff τ)) =
      SmoothForm.mpullback Subtype.val hu.contMDiff
        (SmoothForm.mpullback Prod.snd contMDiff_snd τ) := by
  rw [SmoothForm.mpullback_mpullback Prod.snd Subtype.val contMDiff_snd ht.contMDiff]
  exact SmoothForm.mpullback_mpullback_of_comp_eq
    (subtypeProdOfIsSmoothEmbedding hu hs ht h).contMDiff
    (ht.contMDiff.comp contMDiff_snd) hu.contMDiff contMDiff_snd
    (subtype_val_comp_snd_comp_subtypeProdOfIsSmoothEmbedding hu hs ht h) τ

end Prod

end Diffeomorph
