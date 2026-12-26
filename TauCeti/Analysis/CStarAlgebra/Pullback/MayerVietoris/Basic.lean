/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.ExponentialMap.Basic
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Basic
public import TauCeti.Analysis.CStarAlgebra.Pullback.Basic
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Exact.Ladder
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.Algebra.Star.Subalgebra
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Exact
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.ExponentialMap.Exact
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Exact
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Exact

/-!
# The Mayer–Vietoris sequence of a pullback of C⋆-algebras

Let `D = A ×_C B` be the pullback of star homomorphisms `φ : A → C` and `ψ : B → C` of C⋆-algebras,
with projections `p₁ : D → A` and `p₂ : D → B`, and suppose that `φ` is surjective. Its `K`-groups
form a cyclic exact sequence

```text
K₀(D) ──▶ K₀(A) × K₀(B) ──▶ K₀(C) ──∂₀──▶ K₁(D) ──▶ K₁(A) × K₁(B) ──▶ K₁(C) ──∂₁──▶ K₀(D)
```

whose unnamed maps are `x ↦ (p₁_* x, p₂_* x)` and `(x, y) ↦ φ_* x - ψ_* y`. No separability,
unitality or splitting is assumed.

Let `J` be the kernel of `φ`. The boundary maps are those of the extension `0 → J → A → C → 0`,
followed by the map induced by `J → D`, `j ↦ (j, 0)`: the exponential map gives
`∂₀ : K₀(C) → K₁(J) → K₁(D)` and the index map gives `∂₁ : K₁(C) → K₀(J) → K₀(D)`. The second
projection makes `D` an extension `0 → J → D → B → 0` with the same ideal, and `(p₁, ψ)` is a
morphism from it to the extension of `C`. The Mayer–Vietoris sequence is obtained from the resulting
ladder of six-term sequences, in which every third map is an identity
(`Function.Exact.prod_sub`, `Function.Exact.sub_comp`,
`Function.Exact.addMonoidHom_comp_prod`).

## Main definitions

* `TauCeti.CStarPullback.exponentialBoundary`: the boundary map `∂₀ : K₀(C) → K₁(A ×_C B)`.
* `TauCeti.CStarPullback.indexBoundary`: the boundary map `∂₁ : K₁(C) → K₀(A ×_C B)`.

## Main results

* `TauCeti.CStarPullback.unitizationKZero_exact_prod_sub`,
  `TauCeti.CStarPullback.exact_sub_exponentialBoundary`,
  `TauCeti.CStarPullback.exact_exponentialBoundary_prod`,
  `TauCeti.CStarPullback.unitizationKOne_exact_prod_sub`,
  `TauCeti.CStarPullback.exact_sub_indexBoundary`,
  `TauCeti.CStarPullback.exact_indexBoundary_prod`: exactness at the six positions. At
  `K_i(A) × K_i(B)` it is enough that one of `φ` and `ψ` is surjective.
* `TauCeti.CStarPullback.exponentialBoundary_eq`, `TauCeti.CStarPullback.indexBoundary_eq`: the
  boundary maps may be computed from any extension `0 → J → A → C → 0` with quotient map `φ`.
* `TauCeti.CStarPullback.exponentialBoundary_comp_map`,
  `TauCeti.CStarPullback.indexBoundary_comp_map`: naturality for maps of pullback diagrams.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Theorem 21.2.2.
* C. Schochet, *Topological methods for C⋆-algebras III: axiomatic homology*, Pacific J. Math. 114
  (1984), Theorem 4.5.
-/

public section

noncomputable section

namespace TauCeti.CStarPullback

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-! ### The boundary maps -/

section Boundary

variable (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C) (hφ : Function.Surjective φ)

/-- The inclusion `a ↦ (a, 0)` of the kernel of `φ` into the pullback of `φ` and `ψ`. -/
private abbrev inlKer : TwoSidedIdeal.ker φ →⋆ₙₐ[ℂ] CStarPullback φ ψ :=
  inl ψ (TwoSidedIdeal.ker φ).starAlgHom
    (NonUnitalStarAlgHom.ext φ.exact_starAlgHom_ker.apply_apply_eq_zero)

private theorem inlKer_injective : Function.Injective (inlKer φ ψ) :=
  inl_injective ψ _ (TwoSidedIdeal.starAlgHom_injective _)

private theorem exact_inlKer_sndHom : Function.Exact (inlKer φ ψ) (sndHom φ ψ) :=
  exact_inl_sndHom ψ _ φ.exact_starAlgHom_ker

/-- **The boundary map `∂₀ : K₀(C) → K₁(A ×_C B)`** of the pullback of a surjection `φ : A → C` and
`ψ : B → C`: the exponential map `K₀(C) → K₁(ker φ)` of the extension `0 → ker φ → A → C → 0`,
followed by the map induced by `ker φ → A ×_C B`, `a ↦ (a, 0)`. -/
def exponentialBoundary :
    UnitizationKZero ℂ C →+ Additive (UnitizationKOne ℂ (CStarPullback φ ψ)) :=
  (MonoidHom.toAdditive (UnitizationKOne.map (inlKer φ ψ))).comp
    (UnitizationKZero.exponentialMap _ φ (TwoSidedIdeal.starAlgHom_injective _) hφ
      φ.exact_starAlgHom_ker)

/-- **The boundary map `∂₁ : K₁(C) → K₀(A ×_C B)`** of the pullback of a surjection `φ : A → C` and
`ψ : B → C`: the index map `K₁(C) → K₀(ker φ)` of the extension `0 → ker φ → A → C → 0`, followed
by the map induced by `ker φ → A ×_C B`, `a ↦ (a, 0)`. -/
def indexBoundary :
    Additive (UnitizationKOne ℂ C) →+ UnitizationKZero ℂ (CStarPullback φ ψ) :=
  (UnitizationKZero.map (inlKer φ ψ)).comp
    (UnitizationKOne.indexMap _ φ (TwoSidedIdeal.starAlgHom_injective _) hφ
      φ.exact_starAlgHom_ker)

end Boundary

section Naturality

variable {φ : A →⋆ₙₐ[ℂ] C} {ψ : B →⋆ₙₐ[ℂ] C}
  {A' B' C' J : Type*} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
  [NonUnitalCStarAlgebra C'] [NonUnitalCStarAlgebra J] {φ' : A' →⋆ₙₐ[ℂ] C'}
  {ψ' : B' →⋆ₙₐ[ℂ] C'}

/-- A star homomorphism `α : A → A'` over `γ : C → C'` maps an ideal of `A` killed by `φ : A → C` to
the kernel of `φ' : A' → C'`. -/
private theorem exists_comp_eq_comp {ι : J →⋆ₙₐ[ℂ] A} (h : φ.comp ι = 0) {α : A →⋆ₙₐ[ℂ] A'}
    {γ : C →⋆ₙₐ[ℂ] C'} (hφ : φ'.comp α = γ.comp φ) :
    ∃ δ : J →⋆ₙₐ[ℂ] TwoSidedIdeal.ker φ',
      α.comp ι = (TwoSidedIdeal.ker φ').starAlgHom.comp δ := by
  obtain ⟨δ, hδ⟩ := NonUnitalStarAlgHom.exists_comp_eq_of_range_le (φ := α.comp ι)
    (TwoSidedIdeal.starAlgHom_injective (TwoSidedIdeal.ker φ')) <| by
      rintro _ ⟨x, rfl⟩
      have hx : φ' (α (ι x)) = 0 := by
        rw [← NonUnitalStarAlgHom.comp_apply φ', hφ, NonUnitalStarAlgHom.comp_apply,
          ← NonUnitalStarAlgHom.comp_apply φ, h, NonUnitalStarAlgHom.zero_apply, map_zero]
      exact ⟨⟨α (ι x), (TwoSidedIdeal.mem_ker φ').2 hx⟩, TwoSidedIdeal.starAlgHom_apply _ _⟩
  exact ⟨δ, hδ.symm⟩

/-- **The boundary map `∂₀` from any extension.** For an extension `0 → J → A → C → 0` with quotient
map `φ`, the boundary map `K₀(C) → K₁(A ×_C B)` is the exponential map `K₀(C) → K₁(J)` followed by
the map induced by `J → A ×_C B`, `j ↦ (ι j, 0)`. -/
theorem exponentialBoundary_eq {ι : J →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι)
    (hφ : Function.Surjective φ) (h : Function.Exact ι φ) :
    exponentialBoundary φ ψ hφ =
      (MonoidHom.toAdditive (UnitizationKOne.map
        (inl ψ ι (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero)))).comp
        (UnitizationKZero.exponentialMap ι φ hι hφ h) := by
  have h₀ : φ.comp ι = 0 := NonUnitalStarAlgHom.ext h.apply_apply_eq_zero
  obtain ⟨δ, hδ⟩ := exists_comp_eq_comp (φ' := φ) (α := .id ℂ A) (γ := .id ℂ C) h₀ rfl
  have hn := UnitizationKZero.exponentialMap_comp_map hι hφ h
    (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker hδ (γ := .id ℂ C) rfl
  rw [UnitizationKZero.map_id, AddMonoidHom.comp_id] at hn
  rw [exponentialBoundary, hn, ← AddMonoidHom.comp_assoc, ← MonoidHom.toAdditive_comp,
    ← UnitizationKOne.map_comp,
    ← map_comp_inl ψ ι h₀ (.id ℂ A) (.id ℂ B) (.id ℂ C) rfl rfl _ hδ, map_id,
    NonUnitalStarAlgHom.id_comp]

/-- **The boundary map `∂₁` from any extension.** For an extension `0 → J → A → C → 0` with quotient
map `φ`, the boundary map `K₁(C) → K₀(A ×_C B)` is the index map `K₁(C) → K₀(J)` followed by the map
induced by `J → A ×_C B`, `j ↦ (ι j, 0)`. -/
theorem indexBoundary_eq {ι : J →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι)
    (hφ : Function.Surjective φ) (h : Function.Exact ι φ) :
    indexBoundary φ ψ hφ =
      (UnitizationKZero.map (inl ψ ι (NonUnitalStarAlgHom.ext h.apply_apply_eq_zero))).comp
        (UnitizationKOne.indexMap ι φ hι hφ h) := by
  have h₀ : φ.comp ι = 0 := NonUnitalStarAlgHom.ext h.apply_apply_eq_zero
  obtain ⟨δ, hδ⟩ := exists_comp_eq_comp (φ' := φ) (α := .id ℂ A) (γ := .id ℂ C) h₀ rfl
  have hn := UnitizationKOne.indexMap_comp_map hι hφ h
    (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker hδ (γ := .id ℂ C) rfl
  rw [UnitizationKOne.map_id, MonoidHom.toAdditive_id, AddMonoidHom.comp_id] at hn
  rw [indexBoundary, hn, ← AddMonoidHom.comp_assoc, ← UnitizationKZero.map_comp,
    ← map_comp_inl ψ ι h₀ (.id ℂ A) (.id ℂ B) (.id ℂ C) rfl rfl _ hδ, map_id,
    NonUnitalStarAlgHom.id_comp]

/-- **Naturality of `∂₀`.** For a map of pullback diagrams, given by star homomorphisms
`α : A → A'`, `β : B → B'` and `γ : C → C'` with `φ' ∘ α = γ ∘ φ` and `ψ' ∘ β = γ ∘ ψ`, the boundary
maps satisfy `∂₀' ∘ K₀(γ) = K₁(α ×_γ β) ∘ ∂₀`. -/
theorem exponentialBoundary_comp_map (hφs : Function.Surjective φ) (hφs' : Function.Surjective φ')
    (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C') (hφ : φ'.comp α = γ.comp φ)
    (hψ : ψ'.comp β = γ.comp ψ) :
    (exponentialBoundary φ' ψ' hφs').comp (UnitizationKZero.map γ) =
      (MonoidHom.toAdditive (UnitizationKOne.map (map α β γ hφ hψ))).comp
        (exponentialBoundary φ ψ hφs) := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_comp
    (NonUnitalStarAlgHom.ext φ.exact_starAlgHom_ker.apply_apply_eq_zero) hφ
  rw [exponentialBoundary, exponentialBoundary, AddMonoidHom.comp_assoc,
    UnitizationKZero.exponentialMap_comp_map (TwoSidedIdeal.starAlgHom_injective _) hφs
      φ.exact_starAlgHom_ker (TwoSidedIdeal.starAlgHom_injective _) hφs' φ'.exact_starAlgHom_ker
      hδ hφ,
    ← AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc, ← MonoidHom.toAdditive_comp,
    ← MonoidHom.toAdditive_comp, ← UnitizationKOne.map_comp, ← UnitizationKOne.map_comp,
    map_comp_inl ψ _ _ α β γ hφ hψ _ hδ]

/-- **Naturality of `∂₁`.** For a map of pullback diagrams, given by star homomorphisms
`α : A → A'`, `β : B → B'` and `γ : C → C'` with `φ' ∘ α = γ ∘ φ` and `ψ' ∘ β = γ ∘ ψ`, the boundary
maps satisfy `∂₁' ∘ K₁(γ) = K₀(α ×_γ β) ∘ ∂₁`. -/
theorem indexBoundary_comp_map (hφs : Function.Surjective φ) (hφs' : Function.Surjective φ')
    (α : A →⋆ₙₐ[ℂ] A') (β : B →⋆ₙₐ[ℂ] B') (γ : C →⋆ₙₐ[ℂ] C') (hφ : φ'.comp α = γ.comp φ)
    (hψ : ψ'.comp β = γ.comp ψ) :
    (indexBoundary φ' ψ' hφs').comp (MonoidHom.toAdditive (UnitizationKOne.map γ)) =
      (UnitizationKZero.map (map α β γ hφ hψ)).comp (indexBoundary φ ψ hφs) := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_comp
    (NonUnitalStarAlgHom.ext φ.exact_starAlgHom_ker.apply_apply_eq_zero) hφ
  rw [indexBoundary, indexBoundary, AddMonoidHom.comp_assoc,
    UnitizationKOne.indexMap_comp_map (TwoSidedIdeal.starAlgHom_injective _) hφs
      φ.exact_starAlgHom_ker (TwoSidedIdeal.starAlgHom_injective _) hφs' φ'.exact_starAlgHom_ker
      hδ hφ,
    ← AddMonoidHom.comp_assoc, ← AddMonoidHom.comp_assoc, ← UnitizationKZero.map_comp,
    ← UnitizationKZero.map_comp, map_comp_inl ψ _ _ α β γ hφ hψ _ hδ]

end Naturality

/-! ### Exactness -/

section Exact

variable {φ : A →⋆ₙₐ[ℂ] C} (ψ : B →⋆ₙₐ[ℂ] C) (hφ : Function.Surjective φ)

/-- The exponential map of `0 → ker φ → A ×_C B → B → 0` is the restriction along `ψ` of that of
`0 → ker φ → A → C → 0`. -/
private theorem exponentialMap_comp_map_eq :
    (UnitizationKZero.exponentialMap _ φ (TwoSidedIdeal.starAlgHom_injective _) hφ
      φ.exact_starAlgHom_ker).comp (UnitizationKZero.map ψ) =
    UnitizationKZero.exponentialMap (inlKer φ ψ) (sndHom φ ψ)
      (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ) := by
  rw [UnitizationKZero.exponentialMap_comp_map
    (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ)
    (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker
    (α := .id ℂ _) (fstHom_comp_inl ψ _ _) (comp_fstHom_eq φ ψ),
    UnitizationKOne.map_id, MonoidHom.toAdditive_id, AddMonoidHom.id_comp]

/-- The index map of `0 → ker φ → A ×_C B → B → 0` is the restriction along `ψ` of that of
`0 → ker φ → A → C → 0`. -/
private theorem indexMap_comp_map_eq :
    (UnitizationKOne.indexMap _ φ (TwoSidedIdeal.starAlgHom_injective _) hφ
      φ.exact_starAlgHom_ker).comp (MonoidHom.toAdditive (UnitizationKOne.map ψ)) =
    UnitizationKOne.indexMap (inlKer φ ψ) (sndHom φ ψ)
      (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ) := by
  rw [UnitizationKOne.indexMap_comp_map
    (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ)
    (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker
    (α := .id ℂ _) (fstHom_comp_inl ψ _ _) (comp_fstHom_eq φ ψ),
    UnitizationKZero.map_id, AddMonoidHom.id_comp]

include hφ in
/-- Exactness at `K₀(A) × K₀(B)` when `φ` is surjective. -/
private theorem unitizationKZero_exact_prod_sub_of_left :
    Function.Exact
      ((UnitizationKZero.map (fstHom φ ψ)).prod (UnitizationKZero.map (sndHom φ ψ)))
      ((UnitizationKZero.map φ).comp
        (AddMonoidHom.fst (UnitizationKZero ℂ A) (UnitizationKZero ℂ B)) -
        (UnitizationKZero.map ψ).comp
        (AddMonoidHom.snd (UnitizationKZero ℂ A) (UnitizationKZero ℂ B))) :=
  Function.Exact.prod_sub (i := UnitizationKZero.map (inlKer φ ψ))
    (AddMonoidHom.exact_iff.2 (UnitizationKZero.range_map_eq_ker_exponentialMap
      (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ)).symm)
    (AddMonoidHom.exact_iff.2 (UnitizationKZero.range_map_eq_ker_map
      (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker).symm)
    (UnitizationKZero.map_comp_map_eq_zero (sndHom_comp_inl ψ _ _))
    (UnitizationKZero.exponentialMap_comp_map_eq_zero _ hφ _)
    (by rw [← UnitizationKZero.map_comp, fstHom_comp_inl])
    (by rw [← UnitizationKZero.map_comp, ← UnitizationKZero.map_comp, comp_fstHom_eq])
    (exponentialMap_comp_map_eq ψ hφ)

include hφ in
/-- Exactness at `K₁(A) × K₁(B)` when `φ` is surjective. -/
private theorem unitizationKOne_exact_prod_sub_of_left :
    Function.Exact
      ((MonoidHom.toAdditive (UnitizationKOne.map (fstHom φ ψ))).prod
        (MonoidHom.toAdditive (UnitizationKOne.map (sndHom φ ψ))))
      ((MonoidHom.toAdditive (UnitizationKOne.map φ)).comp
        (AddMonoidHom.fst (Additive (UnitizationKOne ℂ A)) (Additive (UnitizationKOne ℂ B))) -
        (MonoidHom.toAdditive (UnitizationKOne.map ψ)).comp
        (AddMonoidHom.snd (Additive (UnitizationKOne ℂ A)) (Additive (UnitizationKOne ℂ B)))) :=
  Function.Exact.prod_sub (i := MonoidHom.toAdditive (UnitizationKOne.map (inlKer φ ψ)))
    (AddMonoidHom.exact_iff.2 (UnitizationKOne.range_map_eq_ker_indexMap
      (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ)).symm)
    (MonoidHom.mulExact_iff.2 (UnitizationKOne.range_map_eq_ker_map
      (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker).symm).toAdditive
    (MonoidHom.mulExact_iff.2 (UnitizationKOne.range_map_eq_ker_map (inlKer_injective φ ψ)
      (sndHom_surjective ψ hφ)
      (exact_inlKer_sndHom φ ψ)).symm).toAdditive.addMonoidHom_comp_eq_zero
    (UnitizationKOne.indexMap_comp_map_eq_zero _ hφ _)
    (by rw [← MonoidHom.toAdditive_comp, ← UnitizationKOne.map_comp, fstHom_comp_inl])
    (by rw [← MonoidHom.toAdditive_comp, ← MonoidHom.toAdditive_comp, ← UnitizationKOne.map_comp,
      ← UnitizationKOne.map_comp, comp_fstHom_eq])
    (indexMap_comp_map_eq ψ hφ)

/-- **The Mayer–Vietoris sequence at `K₀(C)`.** For `φ : A → C` surjective, a class of `K₀(C)` is
killed by the boundary map `∂₀ : K₀(C) → K₁(A ×_C B)` exactly when it is `φ_* x - ψ_* y` for some
`x` in `K₀(A)` and `y` in `K₀(B)`. -/
theorem exact_sub_exponentialBoundary :
    Function.Exact
      ((UnitizationKZero.map φ).comp
        (AddMonoidHom.fst (UnitizationKZero ℂ A) (UnitizationKZero ℂ B)) -
        (UnitizationKZero.map ψ).comp
        (AddMonoidHom.snd (UnitizationKZero ℂ A) (UnitizationKZero ℂ B)))
      (exponentialBoundary φ ψ hφ) :=
  Function.Exact.sub_comp
    (AddMonoidHom.exact_iff.2 (UnitizationKZero.range_map_eq_ker_exponentialMap
      (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker).symm)
    (AddMonoidHom.exact_iff.2 (UnitizationKZero.range_exponentialMap_eq_ker_map
      (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ)).symm)
    (exponentialMap_comp_map_eq ψ hφ)

/-- **The Mayer–Vietoris sequence at `K₁(A ×_C B)`.** For `φ : A → C` surjective, a class of
`K₁(A ×_C B)` has trivial images in `K₁(A)` and `K₁(B)` exactly when it is in the image of the
boundary map `∂₀ : K₀(C) → K₁(A ×_C B)`. -/
theorem exact_exponentialBoundary_prod :
    Function.Exact (exponentialBoundary φ ψ hφ)
      ((MonoidHom.toAdditive (UnitizationKOne.map (fstHom φ ψ))).prod
        (MonoidHom.toAdditive (UnitizationKOne.map (sndHom φ ψ)))) :=
  Function.Exact.addMonoidHom_comp_prod
    (AddMonoidHom.exact_iff.2 (UnitizationKZero.range_exponentialMap_eq_ker_map
      (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker).symm)
    (MonoidHom.mulExact_iff.2 (UnitizationKOne.range_map_eq_ker_map
      (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ)).symm).toAdditive
    (by rw [← MonoidHom.toAdditive_comp, ← UnitizationKOne.map_comp, fstHom_comp_inl])

/-- **The Mayer–Vietoris sequence at `K₁(C)`.** For `φ : A → C` surjective, a class of `K₁(C)` is
killed by the boundary map `∂₁ : K₁(C) → K₀(A ×_C B)` exactly when it is `φ_* x - ψ_* y`, in
additive notation, for some `x` in `K₁(A)` and `y` in `K₁(B)`. -/
theorem exact_sub_indexBoundary :
    Function.Exact
      ((MonoidHom.toAdditive (UnitizationKOne.map φ)).comp
        (AddMonoidHom.fst (Additive (UnitizationKOne ℂ A)) (Additive (UnitizationKOne ℂ B))) -
        (MonoidHom.toAdditive (UnitizationKOne.map ψ)).comp
        (AddMonoidHom.snd (Additive (UnitizationKOne ℂ A)) (Additive (UnitizationKOne ℂ B))))
      (indexBoundary φ ψ hφ) :=
  Function.Exact.sub_comp
    (AddMonoidHom.exact_iff.2 (UnitizationKOne.range_map_eq_ker_indexMap
      (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker).symm)
    (AddMonoidHom.exact_iff.2 (UnitizationKOne.range_indexMap_eq_ker_map
      (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ)).symm)
    (indexMap_comp_map_eq ψ hφ)

/-- **The Mayer–Vietoris sequence at `K₀(A ×_C B)`.** For `φ : A → C` surjective, a class of
`K₀(A ×_C B)` has trivial images in `K₀(A)` and `K₀(B)` exactly when it is in the image of the
boundary map `∂₁ : K₁(C) → K₀(A ×_C B)`. -/
theorem exact_indexBoundary_prod :
    Function.Exact (indexBoundary φ ψ hφ)
      ((UnitizationKZero.map (fstHom φ ψ)).prod (UnitizationKZero.map (sndHom φ ψ))) :=
  Function.Exact.addMonoidHom_comp_prod
    (AddMonoidHom.exact_iff.2 (UnitizationKOne.range_indexMap_eq_ker_map
      (TwoSidedIdeal.starAlgHom_injective _) hφ φ.exact_starAlgHom_ker).symm)
    (AddMonoidHom.exact_iff.2 (UnitizationKZero.range_map_eq_ker_map
      (inlKer_injective φ ψ) (sndHom_surjective ψ hφ) (exact_inlKer_sndHom φ ψ)).symm)
    (by rw [← UnitizationKZero.map_comp, fstHom_comp_inl])

/-- The boundary map `∂₀` vanishes on the classes which come from `K₀(A)`. -/
@[simp]
theorem exponentialBoundary_map_left (x : UnitizationKZero ℂ A) :
    exponentialBoundary φ ψ hφ (UnitizationKZero.map φ x) = 0 := by
  simpa using (exact_sub_exponentialBoundary ψ hφ).apply_apply_eq_zero (x, 0)

/-- The boundary map `∂₀` vanishes on the classes which come from `K₀(B)`. -/
@[simp]
theorem exponentialBoundary_map_right (y : UnitizationKZero ℂ B) :
    exponentialBoundary φ ψ hφ (UnitizationKZero.map ψ y) = 0 := by
  simpa using (exact_sub_exponentialBoundary ψ hφ).apply_apply_eq_zero (0, y)

/-- The values of the boundary map `∂₀` become trivial in `K₁(A)`. -/
@[simp]
theorem map_fstHom_toMul_exponentialBoundary (z : UnitizationKZero ℂ C) :
    UnitizationKOne.map (fstHom φ ψ) (exponentialBoundary φ ψ hφ z).toMul = 1 :=
  congrArg Prod.fst ((exact_exponentialBoundary_prod ψ hφ).apply_apply_eq_zero z)

/-- The values of the boundary map `∂₀` become trivial in `K₁(B)`. -/
@[simp]
theorem map_sndHom_toMul_exponentialBoundary (z : UnitizationKZero ℂ C) :
    UnitizationKOne.map (sndHom φ ψ) (exponentialBoundary φ ψ hφ z).toMul = 1 :=
  congrArg Prod.snd ((exact_exponentialBoundary_prod ψ hφ).apply_apply_eq_zero z)

/-- The boundary map `∂₁` vanishes on the classes which come from `K₁(A)`. -/
@[simp]
theorem indexBoundary_ofMul_map_left (x : UnitizationKOne ℂ A) :
    indexBoundary φ ψ hφ (.ofMul (UnitizationKOne.map φ x)) = 0 := by
  simpa using (exact_sub_indexBoundary ψ hφ).apply_apply_eq_zero (.ofMul x, 0)

/-- The boundary map `∂₁` vanishes on the classes which come from `K₁(B)`. -/
@[simp]
theorem indexBoundary_ofMul_map_right (y : UnitizationKOne ℂ B) :
    indexBoundary φ ψ hφ (.ofMul (UnitizationKOne.map ψ y)) = 0 := by
  simpa using (exact_sub_indexBoundary ψ hφ).apply_apply_eq_zero (0, .ofMul y)

/-- The values of the boundary map `∂₁` become trivial in `K₀(A)`. -/
@[simp]
theorem map_fstHom_indexBoundary (z : Additive (UnitizationKOne ℂ C)) :
    UnitizationKZero.map (fstHom φ ψ) (indexBoundary φ ψ hφ z) = 0 :=
  congrArg Prod.fst ((exact_indexBoundary_prod ψ hφ).apply_apply_eq_zero z)

/-- The values of the boundary map `∂₁` become trivial in `K₀(B)`. -/
@[simp]
theorem map_sndHom_indexBoundary (z : Additive (UnitizationKOne ℂ C)) :
    UnitizationKZero.map (sndHom φ ψ) (indexBoundary φ ψ hφ z) = 0 :=
  congrArg Prod.snd ((exact_indexBoundary_prod ψ hφ).apply_apply_eq_zero z)

end Exact

section EitherLeg

variable (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C)

/-- **The Mayer–Vietoris sequence at `K₀(A) × K₀(B)`.** If one of `φ : A → C` and `ψ : B → C` is
surjective, classes `x` in `K₀(A)` and `y` in `K₀(B)` have the same image in `K₀(C)` exactly when
they are the images of one class of `K₀(A ×_C B)`. -/
theorem unitizationKZero_exact_prod_sub (h : Function.Surjective φ ∨ Function.Surjective ψ) :
    Function.Exact
      ((UnitizationKZero.map (fstHom φ ψ)).prod (UnitizationKZero.map (sndHom φ ψ)))
      ((UnitizationKZero.map φ).comp
        (AddMonoidHom.fst (UnitizationKZero ℂ A) (UnitizationKZero ℂ B)) -
        (UnitizationKZero.map ψ).comp
        (AddMonoidHom.snd (UnitizationKZero ℂ A) (UnitizationKZero ℂ B))) := by
  obtain hφ | hψ := h
  · exact unitizationKZero_exact_prod_sub_of_left ψ hφ
  · -- `A ×_C B` is `B ×_C A` with the two factors exchanged.
    rw [← sndHom_comp_swap φ ψ, ← fstHom_comp_swap φ ψ, UnitizationKZero.map_comp,
      UnitizationKZero.map_comp]
    exact (unitizationKZero_exact_prod_sub_of_left φ hψ).prod_sub_swap
      (UnitizationKZero.map_starAlgEquiv_bijective (swap φ ψ)).surjective

/-- **The Mayer–Vietoris sequence at `K₁(A) × K₁(B)`.** If one of `φ : A → C` and `ψ : B → C` is
surjective, classes `x` in `K₁(A)` and `y` in `K₁(B)` have the same image in `K₁(C)` exactly when
they are the images of one class of `K₁(A ×_C B)`. -/
theorem unitizationKOne_exact_prod_sub (h : Function.Surjective φ ∨ Function.Surjective ψ) :
    Function.Exact
      ((MonoidHom.toAdditive (UnitizationKOne.map (fstHom φ ψ))).prod
        (MonoidHom.toAdditive (UnitizationKOne.map (sndHom φ ψ))))
      ((MonoidHom.toAdditive (UnitizationKOne.map φ)).comp
        (AddMonoidHom.fst (Additive (UnitizationKOne ℂ A)) (Additive (UnitizationKOne ℂ B))) -
        (MonoidHom.toAdditive (UnitizationKOne.map ψ)).comp
        (AddMonoidHom.snd (Additive (UnitizationKOne ℂ A)) (Additive (UnitizationKOne ℂ B)))) := by
  obtain hφ | hψ := h
  · exact unitizationKOne_exact_prod_sub_of_left ψ hφ
  · -- `A ×_C B` is `B ×_C A` with the two factors exchanged.
    rw [← sndHom_comp_swap φ ψ, ← fstHom_comp_swap φ ψ, UnitizationKOne.map_comp,
      UnitizationKOne.map_comp, MonoidHom.toAdditive_comp, MonoidHom.toAdditive_comp]
    exact (unitizationKOne_exact_prod_sub_of_left φ hψ).prod_sub_swap
      (MonoidHom.toAdditive_surjective_iff.2
        (UnitizationKOne.map_starAlgEquiv_bijective (swap φ ψ)).surjective)

end EitherLeg

end TauCeti.CStarPullback
