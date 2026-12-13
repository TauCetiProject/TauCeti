/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Analysis.CStarAlgebra.Representation.GNS
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Equiv

/-!
# Associativity of the minimal C*-tensor product

For C*-algebras `A`, `B`, `C` the minimal tensor product is associative: there is a star
isomorphism `TauCeti.MinTensorProduct.assoc : (A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)` sending
`(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`.

The proof is spatial. Choose faithful representations `π`, `ρ`, `σ` of `A`, `B`, `C`
(`TauCeti.CStarAlgebra.exists_faithful_nondegenerate_representation`). The spatial realizations
of `A ⊗min B` and then of `(A ⊗min B) ⊗min C` by `π ⊗ ρ` and `σ` are
injective (`TauCeti.MinTensorProduct.spatialTensorHom_injective`), and the same holds on the
other side. The Hilbert-space associator `(E ⊗₂ F) ⊗₂ G ≃ E ⊗₂ (F ⊗₂ G)`
(`TensorProduct.assocIsometryCompletion`) conjugates `(π a ⊗ ρ b) ⊗ σ c` to
`π a ⊗ (ρ b ⊗ σ c)`, so the two realizations, after conjugation, have the same closed range.
That range is identified through elementary tensors by
`TauCeti.CStarTensorProduct.apply_mem_of_forall_tmul_mem`: a continuous linear map out of
`X ⊗min Y` takes values in a closed submodule once it does on `x ⊗ y` for `x` and `y` in sets
spanning dense subspaces of `X` and `Y`. The associator is the only star isomorphism with this
action on elementary tensors (`TauCeti.MinTensorProduct.eq_assoc`), since maps out of
`(A ⊗min B) ⊗min C` are determined on `(a ⊗ b) ⊗ c`
(`TauCeti.CStarTensorProduct.starAlgHom_ext_threefold`).

## Main declarations

* `TauCeti.MinTensorProduct.assoc`: the associator `(A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)`.

## Main statements

* `TauCeti.MinTensorProduct.assoc_of_of_tmul`: the associator on elementary tensors.
* `TauCeti.MinTensorProduct.assoc_symm_of_tmul_of`: its inverse on elementary tensors.
* `TauCeti.MinTensorProduct.eq_assoc`: uniqueness of the associator.
* `TauCeti.MinTensorProduct.assoc_map`, `TauCeti.MinTensorProduct.assoc_symm_map`: naturality of
  the associator and of its inverse.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.2.5–II.9.2.6.
-/

public section

noncomputable section

open UniformSpace TensorProduct
open scoped CStarAlgebra

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

/-- The whole space spans a dense subspace. -/
private theorem dense_span_univ {X : Type*} [NonUnitalCStarAlgebra X] :
    Dense (Submodule.span ℂ (Set.univ : Set X) : Set X) := by
  simp [Submodule.span_univ]

section Assoc

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- The elements of the image of the algebraic tensor product span a dense subspace of
`A ⊗min B`. -/
private theorem dense_span_range_of :
    Dense (Submodule.span ℂ (Set.range (of (minCStarTensorNorm A B))) :
      Set (MinTensorProduct A B)) :=
  denseRange_of.mono Submodule.subset_span

/-- Two faithful representations of `(A ⊗min B) ⊗min C` and of `A ⊗min (B ⊗min C)` on the same
Hilbert space that agree on `(a ⊗ b) ⊗ c` and `a ⊗ (b ⊗ c)` give a star isomorphism between the two
tensor products intertwining them. -/
private theorem exists_starAlgEquiv_of_realizations {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (κ₁ : MinTensorProduct (MinTensorProduct A B) C →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (κ₂ : MinTensorProduct A (MinTensorProduct B C) →⋆ₙₐ[ℂ] (K →L[ℂ] K))
    (h₁ : Function.Injective κ₁) (h₂ : Function.Injective κ₂)
    (h : ∀ a b c, κ₁ (of (minCStarTensorNorm _ C) (of (minCStarTensorNorm A B) (a ⊗ₜ b) ⊗ₜ c)) =
      κ₂ (of (minCStarTensorNorm A _) (a ⊗ₜ of (minCStarTensorNorm B C) (b ⊗ₜ c)))) :
    ∃ e : MinTensorProduct (MinTensorProduct A B) C ≃⋆ₐ[ℂ]
      MinTensorProduct A (MinTensorProduct B C), ∀ u, κ₂ (e u) = κ₁ u := by
  have hsub (u) : κ₁ u ∈ κ₂.range := by
    refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le ⟨κ₁, map_continuous κ₁⟩
      (R := κ₂.range.toNonUnitalSubalgebra.toSubmodule) κ₂.isClosed_setRange
      dense_span_range_of dense_span_univ ?_ u
    rintro _ ⟨w, rfl⟩ c -
    induction w using TensorProduct.inductionOn with
    | tmul a b => exact ⟨_, (h a b c).symm⟩
    | add w w' hw hw' => simpa [TensorProduct.add_tmul] using add_mem hw hw'
  have hsup (v) : κ₂ v ∈ κ₁.range := by
    refine apply_mem_of_forall_tmul_mem minCStarTensorNorm_tmul_le ⟨κ₂, map_continuous κ₂⟩
      (R := κ₁.range.toNonUnitalSubalgebra.toSubmodule) κ₁.isClosed_setRange
      dense_span_univ dense_span_range_of ?_ v
    rintro a - _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul b c => exact ⟨_, h a b c⟩
    | add w w' hw hw' => simpa [TensorProduct.tmul_add] using add_mem hw hw'
  let φ := (StarAlgEquiv.ofInjective' κ₂ h₂).symm.toNonUnitalStarAlgHom.comp
    (κ₁.codRestrict κ₂.range hsub)
  have hφ (u) : κ₂ (φ u) = κ₁ u := by
    rw [← StarAlgEquiv.ofInjective'_apply κ₂ h₂]
    simp [φ]
  refine ⟨StarAlgEquiv.ofBijective φ ⟨fun u v huv ↦ h₁ ?_, fun v ↦ ?_⟩, hφ⟩
  · rw [← hφ, ← hφ, huv]
  · obtain ⟨u, hu⟩ := (NonUnitalStarAlgHom.mem_range κ₁).1 (hsup v)
    exact ⟨u, h₂ ((hφ u).trans hu)⟩

/-- Conjugation by the Hilbert-space associator carries `(π a ⊗ ρ b) ⊗ σ c` to
`π a ⊗ (ρ b ⊗ σ c)`. -/
private theorem conj_spatialTensorHom_spatialTensorHom_of_of_tmul {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (π : A →⋆ₙₐ[ℂ] (E →L[ℂ] E)) (ρ : B →⋆ₙₐ[ℂ] (F →L[ℂ] F)) (σ : C →⋆ₙₐ[ℂ] (G →L[ℂ] G))
    (a : A) (b : B) (c : C) :
    (TensorProduct.assocIsometryCompletion ℂ E F G).conjStarAlgEquiv
        (spatialTensorHom (spatialTensorHom π ρ) σ
          (of (minCStarTensorNorm _ C) (of (minCStarTensorNorm A B) (a ⊗ₜ b) ⊗ₜ c))) =
      spatialTensorHom π (spatialTensorHom ρ σ)
        (of (minCStarTensorNorm A _) (a ⊗ₜ of (minCStarTensorNorm B C) (b ⊗ₜ c))) := by
  ext w
  simp [← TensorProduct.mapLCompletion_mapLCompletion_assocIsometryCompletion]

/-- The associator `(A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)` exists. -/
private theorem exists_assoc : ∃ e : MinTensorProduct (MinTensorProduct A B) C ≃⋆ₐ[ℂ]
    MinTensorProduct A (MinTensorProduct B C), ∀ (a : A) (b : B) (c : C),
      e (of (minCStarTensorNorm _ C) (of (minCStarTensorNorm A B) (a ⊗ₜ b) ⊗ₜ c)) =
        of (minCStarTensorNorm A _) (a ⊗ₜ of (minCStarTensorNorm B C) (b ⊗ₜ c)) := by
  obtain ⟨E, _, _, _, π, hπ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation A
  obtain ⟨F, _, _, _, ρ, hρ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation B
  obtain ⟨G, _, _, _, σ, hσ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation C
  let U := TensorProduct.assocIsometryCompletion ℂ E F G
  obtain ⟨e, he⟩ := exists_starAlgEquiv_of_realizations
    (U.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp (spatialTensorHom (spatialTensorHom π ρ) σ))
    (spatialTensorHom π (spatialTensorHom ρ σ))
    (U.conjStarAlgEquiv.injective.comp
      (spatialTensorHom_injective (spatialTensorHom_injective hπ hρ) hσ))
    (spatialTensorHom_injective hπ (spatialTensorHom_injective hρ hσ))
    (conj_spatialTensorHom_spatialTensorHom_of_of_tmul π ρ σ)
  refine ⟨e, fun a b c ↦ spatialTensorHom_injective hπ (spatialTensorHom_injective hρ hσ) ?_⟩
  rw [he]
  exact conj_spatialTensorHom_spatialTensorHom_of_of_tmul π ρ σ a b c

variable (A B C) in
/-- **Associativity of the minimal C*-tensor product**: the star isomorphism
`(A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)` sending `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`
(`TauCeti.MinTensorProduct.assoc_of_of_tmul`). -/
def assoc : MinTensorProduct (MinTensorProduct A B) C ≃⋆ₐ[ℂ]
    MinTensorProduct A (MinTensorProduct B C) :=
  exists_assoc.choose

/-- The associator sends `(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`. -/
@[simp]
theorem assoc_of_of_tmul (a : A) (b : B) (c : C) :
    assoc A B C (of (minCStarTensorNorm _ C) (of (minCStarTensorNorm A B) (a ⊗ₜ b) ⊗ₜ c)) =
      of (minCStarTensorNorm A _) (a ⊗ₜ of (minCStarTensorNorm B C) (b ⊗ₜ c)) :=
  exists_assoc.choose_spec a b c

/-- The inverse of the associator sends `a ⊗ (b ⊗ c)` to `(a ⊗ b) ⊗ c`. -/
@[simp]
theorem assoc_symm_of_tmul_of (a : A) (b : B) (c : C) :
    (assoc A B C).symm
        (of (minCStarTensorNorm A _) (a ⊗ₜ of (minCStarTensorNorm B C) (b ⊗ₜ c))) =
      of (minCStarTensorNorm _ C) (of (minCStarTensorNorm A B) (a ⊗ₜ b) ⊗ₜ c) := by
  rw [StarAlgEquiv.symm_apply_eq, assoc_of_of_tmul]

/-- The associator is the only star isomorphism `(A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)` sending
`(a ⊗ b) ⊗ c` to `a ⊗ (b ⊗ c)`. -/
theorem eq_assoc {e : MinTensorProduct (MinTensorProduct A B) C ≃⋆ₐ[ℂ]
      MinTensorProduct A (MinTensorProduct B C)}
    (he : ∀ (a : A) (b : B) (c : C),
      e (of (minCStarTensorNorm _ C) (of (minCStarTensorNorm A B) (a ⊗ₜ b) ⊗ₜ c)) =
        of (minCStarTensorNorm A _) (a ⊗ₜ of (minCStarTensorNorm B C) (b ⊗ₜ c))) :
    e = assoc A B C :=
  StarAlgEquiv.ext fun u ↦ DFunLike.congr_fun (starAlgHom_ext_threefold minCStarTensorNorm_tmul_le
    (φ := e.toNonUnitalStarAlgHom) (ψ := (assoc A B C).toNonUnitalStarAlgHom)
    fun a b c ↦ by simp [he]) u

section Map

variable {A' B' C' : Type*} [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B']
  [NonUnitalCStarAlgebra C']

/-- **Naturality of the associator**: `assoc ∘ ((φ ⊗ ψ) ⊗ χ) = (φ ⊗ (ψ ⊗ χ)) ∘ assoc`. -/
theorem assoc_map (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (χ : C →⋆ₙₐ[ℂ] C')
    (u : MinTensorProduct (MinTensorProduct A B) C) :
    assoc A' B' C' (map (map φ ψ) χ u) = map φ (map ψ χ) (assoc A B C u) := by
  have h : (assoc A' B' C').toNonUnitalStarAlgHom.comp (map (map φ ψ) χ) =
      (map φ (map ψ χ)).comp (assoc A B C).toNonUnitalStarAlgHom :=
    starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun a b c ↦ by
      simp
  exact DFunLike.congr_fun h u

/-- **Naturality of the inverse associator**:
`assoc⁻¹ ∘ (φ ⊗ (ψ ⊗ χ)) = ((φ ⊗ ψ) ⊗ χ) ∘ assoc⁻¹`. -/
theorem assoc_symm_map (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') (χ : C →⋆ₙₐ[ℂ] C')
    (u : MinTensorProduct A (MinTensorProduct B C)) :
    (assoc A' B' C').symm (map φ (map ψ χ) u) = map (map φ ψ) χ ((assoc A B C).symm u) := by
  rw [StarAlgEquiv.symm_apply_eq, assoc_map, StarAlgEquiv.apply_symm_apply]

end Map

end Assoc

end MinTensorProduct

end TauCeti
