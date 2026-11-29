/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Product
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Analysis.CStarAlgebra.Representation.GNS
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import Mathlib.Analysis.CStarAlgebra.Spectrum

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
`TauCeti.MinTensorProduct.apply_mem_of_forall_tmul_mem`: a star homomorphism out of `X ⊗min Y`
takes values in a closed star subalgebra once it does on `x ⊗ y` for `x` and `y` in sets spanning
dense subspaces of `X` and `Y`.

## Main declarations

* `TauCeti.MinTensorProduct.assoc`: the associator `(A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)`.

## Main statements

* `TauCeti.MinTensorProduct.apply_mem_of_forall_tmul_mem`: the range criterion above.
* `TauCeti.MinTensorProduct.assoc_of_of_tmul`: the associator on elementary tensors.
* `TauCeti.MinTensorProduct.assoc_symm_of_tmul_of`: its inverse on elementary tensors.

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

section Criterion

variable {X Y Z : Type*} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
  [NonUnitalCStarAlgebra Z]

/-- A star homomorphism `κ` out of `X ⊗min Y` takes values in a closed star subalgebra `R` as
soon as `κ (x ⊗ y) ∈ R` for all `x ∈ s` and `y ∈ t`, where the spans of `s` and `t` are dense in
`X` and `Y`. -/
theorem apply_mem_of_forall_tmul_mem (κ : MinTensorProduct X Y →⋆ₙₐ[ℂ] Z)
    {R : NonUnitalStarSubalgebra ℂ Z} (hR : IsClosed (R : Set Z)) {s : Set X} {t : Set Y}
    (hs : Dense (Submodule.span ℂ s : Set X)) (ht : Dense (Submodule.span ℂ t : Set Y))
    (h : ∀ x ∈ s, ∀ y ∈ t, κ (of (minCStarTensorNorm X Y) (x ⊗ₜ y)) ∈ R)
    (u : MinTensorProduct X Y) : κ u ∈ R := by
  have hleft (y : Y) (hy : ∀ x ∈ s, κ (of (minCStarTensorNorm X Y) (x ⊗ₜ y)) ∈ R) (x : X) :
      κ (of (minCStarTensorNorm X Y) (x ⊗ₜ y)) ∈ R := by
    let g : X →+ MinTensorProduct X Y :=
      (of (minCStarTensorNorm X Y) : X ⊗[ℂ] Y →+ MinTensorProduct X Y).comp
        ((TensorProduct.mk ℂ X Y).flip y).toAddMonoidHom
    have hg : Continuous (κ ∘ g) := (map_continuous κ).comp <|
      AddMonoidHomClass.continuous_of_bound g ‖y‖ fun x ↦ by simp [g, mul_comm]
    have hspan : (Submodule.span ℂ s : Set X) ⊆ (κ ∘ g) ⁻¹' R := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hy x hx
      | zero => simp [g]
      | add x x' _ _ hx hx' => simpa [g, TensorProduct.add_tmul] using R.add_mem hx hx'
      | smul c x _ hx =>
        change κ (of _ ((c • x) ⊗ₜ y)) ∈ R
        rw [← TensorProduct.smul_tmul', map_smul, map_smul]
        exact R.smul_mem c hx
    exact closure_minimal hspan (hR.preimage hg) (hs x)
  have hright (x : X) (hx : ∀ y ∈ t, κ (of (minCStarTensorNorm X Y) (x ⊗ₜ y)) ∈ R) (y : Y) :
      κ (of (minCStarTensorNorm X Y) (x ⊗ₜ y)) ∈ R := by
    let g : Y →+ MinTensorProduct X Y :=
      (of (minCStarTensorNorm X Y) : X ⊗[ℂ] Y →+ MinTensorProduct X Y).comp
        (TensorProduct.mk ℂ X Y x).toAddMonoidHom
    have hg : Continuous (κ ∘ g) := (map_continuous κ).comp <|
      AddMonoidHomClass.continuous_of_bound g ‖x‖ fun y ↦ by simp [g]
    have hspan : (Submodule.span ℂ t : Set Y) ⊆ (κ ∘ g) ⁻¹' R := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hx y hy
      | zero => simp [g]
      | add y y' _ _ hy hy' => simpa [g, TensorProduct.tmul_add] using R.add_mem hy hy'
      | smul c y _ hy => simpa [g, TensorProduct.tmul_smul] using R.smul_mem c hy
    exact closure_minimal hspan (hR.preimage hg) (ht y)
  have htmul (x : X) (y : Y) : κ (of (minCStarTensorNorm X Y) (x ⊗ₜ y)) ∈ R :=
    hright x (fun y hy ↦ hleft y (fun x hx ↦ h x hx y hy) x) y
  have hrange : Set.range (of (minCStarTensorNorm X Y)) ⊆ κ ⁻¹' R := by
    rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul x y => exact htmul x y
    | add w w' hw hw' => simpa using R.add_mem hw hw'
  exact closure_minimal hrange (hR.preimage (map_continuous κ)) (denseRange_of u)

/-- The whole space spans a dense subspace. -/
private theorem dense_span_univ : Dense (Submodule.span ℂ (Set.univ : Set X) : Set X) := by
  simp [Submodule.span_univ]

end Criterion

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
  have hclosed₁ : IsClosed (κ₁.range : Set (K →L[ℂ] K)) := by
    rw [NonUnitalStarAlgHom.coe_range]
    exact κ₁.isClosed_setRange
  have hclosed₂ : IsClosed (κ₂.range : Set (K →L[ℂ] K)) := by
    rw [NonUnitalStarAlgHom.coe_range]
    exact κ₂.isClosed_setRange
  have hsub (u) : κ₁ u ∈ κ₂.range := by
    refine apply_mem_of_forall_tmul_mem _ hclosed₂ dense_span_range_of dense_span_univ ?_ u
    rintro _ ⟨w, rfl⟩ c -
    induction w using TensorProduct.inductionOn with
    | tmul a b => exact ⟨_, (h a b c).symm⟩
    | add w w' hw hw' => simpa [TensorProduct.add_tmul] using add_mem hw hw'
  have hsup (v) : κ₂ v ∈ κ₁.range := by
    refine apply_mem_of_forall_tmul_mem _ hclosed₁ dense_span_univ dense_span_range_of ?_ v
    rintro a - _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul b c => exact ⟨_, h a b c⟩
    | add w w' hw hw' => simpa [TensorProduct.tmul_add] using add_mem hw hw'
  choose g hg using fun u ↦ (NonUnitalStarAlgHom.mem_range κ₂).1 (hsub u)
  let φ : MinTensorProduct (MinTensorProduct A B) C →⋆ₙₐ[ℂ]
      MinTensorProduct A (MinTensorProduct B C) :=
    { toFun := g
      map_smul' := fun c u ↦ h₂ <| by simp [hg]
      map_zero' := h₂ <| by simp [hg]
      map_add' := fun u v ↦ h₂ <| by simp [hg]
      map_mul' := fun u v ↦ h₂ <| by simp [hg]
      map_star' := fun u ↦ h₂ <| by rw [hg, map_star κ₁, map_star κ₂, hg] }
  have hφ (u) : κ₂ (φ u) = κ₁ u := hg u
  refine ⟨StarAlgEquiv.ofBijective φ ⟨fun u v huv ↦ h₁ ?_, fun v ↦ ?_⟩, hφ⟩
  · rw [← hφ, ← hφ, huv]
  · obtain ⟨u, hu⟩ := (NonUnitalStarAlgHom.mem_range κ₁).1 (hsup v)
    exact ⟨u, h₂ ((hφ u).trans hu)⟩

/-- The associator `(A ⊗min B) ⊗min C ≃ A ⊗min (B ⊗min C)` exists. -/
theorem exists_assoc : ∃ e : MinTensorProduct (MinTensorProduct A B) C ≃⋆ₐ[ℂ]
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
    (spatialTensorHom_injective hπ (spatialTensorHom_injective hρ hσ)) fun a b c ↦ by
      ext w
      simp [U, ← TensorProduct.mapLCompletion_mapLCompletion_assocIsometryCompletion]
  refine ⟨e, fun a b c ↦ spatialTensorHom_injective hπ (spatialTensorHom_injective hρ hσ) ?_⟩
  rw [he]
  ext w
  simp [U, ← TensorProduct.mapLCompletion_mapLCompletion_assocIsometryCompletion]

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

end Assoc

end MinTensorProduct

end TauCeti
