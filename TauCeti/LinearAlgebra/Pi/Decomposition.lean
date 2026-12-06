/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Decompositions of a module into a finite product

Let `M` be a module and `A : ι → Type*` a finite family of modules. Linear maps `J k : A k → M`
and `p k : M → A k` with

`p k ∘ J k = id`, `p k ∘ J l = 0` for `k ≠ l`, and `∑ k, J k ∘ p k = id`

(`LinearMap.IsPiDecomposition J p`) exhibit `M` as the direct sum of the images of the `J k`, with
projections `p k`. The coordinate inclusions and projections of `Π k, A k` are the model
(`LinearMap.isPiDecomposition_single_proj`), and every such decomposition identifies `M` with
`Π k, A k`, by `u ↦ (p k u)ₖ` with inverse `x ↦ ∑ k, J k (x k)`
(`LinearEquiv.ofPiDecomposition`). Reindexing by a bijection gives a decomposition again
(`LinearMap.IsPiDecomposition.comp_equiv`). The even part `Ω^even = ⊕ₖ Ω^{2k}` of the
differential forms is the geometric example: it is how the bundle of all even-degree terms of a
complex is decomposed.

Relative to such decompositions of `M₁`, `M₂`, `M₃`, a map assembled from blocks
`f k : A₁ k → A₂ k` as `∑ k, J₂ k ∘ f k ∘ p₁ k` is the conjugate of the componentwise map
`LinearMap.piMap f` (`LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition`). For two such
block-diagonal maps `F` with blocks `f k` and `G` with blocks `g k`:

* `G ∘ F` is the block-diagonal map with blocks `g k ∘ f k`
  (`LinearEquiv.symm_comp_piMap_comp_comp_symm_comp_piMap_comp`);
* `F`, `G` is exact exactly when every `f k`, `g k` is, by combining the invariance of exactness
  under conjugation (`LinearEquiv.symm_comp_comp_exact_iff_exact`) with the exactness of
  componentwise maps (`LinearMap.exact_piMap_iff`);
* over a division ring, the homology `ker G ⧸ range F` has the dimension
  `∑ k, dim (ker (g k) ⧸ range (f k))`, when it is finite dimensional
  (`LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range`).

These are the algebraic steps that identify the cohomology and the exactness of a complex folded
into a two-periodic one, `Ω^even → Ω^odd → Ω^even`, with those of the original complex.
-/

public section

open Function LinearMap

section Decomposition

variable {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
  [Module R M] {A : ι → Type*} [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]

namespace LinearMap

/-- **A decomposition of a module into a finite product.** The maps `J k : A k → M` and
`p k : M → A k` satisfy `p k ∘ J k = id`, `p k ∘ J l = 0` for `k ≠ l` and
`∑ k, J k ∘ p k = id`: `M` is the direct sum of the images of the `J k`, with projections
`p k`. -/
structure IsPiDecomposition (J : ∀ k, A k →ₗ[R] M) (p : ∀ k, M →ₗ[R] A k) : Prop where
  /-- Each `p k` is a left inverse of `J k`. -/
  comp_self : ∀ k, p k ∘ₗ J k = LinearMap.id
  /-- The projection `p k` kills the image of `J l` for `l ≠ k`. -/
  comp_of_ne : ∀ k l, k ≠ l → p k ∘ₗ J l = 0
  /-- The images of the `J k` span `M`. -/
  sum_comp : ∑ k, J k ∘ₗ p k = LinearMap.id

variable (R A) in
/-- The coordinate inclusions and projections decompose `Π k, A k`. -/
theorem isPiDecomposition_single_proj [DecidableEq ι] :
    IsPiDecomposition (single R A) (proj (R := R) (φ := A)) where
  comp_self := proj_comp_single_same R A
  comp_of_ne := proj_comp_single_ne R A
  sum_comp := LinearMap.ext fun x ↦ by simp [LinearMap.sum_apply, Finset.univ_sum_single]

/-- Reindexing a decomposition by a bijection `σ : ι' ≃ ι` gives a decomposition. -/
theorem IsPiDecomposition.comp_equiv {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k}
    (h : IsPiDecomposition J p) {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) :
    IsPiDecomposition (fun k ↦ J (σ k)) (fun k ↦ p (σ k)) where
  comp_self k := h.comp_self (σ k)
  comp_of_ne _ _ hkl := h.comp_of_ne _ _ (σ.injective.ne hkl)
  sum_comp := (Equiv.sum_comp σ fun k ↦ J k ∘ₗ p k).trans h.sum_comp

end LinearMap

namespace LinearEquiv

variable {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k}

/-- **The identification of a decomposed module with a finite product.** A decomposition
`LinearMap.IsPiDecomposition J p` identifies `M` with `Π k, A k`, by `u ↦ (p k u)ₖ`, with inverse
`x ↦ ∑ k, J k (x k)`. -/
def ofPiDecomposition (h : IsPiDecomposition J p) : M ≃ₗ[R] ∀ k, A k :=
  LinearEquiv.ofLinearMap (LinearMap.pi p) (∑ k, J k ∘ₗ LinearMap.proj k)
    (by
      classical
      refine LinearMap.pi_ext fun l y ↦ funext fun k ↦ ?_
      -- Only the term of index `l` of `∑ j, J j (Pi.single l y j)` is nonzero.
      have hsum : ∑ j, J j (Pi.single l y j) = J l y :=
        (Finset.sum_eq_single l (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)).trans
          (by simp)
      rcases eq_or_ne k l with rfl | hkl
      · simpa [LinearMap.sum_apply, hsum] using LinearMap.congr_fun (h.comp_self k) y
      · simpa [LinearMap.sum_apply, hsum, Pi.single_eq_of_ne hkl] using
          LinearMap.congr_fun (h.comp_of_ne k l hkl) y)
    (LinearMap.ext fun u ↦ by simpa [LinearMap.sum_apply] using LinearMap.congr_fun h.sum_comp u)

variable {h : IsPiDecomposition J p}

@[simp]
theorem ofPiDecomposition_apply (u : M) (k : ι) : ofPiDecomposition h u k = p k u :=
  (rfl)

@[simp]
theorem ofPiDecomposition_symm_apply (x : ∀ k, A k) :
    (ofPiDecomposition h).symm x = ∑ k, J k (x k) := by
  simp [ofPiDecomposition, LinearMap.sum_apply]

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] {B : ι → Type*}
  [∀ k, AddCommMonoid (B k)] [∀ k, Module R (B k)] {J' : ∀ k, B k →ₗ[R] M'}
  {p' : ∀ k, M' →ₗ[R] B k} {h' : IsPiDecomposition J' p'}

/-- **Block-diagonal maps.** Relative to decompositions of `M` and `M'`, the conjugate of the
componentwise map `LinearMap.piMap f` is the map `∑ k, J' k ∘ f k ∘ p k` assembled from the
blocks `f k : A k → B k`. -/
theorem symm_comp_piMap_comp_ofPiDecomposition (f : ∀ k, A k →ₗ[R] B k) :
    (ofPiDecomposition h').symm.toLinearMap ∘ₗ LinearMap.piMap f ∘ₗ
        (ofPiDecomposition h).toLinearMap =
      ∑ k, J' k ∘ₗ f k ∘ₗ p k := by
  ext u
  simp [LinearMap.sum_apply]

end LinearEquiv

end Decomposition

namespace LinearEquiv

/-- **Composition of block-diagonal maps.** For identifications `eᵢ : Mᵢ ≃ Π k, Aᵢ k`, the
composition of the conjugates `e₂⁻¹ ∘ piMap f ∘ e₁` and `e₃⁻¹ ∘ piMap g ∘ e₂` of two componentwise
maps is the conjugate `e₃⁻¹ ∘ piMap (g ∘ f) ∘ e₁` of the componentwise composition. -/
theorem symm_comp_piMap_comp_comp_symm_comp_piMap_comp {R ι : Type*} [Semiring R]
    {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R M₁]
    [Module R M₂] [Module R M₃] {A₁ A₂ A₃ : ι → Type*} [∀ k, AddCommMonoid (A₁ k)]
    [∀ k, AddCommMonoid (A₂ k)] [∀ k, AddCommMonoid (A₃ k)] [∀ k, Module R (A₁ k)]
    [∀ k, Module R (A₂ k)] [∀ k, Module R (A₃ k)]
    (e₁ : M₁ ≃ₗ[R] ∀ k, A₁ k) (e₂ : M₂ ≃ₗ[R] ∀ k, A₂ k) (e₃ : M₃ ≃ₗ[R] ∀ k, A₃ k)
    (f : ∀ k, A₁ k →ₗ[R] A₂ k) (g : ∀ k, A₂ k →ₗ[R] A₃ k) :
    (e₃.symm.toLinearMap ∘ₗ LinearMap.piMap g ∘ₗ e₂.toLinearMap) ∘ₗ
        (e₂.symm.toLinearMap ∘ₗ LinearMap.piMap f ∘ₗ e₁.toLinearMap) =
      e₃.symm.toLinearMap ∘ₗ LinearMap.piMap (fun k ↦ g k ∘ₗ f k) ∘ₗ e₁.toLinearMap := by
  ext u : 1
  simp [funext_iff]

section Homology

variable {ι : Type*} {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  {A₁ A₂ A₃ : ι → Type*} [∀ k, AddCommGroup (A₁ k)] [∀ k, AddCommGroup (A₂ k)]
  [∀ k, AddCommGroup (A₃ k)]

/-- **The homology of block-diagonal maps.** For identifications `eᵢ : Mᵢ ≃ Π k, Aᵢ k` and the
conjugates `F = e₂⁻¹ ∘ piMap f ∘ e₁` and `G = e₃⁻¹ ∘ piMap g ∘ e₂` of two componentwise maps, over
a division ring, if `ker G ⧸ range F` is finite dimensional then its dimension is
`∑ k, dim (ker (g k) ⧸ range (f k))`. -/
theorem finrank_ker_symm_comp_piMap_comp_quotient_range [Fintype ι] {K : Type*} [DivisionRing K]
    [Module K M₁] [Module K M₂] [Module K M₃] [∀ k, Module K (A₁ k)] [∀ k, Module K (A₂ k)]
    [∀ k, Module K (A₃ k)] (e₁ : M₁ ≃ₗ[K] ∀ k, A₁ k) (e₂ : M₂ ≃ₗ[K] ∀ k, A₂ k)
    (e₃ : M₃ ≃ₗ[K] ∀ k, A₃ k) (f : ∀ k, A₁ k →ₗ[K] A₂ k) (g : ∀ k, A₂ k →ₗ[K] A₃ k)
    [Module.Finite K (ker (e₃.symm.toLinearMap ∘ₗ LinearMap.piMap g ∘ₗ e₂.toLinearMap) ⧸
      (range (e₂.symm.toLinearMap ∘ₗ LinearMap.piMap f ∘ₗ e₁.toLinearMap)).comap
        (ker (e₃.symm.toLinearMap ∘ₗ LinearMap.piMap g ∘ₗ e₂.toLinearMap)).subtype)] :
    Module.finrank K
        (ker (e₃.symm.toLinearMap ∘ₗ LinearMap.piMap g ∘ₗ e₂.toLinearMap) ⧸
          (range (e₂.symm.toLinearMap ∘ₗ LinearMap.piMap f ∘ₗ e₁.toLinearMap)).comap
            (ker (e₃.symm.toLinearMap ∘ₗ LinearMap.piMap g ∘ₗ e₂.toLinearMap)).subtype) =
      ∑ k, Module.finrank K (ker (g k) ⧸ (range (f k)).comap (ker (g k)).subtype) := by
  set G := e₃.symm.toLinearMap ∘ₗ LinearMap.piMap g ∘ₗ e₂.toLinearMap
  set F := e₂.symm.toLinearMap ∘ₗ LinearMap.piMap f ∘ₗ e₁.toLinearMap
  -- The components of an element `u` of `ker G` lie in the kernels of the `g k`.
  have hmem (k : ι) (u : ker G) :
      (LinearMap.proj k ∘ₗ e₂.toLinearMap ∘ₗ (ker G).subtype) u ∈ ker (g k) := by
    have hu : e₃.symm (fun k ↦ g k (e₂ u k)) = 0 := u.property
    simpa using congr_fun (e₃.symm.map_eq_zero_iff.1 hu) k
  -- The map sending `u ∈ ker G` to the classes of its components.
  let φ : ker G →ₗ[K] ∀ k, ker (g k) ⧸ (range (f k)).comap (ker (g k)).subtype :=
    LinearMap.pi fun k ↦ Submodule.mkQ _ ∘ₗ
      (LinearMap.proj k ∘ₗ e₂.toLinearMap ∘ₗ (ker G).subtype).codRestrict (ker (g k)) (hmem k)
  have hφ (u : ker G) (k : ι) : φ u k = Submodule.Quotient.mk ⟨e₂ u k, hmem k u⟩ := (rfl)
  refine LinearMap.finrank_quotient_eq_sum_finrank_of_surjective φ (fun q ↦ ?_) ?_
  · -- Lift each class to an element `y k` of `ker (g k)`, and assemble them.
    choose y hy using fun k ↦ Submodule.Quotient.mk_surjective _ (q k)
    refine ⟨⟨e₂.symm fun k ↦ y k, ?_⟩, funext fun k ↦ ?_⟩
    · simp only [G, mem_ker, coe_comp, Function.comp_apply, coe_toLinearMap, apply_symm_apply,
        map_eq_zero_iff]
      funext k
      simp
    · rw [hφ, ← hy k]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
  · -- `u` maps to `0` exactly when each component lies in the range of `f k`, that is when
    -- `e₂ u` lies in the range of `piMap f`.
    ext u
    rw [mem_ker, funext_iff]
    simp only [hφ, Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, mem_range, F, coe_comp, Function.comp_apply, coe_toLinearMap,
      coe_piMap]
    constructor
    · intro h
      choose x hx using h
      refine ⟨e₁.symm x, ?_⟩
      rw [apply_symm_apply, show Pi.map (fun k ↦ ⇑(f k)) x = e₂ u from funext hx,
        symm_apply_apply]
    · rintro ⟨x, hx⟩ k
      exact ⟨e₁ x k, by simp [← hx]⟩

end Homology

end LinearEquiv
