/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import TauCeti.Analysis.InnerProductSpace.Completion
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
public import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Topology.Algebra.Module.Span
import TauCeti.Topology.UniformSpace.Completion.Basic

/-!
# Completed tensor products of Hilbert spaces and amplified operators

For inner product spaces `E` and `F` over `𝕜` (`ℝ` or `ℂ`), Mathlib puts on the algebraic tensor
product `E ⊗[𝕜] F` the inner product with `⟪x ⊗ₜ y, x' ⊗ₜ y'⟫ = ⟪x, x'⟫ ⟪y, y'⟫`. Its completion
`UniformSpace.Completion (E ⊗[𝕜] F)` is the *completed Hilbert tensor product* `E ⊗̂ F`, a Hilbert
space, whether or not `E` and `F` are complete. This file develops the core API and bounded
operators on it.

* The pure tensors `x ⊗ₜ y` span a dense subspace (`TensorProduct.dense_span_coe_tmul`), as do
  those with `x` and `y` in families spanning dense subspaces of the factors
  (`TensorProduct.dense_span_coe_tmul_of_dense_span`), so a
  bounded (semi)linear operator out of `E ⊗̂ F` is determined by its values on them
  (`TensorProduct.completion_ext`, `TensorProduct.completion_ext_iff`), a vector
  orthogonal to all of them vanishes (`TensorProduct.eq_zero_of_forall_inner_coe_tmul`), vectors
  are determined by their inner products with pure tensors
  (`TensorProduct.ext_iff_completion_inner_tmul_right`,
  `TensorProduct.ext_iff_completion_inner_tmul_left`), and a bounded operator maps `E ⊗̂ F` into a
  closed submodule if it maps every pure tensor there
  (`TensorProduct.apply_mem_of_forall_apply_coe_tmul_mem`). The bounded bilinear pure-tensor
  creation map `TensorProduct.tmulCLM` has partial adjoints contracting against a vector in one
  factor and generating amplified rank-one operators (`TensorProduct.flip_tmulCLM_comp_adjoint`,
  `TensorProduct.tmulCLM_comp_adjoint`). A bilinear map into a Hilbert space that multiplies inner
  products extends to an isometry out of `E ⊗̂ F` (`TensorProduct.liftIsometryCompletion`), which
  is unique (`TensorProduct.eq_liftIsometryCompletion_iff`).
* A bounded operator `f : E →L[𝕜] E'` induces the bounded operator `f ⊗ 1` on `E ⊗̂ F`, the
  *amplification* `f.rTensorCompletion F`, which extends `ContinuousLinearMap.rTensor` and sends
  `x ⊗ₜ y` to `f x ⊗ₜ y`. It is the only bounded operator doing so
  (`ContinuousLinearMap.eq_rTensorCompletion_iff`). Symmetrically `g.lTensorCompletion E` is
  `1 ⊗ g`. Operators on both factors commute
  (`ContinuousLinearMap.rTensorCompletion_comp_lTensorCompletion`), and their product is the
  extension `TensorProduct.mapLCompletion f g` of `TensorProduct.mapL f g`, the tensor product
  `f ⊗ g` of the operators, which is likewise unique on pure tensors, has norm `‖f‖ * ‖g‖`
  (`TensorProduct.norm_mapLCompletion`, from `TensorProduct.norm_mapL`) and satisfies
  `(f ⊗ g)† = f† ⊗ g†` (`TensorProduct.adjoint_mapLCompletion`): if `f'` and `g'` are formal
  adjoints of `f` and `g` then `mapL f' g'` is a formal adjoint of `mapL f g`
  (`TensorProduct.inner_mapL_left`), so `ContinuousLinearMap.adjoint_completion` applies.
* For subspaces `p ⊆ E` and `q ⊆ F` on which `f` and `g` act by scalars `α` and `β`, `f ⊗ g` acts
  by `α * β` on the inclusion of `p ⊗ q` (`TensorProduct.mapLCompletion_coe_mapIncl`). The sum
  `(p₁ ⊗ q₁) × (p₂ ⊗ q₂) → E ⊗̂ F` of two such inclusions (`TensorProduct.coprodMapIncl`) is
  injective when `p₁` and `p₂` lie in eigenspaces of one operator for distinct eigenvalues
  (`TensorProduct.coprodMapIncl_injective`).
* Amplification preserves the operator norm when the other factor is nonzero
  (`ContinuousLinearMap.norm_rTensorCompletion`, `ContinuousLinearMap.rTensorCompletionₗᵢ`),
  composition and the identity, and it commutes with adjoints
  (`ContinuousLinearMap.adjoint_rTensorCompletion`), since `f ⊗ 1` is `f ⊗ id`
  (`ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion`) and `id` is its own formal adjoint.
  When `E` is complete, `f ↦ f ⊗ 1` is therefore a unital star algebra homomorphism
  `B(E) →⋆ₐ[𝕜] B(E ⊗̂ F)` (`ContinuousLinearMap.rTensorCompletionStarAlgHom`), injective and
  isometric when `F ≠ 0`. When `F = 0` the completed tensor product is `0`, so every amplification
  is `0`. Amplification preserves isometries
  (`ContinuousLinearMap.norm_rTensorCompletion_apply_of_adjoint_comp_self`,
  `ContinuousLinearMap.norm_lTensorCompletion_apply_of_adjoint_comp_self`).
  Composing with this homomorphism amplifies a representation `π : A → B(E)` to
  `a ↦ π a ⊗ 1` (`NonUnitalStarAlgHom.rTensorCompletion`), and symmetrically `b ↦ 1 ⊗ ρ b`
  (`NonUnitalStarAlgHom.lTensorCompletion`); the two amplifications commute.
* The flip `E ⊗ F ≃ F ⊗ E` extends to a unitary `E ⊗̂ F ≃ F ⊗̂ E`, which exchanges the two
  amplifications (`ContinuousLinearMap.lTensorCompletion_commIsometry_completion`,
  `ContinuousLinearMap.rTensorCompletion_commIsometry_completion`) and the factors of `f ⊗ g`
  (`TensorProduct.mapLCompletion_commIsometry_completion`).

Further constructions on completed tensor products live in sibling modules:
* `TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Equiv`: partial-completion
  identifications, the associator, scalar units, and unitary conjugation formulas.
* `TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.HilbertSum`: vector-valued `ℓ²`
  coordinates from a Hilbert basis of one factor.
* `TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Slice`: vector-functional slice
  maps (Fubini maps).
* `TauCeti.Analysis.InnerProductSpace.TensorProduct.Ultraweak`: ultraweak continuity of
  amplifications and slice maps.

These are the bounded operators `A ⊗ 1` and `1 ⊗ B` on tensor products of Hilbert spaces from which
spatial tensor products of operator algebras are built, and they act on tensor products of `L²`
spaces of sections, for instance in the block operators of products of elliptic operators.

## References

* J. Dixmier, *Von Neumann Algebras*, North-Holland, 1981, Part I, Chapter 2, §§3–4.
* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vols. I–II,
  Academic Press, 1983–1986, §2.6 and §11.2.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 and §VIII.10.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapter IV, §1 and §5.
-/

public section

noncomputable section

open UniformSpace TensorProduct
open scoped InnerProduct InnerProductSpace

variable {𝕜 E E' E'' F F' F'' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F'']

namespace TensorProduct

variable (𝕜 E F) in
/-- The pure tensors span a dense subspace of the completed tensor product of `E` and `F`. -/
theorem dense_span_coe_tmul :
    (Submodule.span 𝕜 (Set.range fun p : E × F ↦
      ((p.1 ⊗ₜ[𝕜] p.2 : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)))).topologicalClosure = ⊤ := by
  have h : Submodule.span 𝕜 (Set.range fun p : E × F ↦
      ((p.1 ⊗ₜ[𝕜] p.2 : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) =
      (⊤ : Submodule 𝕜 (E ⊗[𝕜] F)).map
        ((Completion.toComplL : E ⊗[𝕜] F →L[𝕜] Completion (E ⊗[𝕜] F)) :
          E ⊗[𝕜] F →ₗ[𝕜] Completion (E ⊗[𝕜] F)) := by
    rw [← span_tmul_eq_top, Submodule.map_span]
    congr 1
    ext u
    simp
  exact h ▸ Completion.denseRange_coe.topologicalClosure_map_submodule
    (top_unique (Submodule.le_topologicalClosure _))

/-- The pure tensors `f a ⊗ₜ g b` of vectors of families `f` in `E` and `g` in `F` that span dense
subspaces span a dense subspace of the completed tensor product of `E` and `F`. -/
theorem dense_span_coe_tmul_of_dense_span {α β : Type*} {f : α → E} {g : β → F}
    (hf : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤)
    (hg : (Submodule.span 𝕜 (Set.range g)).topologicalClosure = ⊤) :
    (Submodule.span 𝕜 (Set.range fun p : α × β ↦
      ((f p.1 ⊗ₜ[𝕜] g p.2 : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)))).topologicalClosure = ⊤ := by
  set S := (Submodule.span 𝕜 (Set.range fun p : α × β ↦
    ((f p.1 ⊗ₜ[𝕜] g p.2 : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)))).topologicalClosure
  have hS : IsClosed (S : Set (Completion (E ⊗[𝕜] F))) := Submodule.isClosed_topologicalClosure _
  -- First `x ⊗ₜ g b ∈ S` for every `x`, then `x ⊗ₜ y ∈ S` for all `x` and `y`, by continuity of
  -- `x ↦ x ⊗ₜ g b`, resp. `y ↦ x ⊗ₜ y`, since `f`, resp. `g`, has dense span.
  have hmem (x : E) (y : F) : ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) ∈ S :=
    (Completion.toComplL ∘L mkL 𝕜 E F x).continuous.apply_mem_of_dense_span
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hg) hS (by
        rintro _ ⟨b, rfl⟩
        exact (Completion.toComplL ∘L (mkL 𝕜 E F).flip (g b)).continuous.apply_mem_of_dense_span
          (Submodule.dense_iff_topologicalClosure_eq_top.2 hf) hS (by
            rintro _ ⟨a, rfl⟩
            exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a, b), rfl⟩)) x) y
  rw [eq_top_iff, ← dense_span_coe_tmul 𝕜 E F]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hS
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact hmem x y

/-- Two continuous semilinear maps from the completed tensor product of `E` and `F` to a Hausdorff
space agree when they agree on pure tensors. -/
theorem completion_ext {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {l l' : Completion (E ⊗[𝕜] F) →SL[σ] M}
    (h : ∀ (x : E) (y : F), l (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = l' (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F)) : l = l' := by
  refine DFunLike.coe_injective <| Completion.ext l.continuous l'.continuous fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add _ _ hz₁ hz₂ => rw [Completion.coe_add, map_add, map_add, hz₁, hz₂]

/-- Two continuous semilinear maps from the completed tensor product of `E` and `F` to a Hausdorff
space agree if and only if they agree on pure tensors. -/
theorem completion_ext_iff {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : 𝕜 →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {l l' : Completion (E ⊗[𝕜] F) →SL[σ] M} :
    l = l' ↔ ∀ (x : E) (y : F), l (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = l' (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) :=
  ⟨fun h _ _ ↦ h ▸ rfl, completion_ext⟩

/-- A vector of the completed tensor product that is orthogonal to every pure tensor vanishes. -/
theorem eq_zero_of_forall_inner_coe_tmul {w : Completion (E ⊗[𝕜] F)}
    (h : ∀ x y, ⟪((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)), w⟫_𝕜 = 0) : w = 0 := by
  have hw : innerSL 𝕜 w = 0 := completion_ext fun x y ↦ by
    rw [innerSL_apply_apply, ← inner_conj_symm, h, map_zero, zero_apply]
  simpa using congr($hw w)

/-- A bounded operator out of the completed tensor product maps into a closed submodule as soon as
it maps every pure tensor into it. -/
theorem apply_mem_of_forall_apply_coe_tmul_mem {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    [TopologicalSpace M] {T : Completion (E ⊗[𝕜] F) →L[𝕜] M} {S : Submodule 𝕜 M}
    (hS : IsClosed (S : Set M))
    (h : ∀ x y, T ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)) ∈ S)
    (w : Completion (E ⊗[𝕜] F)) : T w ∈ S := by
  have hle : Submodule.span 𝕜 (Set.range fun p : E × F ↦
      ((p.1 ⊗ₜ[𝕜] p.2 : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F))) ≤ S.comap (T : _ →ₗ[𝕜] M) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun p ↦ h p.1 p.2
  have htop := Submodule.topologicalClosure_minimal _ hle (hS.preimage T.continuous)
  rw [dense_span_coe_tmul] at htop
  exact htop Submodule.mem_top

/-- Vectors in `Completion (E ⊗[𝕜] F)` are determined by right inner products with pure tensors. -/
theorem ext_iff_completion_inner_tmul_right {u v : Completion (E ⊗[𝕜] F)} :
    u = v ↔ ∀ (x : E) (y : F), ⟪u, (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F)⟫_𝕜 = ⟪v, (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F)⟫_𝕜 := by
  rw [← innerSL_inj (𝕜 := 𝕜), completion_ext_iff]; simp

/-- Vectors in `Completion (E ⊗[𝕜] F)` are determined by left inner products with pure tensors. -/
theorem ext_iff_completion_inner_tmul_left {u v : Completion (E ⊗[𝕜] F)} :
    u = v ↔ ∀ (x : E) (y : F), ⟪((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)), u⟫_𝕜 =
      ⟪((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : Completion (E ⊗[𝕜] F)), v⟫_𝕜 := by
  simp_rw [ext_iff_completion_inner_tmul_right (𝕜 := 𝕜), ← inner_conj_symm u, ← inner_conj_symm v,
    (starRingEnd 𝕜).injective.eq_iff]

/-- `Completion (E ⊗[𝕜] F)` is nontrivial if and only if both `E` and `F` are nontrivial. -/
theorem nontrivial_completion_iff :
    Nontrivial (Completion (E ⊗[𝕜] F)) ↔ Nontrivial E ∧ Nontrivial F := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨_, _⟩ ↦ ?_⟩
  · contrapose! h; infer_instance
  · contrapose! h; infer_instance
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    obtain ⟨y, hy⟩ := exists_ne (0 : F)
    have : Nontrivial (E ⊗[𝕜] F) :=
      nontrivial_of_ne (x ⊗ₜ[𝕜] y) 0 (norm_ne_zero_iff.mp <| by simp [hx, hy])
    infer_instance

section mapL

/-- The tensor product `f ⊗ g : E ⊗̂ F →L[𝕜] E' ⊗̂ F'` of bounded operators `f : E →L[𝕜] E'` and
`g : F →L[𝕜] F'` on the completed tensor products: the extension of `TensorProduct.mapL` to the
completions, sending `x ⊗ₜ y` to `f x ⊗ₜ g y`. -/
def mapLCompletion (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E' ⊗[𝕜] F') :=
  (mapL f g).completion

/-- On the algebraic tensor product, `f ⊗ g` is `TensorProduct.mapL f g`. -/
@[simp]
theorem mapLCompletion_coe (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : E ⊗[𝕜] F) :
    mapLCompletion f g u = (mapL f g u : Completion (E' ⊗[𝕜] F')) :=
  ContinuousLinearMap.completion_apply_coe _ u

/-- The tensor product `f ⊗ g` sends `x ⊗ₜ y` to `f x ⊗ₜ g y`. -/
theorem mapLCompletion_tmul (f : E →L[𝕜] E') (g : F →L[𝕜] F') (x : E) (y : F) :
    mapLCompletion f g (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = (f x ⊗ₜ[𝕜] g y : E' ⊗[𝕜] F') := by
  simp

/-- The tensor product `f ⊗ g` is the only bounded operator sending `x ⊗ₜ y` to `f x ⊗ₜ g y`. -/
theorem eq_mapLCompletion_iff {f : E →L[𝕜] E'} {g : F →L[𝕜] F'}
    {T : Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E' ⊗[𝕜] F')} :
    T = mapLCompletion f g ↔
      ∀ x y, T (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = (f x ⊗ₜ[𝕜] g y : E' ⊗[𝕜] F') :=
  ⟨fun h x y ↦ h ▸ mapLCompletion_tmul f g x y,
    fun h ↦ completion_ext fun x y ↦ by rw [h, mapLCompletion_tmul]⟩

@[simp]
theorem mapLCompletion_add_left (f₁ f₂ : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapLCompletion (f₁ + f₂) g = mapLCompletion f₁ g + mapLCompletion f₂ g :=
  completion_ext fun _ _ ↦ by simp [add_tmul, Completion.coe_add]

@[simp]
theorem mapLCompletion_add_right (f : E →L[𝕜] E') (g₁ g₂ : F →L[𝕜] F') :
    mapLCompletion f (g₁ + g₂) = mapLCompletion f g₁ + mapLCompletion f g₂ :=
  completion_ext fun _ _ ↦ by simp [tmul_add, Completion.coe_add]

@[simp]
theorem mapLCompletion_smul_left (c : 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapLCompletion (c • f) g = c • mapLCompletion f g :=
  completion_ext fun _ _ ↦ by simp [← smul_tmul', Completion.coe_smul]

@[simp]
theorem mapLCompletion_smul_right (c : 𝕜) (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapLCompletion f (c • g) = c • mapLCompletion f g :=
  completion_ext fun _ _ ↦ by simp [tmul_smul, Completion.coe_smul]

@[simp]
theorem mapLCompletion_neg_left (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapLCompletion (-f) g = -mapLCompletion f g :=
  completion_ext fun _ _ ↦ by simp [neg_tmul, Completion.coe_neg]

@[simp]
theorem mapLCompletion_neg_right (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapLCompletion f (-g) = -mapLCompletion f g :=
  completion_ext fun _ _ ↦ by simp [tmul_neg, Completion.coe_neg]

@[simp]
theorem mapLCompletion_sub_left (f₁ f₂ : E →L[𝕜] E') (g : F →L[𝕜] F') :
    mapLCompletion (f₁ - f₂) g = mapLCompletion f₁ g - mapLCompletion f₂ g :=
  completion_ext fun _ _ ↦ by simp [sub_tmul, Completion.coe_sub]

@[simp]
theorem mapLCompletion_sub_right (f : E →L[𝕜] E') (g₁ g₂ : F →L[𝕜] F') :
    mapLCompletion f (g₁ - g₂) = mapLCompletion f g₁ - mapLCompletion f g₂ :=
  completion_ext fun _ _ ↦ by simp [tmul_sub, Completion.coe_sub]

@[simp]
theorem mapLCompletion_zero_left (g : F →L[𝕜] F') :
    mapLCompletion (0 : E →L[𝕜] E') g = 0 :=
  completion_ext fun _ _ ↦ by simp

@[simp]
theorem mapLCompletion_zero_right (f : E →L[𝕜] E') :
    mapLCompletion f (0 : F →L[𝕜] F') = 0 :=
  completion_ext fun _ _ ↦ by simp

/-- The tensor product `f ⊗ g` has norm at most `‖f‖ * ‖g‖`. -/
theorem norm_mapLCompletion_le (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    ‖mapLCompletion f g‖ ≤ ‖f‖ * ‖g‖ :=
  (ContinuousLinearMap.norm_completion _).trans_le (norm_mapL_le f g)

/-- The tensor product `f ⊗ g` has norm `‖f‖ * ‖g‖`. -/
@[simp]
theorem norm_mapLCompletion (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    ‖mapLCompletion f g‖ = ‖f‖ * ‖g‖ :=
  (ContinuousLinearMap.norm_completion _).trans (norm_mapL f g)

/-- The tensor product of the identities is the identity: `1 ⊗ 1 = 1`. -/
@[simp]
theorem mapLCompletion_id :
    mapLCompletion (.id 𝕜 E) (.id 𝕜 F) = .id 𝕜 (Completion (E ⊗[𝕜] F)) :=
  completion_ext fun _ _ ↦ by simp

/-- The tensor product of operators respects composition:
`(f₂ ∘ f₁) ⊗ (g₂ ∘ g₁) = (f₂ ⊗ g₂) ∘ (f₁ ⊗ g₁)`. -/
theorem mapLCompletion_comp (f₂ : E' →L[𝕜] E'') (f₁ : E →L[𝕜] E') (g₂ : F' →L[𝕜] F'')
    (g₁ : F →L[𝕜] F') :
    mapLCompletion (f₂ ∘L f₁) (g₂ ∘L g₁) = mapLCompletion f₂ g₂ ∘L mapLCompletion f₁ g₁ :=
  completion_ext fun _ _ ↦ by simp

theorem mapLCompletion_mul (f₁ f₂ : E →L[𝕜] E) (g₁ g₂ : F →L[𝕜] F) :
    mapLCompletion (f₁ * f₂) (g₁ * g₂) = mapLCompletion f₁ g₁ * mapLCompletion f₂ g₂ :=
  mapLCompletion_comp f₁ f₂ g₁ g₂

/-- The tensor product of two involutions is an involution: if `f * f = 1` and `g * g = 1`, then
`(f ⊗ g) * (f ⊗ g) = 1`. -/
theorem mapLCompletion_mul_self_eq_one {f : E →L[𝕜] E} {g : F →L[𝕜] F} (hf : f * f = 1)
    (hg : g * g = 1) : mapLCompletion f g * mapLCompletion f g = 1 := by
  rw [← mapLCompletion_mul, hf, hg]
  exact mapLCompletion_id

/-- The tensor product `f† ⊗ g†` is the adjoint of `f ⊗ g`. -/
@[simp]
theorem adjoint_mapLCompletion [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F]
    [CompleteSpace F'] (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    (mapLCompletion f g).adjoint = mapLCompletion f.adjoint g.adjoint :=
  ContinuousLinearMap.adjoint_completion <| inner_mapL_left
    (fun x y ↦ (f.adjoint_inner_right x y).symm) fun x y ↦ (g.adjoint_inner_right x y).symm

@[simp]
theorem star_mapLCompletion [CompleteSpace E] [CompleteSpace F]
    (f : E →L[𝕜] E) (g : F →L[𝕜] F) :
    star (mapLCompletion f g) = mapLCompletion (star f) (star g) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_mapLCompletion]

/-- The extension of the flip `E ⊗ F ≃ F ⊗ E` to the completions exchanges the factors of a
tensor product of operators: `(g ⊗ f) ∘ flip = flip ∘ (f ⊗ g)`. -/
theorem mapLCompletion_commIsometry_completion (f : E →L[𝕜] E')
    (g : F →L[𝕜] F') (u : Completion (E ⊗[𝕜] F)) :
    mapLCompletion g f ((commIsometry 𝕜 E F).completion u) =
      (commIsometry 𝕜 E' F').completion (mapLCompletion f g u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u =>
    simp only [LinearIsometryEquiv.completion_apply_coe, mapLCompletion_coe]
    exact congr(($(mapL_comp_commIsometry g f) u : Completion (F' ⊗[𝕜] E')))

end mapL

section mapIncl

/-- The tensor product `f ⊗ g` acts by `α * β` on the tensors of a subspace `p` on which `f` acts
by `α` and a subspace `q` on which `g` acts by `β`. -/
theorem mapLCompletion_coe_mapIncl {f : E →L[𝕜] E} {g : F →L[𝕜] F} {p : Submodule 𝕜 E}
    {q : Submodule 𝕜 F} {α β : 𝕜} (hp : ∀ x ∈ p, f x = α • x) (hq : ∀ y ∈ q, g y = β • y)
    (s : p ⊗[𝕜] q) :
    mapLCompletion f g (mapIncl p q s : Completion (E ⊗[𝕜] F)) =
      (α * β) • (mapIncl p q s : Completion (E ⊗[𝕜] F)) := by
  induction s using TensorProduct.inductionOn with
  | tmul x y => simp [hp x x.property, hq y y.property, ← smul_tmul', smul_smul, mul_comm]
  | add s t hs ht => simp only [_root_.map_add, Completion.coe_add, hs, ht, smul_add]

/-- The inclusion `(p₁ ⊗ q₁) × (p₂ ⊗ q₂) → E ⊗̂ F`, `(s, t) ↦ s + t`, of the tensor products of two
pairs of subspaces (`TensorProduct.coprodMapIncl_apply`). -/
def coprodMapIncl (p₁ p₂ : Submodule 𝕜 E) (q₁ q₂ : Submodule 𝕜 F) :
    (p₁ ⊗[𝕜] q₁) × (p₂ ⊗[𝕜] q₂) →ₗ[𝕜] Completion (E ⊗[𝕜] F) :=
  LinearMap.coprod (Completion.toComplₗᵢ.comp (mapInclIsometry p₁ q₁)).toLinearMap
    (Completion.toComplₗᵢ.comp (mapInclIsometry p₂ q₂)).toLinearMap

/-- `TensorProduct.coprodMapIncl` sends `(s, t)` to the sum of the inclusions of `s` and `t`. -/
@[simp]
theorem coprodMapIncl_apply {p₁ p₂ : Submodule 𝕜 E} {q₁ q₂ : Submodule 𝕜 F}
    (st : (p₁ ⊗[𝕜] q₁) × (p₂ ⊗[𝕜] q₂)) :
    coprodMapIncl p₁ p₂ q₁ q₂ st =
      (mapIncl p₁ q₁ st.1 : Completion (E ⊗[𝕜] F)) +
        (mapIncl p₂ q₂ st.2 : Completion (E ⊗[𝕜] F)) := by
  simp [coprodMapIncl]

/-- The inclusion of `(p₁ ⊗ q₁) × (p₂ ⊗ q₂)` into `E ⊗̂ F` is injective when `p₁` and `p₂` lie in
eigenspaces of an operator `f` for distinct eigenvalues: `f ⊗ 1` separates the two summands. -/
theorem coprodMapIncl_injective (f : E →L[𝕜] E) {p₁ p₂ : Submodule 𝕜 E}
    {q₁ q₂ : Submodule 𝕜 F} {α β : 𝕜} (hαβ : α ≠ β)
    (hp₁ : p₁ ≤ Module.End.eigenspace (f : Module.End 𝕜 E) α)
    (hp₂ : p₂ ≤ Module.End.eigenspace (f : Module.End 𝕜 E) β) :
    Function.Injective (coprodMapIncl p₁ p₂ q₁ q₂) := by
  -- `f ⊗ 1` acts by `α` on the range of the first summand and by `β` on that of the second.
  have hrange {p : Submodule 𝕜 E} {q : Submodule 𝕜 F} {γ : 𝕜}
      (hp : p ≤ Module.End.eigenspace (f : Module.End 𝕜 E) γ) :
      LinearMap.range (Completion.toComplₗᵢ.comp (mapInclIsometry p q)).toLinearMap ≤
        Module.End.eigenspace
          (mapLCompletion f (ContinuousLinearMap.id 𝕜 F) : Module.End 𝕜 _) γ := by
    rintro _ ⟨s, rfl⟩
    simpa [Module.End.mem_eigenspace_iff] using
      mapLCompletion_coe_mapIncl (g := ContinuousLinearMap.id 𝕜 F)
        (fun x hx ↦ Module.End.mem_eigenspace_iff.1 (hp hx)) (β := 1) (fun y _ ↦ by simp) s
  rw [← LinearMap.ker_eq_bot, coprodMapIncl, LinearMap.ker_coprod_of_disjoint_range _ _
    (((Module.End.eigenspaces_iSupIndep _).pairwiseDisjoint hαβ).mono (hrange hp₁) (hrange hp₂))]
  simp only [Submodule.prod_eq_bot_iff, LinearMap.ker_eq_bot, LinearIsometry.coe_toLinearMap]
  exact ⟨(Completion.toComplₗᵢ.comp (mapInclIsometry p₁ q₁)).isometry.injective,
    (Completion.toComplₗᵢ.comp (mapInclIsometry p₂ q₂)).isometry.injective⟩

end mapIncl

end TensorProduct

namespace ContinuousLinearMap

section rTensor

variable (F) in
/-- The amplification `f ⊗ 1 : E ⊗̂ F →L[𝕜] E' ⊗̂ F` of a bounded operator `f : E →L[𝕜] E'` to the
completed tensor products with `F`: the extension of `ContinuousLinearMap.rTensor` to the
completions, sending `x ⊗ₜ y` to `f x ⊗ₜ y`. -/
def rTensorCompletion (f : E →L[𝕜] E') :
    Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E' ⊗[𝕜] F) :=
  (f.rTensor F).completion

/-- On the algebraic tensor product, the amplification is `ContinuousLinearMap.rTensor`. -/
@[simp]
theorem rTensorCompletion_coe (f : E →L[𝕜] E') (u : E ⊗[𝕜] F) :
    f.rTensorCompletion F u = (f.rTensor F u : Completion (E' ⊗[𝕜] F)) :=
  completion_apply_coe _ u

/-- The amplification `f ⊗ 1` sends `x ⊗ₜ y` to `f x ⊗ₜ y`. -/
theorem rTensorCompletion_tmul (f : E →L[𝕜] E') (x : E) (y : F) :
    f.rTensorCompletion F (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = (f x ⊗ₜ[𝕜] y : E' ⊗[𝕜] F) := by
  simp

variable (F) in
/-- The amplification `f ⊗ 1` is the tensor product of `f` with the identity. -/
theorem rTensorCompletion_eq_mapLCompletion (f : E →L[𝕜] E') :
    f.rTensorCompletion F = mapLCompletion f (.id 𝕜 F) :=
  congrArg completion (f.rTensor_eq_mapL F)

/-- The amplification `f ⊗ 1` is the only bounded operator sending `x ⊗ₜ y` to `f x ⊗ₜ y`. -/
theorem eq_rTensorCompletion_iff {f : E →L[𝕜] E'}
    {T : Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E' ⊗[𝕜] F)} :
    T = f.rTensorCompletion F ↔
      ∀ x y, T (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = (f x ⊗ₜ[𝕜] y : E' ⊗[𝕜] F) :=
  ⟨fun h x y ↦ h ▸ f.rTensorCompletion_tmul x y,
    fun h ↦ completion_ext fun x y ↦ by rw [h, rTensorCompletion_tmul]⟩

/-- The amplification `f ⊗ 1` has norm at most `‖f‖`. -/
theorem norm_rTensorCompletion_le (f : E →L[𝕜] E') : ‖f.rTensorCompletion F‖ ≤ ‖f‖ :=
  (norm_completion _).trans_le (norm_rTensor_le _ _)

/-- The amplification `f ⊗ 1` satisfies `‖(f ⊗ 1) w‖ ≤ ‖f‖ ‖w‖`. -/
theorem norm_rTensorCompletion_apply_le (f : E →L[𝕜] E') (w : Completion (E ⊗[𝕜] F)) :
    ‖f.rTensorCompletion F w‖ ≤ ‖f‖ * ‖w‖ :=
  (f.rTensorCompletion F).le_of_opNorm_le (norm_rTensorCompletion_le f) w

/-- The amplification `f ⊗ 1` to a nonzero space `F` has the same norm as `f`. -/
@[simp]
theorem norm_rTensorCompletion [Nontrivial F] (f : E →L[𝕜] E') :
    ‖f.rTensorCompletion F‖ = ‖f‖ :=
  (norm_completion _).trans (norm_rTensor _)

@[simp]
theorem rTensorCompletion_id :
    (ContinuousLinearMap.id 𝕜 E).rTensorCompletion F =
      ContinuousLinearMap.id 𝕜 (Completion (E ⊗[𝕜] F)) :=
  completion_ext fun _ _ ↦ by simp

@[simp]
theorem rTensorCompletion_one :
    (1 : E →L[𝕜] E).rTensorCompletion F = 1 :=
  rTensorCompletion_id

/-- Amplification respects composition: `(f₂ ∘ f₁) ⊗ 1 = (f₂ ⊗ 1) ∘ (f₁ ⊗ 1)`. -/
theorem rTensorCompletion_comp (f₂ : E' →L[𝕜] E'') (f₁ : E →L[𝕜] E') :
    (f₂ ∘L f₁).rTensorCompletion F = f₂.rTensorCompletion F ∘L f₁.rTensorCompletion F :=
  completion_ext fun _ _ ↦ by simp

theorem rTensorCompletion_mul (f₁ f₂ : E →L[𝕜] E) :
    (f₁ * f₂).rTensorCompletion F = f₁.rTensorCompletion F * f₂.rTensorCompletion F :=
  rTensorCompletion_comp f₁ f₂

@[simp]
theorem rTensorCompletion_add (f₁ f₂ : E →L[𝕜] E') :
    (f₁ + f₂).rTensorCompletion F = f₁.rTensorCompletion F + f₂.rTensorCompletion F :=
  completion_ext fun _ _ ↦ by simp [Completion.coe_add]

@[simp]
theorem rTensorCompletion_smul (c : 𝕜) (f : E →L[𝕜] E') :
    (c • f).rTensorCompletion F = c • f.rTensorCompletion F :=
  completion_ext fun _ _ ↦ by simp [Completion.coe_smul]

@[simp]
theorem rTensorCompletion_neg (f : E →L[𝕜] E') :
    (-f).rTensorCompletion F = -f.rTensorCompletion F :=
  completion_ext fun _ _ ↦ by simp [Completion.coe_neg]

@[simp]
theorem rTensorCompletion_sub (f₁ f₂ : E →L[𝕜] E') :
    (f₁ - f₂).rTensorCompletion F = f₁.rTensorCompletion F - f₂.rTensorCompletion F :=
  completion_ext fun _ _ ↦ by simp [Completion.coe_sub]

@[simp]
theorem rTensorCompletion_zero : (0 : E →L[𝕜] E').rTensorCompletion F = 0 :=
  completion_ext fun _ _ ↦ by simp

/-- The amplifications of the orthogonal projections onto a subspace and onto its orthogonal
complement add up to the identity: `Π ⊗ 1 + Πᗮ ⊗ 1 = 1`. -/
theorem rTensorCompletion_starProjection_add_rTensorCompletion_starProjection_orthogonal
    (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    K.starProjection.rTensorCompletion F + Kᗮ.starProjection.rTensorCompletion F =
      ContinuousLinearMap.id 𝕜 (Completion (E ⊗[𝕜] F)) := by
  rw [← rTensorCompletion_add, ← K.id_eq_sum_starProjection_self_orthogonalComplement,
    rTensorCompletion_id]

/-- Every amplification to the zero space is zero. -/
theorem rTensorCompletion_of_subsingleton [Subsingleton F] (f : E →L[𝕜] E') :
    f.rTensorCompletion F = 0 :=
  completion_ext fun x y ↦ by simp [Subsingleton.elim y 0]

variable (F) in
/-- The amplification `f† ⊗ 1` is the adjoint of `f ⊗ 1`. -/
@[simp]
theorem adjoint_rTensorCompletion [CompleteSpace E] [CompleteSpace E'] (f : E →L[𝕜] E') :
    adjoint (f.rTensorCompletion F) = (adjoint f).rTensorCompletion F := by
  rw [rTensorCompletion_eq_mapLCompletion, rTensorCompletion_eq_mapLCompletion]
  exact adjoint_completion <|
    inner_mapL_left (fun x y ↦ (f.adjoint_inner_right x y).symm) fun _ _ ↦ rfl

/-- The amplification `f ⊗ 1` of an isometry `f`, that is `f† f = 1`, preserves norms. -/
theorem norm_rTensorCompletion_apply_of_adjoint_comp_self [CompleteSpace E] [CompleteSpace E']
    {f : E →L[𝕜] E'} (hf : adjoint f ∘L f = 1) (u : Completion (E ⊗[𝕜] F)) :
    ‖f.rTensorCompletion F u‖ = ‖u‖ :=
  (norm_map_iff_adjoint_comp_self _).2 (by simp [← rTensorCompletion_comp, hf]) u

end rTensor

section lTensor

variable (E) in
/-- The amplification `1 ⊗ g : E ⊗̂ F →L[𝕜] E ⊗̂ F'` of a bounded operator `g : F →L[𝕜] F'` to the
completed tensor products with `E`: the extension of `ContinuousLinearMap.lTensor` to the
completions, sending `x ⊗ₜ y` to `x ⊗ₜ g y`. -/
def lTensorCompletion (g : F →L[𝕜] F') :
    Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F') :=
  (g.lTensor E).completion

/-- On the algebraic tensor product, the amplification is `ContinuousLinearMap.lTensor`. -/
@[simp]
theorem lTensorCompletion_coe (g : F →L[𝕜] F') (u : E ⊗[𝕜] F) :
    g.lTensorCompletion E u = (g.lTensor E u : Completion (E ⊗[𝕜] F')) :=
  completion_apply_coe _ u

/-- The amplification `1 ⊗ g` sends `x ⊗ₜ y` to `x ⊗ₜ g y`. -/
theorem lTensorCompletion_tmul (g : F →L[𝕜] F') (x : E) (y : F) :
    g.lTensorCompletion E (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = (x ⊗ₜ[𝕜] g y : E ⊗[𝕜] F') := by
  simp

variable (E) in
/-- The amplification `1 ⊗ g` is the tensor product of the identity with `g`. -/
theorem lTensorCompletion_eq_mapLCompletion (g : F →L[𝕜] F') :
    g.lTensorCompletion E = mapLCompletion (.id 𝕜 E) g :=
  congrArg completion (g.lTensor_eq_mapL E)

/-- The amplification `1 ⊗ g` is the only bounded operator sending `x ⊗ₜ y` to `x ⊗ₜ g y`. -/
theorem eq_lTensorCompletion_iff {g : F →L[𝕜] F'}
    {T : Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F')} :
    T = g.lTensorCompletion E ↔
      ∀ x y, T (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = (x ⊗ₜ[𝕜] g y : E ⊗[𝕜] F') :=
  ⟨fun h x y ↦ h ▸ g.lTensorCompletion_tmul x y,
    fun h ↦ completion_ext fun x y ↦ by rw [h, lTensorCompletion_tmul]⟩

/-- The amplification `1 ⊗ g` has norm at most `‖g‖`. -/
theorem norm_lTensorCompletion_le (g : F →L[𝕜] F') : ‖g.lTensorCompletion E‖ ≤ ‖g‖ :=
  (norm_completion _).trans_le (norm_lTensor_le _ _)

/-- The amplification `1 ⊗ g` satisfies `‖(1 ⊗ g) w‖ ≤ ‖g‖ ‖w‖`. -/
theorem norm_lTensorCompletion_apply_le (g : F →L[𝕜] F') (w : Completion (E ⊗[𝕜] F)) :
    ‖g.lTensorCompletion E w‖ ≤ ‖g‖ * ‖w‖ :=
  (g.lTensorCompletion E).le_of_opNorm_le (norm_lTensorCompletion_le g) w

/-- The amplification `1 ⊗ g` from a nonzero space `E` has the same norm as `g`. -/
@[simp]
theorem norm_lTensorCompletion [Nontrivial E] (g : F →L[𝕜] F') :
    ‖g.lTensorCompletion E‖ = ‖g‖ :=
  (norm_completion _).trans (norm_lTensor _)

@[simp]
theorem lTensorCompletion_id :
    (ContinuousLinearMap.id 𝕜 F).lTensorCompletion E =
      ContinuousLinearMap.id 𝕜 (Completion (E ⊗[𝕜] F)) :=
  completion_ext fun _ _ ↦ by simp

@[simp]
theorem lTensorCompletion_one :
    (1 : F →L[𝕜] F).lTensorCompletion E = 1 :=
  lTensorCompletion_id

/-- Amplification respects composition: `1 ⊗ (g₂ ∘ g₁) = (1 ⊗ g₂) ∘ (1 ⊗ g₁)`. -/
theorem lTensorCompletion_comp (g₂ : F' →L[𝕜] F'') (g₁ : F →L[𝕜] F') :
    (g₂ ∘L g₁).lTensorCompletion E = g₂.lTensorCompletion E ∘L g₁.lTensorCompletion E :=
  completion_ext fun _ _ ↦ by simp

theorem lTensorCompletion_mul (g₁ g₂ : F →L[𝕜] F) :
    (g₁ * g₂).lTensorCompletion E = g₁.lTensorCompletion E * g₂.lTensorCompletion E :=
  lTensorCompletion_comp g₁ g₂

@[simp]
theorem lTensorCompletion_add (g₁ g₂ : F →L[𝕜] F') :
    (g₁ + g₂).lTensorCompletion E = g₁.lTensorCompletion E + g₂.lTensorCompletion E :=
  completion_ext fun _ _ ↦ by simp [Completion.coe_add]

@[simp]
theorem lTensorCompletion_smul (c : 𝕜) (g : F →L[𝕜] F') :
    (c • g).lTensorCompletion E = c • g.lTensorCompletion E :=
  completion_ext fun _ _ ↦ by simp [Completion.coe_smul]

@[simp]
theorem lTensorCompletion_neg (g : F →L[𝕜] F') :
    (-g).lTensorCompletion E = -g.lTensorCompletion E :=
  completion_ext fun _ _ ↦ by simp [Completion.coe_neg]

@[simp]
theorem lTensorCompletion_sub (g₁ g₂ : F →L[𝕜] F') :
    (g₁ - g₂).lTensorCompletion E = g₁.lTensorCompletion E - g₂.lTensorCompletion E :=
  completion_ext fun _ _ ↦ by simp [Completion.coe_sub]

@[simp]
theorem lTensorCompletion_zero : (0 : F →L[𝕜] F').lTensorCompletion E = 0 :=
  completion_ext fun _ _ ↦ by simp

/-- The amplifications of the orthogonal projections onto a subspace and onto its orthogonal
complement add up to the identity: `1 ⊗ Π + 1 ⊗ Πᗮ = 1`. -/
theorem lTensorCompletion_starProjection_add_lTensorCompletion_starProjection_orthogonal
    (K : Submodule 𝕜 F) [K.HasOrthogonalProjection] :
    K.starProjection.lTensorCompletion E + Kᗮ.starProjection.lTensorCompletion E =
      ContinuousLinearMap.id 𝕜 (Completion (E ⊗[𝕜] F)) := by
  rw [← lTensorCompletion_add, ← K.id_eq_sum_starProjection_self_orthogonalComplement,
    lTensorCompletion_id]

/-- Every amplification from the zero space is zero. -/
theorem lTensorCompletion_of_subsingleton [Subsingleton E] (g : F →L[𝕜] F') :
    g.lTensorCompletion E = 0 :=
  completion_ext fun x y ↦ by simp [Subsingleton.elim x 0]

variable (E) in
/-- The amplification `1 ⊗ g†` is the adjoint of `1 ⊗ g`. -/
@[simp]
theorem adjoint_lTensorCompletion [CompleteSpace F] [CompleteSpace F'] (g : F →L[𝕜] F') :
    adjoint (g.lTensorCompletion E) = (adjoint g).lTensorCompletion E := by
  rw [lTensorCompletion_eq_mapLCompletion, lTensorCompletion_eq_mapLCompletion]
  exact adjoint_completion <|
    inner_mapL_left (fun _ _ ↦ rfl) fun x y ↦ (g.adjoint_inner_right x y).symm

/-- The amplification `1 ⊗ g` of an isometry `g`, that is `g† g = 1`, preserves norms. -/
theorem norm_lTensorCompletion_apply_of_adjoint_comp_self [CompleteSpace F] [CompleteSpace F']
    {g : F →L[𝕜] F'} (hg : adjoint g ∘L g = 1) (u : Completion (E ⊗[𝕜] F)) :
    ‖g.lTensorCompletion E u‖ = ‖u‖ :=
  (norm_map_iff_adjoint_comp_self _).2 (by simp [← lTensorCompletion_comp, hg]) u

end lTensor

/-- Amplifications on the two factors commute, with product the tensor product of the operators:
`(f ⊗ 1) ∘ (1 ⊗ g) = f ⊗ g`. -/
theorem rTensorCompletion_comp_lTensorCompletion (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    f.rTensorCompletion F' ∘L g.lTensorCompletion E = mapLCompletion f g :=
  completion_ext fun _ _ ↦ by simp

/-- Amplifications on the two factors commute, with product the tensor product of the operators:
`(1 ⊗ g) ∘ (f ⊗ 1) = f ⊗ g`. -/
theorem lTensorCompletion_comp_rTensorCompletion (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    g.lTensorCompletion E' ∘L f.rTensorCompletion F = mapLCompletion f g :=
  completion_ext fun _ _ ↦ by simp

/-- The amplifications `f ⊗ 1` and `1 ⊗ g` of endomorphisms commute. -/
theorem commute_rTensorCompletion_lTensorCompletion (f : E →L[𝕜] E) (g : F →L[𝕜] F) :
    Commute (f.rTensorCompletion F) (g.lTensorCompletion E) :=
  (rTensorCompletion_comp_lTensorCompletion f g).trans
    (lTensorCompletion_comp_rTensorCompletion f g).symm

/-- The extension of the flip `E ⊗ F ≃ F ⊗ E` to the completions exchanges the two
amplifications: `(1 ⊗ f) ∘ flip = flip ∘ (f ⊗ 1)`. -/
theorem lTensorCompletion_commIsometry_completion (f : E →L[𝕜] E') (u : Completion (E ⊗[𝕜] F)) :
    f.lTensorCompletion F ((commIsometry 𝕜 E F).completion u) =
      (commIsometry 𝕜 E' F).completion (f.rTensorCompletion F u) := by
  rw [lTensorCompletion_eq_mapLCompletion, rTensorCompletion_eq_mapLCompletion]
  exact mapLCompletion_commIsometry_completion f (.id 𝕜 F) u

/-- The extension of the flip `E ⊗ F ≃ F ⊗ E` to the completions exchanges the two
amplifications: `(g ⊗ 1) ∘ flip = flip ∘ (1 ⊗ g)`. -/
theorem rTensorCompletion_commIsometry_completion (g : F →L[𝕜] F') (u : Completion (E ⊗[𝕜] F)) :
    g.rTensorCompletion E ((commIsometry 𝕜 E F).completion u) =
      (commIsometry 𝕜 E F').completion (g.lTensorCompletion E u) := by
  rw [rTensorCompletion_eq_mapLCompletion, lTensorCompletion_eq_mapLCompletion]
  exact mapLCompletion_commIsometry_completion (.id 𝕜 E) g u

section StarAlgHom

variable (𝕜 E F)

/-- The amplification `f ↦ f ⊗ 1` from the bounded operators on a Hilbert space `E` to the bounded
operators on the completed tensor product `E ⊗̂ F`, as a unital star algebra homomorphism. -/
def rTensorCompletionStarAlgHom [CompleteSpace E] :
    (E →L[𝕜] E) →⋆ₐ[𝕜] (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)) where
  toFun f := f.rTensorCompletion F
  map_one' := rTensorCompletion_one
  map_mul' := rTensorCompletion_mul
  map_zero' := rTensorCompletion_zero
  map_add' := rTensorCompletion_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, rTensorCompletion_smul,
      rTensorCompletion_one]
  map_star' f := by
    rw [star_eq_adjoint, star_eq_adjoint, adjoint_rTensorCompletion]

/-- The amplification `g ↦ 1 ⊗ g` from the bounded operators on a Hilbert space `F` to the bounded
operators on the completed tensor product `E ⊗̂ F`, as a unital star algebra homomorphism. -/
def lTensorCompletionStarAlgHom [CompleteSpace F] :
    (F →L[𝕜] F) →⋆ₐ[𝕜] (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)) where
  toFun g := g.lTensorCompletion E
  map_one' := lTensorCompletion_one
  map_mul' := lTensorCompletion_mul
  map_zero' := lTensorCompletion_zero
  map_add' := lTensorCompletion_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, lTensorCompletion_smul,
      lTensorCompletion_one]
  map_star' g := by
    rw [star_eq_adjoint, star_eq_adjoint, adjoint_lTensorCompletion]

variable {𝕜 E F}

@[simp]
theorem rTensorCompletionStarAlgHom_apply [CompleteSpace E] (f : E →L[𝕜] E) :
    rTensorCompletionStarAlgHom 𝕜 E F f = f.rTensorCompletion F :=
  (rfl)

@[simp]
theorem lTensorCompletionStarAlgHom_apply [CompleteSpace F] (g : F →L[𝕜] F) :
    lTensorCompletionStarAlgHom 𝕜 E F g = g.lTensorCompletion E :=
  (rfl)

/-- The amplification `f ↦ f ⊗ 1` to a nonzero space `F` is injective. -/
theorem rTensorCompletionStarAlgHom_injective [CompleteSpace E] [Nontrivial F] :
    Function.Injective (rTensorCompletionStarAlgHom 𝕜 E F) :=
  (injective_iff_map_eq_zero _).2 fun f hf ↦ by
    rw [← norm_eq_zero, ← norm_rTensorCompletion (F := F), ← rTensorCompletionStarAlgHom_apply, hf,
      norm_zero]

/-- The amplification `g ↦ 1 ⊗ g` from a nonzero space `E` is injective. -/
theorem lTensorCompletionStarAlgHom_injective [CompleteSpace F] [Nontrivial E] :
    Function.Injective (lTensorCompletionStarAlgHom 𝕜 E F) :=
  (injective_iff_map_eq_zero _).2 fun g hg ↦ by
    rw [← norm_eq_zero, ← norm_lTensorCompletion (E := E), ← lTensorCompletionStarAlgHom_apply, hg,
      norm_zero]

end StarAlgHom

@[simp]
theorem rTensorCompletion_pow (f : E →L[𝕜] E) (n : ℕ) :
    (f ^ n).rTensorCompletion F = f.rTensorCompletion F ^ n := by
  induction n <;> simp [pow_succ, rTensorCompletion_mul, *]

@[simp]
theorem lTensorCompletion_pow (g : F →L[𝕜] F) (n : ℕ) :
    (g ^ n).lTensorCompletion E = g.lTensorCompletion E ^ n := by
  induction n <;> simp [pow_succ, lTensorCompletion_mul, *]

variable (𝕜 E E' F) in
/-- `f ↦ f.rTensorCompletion F` bundled as a linear isometry when `F` is nontrivial. -/
def rTensorCompletionₗᵢ [Nontrivial F] :
    (E →L[𝕜] E') →ₗᵢ[𝕜] (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E' ⊗[𝕜] F)) where
  toLinearMap := ⟨⟨rTensorCompletion F, rTensorCompletion_add⟩, rTensorCompletion_smul⟩
  norm_map' := norm_rTensorCompletion

@[simp]
theorem rTensorCompletionₗᵢ_apply [Nontrivial F] (f : E →L[𝕜] E') :
    rTensorCompletionₗᵢ 𝕜 E E' F f = f.rTensorCompletion F := (rfl)

variable (𝕜 E F F') in
/-- `g ↦ g.lTensorCompletion E` bundled as a linear isometry when `E` is nontrivial. -/
def lTensorCompletionₗᵢ [Nontrivial E] :
    (F →L[𝕜] F') →ₗᵢ[𝕜] (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F')) where
  toLinearMap := ⟨⟨lTensorCompletion E, lTensorCompletion_add⟩, lTensorCompletion_smul⟩
  norm_map' := norm_lTensorCompletion

@[simp]
theorem lTensorCompletionₗᵢ_apply [Nontrivial E] (g : F →L[𝕜] F') :
    lTensorCompletionₗᵢ 𝕜 E F F' g = g.lTensorCompletion E := (rfl)

@[simp]
theorem rTensorCompletion_inj [Nontrivial F] {f₁ f₂ : E →L[𝕜] E'} :
    f₁.rTensorCompletion F = f₂.rTensorCompletion F ↔ f₁ = f₂ :=
  (rTensorCompletionₗᵢ 𝕜 E E' F).injective.eq_iff

@[simp]
theorem lTensorCompletion_inj [Nontrivial E] {g₁ g₂ : F →L[𝕜] F'} :
    g₁.lTensorCompletion E = g₂.lTensorCompletion E ↔ g₁ = g₂ :=
  (lTensorCompletionₗᵢ 𝕜 E F F').injective.eq_iff

@[simp]
theorem star_rTensorCompletion [CompleteSpace E] (f : E →L[𝕜] E) :
    star (f.rTensorCompletion F) = (star f).rTensorCompletion F := by
  simp only [star_eq_adjoint, adjoint_rTensorCompletion]

@[simp]
theorem star_lTensorCompletion [CompleteSpace F] (g : F →L[𝕜] F) :
    star (g.lTensorCompletion E) = (star g).lTensorCompletion E := by
  simp only [star_eq_adjoint, adjoint_lTensorCompletion]

end ContinuousLinearMap

/-! ### Amplifications of representations -/

namespace NonUnitalStarAlgHom

variable {A B : Type*} [NonUnitalRing A] [StarRing A] [Module 𝕜 A] [NonUnitalRing B] [StarRing B]
  [Module 𝕜 B] [CompleteSpace E] [CompleteSpace F]

variable (F) in
/-- The **left amplification** `a ↦ π a ⊗ 1` of a representation `π : A → B(E)` to the completed
tensor product `E ⊗̂ F`. -/
def rTensorCompletion (π : A →⋆ₙₐ[𝕜] (E →L[𝕜] E)) :
    A →⋆ₙₐ[𝕜] (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)) :=
  (ContinuousLinearMap.rTensorCompletionStarAlgHom 𝕜 E F).toNonUnitalStarAlgHom.comp π

variable (E) in
/-- The **right amplification** `b ↦ 1 ⊗ ρ b` of a representation `ρ : B → B(F)` to the completed
tensor product `E ⊗̂ F`. -/
def lTensorCompletion (ρ : B →⋆ₙₐ[𝕜] (F →L[𝕜] F)) :
    B →⋆ₙₐ[𝕜] (Completion (E ⊗[𝕜] F) →L[𝕜] Completion (E ⊗[𝕜] F)) :=
  (ContinuousLinearMap.lTensorCompletionStarAlgHom 𝕜 E F).toNonUnitalStarAlgHom.comp ρ

omit [CompleteSpace F] in
/-- The left amplification of `π` sends `a` to `π a ⊗ 1`. -/
@[simp]
theorem rTensorCompletion_apply (π : A →⋆ₙₐ[𝕜] (E →L[𝕜] E)) (a : A) :
    π.rTensorCompletion F a = (π a).rTensorCompletion F :=
  ContinuousLinearMap.rTensorCompletionStarAlgHom_apply (π a)

omit [CompleteSpace E] in
/-- The right amplification of `ρ` sends `b` to `1 ⊗ ρ b`. -/
@[simp]
theorem lTensorCompletion_apply (ρ : B →⋆ₙₐ[𝕜] (F →L[𝕜] F)) (b : B) :
    ρ.lTensorCompletion E b = (ρ b).lTensorCompletion E :=
  ContinuousLinearMap.lTensorCompletionStarAlgHom_apply (ρ b)

/-- The amplifications `π a ⊗ 1` and `1 ⊗ ρ b` commute. -/
theorem commute_rTensorCompletion_lTensorCompletion (π : A →⋆ₙₐ[𝕜] (E →L[𝕜] E))
    (ρ : B →⋆ₙₐ[𝕜] (F →L[𝕜] F)) (a : A) (b : B) :
    Commute (π.rTensorCompletion F a) (ρ.lTensorCompletion E b) := by
  rw [rTensorCompletion_apply, lTensorCompletion_apply]
  exact ContinuousLinearMap.commute_rTensorCompletion_lTensorCompletion (π a) (ρ b)

end NonUnitalStarAlgHom

/-! ### Pure-tensor creation maps and amplified rank-one operators -/

namespace TensorProduct

variable (𝕜 E F) in
/-- The canonical bounded bilinear map `(x, y) ↦ ↑(x ⊗ₜ[𝕜] y)` into `Completion (E ⊗[𝕜] F)`. -/
def tmulCLM : E →L[𝕜] F →L[𝕜] Completion (E ⊗[𝕜] F) :=
  (ContinuousLinearMap.compL 𝕜 F (E ⊗[𝕜] F) _ Completion.toComplL).comp (mkL 𝕜 E F)

@[simp]
theorem tmulCLM_apply (x : E) (y : F) :
    tmulCLM 𝕜 E F x y = (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) := by simp [tmulCLM]

theorem norm_tmulCLM_apply_le (x : E) : ‖tmulCLM 𝕜 E F x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun _ ↦ by simp

theorem norm_flip_tmulCLM_apply_le (y : F) : ‖(tmulCLM 𝕜 E F).flip y‖ ≤ ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun _ ↦ by simp [mul_comm]

@[simp]
theorem adjoint_flip_tmulCLM_tmul [CompleteSpace E] (ξ y : F) (x : E) :
    ((tmulCLM 𝕜 E F).flip ξ).adjoint (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = ⟪ξ, y⟫_𝕜 • x :=
  ext_inner_left 𝕜 fun _ ↦ by
    simp [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, mul_comm]

@[simp]
theorem adjoint_tmulCLM_tmul [CompleteSpace F] (e x : E) (y : F) :
    (tmulCLM 𝕜 E F e).adjoint (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = ⟪e, x⟫_𝕜 • y :=
  ext_inner_left 𝕜 fun _ ↦ by simp [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]

/-- Right pure-tensor creation composed with another's adjoint is `1 ⊗ |η⟩⟨ξ|`. -/
theorem flip_tmulCLM_comp_adjoint [CompleteSpace E] (ξ η : F) :
    (tmulCLM 𝕜 E F).flip η ∘L ((tmulCLM 𝕜 E F).flip ξ).adjoint =
      (InnerProductSpace.rankOne 𝕜 η ξ).lTensorCompletion E :=
  completion_ext fun _ _ ↦ by simp

/-- Left pure-tensor creation composed with another's adjoint is `|e₂⟩⟨e₁| ⊗ 1`. -/
theorem tmulCLM_comp_adjoint [CompleteSpace F] (e₁ e₂ : E) :
    tmulCLM 𝕜 E F e₂ ∘L (tmulCLM 𝕜 E F e₁).adjoint =
      (InnerProductSpace.rankOne 𝕜 e₂ e₁).rTensorCompletion F :=
  completion_ext fun _ _ ↦ by simp [← smul_tmul', Completion.coe_smul]

/-! ### Isometries out of the completed tensor product -/

section LiftIsometry

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- **The isometry out of `E ⊗̂ F` defined by a bilinear map.** A bilinear map `B : E → F → K` into
a Hilbert space with `⟪B x y, B x' y'⟫ = ⟪x, x'⟫ ⟪y, y'⟫` extends to a linear isometry
`E ⊗̂ F → K` with `x ⊗ y ↦ B x y`. -/
def liftIsometryCompletion (B : E →ₗ[𝕜] F →ₗ[𝕜] K)
    (hB : ∀ x y x' y', ⟪B x y, B x' y'⟫_𝕜 = ⟪x, x'⟫_𝕜 * ⟪y, y'⟫_𝕜) :
    Completion (E ⊗[𝕜] F) →ₗᵢ[𝕜] K :=
  ((lift B).isometryOfInner (inner_lift_lift hB)).fromCompletion

/-- On the algebraic tensor product, `liftIsometryCompletion B hB` is the linear map `lift B`. -/
@[simp]
theorem liftIsometryCompletion_coe {B : E →ₗ[𝕜] F →ₗ[𝕜] K}
    (hB : ∀ x y x' y', ⟪B x y, B x' y'⟫_𝕜 = ⟪x, x'⟫_𝕜 * ⟪y, y'⟫_𝕜) (u : E ⊗[𝕜] F) :
    liftIsometryCompletion B hB u = lift B u :=
  LinearIsometry.fromCompletion_apply_coe _ u

theorem liftIsometryCompletion_coe_tmul {B : E →ₗ[𝕜] F →ₗ[𝕜] K}
    (hB : ∀ x y x' y', ⟪B x y, B x' y'⟫_𝕜 = ⟪x, x'⟫_𝕜 * ⟪y, y'⟫_𝕜) (x : E) (y : F) :
    liftIsometryCompletion B hB (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = B x y := by
  rw [liftIsometryCompletion_coe, lift.tmul]

/-- `liftIsometryCompletion B hB` is the only linear isometry out of `E ⊗̂ F` with
`x ⊗ y ↦ B x y`. -/
theorem eq_liftIsometryCompletion_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] K}
    (hB : ∀ x y x' y', ⟪B x y, B x' y'⟫_𝕜 = ⟪x, x'⟫_𝕜 * ⟪y, y'⟫_𝕜)
    {T : Completion (E ⊗[𝕜] F) →ₗᵢ[𝕜] K} :
    T = liftIsometryCompletion B hB ↔ ∀ x y, T (x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) = B x y := by
  rw [← LinearIsometry.toContinuousLinearMap_inj, completion_ext_iff]
  simp

end LiftIsometry

end TensorProduct
