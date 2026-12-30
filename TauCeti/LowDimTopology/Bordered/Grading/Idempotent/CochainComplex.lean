/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.IntegerLift
public import TauCeti.LowDimTopology.Bordered.InducedModule
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# The box tensor product over the idempotents as a cochain complex

Let `N` be a type `D` structure over a DG algebra `(A, d)` in characteristic two, with idempotents
`ι k` that are cycles, and suppose that its coefficients have degree `ind y - ind x + 1`, as an
integer lift of a grading by a nonabelian group provides
(`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`). For a graded differential right
module `(M, dM)`, the box tensor product `M ⊠ N = M ⊗_I N` over the ring of idempotents `I`, which
bordered Floer homology uses, consists of the row vectors `φ : X → M` with
`φ x * ι (idem x) = φ x` (`TauCeti.TypeDStructure.boxTensor`). This file grades it by the integers,
with `φ` of degree `n` when each `φ x` has degree `n + ind x`, and assembles it into a cochain
complex with the box tensor differential `∂ φ = dM φ + φ ⬝ δ`. This is the `ℤ`-cochain
specialization of `M ⊠ N`.

* **Functoriality in `N`.** A homomorphism of type `D` structures whose entries `F x y` have degree
  `ind' y - ind x` induces the cochain map `φ ↦ φ ⬝ F`, and a homotopy a homotopy
  (`TauCeti.TypeDStructure.boxTensorCochainComplexHom`,
  `TauCeti.TypeDStructure.boxTensorCochainComplexHomotopy`). Composites go to composites, and the
  identity morphism of `N`, the diagonal matrix of the idempotents, goes to the identity. The
  Kronecker matrix is not a morphism of type `D` structures in general.
* **Functoriality in `M`.** An equivariant chain map `f : M → M'` of degree zero induces the
  cochain map `f ⊠ 1` (`TauCeti.TypeDStructure.boxTensorCochainComplexMap`).
* **Comparison with the ground ring.** Forgetting the idempotents of `N` gives the complex
  `M ⊠_R N` of all row vectors (`TauCeti.TypeDStructure.boxCochainComplex`). When the `ι k` are
  idempotents of degree zero, `M ⊠ N` is a direct summand of it as a cochain complex: the
  projection `φ ↦ (x ↦ φ x * ι (idem x))` retracts the inclusion
  (`TauCeti.TypeDStructure.boxTensorCochainComplexRetract`).
* **The induced module.** The left module `A ⊠ N = A ⊗_I N` induced by `N`
  (`TauCeti.TypeDStructure.inducedModule`) is graded in the same way, and its induced differential
  makes it a DG left module over `(A, d)`
  (`TauCeti.TypeDStructure.isDGLeftModule_inducedDifferential`).

## Main definitions

* `TauCeti.TypeDStructure.boxTensorGrading`, `TauCeti.TypeDStructure.inducedGrading`: the integer
  gradings of `M ⊠ N` and of `A ⊠ N`.
* `TauCeti.TypeDStructure.boxTensorCochainComplex`: the cochain complex `M ⊠ N`.
* `TauCeti.TypeDStructure.boxTensorCochainComplexHom`,
  `TauCeti.TypeDStructure.boxTensorCochainComplexHomotopy`: the cochain maps and homotopies induced
  by homomorphisms and homotopies of type `D` structures.
* `TauCeti.TypeDStructure.boxTensorCochainComplexMap`: the cochain map induced by a map of modules.
* `TauCeti.TypeDStructure.boxTensorCochainComplexRetract`: `M ⊠ N` as a direct summand of the
  complex `M ⊠_R N` over the ground ring.

## Main results

* `TauCeti.TypeDStructure.boxTensorCochainComplexHom_idMorphism`,
  `TauCeti.TypeDStructure.boxTensorCochainComplexHom_mul`: the functor laws.
* `TauCeti.TypeDStructure.boxTensorCochainComplexMap_id`,
  `TauCeti.TypeDStructure.boxTensorCochainComplexMap_comp`: the functor laws in `M`.
* `TauCeti.TypeDStructure.isDGLeftModule_inducedDifferential`: `A ⊠ N` is a DG left module.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.3
  (type `D` structures over a base ring and their induced modules), §2.4 (Definition 2.26, the box
  tensor product), §2.5 (gradings) and §3.2 (the ring of idempotents as the base ring).
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

namespace TypeDStructure

universe uX uM

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {K : Type*}
  {ι : K → A} {X X' : Type uX} [Fintype X] [Fintype X'] {𝒜 : ℤ → Submodule R A}

/-! ### The integer grading of the box tensor product -/

section Grading

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ind : X → ℤ} {N : TypeDStructure d ι X}

variable (N) in
/-- **The integer grading of the box tensor product** `M ⊠ N` over the idempotents: a row vector
`φ`, standing for `∑ x, φ x ⊗ x`, has degree `n` when each `φ x` has degree `n + ind x` for the
grading `ℳ` of `M`. The generator `x` sits in degree `-ind x`. -/
def boxTensorGrading (ℳ : ℤ → Submodule R M) (ind : X → ℤ) (n : ℤ) : Submodule R (N.boxTensor M) :=
  (twistedTotalGrading ℳ ind n).comap (N.boxTensor M).subtype

@[simp]
theorem mem_boxTensorGrading_iff {ℳ : ℤ → Submodule R M} {n : ℤ} {φ : N.boxTensor M} :
    φ ∈ N.boxTensorGrading ℳ ind n ↔ ∀ x, (φ : X → M) x ∈ ℳ (n + ind x) := by
  rw [boxTensorGrading, Submodule.mem_comap, Submodule.subtype_apply, mem_twistedTotalGrading_iff]

/-- A row vector of `M ⊠ N` has degree `n` exactly when it has total degree `n` among all row
vectors. -/
theorem coe_mem_twistedTotalGrading_iff {ℳ : ℤ → Submodule R M} {n : ℤ} {φ : N.boxTensor M} :
    (φ : X → M) ∈ twistedTotalGrading ℳ ind n ↔ φ ∈ N.boxTensorGrading ℳ ind n := by
  rw [boxTensorGrading, Submodule.mem_comap, Submodule.subtype_apply]

/-- The idempotents of degree zero make the identity morphism of `N`, the diagonal matrix of the
idempotents, of degree zero: its entry at `(x, y)` has degree `ind y - ind x`. -/
theorem idMorphism_apply_mem [DecidableEq X] (hι₀ : ∀ k, ι k ∈ 𝒜 0) (x y : X) :
    N.idMorphism x y ∈ 𝒜 (ind y - ind x) := by
  rw [idMorphism_apply]
  split_ifs with hxy
  · rw [hxy, sub_self]
    exact hι₀ _
  · exact zero_mem _

variable [GradedAlgebra 𝒜] {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- When the `ι k` are idempotents of degree zero, the projection of the row vectors onto `M ⊠ N`
preserves degrees. -/
theorem boxTensorProj_mem_boxTensorGrading (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) {n : ℤ} {φ : X → M} (hφ : φ ∈ twistedTotalGrading ℳ ind n) :
    N.boxTensorProj M hidem φ ∈ N.boxTensorGrading ℳ ind n := by
  classical
  have h := continuationMap_mem_twistedTotalGrading (R := R) (𝒜 := 𝒜) (indQ := ind) N.idMorphism
    (idMorphism_apply_mem hι₀) hφ
  rw [idMorphism_def] at h
  simpa only [mem_boxTensorGrading_iff, coe_boxTensorProj_apply, mem_twistedTotalGrading_iff,
    continuationMap_diagonal] using h

/-- When the `ι k` have degree zero, the homogeneous components of a row vector of `M ⊠ N` lie in
`M ⊠ N`. -/
theorem decompose_mem_boxTensor [DirectSum.Decomposition ℳ] (hι₀ : ∀ k, ι k ∈ 𝒜 0) {φ : X → M}
    (hφ : φ ∈ N.boxTensor M) (n : ℤ) :
    (DirectSum.decompose (twistedTotalGrading ℳ ind) φ n : X → M) ∈ N.boxTensor M := by
  classical
  have h : LinearMap.IsHomogeneous (continuationMap R M N.idMorphism)
      (twistedTotalGrading ℳ ind) (twistedTotalGrading ℳ ind) 0 :=
    LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ by
      simpa only [add_zero] using
        continuationMap_mem_twistedTotalGrading N.idMorphism (idMorphism_apply_mem hι₀) hf
  rw [mem_boxTensor_iff_continuationMap_idMorphism, h.map_decompose, continuationMap_idMorphism hφ,
    add_zero]

/-- When the `ι k` have degree zero, the integer grading of `M ⊠ N` is an internal direct sum
decomposition. -/
@[instance_reducible]
noncomputable def boxTensorGradingDecomposition [DirectSum.Decomposition ℳ]
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) : DirectSum.Decomposition (N.boxTensorGrading ℳ ind) :=
  DirectSum.Decomposition.restrict (twistedTotalGrading ℳ ind) _ (N.boxTensor M).subtype
    Subtype.val_injective (fun _ _ ↦ coe_mem_twistedTotalGrading_iff.symm)
    fun n φ ↦ ⟨⟨_, decompose_mem_boxTensor hι₀ φ.property n⟩, rfl⟩

variable {dM : M →ₗ[R] M}

/-- **The differential of `M ⊠ N` raises the integer degree by one** when the coefficients of `N`
have degree `ind y - ind x + 1` and `dM` has degree one. -/
theorem isHomogeneous_boxTensorDifferential (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1))
    (hι : ∀ k, d (ι k) = 0) (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1)
    (hM : IsUngradedDGRightModule d dM) :
    LinearMap.IsHomogeneous (N.boxTensorDifferential hι hM) (N.boxTensorGrading ℳ ind)
      (N.boxTensorGrading ℳ ind) 1 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hφ ↦ by
    rw [← coe_mem_twistedTotalGrading_iff] at hφ ⊢
    rw [coe_boxTensorDifferential_apply]
    exact N.boxDifferential_mem_twistedTotalGrading hN hdM hφ

end Grading

/-! ### The cochain complex -/

section Complex

variable [GradedAlgebra 𝒜] [CharP R 2] {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {ind : X → ℤ}

/-- **The `ℤ`-cochain specialization of the box tensor product** `M ⊠ N` over the ring of
idempotents. When the coefficients of `N` have degree `ind y - ind x + 1`, the `ι k` are cycles and
`(M, dM)` is a differential right module with `dM` of degree one for the grading `ℳ`, the row
vectors `φ : X → M` with `φ x * ι (idem x) = φ x` and each `φ x` of degree `n + ind x` are the
degree-`n` term of a cochain complex of `R`-modules, with the box tensor differential
`∂ φ = dM φ + φ ⬝ δ`. -/
noncomputable def boxTensorCochainComplex (N : TypeDStructure d ι X) (ℳ : ℤ → Submodule R M)
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] (ind : X → ℤ)
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hι : ∀ k, d (ι k) = 0)
    (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1) (hM : IsUngradedDGRightModule d dM) :
    CochainComplex (ModuleCat.{max uX uM} R) ℤ :=
  gradedCochainComplex (N.boxTensorGrading ℳ ind) (N.boxTensorDifferential hι hM)
    (isHomogeneous_boxTensorDifferential hN hι hdM hM)
    fun _ φ ↦ N.boxTensorDifferential_boxTensorDifferential hι hM φ

variable {N : TypeDStructure d ι X} {hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)}
  {hι : ∀ k, d (ι k) = 0} {hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1}
  {hM : IsUngradedDGRightModule d dM}

/-- The degree-`n` term of `M ⊠ N` is the module of its row vectors of degree `n`. -/
@[simp]
theorem boxTensorCochainComplex_X (n : ℤ) :
    (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n =
      ModuleCat.of R (N.boxTensorGrading ℳ ind n) :=
  gradedCochainComplex_X n

/-- The degree-`n` term of `M ⊠ N` is the submodule of its row vectors of degree `n`. -/
noncomputable def boxTensorCochainComplexXEquiv (n : ℤ) :
    (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n ≃ₗ[R] N.boxTensorGrading ℳ ind n :=
  gradedCochainComplexXEquiv n

/-- Under `TauCeti.TypeDStructure.boxTensorCochainComplexXEquiv`, the differential of `M ⊠ N`
between any two consecutive degrees is the box tensor differential. -/
theorem boxTensorCochainComplexXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n) :
    (boxTensorCochainComplexXEquiv n'
        (((N.boxTensorCochainComplex ℳ ind hN hι hdM hM).d n n').hom φ) : N.boxTensor M) =
      N.boxTensorDifferential hι hM (boxTensorCochainComplexXEquiv n φ) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq hn φ

/-- Under `TauCeti.TypeDStructure.boxTensorCochainComplexXEquiv`, the differential of `M ⊠ N` is
the box tensor differential. -/
theorem boxTensorCochainComplexXEquiv_d (n : ℤ)
    (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n) :
    (boxTensorCochainComplexXEquiv (n + 1)
        (((N.boxTensorCochainComplex ℳ ind hN hι hdM hM).d n (n + 1)).hom φ) : N.boxTensor M) =
      N.boxTensorDifferential hι hM (boxTensorCochainComplexXEquiv n φ) :=
  boxTensorCochainComplexXEquiv_d_of_add_one_eq rfl φ

/-- Under `TauCeti.TypeDStructure.boxTensorCochainComplexXEquiv`, `φ` is a cocycle of `M ⊠ N`
exactly when its box tensor differential vanishes. -/
theorem boxTensorCochainComplex_d_eq_zero_iff {n n' : ℤ} (hn : n + 1 = n')
    (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n) :
    ((N.boxTensorCochainComplex ℳ ind hN hι hdM hM).d n n').hom φ = 0 ↔
      N.boxTensorDifferential hι hM (boxTensorCochainComplexXEquiv n φ) = 0 :=
  gradedCochainComplex_d_eq_zero_iff hn φ

/-- When the `ι k` have degree zero, a term `φ` of `M ⊠ N` is a coboundary as soon as it is the box
tensor differential of some element `v` of `M ⊠ N`, homogeneous or not: the component of `v` of the
right degree is then a preimage. -/
theorem mem_range_boxTensorCochainComplex_d_of_boxTensorDifferential_eq
    [DirectSum.Decomposition ℳ] (hι₀ : ∀ k, ι k ∈ 𝒜 0) {n n' : ℤ} (hn : n + 1 = n')
    (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n') {v : N.boxTensor M}
    (hv : N.boxTensorDifferential hι hM v = boxTensorCochainComplexXEquiv n' φ) :
    φ ∈ LinearMap.range ((N.boxTensorCochainComplex ℳ ind hN hι hdM hM).d n n').hom :=
  letI := N.boxTensorGradingDecomposition (ℳ := ℳ) (ind := ind) hι₀
  mem_range_gradedCochainComplex_d_of_eq hn φ hv

/-- Two cochain maps from `M ⊠ N` to `M' ⊠ N'` agree when they agree on row vectors, under
`TauCeti.TypeDStructure.boxTensorCochainComplexXEquiv`. -/
theorem boxTensorCochainComplex_hom_ext {N' : TypeDStructure d ι X'} {ind' : X' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {M' : Type uM} [AddCommGroup M']
    [Module R M'] [Module Aᵐᵒᵖ M'] [SMulCommClass R Aᵐᵒᵖ M'] {ℳ' : ℤ → Submodule R M'}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ'] {dM' : M' →ₗ[R] M'}
    {hdM' : LinearMap.IsHomogeneous dM' ℳ' ℳ' 1} {hM' : IsUngradedDGRightModule d dM'}
    {f g : N.boxTensorCochainComplex ℳ ind hN hι hdM hM ⟶
      N'.boxTensorCochainComplex ℳ' ind' hN' hι hdM' hM'}
    (h : ∀ n (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n),
      (boxTensorCochainComplexXEquiv n ((f.f n).hom φ) : N'.boxTensor M') =
        boxTensorCochainComplexXEquiv n ((g.f n).hom φ)) : f = g :=
  gradedCochainComplex_hom_ext h

/-! ### Functoriality in the type `D` structure -/

section Hom

variable {N' : TypeDStructure d ι X'} {ind' : X' → ℤ}
  {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)}

/-- **Homomorphisms induce cochain maps.** A homomorphism `F` of type `D` structures from `N` to
`N'`, a morphism with `∂F = 0`, whose entries have degree `ind' y - ind x`, induces the cochain map
`φ ↦ φ ⬝ F` from `M ⊠ N` to `M ⊠ N'`. -/
noncomputable def boxTensorCochainComplexHom {F : Matrix X X' A} (hF : F ∈ morphisms N N')
    (hF₀ : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0) :
    N.boxTensorCochainComplex ℳ ind hN hι hdM hM ⟶
      N'.boxTensorCochainComplex ℳ ind' hN' hι hdM hM :=
  gradedCochainComplexHom
    ((continuationMap R M F).restrict fun φ _ ↦ continuationMap_mem_boxTensor hF φ)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hφ ↦ by
      rw [← coe_mem_twistedTotalGrading_iff] at hφ ⊢
      simpa only [add_zero, LinearMap.restrict_apply] using
        continuationMap_mem_twistedTotalGrading F hF₀ hφ)
    fun _ φ ↦ Subtype.ext <| by
      simpa only [coe_boxTensorDifferential_apply, LinearMap.restrict_apply] using
        boxDifferential_continuationMap_of_morphismDifferential_eq_zero hM hF' _

/-- Under `TauCeti.TypeDStructure.boxTensorCochainComplexXEquiv`, the cochain map induced by a
homomorphism `F` is `φ ↦ φ ⬝ F`. -/
@[simp]
theorem boxTensorCochainComplexXEquiv_boxTensorCochainComplexHom_f {F : Matrix X X' A}
    (hF : F ∈ morphisms N N') (hF₀ : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x))
    (hF' : morphismDifferential N N' F = 0) (n : ℤ)
    (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n) :
    ((boxTensorCochainComplexXEquiv n
        (((boxTensorCochainComplexHom (hN' := hN') hF hF₀ hF').f n).hom φ) : N'.boxTensor M) :
        X' → M) =
      continuationMap R M F (boxTensorCochainComplexXEquiv n φ : N.boxTensor M) :=
  congrArg Subtype.val (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n φ)

/-- The identity morphism of `N`, the diagonal matrix of the idempotents, induces the identity of
`M ⊠ N`. -/
@[simp]
theorem boxTensorCochainComplexHom_idMorphism [DecidableEq X] (h : N.idMorphism ∈ morphisms N N)
    (h₀ : ∀ x y, N.idMorphism x y ∈ 𝒜 (ind y - ind x))
    (h' : morphismDifferential N N N.idMorphism = 0) :
    boxTensorCochainComplexHom (hN := hN) (hι := hι) (hdM := hdM) (hM := hM) (hN' := hN) h h₀ h' =
      𝟙 _ :=
  boxTensorCochainComplex_hom_ext fun n φ ↦ Subtype.ext <| by
    rw [boxTensorCochainComplexXEquiv_boxTensorCochainComplexHom_f,
      continuationMap_idMorphism (Subtype.property _), HomologicalComplex.id_f, ModuleCat.hom_id,
      LinearMap.id_apply]

/-- The cochain map induced by a product `F * G` of homomorphisms is the composite of the cochain
maps induced by `F` and `G`. -/
theorem boxTensorCochainComplexHom_mul {X'' : Type uX} [Fintype X''] {N'' : TypeDStructure d ι X''}
    {ind'' : X'' → ℤ} {hN'' : ∀ x y, N''.coeff x y ∈ 𝒜 (ind'' y - ind'' x + 1)}
    {F : Matrix X X' A} {G : Matrix X' X'' A} (hF : F ∈ morphisms N N')
    (hF₀ : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0)
    (hG : G ∈ morphisms N' N'') (hG₀ : ∀ x y, G x y ∈ 𝒜 (ind'' y - ind' x))
    (hG' : morphismDifferential N' N'' G = 0) (hFG₀ : ∀ x y, (F * G) x y ∈ 𝒜 (ind'' y - ind x))
    (hFG' : morphismDifferential N N'' (F * G) = 0) :
    boxTensorCochainComplexHom (hN := hN) (hι := hι) (hdM := hdM) (hM := hM) (hN' := hN'')
        (mul_mem_morphisms hF hG) hFG₀ hFG' =
      boxTensorCochainComplexHom (hN' := hN') hF hF₀ hF' ≫
        boxTensorCochainComplexHom hG hG₀ hG' :=
  boxTensorCochainComplex_hom_ext fun n φ ↦ Subtype.ext <| by
    simp only [boxTensorCochainComplexXEquiv_boxTensorCochainComplexHom_f, continuationMap_matMul,
      LinearMap.comp_apply, HomologicalComplex.comp_f, ModuleCat.hom_comp]

/-- **Homotopies of type `D` structures induce homotopies of cochain maps.** Let `F` and `G` be
homomorphisms from `N` to `N'` and `H` a morphism with entries of degree `ind' y - ind x - 1` and
`∂H = F + G`. Then `φ ↦ φ ⬝ H` is a homotopy between the cochain maps of `M ⊠ N` to `M ⊠ N'`
induced by `F` and `G`. -/
noncomputable def boxTensorCochainComplexHomotopy {F G H : Matrix X X' A}
    (hF : F ∈ morphisms N N') (hF₀ : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x))
    (hF' : morphismDifferential N N' F = 0) (hG : G ∈ morphisms N N')
    (hG₀ : ∀ x y, G x y ∈ 𝒜 (ind' y - ind x)) (hG' : morphismDifferential N N' G = 0)
    (hH : H ∈ morphisms N N') (hH₀ : ∀ x y, H x y ∈ 𝒜 (ind' y - ind x - 1))
    (hH' : morphismDifferential N N' H = F + G) :
    Homotopy
      (boxTensorCochainComplexHom (hN := hN) (hι := hι) (hdM := hdM) (hM := hM) (hN' := hN')
        hF hF₀ hF')
      (boxTensorCochainComplexHom hG hG₀ hG') :=
  gradedCochainComplexHomotopy _ _ _ _
    ((continuationMap R M H).restrict fun φ _ ↦ continuationMap_mem_boxTensor hH φ)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hφ ↦ by
      rw [← coe_mem_twistedTotalGrading_iff] at hφ ⊢
      exact continuationMap_mem_twistedTotalGrading_add H (c := -1)
        (fun x y ↦ by simpa only [← sub_eq_add_neg] using hH₀ x y) hφ)
    fun _ φ ↦ Subtype.ext <| by
      have h := boxDifferential_continuationMap (N := N) (N' := N') hM H (φ : N.boxTensor M)
      rw [hH', continuationMap_add, LinearMap.add_apply] at h
      simp only [Submodule.coe_add, LinearMap.restrict_apply, coe_boxTensorDifferential_apply]
      rw [h, add_assoc, add_self_eq_zero_of_charTwo R, add_zero]

/-- Under `TauCeti.TypeDStructure.boxTensorCochainComplexXEquiv`, the components of the homotopy
induced by `H` are `φ ↦ φ ⬝ H`. -/
theorem boxTensorCochainComplexXEquiv_boxTensorCochainComplexHomotopy_hom {F G H : Matrix X X' A}
    (hF : F ∈ morphisms N N') (hF₀ : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x))
    (hF' : morphismDifferential N N' F = 0) (hG : G ∈ morphisms N N')
    (hG₀ : ∀ x y, G x y ∈ 𝒜 (ind' y - ind x)) (hG' : morphismDifferential N N' G = 0)
    (hH : H ∈ morphisms N N') (hH₀ : ∀ x y, H x y ∈ 𝒜 (ind' y - ind x - 1))
    (hH' : morphismDifferential N N' H = F + G) (n n' : ℤ) (hnn' : n + -1 = n')
    (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n) :
    ((boxTensorCochainComplexXEquiv n'
        (((boxTensorCochainComplexHomotopy (hN' := hN') hF hF₀ hF' hG hG₀ hG' hH hH₀ hH').hom
          n n').hom φ) : N'.boxTensor M) : X' → M) =
      continuationMap R M H (boxTensorCochainComplexXEquiv n φ : N.boxTensor M) :=
  congrArg Subtype.val
    (gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply _ _ _ _ _ _ _ n n' hnn' φ)

end Hom

/-! ### Functoriality in the module -/

section Map

variable {M' : Type uM} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [SMulCommClass R Aᵐᵒᵖ M']
  {ℳ' : ℤ → Submodule R M'}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ']
  {dM' : M' →ₗ[R] M'} {hdM' : LinearMap.IsHomogeneous dM' ℳ' ℳ' 1}
  {hM' : IsUngradedDGRightModule d dM'}

/-- **Equivariant chain maps induce cochain maps.** An `A`-equivariant map `f : M → M'` of degree
zero which commutes with the differentials induces the cochain map `f ⊠ 1 : M ⊠ N → M' ⊠ N`, which
applies `f` to every entry of a row vector. -/
noncomputable def boxTensorCochainComplexMap (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hf₀ : LinearMap.IsHomogeneous f ℳ ℳ' 0)
    (hfd : f ∘ₗ dM = dM' ∘ₗ f) :
    N.boxTensorCochainComplex ℳ ind hN hι hdM hM ⟶
      N.boxTensorCochainComplex ℳ' ind hN hι hdM' hM' :=
  gradedCochainComplexHom (N.boxTensorMap f hf)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hφ ↦ by
      rw [mem_boxTensorGrading_iff] at hφ ⊢
      simpa only [add_zero, coe_boxTensorMap_apply] using fun x ↦ hf₀.map_mem (hφ x))
    fun _ φ ↦ (LinearMap.congr_fun
      (N.boxTensorMap_comp_boxTensorDifferential hι hM hM' f hf hfd) φ).symm

/-- Under `TauCeti.TypeDStructure.boxTensorCochainComplexXEquiv`, the cochain map induced by `f`
is the map `f ⊠ 1`. -/
@[simp]
theorem boxTensorCochainComplexXEquiv_boxTensorCochainComplexMap_f (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hf₀ : LinearMap.IsHomogeneous f ℳ ℳ' 0)
    (hfd : f ∘ₗ dM = dM' ∘ₗ f) (n : ℤ)
    (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n) :
    (boxTensorCochainComplexXEquiv n (((boxTensorCochainComplexMap (N := N) (hN := hN) (hι := hι)
      (hdM := hdM) (hM := hM) (hdM' := hdM') (hM' := hM') f hf hf₀ hfd).f n).hom φ) :
        N.boxTensor M') =
      N.boxTensorMap f hf (boxTensorCochainComplexXEquiv n φ) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n φ

/-- The identity of `M` induces the identity of `M ⊠ N`. -/
@[simp]
theorem boxTensorCochainComplexMap_id
    (hf : ∀ (a : A) (m : M), LinearMap.id (R := R) (op a • m) = op a • LinearMap.id (R := R) m)
    (hf₀ : LinearMap.IsHomogeneous LinearMap.id ℳ ℳ 0)
    (hfd : LinearMap.id ∘ₗ dM = dM ∘ₗ LinearMap.id) :
    boxTensorCochainComplexMap (N := N) (hN := hN) (hι := hι) (hdM := hdM) (hM := hM)
      (hdM' := hdM) (hM' := hM) LinearMap.id hf hf₀ hfd = 𝟙 _ :=
  boxTensorCochainComplex_hom_ext fun n φ ↦ by simp

/-- The cochain map induced by a composite of module maps is the composite of the cochain maps they
induce. -/
theorem boxTensorCochainComplexMap_comp {M'' : Type uM} [AddCommGroup M''] [Module R M'']
    [Module Aᵐᵒᵖ M''] [SMulCommClass R Aᵐᵒᵖ M''] {ℳ'' : ℤ → Submodule R M''}
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ'']
    {dM'' : M'' →ₗ[R] M''} {hdM'' : LinearMap.IsHomogeneous dM'' ℳ'' ℳ'' 1}
    {hM'' : IsUngradedDGRightModule d dM''} {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''}
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hf₀ : LinearMap.IsHomogeneous f ℳ ℳ' 0)
    (hfd : f ∘ₗ dM = dM' ∘ₗ f) (hg : ∀ (a : A) m, g (op a • m) = op a • g m)
    (hg₀ : LinearMap.IsHomogeneous g ℳ' ℳ'' 0) (hgd : g ∘ₗ dM' = dM'' ∘ₗ g)
    (hgf : ∀ (a : A) m, (g ∘ₗ f) (op a • m) = op a • (g ∘ₗ f) m)
    (hgf₀ : LinearMap.IsHomogeneous (g ∘ₗ f) ℳ ℳ'' 0) (hgfd : (g ∘ₗ f) ∘ₗ dM = dM'' ∘ₗ g ∘ₗ f) :
    boxTensorCochainComplexMap (N := N) (hN := hN) (hι := hι) (hdM := hdM) (hM := hM)
        (hdM' := hdM'') (hM' := hM'') (g ∘ₗ f) hgf hgf₀ hgfd =
      boxTensorCochainComplexMap (hdM' := hdM') (hM' := hM') f hf hf₀ hfd ≫
        boxTensorCochainComplexMap g hg hg₀ hgd :=
  boxTensorCochainComplex_hom_ext fun n φ ↦ Subtype.ext <| by simp

end Map

/-! ### Comparison with the box tensor product over the ground ring -/

/-- **`M ⊠ N` is a direct summand of `M ⊠_R N`.** When the `ι k` are idempotent cycles of degree
zero, the inclusion of the complex over the idempotents into the complex of all row vectors
(`TauCeti.TypeDStructure.boxCochainComplex`) is split by the projection
`φ ↦ (x ↦ φ x * ι (idem x))`. -/
noncomputable def boxTensorCochainComplexRetract (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) :
    Retract (N.boxTensorCochainComplex ℳ ind hN hι hdM hM)
      (N.boxCochainComplex ℳ ind hN hdM hM) where
  i :=
    { f n := ModuleCat.ofHom <| (boxCochainComplexXEquiv n).symm.toLinearMap ∘ₗ
        (N.boxTensor M).subtype.restrict (p := N.boxTensorGrading ℳ ind n)
          (q := twistedTotalGrading ℳ ind n)
          (fun _ hφ ↦ by rwa [Submodule.subtype_apply, coe_mem_twistedTotalGrading_iff]) ∘ₗ
            (boxTensorCochainComplexXEquiv n).toLinearMap
      comm' n n' hnn' := by
        ext φ
        apply (boxCochainComplexXEquiv n').injective
        apply Subtype.ext
        simp [boxCochainComplexXEquiv_d_of_add_one_eq hnn',
          boxTensorCochainComplexXEquiv_d_of_add_one_eq hnn'] }
  r :=
    { f n := ModuleCat.ofHom <| (boxTensorCochainComplexXEquiv n).symm.toLinearMap ∘ₗ
        (N.boxTensorProj M hidem).restrict
          (fun _ ↦ boxTensorProj_mem_boxTensorGrading hidem hι₀) ∘ₗ
            (boxCochainComplexXEquiv n).toLinearMap
      comm' n n' hnn' := by
        ext φ
        apply (boxTensorCochainComplexXEquiv n').injective
        apply Subtype.ext
        simp [boxCochainComplexXEquiv_d_of_add_one_eq hnn',
          boxTensorCochainComplexXEquiv_d_of_add_one_eq hnn',
          boxTensorDifferential_boxTensorProj] }
  retract := by
    refine boxTensorCochainComplex_hom_ext fun n φ ↦ ?_
    simp

/-- The inclusion of `M ⊠ N` into `M ⊠_R N` is the identity on row vectors. -/
@[simp]
theorem boxCochainComplexXEquiv_boxTensorCochainComplexRetract_i_f
    (hidem : ∀ k, IsIdempotentElem (ι k)) (hι₀ : ∀ k, ι k ∈ 𝒜 0) (n : ℤ)
    (φ : (N.boxTensorCochainComplex ℳ ind hN hι hdM hM).X n) :
    (boxCochainComplexXEquiv n
        (((boxTensorCochainComplexRetract (hN := hN) (hι := hι) (hdM := hdM) (hM := hM)
          hidem hι₀).i.f n).hom φ) : X → M) =
      (boxTensorCochainComplexXEquiv n φ : N.boxTensor M) := by
  simp [boxTensorCochainComplexRetract]

/-- The projection of `M ⊠_R N` onto `M ⊠ N` is the projection of row vectors
`φ ↦ (x ↦ φ x * ι (idem x))`. -/
@[simp]
theorem boxTensorCochainComplexXEquiv_boxTensorCochainComplexRetract_r_f
    (hidem : ∀ k, IsIdempotentElem (ι k)) (hι₀ : ∀ k, ι k ∈ 𝒜 0) (n : ℤ)
    (φ : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxTensorCochainComplexXEquiv n
        (((boxTensorCochainComplexRetract (hN := hN) (hι := hι) (hdM := hdM) (hM := hM)
          hidem hι₀).r.f n).hom φ) : N.boxTensor M) =
      N.boxTensorProj M hidem (boxCochainComplexXEquiv n φ) := by
  simp [boxTensorCochainComplexRetract]

end Complex

/-! ### The induced module as a DG left module -/

section Induced

variable {N : TypeDStructure d ι X} {ind : X → ℤ}

variable (N) in
/-- **The integer grading of the induced module** `A ⊠ N` over the idempotents: `φ`, standing for
`∑ x, φ x ⊗ x`, has degree `n` when each `φ x` has degree `n + ind x`. -/
def inducedGrading (𝒜 : ℤ → Submodule R A) (ind : X → ℤ) (n : ℤ) : Submodule R N.inducedModule :=
  (twistedTotalGrading 𝒜 ind n).comap (N.inducedModule.subtype.restrictScalars R)

@[simp]
theorem mem_inducedGrading_iff {n : ℤ} {φ : N.inducedModule} :
    φ ∈ N.inducedGrading 𝒜 ind n ↔ ∀ x, (φ : X → A) x ∈ 𝒜 (n + ind x) := by
  rw [inducedGrading, Submodule.mem_comap, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    mem_twistedTotalGrading_iff]

/-- The generator `1 ⊗ x` of `A ⊠ N` has degree `-ind x` when the `ι k` are idempotents of degree
zero. -/
theorem generator_mem_inducedGrading [DecidableEq X] (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι₀ : ∀ k, ι k ∈ 𝒜 0) (x : X) : N.generator hidem x ∈ N.inducedGrading 𝒜 ind (-ind x) := by
  refine mem_inducedGrading_iff.2 fun y ↦ ?_
  rw [coe_generator]
  rcases eq_or_ne y x with rfl | hy
  · rw [Pi.single_eq_same, neg_add_cancel]
    exact hι₀ _
  · rw [Pi.single_eq_of_ne hy]
    exact zero_mem _

variable [GradedAlgebra 𝒜]

/-- The left action of `A` on `A ⊠ N` adds degrees. -/
instance instGradedSMulInducedGrading : SetLike.GradedSMul 𝒜 (N.inducedGrading 𝒜 ind) where
  smul_mem i n a φ ha hφ := by
    rw [mem_inducedGrading_iff] at hφ ⊢
    intro x
    simpa only [vadd_eq_add, add_assoc, Submodule.coe_smul, Pi.smul_apply] using
      SetLike.GradedSMul.smul_mem ha (hφ x)

/-- When the `ι k` have degree zero, the integer grading of `A ⊠ N` is an internal direct sum
decomposition. -/
@[instance_reducible]
noncomputable def inducedGradingDecomposition (hι₀ : ∀ k, ι k ∈ 𝒜 0) :
    DirectSum.Decomposition (N.inducedGrading 𝒜 ind) :=
  DirectSum.Decomposition.restrict (twistedTotalGrading 𝒜 ind) _
    (N.inducedModule.subtype.restrictScalars R) Subtype.val_injective
    (fun _ _ ↦ by rw [inducedGrading, Submodule.mem_comap])
    fun n φ ↦ ⟨⟨_, mem_inducedModule_iff_mem_boxTensor.mpr (decompose_mem_boxTensor hι₀
      (mem_inducedModule_iff_mem_boxTensor.mp φ.property) n)⟩, rfl⟩

/-- **The induced module `A ⊠ N` is a DG left module** over the DG algebra `(𝒜, d)`, in
characteristic two, when the coefficients of `N` have degree `ind y - ind x + 1` and the `ι k` are
cycles. When the `ι k` have degree zero, its grading is a decomposition by
`TauCeti.TypeDStructure.inducedGradingDecomposition`. -/
theorem isDGLeftModule_inducedDifferential [CharP R 2] (h : IsDGAlgebra 𝒜 d)
    [DirectSum.Decomposition (N.inducedGrading 𝒜 ind)]
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hι : ∀ k, d (ι k) = 0) :
    IsDGLeftModule h (N.inducedGrading 𝒜 ind)
      (N.inducedDifferential h.toIsNonUnitalDGAlgebra.isUngradedDGAlgebra hι) where
  isHomogeneous := LinearMap.isHomogeneous_def.mpr fun _ _ hφ ↦ by
    rw [inducedGrading, Submodule.mem_comap] at hφ ⊢
    simpa only [LinearMap.restrictScalars_apply, Submodule.subtype_apply,
      coe_inducedDifferential_apply] using
      (N.isDGLeftModule_boxDifferential h hN).isHomogeneous.map_mem hφ
  sq_zero := inducedDifferential_inducedDifferential _ hι
  leibniz ha φ := Subtype.ext <| by
    simpa only [Submodule.coe_add, Submodule.coe_smul, coe_inducedDifferential_apply,
      Units.smul_def, Submodule.coe_smul_of_tower] using
      (N.isDGLeftModule_boxDifferential h hN).leibniz ha (φ : X → A)

end Induced

end TypeDStructure

end TauCeti
