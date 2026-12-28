/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Lift
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Module
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor

/-!
# Tensor products of DG modules restricted along DG algebra morphisms

Let `f : A' → A` and `g : B' → B` be morphisms of DG algebras, `N'` a DG `(A', B')`-bimodule,
`N` a DG `(A, B)`-bimodule, and `φ : N' → N` a map of the underlying modules over the ground ring
that is semilinear along `f` and `g`,

`φ (a n) = f a · φ n`,  `φ (n b) = φ n · g b`,

preserves the degrees and commutes with the differentials. For a DG right `A`-module `M`, the map

`f^*M ⊗_{A'} N' → g^*(M ⊗_A N)`,  `m ⊗ n ↦ m ⊗ φ n`

is a morphism of DG right `B'`-modules (`TauCeti.DGRightModuleCat.tensorRestrictScalarsHom`),
natural in `M` (`TauCeti.DGRightModuleCat.tensorRestrictScalars`): it is well defined on the tensor
product over `A'` by semilinearity along `f`, and linear over `B'` by semilinearity along `g`.

## Main definitions

* `TauCeti.DGRightModuleCat.tensorRestrictScalarsHom`: the morphism
  `f^*M ⊗_{A'} N' ⟶ g^*(M ⊗_A N)`, `m ⊗ n ↦ m ⊗ φ n`.
* `TauCeti.DGRightModuleCat.tensorRestrictScalars`: these morphisms, as a natural transformation
  `f^*(-) ⊗_{A'} N' ⟶ g^*((-) ⊗_A N)`.

## Main results

* `TauCeti.DGRightModuleCat.restrictScalarsEquiv_tensorRestrictScalarsHom_tmul`: the morphism on
  a pure tensor.

## References

* B. Keller, *Deriving DG categories*, Sections 6.1 and 6.2.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti.DGRightModuleCat

universe uR uA uB uA' uB' uM uN

variable {R : Type uR} {A : Type uA} {B : Type uB} {A' : Type uA'} {B' : Type uB'}
  [CommRing R] [Ring A] [Ring B] [Ring A'] [Ring B']
  [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒜' : ℤ → Submodule R A'}
  {ℬ' : ℤ → Submodule R B'}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒜'] [GradedAlgebra ℬ']
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dA' : A' →ₗ[R] A'} {dB' : B' →ₗ[R] B'}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hA' : IsDGAlgebra 𝒜' dA'}
  {hB' : IsDGAlgebra ℬ' dB'}

open BalancedTensorProduct

variable (f : DGAlgHom hA' hA) (g : DGAlgHom hB' hB) (M : DGRightModuleCat.{uR, uA, uM} hA)
  {N' : DGBimoduleCat.{uR, uA', uB', uN} hA' hB'} {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
  (φ : N' →ₗ[R] N) (hφA : ∀ (a : A') (n : N'), φ (a • n) = f a • φ n)
  (hφB : ∀ (b : B') (n : N'), φ (op b • n) = op (g b) • φ n)
  (hφmem : ∀ {i : ℤ} {n : N'}, n ∈ N'.grading i → φ n ∈ N.grading i)
  (hφd : ∀ n, N.differential (φ n) = φ (N'.differential n))

/-- The bilinear map `(m, n) ↦ m ⊗ φ n` underlying `tensorRestrictScalarsHom`. -/
private def tensorRestrictScalarsBilin :
    (restrictScalars f).obj M →ₗ[R] N' →ₗ[R] (restrictScalars g).obj (tensorBimoduleObj M N) :=
  ((BalancedTensorProduct.mk R A).compl₁₂ (restrictScalarsEquiv f M).toLinearMap φ).compr₂
    (restrictScalarsEquiv g (tensorBimoduleObj M N)).symm.toLinearMap

private theorem restrictScalarsEquiv_tensorRestrictScalarsBilin (m : (restrictScalars f).obj M)
    (n : N') :
    restrictScalarsEquiv g (tensorBimoduleObj M N) (tensorRestrictScalarsBilin f g M φ m n) =
      tmul R A (restrictScalarsEquiv f M m) (φ n) := by
  rw [tensorRestrictScalarsBilin, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mk_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearEquiv.coe_toLinearMap]

include hφA in
private theorem tensorRestrictScalarsBilin_balanced (a : A') (m : (restrictScalars f).obj M)
    (n : N') :
    tensorRestrictScalarsBilin f g M φ (op a • m) n =
      tensorRestrictScalarsBilin f g M φ m (a • n) := by
  apply (restrictScalarsEquiv g (tensorBimoduleObj M N)).injective
  rw [restrictScalarsEquiv_tensorRestrictScalarsBilin,
    restrictScalarsEquiv_tensorRestrictScalarsBilin, restrictScalarsEquiv_smul, unop_op, hφA]
  exact balance R A _ _ _

include hφB in
private theorem tensorRestrictScalarsBilin_op_smul (b : B') (m : (restrictScalars f).obj M)
    (n : N') :
    tensorRestrictScalarsBilin f g M φ m (op b • n) =
      op b • tensorRestrictScalarsBilin f g M φ m n := by
  apply (restrictScalarsEquiv g (tensorBimoduleObj M N)).injective
  rw [restrictScalarsEquiv_tensorRestrictScalarsBilin, restrictScalarsEquiv_smul, unop_op,
    restrictScalarsEquiv_tensorRestrictScalarsBilin, hφB]
  exact (smul_tmul_right _ _ _ _).symm

include hφmem in
private theorem tensorRestrictScalarsBilin_mem {p q : ℤ} {m : (restrictScalars f).obj M}
    {n : N'} (hm : m ∈ ((restrictScalars f).obj M).grading p) (hn : n ∈ N'.grading q) :
    tensorRestrictScalarsBilin f g M φ m n ∈
      ((restrictScalars g).obj (tensorBimoduleObj M N)).grading (p + q) := by
  rw [mem_restrictScalars_obj_grading, restrictScalarsEquiv_tensorRestrictScalarsBilin]
  exact tmul_mem_tensorBimoduleObj_grading ((mem_restrictScalars_obj_grading f M p m).1 hm)
    (hφmem hn)

include hφd in
private theorem differential_tensorRestrictScalarsBilin {p : ℤ} {m : (restrictScalars f).obj M}
    (hm : m ∈ ((restrictScalars f).obj M).grading p) (n : N') :
    ((restrictScalars g).obj (tensorBimoduleObj M N)).differential
        (tensorRestrictScalarsBilin f g M φ m n) =
      tensorRestrictScalarsBilin f g M φ (((restrictScalars f).obj M).differential m) n +
        p.negOnePow • tensorRestrictScalarsBilin f g M φ m (N'.differential n) := by
  apply (restrictScalarsEquiv g (tensorBimoduleObj M N)).injective
  -- Writing `e` for the restriction equivalences, both sides are
  -- `d (e m) ⊗ φ n + (-1)^p e m ⊗ φ (d n)`, by the Leibniz rule in `M ⊗_A N`.
  rw [restrictScalarsEquiv_differential, restrictScalarsEquiv_tensorRestrictScalarsBilin,
    tensorBimoduleObj_differential_tmul ((mem_restrictScalars_obj_grading f M p m).1 hm), map_add,
    map_zsmul_unit, restrictScalarsEquiv_tensorRestrictScalarsBilin,
    restrictScalarsEquiv_tensorRestrictScalarsBilin, restrictScalarsEquiv_differential, hφd]

/-- The morphism of DG right modules `f^*M ⊗_{A'} N' ⟶ g^*(M ⊗_A N)`, `m ⊗ n ↦ m ⊗ φ n`, for a map
`φ : N' → N` semilinear along DG algebra morphisms `f : A' → A` and `g : B' → B` that preserves the
degrees and commutes with the differentials. -/
def tensorRestrictScalarsHom :
    tensorBimoduleObj ((restrictScalars f).obj M) N' ⟶
      (restrictScalars g).obj (tensorBimoduleObj M N) :=
  (DGBimoduleCat.tensorLift
    (P := ((restrictScalars g).obj (tensorBimoduleObj M N)).toScalarBimodule)
    (tensorRestrictScalarsBilin f g M φ)
    (fun a m n ↦ tensorRestrictScalarsBilin_balanced f g M φ hφA a m n)
    (fun r m n ↦ LinearMap.map_smul₂ _ r m n)
    (fun b m n ↦ tensorRestrictScalarsBilin_op_smul f g M φ hφB b m n)
    (fun hm hn ↦ tensorRestrictScalarsBilin_mem f g M φ hφmem hm hn)
    (fun hm n ↦ differential_tensorRestrictScalarsBilin f g M φ hφd hm n)).val

/-- On a pure tensor, `tensorRestrictScalarsHom` applies `φ` to the second factor:
`m ⊗ n ↦ m ⊗ φ n`. -/
@[simp]
theorem restrictScalarsEquiv_tensorRestrictScalarsHom_tmul (m : (restrictScalars f).obj M)
    (n : N') :
    restrictScalarsEquiv g (tensorBimoduleObj M N)
        (tensorRestrictScalarsHom f g M φ hφA hφB @hφmem hφd (tmul R A' m n)) =
      tmul R A (restrictScalarsEquiv f M m) (φ n) := by
  refine (congrArg _ ?_).trans (restrictScalarsEquiv_tensorRestrictScalarsBilin f g M φ m n)
  rw [tensorRestrictScalarsHom]
  exact DGBimoduleCat.tensorLift_tmul (M := ((restrictScalars f).obj M).toScalarBimodule)
    (N := N') _ _ _ _ (fun hm hn ↦ tensorRestrictScalarsBilin_mem f g M φ hφmem hm hn) _ m n

/-- `tensorRestrictScalarsHom` is natural in the DG right module. -/
theorem tensorRestrictScalarsHom_naturality {M M' : DGRightModuleCat.{uR, uA, uM} hA}
    (ψ : M ⟶ M') :
    tensorBimoduleMap ((restrictScalars f).map ψ) (𝟙 N') ≫
        tensorRestrictScalarsHom f g M' φ hφA hφB @hφmem hφd =
      tensorRestrictScalarsHom f g M φ hφA hφB @hφmem hφd ≫
        (restrictScalars g).map (tensorBimoduleMap ψ (𝟙 N)) := by
  refine tensorBimoduleObj_hom_ext fun m n ↦ ?_
  -- Writing `e` for the restriction equivalences, both sides are `ψ (e m) ⊗ φ n`.
  apply (restrictScalarsEquiv g (tensorBimoduleObj M' N)).injective
  rw [comp_apply, comp_apply, tensorBimoduleMap_tmul, DGBimoduleCat.id_apply,
    restrictScalarsEquiv_tensorRestrictScalarsHom_tmul, restrictScalars_map_apply,
    restrictScalars_map_apply, restrictScalarsEquiv_tensorRestrictScalarsHom_tmul,
    tensorBimoduleMap_tmul, DGBimoduleCat.id_apply]

/-- The morphisms `f^*M ⊗_{A'} N' ⟶ g^*(M ⊗_A N)`, `m ⊗ n ↦ m ⊗ φ n`, as a natural transformation
`f^*(-) ⊗_{A'} N' ⟶ g^*((-) ⊗_A N)`, with components
`TauCeti.DGRightModuleCat.tensorRestrictScalarsHom`. -/
def tensorRestrictScalars :
    restrictScalars.{uR, uA', uA, uM} f ⋙ tensorBimoduleFunctor.flip.obj N' ⟶
      tensorBimoduleFunctor.flip.obj N ⋙ restrictScalars g where
  app M := tensorRestrictScalarsHom f g M φ hφA hφB @hφmem hφd
  naturality _ _ ψ := tensorRestrictScalarsHom_naturality f g φ hφA hφB @hφmem hφd ψ

@[simp]
theorem tensorRestrictScalars_app :
    (tensorRestrictScalars f g φ hφA hφB @hφmem hφd).app M =
      tensorRestrictScalarsHom f g M φ hφA hφB @hφmem hφd :=
  (rfl)

end TauCeti.DGRightModuleCat

end
