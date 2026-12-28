/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.BilinearImage
public import TauCeti.LinearAlgebra.TensorProduct.Submodule.Image
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.LinearAlgebra.Dual.Lattice
public import TauCeti.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Tensor products of full lattices

For full `R`-lattices `L ⊆ V` and `M ⊆ W` over a localization `K`, their tensor lattice
is the existing bilinear image
`Submodule.map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M`.
It is a full lattice in `V ⊗[K] W`. If `L` is free and full, its abstract tensor product
with any submodule `M` embeds in the ambient tensor product and is isomorphic to this image.
The image is free when `M` is also free. Thus the embedded lattice retains the tensor product
of the integral modules, rather than merely its rank. This is needed for tensor operations on
vector spaces with period lattices.

The tensor lattice is spanned by the tensor products of the ambient bases extended from lattice
bases. Taking integral duals commutes with forming tensor lattices: the integral dual of the
tensor lattice of two free full lattices is the image of the tensor lattice of their integral
duals under `TensorProduct.dualDistrib` (`Submodule.dualLattice_map₂_tensorProductMk`).

The tensor map `Submodule.tensorProductMap` and its range formula `Submodule.range_tensorProductMap`
use Mathlib's `TensorProduct.map₂_eq_range_lift_comp_mapIncl`. The embedding uses
`Submodule.isBaseChange_subtype` and `TensorProduct.cancelBaseChangeLeft`, with flatness of free
modules. Fullness uses Mathlib's `Submodule.FG.map₂` and `LinearIndependent.localization`. No
additional lattice structure is introduced.
-/

public section

open Module TensorProduct

namespace Submodule

variable {R K V W : Type*} [CommRing R]

section CommRing

variable [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]

/-- The tensor product of a free full lattice and any submodule embeds in the tensor product
of the ambient modules. -/
theorem tensorProductMap_injective (L : Submodule R V) (M : Submodule R W)
    [L.IsFullLattice K] [Module.Free R L] :
    Function.Injective (L.tensorProductMap (K := K) M) := by
  let e : L ⊗[R] W ≃ₗ[R] V ⊗[K] W :=
    (TensorProduct.cancelBaseChangeLeft R K L W).symm.trans
      (((L.isBaseChange_subtype (K := K)).equiv.rTensor W).restrictScalars R)
  have h : L.tensorProductMap (K := K) M = e.toLinearMap.comp (M.subtype.lTensor L) := by
    ext x y
    simp [e, IsBaseChange.equiv_tmul]
  rw [h]
  exact e.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap M.subtype M.injective_subtype)

/-- The abstract tensor product of a free full lattice and any submodule is canonically
isomorphic to their bilinear image in the ambient tensor product. -/
noncomputable def tensorProductEquiv (L : Submodule R V) (M : Submodule R W)
    [L.IsFullLattice K] [Module.Free R L] :
    L ⊗[R] M ≃ₗ[R] map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M :=
  L.tensorProductEquivOfInjective M (L.tensorProductMap_injective M)

/-- The tensor-lattice equivalence agrees with the ambient tensor map. -/
@[simp]
theorem coe_tensorProductEquiv_apply (L : Submodule R V) (M : Submodule R W)
    [L.IsFullLattice K] [Module.Free R L]
    (z : L ⊗[R] M) :
    (L.tensorProductEquiv (K := K) M z : V ⊗[K] W) = L.tensorProductMap M z := by
  simp [tensorProductEquiv]

/-- The tensor-lattice equivalence sends a pure tensor to its ambient realization. -/
@[simp]
theorem tensorProductEquiv_tmul (L : Submodule R V) (M : Submodule R W)
    [L.IsFullLattice K] [Module.Free R L] (x : L) (y : M) :
    L.tensorProductEquiv (K := K) M (x ⊗ₜ[R] y) =
      ⟨(x : V) ⊗ₜ[K] (y : W), apply_mem_map₂ _ x.property y.property⟩ :=
  tensorProductEquivOfInjective_tmul ..

/-- The inverse tensor-lattice equivalence recovers a pure integral tensor from its
ambient realization. -/
@[simp]
theorem tensorProductEquiv_symm_tmul (L : Submodule R V) (M : Submodule R W)
    [L.IsFullLattice K] [Module.Free R L]
    (x : L) (y : M) :
    (L.tensorProductEquiv (K := K) M).symm
      ⟨(x : V) ⊗ₜ[K] (y : W), apply_mem_map₂ _ x.property y.property⟩ = x ⊗ₜ[R] y :=
  tensorProductEquivOfInjective_symm_tmul ..

section Naturality

variable {X Y : Type*}
  [AddCommGroup X] [Module K X] [Module R X] [IsScalarTower R K X]
  [AddCommGroup Y] [Module K Y] [Module R Y] [IsScalarTower R K Y]
  {L : Submodule R V} {M : Submodule R W} {N : Submodule R X} {P : Submodule R Y}

/-- The tensor image equivalence intertwines the restricted ambient tensor map with
the tensor product of the restrictions. -/
theorem restrict_map_comp_tensorProductEquiv [L.IsFullLattice K] [Module.Free R L]
    [N.IsFullLattice K] [Module.Free R N] {f : V →ₗ[K] X} {g : W →ₗ[K] Y}
    (hf : ∀ x ∈ L, f x ∈ N) (hg : ∀ y ∈ M, g y ∈ P) :
    ((TensorProduct.map f g).restrictScalars R).restrict (map_mem_map₂_tensorProductMk hf hg) ∘ₗ
        (L.tensorProductEquiv (K := K) M).toLinearMap =
      (N.tensorProductEquiv (K := K) P).toLinearMap ∘ₗ
        TensorProduct.map ((f.restrictScalars R).restrict hf)
          ((g.restrictScalars R).restrict hg) := by
  refine TensorProduct.ext' fun x y ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorProductEquiv_tmul,
    TensorProduct.map_tmul]
  -- The membership proofs are stated for the ambient maps before restricting scalars.
  erw [LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply]
  simp only [LinearMap.restrictScalars_apply, TensorProduct.map_tmul]

variable {f : V →ₗ[K] W} {g : W →ₗ[K] X}

/-- Left tensoring a right exact sequence of submodules by a free full lattice
preserves exactness on the tensor images. -/
theorem exact_restrict_lTensor (P : Submodule R Y) [P.IsFullLattice K] [Module.Free R P]
    (hf : ∀ x ∈ L, f x ∈ M) (hg : ∀ y ∈ M, g y ∈ N)
    (h : Function.Exact ((f.restrictScalars R).restrict hf) ((g.restrictScalars R).restrict hg))
    (hs : Function.Surjective ((g.restrictScalars R).restrict hg)) :
    let hi : ∀ x ∈ P, (LinearMap.id : Y →ₗ[K] Y) x ∈ P := fun _ hx ↦ hx
    Function.Exact
      ((f.lTensor Y).restrictScalars R |>.restrict (map_mem_map₂_tensorProductMk hi hf))
      ((g.lTensor Y).restrictScalars R |>.restrict (map_mem_map₂_tensorProductMk hi hg)) := by
  intro hi
  have hid : ((LinearMap.id : Y →ₗ[K] Y).restrictScalars R).restrict hi = LinearMap.id := (rfl)
  have h₁ := restrict_map_comp_tensorProductEquiv hi hf
  have h₂ := restrict_map_comp_tensorProductEquiv hi hg
  simp only [hid, ← LinearMap.lTensor_def] at h₁ h₂
  exact Function.Exact.of_ladder_linearEquiv_of_exact h₁ h₂ (lTensor_exact P h hs)

/-- Right tensoring a right exact sequence of free full lattices by any submodule
preserves exactness on the tensor images. -/
theorem exact_restrict_rTensor (P : Submodule R Y) [L.IsFullLattice K] [Module.Free R L]
    [M.IsFullLattice K] [Module.Free R M] [N.IsFullLattice K] [Module.Free R N]
    (hf : ∀ x ∈ L, f x ∈ M) (hg : ∀ y ∈ M, g y ∈ N)
    (h : Function.Exact ((f.restrictScalars R).restrict hf) ((g.restrictScalars R).restrict hg))
    (hs : Function.Surjective ((g.restrictScalars R).restrict hg)) :
    let hi : ∀ x ∈ P, (LinearMap.id : Y →ₗ[K] Y) x ∈ P := fun _ hx ↦ hx
    Function.Exact
      ((f.rTensor Y).restrictScalars R |>.restrict (map_mem_map₂_tensorProductMk hf hi))
      ((g.rTensor Y).restrictScalars R |>.restrict (map_mem_map₂_tensorProductMk hg hi)) := by
  intro hi
  have hid : ((LinearMap.id : Y →ₗ[K] Y).restrictScalars R).restrict hi = LinearMap.id := (rfl)
  have h₁ := restrict_map_comp_tensorProductEquiv hf hi
  have h₂ := restrict_map_comp_tensorProductEquiv hg hi
  simp only [hid, ← LinearMap.rTensor_def] at h₁ h₂
  exact Function.Exact.of_ladder_linearEquiv_of_exact h₁ h₂ (rTensor_exact P h hs)

end Naturality

/-- The tensor image of a free full lattice and a free submodule is free,
without a PID hypothesis. -/
instance free_map₂_tensorProductMk (L : Submodule R V) (M : Submodule R W)
    [L.IsFullLattice K] [Module.Free R L] [Module.Free R M] :
    Module.Free R (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M) :=
  L.free_map₂_tensorProductMk_of_injective M (L.tensorProductMap_injective M)

/-- The bilinear image of two full lattices is a full lattice in the tensor product
over a localization. Freeness of the lattices is not needed for fullness. -/
theorem isFullLattice_map₂_tensorProductMk_of_isLocalization
    (L : Submodule R V) (M : Submodule R W) (S : Submonoid R) [IsLocalization S K]
    [L.IsFullLattice K] [M.IsFullLattice K] :
    (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M).IsFullLattice K where
  fg := (IsLattice.fg K L).map₂ _ (IsLattice.fg K M)
  linearIndepOn _ _ h := h.localization K S
  span_eq_top :=
    span_map₂_tensorProductMk_eq_top IsFullLattice.span_eq_top IsFullLattice.span_eq_top

/-- The tensor lattice of two full lattices is the `R`-span of the tensor products of the
ambient bases extended from lattice bases. -/
theorem _root_.Module.Basis.map₂_tensorProductMk_eq_span_range_tensorProduct {ι κ : Type*}
    {L : Submodule R V} {M : Submodule R W} [L.IsFullLattice K] [M.IsFullLattice K]
    (b : Basis ι R L) (c : Basis κ R M) :
    map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M =
      span R (Set.range ((b.extendOfIsFullLattice K).tensorProduct
        (c.extendOfIsFullLattice K))) := by
  conv_lhs => rw [← b.span_range_extendOfIsFullLattice (K := K),
    ← c.span_range_extendOfIsFullLattice (K := K), map₂_span_span]
  congr 1
  ext x
  simp [Set.mem_image2, Basis.tensorProduct_apply']

/-- The integral dual of the tensor lattice of two free full lattices is the tensor lattice of
their integral duals, embedded in the dual of the tensor product by
`TensorProduct.dualDistrib`. -/
theorem dualLattice_map₂_tensorProductMk (L : Submodule R V) (M : Submodule R W)
    [L.IsFullLattice K] [M.IsFullLattice K] [Module.Free R L] [Module.Free R M] :
    (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M).dualLattice K =
      (map₂ ((TensorProduct.mk K (Dual K V) (Dual K W)).restrictScalars₁₂ R R)
        (L.dualLattice K) (M.dualLattice K)).map
          ((TensorProduct.dualDistrib K V W).restrictScalars R) := by
  classical
  have := IsLattice.finite K L
  have := IsLattice.finite K M
  let b := Module.Free.chooseBasis R L
  let c := Module.Free.chooseBasis R M
  rw [b.map₂_tensorProductMk_eq_span_range_tensorProduct c, Basis.dualLattice_span,
    b.dualLattice_eq_span_range_dualBasis, c.dualLattice_eq_span_range_dualBasis, map₂_span_span,
    map_span]
  congr 1
  ext φ
  simp only [Set.mem_range, Set.mem_image, Set.mem_image2, Prod.exists,
    Basis.dualBasis_tensorProduct_apply]
  aesop

end CommRing

section Field

variable [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]

/-- Over the fraction field, the tensor image of full lattices is a full lattice. -/
instance isFullLattice_map₂_tensorProductMk
    (L : Submodule R V) (M : Submodule R W) [L.IsFullLattice K] [M.IsFullLattice K] :
    (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L M).IsFullLattice K :=
  isFullLattice_map₂_tensorProductMk_of_isLocalization L M (nonZeroDivisors R)

end Field

end Submodule
