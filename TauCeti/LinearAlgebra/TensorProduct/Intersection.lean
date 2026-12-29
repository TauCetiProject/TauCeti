/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor products of submodules as intersections

Let `P ≤ M` and `Q ≤ N` be submodules. Inside `M ⊗[R] N` the image of `P ⊗[R] Q` is always
contained in both the image of `M ⊗[R] Q` and the image of `P ⊗[R] N`. Over a field the three
images satisfy

```text
P ⊗ Q = (M ⊗ Q) ∩ (P ⊗ N),
```

and the same holds over any commutative ring as soon as `M ⧸ P` is flat, or more generally
whenever `(M ⧸ P) ⊗[R] Q → (M ⧸ P) ⊗[R] N` is injective. This is the step that upgrades a
submodule of a coalgebra whose comultiplication lands in both one-sided tensor products to a
subcoalgebra.

For linear maps `f : M → M'` and `g : N → N'` the same identity computes a common kernel: when the
modules involved are flat, the kernel of `f ⊗ 1` is the image of `ker f ⊗ N` and the kernel of
`1 ⊗ g` is the image of `M ⊗ ker g`, so

```text
ker (f ⊗ 1) ∩ ker (1 ⊗ g) = ker f ⊗ ker g.
```

Over a field this gives the dimension of the common kernel as the product of the dimensions of
`ker f` and `ker g`.

## Main results

* `Submodule.range_map_subtype_subtype`: the image of `P ⊗[R] Q` in `M ⊗[R] N` is the
  intersection of the images of `M ⊗[R] Q` and `P ⊗[R] N`, when `(M ⧸ P) ⊗[R] Q → (M ⧸ P) ⊗[R] N`
  is injective, for instance when `M ⧸ P` is flat.
* `LinearMap.ker_rTensor_inf_ker_lTensor`: the common kernel of `f ⊗ 1` and `1 ⊗ g` is the image
  of `ker f ⊗[R] ker g`, when `M`, `N` and `M ⧸ ker f` are flat.
* `LinearMap.finrank_ker_rTensor_inf_ker_lTensor`: over a field, its dimension is
  `dim ker f * dim ker g`.

## References

* [N. Bourbaki, *Algebra I, Chapters 1-3*][bourbaki1989], Chapter II, §3, n°7, for the
  corresponding statement for vector spaces.
-/

public section

open TensorProduct LinearMap

namespace Submodule

universe u v w

variable {R : Type u} {M : Type v} {N : Type w}
variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- If `(M ⧸ P) ⊗[R] Q → (M ⧸ P) ⊗[R] N` is injective, the image of `P ⊗[R] Q` in `M ⊗[R] N` is
the intersection of the images of `M ⊗[R] Q` and `P ⊗[R] N`. The injectivity holds for instance
when `M ⧸ P` is flat (so for all submodules over a field), or when `Q` is a direct summand of `N`.
-/
theorem range_map_subtype_subtype (P : Submodule R M) (Q : Submodule R N)
    (hPQ : Function.Injective (Q.subtype.lTensor (M ⧸ P))) :
    range (TensorProduct.map P.subtype Q.subtype) =
      range (Q.subtype.lTensor M) ⊓ range (P.subtype.rTensor N) := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · rw [← lTensor_comp_rTensor]
    exact range_comp_le_range _ _
  · rw [← rTensor_comp_lTensor]
    exact range_comp_le_range _ _
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  -- The image of `y` dies in `(M ⧸ P) ⊗ N`, hence by injectivity already in `(M ⧸ P) ⊗ Q`, so
  -- `y` comes from `P ⊗ Q` by right exactness.
  have hzero : Q.subtype.lTensor (M ⧸ P) (P.mkQ.rTensor Q y) = 0 := by
    rw [LinearMap.lTensor_rTensor_comm]
    exact (rTensor_exact N (exact_subtype_mkQ P) P.mkQ_surjective _).mpr hy
  obtain ⟨z, rfl⟩ := (rTensor_exact Q (exact_subtype_mkQ P) P.mkQ_surjective y).mp
    ((map_eq_zero_iff _ hPQ).mp hzero)
  exact ⟨z, by rw [← lTensor_comp_rTensor, comp_apply]⟩

end Submodule

namespace LinearMap

variable {R : Type*} {M M' N N' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

/-- The common kernel of `f ⊗ 1` and `1 ⊗ g` is the image of `ker f ⊗[R] ker g`, when `M`, `N`
and `M ⧸ ker f` are flat; over a field every module is flat. -/
theorem ker_rTensor_inf_ker_lTensor (f : M →ₗ[R] M') (g : N →ₗ[R] N') [Module.Flat R M]
    [Module.Flat R N] [Module.Flat R (M ⧸ ker f)] :
    ker (f.rTensor N) ⊓ ker (g.lTensor M) =
      range (TensorProduct.map (ker f).subtype (ker g).subtype) := by
  rw [Submodule.range_map_subtype_subtype _ _
      (Module.Flat.lTensor_preserves_injective_linearMap _ (ker g).injective_subtype),
    (Module.Flat.rTensor_exact N f.exact_subtype_ker_map).linearMap_ker_eq,
    (Module.Flat.lTensor_exact M g.exact_subtype_ker_map).linearMap_ker_eq, inf_comm]

/-- Over a field, the common kernel of `f ⊗ 1` and `1 ⊗ g` has dimension
`dim ker f * dim ker g`. -/
theorem finrank_ker_rTensor_inf_ker_lTensor {K M M' N N' : Type*} [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup M'] [Module K M'] [AddCommGroup N] [Module K N] [AddCommGroup N']
    [Module K N'] (f : M →ₗ[K] M') (g : N →ₗ[K] N') :
    Module.finrank K ↥(ker (f.rTensor N) ⊓ ker (g.lTensor M)) =
      Module.finrank K (ker f) * Module.finrank K (ker g) := by
  rw [ker_rTensor_inf_ker_lTensor, finrank_range_of_inj (TensorProduct.map_injective_of_flat_flat
    _ _ (ker f).injective_subtype (ker g).injective_subtype), Module.finrank_tensorProduct]

end LinearMap
