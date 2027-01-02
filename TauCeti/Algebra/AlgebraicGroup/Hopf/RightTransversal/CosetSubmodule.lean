/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.RightTransversal
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.TensorProduct.Pi.Range

/-!
# Functions with prescribed restrictions to the translates of a subgroup

Let `N → L` be a homomorphism from an affine monoid scheme to an affine group scheme over `R`, with
coordinate rings `D` and `C`, let `f : C → D` be the restriction of functions, and let `s i` be a
family of `R`-points of `L`. For a submodule `S` of `D` let `f.cosetSubmodule s S` be the submodule
of all functions `x` on `L` such that the function `n ↦ x (n * s i)` on `N` lies in `S` for all `i`.
If the points `s i` are a right transversal of `N` in `L` (`BialgHom.IsRightTransversal`), then this
module is the product of copies of `S` indexed by the `i`.

## Main definitions

* `BialgHom.cosetSubmodule`: the submodule of `C` given by `S`.
* `BialgHom.IsRightTransversal.cosetSubmoduleEquiv`: it is isomorphic to `ι → S`.
* `BialgHom.IsRightTransversal.cosetSubmoduleRetraction`: a retraction onto it, given by a
  retraction onto `S`.

## Main results

* `BialgHom.exists_fg_le_cosetSubmodule`: every finitely generated submodule of `C` lies in
  `f.cosetSubmodule s S` for a finitely generated `S`.
* `BialgHom.IsRightTransversal.mem_range_map_subtype_cosetSubmodule_iff_forall_lTensor`,
  `BialgHom.IsRightTransversal.mem_range_map_subtype_cosetSubmodule_iff_forall_rTensor`: a
  function on `L` with values in a module comes from `f.cosetSubmodule s S` if and only if its
  restrictions to the `N * s i` come from `S`, for a finite right transversal `s i`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.6 and I.3.
-/

public section

open Coalgebra TensorProduct WithConv TauCeti

namespace BialgHom

variable {R C D ι : Type*} [CommSemiring R] [CommSemiring C] [HopfAlgebra R C] [CommSemiring D]
  [Bialgebra R D]

/-- The functions `x` on `L` such that the function `n ↦ x (n * s i)` on `N` lies in `S` for all
`i`. Here `f : C → D` is the restriction of functions from `L` to `N`. -/
noncomputable def cosetSubmodule (f : C →ₐc[R] D) (s : ι → WithConv (C →ₐ[R] R))
    (S : Submodule R D) : Submodule R C :=
  ⨅ i, S.comap (f.restrictMulRight (s i)).toLinearMap

variable {f : C →ₐc[R] D} {s : ι → WithConv (C →ₐ[R] R)} {S T : Submodule R D}

/-- The defining property of `cosetSubmodule`. -/
@[simp]
theorem mem_cosetSubmodule {x : C} :
    x ∈ f.cosetSubmodule s S ↔ ∀ i, f.restrictMulRight (s i) x ∈ S := by
  simp [cosetSubmodule]

/-- The submodule `f.cosetSubmodule s S` is monotone in `S`. -/
theorem cosetSubmodule_mono (h : S ≤ T) : f.cosetSubmodule s S ≤ f.cosetSubmodule s T :=
  fun _ hx ↦ mem_cosetSubmodule.mpr fun i ↦ h (mem_cosetSubmodule.mp hx i)

/-- All functions on `L` restrict to functions on the translates of `N`. -/
@[simp]
theorem cosetSubmodule_top : f.cosetSubmodule s ⊤ = ⊤ := by
  ext
  simp

variable (f s) in
/-- Every finitely generated module of functions on `L` lies in `f.cosetSubmodule s S` for a
finitely generated `S`, since its translates lie in one finitely generated module. -/
theorem exists_fg_le_cosetSubmodule {N : Submodule R C} (hN : N.FG) :
    ∃ S : Submodule R D, S.FG ∧ N ≤ f.cosetSubmodule s S := by
  obtain ⟨t, rfl⟩ := hN
  obtain ⟨M, hM, ht⟩ := exists_finite_submodule_left_of_setFinite (comul (R := R) '' (t : Set C))
    (t.finite_toSet.image _)
  refine ⟨M.map (f : C →ₐ[R] D).toLinearMap, (Module.Finite.iff_fg.mp hM).map _,
    Submodule.span_le.mpr fun x hx ↦ mem_cosetSubmodule.mpr fun i ↦ ?_⟩
  obtain ⟨y, hy⟩ := ht ⟨x, hx, rfl⟩
  rw [f.restrictMulRight_apply, HopfAlgebra.rightTranslationAlgHom_apply_eq_tensorComponent, ← hy,
    LinearMap.tensorComponent_rTensor]
  exact Submodule.mem_map_of_mem (SetLike.coe_mem _)

namespace IsRightTransversal

variable (hs : f.IsRightTransversal s)

variable (S) in
/-- If the points `s i` are a right transversal of `N` in `L`, then `f.cosetSubmodule s S` is the
module of families of elements of `S` indexed by `ι`. -/
noncomputable def cosetSubmoduleEquiv : f.cosetSubmodule s S ≃ₗ[R] (ι → S) :=
  hs.algEquiv.toLinearEquiv.ofSubmodules _ (Submodule.pi Set.univ fun _ ↦ S)
    (Submodule.map_equiv_eq_iff.mpr fun x ↦ by simp [Submodule.mem_pi]) ≪≫ₗ
      Submodule.piEquiv fun _ ↦ S

/-- The component of `cosetSubmoduleEquiv` at `i` is `n ↦ x (n * s i)`. -/
@[simp]
theorem coe_cosetSubmoduleEquiv_apply (x : f.cosetSubmodule s S) (i : ι) :
    (hs.cosetSubmoduleEquiv S x i : D) = f.restrictMulRight (s i) x := by
  simp [cosetSubmoduleEquiv]

/-- The function on `L` with components `y i` is `n * s i ↦ y i n`. -/
@[simp]
theorem coe_cosetSubmoduleEquiv_symm_apply (y : ι → S) :
    ((hs.cosetSubmoduleEquiv S).symm y : C) = hs.algEquiv.symm fun i ↦ (y i : D) := by
  simp [cosetSubmoduleEquiv]

/-- The linear map from the functions on `L` to `f.cosetSubmodule s S` which applies `r : D → S` to
the restriction of a function to each translate `N * s i`. It is a retraction if `r` is one, see
`cosetSubmoduleRetraction_apply_coe`. -/
noncomputable def cosetSubmoduleRetraction (r : D →ₗ[R] S) : C →ₗ[R] f.cosetSubmodule s S :=
  (hs.cosetSubmoduleEquiv S).symm.toLinearMap ∘ₗ r.compLeft ι ∘ₗ hs.algEquiv.toLinearMap

/-- The restriction of the projection of `x` to `N * s i` is the projection of the restriction
of `x`. -/
@[simp]
theorem restrictMulRight_cosetSubmoduleRetraction (r : D →ₗ[R] S) (x : C) (i : ι) :
    f.restrictMulRight (s i) (hs.cosetSubmoduleRetraction r x) =
      r (f.restrictMulRight (s i) x) := by
  simp [cosetSubmoduleRetraction]

/-- The map `cosetSubmoduleRetraction` is a retraction if `r` is one. -/
theorem cosetSubmoduleRetraction_apply_coe {r : D →ₗ[R] S} (hr : ∀ y : S, r y = y)
    (x : f.cosetSubmodule s S) : hs.cosetSubmoduleRetraction r x = x :=
  Subtype.ext <| hs.algEquiv.injective <| funext fun i ↦ by
    simpa using congrArg Subtype.val (hr ⟨_, mem_cosetSubmodule.mp x.property i⟩)

section Tensor

variable [Finite ι] {X X' : Type*} [AddCommMonoid X] [Module R X] [AddCommMonoid X'] [Module R X']

include hs in
/-- Let the right transversal `s i` be finite. An element of `X ⊗ C`, that is, a function on `L`
with values in `X`, lies in the image of `X' ⊗ f.cosetSubmodule s S`, for a linear map
`p : X' → X`, if and only if its restrictions to all `N * s i` lie in the image of `X' ⊗ S`. -/
theorem mem_range_map_subtype_cosetSubmodule_iff_forall_lTensor (p : X' →ₗ[R] X) {t : X ⊗[R] C} :
    t ∈ LinearMap.range (map p (f.cosetSubmodule s S).subtype) ↔
      ∀ i, (f.restrictMulRight (s i)).toLinearMap.lTensor X t ∈
        LinearMap.range (map p S.subtype) := by
  simp_rw [← hs.proj_comp_toLinearMap_algEquiv, ← AlgEquiv.toLinearEquiv_toLinearMap]
  exact mem_range_map_iff_forall_lTensor_proj (hs.cosetSubmoduleEquiv S) hs.algEquiv.toLinearEquiv
    (fun x i ↦ by simp) p

include hs in
/-- The criterion `mem_range_map_subtype_cosetSubmodule_iff_forall_lTensor` for the other order of
the factors. -/
theorem mem_range_map_subtype_cosetSubmodule_iff_forall_rTensor (p : X' →ₗ[R] X) {t : C ⊗[R] X} :
    t ∈ LinearMap.range (map (f.cosetSubmodule s S).subtype p) ↔
      ∀ i, (f.restrictMulRight (s i)).toLinearMap.rTensor X t ∈
        LinearMap.range (map S.subtype p) := by
  simp_rw [← hs.proj_comp_toLinearMap_algEquiv, ← AlgEquiv.toLinearEquiv_toLinearMap]
  exact mem_range_map_iff_forall_rTensor_proj (hs.cosetSubmoduleEquiv S) hs.algEquiv.toLinearEquiv
    (fun x i ↦ by simp) p

end Tensor

end IsRightTransversal

end BialgHom
