/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Morphisms out of tensor products of `𝒪_X`-modules

A morphism of `𝒪_X`-modules out of `M ⊗ N` or `M ⊗ (N ⊗ P)` is determined by its values on the pure
tensors of sections over a basis of opens of the scheme `X`, for example over the affine opens. The
modules are arbitrary: the germs of pure tensors generate every stalk of the tensor product, whether
or not pure tensors generate its sections.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.tensor_hom_ext_of_isBasis` and
  `AlgebraicGeometry.Scheme.Modules.tensor_hom_ext_of_isAffineOpen`: the statement for `M ⊗ N`, over
  a basis of opens and over the affine opens;
* `AlgebraicGeometry.Scheme.Modules.tensor_tensor_hom_ext_of_isBasis` and
  `AlgebraicGeometry.Scheme.Modules.tensor_tensor_hom_ext_of_isAffineOpen`: the same for
  `M ⊗ (N ⊗ P)`.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N P T : X.Modules}

/-- Tensoring with the germ of a section `m` of `M`, as an additive map `N_x → (M ⊗ N)_x`. -/
private noncomputable def germTensor (N : X.Modules) {x : X} {U : X.Opens} (hx : x ∈ U)
    (m : Γ(M, U)) : N.presheaf.stalk x →+ (M ⊗ N).presheaf.stalk x :=
  ((TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x).symm.toLinearMap ∘ₗ
    TensorProduct.mk _ _ _ (M.presheaf.germ U x hx m)).toAddMonoidHom

private lemma germTensor_germ {x : X} {U V : X.Opens} (hx : x ∈ U) (hxV : x ∈ V) (hVU : V ≤ U)
    (m : Γ(M, U)) (n : Γ(N, V)) :
    germTensor N hx m (N.presheaf.germ V x hxV n) =
      (M ⊗ N).presheaf.germ V x hxV (tmulRight M n (M.presheaf.map (homOfLE hVU).op m)) := by
  rw [germTensor, ← TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hVU) x hxV m,
    tmulRight_apply]
  exact TauCeti.SheafOfModules.tensorStalkEquivMonoidal_symm_tmul_germ X.sheaf M N x V hxV _ n

/-- A morphism out of a tensor product `M ⊗ N` of `𝒪_X`-modules is determined by its values on the
pure tensors of sections over a basis of opens. -/
theorem tensor_hom_ext_of_isBasis {ι : Type*} {B : ι → X.Opens}
    (hB : Opens.IsBasis (Set.range B)) {φ ψ : M ⊗ N ⟶ T}
    (h : ∀ (i : ι) (m : Γ(M, B i)) (n : Γ(N, B i)),
      φ.app (B i) (tmulRight M n m) = ψ.app (B i) (tmulRight M n m)) : φ = ψ := by
  refine hom_ext_of_stalkₗ fun x ↦ LinearMap.ext fun z ↦ ?_
  induction z using stalk_tensor_induction hB (Opens.mem_top x) with
  | tmul i hx _ m n => rw [Hom.stalkₗ_germ, Hom.stalkₗ_germ, h i]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- A morphism out of `M ⊗ (N ⊗ P)` is determined by its values on the pure tensors of sections over
a basis of opens. -/
theorem tensor_tensor_hom_ext_of_isBasis {ι : Type*} {B : ι → X.Opens}
    (hB : Opens.IsBasis (Set.range B)) {φ ψ : M ⊗ (N ⊗ P) ⟶ T}
    (h : ∀ (i : ι) (m : Γ(M, B i)) (n : Γ(N, B i)) (p : Γ(P, B i)),
      φ.app (B i) (tmulRight M (tmulRight N p n) m) =
        ψ.app (B i) (tmulRight M (tmulRight N p n) m)) : φ = ψ := by
  refine hom_ext_of_stalkₗ fun x ↦ LinearMap.ext fun z ↦ ?_
  induction z using stalk_tensor_induction hB (Opens.mem_top x) with
  | tmul i hx _ m t =>
    -- Fix the germ of `m` and prove the claim for every element of the stalk of `N ⊗ P`.
    have H (z) : φ.stalkₗ x (germTensor (N ⊗ P) hx m z) =
        ψ.stalkₗ x (germTensor (N ⊗ P) hx m z) := by
      induction z using stalk_tensor_induction hB hx with
      | tmul j hxj hji n p =>
        rw [germTensor_germ hx hxj hji, Hom.stalkₗ_germ, Hom.stalkₗ_germ, h j]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    simpa [germTensor_germ hx hx le_rfl] using H ((N ⊗ P).presheaf.germ (B i) x hx t)
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- A morphism out of a tensor product `M ⊗ N` of `𝒪_X`-modules is determined by its values on the
pure tensors of sections over the affine opens. -/
theorem tensor_hom_ext_of_isAffineOpen {φ ψ : M ⊗ N ⟶ T}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ (m : Γ(M, U)) (n : Γ(N, U)),
      φ.app U (tmulRight M n m) = ψ.app U (tmulRight M n m)) : φ = ψ :=
  tensor_hom_ext_of_isBasis X.isBasis_range_affineOpens fun U ↦ h U.val U.property

/-- A morphism out of `M ⊗ (N ⊗ P)` is determined by its values on the pure tensors of sections over
the affine opens. -/
theorem tensor_tensor_hom_ext_of_isAffineOpen {φ ψ : M ⊗ (N ⊗ P) ⟶ T}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)),
      φ.app U (tmulRight M (tmulRight N p n) m) = ψ.app U (tmulRight M (tmulRight N p n) m)) :
    φ = ψ :=
  tensor_tensor_hom_ext_of_isBasis X.isBasis_range_affineOpens fun U ↦ h U.val U.property

end AlgebraicGeometry.Scheme.Modules
