/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.RingTheory.FiniteType.Tensor.PointSeparation

/-!
# Functoriality of the base-point action in the comodule

Morphisms of right `H`-comodules intertwine the action `TauCeti.Comodule.basePointsRepresentation`
of base-valued points (`TauCeti.Comodule.Hom.comp_basePointsRepresentation` and
`TauCeti.Comodule.Hom.map_basePointsRepresentation`), as well as the scalar-extended automorphism
action `TauCeti.Comodule.pointsAction` (`TauCeti.Comodule.Hom.baseChange_pointsAction`). Hence they
preserve the eigenvectors of a base-valued point
(`TauCeti.Comodule.Hom.map_mem_eigenspace_basePointsRepresentation`), and injective morphisms also
reflect them (`TauCeti.Comodule.Hom.map_mem_eigenspace_basePointsRepresentation_iff`). Applied
to the two projections of a direct sum, base-valued points act componentwise on it
(`TauCeti.Comodule.basePointsRepresentation_prod`). Applied to the inclusion of a subcomodule over a
flat Hopf algebra, the induced base-point action on the subcomodule agrees with the ambient action
(`TauCeti.Subcomodule.coe_basePointsRepresentation`).

Over an algebraically closed field the base-valued points of a reduced affine group of finite type
detect the morphisms of comodules (`LinearMap.map_coact_iff_map_basePointsRepresentation`) and the
comodule structure (`TauCeti.Comodule.ext_of_basePointsRepresentation_eq`).

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §4.a.
-/

public section

open scoped TensorProduct
open WithConv

namespace TauCeti

universe u v w x y

namespace Comodule.Hom

variable {R : Type u} {H : Type v} {M : Type w} {N : Type x} {A : Type y}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [AddCommMonoid N] [Module R N] [Comodule R H N]

/-- Scalar extension of a comodule morphism intertwines the group action `pointsAction`. -/
theorem baseChange_pointsAction [CommSemiring A] [Algebra R A]
    (f : Hom R H M N) (g : WithConv (H →ₐ[R] A)) (z : A ⊗[R] M) :
    f.toLinearMap.baseChange A (pointsAction M g z) =
      pointsAction N g (f.toLinearMap.baseChange A z) := by
  have h := LinearMap.congr_fun (baseChange_comp_endOfPoint f g.ofConv) z
  simpa only [LinearMap.comp_apply, ← LinearEquiv.coe_toLinearMap, pointsAction_toLinearMap] using h

/-- A comodule morphism intertwines the representations of base-valued points on its source and
target. -/
theorem comp_basePointsRepresentation (f : Hom R H M N) (g : WithConv (H →ₐ[R] R)) :
    f.toLinearMap ∘ₗ basePointsRepresentation (H := H) M g =
      basePointsRepresentation (H := H) N g ∘ₗ f.toLinearMap := by
  ext m
  have h := LinearMap.congr_fun (baseChange_comp_endOfPoint (A := R) f g.ofConv) (1 ⊗ₜ[R] m)
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, endOfPoint_tmul, one_smul,
    endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation] at h
  simpa using congrArg (TensorProduct.lid R N) h

/-- A comodule morphism commutes with the action of every base-valued point. -/
@[simp]
theorem map_basePointsRepresentation (f : Hom R H M N) (g : WithConv (H →ₐ[R] R)) (m : M) :
    f (basePointsRepresentation (H := H) M g m) = basePointsRepresentation (H := H) N g (f m) :=
  LinearMap.congr_fun (f.comp_basePointsRepresentation g) m

section Eigenspace

variable {R : Type u} {H : Type v} {M : Type w} {N : Type x}
variable [CommRing R] [Semiring H] [HopfAlgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M]
variable [AddCommGroup N] [Module R N] [Comodule R H N]

/-- A comodule morphism maps the eigenspace of a base-valued point at `μ` on its source into the
eigenspace at `μ` on its target. -/
theorem map_mem_eigenspace_basePointsRepresentation (f : Hom R H M N) {g : WithConv (H →ₐ[R] R)}
    {μ : R} {m : M} (hm : m ∈ (basePointsRepresentation (H := H) M g).eigenspace μ) :
    f m ∈ (basePointsRepresentation (H := H) N g).eigenspace μ :=
  Module.End.mapsTo_genEigenspace_of_comp f.toLinearMap
    (f.comp_basePointsRepresentation g).symm μ 1 hm

/-- An injective comodule morphism preserves and reflects the eigenvectors of a base-valued
point. -/
theorem map_mem_eigenspace_basePointsRepresentation_iff {f : Hom R H M N}
    (hf : Function.Injective f) {g : WithConv (H →ₐ[R] R)} {μ : R} {m : M} :
    f m ∈ (basePointsRepresentation (H := H) N g).eigenspace μ ↔
      m ∈ (basePointsRepresentation (H := H) M g).eigenspace μ := by
  rw [Module.End.eigenspace, Module.End.eigenspace, genEigenspace_eq_comap_of_intertwine
    (e := f.toLinearMap) hf (f.map_basePointsRepresentation g) μ 1,
    Submodule.mem_comap, coe_toLinearMap]

end Eigenspace

end Comodule.Hom

namespace Comodule

variable {R : Type u} {H : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [AddCommMonoid N] [Module R N] [Comodule R H N]

/-- A base-valued point acts componentwise on the direct-sum comodule `M × N`. -/
theorem basePointsRepresentation_prod (g : WithConv (H →ₐ[R] R)) :
    letI : Comodule R H (M × N) := Prod
    basePointsRepresentation (H := H) (M × N) g =
      (basePointsRepresentation (H := H) M g).prodMap (basePointsRepresentation (H := H) N g) := by
  let _ : Comodule R H (M × N) := Prod
  refine LinearMap.ext fun p ↦ _root_.Prod.ext ?_ ?_
  · simpa only [prodFst_apply, LinearMap.prodMap_apply] using
      (prodFst (R := R) (C := H) (M := M) (N := N)).map_basePointsRepresentation g p
  · simpa only [prodSnd_apply, LinearMap.prodMap_apply] using
      (prodSnd (R := R) (C := H) (M := M) (N := N)).map_basePointsRepresentation g p

end Comodule

namespace Subcomodule

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Module.Flat R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]

/-- Over a flat Hopf algebra, the base-point action on a subcomodule agrees with the ambient
base-point action upon coercion to the ambient module. -/
@[simp]
theorem coe_basePointsRepresentation (S : Subcomodule R H M)
    (g : WithConv (H →ₐ[R] R)) (x : S) :
    (Comodule.basePointsRepresentation (H := H) S g x : M) =
      Comodule.basePointsRepresentation (H := H) M g x := by
  simpa only [subtype_apply] using (S.subtype.map_basePointsRepresentation g x)

/-- Acting by a base-valued point on a bundled element of a subcomodule acts on its underlying
vector. -/
@[simp]
theorem basePointsRepresentation_mk (S : Subcomodule R H M)
    (g : WithConv (H →ₐ[R] R)) (m : M) (hm : m ∈ S) :
    Comodule.basePointsRepresentation (H := H) S g ⟨m, hm⟩ =
      ⟨Comodule.basePointsRepresentation (H := H) M g m,
        Comodule.basePointsRepresentation_mem S g hm⟩ :=
  Subtype.ext (S.coe_basePointsRepresentation g ⟨m, hm⟩)

end Subcomodule

end TauCeti

namespace LinearMap

open TauCeti

variable {k H M N : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [AddCommGroup M] [Module k M] [Comodule k H M]
  [AddCommGroup N] [Module k N] [Comodule k H N]

/-- **Points detect comodule morphisms.** Over an algebraically closed field, a linear map between
representations of a reduced affine group of finite type is a morphism of comodules exactly when
it commutes with the action of each base-valued point. -/
theorem map_coact_iff_map_basePointsRepresentation (f : M →ₗ[k] N) :
    TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H) =
        Comodule.coact (R := k) (C := H) ∘ₗ f ↔
      ∀ (g : WithConv (H →ₐ[k] k)) (m : M),
        f (Comodule.basePointsRepresentation (H := H) M g m) =
          Comodule.basePointsRepresentation (H := H) N g (f m) := by
  refine ⟨fun h ↦ Comodule.Hom.map_basePointsRepresentation ⟨f, h⟩, fun h ↦ ?_⟩
  refine LinearMap.ext fun m ↦ sub_eq_zero.mp ?_
  refine tensor_eq_zero_of_forall_tensorComponent_eq_zero
    (fun p : H →ₐ[k] k ↦ p.toLinearMap)
    (fun x hx ↦ eq_of_forall_algHom_apply_eq (k := k) (K := k) fun p ↦
      (hx p).trans (map_zero p).symm) _ fun p ↦ ?_
  have hp := h (toConv p) m
  simp only [Comodule.basePointsRepresentation_apply_eq_tensorComponent] at hp
  rw [map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, tensorComponent_map,
    LinearMap.comp_id]
  exact hp

end LinearMap

namespace TauCeti.Comodule

variable {k H M : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsReduced H] [AddCommGroup M] [Module k M]

/-- Over an algebraically closed field, two representations of a reduced affine group of finite
type on the same vector space coincide if their base-valued points act alike. -/
theorem ext_of_basePointsRepresentation_eq {c₁ c₂ : Comodule k H M}
    (h : ∀ g : WithConv (H →ₐ[k] k),
      (letI := c₁; basePointsRepresentation (H := H) M g) =
        (letI := c₂; basePointsRepresentation (H := H) M g)) : c₁ = c₂ := by
  have hcoact := (@LinearMap.map_coact_iff_map_basePointsRepresentation
    k H M M _ _ _ _ _ _ _ _ c₁ _ _ c₂ LinearMap.id).mpr fun g m ↦ LinearMap.congr_fun (h g) m
  ext m
  simpa only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id] using
    LinearMap.congr_fun hcoact m

end TauCeti.Comodule
