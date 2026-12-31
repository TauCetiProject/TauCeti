/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
public import TauCeti.CategoryTheory.ObjectProperty.Biproducts

/-!
# Functors into finite comodules over the forgetful functor

Let `G : FGComoduleCat R C ⥤ FGComoduleCat R D` be a functor between categories of finite
comodules over a commutative ring `R`, together with a natural isomorphism
`ε : G ⋙ forget ≅ forget` identifying the module underlying `G M` with the module `M`.
Transporting the coaction of `G M` along `ε_M` gives a `D`-coaction on the module `M` itself,
`TauCeti.FGComoduleCat.fiberCoact ε M`, and this coaction is natural in `M`
(`TauCeti.FGComoduleCat.fiberCoact_comp`).

For two such functors `G₁` and `G₂`, the comodules on which the two transported coactions agree
form the object property `TauCeti.FGComoduleCat.fiberCoactEq ε₁ ε₂`. When the coalgebras are flat
over a Noetherian ring, for instance over a field, monomorphisms of finite comodules are injective
and stay injective after tensoring with `D`, epimorphisms are surjective, and a finite biproduct is
the sum of the images of its summands. So this property is closed under subobjects, quotients and
finite products, and therefore holds on the whole subquotient hull of any object on which it holds
(`TauCeti.subquotientHull_le`). When it holds on every comodule, the comparisons `ε₂⁻¹ ∘ ε₁` are
comodule isomorphisms and assemble into a natural isomorphism `G₁ ≅ G₂`
(`TauCeti.FGComoduleCat.isoOfFiberCoactEq`) compatible with `ε₁` and `ε₂`.

Thus a functor into finite comodules, with values identified with the underlying modules, is
determined up to that compatible isomorphism by its coactions on a generator. This is the
uniqueness argument for functors out of categories of comodules defined by a universal property,
such as Nori's diagram category.

## Main definitions

* `TauCeti.FGComoduleCat.fiberCoact ε M`: the coaction of `G M` transported to `M` along `ε_M`.
* `TauCeti.FGComoduleCat.fiberCoactEq ε₁ ε₂`: the comodules on which two transported coactions
  agree.
* `TauCeti.FGComoduleCat.isoOfFiberCoactEq`: the isomorphism `G₁ ≅ G₂` when they agree
  everywhere.

## Main results

* `TauCeti.FGComoduleCat.fiberCoact_comp`: naturality of the transported coaction.
* `TauCeti.FGComoduleCat.fiberCoactEq_iff_exists`: the transported coactions agree at `M` exactly
  when `ε₂⁻¹ ∘ ε₁` is the underlying map of a comodule morphism `G₁ M ⟶ G₂ M`.
* Instances: `fiberCoactEq ε₁ ε₂` is closed under subobjects, quotients and finite products.
* `TauCeti.FGComoduleCat.isoWhiskerRight_isoOfFiberCoactEq_trans`: compatibility of
  `isoOfFiberCoactEq` with `ε₁` and `ε₂`, and `TauCeti.FGComoduleCat.eq_isoOfFiberCoactEq`: it is
  the only isomorphism with this compatibility.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v v' w

variable {R : Type u} [CommRing R]
  {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D : Type v'} [AddCommMonoid D] [Module R D] [Coalgebra R D]

section FiberCoact

variable {G : FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{u, v', w} R D}
  (ε : G ⋙ forget₂ (FGComoduleCat.{u, v', w} R D) (ModuleCat.{w} R) ≅
    forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R))

/-- The fibre comparison `ε_M`, as a linear equivalence between the modules underlying `G M` and
`M`. -/
private noncomputable def fiberEquiv (M : FGComoduleCat.{u, v, w} R C) : G.obj M ≃ₗ[R] M :=
  (ε.app M).toLinearEquiv

private theorem fiberEquiv_apply (M : FGComoduleCat.{u, v, w} R C) (x : G.obj M) :
    fiberEquiv ε M x = (ε.hom.app M).hom x :=
  (rfl)

/-- The fibre comparisons are natural: they intertwine `G f` with `f`. -/
private theorem fiberEquiv_map {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) (x : G.obj M) :
    fiberEquiv ε N (G.map f x) = f (fiberEquiv ε M x) :=
  congr($(ε.hom.naturality f).hom x)

/-- The coaction of `G M` transported to the module `M` along the fibre comparison
`ε_M : G M ≅ M` (`TauCeti.Comodule.transportCoact`): it sends `m` to `(ε_M ⊗ id) (ρ (ε_M⁻¹ m))`. -/
noncomputable def fiberCoact (M : FGComoduleCat.{u, v, w} R C) : M →ₗ[R] M ⊗[R] D :=
  Comodule.transportCoact (R := R) (C := D) (fiberEquiv ε M)

/-- The transported coaction evaluated at `m` is `(ε_M ⊗ id) (ρ (ε_M⁻¹ m))`. -/
@[simp]
theorem fiberCoact_apply (M : FGComoduleCat.{u, v, w} R C) (m : M) :
    fiberCoact ε M m = TensorProduct.map (ε.hom.app M).hom LinearMap.id
      (Comodule.coact (R := R) (C := D) (M := G.obj M) ((ε.inv.app M).hom m)) :=
  Comodule.transportCoact_apply (fiberEquiv ε M) m

/-- The transported coaction at `ε_M x` is `ε_M ⊗ id` applied to the coaction of `x`. -/
private theorem fiberCoact_fiberEquiv (M : FGComoduleCat.{u, v, w} R C) (x : G.obj M) :
    fiberCoact ε M (fiberEquiv ε M x) =
      (fiberEquiv ε M).toLinearMap.rTensor D (Comodule.coact (R := R) (C := D) x) := by
  rw [fiberCoact, Comodule.transportCoact_apply, LinearEquiv.symm_apply_apply,
    LinearMap.rTensor_def]

/-- **Naturality of the transported coaction**, evaluated at an element: every morphism
`f : M ⟶ N` of finite comodules intertwines the transported coactions on `M` and `N`, because
`G f` is a comodule morphism and `ε` is natural. -/
theorem fiberCoact_comp_apply {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) (m : M) :
    fiberCoact ε N (f m) = f.hom.toLinearMap.rTensor D (fiberCoact ε M m) := by
  obtain ⟨x, rfl⟩ := (fiberEquiv ε M).surjective m
  have hf : (fiberEquiv ε N).toLinearMap ∘ₗ (G.map f).hom.toLinearMap =
      f.hom.toLinearMap ∘ₗ (fiberEquiv ε M).toLinearMap :=
    LinearMap.ext (fiberEquiv_map ε f)
  simp only [← fiberEquiv_map, fiberCoact_fiberEquiv, ← hom_toLinearMap_apply (G.map f),
    Comodule.Hom.coe_toLinearMap, ← Comodule.Hom.map_coact_apply, ← LinearMap.rTensor_def,
    ← LinearMap.rTensor_comp_apply, hf]

/-- **Naturality of the transported coaction.** Every morphism `f : M ⟶ N` of finite comodules
intertwines the transported coactions on `M` and `N`. -/
theorem fiberCoact_comp {M N : FGComoduleCat.{u, v, w} R C} (f : M ⟶ N) :
    fiberCoact ε N ∘ₗ f.hom.toLinearMap = f.hom.toLinearMap.rTensor D ∘ₗ fiberCoact ε M :=
  LinearMap.ext (fiberCoact_comp_apply ε f)

variable {G₁ G₂ : FGComoduleCat.{u, v, w} R C ⥤ FGComoduleCat.{u, v', w} R D}
  (ε₁ : G₁ ⋙ forget₂ (FGComoduleCat.{u, v', w} R D) (ModuleCat.{w} R) ≅
    forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R))
  (ε₂ : G₂ ⋙ forget₂ (FGComoduleCat.{u, v', w} R D) (ModuleCat.{w} R) ≅
    forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R))

/-- The finite comodules `M` on which the coactions of `G₁ M` and `G₂ M`, transported to `M` along
`ε₁` and `ε₂`, agree. -/
def fiberCoactEq : ObjectProperty (FGComoduleCat.{u, v, w} R C) :=
  fun M ↦ fiberCoact ε₁ M = fiberCoact ε₂ M

/-- Unfolding `fiberCoactEq`. -/
theorem fiberCoactEq_iff (M : FGComoduleCat.{u, v, w} R C) :
    fiberCoactEq ε₁ ε₂ M ↔ fiberCoact ε₁ M = fiberCoact ε₂ M :=
  Iff.rfl

/-- If the transported coactions agree at `M`, the comparison `ε₂⁻¹ ∘ ε₁ : G₁ M ≃ G₂ M`
intertwines the coactions of `G₁ M` and `G₂ M`. -/
private theorem map_comp_coact_of_fiberCoactEq {M : FGComoduleCat.{u, v, w} R C}
    (h : fiberCoactEq ε₁ ε₂ M) :
    TensorProduct.map ((fiberEquiv ε₁ M).trans (fiberEquiv ε₂ M).symm).toLinearMap
          LinearMap.id ∘ₗ Comodule.coact (R := R) (C := D) (M := G₁.obj M) =
      Comodule.coact (R := R) (C := D) (M := G₂.obj M) ∘ₗ
        ((fiberEquiv ε₁ M).trans (fiberEquiv ε₂ M).symm).toLinearMap := by
  -- After applying `ε₂ ⊗ id`, both sides are the transported coaction at `ε₁ x`.
  have hinj : Function.Injective ((fiberEquiv ε₂ M).toLinearMap.rTensor D) :=
    (LinearEquiv.rTensor D (fiberEquiv ε₂ M)).injective
  refine LinearMap.ext fun x ↦ hinj ?_
  simp only [LinearMap.comp_apply, ← LinearMap.rTensor_def, ← LinearMap.rTensor_comp_apply,
    LinearEquiv.coe_trans, ← LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.id_comp,
    ← fiberCoact_fiberEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    (fiberCoactEq_iff ε₁ ε₂ M).1 h]

/-- The transported coactions agree at `M` exactly when the fibre comparisons `ε₁` and `ε₂` at `M`
differ by a comodule morphism `G₁ M ⟶ G₂ M`. -/
theorem fiberCoactEq_iff_exists (M : FGComoduleCat.{u, v, w} R C) :
    fiberCoactEq ε₁ ε₂ M ↔ ∃ f : G₁.obj M ⟶ G₂.obj M,
      (forget₂ _ (ModuleCat.{w} R)).map f ≫ ε₂.hom.app M = ε₁.hom.app M := by
  refine ⟨fun h ↦ ⟨(isoOfLinearEquiv _ (map_comp_coact_of_fiberCoactEq ε₁ ε₂ h)).hom, ?_⟩,
    fun ⟨f, hf⟩ ↦ ?_⟩
  · -- The carriers of `G₂ M` and of its image under `forget₂` agree only up to unfolding, so
    -- `simp` cannot rewrite here. By `fiberEquiv_apply`, `forget₂_moduleCat_map_apply` and
    -- `isoOfLinearEquiv_hom_apply` (all `rfl`), the goal is `ε₂ (ε₂⁻¹ (ε₁ x)) = ε₁ x`.
    ext x
    exact (fiberEquiv ε₂ M).apply_symm_apply _
  · -- `hf` at `x`, read through `ModuleCat.hom_comp`, `forget₂_moduleCat_map_apply` and
    -- `fiberEquiv_apply` (all `rfl`).
    have hf' (x : G₁.obj M) : fiberEquiv ε₂ M (f x) = fiberEquiv ε₁ M x :=
      congr($(hf).hom x)
    refine LinearMap.ext fun m ↦ ?_
    obtain ⟨x, rfl⟩ := (fiberEquiv ε₁ M).surjective m
    calc fiberCoact ε₁ M (fiberEquiv ε₁ M x)
        = (fiberEquiv ε₁ M).toLinearMap.rTensor D (Comodule.coact (R := R) (C := D) x) :=
          fiberCoact_fiberEquiv ε₁ M x
      _ = (fiberEquiv ε₂ M).toLinearMap.rTensor D
            (f.hom.toLinearMap.rTensor D (Comodule.coact (R := R) (C := D) x)) := by
          rw [← LinearMap.rTensor_comp_apply]
          exact congrArg (fun g ↦ g.rTensor D (Comodule.coact (R := R) (C := D) x))
            (LinearMap.ext fun y ↦ (hf' y).symm : (fiberEquiv ε₁ M).toLinearMap =
              (fiberEquiv ε₂ M).toLinearMap ∘ₗ f.hom.toLinearMap)
      _ = (fiberEquiv ε₂ M).toLinearMap.rTensor D (Comodule.coact (R := R) (C := D) (f x)) :=
          congrArg _ (Comodule.Hom.map_coact_apply f.hom x)
      _ = fiberCoact ε₂ M (fiberEquiv ε₁ M x) := by
          rw [← hf', fiberCoact_fiberEquiv]

/-- The transported coactions on a finite biproduct agree when they agree on every summand: the
biproduct is the sum of the images of its summands, and the transported coactions are natural. -/
theorem fiberCoactEq_biproduct {J : Type*} [Finite J] (g : J → FGComoduleCat.{u, v, w} R C)
    (h : ∀ j, fiberCoactEq ε₁ ε₂ (g j)) : fiberCoactEq ε₁ ε₂ (⨁ g) := by
  have := Fintype.ofFinite J
  refine LinearMap.ext fun x ↦ ?_
  -- `∑ j, π_j ≫ ι_j = 𝟙`, evaluated at `x`; the composites act as composites of functions.
  have hx : x = ∑ j, biproduct.ι g j (biproduct.π g j x) :=
    congr($(biproduct.total (f := g)) x).symm.trans (FGComoduleCat.sum_apply Finset.univ _ x)
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fiberCoact_comp_apply ε₁ (biproduct.ι g j), fiberCoact_comp_apply ε₂ (biproduct.ι g j), h j]

/-- The transported coactions agree on a quotient of a comodule on which they agree. -/
instance : (fiberCoactEq ε₁ ε₂).IsClosedUnderQuotients where
  prop_of_epi {M N} f _ hM := by
    refine LinearMap.ext fun n ↦ ?_
    obtain ⟨m, rfl⟩ := surjective_of_epi f n
    rw [fiberCoact_comp_apply, fiberCoact_comp_apply, hM]

/-- The transported coactions agree on a subobject of a comodule on which they agree, when the
coalgebras are flat over a Noetherian ring: a monomorphism `f` of finite comodules is injective,
and so is `f ⊗ id_D`. -/
instance [IsNoetherianRing R] [Module.Flat R C] [Module.Flat R D] :
    (fiberCoactEq ε₁ ε₂).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    refine LinearMap.ext fun m ↦ Module.Flat.rTensor_preserves_injective_linearMap (M := D)
      f.hom.toLinearMap (injective_of_mono f) ?_
    rw [← fiberCoact_comp_apply, ← fiberCoact_comp_apply, hN]

/-- The transported coactions agree on a finite product of comodules on which they agree. -/
instance : (fiberCoactEq ε₁ ε₂).IsClosedUnderFiniteProducts :=
  ObjectProperty.isClosedUnderFiniteProducts_of_prop_biproduct _ fun _ _ ↦
    fiberCoactEq_biproduct ε₁ ε₂

/-- **Functors over the forgetful functor with the same transported coactions are isomorphic.**
If the coactions of `G₁ M` and `G₂ M`, transported to `M` along `ε₁` and `ε₂`, agree for every
`M`, the comparisons `ε₂⁻¹ ∘ ε₁` are comodule isomorphisms `G₁ M ≅ G₂ M`, natural in `M`. -/
noncomputable def isoOfFiberCoactEq (h : ∀ M, fiberCoactEq ε₁ ε₂ M) : G₁ ≅ G₂ :=
  NatIso.ofComponents
    (fun M ↦ isoOfLinearEquiv _ (map_comp_coact_of_fiberCoactEq ε₁ ε₂ (h M)))
    -- Naturality of `ε₁ ≪≫ ε₂.symm` at `x`, read through `ModuleCat.hom_comp`,
    -- `forget₂_moduleCat_map_apply` and `isoOfLinearEquiv_hom_apply` (all `rfl`).
    fun f ↦ hom_ext_toLinearMap <| LinearMap.ext fun x ↦
      congr($(((ε₁ ≪≫ ε₂.symm).hom.naturality f)).hom x)

/-- The components of `isoOfFiberCoactEq` are `ε₂⁻¹ ∘ ε₁` on elements. -/
@[simp]
theorem isoOfFiberCoactEq_hom_app_apply (h : ∀ M, fiberCoactEq ε₁ ε₂ M)
    (M : FGComoduleCat.{u, v, w} R C) (x : G₁.obj M) :
    (isoOfFiberCoactEq ε₁ ε₂ h).hom.app M x = (ε₂.inv.app M).hom ((ε₁.hom.app M).hom x) :=
  (rfl)

/-- The inverse components of `isoOfFiberCoactEq` are `ε₁⁻¹ ∘ ε₂` on elements. -/
@[simp]
theorem isoOfFiberCoactEq_inv_app_apply (h : ∀ M, fiberCoactEq ε₁ ε₂ M)
    (M : FGComoduleCat.{u, v, w} R C) (y : G₂.obj M) :
    (isoOfFiberCoactEq ε₁ ε₂ h).inv.app M y = (ε₁.inv.app M).hom ((ε₂.hom.app M).hom y) :=
  (rfl)

/-- **Compatibility with the fibre comparisons.** Under the forgetful functor, `isoOfFiberCoactEq`
followed by `ε₂` is `ε₁`. -/
theorem isoWhiskerRight_isoOfFiberCoactEq_trans (h : ∀ M, fiberCoactEq ε₁ ε₂ M) :
    Functor.isoWhiskerRight (isoOfFiberCoactEq ε₁ ε₂ h)
        (forget₂ (FGComoduleCat.{u, v', w} R D) (ModuleCat.{w} R)) ≪≫ ε₂ = ε₁ := by
  ext M x
  -- By `Functor.whiskerRight_app`, `forget₂_moduleCat_map_apply`,
  -- `isoOfFiberCoactEq_hom_app_apply` and `fiberEquiv_apply` (all `rfl`; the carriers agree only
  -- up to unfolding, so `simp` cannot rewrite here), the goal is `ε₂ (ε₂⁻¹ (ε₁ x)) = ε₁ x`.
  exact (fiberEquiv ε₂ M).apply_symm_apply _

/-- **Uniqueness.** `isoOfFiberCoactEq` is the only isomorphism `G₁ ≅ G₂` that is compatible
with the fibre comparisons `ε₁` and `ε₂`, since the forgetful functor is faithful. -/
theorem eq_isoOfFiberCoactEq (h : ∀ M, fiberCoactEq ε₁ ε₂ M) {θ : G₁ ≅ G₂}
    (hθ : Functor.isoWhiskerRight θ
        (forget₂ (FGComoduleCat.{u, v', w} R D) (ModuleCat.{w} R)) ≪≫ ε₂ = ε₁) :
    θ = isoOfFiberCoactEq ε₁ ε₂ h := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ hom_ext_toLinearMap (LinearMap.ext fun x ↦ ?_)))
  -- `hθ` at `M` and `x`, read through `Functor.whiskerRight_app`, `ModuleCat.hom_comp`,
  -- `forget₂_moduleCat_map_apply` and `fiberEquiv_apply` (all `rfl`).
  have hx : fiberEquiv ε₂ M (θ.hom.app M x) = fiberEquiv ε₁ M x :=
    congr($(NatTrans.congr_app (congrArg Iso.hom hθ) M).hom x)
  rw [hom_toLinearMap_apply, hom_toLinearMap_apply, isoOfFiberCoactEq_hom_app_apply,
    ← fiberEquiv_apply, ← hx]
  exact ((fiberEquiv ε₂ M).symm_apply_apply _).symm

end FiberCoact

end TauCeti.FGComoduleCat
