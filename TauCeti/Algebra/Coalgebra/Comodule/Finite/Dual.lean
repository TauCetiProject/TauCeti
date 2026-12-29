/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic

/-!
# Duals of finite projective comodules

Let `M` be a finitely generated right comodule over a Hopf algebra whose underlying module is
projective, for example a finite-dimensional comodule over a field. This file bundles the linear
dual of `M` as an object of `FGComoduleCat`. The underlying coaction is the basis-free dual
coaction constructed in `TauCeti.Algebra.Coalgebra.Comodule.Dual`.

## Main declarations

* `TauCeti.FGComoduleCat.dual`: the dual comodule.
* `TauCeti.FGComoduleCat.dualMap`: the transpose of a morphism, as a morphism of dual comodules.

## References

This is the bundled form of the standard dual-comodule construction; see
Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

variable (k : Type u) [CommSemiring k]
variable (H : Type v) [Semiring H] [HopfAlgebra k H]

attribute [local instance] Comodule.dual

/-- The linear dual of a finite projective right comodule, with the coaction induced by the
antipode. -/
noncomputable abbrev dual (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M] :
    FGComoduleCat.{u, v, max u w} k H :=
  of (R := k) (C := H) (Module.Dual k M)

/-- The ambient comodule underlying the finite dual is the linear dual equipped with
`Comodule.dual`. -/
@[simp]
theorem dual_obj (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M] :
    (dual k H M).obj = ComoduleCat.of k H (Module.Dual k M) :=
  rfl

/-- The carrier of the finite dual is the ordinary linear dual. -/
@[simp]
theorem dual_coe (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M] :
    (dual k H M : Type (max u w)) = Module.Dual k M :=
  rfl

/-- The coaction on the finite dual is the basis-free dual coaction. -/
-- Prefer this bundled normal form before `dual_coe` exposes the underlying dual comodule.
@[simp↓ high]
theorem dual_coact (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M] :
    Comodule.coact (R := k) (C := H) (M := dual k H M) =
      Comodule.dualCoact (R := k) (H := H) (M := M) :=
  Comodule.dual_coact (R := k) (H := H) (M := M)

/-- The inclusion into all comodules sends the finite dual to the ambient dual comodule. -/
@[simp]
theorem incl_dual (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M] :
    (incl (R := k) (C := H)).obj (dual k H M) =
      ComoduleCat.of k H (Module.Dual k M) :=
  rfl

/-- Forgetting the finite dual to semimodules gives the ordinary linear-dual module. -/
@[simp]
theorem forget₂_semimoduleCat_dual_obj (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M] :
    (forget₂ (FGComoduleCat.{u, v, max u w} k H) (SemimoduleCat.{max u w} k)).obj (dual k H M) =
      SemimoduleCat.of k (Module.Dual k M) :=
  rfl

variable {k H}

/-- The transport between the duals of a module with two equal comodule structures is the identity
on functionals. -/
theorem eqToHom_dual_apply {M : Type w} [AddCommMonoid M] [Module k M] [Module.Finite k M]
    [Module.Projective k M] {c c' : Comodule k H M} (h : c = c') (φ : Module.Dual k M) :
    eqToHom (congrArg (fun c : Comodule k H M ↦ dual k H (@of k _ H _ _ _ M _ _ c _)) h) φ = φ := by
  subst h
  exact ConcreteCategory.id_apply _

/-- The transpose of a morphism of finite projective comodules, as a morphism of dual comodules. -/
noncomputable def dualMap {M N : FGComoduleCat.{u, v, w} k H} [Module.Projective k M]
    [Module.Projective k N] (f : M ⟶ N) : dual k H N ⟶ dual k H M :=
  ofHom (Comodule.Hom.dualMap (R := k) (H := H) (M := M) (N := N) f.hom)

/-- The linear map underlying `dualMap f` is the transpose of the linear map underlying `f`. -/
@[simp]
theorem dualMap_toLinearMap {M N : FGComoduleCat.{u, v, w} k H} [Module.Projective k M]
    [Module.Projective k N] (f : M ⟶ N) :
    (dualMap f).hom.toLinearMap = f.hom.toLinearMap.dualMap :=
  Comodule.Hom.dualMap_toLinearMap (R := k) (H := H) (M := M) (N := N) f.hom

/-- The morphism `dualMap f` is composition with `f`. -/
@[simp]
theorem dualMap_apply {M N : FGComoduleCat.{u, v, w} k H} [Module.Projective k M]
    [Module.Projective k N] (f : M ⟶ N) (φ : Module.Dual k N) (m : M) :
    (dualMap f φ : Module.Dual k M) m = φ (f m) :=
  LinearMap.congr_fun (LinearMap.congr_fun (dualMap_toLinearMap f) φ) m

/-- Dualising the identity gives the identity. -/
@[simp]
theorem dualMap_id (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M] :
    dualMap (𝟙 M) = 𝟙 (dual k H M) :=
  hom_ext_toLinearMap <| by rw [dualMap_toLinearMap, toLinearMap_id, LinearMap.dualMap_id,
    toLinearMap_id]

/-- Dualising reverses composition. -/
@[simp]
theorem dualMap_comp {M N P : FGComoduleCat.{u, v, w} k H} [Module.Projective k M]
    [Module.Projective k N] [Module.Projective k P] (f : M ⟶ N) (g : N ⟶ P) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f :=
  hom_ext_toLinearMap <| by
    simp only [dualMap_toLinearMap, toLinearMap_comp, LinearMap.dualMap_comp_dualMap]

end TauCeti.FGComoduleCat
