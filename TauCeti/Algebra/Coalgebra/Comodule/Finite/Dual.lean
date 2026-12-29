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
* `TauCeti.FGComoduleCat.dualMapIso`: the transpose of an isomorphism.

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

variable {k H} in
/-- The transport between the duals of a module with two equal comodule structures is the identity
on functionals. -/
theorem eqToHom_dual_apply {M : Type w} [AddCommMonoid M] [Module k M] [Module.Finite k M]
    [Module.Projective k M] {c c' : Comodule k H M} (h : c = c') (φ : Module.Dual k M) :
    eqToHom (congrArg (fun c : Comodule k H M ↦ dual k H (@of k _ H _ _ _ M _ _ c _)) h) φ = φ := by
  subst h
  exact ConcreteCategory.id_apply _

section Transpose

variable {k H} {M N : FGComoduleCat.{u, v, w} k H} [Module.Projective k M] [Module.Projective k N]

/-- The transpose of an isomorphism of finitely generated projective comodules. -/
noncomputable def dualMapIso (e : M ≅ N) : dual k H N ≅ dual k H M where
  hom := ofHom e.hom.hom.dualMap
  inv := ofHom e.inv.hom.dualMap
  hom_inv_id := by
    -- Composition and identities in `FGComoduleCat` are those of comodule morphisms, by definition.
    have h : e.hom.hom.comp e.inv.hom = Comodule.Hom.id k H N := congrArg (·.hom) e.inv_hom_id
    rw [← ofHom_comp, ← Comodule.Hom.dualMap_comp, h, Comodule.Hom.dualMap_id, ofHom_id]
  inv_hom_id := by
    -- Composition and identities in `FGComoduleCat` are those of comodule morphisms, by definition.
    have h : e.inv.hom.comp e.hom.hom = Comodule.Hom.id k H M := congrArg (·.hom) e.hom_inv_id
    rw [← ofHom_comp, ← Comodule.Hom.dualMap_comp, h, Comodule.Hom.dualMap_id, ofHom_id]

/-- The transpose of an isomorphism is given by the transpose of its forward morphism. -/
@[simp]
theorem dualMapIso_hom (e : M ≅ N) : (dualMapIso e).hom = ofHom e.hom.hom.dualMap :=
  (rfl)

/-- The inverse of the transpose of an isomorphism is the transpose of its inverse. -/
@[simp]
theorem dualMapIso_inv (e : M ≅ N) : (dualMapIso e).inv = ofHom e.inv.hom.dualMap :=
  (rfl)

end Transpose

end TauCeti.FGComoduleCat
