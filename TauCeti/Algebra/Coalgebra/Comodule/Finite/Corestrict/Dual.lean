/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Product
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Free
public import TauCeti.Algebra.Coalgebra.Comodule.Free.Dual
public import TauCeti.Algebra.HopfAlgebra.Opposite

/-!
# Duals of coalgebras over a Hopf algebra

Let `H` be a Hopf algebra with antipode `S` over `R`, and let `i : E → H` be a coalgebra map from a
coalgebra which is finite and projective as a module over `R`. Then `E` is a comodule over `H` by
`e ↦ ∑ e₍₁₎ ⊗ i(e₍₂₎)`, and so is its dual `E^∨`. This file shows that `E^∨` is the free comodule of
rank one over the co-opposite coalgebra `Coop E`, which maps to `H` by `S ∘ i`. If `E` is the
product of finitely many coalgebras `E j`, then `E^∨` is the direct sum of the `(E j)^∨`.

## Main declarations

* `CoalgHom.dualCorestrict`: the dual of `E` as an `H`-comodule.
* `CoalgHom.corestrictFreeOneIso`: it is the free comodule of rank one over `Coop E`.
* `TauCeti.FGComoduleCat.dualCorestrictPiIso`: the dual of a finite product of coalgebras.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.FGComoduleCat
open scoped TensorProduct

universe u v w

attribute [local instance] Comodule.dual Comodule.free

namespace CoalgHom

variable {R : Type u} [CommSemiring R] {E : Type v} [AddCommMonoid E] [Module R E] [Coalgebra R E]
  [Module.Finite R E] [Module.Projective R E] {H : Type w} [Semiring H] [HopfAlgebra R H]

/-- The dual of a finite projective coalgebra `E`, regarded as a comodule over a Hopf algebra `H`
along a coalgebra map `i : E → H`. -/
noncomputable abbrev dualCorestrict (i : E →ₗc[R] H) :
    FGComoduleCat.{u, w, max u v} R H :=
  letI : Comodule R H E := Comodule.Corestrict i
  dual R H (of E)

/-- Let `i : E → H` be a coalgebra map into a Hopf algebra with antipode `S`. The free comodule of
rank one over the co-opposite coalgebra of `E`, regarded as an `H`-comodule along `S ∘ i`, is the
dual of the `H`-comodule `E`. -/
noncomputable def corestrictFreeOneIso (i : E →ₗc[R] H) :
    (corestrict i.antipodeComp).obj (freeOne R (Coop E)) ≅ i.dualCorestrict :=
  letI : Comodule R H E := Comodule.Corestrict i
  isoOfLinearEquiv (M := (corestrict i.antipodeComp).obj (freeOne R (Coop E)))
    (N := dual R H (of E)) (Comodule.freeCoopEquiv R E) <| by
    refine LinearMap.ext fun x ↦ (dualTensorHom_bijective (R := R) (M := E) (N := H)).1 <|
      LinearMap.ext fun e ↦ ?_
    let c := Comodule.coact (R := R) (C := Coop E) (M := WithConv (Module.Dual R (Coop E)) ⊗[R] R) x
    calc
      -- The corestricted comodule has the same underlying module, and its coaction is the one of
      -- the free comodule followed by `id ⊗ (S ∘ i)`.
      _ = dualTensorHom R E H (TensorProduct.map (Comodule.freeCoopEquiv R E).toLinearMap
            LinearMap.id (TensorProduct.map LinearMap.id i.antipodeComp.toLinearMap c)) e :=
        congrArg (fun z ↦ dualTensorHom R E H (TensorProduct.map
          (Comodule.freeCoopEquiv R E).toLinearMap LinearMap.id z) e)
          (corestrict_obj_coact_apply i.antipodeComp (freeOne R (Coop E)) x)
      _ = i.antipodeComp (Coop.mk
            (Comodule.matrixCoefficient (C := E) (Comodule.freeCoopEquiv R E x) e)) := by
        rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
        exact Comodule.dualTensorHom_map_freeCoopEquiv_coact i.antipodeComp.toLinearMap x e
      _ = HopfAlgebra.antipode R
            (Comodule.matrixCoefficient (C := H) (Comodule.freeCoopEquiv R E x) e) := by
        rw [antipodeComp_apply, Coop.val_mk, ← i.matrixCoefficient_corestrict]
      _ = _ := by
        rw [LinearMap.comp_apply, Comodule.dual_coact]
        exact (Comodule.dualTensorHom_dualCoact_apply (Comodule.freeCoopEquiv R E x) e).symm

/-- On elements, `corestrictFreeOneIso` is `Comodule.freeCoopEquiv`. -/
theorem corestrictFreeOneIso_hom_apply (i : E →ₗc[R] H)
    (x : WithConv (Module.Dual R (Coop E)) ⊗[R] R) :
    i.corestrictFreeOneIso.hom x = Comodule.freeCoopEquiv R E x :=
  letI : Comodule R H E := Comodule.Corestrict i
  isoOfLinearEquiv_hom_apply (M := (corestrict i.antipodeComp).obj (freeOne R (Coop E)))
    (N := dual R H (of E)) (Comodule.freeCoopEquiv R E) _ x

/-- On elements, the inverse of `corestrictFreeOneIso` is the inverse of
`Comodule.freeCoopEquiv`. -/
theorem corestrictFreeOneIso_inv_apply (i : E →ₗc[R] H) (φ : Module.Dual R E) :
    i.corestrictFreeOneIso.inv φ = (Comodule.freeCoopEquiv R E).symm φ :=
  letI : Comodule R H E := Comodule.Corestrict i
  isoOfLinearEquiv_inv_apply (M := (corestrict i.antipodeComp).obj (freeOne R (Coop E)))
    (N := dual R H (of E)) (Comodule.freeCoopEquiv R E) _ φ

end CoalgHom

namespace TauCeti.FGComoduleCat

variable {R : Type u} [CommRing R] {H : Type w} [Semiring H] [HopfAlgebra R H]
  {J : Type} [Fintype J] [DecidableEq J] {E : J → Type v} [∀ j, AddCommMonoid (E j)]
  [∀ j, Module R (E j)] [∀ j, Coalgebra R (E j)] [∀ j, Module.Finite R (E j)]
  [∀ j, Module.Projective R (E j)]

/-- The transport between the duals of a module with two equal comodule structures is the identity
on functionals. -/
private theorem eqToHom_dual_apply {R : Type u} [CommSemiring R] {H : Type w} [Semiring H]
    [HopfAlgebra R H] {M : Type v} [AddCommMonoid M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] {c c' : Comodule R H M} (h : c = c') (φ : Module.Dual R M) :
    eqToHom (congrArg (fun c : Comodule R H M ↦ dual R H (@of R _ H _ _ _ M _ _ c _)) h) φ = φ := by
  subst h
  exact ConcreteCategory.id_apply _

/-- For coalgebra maps `i j : E j → H`, the dual of the product of the `E j`, regarded as an
`H`-comodule, is the direct sum of the duals of the `E j`. -/
noncomputable def dualCorestrictPiIso (i : ∀ j, E j →ₗc[R] H) :
    (Pi.coalgHomDesc i).dualCorestrict ≅ ⨁ fun j ↦ (i j).dualCorestrict :=
  letI (j : J) : Comodule R H (E j) := Comodule.Corestrict (i j)
  eqToIso (congrArg (fun c : Comodule R H (∀ j, E j) ↦ dual R H (@of R _ H _ _ _ _ _ _ c _))
    (Comodule.corestrict_piCoalgHomDesc i)) ≪≫ dualPiIso E

/-- The components of `dualCorestrictPiIso` restrict functionals to the factors. -/
@[reassoc (attr := simp)]
theorem dualCorestrictPiIso_hom_π (i : ∀ j, E j →ₗc[R] H) (j : J) :
    letI := Comodule.Corestrict (M := E j) (i j)
    letI := Comodule.Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    (dualCorestrictPiIso i).hom ≫ biproduct.π _ j =
      ofHom (Comodule.corestrictPiSingle i j).dualMap := by
  let (j : J) : Comodule R H (E j) := Comodule.Corestrict (i j)
  refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  rw [dualCorestrictPiIso, Iso.trans_hom, Category.assoc, dualPiIso_hom_π, eqToIso.hom,
    ConcreteCategory.comp_apply, eqToHom_dual_apply (Comodule.corestrict_piCoalgHomDesc i)]
  trans φ ∘ₗ LinearMap.single R E j
  · let := Comodule.pi (R := R) (C := H) E this
    rw [ofHom_apply, Comodule.Hom.dualMap_apply, Comodule.piSingle_toLinearMap]
  · let := Comodule.Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    rw [ofHom_apply, Comodule.Hom.dualMap_apply, Comodule.corestrictPiSingle_toLinearMap]

/-- The inverse of `dualCorestrictPiIso` is composition with the projections on the summands. -/
@[reassoc (attr := simp)]
theorem ι_dualCorestrictPiIso_inv (i : ∀ j, E j →ₗc[R] H) (j : J) :
    letI := Comodule.Corestrict (M := E j) (i j)
    letI := Comodule.Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    biproduct.ι _ j ≫ (dualCorestrictPiIso i).inv =
      ofHom (Comodule.corestrictPiProj i j).dualMap := by
  let (j : J) : Comodule R H (E j) := Comodule.Corestrict (i j)
  refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  rw [dualCorestrictPiIso, Iso.trans_inv, ι_dualPiIso_inv_assoc, eqToIso.inv,
    ConcreteCategory.comp_apply]
  trans φ ∘ₗ LinearMap.proj j
  · let := Comodule.pi (R := R) (C := H) E this
    rw [eqToHom_dual_apply (Comodule.corestrict_piCoalgHomDesc i).symm, ofHom_apply,
      Comodule.Hom.dualMap_apply, Comodule.piProj_toLinearMap]
  · let := Comodule.Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    rw [ofHom_apply, Comodule.Hom.dualMap_apply, Comodule.corestrictPiProj_toLinearMap]

end TauCeti.FGComoduleCat
