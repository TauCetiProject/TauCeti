/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Pi

/-!
# Finite products of coalgebras as comodules

Let `i j : E j → H` be a finite family of coalgebra maps, and let `Pi.coalgHomDesc i : ∏ E j → H` be
the induced map. Corestriction along `Pi.coalgHomDesc i` makes the regular comodule `∏ E j` a
comodule over `H`. This is the product of the comodules `E j`, with coactions corestricted along the
`i j`. In particular the inclusions of the factors and the projections onto them are morphisms of
comodules over `H`.

## Main declarations

* `TauCeti.Comodule.corestrict_piCoalgHomDesc`: the two comodule structures on `∏ E j` agree.
* `TauCeti.Comodule.corestrictPiSingle`, `TauCeti.Comodule.corestrictPiProj`: the inclusions and the
  projections.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, corestriction and direct sums of comodules.
-/

public section

namespace TauCeti.Comodule

variable {R : Type*} [CommSemiring R] {H : Type*} [AddCommMonoid H] [Module R H] [Coalgebra R H]
  {J : Type*} [Fintype J] [DecidableEq J] {E : J → Type*} [∀ j, AddCommMonoid (E j)]
  [∀ j, Module R (E j)] [∀ j, Coalgebra R (E j)]

/-- A finite product of coalgebras `E j`, regarded as a comodule along the map induced by a family
of coalgebra maps `i j : E j → H`, is the product of the comodules `E j`. -/
theorem corestrict_piCoalgHomDesc (i : ∀ j, E j →ₗc[R] H) :
    Corestrict (Pi.coalgHomDesc i) = pi (R := R) (C := H) E fun j ↦ Corestrict (i j) := by
  have h (j : J) : (Pi.coalgHomDesc i).toLinearMap ∘ₗ LinearMap.single R E j =
      (i j).toLinearMap := LinearMap.ext fun e ↦ Pi.coalgHomDesc_single i j e
  refine Comodule.ext (LinearMap.ext fun x ↦ ?_)
  rw [pi_coact_apply, corestrict_coact_apply, instSelf_coact, Pi.comul_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [corestrict_coact_apply, instSelf_coact, TensorProduct.map_map, TensorProduct.map_map, h,
    LinearMap.id_comp, LinearMap.id_comp, LinearMap.comp_id]

/-- The inclusion of the factor `E j` into the product of the `E j`, as a morphism of comodules over
`H` along coalgebra maps `i j : E j → H`. -/
def corestrictPiSingle (i : ∀ j, E j →ₗc[R] H) (j : J) :
    letI := Corestrict (M := E j) (i j)
    letI := Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    Hom R H (E j) (∀ j, E j) :=
  letI := Corestrict (M := E j) (i j)
  letI := Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
  { toLinearMap := LinearMap.single R E j
    map_coact := by
      rw [corestrict_piCoalgHomDesc i]
      let := pi (R := R) (C := H) E fun j ↦ Corestrict (i j)
      simpa only [piSingle_toLinearMap] using (piSingle E (fun j ↦ Corestrict (i j)) j).map_coact }

/-- The linear map underlying `Comodule.corestrictPiSingle` is `LinearMap.single`. -/
@[simp]
theorem corestrictPiSingle_toLinearMap (i : ∀ j, E j →ₗc[R] H) (j : J) :
    letI := Corestrict (M := E j) (i j)
    letI := Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    (corestrictPiSingle i j).toLinearMap = LinearMap.single R E j :=
  (rfl)

/-- The morphism `Comodule.corestrictPiSingle` places an element in the component `j`. -/
@[simp]
theorem corestrictPiSingle_apply (i : ∀ j, E j →ₗc[R] H) (j : J) (x : E j) :
    letI := Corestrict (M := E j) (i j)
    letI := Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    corestrictPiSingle i j x = Pi.single j x :=
  (rfl)

/-- The projection of the product of the `E j` onto the factor `E j`, as a morphism of comodules
over `H` along coalgebra maps `i j : E j → H`. It is in general not a map of coalgebras. -/
def corestrictPiProj (i : ∀ j, E j →ₗc[R] H) (j : J) :
    letI := Corestrict (M := E j) (i j)
    letI := Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    Hom R H (∀ j, E j) (E j) :=
  letI := Corestrict (M := E j) (i j)
  letI := Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
  { toLinearMap := LinearMap.proj j
    map_coact := by
      rw [corestrict_piCoalgHomDesc i]
      let := pi (R := R) (C := H) E fun j ↦ Corestrict (i j)
      simpa only [piProj_toLinearMap] using (piProj E (fun j ↦ Corestrict (i j)) j).map_coact }

/-- The linear map underlying `Comodule.corestrictPiProj` is `LinearMap.proj`. -/
@[simp]
theorem corestrictPiProj_toLinearMap (i : ∀ j, E j →ₗc[R] H) (j : J) :
    letI := Corestrict (M := E j) (i j)
    letI := Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    (corestrictPiProj i j).toLinearMap = LinearMap.proj j :=
  (rfl)

/-- The morphism `Comodule.corestrictPiProj` takes the component `j`. -/
@[simp]
theorem corestrictPiProj_apply (i : ∀ j, E j →ₗc[R] H) (j : J) (f : ∀ j, E j) :
    letI := Corestrict (M := E j) (i j)
    letI := Corestrict (M := ∀ j, E j) (Pi.coalgHomDesc i)
    corestrictPiProj i j f = f j :=
  (rfl)

end TauCeti.Comodule
