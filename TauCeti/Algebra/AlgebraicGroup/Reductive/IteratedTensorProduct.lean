/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.Bialgebra.Equiv

/-!
# Finite products of reductive group schemes

A finite product of reductive group schemes over a commutative ring is reductive. This extends
`TauCeti.reductiveCommHopfAlgPropertyOver.tensorProduct` from two factors to a finite family. The
product of the empty family is the trivial group, which is the split torus of rank zero.

## Main results

* `TauCeti.reductiveCommHopfAlgPropertyOver_of_surjective_algebraMap`: the trivial group is
  reductive.
* `TauCeti.reductiveCommHopfAlgPropertyOver.iteratedTensorProduct`: a finite product of reductive
  group schemes is reductive.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- A finite-type affine group scheme whose coordinate ring is the base ring, that is, the trivial
group, is reductive. -/
theorem reductiveCommHopfAlgPropertyOver_of_surjective_algebraMap {R : Type u} [CommRing R]
    {H : FiniteTypeCommHopfAlgCat.{u, u} R} (hH : Function.Surjective (algebraMap R H)) :
    reductiveCommHopfAlgPropertyOver R H := by
  -- The trivial group is the split torus of rank zero.
  let G := SplitTorus.characterGroup (ULift.{u} (Fin 0))
  have hT : Function.Surjective (algebraMap R (DiagonalizableGroup.coordinateRing R G)) := by
    have : Subsingleton G := inferInstanceAs (Subsingleton (Multiplicative (_ →₀ ℤ)))
    let _ : Unique G := uniqueOfSubsingleton 1
    let e : DiagonalizableGroup.coordinateRing R G ≃ₐ[R] R := MonoidAlgebra.uniqueAlgEquiv R G
    exact fun x ↦ ⟨e x, by
      rw [← e.symm.commutes, Algebra.algebraMap_self_apply, e.symm_apply_apply]⟩
  let i : DiagonalizableGroup.coordinateRing R G ≅ H := ObjectProperty.isoMk _ <|
    _root_.CommHopfAlgCat.isoMk <| (Bialgebra.counitBialgEquivOfSurjective hT).trans
      (Bialgebra.counitBialgEquivOfSurjective hH).symm
  exact (reductiveCommHopfAlgPropertyOver R).prop_of_iso i
    (SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing R 0)

/-- **A finite product of reductive group schemes over a ring is reductive.** The product of the
empty family is the trivial group. -/
theorem reductiveCommHopfAlgPropertyOver.iteratedTensorProduct {R : Type u} [CommRing R]
    {ι : Type*} [Finite ι] {H : ι → CommHopfAlgCat.{u} R} [∀ i, Algebra.FiniteType R (H i)]
    (hH : ∀ i, reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R (H i))) :
    reductiveCommHopfAlgPropertyOver R
      (FiniteTypeCommHopfAlgCat.of R (CommHopfAlgCat.iteratedTensorProduct.{u, u} R H)) :=
  (CommHopfAlgCat.iteratedTensorProduct_induction.{u, u} R H
    (P := fun X ↦ ∃ _ : Algebra.FiniteType R X,
      reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R X))
    (fun _ e ↦ ⟨.equiv inferInstance e.symm,
      reductiveCommHopfAlgPropertyOver_of_surjective_algebraMap fun x ↦
        ⟨e x, by rw [← e.symm.commutes, Algebra.algebraMap_self_apply, e.symm_apply_apply]⟩⟩)
    (fun X Y ⟨_, hX⟩ ⟨_, hY⟩ ↦
      ⟨(FiniteTypeCommHopfAlgCat.tensorProduct (.of R X) (.of R Y)).property, hX.tensorProduct hY⟩)
    fun i ↦ ⟨inferInstance, hH i⟩).2

end TauCeti
