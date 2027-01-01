/-
Copyright (c) 2026 Robert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Product
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization

/-!
# Products of tori

Products of split tori are split over any commutative base ring: the product of their character
groups is still finitely generated and torsion-free. After extending scalars to an algebraic
closure, this also proves that products of tori over a field are tori. By induction the same holds
for the product of a finite family.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- Products of finite-rank split tori are split tori over any commutative ring. -/
theorem splitTorusCommHopfAlgProperty.tensorProduct (R : Type u) [CommRing R]
    (H K : FiniteTypeCommHopfAlgCat.{u, u} R)
    (hH : splitTorusCommHopfAlgProperty R H) (hK : splitTorusCommHopfAlgProperty R K) :
    splitTorusCommHopfAlgProperty R (FiniteTypeCommHopfAlgCat.tensorProduct H K) := by
  rw [splitTorusCommHopfAlgProperty_iff] at hH hK
  obtain ⟨n, ⟨e⟩⟩ := hH
  obtain ⟨m, ⟨f⟩⟩ := hK
  let G := SplitTorus.characterGroup (ULift.{u} (Fin n))
  let G' := SplitTorus.characterGroup (ULift.{u} (Fin m))
  exact (splitTorusCommHopfAlgProperty R).prop_of_iso
    (DiagonalizableGroup.productCoordinateRingIso R G G' ≪≫
      FiniteTypeCommHopfAlgCat.tensorProductCongr e f)
    (splitTorusCommHopfAlgProperty_coordinateRing R (FGCommGrpCat.of (G × G')))

/-- Products of tori over a field are tori. -/
theorem torusCommHopfAlgProperty.tensorProduct (k : Type u) [Field k]
    (H K : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : torusCommHopfAlgProperty k H) (hK : torusCommHopfAlgProperty k K) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.tensorProduct H K) := by
  rw [torusCommHopfAlgProperty_iff] at hH hK ⊢
  have h := splitTorusCommHopfAlgProperty.tensorProduct (AlgebraicClosure k)
    (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)
    (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) K)
    ((splitTorusCommHopfAlgProperty_iff _ _).2 hH)
    ((splitTorusCommHopfAlgProperty_iff _ _).2 hK)
  exact (splitTorusCommHopfAlgProperty_iff _ _).1 <|
    (splitTorusCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso
      (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso (AlgebraicClosure k) H K).symm h

/-- The product of a finite family of tori over a field is a torus. -/
theorem torusCommHopfAlgProperty.iteratedTensorProduct {k : Type u} [Field k] {ι : Type*} [Finite ι]
    {H : ι → FiniteTypeCommHopfAlgCat.{u, u} k} (hH : ∀ i, torusCommHopfAlgProperty k (H i)) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.iteratedTensorProduct k H) := by
  have hbase (X : CommHopfAlgCat.{u} k) (e : X ≃ₐ[k] k) :
      ∃ h, torusCommHopfAlgProperty k ⟨X, h⟩ := by
    -- Every element of `X` is a scalar, so the counit is the given isomorphism.
    have he : ⇑(Bialgebra.counitBialgHom k X) = e := funext fun x ↦ by
      obtain ⟨c, rfl⟩ : ∃ c, algebraMap k X c = x := ⟨e x, e.injective (e.commutes _)⟩
      rw [e.commutes, Bialgebra.counitBialgHom_apply, Bialgebra.counit_algebraMap,
        Algebra.algebraMap_self_apply]
    have hb : Function.Bijective (Bialgebra.counitBialgHom k X) := he ▸ e.bijective
    exact ⟨(finiteTypeCommHopfAlgProperty_iff X).2 (.equiv inferInstance e.symm),
      (torusCommHopfAlgProperty k).prop_of_iso
        (ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk (.ofBijective _ hb)).symm)
        (splitTorusCommHopfAlgProperty_trivial k).torus⟩
  obtain ⟨h, hP⟩ := CommHopfAlgCat.iteratedTensorProduct_induction k (fun i ↦ (H i).obj)
    (P := fun X ↦ ∃ h, torusCommHopfAlgProperty k ⟨X, h⟩) hbase
    (fun X Y ⟨hX, hPX⟩ ⟨hY, hPY⟩ ↦ ⟨_, tensorProduct k ⟨X, hX⟩ ⟨Y, hY⟩ hPX hPY⟩)
    fun i ↦ ⟨(H i).property, hH i⟩
  rwa [show FiniteTypeCommHopfAlgCat.iteratedTensorProduct k H = ⟨_, h⟩ from
    ObjectProperty.FullSubcategory.ext (FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj k H)]

end TauCeti
