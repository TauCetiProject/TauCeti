/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.BaseChange

/-!
# Changing coordinates on the source of a cosimplicial scalar extension

A coface-compatible basis over a cosimplicial algebra may be transported along
an isomorphism of the source. The coefficients in the resulting quasi-isomorphism
are modules over the original, uncoordinatized source.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe u v

namespace CategoryTheory.CosimplicialObject

variable {k : Type u} [CommRing k] {A B T : CosimplicialObject (CommAlgCat.{v} k)}
  (e : T ≅ A) (f : A ⟶ B)

/-- Transport the basis over the source of a scalar extension. -/
def basisViaIso {ι : Type*} (i : SimplexCategory)
    (b : letI := moduleVia f
      Module.Basis ι (A.obj i) (B.obj i)) :
    letI := moduleVia (e.hom ≫ f)
    Module.Basis ι (T.obj i) (B.obj i) :=
  letI := moduleVia f
  letI := moduleVia (e.hom ≫ f)
  b.mapCoeffs (CommAlgCat.algEquivOfIso (e.app i)).symm.toRingEquiv (fun a x ↦ by
    change (f.app i).hom ((e.hom.app i).hom ((e.inv.app i).hom a)) * x = (f.app i).hom a * x
    exact congrArg (fun t ↦ (f.app i).hom t * x) (ConcreteCategory.congr_hom
      (e.inv_hom_id_app i) a))

lemma basisViaIso_apply {ι : Type*} (i : SimplexCategory)
    (b : letI := moduleVia f
      Module.Basis ι (A.obj i) (B.obj i)) (j : ι) :
    basisViaIso e f i b j = b j := by
  let := moduleVia f
  let := moduleVia (e.hom ≫ f)
  unfold basisViaIso
  exact Module.Basis.mapCoeffs_apply _ _ _ _

/-- A coface-compatible basis in coordinates proves descent for arbitrary coefficients
over the source before choosing coordinates. -/
theorem IsSemilinearOver.quasiIso_toBaseChange_of_iso
    {X : CosimplicialObject (ModuleCat.{v} k)}
    [∀ i, Module (T.obj i) (X.obj i)] [∀ i, IsScalarTower k (T.obj i) (X.obj i)]
    (hX : T.IsSemilinearOver X) {S : Type*} [Zero S]
    (b : ∀ n : ℕ, letI := moduleVia f
      Module.Basis (Fin (n + 1) → S) (A.obj ⦋n⦌) (B.obj ⦋n⦌))
    (hb : ∀ (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 1) → S),
      (B.δ i).hom (b n a) = b (n + 1) (i.insertNth 0 a))
    (hzero : ∀ n, b n 0 = 1) :
    QuasiIso ((alternatingCofaceMapComplex _).map (hX.toBaseChange (e.hom ≫ f))) :=
  hX.quasiIso_toBaseChange _ (fun n ↦ basisViaIso e f ⦋n⦌ (b n))
    (fun n i a ↦ by rw [basisViaIso_apply, basisViaIso_apply, hb])
    (fun n ↦ by rw [basisViaIso_apply, hzero])

end CategoryTheory.CosimplicialObject
