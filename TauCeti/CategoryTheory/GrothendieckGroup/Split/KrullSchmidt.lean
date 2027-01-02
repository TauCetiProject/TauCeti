/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Sum

/-!
# Split Grothendieck coordinates from Krull–Schmidt decompositions

A pairwise nonisomorphic family of objects with local endomorphism rings freely
generates split K₀ when every object is a finite biproduct of members of the family.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w

namespace TauCeti.SplitK0

variable {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
  {ι : Type*} (P : ι → D)
  (hlocal : ∀ i, IsLocalRing (End (P i)))
  (hdistinct : ∀ i j, Nonempty (P i ≅ P j) → i = j)

local instance : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D

include hlocal hdistinct in
private theorem sum_eq_of_biproduct_iso {I J : Type*} [Fintype I] [Fintype J]
    {a : I → ι} {b : J → ι} (e : (⨁ fun i => P (a i)) ≅ ⨁ fun j => P (b j)) :
    (∑ i, Finsupp.single (a i) (1 : ℤ)) = ∑ j, Finsupp.single (b j) 1 := by
  classical
  obtain ⟨σ, hσ⟩ := exists_equiv_iso_of_biproduct_iso_of_isLocalRing
    (fun i => P (a i)) (fun j => P (b j)) (fun i => hlocal (a i)) (fun j => hlocal (b j)) e
  exact Fintype.sum_equiv σ _ _ fun i =>
    congrArg (fun j => Finsupp.single j 1) (hdistinct _ _ (hσ i))

variable (hdecomp : ∀ X : D, ∃ (n : ℕ) (a : Fin n → ι), Nonempty (X ≅ ⨁ fun i => P (a i)))

private structure Decomposition (X : D) where
  size : ℕ
  index : Fin size → ι
  iso : X ≅ ⨁ fun i => P (index i)

private noncomputable def chooseDecomposition (X : D) : Decomposition P X :=
  Classical.choice (by
    obtain ⟨n, a, ⟨e⟩⟩ := hdecomp X
    exact ⟨⟨n, a, e⟩⟩)

private noncomputable def multiplicity : SplitK0.AdditiveInvariant D (ι →₀ ℤ) where
  obj X := ∑ i, Finsupp.single ((chooseDecomposition P hdecomp X).index i) 1
  map_iso {X Y} e := sum_eq_of_biproduct_iso P hlocal hdistinct
    ((chooseDecomposition P hdecomp X).iso.symm ≪≫ e ≪≫ (chooseDecomposition P hdecomp Y).iso)
  map_biprod X Y := by
    let DX := chooseDecomposition P hdecomp X
    let DY := chooseDecomposition P hdecomp Y
    let DXY := chooseDecomposition P hdecomp (X ⊞ Y)
    let e := DXY.iso.symm ≪≫ biprod.mapIso DX.iso DY.iso ≪≫
      (biproductSumIso (fun i => P (DX.index i)) (fun j => P (DY.index j))).symm
    let e' := biproduct.mapIso
      (f := Sum.elim (fun i => P (DX.index i)) (fun j => P (DY.index j)))
      (g := fun k => P (Sum.elim DX.index DY.index k))
      (fun k => by cases k <;> exact Iso.refl _)
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
      sum_eq_of_biproduct_iso P hlocal hdistinct (e ≪≫ e')

private theorem multiplicity_of_iso_biproduct {I : Type*} [Fintype I] {X : D} (a : I → ι)
    (e : X ≅ ⨁ fun i => P (a i)) :
    (multiplicity P hlocal hdistinct hdecomp).obj X = ∑ i, Finsupp.single (a i) 1 :=
  sum_eq_of_biproduct_iso P hlocal hdistinct ((chooseDecomposition P hdecomp X).iso.symm ≪≫ e)

private theorem multiplicity_obj_family (j : ι) :
    (multiplicity P hlocal hdistinct hdecomp).obj (P j) = Finsupp.single j 1 := by
  simpa using multiplicity_of_iso_biproduct P hlocal hdistinct hdecomp (fun _ : Unit => j)
    (biproductUniqueIso (fun _ : Unit => P j)).symm

variable [EssentiallySmall.{w} D]

/-- The equivalence sending each split class to its Krull–Schmidt multiplicities for the
chosen family. -/
noncomputable def krullSchmidtCoordinates : SplitK0.{w} D ≃+ (ι →₀ ℤ) := by
  let f := SplitK0.lift (multiplicity P hlocal hdistinct hdecomp)
  let g : (ι →₀ ℤ) →+ SplitK0.{w} D :=
    (Finsupp.linearCombination ℤ fun i => (SplitK0.of (P i) : SplitK0.{w} D)).toAddMonoidHom
  have hg (j : ι) (n : ℤ) : g (Finsupp.single j n) = n • SplitK0.of (P j) :=
    Finsupp.linearCombination_single _ _ _
  refine AddMonoidHom.toAddEquiv f g ?_ ?_
  · apply SplitK0.hom_ext
    intro X
    let DX := chooseDecomposition P hdecomp X
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, SplitK0.lift_of,
      multiplicity_of_iso_biproduct P hlocal hdistinct hdecomp DX.index DX.iso,
      map_sum, SplitK0.of_congr DX.iso, SplitK0.of_biproduct]
    simp only [hg, one_zsmul]
  · apply Finsupp.addHom_ext
    intro j n
    rw [AddMonoidHom.comp_apply, hg, map_zsmul, SplitK0.lift_of,
      multiplicity_obj_family, AddMonoidHom.id_apply, Finsupp.smul_single']
    simp

/-- Any finite biproduct decomposition computes the coordinates of an object class. -/
theorem krullSchmidtCoordinates_of_iso_biproduct {I : Type*} [Fintype I] {X : D}
    (a : I → ι) (e : X ≅ ⨁ fun i => P (a i)) :
    krullSchmidtCoordinates P hlocal hdistinct hdecomp (SplitK0.of X : SplitK0.{w} D) =
      ∑ i, Finsupp.single (a i) 1 :=
  (SplitK0.lift_of _ X).trans (multiplicity_of_iso_biproduct P hlocal hdistinct hdecomp a e)

/-- The class of a family member is the corresponding coordinate vector. -/
@[simp]
theorem krullSchmidtCoordinates_of_family (j : ι) :
    krullSchmidtCoordinates P hlocal hdistinct hdecomp (SplitK0.of (P j) : SplitK0.{w} D) =
      Finsupp.single j 1 :=
  (SplitK0.lift_of _ (P j)).trans (multiplicity_obj_family P hlocal hdistinct hdecomp j)

end TauCeti.SplitK0
