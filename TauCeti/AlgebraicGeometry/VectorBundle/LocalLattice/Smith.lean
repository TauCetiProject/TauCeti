/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.RegularLocus

/-!
# Local Smith exponents of rational bundle isomorphisms

Knizel defines poles and zeros of a q-connection by failure of regularity of the map
and of its inverse, respectively. We treat arbitrary generic isomorphisms of vector bundles.

At a DVR stalk we compare the source lattice with the target lattice pulled back along the
generic isomorphism. The order of the two arguments gives multiplication by a uniformizer
exponent one in rank one. Thus negative exponents detect poles and positive exponents detect
poles of the inverse. The multiset needs no choice of local frames or uniformizer.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**,
  6921–6954, Definition 1.6 (arXiv:1506.06718v2).
-/

public section

open CategoryTheory Module TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] {E F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)
    (h : (genericFiber X).obj F ≅ (genericFiber X).obj H)
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]

/-- The elementary divisors of the ordered pair `(g⁻¹(Fₓ), Eₓ)` in the generic fiber of `E`.
Multiplication by a uniformizer has exponent one in rank one, so negative exponents
record poles of `g` and positive ones record poles of its inverse. -/
noncomputable def smithExponents : Multiset ℤ :=
  (modifiedLattice g x).latticeElementaryDivisors X.functionField (E.localLattice x)

theorem smithExponents_def :
    smithExponents g x =
      (modifiedLattice g x).latticeElementaryDivisors X.functionField (E.localLattice x) := (rfl)

@[simp] theorem smithExponents_refl (E : FiniteLocallyFreeSheaf X) :
    smithExponents (Iso.refl ((genericFiber X).obj E)) x =
      Multiset.replicate (finrank X.functionField ((genericFiber X).obj E).obj) 0 := by
  simp only [smithExponents_def, modifiedLattice_refl, Submodule.latticeElementaryDivisors_self]

@[simp] theorem smithExponents_mapIso (φ : E ≅ F) :
    smithExponents ((genericFiber X).mapIso φ) x =
      Multiset.replicate (finrank X.functionField ((genericFiber X).obj E).obj) 0 := by
  simp only [smithExponents_def, modifiedLattice_mapIso, Submodule.latticeElementaryDivisors_self]

omit [IsDiscreteValuationRing (X.presheaf.stalk x)] in
private theorem exists_targetEquiv :
    ∃ e : F.localLattice x ≃ₗ[X.stalkSubring x] modifiedLattice g x,
      ∀ v, g.hom.hom (e v) = (v : ((genericFiber X).obj F).obj) := by
  let f := (((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv.restrictScalars
    (X.stalkSubring x))
  have hf : (F.localLattice x).map f.toLinearMap = modifiedLattice g x := by
    simp only [f, LinearEquiv.restrictScalars_toLinearMap, Iso.toLinearMap_toLinearEquiv,
      Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map, modifiedLattice_def]
  refine ⟨f.ofSubmodules _ _ hf, fun v ↦ ?_⟩
  rw [LinearEquiv.ofSubmodules_apply]
  simp only [f, LinearEquiv.restrictScalars_apply, Iso.toLinearEquiv_apply,
    Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map]
  exact Iso.inv_hom_id_apply g _

/-- A diagonal matrix in any pair of local frames computes the Smith exponents
when its entries are integral powers of a uniformizer, in any order. -/
theorem smithExponents_eq_of_basis {ι : Type*} [Fintype ι] {t : X.stalkSubring x}
    (ht : Irreducible t) (b : Basis ι (X.stalkSubring x) (E.localLattice x))
    (c : Basis ι (X.stalkSubring x) (F.localLattice x)) (a : ι → ℤ)
    (hbc : ∀ i, g.hom.hom (b i) = algebraMap _ X.functionField t ^ a i •
      (c i : ((genericFiber X).obj F).obj)) :
    smithExponents g x = Finset.univ.val.map a := by
  obtain ⟨e, he⟩ := exists_targetEquiv g x
  rw [smithExponents_def]
  refine Submodule.latticeElementaryDivisors_eq_of_basis _ _ ht (c.map e) b a fun i ↦ ?_
  have hi : Function.LeftInverse g.inv.hom g.hom.hom := Iso.hom_inv_id_apply g
  apply hi.injective
  rw [map_smul, Basis.map_apply, he, hbc]

/-- Any prescribed ordering of the Smith exponents can be realized in local frames.
In particular a distinguished exponent can be placed in any chosen coordinate. -/
theorem smithExponents_eq_iff_exists_basis {ι : Type*} [Fintype ι] {t : X.stalkSubring x}
    (ht : Irreducible t) (a : ι → ℤ) :
    smithExponents g x = Finset.univ.val.map a ↔
      ∃ (b : Basis ι (X.stalkSubring x) (E.localLattice x))
        (c : Basis ι (X.stalkSubring x) (F.localLattice x)),
        ∀ i, g.hom.hom (b i) = algebraMap _ X.functionField t ^ a i •
          (c i : ((genericFiber X).obj F).obj) := by
  refine ⟨fun h ↦ ?_, fun ⟨b, c, hbc⟩ ↦ smithExponents_eq_of_basis g x ht b c a hbc⟩
  obtain ⟨e, he⟩ := exists_targetEquiv g x
  obtain ⟨c, b, hbc⟩ := Submodule.exists_basis_of_latticeElementaryDivisors_eq ht
    ((smithExponents_def g x).symm.trans h)
  refine ⟨b, c.map e.symm, fun i ↦ ?_⟩
  rw [hbc, map_smul, Basis.map_apply, ← he (e.symm (c i)), e.apply_symm_apply]

/-- Every uniformizer admits source and target frames in which the generic isomorphism
is diagonal with the Smith exponents in nondecreasing order. -/
theorem exists_basis_smithExponents {t : X.stalkSubring x} (ht : Irreducible t) :
    ∃ (a : Fin (finrank X.functionField ((genericFiber X).obj E).obj) → ℤ)
      (b : Basis _ (X.stalkSubring x) (E.localLattice x))
      (c : Basis _ (X.stalkSubring x) (F.localLattice x)),
      Monotone a ∧ smithExponents g x = Finset.univ.val.map a ∧
        ∀ i, g.hom.hom (b i) = algebraMap _ X.functionField t ^ a i •
          (c i : ((genericFiber X).obj F).obj) := by
  obtain ⟨a, _, _, ha, hD, -⟩ := (modifiedLattice g x).exists_basis_latticeElementaryDivisors
    (E.localLattice x) ht (K := X.functionField)
  have h := (smithExponents_def g x).trans hD
  obtain ⟨b, c, hbc⟩ := (smithExponents_eq_iff_exists_basis g x ht a).mp h
  exact ⟨a, b, c, ha, h, hbc⟩

@[simp] theorem card_smithExponents :
    (smithExponents g x).card = finrank X.functionField ((genericFiber X).obj E).obj :=
  Submodule.card_latticeElementaryDivisors _ _

/-- All exponents are nonnegative exactly when `g` carries the source lattice into the
target lattice at `x`, equivalently when `g` has no pole there. -/
theorem forall_smithExponents_nonneg_iff :
    (∀ a ∈ smithExponents g x, 0 ≤ a) ↔
      Set.MapsTo g.hom.hom (E.localLattice x) (F.localLattice x) := by
  rw [smithExponents_def, Submodule.forall_latticeElementaryDivisors_nonneg_iff]
  exact forall_congr' fun v ↦ forall_congr' fun _ ↦ mem_modifiedLattice_iff g x v

/-- The Smith type is trivial precisely at points of regular invertibility. -/
theorem forall_smithExponents_eq_zero_iff :
    (∀ a ∈ smithExponents g x, a = 0) ↔
      (E.localLattice x).map (g.hom.hom.hom.restrictScalars (X.stalkSubring x)) =
        F.localLattice x := by
  rw [← Multiset.eq_replicate_card, card_smithExponents, smithExponents_def,
    Submodule.latticeElementaryDivisors_eq_replicate_zero_iff]
  simpa only [modifiedLattice_refl, Iso.refl_inv, Category.id_comp, eq_comm] using
    (map_localLattice_eq_iff_modifiedLattice_eq (Iso.refl _) g x).symm

private theorem smithExponents_trans_relative :
    (modifiedLattice (g ≪≫ h) x).latticeElementaryDivisors X.functionField
      (modifiedLattice g x) = smithExponents h x := by
  simpa only [modifiedLattice_trans, modifiedLattice_def g, Iso.toLinearMap_toLinearEquiv,
    Functor.mapIso_hom, Iso.symm_hom, ObjectProperty.ι_map, smithExponents_def] using
    Submodule.latticeElementaryDivisors_map (modifiedLattice h x) (F.localLattice x)
      (((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv)

/-- Inversion negates all exponents. -/
@[simp] theorem smithExponents_symm :
    smithExponents g.symm x = (smithExponents g x).map Neg.neg := by
  rw [← smithExponents_trans_relative g g.symm x, Iso.self_symm_id]
  simpa only [modifiedLattice_refl, smithExponents_def] using
    Submodule.latticeElementaryDivisors_swap (modifiedLattice g x) (E.localLattice x)

/-- The sum of the Smith exponents measures the index of the image of the source
lattice in the target lattice. The image is the modified lattice for the inverse. -/
theorem lengthIndex_modifiedLattice_symm_eq_sum_smithExponents :
    (F.localLattice x).lengthIndex (modifiedLattice g.symm x) = (smithExponents g x).sum := by
  rw [← Submodule.neg_lengthIndex,
    Submodule.lengthIndex_eq_sum_latticeElementaryDivisors X.functionField,
    ← smithExponents_def, smithExponents_symm, Multiset.sum_map_neg, neg_neg, Multiset.map_id']

/-- All exponents are nonpositive exactly when the inverse carries the target lattice
into the source lattice at `x`, equivalently when the inverse has no pole there. -/
theorem forall_smithExponents_nonpos_iff :
    (∀ a ∈ smithExponents g x, a ≤ 0) ↔
      Set.MapsTo g.inv.hom (F.localLattice x) (E.localLattice x) := by
  simpa using forall_smithExponents_nonneg_iff g.symm x

/-- The local sum of exponents is additive under composition. -/
theorem sum_smithExponents_trans :
    (smithExponents (g ≪≫ h) x).sum =
      (smithExponents g x).sum + (smithExponents h x).sum := by
  rw [← smithExponents_trans_relative g h x, add_comm]
  simp only [smithExponents_def, ← Submodule.lengthIndex_eq_sum_latticeElementaryDivisors]
  exact (Submodule.lengthIndex_add_lengthIndex X.functionField _ _ _).symm

/-- A change of source preserving the lattice at this point leaves the Smith type unchanged. -/
theorem smithExponents_trans_of_modifiedLattice_eq_left
    (hg : modifiedLattice g x = E.localLattice x) :
    smithExponents (g ≪≫ h) x = smithExponents h x := by
  simpa only [hg, smithExponents_def] using smithExponents_trans_relative g h x

/-- Postcomposing with a generic isomorphism `h` that identifies the lattices at `x`
preserves all Smith exponents. -/
theorem smithExponents_trans_of_modifiedLattice_eq_right
    (hh : modifiedLattice h x = F.localLattice x) :
    smithExponents (g ≪≫ h) x = smithExponents g x := by
  simp only [smithExponents_def, modifiedLattice_trans, hh, modifiedLattice_def g]

/-- On a Noetherian space the Smith type is trivial outside finitely many prime divisors. -/
theorem finite_setOf_exists_smithExponents_ne_zero [NoetherianSpace X]
    [∀ p : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk p)] :
    {p : CodimensionOnePoint X | ∃ a ∈ smithExponents g p, a ≠ 0}.Finite := by
  refine (E.finite_setOfPred_image_localLattice_ne F
    ((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv).subset ?_
  rintro p ⟨a, ha, hne⟩ he
  apply hne
  apply (forall_smithExponents_eq_zero_iff g p).mpr _ a ha
  apply SetLike.coe_injective
  rw [Submodule.map_coe, LinearMap.coe_restrictScalars]
  have heq : ⇑((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv = ⇑g.hom.hom := by
    funext v
    rw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, ObjectProperty.ι_map]
  rwa [heq] at he

-- Provide the intermediate PID instance explicitly for elaboration of Ring.ordFrac.
local instance : IsNoetherianRing (X.stalkSubring x) := by
  have : IsPrincipalIdealRing (X.stalkSubring x) := inferInstance
  infer_instance

/-- In arbitrary local frames the sum is the order of the determinant of the matrix. -/
theorem sum_smithExponents_eq_log_ordFrac_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι (X.stalkSubring x) (E.localLattice x))
    (c : Basis ι (X.stalkSubring x) (F.localLattice x)) :
    (smithExponents g x).sum = WithZero.log (Ring.ordFrac (X.stalkSubring x)
      (LinearMap.toMatrix (b.extendOfIsFullLattice X.functionField)
        (c.extendOfIsFullLattice X.functionField) g.hom.hom.hom).det) := by
  have ht := Submodule.lengthIndex_map_right_eq_log_ordFrac_det_toMatrix X.functionField b c
    ((finiteProjectiveModules _).ι.mapIso g).toLinearEquiv
  simp only [Iso.toLinearMap_toLinearEquiv, Functor.mapIso_hom, ObjectProperty.ι_map] at ht
  rwa [← modifiedLattice_symm, lengthIndex_modifiedLattice_symm_eq_sum_smithExponents] at ht

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
