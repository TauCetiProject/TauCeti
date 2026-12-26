/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-!
# The root pairing on a lattice that contains the roots

Let `P` be a root pairing on `M` and `N` with finitely many roots, and let `f : M' → M` be an
injective linear map, from a reflexive module without additive torsion, whose image contains the
roots of `P`. Then the roots of `P`, lifted to `M'`, and the coroots of `P`, restricted along `f`,
form a root pairing on `M'` and its dual. The roots and coroots pair as those of `P`, and `f` is a
morphism from the new root pairing to `P`.

If `P` is a semisimple simply connected root datum over `ℤ`, then `M` is its weight lattice. The
lattices `M'` between the root lattice and `M` give the root data between `P` and the adjoint root
datum.

## Main definitions

* `RootPairing.comapWeight`: the root pairing on `M'` and its dual.
* `RootPairing.comapWeightHom`: the morphism to `P` given by `f`.
* `RootPairing.comapWeightEquiv`: this morphism as an equivalence, if `f` is surjective.

## Main results

* `RootPairing.comapWeight_pairing`: the pairings of roots with coroots are those of `P`.
* `RootPairing.corootKer_comapWeight`: an element of `M'` pairs to zero with all coroots exactly
  when its image under `f` does.
* `RootPairing.isReduced_comapWeight`: if `P` is reduced, then so is the new root pairing.
* `RootPairing.isValuedIn_comapWeight`: if the pairings of `P` lie in a coefficient ring `S`, then
  so do those of the new root pairing. By `RootPairing.comapWeight_pairingIn` they have the same
  values in `S`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXI, Lemme 6.5.1.
-/

public section

open Function Module Set

namespace RootPairing

variable {ι R M N M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [Finite ι] [HasUniqueDiv M']

/-- The coroots of `P`, restricted along `f`, are distinct. -/
private theorem injective_coroot'_comp (P : RootPairing ι R M N) (f : M' →ₗ[R] M)
    (hf : Injective f) (root : ι → M') (h : ∀ i, f (root i) = P.root i) :
    Injective fun i ↦ P.coroot' i ∘ₗ f := fun i j hij ↦ by
  -- If two of them agree, then the corresponding lifted roots are equal, since the reflections
  -- permute the finite set of lifts.
  have two (k : ι) : (P.coroot' k ∘ₗ f) (root k) = 2 := by simp [h]
  have maps (k : ι) : MapsTo (preReflection (root k) (P.coroot' k ∘ₗ f)) (range root)
      (range root) := by
    rintro _ ⟨l, rfl⟩
    exact ⟨P.reflectionPerm k l, hf (by simp [h, preReflection_apply, reflection_apply])⟩
  have hroot : root i = root j :=
    eq_of_mapsTo_reflection_of_mem (finite_range root) (two i) (two j)
      ((LinearMap.congr_fun hij _).symm.trans (two i)) ((LinearMap.congr_fun hij _).trans (two j))
      (maps i) (maps j) (mem_range_self j)
  exact P.root.injective (by rw [← h, ← h, hroot])

variable [IsReflexive R M']

/-- The root pairing on `M'` and its dual, for an injective linear map `f : M' → M` whose image
contains the roots of `P`. Its roots are the lifts `root` of the roots of `P`, and its coroots are
the coroots of `P`, as linear forms on `M`, composed with `f`. -/
noncomputable def comapWeight (P : RootPairing ι R M N) (f : M' →ₗ[R] M) (hf : Injective f)
    (root : ι → M') (h : ∀ i, f (root i) = P.root i) : RootPairing ι R M' (Dual R M') where
  toLinearMap := Dual.eval R M'
  root := ⟨root, .of_comp (f := f) (by simpa only [comp_def, h] using P.root.injective)⟩
  coroot := ⟨fun i ↦ P.coroot' i ∘ₗ f, P.injective_coroot'_comp f hf root h⟩
  root_coroot_two i := by simp [h]
  reflectionPerm := P.reflectionPerm
  reflectionPerm_root i j := hf (by simp [h, reflection_apply])
  reflectionPerm_coroot i j := by ext m; simp [h, coreflection_apply]

variable (P : RootPairing ι R M N) (f : M' →ₗ[R] M) (hf : Injective f) (root : ι → M')
  (h : ∀ i, f (root i) = P.root i)

@[simp]
theorem comapWeight_toLinearMap : (P.comapWeight f hf root h).toLinearMap = Dual.eval R M' :=
  (rfl)

@[simp]
theorem comapWeight_root (i : ι) : (P.comapWeight f hf root h).root i = root i :=
  (rfl)

@[simp]
theorem comapWeight_coroot (i : ι) :
    (P.comapWeight f hf root h).coroot i = P.coroot' i ∘ₗ f :=
  (rfl)

@[simp]
theorem comapWeight_reflectionPerm :
    (P.comapWeight f hf root h).reflectionPerm = P.reflectionPerm :=
  (rfl)

/-- The roots and coroots of the root pairing on `M'` pair as those of `P`. -/
@[simp]
theorem comapWeight_pairing (i j : ι) :
    (P.comapWeight f hf root h).pairing i j = P.pairing i j := by
  simp [← root_coroot_eq_pairing, h]

/-- The map `f` as a morphism of root pairings, from the one on `M'` to `P`. On coweights it sends
`y : N` to the linear form `x ↦ ⟨f x, y⟩`. -/
noncomputable def comapWeightHom : (P.comapWeight f hf root h).Hom P where
  weightMap := f
  coweightMap := f.dualMap ∘ₗ P.toLinearMap.flip
  indexEquiv := .refl ι
  weight_coweight_transpose := by ext; simp
  root_weightMap := by ext; simp [h]
  coroot_coweightMap := by ext; simp

@[simp]
theorem comapWeightHom_weightMap : (P.comapWeightHom f hf root h).weightMap = f :=
  (rfl)

@[simp]
theorem comapWeightHom_coweightMap :
    (P.comapWeightHom f hf root h).coweightMap = f.dualMap ∘ₗ P.toLinearMap.flip :=
  (rfl)

@[simp]
theorem comapWeightHom_indexEquiv : (P.comapWeightHom f hf root h).indexEquiv = .refl ι :=
  (rfl)

/-- If `f` is also surjective, then it is an equivalence from the root pairing on `M'` to `P`. -/
noncomputable def comapWeightEquiv (hf' : Surjective f) : (P.comapWeight f hf root h).Equiv P where
  toHom := P.comapWeightHom f hf root h
  bijective_weightMap := ⟨hf, hf'⟩
  bijective_coweightMap := by
    have hf₂ : Bijective f := ⟨hf, hf'⟩
    have hcoweight : (P.comapWeightHom f hf root h).coweightMap =
        P.flip.toPerfPair.trans (LinearEquiv.ofBijective f hf₂).dualMap := by ext; simp
    rw [hcoweight]
    exact LinearEquiv.bijective _

@[simp]
theorem comapWeightEquiv_toHom (hf' : Surjective f) :
    (P.comapWeightEquiv f hf root h hf').toHom = P.comapWeightHom f hf root h :=
  (rfl)

/-- The central kernel of the root pairing on `M'` is the preimage of that of `P` under `f`. -/
@[simp]
theorem corootKer_comapWeight :
    (P.comapWeight f hf root h).corootKer = P.corootKer.comap f := by
  rw [← (P.comapWeightHom f hf root h).comap_corootKer, comapWeightHom_weightMap]

/-- If `P` is reduced, then so is the root pairing on `M'`. -/
instance isReduced_comapWeight [P.IsReduced] : (P.comapWeight f hf root h).IsReduced :=
  (P.comapWeightHom f hf root h).isReduced_source

/-- If the pairings of `P` lie in a coefficient ring `S`, then so do those of the root pairing on
`M'`. -/
instance isValuedIn_comapWeight (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    (P.comapWeight f hf root h).IsValuedIn S :=
  (P.comapWeightHom f hf root h).isValuedIn_source S

@[simp]
theorem comapWeight_pairingIn (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] (i j : ι) :
    (P.comapWeight f hf root h).pairingIn S i j = P.pairingIn S i j := by
  simp only [pairingIn, comapWeight_pairing]

end RootPairing
