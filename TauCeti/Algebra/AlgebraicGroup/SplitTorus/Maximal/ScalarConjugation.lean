/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Equiv
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation
import TauCeti.Algebra.Algebra.Hom

/-!
# Conjugates of split maximal tori by automorphisms of the base

Let `L` be an algebra over a commutative ring `k` and let `G` be an affine group over `k`. An
automorphism `σ` of `L` over `k` acts on `L ⊗[k] H`, where `H` is the coordinate algebra of `G`, and
so it carries a parametrized split maximal torus `T` of `G_L`, which need not be defined over `k`,
to another one, the conjugate `T.scalarConj σ`. The character of the conjugate with coordinates `χ`
is the conjugate by `σ` of the character of `T` with coordinates `χ`.

Suppose that `L` has connected prime spectrum, for instance that `L` is a field. If the closed
subgroup of `T` is stable under `σ`, for instance if it is defined over `k`, then the conjugate is a
reparametrization of `T`. The automorphism of the character lattice which occurs here records the
action of `σ` on the characters of the torus.

## Main declarations

* `TauCeti.SplitMaximalTorus.scalarConj`: the conjugate of a split maximal torus, characterized by
  `TauCeti.SplitMaximalTorus.hom_scalarConj_coordinateMap_smul`.
* `TauCeti.SplitMaximalTorus.scalarConj_one`, `TauCeti.SplitMaximalTorus.scalarConj_mul`: the
  action laws.
* `TauCeti.SplitMaximalTorus.scalarConj_baseChange`: a parametrized torus defined over `k` is fixed.
* `TauCeti.SplitMaximalTorus.scalarConj_comapOfIso_baseChange`: a parametrized torus defined over an
  intermediate ring `K` is fixed by the automorphisms fixing `K`.
* `TauCeti.SplitMaximalTorus.scalarConj_reindex`, `TauCeti.SplitMaximalTorus.scalarConj_comapOfIso`:
  compatibility with reparametrization and with transport along isomorphisms.
* `TauCeti.SplitMaximalTorus.comapOfIso_scalarConjIso_eq_reindex`: the conjugate of an isomorphism
  which matches two stable tori matches them too.
* `TauCeti.SplitMaximalTorus.nontrivialAdjointWeights_scalarConj`,
  `TauCeti.SplitMaximalTorus.weylGroup_scalarConj`: the conjugate torus has the same roots and the
  same Weyl group.
* `TauCeti.SplitMaximalTorus.exists_scalarConj_eq_reindex_iff`: if `L` has connected prime
  spectrum, the conjugate is a reparametrization exactly when `σ` preserves the closed subgroup.
* `TauCeti.SplitMaximalTorus.exists_scalarConj_eq_reindex`: in particular this holds if the closed
  subgroup is defined over `k`.
* `TauCeti.SplitMaximalTorus.scalarAction`: the resulting action on the character lattice, with
  `TauCeti.SplitMaximalTorus.hom_coordinateMap_smul_eq_scalarAction`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.SplitMaximalTorus

universe u

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

section Along

variable {M : Type u} [CommRing M] [Algebra k M] [Algebra L M] [IsScalarTower k L M]

/-- Restriction to the torus base changed along `f : L → M` is the original restriction, with `f`
applied to the coefficients. -/
private theorem hom_comapOfIso_baseChange_coordinateMap_map
    (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r) (f : L →ₐ[k] M)
    (hf : ∀ a, algebraMap L M a = f a) (x : L ⊗[k] H) :
    ((T.baseChange M).comapOfIso (CommHopfAlgCat.baseChangeTowerIso k M H).symm).coordinateMap.hom
        (Algebra.TensorProduct.map f (.id k H) x) =
      MonoidAlgebra.mapAlgHom _ f (T.coordinateMap.hom x) := by
  obtain rfl : IsScalarTower.toAlgHom k L M = f := AlgHom.ext hf
  rw [← CommHopfAlgCat.baseChangeTowerIso_hom_one_tmul, comapOfIso_coordinateMap,
    CommHopfAlgCat.hom_comp, BialgHom.comp_apply, Iso.symm_hom,
    _root_.CommHopfAlgCat.inv_hom_apply, baseChange_coordinateMap_hom_one_tmul]
  ext
  simp [Algebra.ofId_apply]

/-- Applying `f : L → M` to the coefficients of a vector of weight `α` of the Lie algebra gives a
vector of weight `α` for the torus base changed along `f`. -/
private theorem cotangentDualBaseChangeEquiv_map_mem_adjointWeightSpace
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r) (f : L →ₐ[k] M)
    (hf : ∀ a, algebraMap L M a = f a) {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    {z : L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hz : Derivation.cotangentDualBaseChangeEquiv k L H z ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom α) :
    Derivation.cotangentDualBaseChangeEquiv k M H
        (TensorProduct.map f.toLinearMap .id z) ∈
      Derivation.adjointWeightSpace ((T.baseChange M).comapOfIso
        (CommHopfAlgCat.baseChangeTowerIso k M H).symm).coordinateMap.hom α := by
  obtain rfl : IsScalarTower.toAlgHom k L M = f := AlgHom.ext hf
  have h := (Derivation.adjointWeightSpaceEquiv
    (CommHopfAlgCat.ofIso (CommHopfAlgCat.baseChangeTowerIso k M H).symm) _ α
    ⟨_, T.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace M hz 1⟩).property
  rw [Derivation.coe_adjointWeightSpaceEquiv_apply, CommHopfAlgCat.coe_ofIso,
    Iso.symm_hom] at h
  rw [comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp, Iso.symm_hom,
    ← Derivation.dualCotangentMap_baseChangeTowerBialgEquiv_symm_cotangentDualBaseChangeEquiv,
    ← CommHopfAlgCat.hom_baseChangeTowerIso_inv]
  exact h

/-- The roots of the base change of a torus along an injective map `L → M`, read in `M ⊗[k] H`. -/
private theorem nontrivialAdjointWeights_comapOfIso_baseChange
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
    (h : Function.Injective (algebraMap L M)) :
    Derivation.nontrivialAdjointWeights ((T.baseChange M).comapOfIso
        (CommHopfAlgCat.baseChangeTowerIso k M H).symm).coordinateMap.hom =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  have : FaithfulSMul L M := (faithfulSMul_iff_algebraMap_injective L M).mpr h
  rw [hom_comapOfIso_coordinateMap, Derivation.nontrivialAdjointWeights_comp_bialgEquiv,
    nontrivialAdjointWeights_baseChange]

/-- The Weyl group of a torus is contained in that of its base change to `M`, read in
`M ⊗[k] H`. -/
private theorem weylGroup_le_weylGroup_comapOfIso_baseChange [ConnectedSpace (PrimeSpectrum L)]
    [ConnectedSpace (PrimeSpectrum M)]
    (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
      BialgHom.weylGroup ((T.baseChange M).comapOfIso
        (CommHopfAlgCat.baseChangeTowerIso k M H).symm).coordinateMap.hom
          (SplitMaximalTorus.surjective _) := fun w hw ↦ by
  have hw' := BialgHom.mem_weylGroup_of_baseChange T.surjective (T.baseChange M).surjective
    (baseChange_coordinateMap_hom_one_tmul M T) hw
  have h : ((MulEquiv.refl (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))).symm.trans w).trans
      (.refl _) = w := MulEquiv.ext fun x ↦ by simp
  rw [← h] at hw'
  refine (BialgHom.symm_trans_trans_mem_weylGroup_iff_of_comp_eq (u := .refl _)
    (f := CommHopfAlgCat.ofIso (CommHopfAlgCat.baseChangeTowerIso k M H).symm)
    (SplitMaximalTorus.surjective _) (T.baseChange M).surjective ?_).mp hw'
  rw [hom_comapOfIso_coordinateMap]
  rw [MonoidAlgebra.domCongrBialgEquiv_toBialgHom, MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.toMonoidHom_refl, MonoidAlgebra.mapDomainBialgHom_id, BialgHom.id_comp]

end Along

variable (σ τ : L ≃ₐ[k] L) (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)

/-- **The conjugate of a split maximal torus by an automorphism `σ` of the base.** It is the base
change of the torus along `σ : L → L`, read in the same group, which is defined over `k`.

The algebra structure `σ` on `L` is local to the definition, so that no second global instance
`Algebra L L` arises; see `TauCeti.SplitMaximalTorus.scalarConj_eq_comapOfIso_baseChange`. -/
noncomputable def scalarConj : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r :=
  letI : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  (T.baseChange L).comapOfIso (CommHopfAlgCat.baseChangeTowerIso k L H).symm

/-- The conjugate torus is the base change of `T` to `L`, for the algebra structure `σ : L → L`,
transported along the tower identification. -/
theorem scalarConj_eq_comapOfIso_baseChange :
    letI : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
    haveI := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
    T.scalarConj σ =
      (T.baseChange L).comapOfIso (CommHopfAlgCat.baseChangeTowerIso k L H).symm :=
  (rfl)

/-- **The coordinate map of the conjugate torus** is the conjugate of the coordinate map: `σ • x`
restricts to the restriction of `x`, with `σ` applied to its coefficients. -/
@[simp]
theorem hom_scalarConj_coordinateMap_smul (x : L ⊗[k] H) :
    (T.scalarConj σ).coordinateMap.hom (σ • x) =
      MonoidAlgebra.mapAlgHom _ (σ : L →ₐ[k] L) (T.coordinateMap.hom x) := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [← ScalarAut.algebraTensorProductMap_eq_smul, scalarConj_eq_comapOfIso_baseChange]
  exact hom_comapOfIso_baseChange_coordinateMap_map (M := L) T (σ : L →ₐ[k] L)
    (σ : L →ₐ[k] L).algebraMap_toAlgebra_apply x

/-- The conjugate torus restricts a function `h` defined over `k` to the restriction of `h` to the
original torus, with `σ` applied to its coefficients. -/
@[simp]
theorem hom_scalarConj_coordinateMap_one_tmul (h : H) :
    (T.scalarConj σ).coordinateMap.hom (1 ⊗ₜ h) =
      MonoidAlgebra.mapAlgHom _ (σ : L →ₐ[k] L) (T.coordinateMap.hom (1 ⊗ₜ h)) := by
  rw [← hom_scalarConj_coordinateMap_smul, ScalarAut.smul_tmul, map_one]

variable {σ T} in
/-- The conjugate torus is recognized by the restrictions of the functions defined over `k`. -/
theorem scalarConj_eq_iff {U : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r} :
    T.scalarConj σ = U ↔ ∀ h : H, U.coordinateMap.hom (1 ⊗ₜ h) =
      MonoidAlgebra.mapAlgHom _ (σ : L →ₐ[k] L) (T.coordinateMap.hom (1 ⊗ₜ h)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl
    exact T.hom_scalarConj_coordinateMap_one_tmul σ
  · ext1
    apply _root_.CommHopfAlgCat.hom_ext
    apply BialgHom.coe_toAlgHom_injective
    refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ ?_)
    exact (T.hom_scalarConj_coordinateMap_one_tmul σ a).trans (h a).symm

/-- Conjugation by the identity does nothing. -/
@[simp]
theorem scalarConj_one : T.scalarConj (1 : L ≃ₐ[k] L) = T :=
  scalarConj_eq_iff.mpr fun h ↦ by ext; simp

/-- Conjugation by a product is successive conjugation. -/
theorem scalarConj_mul : T.scalarConj (σ * τ) = (T.scalarConj τ).scalarConj σ :=
  scalarConj_eq_iff.mpr fun h ↦ by
    rw [hom_scalarConj_coordinateMap_one_tmul, hom_scalarConj_coordinateMap_one_tmul]
    ext
    simp

/-- A parametrized split maximal torus defined over `k` is fixed by conjugation. -/
@[simp]
theorem scalarConj_baseChange (T : SplitMaximalTorus k H r) :
    (T.baseChange L).scalarConj σ = T.baseChange L := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_comapOfIso_baseChange, baseChange_baseChange, comapOfIso_comapOfIso,
    Iso.symm_self_id, comapOfIso_refl]

/-- A split maximal torus defined over an intermediate ring `K` of `L / k` is fixed by conjugation
by the automorphisms fixing `K`. Its base change to `L` is regarded as a torus of `G_L`, where `G`
is defined over `k`. -/
theorem scalarConj_comapOfIso_baseChange {K : Type u} [CommRing K] [Algebra k K] [Algebra K L]
    [IsScalarTower k K L] (S : SplitMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H) r)
    {σ : L ≃ₐ[k] L} (hσ : ∀ a : K, σ (algebraMap K L a) = algebraMap K L a) :
    ((S.baseChange L).comapOfIso (CommHopfAlgCat.baseChangeTowerIso k L H).symm).scalarConj σ =
      (S.baseChange L).comapOfIso (CommHopfAlgCat.baseChangeTowerIso k L H).symm := by
  refine scalarConj_eq_iff.mpr fun h ↦ ?_
  have hS := hom_comapOfIso_baseChange_coordinateMap_map S (IsScalarTower.toAlgHom k K L)
    (fun _ ↦ rfl) (1 ⊗ₜ h)
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at hS
  rw [hS]
  ext
  simp [hσ]

/-- Conjugation commutes with reparametrization. -/
theorem scalarConj_reindex (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    (T.reindex φ).scalarConj σ = (T.scalarConj σ).reindex φ := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_comapOfIso_baseChange, scalarConj_eq_comapOfIso_baseChange, baseChange_reindex,
    comapOfIso_reindex]

/-- **The closed subgroup of the conjugate torus** is the conjugate closed subgroup. -/
@[simp]
theorem definingIdeal_scalarConj :
    (T.scalarConj σ).definingIdeal = CommHopfAlgCat.mapBaseChangeHopfIdeal σ T.definingIdeal := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_comapOfIso_baseChange, definingIdeal_comapOfIso, definingIdeal_baseChange,
    CommHopfAlgCat.mapBaseChangeHopfIdeal_eq_comapOfSurjective_baseChangeTowerIso σ
      (σ : L →ₐ[k] L).algebraMap_toAlgebra_apply]
  simp only [Iso.symm_hom]

/-- Conjugation is compatible with transport along isomorphisms, which are conjugated too. -/
theorem scalarConj_comapOfIso {H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
    (e : CommHopfAlgCat.baseChange (K := L) H' ≅ CommHopfAlgCat.baseChange (K := L) H) :
    (T.comapOfIso e).scalarConj σ =
      (T.scalarConj σ).comapOfIso (CommHopfAlgCat.scalarConjIso σ e) := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_comapOfIso_baseChange, scalarConj_eq_comapOfIso_baseChange,
    baseChange_comapOfIso, comapOfIso_comapOfIso, comapOfIso_comapOfIso,
    CommHopfAlgCat.baseChangeTowerIso_symm_trans_mapIso]

variable {σ T} in
/-- **The conjugate of an isomorphism which matches two stable tori matches them too.** Let `e`
match the tori `T` and `T'`, acting on the characters by `ψ`. If the conjugates of `T` and `T'` by
`σ` are their reparametrizations by `φ` and `φ'`, then the conjugate of `e` acts on the characters
by `ψ` composed with the two actions of `σ`. -/
theorem comapOfIso_scalarConjIso_eq_reindex {H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H']
    {T' : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H') r}
    {e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H'} {φ φ' ψ}
    (he : T'.comapOfIso e = T.reindex ψ) (hT : T.scalarConj σ = T.reindex φ)
    (hT' : T'.scalarConj σ = T'.reindex φ') :
    T'.comapOfIso (CommHopfAlgCat.scalarConjIso σ e) =
      T.reindex (φ.trans (ψ.trans φ'.symm)) := by
  have h := congrArg (fun U ↦ U.reindex φ'.symm) (T'.scalarConj_comapOfIso σ e)
  rw [he, scalarConj_reindex, hT, hT', comapOfIso_reindex] at h
  rw [reindex_reindex, reindex_reindex, reindex_reindex, AddEquiv.self_trans_symm,
    reindex_refl] at h
  exact h.symm

/-- **The root spaces of the conjugate torus** are the conjugates of the root spaces: the action of
`σ` on the first factor of `L ⊗[k] Lie G` carries the vectors of weight `α` for `T` to those of
weight `α` for the conjugate torus. -/
theorem cotangentDualBaseChangeEquiv_smul_mem_adjointWeightSpace_scalarConj_iff
    [Module.Projective k (Bialgebra.CotangentSpace k H)]
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    {z : L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H)} :
    Derivation.cotangentDualBaseChangeEquiv k L H (σ • z) ∈
        Derivation.adjointWeightSpace (T.scalarConj σ).coordinateMap.hom α ↔
      Derivation.cotangentDualBaseChangeEquiv k L H z ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom α := by
  have h (σ : L ≃ₐ[k] L) (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r)
      (z : L ⊗[k] Module.Dual k (Bialgebra.CotangentSpace k H))
      (hz : Derivation.cotangentDualBaseChangeEquiv k L H z ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom α) :
      Derivation.cotangentDualBaseChangeEquiv k L H (σ • z) ∈
        Derivation.adjointWeightSpace (T.scalarConj σ).coordinateMap.hom α := by
    let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
    have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
    rw [← ScalarAut.tensorProductMap_eq_smul, scalarConj_eq_comapOfIso_baseChange]
    exact cotangentDualBaseChangeEquiv_map_mem_adjointWeightSpace (M := L) T (σ : L →ₐ[k] L)
      (σ : L →ₐ[k] L).algebraMap_toAlgebra_apply hz
  refine ⟨fun hz ↦ ?_, h σ T z⟩
  simpa only [ScalarAut.inv_smul_smul_tensor, ← scalarConj_mul, inv_mul_cancel, scalarConj_one]
    using h σ⁻¹ _ _ hz

/-- **The roots of the conjugate torus** have the same coordinates as those of the torus. -/
@[simp]
theorem nontrivialAdjointWeights_scalarConj [Module.Projective k (Bialgebra.CotangentSpace k H)] :
    Derivation.nontrivialAdjointWeights (T.scalarConj σ).coordinateMap.hom =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
  rw [scalarConj_eq_comapOfIso_baseChange]
  exact nontrivialAdjointWeights_comapOfIso_baseChange (M := L) T σ.injective

/-- **The Weyl group of the conjugate torus** is the same group of automorphisms of the character
lattice as that of the torus. -/
@[simp]
theorem weylGroup_scalarConj [ConnectedSpace (PrimeSpectrum L)] :
    BialgHom.weylGroup (T.scalarConj σ).coordinateMap.hom (T.scalarConj σ).surjective =
      BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  have h (σ : L ≃ₐ[k] L) (T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r) :
      BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
        BialgHom.weylGroup (T.scalarConj σ).coordinateMap.hom (T.scalarConj σ).surjective := by
    let _ : Algebra L L := (σ : L →ₐ[k] L).toRingHom.toAlgebra
    have := IsScalarTower.of_algHom (σ : L →ₐ[k] L)
    simp only [scalarConj_eq_comapOfIso_baseChange]
    exact weylGroup_le_weylGroup_comapOfIso_baseChange (M := L) T
  refine le_antisymm ?_ (h σ T)
  simpa only [← scalarConj_mul, inv_mul_cancel, scalarConj_one] using h σ⁻¹ (T.scalarConj σ)

variable {σ T} in
/-- **The conjugate of a torus by `σ` is a reparametrization of it exactly when `σ` preserves its
closed subgroup**, if `L` has connected prime spectrum, for instance if `L` is a field. -/
theorem exists_scalarConj_eq_reindex_iff [ConnectedSpace (PrimeSpectrum L)] :
    (∃ φ, T.scalarConj σ = T.reindex φ) ↔
      CommHopfAlgCat.mapBaseChangeHopfIdeal σ T.definingIdeal = T.definingIdeal := by
  rw [← definingIdeal_scalarConj, eq_comm, definingIdeal_eq_iff_exists_reindex_eq]
  simp only [eq_comm]

variable {T} in
/-- **The conjugate of a torus defined over `k` is a reparametrization of it**: if `L` has connected
prime spectrum, for instance if `L` is a field, and the closed subgroup of `T` is the base change of
a closed subgroup over `k`, then conjugation by `σ` changes `T` by an automorphism of the character
lattice. -/
theorem exists_scalarConj_eq_reindex [ConnectedSpace (PrimeSpectrum L)] {I : HopfIdeal k H}
    (hT : T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I) :
    ∃ φ, T.scalarConj σ = T.reindex φ :=
  exists_scalarConj_eq_reindex_iff.mpr <| by
    rw [hT, CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal]

variable {σ T} in
/-- If the conjugate of a torus by `σ` is its reparametrization by `φ`, then the restriction of
`σ • x` to the torus is obtained from that of `x` by applying `σ` to the coefficients and the
inverse of `φ` to the characters. -/
theorem hom_coordinateMap_smul_of_scalarConj_eq_reindex
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hT : T.scalarConj σ = T.reindex φ) (x : L ⊗[k] H) :
    T.coordinateMap.hom (σ • x) =
      (SplitTorus.characterCoordinateRingIso L φ.symm).hom.hom
        (MonoidAlgebra.mapAlgHom _ (σ : L →ₐ[k] L) (T.coordinateMap.hom x)) := by
  rw [← hom_scalarConj_coordinateMap_smul, hT, reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, ← SplitTorus.characterCoordinateRingIso_symm, Iso.symm_hom,
    _root_.CommHopfAlgCat.inv_hom_apply]

section ScalarAction

variable [Nontrivial L] (hT : ∀ σ : L ≃ₐ[k] L, ∃ φ, T.scalarConj σ = T.reindex φ)

/-- **The action of the automorphisms of the base on the character lattice** of a split maximal
torus whose conjugates are all reparametrizations of it. For a torus defined over `k` and a Galois
extension `L` of `k`, this is the usual action of the Galois group on the characters. It is
determined by `TauCeti.SplitMaximalTorus.scalarConj_eq_reindex_scalarAction`. -/
noncomputable def scalarAction :
    (L ≃ₐ[k] L) →* Multiplicative (AddAut (ULift.{u} (Fin r) →₀ ℤ)) :=
  MonoidHom.mk' (fun σ ↦ .ofAdd (hT σ).choose.symm) fun σ τ ↦ by
    rw [← ofAdd_add, AddAut.add_def]
    have h : (hT (σ * τ)).choose = (hT σ).choose.trans (hT τ).choose := by
      refine T.reindex_injective ((hT (σ * τ)).choose_spec.symm.trans ?_)
      rw [scalarConj_mul, ← reindex_reindex, ← (hT σ).choose_spec, ← scalarConj_reindex]
      exact congrArg (scalarConj σ) (hT τ).choose_spec
    rw [h, AddEquiv.symm_trans]

/-- The conjugate of the torus by `σ` is its reparametrization by the inverse of the action of `σ`
on the characters: the coordinates of the conjugate by `σ` of a character are the image under `σ` of
the coordinates of the character. -/
theorem scalarConj_eq_reindex_scalarAction (σ : L ≃ₐ[k] L) :
    T.scalarConj σ = T.reindex (T.scalarAction hT σ).toAdd.symm := by
  rw [scalarAction, MonoidHom.mk'_apply, toAdd_ofAdd, AddEquiv.symm_symm]
  exact (hT σ).choose_spec

variable {T hT σ} in
/-- The action of `σ` on the characters is characterized by the conjugate torus. -/
theorem toAdd_scalarAction_eq_iff {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)} :
    (T.scalarAction hT σ).toAdd = φ ↔ T.scalarConj σ = T.reindex (AddEquiv.symm φ) := by
  rw [T.scalarConj_eq_reindex_scalarAction hT, T.reindex_injective.eq_iff]
  exact ⟨fun h ↦ by rw [h], fun h ↦ AddEquiv.symm_bijective.injective h⟩

variable {σ} in
/-- **The action on the characters computes the restriction of conjugate functions**: the
restriction of `σ • x` to the torus is obtained from that of `x` by applying `σ` to the coefficients
and to the characters. -/
theorem hom_coordinateMap_smul_eq_scalarAction (x : L ⊗[k] H) :
    T.coordinateMap.hom (σ • x) =
      (SplitTorus.characterCoordinateRingIso L (T.scalarAction hT σ).toAdd).hom.hom
        (MonoidAlgebra.mapAlgHom _ (σ : L →ₐ[k] L) (T.coordinateMap.hom x)) := by
  rw [hom_coordinateMap_smul_of_scalarConj_eq_reindex (T.scalarConj_eq_reindex_scalarAction hT σ),
    AddEquiv.symm_symm]

end ScalarAction

end TauCeti.SplitMaximalTorus
