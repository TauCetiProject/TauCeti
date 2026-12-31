/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Recognizing split maximal tori from the Lie algebra

Let `G` be an affine group of finite type over a field `k`, and let `T → G` be a closed immersion of
a split torus. If every vector of `Lie G` that is fixed by `T` is tangent to `T`, then `T` is a
maximal torus of `G`. Indeed, a torus `T'` that contains `T` is commutative, so its Lie algebra
consists of vectors fixed by `T`, and it is contained in `Lie T`. Since `T` is smooth and `T'` is
connected, this gives `T' = T`.

The dimension of the space of fixed vectors does not change under extension of the field, so `T` is
maximal on every geometric fibre, and it is a `TauCeti.SplitMaximalTorus`. The criterion does not
assume that `G` is reductive or connected. For a reductive group the converse holds, see
`TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff_mem_range_tangentVector`.

## Main declarations

* `TauCeti.HopfIdeal.isMaximalTorus_kerOfSurjective_of_adjointWeightSpace_one_le`: such a torus is
  maximal.
* `TauCeti.SplitMaximalTorus.ofAdjointWeightSpaceOneLe`: the split maximal torus which it defines.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 17.
-/

public section

open CategoryTheory Module TensorProduct

universe u

namespace TauCeti.HopfIdeal

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}
  (π : H ⟶ (DiagonalizableGroup.coordinateRing k
    (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj) (hπ : Function.Surjective π.hom)

/-- **A split torus whose Lie algebra is its own centralizer is a maximal torus.** The
hypothesis says that the vectors of `Lie G` of trivial weight under the torus are tangent to the
torus. -/
theorem isMaximalTorus_kerOfSurjective_of_adjointWeightSpace_one_le
    (hone : Derivation.adjointWeightSpace π.hom 1 ≤
      LinearMap.range (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) π.hom)) :
    IsMaximalTorus k H (kerOfSurjective π.hom hπ) := by
  let I := kerOfSurjective π.hom hπ
  have hI : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩ I) := by
    rw [splitTorusCommHopfAlgProperty_iff]
    exact ⟨r, ⟨(ObjectProperty.isoMk _
      (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso π hπ)).symm⟩⟩
  refine (isMaximalTorus_iff _ _ _).mpr ⟨hI.torus k _, fun J hJ hJI ↦ ?_⟩
  have : Algebra.Smooth k (H ⧸ I.toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp (hI.torus k _).smooth
  have : Coalgebra.IsCocomm k (H ⧸ J.toIdeal) := torusCommHopfAlgProperty.isCocomm k _ hJ
  refine (eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected
    (torusCommHopfAlgProperty.geometricallyConnected k _ hJ) hJI fun x hx ↦ ?_).ge
  rw [lieSubalgebra_eq_range, LieHom.mem_range] at hx
  obtain ⟨d, rfl⟩ := hx
  have hker : J.toIdeal ≤ RingHom.ker π.hom.toAlgHom.toRingHom := fun x hx ↦ by
    simpa [I] using toIdeal_le_toIdeal.mpr hJI hx
  have h := BialgHom.range_dualCotangentMap_le_adjointWeightSpace_one
    (Bialgebra.Quotient.mkBialgHom J.toIdeal)
    (Bialgebra.Quotient.liftBialgHom J.toIdeal π.hom hker)
    (LinearMap.mem_range_self _ ((Derivation.cotangentLinearEquiv (B := k)).symm d))
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] at h
  obtain ⟨e, he⟩ := (BialgHom.mem_range_tangentVector_iff (X := ULift.{u} (Fin r) →₀ ℤ) π.hom).mp
    (hone h)
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply] at he
  rw [BialgHom.lieSubalgebra_kerOfSurjective, LieHom.mem_range]
  exact ⟨e, by rw [derivationCompLieHom_apply, he, quotientLieHom_apply]⟩

end TauCeti.HopfIdeal

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}
  (π : H ⟶ (DiagonalizableGroup.coordinateRing k
    (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj) (hπ : Function.Surjective π.hom)
  (hone : Derivation.adjointWeightSpace π.hom 1 ≤
      LinearMap.range (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) π.hom))

/-- **The split maximal torus of a closed immersion whose Lie algebra is its own centralizer.** The
hypothesis says that the vectors of `Lie G` of trivial weight under the torus are tangent to the
torus. It is inherited by the geometric fibres, because the rank of a weight space does not change
under base change. -/
noncomputable def ofAdjointWeightSpaceOneLe : SplitMaximalTorus k H r where
  coordinateMap := π
  surjective := hπ
  maximal K _ _ _ := by
    let t := DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso k K
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))
    let πK := CommHopfAlgCat.baseChangeMap (K := K) π ≫ t.hom
    have hπK : Function.Surjective πK.hom := by
      rw [CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
      exact (ConcreteCategory.bijective_of_isIso _).2.comp
        (CommHopfAlgCat.baseChangeMap_surjective _ hπ)
    have hker : HopfIdeal.kerOfSurjective _ hπK =
        CommHopfAlgCat.baseChangeHopfIdeal (K := K) (HopfIdeal.kerOfSurjective π.hom hπ) :=
      ((HopfIdeal.map_id _).symm.trans
        (CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective (Iso.refl _) t hπ hπK
          (by rw [Iso.refl_inv, Category.id_comp]))).symm
    have hbase (h : H) : πK.hom (1 ⊗ₜ h) =
        MonoidAlgebra.mapAlgHom _ (Algebra.ofId k K) (π.hom h) := by
      rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
        DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply,
        MonoidAlgebra.scalarTensorBialgEquiv_tmul, one_smul]
    rw [← hker]
    refine HopfIdeal.isMaximalTorus_kerOfSurjective_of_adjointWeightSpace_one_le πK hπK ?_
    have hle : LinearMap.range (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) πK.hom) ≤
        Derivation.adjointWeightSpace πK.hom 1 := by
      rintro _ ⟨c, rfl⟩
      rw [← BialgHom.id_comp πK.hom, ← BialgHom.dualCotangentMap_tangentVector]
      exact πK.hom.range_dualCotangentMap_le_adjointWeightSpace_one (.id K _)
        (LinearMap.mem_range_self _ _)
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).ge
    rw [LinearMap.finrank_range_of_inj (BialgHom.tangentVector_injective
      (X := ULift.{u} (Fin r) →₀ ℤ) _ hπK),
      Derivation.finrank_adjointWeightSpace_baseChange π.hom πK.hom hbase]
    refine (Submodule.finrank_mono hone).trans ((LinearMap.finrank_range_le _).trans ?_)
    rw [Module.finrank_linearMap_self, Module.finrank_linearMap_self]

/-- The coordinate map of `ofAdjointWeightSpaceOneLe` is the given one. -/
@[simp]
theorem ofAdjointWeightSpaceOneLe_coordinateMap :
    (ofAdjointWeightSpaceOneLe π hπ hone).coordinateMap = π :=
  (rfl)

end TauCeti.SplitMaximalTorus
