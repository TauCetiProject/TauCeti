/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GlobalPoints
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.RestrictedProduct
public import TauCeti.Topology.Algebra.RestrictedProduct.Congr.Right
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# The finite adelic points of `GLₙ` as a restricted product

Let `R` be a Dedekind domain with fraction field `K`. The general linear group scheme over the
`S`-integers of `K` is an integral model of `GLₙ` over `K` away from any set `S` of height one
primes of `R` (`TauCeti.IntegralModel.SIntegerModel.generalLinear`). At a place `v ∉ S` its
integral points are `GLₙ(𝒪_v)`: a local point of `GLₙ` is integral exactly when its matrix and the
inverse matrix have entries in `𝒪_v`.

Through the model over `R` itself (`S = ∅`), the comparison of the finite adelic points with the
restricted product of the local points, followed in each factor by the matrix of coordinates
`GLₙ(K_v)`, identifies the finite adelic points of `GLₙ` with the restricted product
`Πʳ v, [GLₙ(K_v), GLₙ(𝒪_v)]` as topological groups. Composing with the matrix of coordinates over
the finite adeles, and reindexing rows and columns along `ι ≃ Fin n`, gives the same statement for
invertible matrices indexed by any finite type `ι`: taking local components is an isomorphism of
topological groups `GL_ι(𝔸_{K,f}) ≃ₜ* Πʳ v, [GL_ι(K_v), GL_ι(𝒪_v)]`, for the topology of the unit
group of `M_ι(𝔸_{K,f})` on the left. Under it, the everywhere-integral matrices `GL_ι(Ô)`
correspond to `∏_v GL_ι(𝒪_v)`.

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel.generalLinear`: the standard model of `GLₙ`.
* `TauCeti.IntegralModel.SIntegerModel.mem_localPoints_generalLinear_iff`: its integral points at
  a place `v ∉ S` are `GLₙ(𝒪_v)`.
* `TauCeti.IntegralModel.SIntegerModel.mem_globalPoints_generalLinear_iff`: its global integral
  points are the invertible matrices over the `T`-integers.
* `TauCeti.IntegralModel.SIntegerModel.bijOn_pointsMulEquiv_localPoints_generalLinear`: reading
  local points as matrices carries these integral points bijectively onto `GLₙ(𝒪_v)`.
* `TauCeti.RestrictedProductGL`: the restricted product `Πʳ v, [GL_ι(K_v), GL_ι(𝒪_v)]`.
* `TauCeti.AdelicPoints.generalLinearRestrictedProductContinuousMulEquiv`: the isomorphism of
  topological groups `GLₙ(𝔸_{K,f}) ≃ₜ* Πʳ v, [GLₙ(K_v), GLₙ(𝒪_v)]` on the points of `GLₙ`.
* `TauCeti.AdelicPoints.pointsMulEquiv_finiteDiagonal`,
  `TauCeti.AdelicPoints.map_pointsMulEquiv_range_finiteDiagonal`: reading points as matrices
  carries the rational diagonal to the diagonal embedding `GLₙ(K) → GLₙ(𝔸_{K,f})`.
* `TauCeti.AdelicPoints.integralLevelGeneralLinear`: the level `GLₙ(Ô)`, which is open
  (`TauCeti.AdelicPoints.isOpen_integralLevelGeneralLinear`), and compact when the completed local
  integer rings are (`TauCeti.AdelicPoints.isCompact_integralLevelGeneralLinear`).
* `TauCeti.AdelicPoints.pointsMulEquiv_infiniteProjection`,
  `TauCeti.AdelicPoints.pointsMulEquiv_finiteProjection`: the matrices of the two components of an
  adelic point are the components of its matrix.
* `TauCeti.AdelicPoints.pointsMulEquiv_localProjection`,
  `TauCeti.AdelicPoints.pointsMulEquiv_infinitePlaceProjection`: the matrix of the component of an
  adelic point at a place is the component of its matrix at that place.
* `TauCeti.AdelicPoints.mem_range_mapDomain_upperTriangular_iff`: an adelic point of `GLₙ` comes
  from the upper triangular subgroup exactly when its components are upper triangular.
* `TauCeti.AdelicPoints.map_snd_onPoints`: for a closed immersion of an affine group into `GLₙ`, the
  finite component of the matrix of an adelic point is the matrix of its finite component.
* `IsDedekindDomain.FiniteAdeleRing.generalLinearGroupContinuousMulEquiv`: the same isomorphism on
  invertible matrices over the finite adeles indexed by any finite type `ι`, given by the local
  components (`FiniteAdeleRing.generalLinearGroupContinuousMulEquiv_apply`); it sends a rational
  matrix to its entrywise images
  (`FiniteAdeleRing.generalLinearGroupContinuousMulEquiv_map_algebraMap`).
* `IsDedekindDomain.FiniteAdeleRing.unitsContinuousMulEquiv_det_apply`: the determinant is computed
  place by place, so for matrices of size one the isomorphism is that of the finite ideles.
* `IsDedekindDomain.FiniteAdeleRing.generalLinearGroupContinuousMulEquiv_mem_integralSubgroup_iff`:
  it carries `GL_ι(Ô)` onto `∏_v GL_ι(𝒪_v)`.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Example 2.3 and Theorem 3.6.
* J. Arthur, *An introduction to the trace formula*, §2.
-/

public section

open IsDedekindDomain NumberField TensorProduct
open scoped RestrictedProduct

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K] (n : ℕ)

namespace IntegralModel.SIntegerModel

/-- **The standard integral model of `GLₙ`** away from a set `S` of places: the general linear
group over the `S`-integers. -/
@[expose] noncomputable def generalLinear (S : Set (HeightOneSpectrum R)) :
    SIntegerModel R K (GeneralLinear.coordinateHopfAlgebra K n) S where
  coord := GeneralLinear.coordinateHopfAlgebra (S.integer K) n
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  genericFiberEquiv :=
    CommHopfAlgCat.ofIso (GeneralLinear.coordinateHopfAlgebraBaseChangeIso (S.integer K) K n)

/-- The coordinate algebra of the standard model is the coordinate algebra of `GLₙ` over the
`S`-integers. -/
@[simp]
theorem generalLinear_coord (S : Set (HeightOneSpectrum R)) :
    (generalLinear K n S).coord = GeneralLinear.coordinateHopfAlgebra (S.integer K) n :=
  (rfl)

/-- The generic fibre isomorphism of the standard model acts as the base change isomorphism of the
coordinate algebra of `GLₙ`. -/
@[simp]
theorem generalLinear_genericFiberEquiv_apply (S : Set (HeightOneSpectrum R))
    (x : K ⊗[S.integer K] (generalLinear K n S).coord) :
    (generalLinear K n S).genericFiberEquiv x =
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso (S.integer K) K n).hom.hom x :=
  (rfl)

variable {K n} {S : Set (HeightOneSpectrum R)}

/-- **The integral points of the standard model of `GLₙ` are `GLₙ(𝒪_v)`.** At a place `v ∉ S`, a
local point of `GLₙ` is integral for the standard model exactly when its matrix lies in the image
of `GLₙ(𝒪_v)`, that is, when the matrix and its inverse have entries in `𝒪_v`. -/
theorem mem_localPoints_generalLinear_iff {v : HeightOneSpectrum R} (hv : v ∉ S)
    {g : AdelicPoints.LocalPoints R K (GeneralLinear.coordinateHopfAlgebra K n) v} :
    g ∈ (generalLinear K n S).localPoints v hv ↔
      GeneralLinear.pointsMulEquiv n g ∈
        (Matrix.GeneralLinearGroup.map (n := Fin n)
          (v.adicCompletionIntegers K).subtype).range := by
  rw [mem_localPoints_iff_of_adjoin_eq_top _ v hv
    (GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X (S.integer K) n)]
  refine Iff.trans ?_ (Matrix.GeneralLinearGroup.mem_range_map_subtype_iff
    (v.adicCompletionIntegers K).toSubring).symm
  -- The generators over the `S`-integers are carried to the entries of the generic matrix and of
  -- its inverse over `K`, whose values at `g` are the entries of the matrix of `g` and its inverse.
  have hX (i j : Fin n) : g ((generalLinear K n S).genericFiberEquiv (1 ⊗ₜ
      GeneralLinear.coordinateHopfAlgebraAlgEquiv (S.integer K) n
        (GeneralLinear.coordinateRingMap (S.integer K) n (MvPolynomial.X (i, j))))) =
      (GeneralLinear.pointsMulEquiv n g : Matrix (Fin n) (Fin n) (v.adicCompletion K)) i j := by
    rw [generalLinear_genericFiberEquiv_apply]
    exact (congrArg g.ofConv (GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_X
      (S.integer K) K n i j)).trans (by
        rw [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply])
  -- Base change commutes with the antipodes.
  have hanti (a : GeneralLinear.coordinateHopfAlgebra (S.integer K) n) :
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso (S.integer K) K n).hom.hom
          (1 ⊗ₜ HopfAlgebra.antipode (S.integer K) a) =
        HopfAlgebra.antipode K
          ((GeneralLinear.coordinateHopfAlgebraBaseChangeIso (S.integer K) K n).hom.hom
            (1 ⊗ₜ a)) := by
    rw [← BialgHomClass.map_antipode, TensorProduct.antipode_def,
      TensorProduct.AlgebraTensorModule.map_tmul, HopfAlgebra.antipode_one]
  have hS (i j : Fin n) : g ((generalLinear K n S).genericFiberEquiv (1 ⊗ₜ
      HopfAlgebra.antipode (S.integer K)
        (A := GeneralLinear.coordinateHopfAlgebra (S.integer K) n)
        (GeneralLinear.coordinateHopfAlgebraAlgEquiv (S.integer K) n
          (GeneralLinear.coordinateRingMap (S.integer K) n (MvPolynomial.X (i, j)))))) =
      (↑(GeneralLinear.pointsMulEquiv n g)⁻¹ : Matrix (Fin n) (Fin n) (v.adicCompletion K))
        i j := by
    rw [generalLinear_genericFiberEquiv_apply]
    exact (congrArg g.ofConv ((hanti _).trans (congrArg (HopfAlgebra.antipode K)
      (GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_X
        (S.integer K) K n i j)))).trans
      (GeneralLinear.coe_inv_pointsMulEquiv_apply n g i j).symm
  constructor
  · intro h
    exact ⟨fun i j ↦ hX i j ▸ h _ (.inl ⟨(i, j), rfl⟩),
      fun i j ↦ hS i j ▸ h _ (.inr ⟨(i, j), rfl⟩)⟩
  · rintro ⟨h₁, h₂⟩ _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact (hX i j).symm ▸ h₁ i j
    · exact (hS i j).symm ▸ h₂ i j

/-- Reading local points of `GLₙ` as matrices carries the integral points of the standard model
at a place `v ∉ S` bijectively onto `GLₙ(𝒪_v)`. -/
theorem bijOn_pointsMulEquiv_localPoints_generalLinear {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Set.BijOn (GeneralLinear.pointsMulEquiv (R := K) (A := v.adicCompletion K) n)
      ((generalLinear K n S).localPoints v hv)
      (Matrix.GeneralLinearGroup.map (n := Fin n) (v.adicCompletionIntegers K).subtype).range :=
  (GeneralLinear.pointsMulEquiv n).toEquiv.bijOn fun _ ↦ (mem_localPoints_generalLinear_iff hv).symm

/-- **The global integral points of the standard model of `GLₙ`.** A rational point of `GLₙ` is
`T`-integral for the standard model exactly when its matrix comes from an invertible matrix over
the `T`-integers. -/
theorem mem_globalPoints_generalLinear_iff {T : Set (HeightOneSpectrum R)} (h : S ⊆ T)
    {g : WithConv (GeneralLinear.coordinateHopfAlgebra K n →ₐ[K] K)} :
    g ∈ (generalLinear K n S).globalPoints T h ↔
      GeneralLinear.pointsMulEquiv n g ∈
        (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (T.integer K) K)).range := by
  have hv (v : HeightOneSpectrum R) (hvT : v ∉ T) :
      AlgHom.mapValue (Algebra.ofId K (v.adicCompletion K)) g ∈
          (generalLinear K n S).localPoints v (fun hs ↦ hvT (h hs)) ↔
        (∀ i j, v.valuation K ((GeneralLinear.pointsMulEquiv n g).val i j) ≤ 1) ∧
          ∀ i j, v.valuation K ((GeneralLinear.pointsMulEquiv n g)⁻¹.val i j) ≤ 1 := by
    rw [mem_localPoints_generalLinear_iff, GeneralLinear.pointsMulEquiv_mapValue]
    refine (Matrix.GeneralLinearGroup.mem_range_map_subtype_iff
      (v.adicCompletionIntegers K).toSubring).trans ?_
    simp only [← map_inv, Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, Algebra.ofId_apply,
      ValuationSubring.mem_toSubring, HeightOneSpectrum.algebraMap_mem_adicCompletionIntegers_iff]
  have hint (x : K) :
      x ∈ (algebraMap (T.integer K) K).range ↔ ∀ v ∉ T, v.valuation K x ≤ 1 := by
    rw [Subalgebra.range_algebraMap, Subalgebra.mem_toSubring, Set.mem_integer_iff]
  rw [mem_globalPoints_iff_forall_mem_localPoints,
    Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective Subtype.val_injective]
  simp only [hint]
  exact ⟨fun H ↦ ⟨fun i j v hvT ↦ ((hv v hvT).1 (H v hvT)).1 i j,
      fun i j v hvT ↦ ((hv v hvT).1 (H v hvT)).2 i j⟩,
    fun H v hvT ↦ (hv v hvT).2 ⟨fun i j ↦ H.1 i j v hvT, fun i j ↦ H.2 i j v hvT⟩⟩

end IntegralModel.SIntegerModel

variable (R) in
/-- The restricted product `Πʳ v, [GL_ι(K_v), GL_ι(𝒪_v)]` of the general linear groups of the
completions of `K` at the finite places, for a finite index type `ι`, with respect to their
subgroups `GL_ι(𝒪_v)` of matrices with entries and inverse entries in `𝒪_v`. -/
abbrev RestrictedProductGL (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  Πʳ v : HeightOneSpectrum R, [GL ι (v.adicCompletion K),
    (Matrix.GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range]

namespace AdelicPoints

open IntegralModel.SIntegerModel

variable (R)

/-- **The finite adelic points of `GLₙ` are a restricted product.** Taking local components and
reading them as matrices is an isomorphism of topological groups
`GLₙ(𝔸_{K,f}) ≃ₜ* Πʳ v, [GLₙ(K_v), GLₙ(𝒪_v)]`, from the finite adelic points of `GLₙ`, with the
point topology, to the restricted product of the local matrix groups with respect to the local
integral matrix groups (Arthur, §2). -/
noncomputable def generalLinearRestrictedProductContinuousMulEquiv :
    FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n) ≃ₜ*
      RestrictedProductGL R K (Fin n) :=
  ((generalLinear K n (∅ : Set (HeightOneSpectrum R))).restrictedProductContinuousMulEquiv
      Set.finite_empty).trans
    (restrictedProductCongrRightContinuousMulEquiv _ _
      (fun v ↦ GeneralLinear.pointsContinuousMulEquiv (k := K) (R := v.adicCompletion K) n)
      (.of_forall fun v ↦ by
        rw [level_of_notMem _ (Set.notMem_empty v)]
        exact (bijOn_pointsMulEquiv_localPoints_generalLinear (Set.notMem_empty v)).congr
          fun g _ ↦ (GeneralLinear.pointsContinuousMulEquiv_apply n g).symm))

variable {R K n}

/-- The component at `v` of the image of a finite adelic point of `GLₙ` is the matrix of its local
component at `v`. -/
@[simp]
theorem generalLinearRestrictedProductContinuousMulEquiv_apply
    (x : FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))
    (v : HeightOneSpectrum R) :
    generalLinearRestrictedProductContinuousMulEquiv R K n x v =
      GeneralLinear.pointsMulEquiv n (finiteLocalProjection R K _ v x) := by
  rw [generalLinearRestrictedProductContinuousMulEquiv, ContinuousMulEquiv.trans_apply]
  refine (restrictedProductCongrRightContinuousMulEquiv_apply _ _ _ _ _ v).trans ?_
  rw [GeneralLinear.pointsContinuousMulEquiv_apply, restrictedProductContinuousMulEquiv_apply]

/-- The local component at `v` of the finite adelic point attached to a family of local matrices is
the point of the matrix at `v`. -/
@[simp]
theorem finiteLocalProjection_generalLinearRestrictedProductContinuousMulEquiv_symm
    (y : RestrictedProductGL R K (Fin n))
    (v : HeightOneSpectrum R) :
    finiteLocalProjection R K _ v
        ((generalLinearRestrictedProductContinuousMulEquiv R K n).symm y) =
      (GeneralLinear.pointsMulEquiv n).symm (y v) := by
  rw [MulEquiv.eq_symm_apply, ← generalLinearRestrictedProductContinuousMulEquiv_apply,
    ContinuousMulEquiv.apply_symm_apply]

end AdelicPoints

namespace AdelicPoints

variable {K n}

/-- The matrix of the finite adelic point attached to a rational point `g` of `GLₙ` is the matrix of
`g`, viewed in `GLₙ(𝔸_{K,f})` through the diagonal embedding. -/
theorem pointsMulEquiv_finiteDiagonal
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra K n →ₐ[K] K)) :
    GeneralLinear.pointsMulEquiv n (finiteDiagonal R K _ g) =
      Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K))
        (GeneralLinear.pointsMulEquiv n g) := by
  rw [finiteDiagonal_def, GeneralLinear.pointsMulEquiv_mapValue, Algebra.toRingHom_ofId]

/-- The matrix of the infinite component of an adelic point `x` of `GLₙ` is the infinite component
of the matrix of `x`. -/
-- `simp↓ high`, here and for the other projections: otherwise `GeneralLinear.pointsMulEquiv_apply`
-- rewrites the left-hand side first.
@[simp↓ high]
theorem pointsMulEquiv_infiniteProjection
    (x : AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :
    GeneralLinear.pointsMulEquiv n (infiniteProjection R K _ x) =
      Matrix.GeneralLinearGroup.map
        (RingHom.fst (NumberField.InfiniteAdeleRing K) (FiniteAdeleRing R K))
        (GeneralLinear.pointsMulEquiv n x) := by
  rw [infiniteProjection_def, GeneralLinear.pointsMulEquiv_mapValue]
  ext
  simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, AlgHom.fst_apply,
    RingHom.coe_fst]

/-- The matrix of the finite component of an adelic point `x` of `GLₙ` is the finite component of
the matrix of `x`. -/
@[simp↓ high]
theorem pointsMulEquiv_finiteProjection
    (x : AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :
    GeneralLinear.pointsMulEquiv n (finiteProjection R K _ x) =
      Matrix.GeneralLinearGroup.map
        (RingHom.snd (NumberField.InfiniteAdeleRing K) (FiniteAdeleRing R K))
        (GeneralLinear.pointsMulEquiv n x) := by
  rw [finiteProjection_def, GeneralLinear.pointsMulEquiv_mapValue]
  ext
  simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, AlgHom.snd_apply,
    RingHom.coe_snd]

variable (R K n) in
/-- Reading finite adelic points of `GLₙ` as matrices carries the rational points onto the rational
matrices. -/
theorem map_pointsMulEquiv_range_finiteDiagonal :
    (finiteDiagonal R K (GeneralLinear.coordinateHopfAlgebra K n)).range.map
        (GeneralLinear.pointsMulEquiv (R := K) (A := FiniteAdeleRing R K) n : _ →* _) =
      (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap K (FiniteAdeleRing R K))).range := by
  rw [MonoidHom.map_range, ← MonoidHom.range_comp_of_surjective _
    (GeneralLinear.pointsMulEquiv (R := K) (A := K) n).toMonoidHom
    (GeneralLinear.pointsMulEquiv n).surjective]
  exact congrArg MonoidHom.range (MonoidHom.ext pointsMulEquiv_finiteDiagonal)

variable (R K n) in
/-- The level `GLₙ(Ô)`: the finite adelic points of `GLₙ` whose matrix is invertible over the
everywhere-integral finite adeles. -/
noncomputable def integralLevelGeneralLinear :
    Subgroup (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :=
  (FiniteAdeleRing.integralGL K (Fin n) (R := R)).range.comap
    (GeneralLinear.pointsMulEquiv (R := K) (A := FiniteAdeleRing R K) n : _ →* _)

/-- A finite adelic point of `GLₙ` lies in the level `GLₙ(Ô)` exactly when its matrix comes from an
invertible matrix over the everywhere-integral finite adeles. -/
@[simp]
theorem mem_integralLevelGeneralLinear_iff
    {x : FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)} :
    x ∈ integralLevelGeneralLinear R K n ↔
      GeneralLinear.pointsMulEquiv n x ∈ (FiniteAdeleRing.integralGL K (Fin n) (R := R)).range :=
  Subgroup.mem_comap

variable (R K n) in
/-- Reading finite adelic points of `GLₙ` as matrices carries the level `GLₙ(Ô)` onto the image of
`GLₙ(Ô)` in `GLₙ(𝔸_{K,f})`. -/
theorem map_pointsMulEquiv_integralLevelGeneralLinear :
    (integralLevelGeneralLinear R K n).map
        (GeneralLinear.pointsMulEquiv (R := K) (A := FiniteAdeleRing R K) n : _ →* _) =
      (FiniteAdeleRing.integralGL K (Fin n) (R := R)).range :=
  Subgroup.map_comap_eq_self_of_surjective (GeneralLinear.pointsMulEquiv n).surjective _

variable (R K n) in
/-- The level `GLₙ(Ô)` is open. -/
theorem isOpen_integralLevelGeneralLinear :
    IsOpen (integralLevelGeneralLinear R K n :
      Set (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))) := by
  convert (FiniteAdeleRing.isOpen_range_integralGL K (Fin n) (R := R)).preimage
    (GeneralLinear.pointsContinuousMulEquiv (k := K) n).continuous using 1
  ext x
  simp

variable (R K n) in
/-- The level `GLₙ(Ô)` is compact when the completed local integer rings are compact, for instance
over a number field. -/
theorem isCompact_integralLevelGeneralLinear
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    IsCompact (integralLevelGeneralLinear R K n :
      Set (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))) := by
  convert (GeneralLinear.pointsContinuousMulEquiv (k := K) n).toHomeomorph.isCompact_preimage.2
    (FiniteAdeleRing.isCompact_range_integralGL K (Fin n) (R := R)) using 1
  ext x
  simp

/-- The matrix of the local component at a finite place `v` of a finite adelic point of `GLₙ` is
the local component at `v` of its matrix. -/
@[simp↓ high]
theorem pointsMulEquiv_finiteLocalProjection (v : HeightOneSpectrum R)
    (x : FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :
    GeneralLinear.pointsMulEquiv n (finiteLocalProjection R K _ v x) =
      Matrix.GeneralLinearGroup.map (FiniteAdeleRing.proj K v : FiniteAdeleRing R K →+* _)
        (GeneralLinear.pointsMulEquiv n x) := by
  rw [finiteLocalProjection_def, GeneralLinear.pointsMulEquiv_mapValue]
  ext; simp

/-- The matrix of the local component at a finite place `v` of an adelic point of `GLₙ` is the
local component at `v` of its matrix. -/
@[simp↓ high]
theorem pointsMulEquiv_localProjection (v : HeightOneSpectrum R)
    (x : AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :
    GeneralLinear.pointsMulEquiv n (localProjection R K _ v x) =
      Matrix.GeneralLinearGroup.map (FiniteAdeleRing.proj K v : FiniteAdeleRing R K →+* _)
        (Matrix.GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K))
          (GeneralLinear.pointsMulEquiv n x)) := by
  rw [localProjection_apply, pointsMulEquiv_finiteLocalProjection, pointsMulEquiv_finiteProjection]

/-- The matrix of the local component at an infinite place `w` of an adelic point of `GLₙ` is the
local component at `w` of its matrix. -/
@[simp↓ high]
theorem pointsMulEquiv_infinitePlaceProjection (w : InfinitePlace K)
    (x : AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)) :
    GeneralLinear.pointsMulEquiv n (infinitePlaceProjection R K _ w x) =
      Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun v : InfinitePlace K ↦ v.Completion) w)
        (Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K))
          (GeneralLinear.pointsMulEquiv n x)) := by
  rw [infinitePlaceProjection_apply, infiniteLocalProjection_def, infiniteProjection_def,
    GeneralLinear.pointsMulEquiv_mapValue, GeneralLinear.pointsMulEquiv_mapValue]
  ext; simp

/-- An adelic point of `GLₙ` is a point of the upper triangular subgroup exactly when its components
at the infinite places and its finite component are upper triangular matrices. -/
theorem mem_range_mapDomain_upperTriangular_iff
    {x : AdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n)} :
    x ∈ ((GeneralLinear.UpperTriangular.coordinateMap K n).hom.mapDomain
        (A := AdeleRing R K)).range ↔
      (∀ w, GeneralLinear.pointsMulEquiv n (infinitePlaceProjection R K _ w x) ∈
        upperTriangularGroup (Fin n) w.Completion) ∧
      GeneralLinear.pointsMulEquiv n (finiteProjection R K _ x) ∈
        upperTriangularGroup (Fin n) (FiniteAdeleRing R K) := by
  rw [GeneralLinear.UpperTriangular.mem_range_mapDomain_coordinateMap_iff]
  simp only [pointsMulEquiv_infinitePlaceProjection, pointsMulEquiv_finiteProjection]
  refine ⟨fun h ↦ ⟨fun w ↦ ?_, ?_⟩, fun ⟨hinf, hfin⟩ ↦ UpperTriangularGroup.mem_iff.2 ?_⟩
  · rw [← UpperTriangularGroup.coe_map _ ⟨_, h⟩, ← UpperTriangularGroup.coe_map]
    exact Subtype.property _
  · rw [← UpperTriangularGroup.coe_map _ ⟨_, h⟩]
    exact Subtype.property _
  · intro i j hij
    refine AdeleRing.ext (fun w ↦ ?_) fun v ↦ ?_
    · simpa using UpperTriangularGroup.mem_iff.1 (hinf w) hij
    · simpa using DFunLike.congr_fun (UpperTriangularGroup.mem_iff.1 hfin hij) v

/-- The finite component of the matrix of an adelic point is the matrix of its finite component. -/
theorem map_snd_onPoints {H : Type*} [Semiring H] [Bialgebra K H]
    (e : GeneralLinear.ClosedImmersion K H) (x : AdelicPoints R K H) :
    Matrix.GeneralLinearGroup.map
      (RingHom.snd (NumberField.InfiniteAdeleRing K) (FiniteAdeleRing R K))
      (e.onPoints (NumberField.AdeleRing R K) x) =
        e.onPoints (FiniteAdeleRing R K) (finiteProjection R K H x) := by
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, e.onPoints_apply, e.onPoints_apply,
    finiteProjection_apply_apply, RingHom.coe_snd]

end AdelicPoints

end TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

open TauCeti RestrictedProduct

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **`GL_ι` of the finite adeles is a restricted product.** For a finite index type `ι`, taking
local components is an isomorphism of topological groups
`GL_ι(𝔸_{K,f}) ≃ₜ* Πʳ v, [GL_ι(K_v), GL_ι(𝒪_v)]`
(`FiniteAdeleRing.generalLinearGroupContinuousMulEquiv_apply`), for the topology of the unit group
of `M_ι(𝔸_{K,f})` on the left and the restricted-product topology of the local matrix groups with
respect to `GL_ι(𝒪_v)` on the right (Arthur, §2). -/
noncomputable def generalLinearGroupContinuousMulEquiv :
    GL ι (FiniteAdeleRing R K) ≃ₜ* RestrictedProductGL R K ι :=
  -- Reindex along `ι ≃ Fin n`, pass through the points of `GLₙ`, and reindex back in each factor.
  ((Matrix.GeneralLinearGroup.reindexContinuousMulEquiv _ (Fintype.equivFin ι)).trans
    ((GeneralLinear.pointsContinuousMulEquiv (k := K) _).symm.trans
      (AdelicPoints.generalLinearRestrictedProductContinuousMulEquiv R K _))).trans
    (restrictedProductCongrRightContinuousMulEquiv _ _
      (fun _ ↦ Matrix.GeneralLinearGroup.reindexContinuousMulEquiv _ (Fintype.equivFin ι).symm)
      (.of_forall fun v ↦
        -- Reindexing commutes with `GeneralLinearGroup.map`, so it preserves `GL(𝒪_v)`.
        ((Matrix.GeneralLinearGroup.reindex _ (Fintype.equivFin ι).symm).toEquiv.bijOn'
          (by rintro _ ⟨g, rfl⟩; exact ⟨_, (Matrix.GeneralLinearGroup.reindex_map ..).symm⟩)
          (by rintro _ ⟨g, rfl⟩; exact ⟨_, (Matrix.GeneralLinearGroup.reindex_map ..).symm⟩)).congr
          fun g _ ↦ (Matrix.GeneralLinearGroup.reindexContinuousMulEquiv_apply _ g).symm))

variable {R K ι}

/-- The component at `v` of the image of a matrix `g ∈ GL_ι(𝔸_{K,f})` is its local component
`g_v ∈ GL_ι(K_v)`. -/
@[simp]
theorem generalLinearGroupContinuousMulEquiv_apply (g : GL ι (FiniteAdeleRing R K))
    (v : HeightOneSpectrum R) :
    generalLinearGroupContinuousMulEquiv R K ι g v =
      Matrix.GeneralLinearGroup.map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) g := by
  rw [generalLinearGroupContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply]
  refine (restrictedProductCongrRightContinuousMulEquiv_apply _ _ _ _ _ v).trans ?_
  rw [AdelicPoints.generalLinearRestrictedProductContinuousMulEquiv_apply,
    AdelicPoints.finiteLocalProjection_def, GeneralLinear.pointsMulEquiv_mapValue,
    GeneralLinear.pointsContinuousMulEquiv_symm_apply, MulEquiv.apply_symm_apply]
  exact Units.ext <| Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.map_apply]

/-- The matrix attached to a family of local matrices has local component `y v` at every `v`. -/
@[simp]
theorem map_proj_generalLinearGroupContinuousMulEquiv_symm
    (y : RestrictedProductGL R K ι)
    (v : HeightOneSpectrum R) :
    Matrix.GeneralLinearGroup.map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K)
        ((generalLinearGroupContinuousMulEquiv R K ι).symm y) = y v := by
  rw [← generalLinearGroupContinuousMulEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- A rational matrix `γ ∈ GL_ι(K)`, viewed in `GL_ι(𝔸_{K,f})` through the diagonal embedding, has
the entrywise image of `γ` in `GL_ι(K_v)` as its component at every `v`, with neither transpose nor
inversion. -/
theorem generalLinearGroupContinuousMulEquiv_map_algebraMap (γ : GL ι K)
    (v : HeightOneSpectrum R) :
    generalLinearGroupContinuousMulEquiv R K ι
        (Matrix.GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) γ) v =
      Matrix.GeneralLinearGroup.map (algebraMap K (v.adicCompletion K)) γ := by
  simp

/-- **Determinants are computed place by place.** The component at `v` of the finite idele `det g`,
for `g ∈ GL_ι(𝔸_{K,f})`, is the determinant of the local component `g_v ∈ GL_ι(K_v)`. When `ι` has
one element, this says that the comparison of `GL₁(𝔸_{K,f})` with a restricted product agrees with
that of the finite ideles. -/
theorem unitsContinuousMulEquiv_det_apply (g : GL ι (FiniteAdeleRing R K))
    (v : HeightOneSpectrum R) :
    unitsContinuousMulEquiv R K (Matrix.GeneralLinearGroup.det g) v =
      Matrix.GeneralLinearGroup.det (generalLinearGroupContinuousMulEquiv R K ι g v) := by
  rw [generalLinearGroupContinuousMulEquiv_apply, Matrix.GeneralLinearGroup.map_det]
  exact Units.ext (by simp)

/-- **The integral matrices are the everywhere-integral families.** Under
`FiniteAdeleRing.generalLinearGroupContinuousMulEquiv`, a matrix of `GL_ι(𝔸_{K,f})` lies in the
image of `GL_ι(Ô)`, that is, has entries and inverse entries in the integral adeles, exactly when
every component of its image lies in `GL_ι(𝒪_v)`. -/
theorem generalLinearGroupContinuousMulEquiv_mem_integralSubgroup_iff
    {g : GL ι (FiniteAdeleRing R K)} :
    generalLinearGroupContinuousMulEquiv R K ι g ∈ integralSubgroup (fun v : HeightOneSpectrum R ↦
        (Matrix.GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range) ↔
      g ∈ (integralGL K ι).range := by
  rw [mem_integralSubgroup, mem_range_integralGL_iff_forall_place]
  simp only [generalLinearGroupContinuousMulEquiv_apply]

end IsDedekindDomain.FiniteAdeleRing
