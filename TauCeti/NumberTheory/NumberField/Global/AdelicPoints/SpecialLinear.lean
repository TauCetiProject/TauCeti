/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GlobalPoints
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The standard integral model of `SLₙ`

Let `R` be a Dedekind domain with fraction field `K`. The special linear group `SLₙ` over the
`S`-integers of `K` is an integral model of `SLₙ` over `K` away from any set `S` of height one
primes of `R`. Its global integral points are the matrices with `S`-integral entries, so for
`S = ∅` they are the image of `SLₙ(R)` in `SLₙ(K)`.

For an open subgroup `U` of `SLₙ(𝔸_{K,f})` the group `Γ_{x,U} = SLₙ(K) ∩ x U x⁻¹` contains the
image of a principal congruence subgroup of `SLₙ(R)`, because the principal congruence levels form
a basis of neighbourhoods of the identity in `GLₙ(𝔸_{K,f})`.

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel.specialLinear`: the standard model of `SLₙ`, with
  `TauCeti.IntegralModel.SIntegerModel.specialLinear_coord` and
  `TauCeti.IntegralModel.SIntegerModel.specialLinear_genericFiberEquiv_apply` describing it.
* `TauCeti.IntegralModel.SIntegerModel.mem_globalPoints_specialLinear_iff`,
  `TauCeti.IntegralModel.SIntegerModel.map_globalPoints_specialLinear_empty`: its global integral
  points.
* `TauCeti.AdelicPoints.pointsMulEquiv_rationalToReal`: on `SLₙ(K)`, the inclusion of the rational
  points in the real points is the entrywise map.
* `TauCeti.AdelicPoints.map_map_rationalToReal_globalPoints_specialLinear_empty`: the integral
  points of `SLₙ` have image `SLₙ(R)` in `SLₙ(ℝ)`.
* `TauCeti.AdelicPoints.exists_ne_bot_forall_mem_levelArithmetic_specialLinear`: for an open
  level `U` of `SLₙ`, the group `Γ_{x,U}` contains the image of a principal congruence subgroup.
-/

public section

open IsDedekindDomain TensorProduct

namespace TauCeti

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K] (n : ℕ)

namespace IntegralModel.SIntegerModel

/-- **The standard integral model of `SLₙ`** away from a set `S` of places: the special linear
group over the `S`-integers. -/
@[expose] noncomputable def specialLinear (S : Set (HeightOneSpectrum R)) :
    SIntegerModel R K (SpecialLinear.coordinateHopfAlgebra K n) S where
  coord := SpecialLinear.coordinateHopfAlgebra (S.integer K) n
  finitePresentation := inferInstance
  genericFiberEquiv :=
    CommHopfAlgCat.ofIso (SpecialLinear.coordinateHopfAlgebraBaseChangeIso (S.integer K) K n)

/-- The coordinate algebra of the standard model is the coordinate algebra of `SLₙ` over the
`S`-integers. -/
@[simp]
theorem specialLinear_coord (S : Set (HeightOneSpectrum R)) :
    (specialLinear K n S).coord = SpecialLinear.coordinateHopfAlgebra (S.integer K) n :=
  (rfl)

/-- The generic fibre isomorphism of the standard model acts as the base change isomorphism of the
coordinate algebra of `SLₙ`. -/
@[simp]
theorem specialLinear_genericFiberEquiv_apply (S : Set (HeightOneSpectrum R))
    (x : K ⊗[S.integer K] (specialLinear K n S).coord) :
    (specialLinear K n S).genericFiberEquiv x =
      (SpecialLinear.coordinateHopfAlgebraBaseChangeIso (S.integer K) K n).hom.hom x :=
  (rfl)

variable {S T : Set (HeightOneSpectrum R)} {K n}

/-- A rational point of `SLₙ` is `T`-integral for the standard model exactly when the entries of
its matrix are `T`-integers. -/
theorem mem_globalPoints_specialLinear_iff (h : S ⊆ T)
    {g : WithConv (SpecialLinear.coordinateHopfAlgebra K n →ₐ[K] K)} :
    g ∈ (specialLinear K n S).globalPoints T h ↔
      ∀ i j, (SpecialLinear.pointsMulEquiv (A := K) K n g : Matrix (Fin n) (Fin n) K) i j ∈
        T.integer K := by
  rw [mem_globalPoints_iff_of_adjoin_eq_top _ h
    (SpecialLinear.adjoin_range_map_genericMatrix (S.integer K) n)]
  -- The generic matrix over the `S`-integers has the generic matrix over `K` as its image.
  have hX (i j : Fin n) : g.ofConv ((specialLinear K n S).genericFiberEquiv (1 ⊗ₜ
      (GeneralLinear.genericMatrix (S.integer K) n).map
        (SpecialLinear.coordinateMap (S.integer K) n).hom i j)) =
      (SpecialLinear.pointsMulEquiv (A := K) K n g : Matrix (Fin n) (Fin n) K) i j :=
    (congrArg g.ofConv (SpecialLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix
      (S.integer K) K n i j)).trans (SpecialLinear.coe_pointsMulEquiv_apply K n g i j).symm
  exact ⟨fun H i j ↦ hX i j ▸ H _ ⟨(i, j), rfl⟩,
    fun H _ ⟨⟨i, j⟩, hij⟩ ↦ hij ▸ (hX i j).symm ▸ H i j⟩

/-- The global integral points of the standard model of `SLₙ` over `R` are the image of
`SLₙ(R)`. -/
theorem map_globalPoints_specialLinear_empty :
    ((specialLinear K n (∅ : Set (HeightOneSpectrum R))).globalPoints ∅ subset_rfl).map
        (SpecialLinear.pointsMulEquiv (A := K) K n : _ →* Matrix.SpecialLinearGroup (Fin n) K) =
      (Matrix.SpecialLinearGroup.map (n := Fin n) (algebraMap R K)).range := by
  ext γ
  refine (Subgroup.mem_map_equiv (f := SpecialLinear.pointsMulEquiv (A := K) K n)).trans ?_
  rw [mem_globalPoints_specialLinear_iff, MulEquiv.apply_symm_apply, MonoidHom.mem_range]
  simp only [Set.mem_integer_empty_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose a ha using h
    have hmap : (algebraMap R K).mapMatrix (.of a) = (γ : Matrix (Fin n) (Fin n) K) := by
      ext i j
      exact ha i j
    refine ⟨⟨.of a, IsFractionRing.injective R K ?_⟩, Subtype.ext hmap⟩
    rw [RingHom.map_det, hmap, γ.det_coe, map_one]
  · rintro ⟨δ, rfl⟩ i j
    exact ⟨δ i j, rfl⟩

end IntegralModel.SIntegerModel

namespace AdelicPoints

/-- On rational points of `SLₙ`, the inclusion of the rational points in the real points is the
entrywise map `SLₙ(K) → SLₙ(ℝ)`. -/
@[simp]
theorem pointsMulEquiv_rationalToReal [Algebra K ℝ]
    (g : WithConv (SpecialLinear.coordinateHopfAlgebra K n →ₐ[K] K)) :
    SpecialLinear.pointsMulEquiv (A := ℝ) K n (rationalToReal K _ g) =
      Matrix.SpecialLinearGroup.map (algebraMap K ℝ)
        (SpecialLinear.pointsMulEquiv (A := K) K n g) := by
  rw [rationalToReal_def]
  simpa only [AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId] using
    SpecialLinear.pointsMulEquiv_mapValue K n (Algebra.ofId K ℝ) g

/-- The integral points of the standard model of `SLₙ` over `R` have image `SLₙ(R)` in
`SLₙ(ℝ)`. -/
theorem map_map_rationalToReal_globalPoints_specialLinear_empty [Algebra K ℝ] :
    (((IntegralModel.SIntegerModel.specialLinear K n (∅ : Set (HeightOneSpectrum R))).globalPoints ∅
      subset_rfl).map (rationalToReal K (SpecialLinear.coordinateHopfAlgebra K n))).map
        (SpecialLinear.pointsMulEquiv (A := ℝ) K n : _ →* Matrix.SpecialLinearGroup (Fin n) ℝ) =
      (Matrix.SpecialLinearGroup.map (n := Fin n)
        ((algebraMap K ℝ).comp (algebraMap R K))).range := by
  have h : (SpecialLinear.pointsMulEquiv (A := ℝ) K n :
        _ →* Matrix.SpecialLinearGroup (Fin n) ℝ).comp
          (rationalToReal K (SpecialLinear.coordinateHopfAlgebra K n)) =
      (Matrix.SpecialLinearGroup.map (algebraMap K ℝ)).comp
        (SpecialLinear.pointsMulEquiv (A := K) K n : _ →* Matrix.SpecialLinearGroup (Fin n) K) :=
    MonoidHom.ext (pointsMulEquiv_rationalToReal K n)
  rw [Subgroup.map_map, h, ← Subgroup.map_map,
    IntegralModel.SIntegerModel.map_globalPoints_specialLinear_empty, ← MonoidHom.range_comp,
    Matrix.SpecialLinearGroup.map_comp_map]

variable {K n}

/-- **Groups of open levels of `SLₙ` contain principal congruence subgroups.** For an open subgroup
`U` of `SLₙ(𝔸_{K,f})` and a finite adelic point `x`, the group `Γ_{x,U} = SLₙ(K) ∩ x U x⁻¹`
contains the image of a principal congruence subgroup of `SLₙ(R)`: there is a nonzero ideal `N` of
`R` such that every `γ ∈ SLₙ(R)` with `γ ≡ 1 mod N` lies in `Γ_{x,U}`. -/
theorem exists_ne_bot_forall_mem_levelArithmetic_specialLinear
    (x : FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n))
    {U : Subgroup (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n)))) :
    ∃ N : Ideal R, N ≠ ⊥ ∧ ∀ γ : Matrix.SpecialLinearGroup (Fin n) R,
      (∀ i j, γ i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ N) →
        (SpecialLinear.pointsMulEquiv (A := K) K n).symm
          (Matrix.SpecialLinearGroup.map (algebraMap R K) γ) ∈ levelArithmetic x U := by
  -- The conjugate `x U x⁻¹` contains the preimage of a principal level of `GLₙ(𝔸_{K,f})`.
  let V := U.map (MulAut.conj x).toMonoidHom
  have hV : IsOpen (V : Set (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n))) :=
    (Subgroup.isOpen_map_conj_iff x).2 hU
  let j : FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n) →*
      Matrix.GeneralLinearGroup (Fin n) (FiniteAdeleRing R K) :=
    (GeneralLinear.pointsContinuousMulEquiv (k := K) n).toMulEquiv.toMonoidHom.comp
      (BialgHom.mapDomain (SpecialLinear.coordinateMap K n).hom)
  have hj : Topology.IsEmbedding j :=
    (GeneralLinear.pointsContinuousMulEquiv (k := K) n).toHomeomorph.isEmbedding.comp <|
      (SpecialLinear.coordinateMap K n).hom.isEmbedding_mapDomain_of_surjective
        (CommHopfAlgCat.mkQuotient_surjective _ _)
  have hmem := hV.mem_nhds V.one_mem
  rw [hj.isInducing.nhds_eq_comap, map_one] at hmem
  obtain ⟨N, hN, hNV⟩ :=
    ((FiniteAdeleRing.hasBasis_nhds_one_principalLevel K (Fin n)).comap j).mem_iff.1 hmem
  refine ⟨N, hN, fun γ hγ ↦ ?_⟩
  let y := (SpecialLinear.pointsMulEquiv (A := K) K n).symm
    (Matrix.SpecialLinearGroup.map (algebraMap R K) γ)
  -- In `GLₙ(𝔸_{K,f})` the point `γ` is the diagonal image of the matrix `γ`.
  have hy : j (finiteDiagonal R K _ y) =
      Matrix.GeneralLinearGroup.map (algebraMap R (FiniteAdeleRing R K)) γ.toGL := by
    have h₁ : j (finiteDiagonal R K _ y) = Matrix.SpecialLinearGroup.toGL
        (SpecialLinear.pointsMulEquiv (A := FiniteAdeleRing R K) K n (finiteDiagonal R K _ y)) :=
      (GeneralLinear.pointsContinuousMulEquiv_apply (k := K) n _).trans <| by
        rw [SpecialLinear.toGL_pointsMulEquiv, ← BialgHom.mapDomain_apply]
    have h₂ : finiteDiagonal R K _ y =
        (SpecialLinear.pointsMulEquiv (A := FiniteAdeleRing R K) K n).symm
          (Matrix.SpecialLinearGroup.map (Algebra.ofId K (FiniteAdeleRing R K)).toRingHom
            (Matrix.SpecialLinearGroup.map (algebraMap R K) γ)) := by
      rw [finiteDiagonal_def]
      exact SpecialLinear.mapValue_pointsMulEquiv_symm_apply K n _ _
    rw [h₁, h₂, MulEquiv.apply_symm_apply]
    ext i k
    simp [IsScalarTower.algebraMap_apply R K (FiniteAdeleRing R K)]
  have hyV : finiteDiagonal R K _ y ∈ V := hNV <| by
    rw [Set.mem_preimage, hy]
    exact FiniteAdeleRing.map_algebraMap_mem_principalLevel (by simpa using hγ)
  rw [mem_levelArithmetic_iff]
  simpa [V, Subgroup.map_equiv_eq_comap_symm] using hyV

end AdelicPoints

end TauCeti
