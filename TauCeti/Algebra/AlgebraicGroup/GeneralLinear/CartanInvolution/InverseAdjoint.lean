/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
import TauCeti.Algebra.AlgebraicGroup.CartanInvolution.Density
import TauCeti.Algebra.AlgebraicGroup.CartanInvolution.Quotient
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Cartan involutions are inverse adjoints

Let `G` be a connected affine group of finite type over `ℝ`, with a closed immersion
`ρ : G → GLₙ`. An automorphism `θ` of `G` is a Cartan involution if and only if there is a
positive-definite symmetric real matrix `S` with

```text
ρ(θ(g))ᵀ * S * ρ(g) = S,   that is   ρ(θ(g)) = S⁻¹ * (ρ(g)⁻¹)ᵀ * S,
```

for the points `g` of `G` with values in every commutative `ℝ`-algebra. So `θ(g)` is the inverse of
the adjoint of `g` for the inner product `S`. Changing the basis of `ℝⁿ` to an orthonormal basis for
`S`, one obtains a closed immersion for which `θ` is inverse transpose.

If `θ` is a Cartan involution, then its twisted real points form a compact group `U`, which
preserves a positive-definite Hermitian form on `ℂⁿ`. Since `U` is stable under complex conjugation,
the real part `S` of this form is also preserved by `U`. As `θ(g)` is the complex conjugate of `g`
for `g` in `U`, the displayed equation holds on `U`. It is an equation between regular functions,
and `U` is Zariski dense in `G`. Conversely, the displayed equation embeds the twisted real points
of `θ` as a closed subset of the compact unitary group of `S`.

The direct implication needs `G` to be connected. On `G = 𝔾ₘ × μ₂` the involution
`θ(t, s) = (s * t⁻¹, s)` has the compact group `{(t, 1) : |t| = 1}` of twisted real points. But for
`g = (1, -1)` and `z = (-1, 1)` one has `θ(g) = z * g`, so the displayed equation would give
`⟪g v, g v⟫ = -⟪v, v⟫` for the vectors `v` with `z v = -v`.

## Main results

* `TauCeti.GeneralLinear.ClosedImmersion.coord_inverseTransposeCoordinateIso_iff`: an automorphism
  is inverse transpose in given matrix coordinates if it is so on the universal point.
* `TauCeti.isCartanInvolution_iff_exists_posDef`: an automorphism is a Cartan involution exactly
  when it is the inverse adjoint for a positive-definite form on a given faithful representation.
* `TauCeti.isCartanInvolution_iff_exists_closedImmersion`: an automorphism is a Cartan involution
  exactly when it is inverse transpose in suitable matrix coordinates.

## References

* J. S. Milne, *Introduction to Shimura varieties*, notes, version of 16 September 2017, §1,
  Theorem 1.16 and Example 1.17, p. 15.
-/

public section

open CategoryTheory Matrix WithConv
open scoped MatrixGroups

namespace TauCeti

universe u v

namespace GeneralLinear.ClosedImmersion

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{v} k} {θ : H ≅ H} (e : ClosedImmersion k H)

/-- If `θ` is inverse transpose in the matrix coordinates `e`, then it sends every point, with
values in any algebra, to the point with the inverse transpose matrix. -/
theorem onPoints_mapDomain_eq_inverseTranspose
    (he : ∀ x, e.coord ((inverseTransposeCoordinateIso k e.dim).hom.hom x) = θ.hom.hom (e.coord x))
    {A : Type*} [CommRing A] [Algebra k A] (x : WithConv (H →ₐ[k] A)) :
    e.onPoints A (BialgHom.mapDomain θ.hom.hom x) =
      GeneralLinearGroup.inverseTranspose (e.onPoints A x) := by
  rw [onPoints_eq, onPoints_eq, ← pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso]
  refine congrArg (pointsMulEquiv e.dim) (WithConv.ext (AlgHom.ext fun y ↦ ?_))
  simp only [BialgHom.mapDomain_apply_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom]
  rw [he]

/-- An automorphism `θ` is inverse transpose in the matrix coordinates `e` exactly when it sends the
universal point, the identity of `H`, to the point with the inverse transpose matrix. -/
theorem coord_inverseTransposeCoordinateIso_iff :
    (∀ x, e.coord ((inverseTransposeCoordinateIso k e.dim).hom.hom x) = θ.hom.hom (e.coord x)) ↔
      e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id k H))) =
        GeneralLinearGroup.inverseTranspose (e.onPoints H (toConv (AlgHom.id k H))) := by
  refine ⟨fun h ↦ e.onPoints_mapDomain_eq_inverseTranspose h _, fun h x ↦ ?_⟩
  rw [onPoints_eq, onPoints_eq, ← pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso,
    (pointsMulEquiv e.dim).injective.eq_iff, WithConv.ext_iff, AlgHom.ext_iff] at h
  simpa only [BialgHom.mapDomain_apply_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    AlgHom.id_apply] using (h x).symm

/-- If `θ` is the inverse adjoint for the form `Pᵀ * P`, then it is inverse transpose after the
change of basis with `P`. -/
theorem coord_conj_inverseTransposeCoordinateIso (P : GL (Fin e.dim) k)
    (h : (e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id k H)))).valᵀ *
      (P.valᵀ * P.val).map (algebraMap k H) * (e.onPoints H (toConv (AlgHom.id k H))).val =
        (P.valᵀ * P.val).map (algebraMap k H)) (x : coordinateHopfAlgebra k e.dim) :
    (e.conj P).coord ((inverseTransposeCoordinateIso k e.dim).hom.hom x) =
      θ.hom.hom ((e.conj P).coord x) := by
  refine (e.conj P).coord_inverseTransposeCoordinateIso_iff.2 ?_ x
  set Q := GeneralLinearGroup.map (algebraMap k H) P
  set X := e.onPoints H (toConv (AlgHom.id k H))
  set Y := e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id k H)))
  have hPQ : (P.valᵀ * P.val).map (algebraMap k H) = Q.valᵀ * Q.val := by
    rw [Matrix.map_mul, transpose_map, GeneralLinearGroup.val_map_apply]
  rw [hPQ] at h
  have hQ₁ : Q.val * (Q⁻¹).val = 1 := Q.mul_inv
  have hQ₂ : (Q⁻¹).valᵀ * Q.valᵀ = 1 := by rw [← transpose_mul, hQ₁, transpose_one]
  have hYX : (Q * Y * Q⁻¹).valᵀ * (Q * X * Q⁻¹).val = 1 := by
    calc (Q * Y * Q⁻¹).valᵀ * (Q * X * Q⁻¹).val
        = (Q⁻¹).valᵀ * (Y.valᵀ * (Q.valᵀ * Q.val) * X.val) * (Q⁻¹).val := by
          simp only [Units.val_mul, transpose_mul, mul_assoc]
      _ = (Q⁻¹).valᵀ * Q.valᵀ * (Q.val * (Q⁻¹).val) := by rw [h]; simp only [mul_assoc]
      _ = 1 := by rw [hQ₁, hQ₂, one_mul]
  have hconj : Q * Y * Q⁻¹ = GeneralLinearGroup.inverseTranspose (Q * X * Q⁻¹) := by
    refine Units.ext ?_
    rw [GeneralLinearGroup.coe_inverseTranspose, ← transpose_inj, transpose_transpose]
    exact (Units.inv_eq_of_mul_eq_one_left hYX).symm
  exact (e.onPoints_conj H P _).trans
    (hconj.trans (congrArg GeneralLinearGroup.inverseTranspose (e.onPoints_conj H P _).symm))

end GeneralLinear.ClosedImmersion

section Real

open GeneralLinear

open scoped ComplexOrder TauCeti.PointTopology

variable {H : CommHopfAlgCat.{v} ℝ} {θ : H ≅ H} (e : ClosedImmersion ℝ H)

/-- The matrix of a point is the image of the universal matrix. -/
private theorem val_onPoints_eq_map {A : Type*} [CommRing A] [Algebra ℝ A]
    (x : WithConv (H →ₐ[ℝ] A)) :
    (e.onPoints A x).val = (e.onPoints H (toConv (AlgHom.id ℝ H))).val.map x.ofConv := by
  have h := e.onPoints_toConv_comp x.ofConv (toConv (AlgHom.id ℝ H))
  rw [ofConv_toConv, AlgHom.comp_id, toConv_ofConv] at h
  rw [h, GeneralLinearGroup.val_map_apply, RingHom.coe_coe]

private theorem val_onPoints_mapDomain_eq_map {A : Type*} [CommRing A] [Algebra ℝ A]
    (x : WithConv (H →ₐ[ℝ] A)) :
    (e.onPoints A (BialgHom.mapDomain θ.hom.hom x)).val =
      (e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id ℝ H)))).val.map x.ofConv := by
  have h := e.onPoints_mapValue x.ofConv (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id ℝ H)))
  rw [← BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id,
    toConv_ofConv] at h
  rw [h, GeneralLinearGroup.val_map_apply, RingHom.coe_coe]

/-- The matrix of the complex conjugate of a point is the entrywise conjugate. -/
private theorem val_onPoints_mapValue_conj (p : WithConv (H →ₐ[ℝ] ℂ)) :
    (e.onPoints ℂ (AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) p)).val =
      (e.onPoints ℂ p).val.map (starRingEnd ℂ) := by
  rw [e.onPoints_mapValue, GeneralLinearGroup.val_map_apply, RingHom.coe_coe, AlgEquiv.coe_toAlgHom,
    Complex.conjAe_coe]

/-- The compact group of twisted real points of a Cartan involution preserves a positive-definite
real form. -/
private theorem exists_posDef_of_isCartanInvolution (hθ : IsCartanInvolution θ) :
    ∃ S : Matrix (Fin e.dim) (Fin e.dim) ℝ, S.PosDef ∧ ∀ p ∈ twistedRealPointsSubgroup θ,
      (e.onPoints ℂ p).valᴴ * S.map ((↑) : ℝ → ℂ) * (e.onPoints ℂ p).val =
        S.map ((↑) : ℝ → ℂ) := by
  have hK : IsCompact
      ((twistedRealPointsSubgroup θ).map (e.onPoints ℂ) : Set (GL (Fin e.dim) ℂ)) := by
    rw [Subgroup.coe_map]
    exact (isCompact_iff_compactSpace.2 hθ.compactSpace_twistedRealPointsSubgroup).image
      (e.isEmbedding_onPoints ℂ).continuous
  obtain ⟨M, hM, hinv⟩ := GeneralLinearGroup.exists_posDef_conjTranspose_mul_mul_eq hK
  refine ⟨M.map Complex.re, hM.map_re, fun p hp ↦ ?_⟩
  have h₁ : (e.onPoints ℂ p).valᴴ * M * (e.onPoints ℂ p).val = M :=
    hinv _ ⟨p, hp, rfl⟩
  -- The twisted real points are stable under complex conjugation, so they also preserve the
  -- conjugate form.
  have h₂ : (e.onPoints ℂ p).valᴴ * M.map (starRingEnd ℂ) * (e.onPoints ℂ p).val =
      M.map (starRingEnd ℂ) := by
    have h : ((e.onPoints ℂ p).val.map (starRingEnd ℂ))ᴴ * M *
        (e.onPoints ℂ p).val.map (starRingEnd ℂ) = M := by
      rw [← val_onPoints_mapValue_conj]
      exact hinv _ ⟨_, mapValue_conj_mem_twistedRealPointsSubgroup hp, rfl⟩
    have hsq : ((e.onPoints ℂ p).val.map (starRingEnd ℂ)).map (starRingEnd ℂ) =
        (e.onPoints ℂ p).val := by ext; simp
    have hsq' : ((e.onPoints ℂ p).val.map (starRingEnd ℂ))ᴴ.map (starRingEnd ℂ) =
        (e.onPoints ℂ p).valᴴ := by ext; simp
    simpa only [Matrix.map_mul, hsq, hsq'] using congrArg (fun A ↦ A.map (starRingEnd ℂ)) h
  have hS : (M.map Complex.re).map ((↑) : ℝ → ℂ) = (2⁻¹ : ℂ) • (M + M.map (starRingEnd ℂ)) := by
    ext i j
    simp [Complex.re_eq_add_conj, div_eq_inv_mul]
  rw [hS, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h₁, h₂]

/-- A real form preserved by the twisted real points of an involution `θ` satisfies the
inverse-adjoint equation on the universal point, because the twisted real points are dense. -/
private theorem transpose_mul_mul_eq_of_forall_mem [ConnectedSpace (PrimeSpectrum H)]
    (hθ : θ.hom ≫ θ.hom = 𝟙 H)
    {S : Matrix (Fin e.dim) (Fin e.dim) ℝ}
    (hinv : ∀ p ∈ twistedRealPointsSubgroup θ,
      (e.onPoints ℂ p).valᴴ * S.map ((↑) : ℝ → ℂ) * (e.onPoints ℂ p).val =
        S.map ((↑) : ℝ → ℂ)) :
    (e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id ℝ H)))).valᵀ *
      S.map (algebraMap ℝ H) * (e.onPoints H (toConv (AlgHom.id ℝ H))).val =
        S.map (algebraMap ℝ H) := by
  have := e.finiteType
  ext i j
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_twistedRealPoints hθ fun p hp ↦ ?_)
  rw [map_sub, sub_eq_zero]
  have hp' := mem_twistedRealPointsSubgroup_iff (p := toConv p).2 hp
  have hS : (S.map (algebraMap ℝ H)).map p = S.map ((↑) : ℝ → ℂ) := by
    ext i j
    simp
  have h : ((e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id ℝ H)))).valᵀ *
      S.map (algebraMap ℝ H) * (e.onPoints H (toConv (AlgHom.id ℝ H))).val).map p =
        (S.map (algebraMap ℝ H)).map p := by
    have h₁ := val_onPoints_eq_map e (toConv p)
    have h₂ := val_onPoints_mapDomain_eq_map (θ := θ) e (toConv p)
    rw [mem_twistedRealPointsSubgroup_iff_mapDomain_eq.1 hp', val_onPoints_mapValue_conj] at h₂
    rw [ofConv_toConv] at h₁ h₂
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, ← h₁, ← h₂, hS]
    exact hinv (toConv p) hp'
  exact congrFun₂ h i j

/-- An automorphism which is inverse transpose in some matrix coordinates is a Cartan involution. -/
private theorem isCartanInvolution_of_coord_inverseTransposeCoordinateIso
    (he : ∀ x, e.coord ((inverseTransposeCoordinateIso ℝ e.dim).hom.hom x) =
      θ.hom.hom (e.coord x)) : IsCartanInvolution θ :=
  isCartanInvolution_inverseTransposeCoordinateIso.of_surjective (f := (e.coord : _ →ₐ[ℝ] H))
    e.surjective fun x ↦ (he x).symm

/-- If `θ` is the inverse adjoint for a positive-definite form, then it is inverse transpose after
the change to an orthonormal basis for this form. -/
private theorem exists_coord_inverseTransposeCoordinateIso_of_posDef
    {S : Matrix (Fin e.dim) (Fin e.dim) ℝ} (hS : S.PosDef)
    (h : (e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id ℝ H)))).valᵀ *
      S.map (algebraMap ℝ H) * (e.onPoints H (toConv (AlgHom.id ℝ H))).val =
        S.map (algebraMap ℝ H)) :
    ∃ e' : ClosedImmersion ℝ H, ∀ x,
      e'.coord ((inverseTransposeCoordinateIso ℝ e'.dim).hom.hom x) = θ.hom.hom (e'.coord x) := by
  obtain ⟨C, rfl⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  -- The dimension of `e.conj P` is `e.dim` by definition.
  refine ⟨e.conj (GeneralLinearGroup.transposeMulEquiv _ C).unop,
    e.coord_conj_inverseTransposeCoordinateIso _ ?_⟩
  rwa [GeneralLinearGroup.coe_unop_transposeMulEquiv, transpose_transpose]

/-- **The inverse-adjoint form of a Cartan involution.** Let `e` be a closed immersion of a
connected affine group over `ℝ` into `GLₙ`. An automorphism `θ` is a Cartan involution exactly when
there is a positive-definite symmetric matrix `S` for which `θ(x)` is the inverse adjoint of `x`,
that is `θ(x)ᵀ * S * x = S`, for the points `x` with values in every commutative `ℝ`-algebra. -/
theorem isCartanInvolution_iff_exists_posDef [ConnectedSpace (PrimeSpectrum H)] :
    IsCartanInvolution θ ↔ ∃ S : Matrix (Fin e.dim) (Fin e.dim) ℝ, S.PosDef ∧
      ∀ (A : Type v) [CommRing A] [Algebra ℝ A] (x : WithConv (H →ₐ[ℝ] A)),
        (e.onPoints A (BialgHom.mapDomain θ.hom.hom x)).valᵀ * S.map (algebraMap ℝ A) *
          (e.onPoints A x).val = S.map (algebraMap ℝ A) := by
  refine ⟨fun hθ ↦ ?_, fun ⟨S, hS, h⟩ ↦ ?_⟩
  · obtain ⟨S, hS, hinv⟩ := exists_posDef_of_isCartanInvolution e hθ
    refine ⟨S, hS, fun A _ _ x ↦ ?_⟩
    have h := congrArg (fun M ↦ M.map x.ofConv)
      (transpose_mul_mul_eq_of_forall_mem e hθ.hom_comp_self hinv)
    have hSA : (S.map (algebraMap ℝ H)).map x.ofConv = S.map (algebraMap ℝ A) := by
      ext i j
      simp
    rw [val_onPoints_mapDomain_eq_map, val_onPoints_eq_map e x]
    simpa only [Matrix.map_mul, transpose_map, hSA] using h
  · obtain ⟨e', he'⟩ := exists_coord_inverseTransposeCoordinateIso_of_posDef e hS
      (h H (toConv (AlgHom.id ℝ H)))
    exact isCartanInvolution_of_coord_inverseTransposeCoordinateIso e' he'

/-- **Cartan involutions are inverse transpose in suitable coordinates.** An automorphism `θ` of a
connected affine group of finite type over `ℝ` is a Cartan involution exactly when the group has a
closed immersion into some `GLₙ` under which `θ` is inverse transpose. -/
theorem isCartanInvolution_iff_exists_closedImmersion [Algebra.FiniteType ℝ H]
    [ConnectedSpace (PrimeSpectrum H)] :
    IsCartanInvolution θ ↔ ∃ e : ClosedImmersion ℝ H, ∀ x,
      e.coord ((inverseTransposeCoordinateIso ℝ e.dim).hom.hom x) = θ.hom.hom (e.coord x) := by
  refine ⟨fun hθ ↦ ?_, fun ⟨e, he⟩ ↦ isCartanInvolution_of_coord_inverseTransposeCoordinateIso e he⟩
  obtain ⟨e⟩ : Nonempty (ClosedImmersion ℝ H) := inferInstance
  obtain ⟨S, hS, h⟩ := (isCartanInvolution_iff_exists_posDef e).1 hθ
  exact exists_coord_inverseTransposeCoordinateIso_of_posDef e hS (h H (toConv (AlgHom.id ℝ H)))

end Real

end TauCeti
