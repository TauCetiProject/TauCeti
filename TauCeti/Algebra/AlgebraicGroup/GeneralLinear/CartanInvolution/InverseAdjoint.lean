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
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion.InverseTranspose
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

for the points `g` of `G` with values in every commutative `ℝ`-algebra. It is enough to have this
equation on the universal point, the identity of the coordinate algebra
(`TauCeti.GeneralLinear.ClosedImmersion.transpose_onPoints_mapDomain_mul_mul_eq`). So `θ(g)` is the
inverse of the adjoint of `g` for the inner product `S`. Changing the basis of `ℝⁿ` to an
orthonormal basis for `S`, one obtains a closed immersion for which `θ` is inverse transpose.

If `θ` is a Cartan involution, then its twisted real points form a compact group `U`, which
preserves a positive-definite Hermitian form on `ℂⁿ`. Since `U` is stable under complex conjugation,
the real part `S` of this form is also preserved by `U`. As `θ(g)` is the complex conjugate of `g`
for `g` in `U`, the displayed equation holds on `U`. It is an equation between regular functions,
and `U` is Zariski dense in `G`. Conversely, the displayed equation embeds the twisted real points
of `θ` as a closed subset of the compact unitary group of `S`.

The converse holds without connectedness, but the direct implication needs `G` to be connected. On
`G = 𝔾ₘ × μ₂` the involution `θ(t, s) = (s * t⁻¹, s)` has the compact group `{(t, 1) : |t| = 1}` of
twisted real points. But for `g = (1, -1)` and `z = (-1, 1)` one has `θ(g) = z * g`, so the
displayed equation would give `⟪g v, g v⟫ = -⟪v, v⟫` for the vectors `v` with `z v = -v`.

## Main results

* `TauCeti.GeneralLinear.ClosedImmersion.isCartanInvolution`,
  `TauCeti.GeneralLinear.ClosedImmersion.isCartanInvolution_of_posDef`: an automorphism of an affine
  group, connected or not, is a Cartan involution if it is inverse transpose in some matrix
  coordinates, or the inverse adjoint for a positive-definite form.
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

universe v

open GeneralLinear
open scoped ComplexOrder TauCeti.PointTopology

variable {H : CommHopfAlgCat.{v} ℝ} {θ : H ≅ H} (e : ClosedImmersion ℝ H)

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
    have h₁ := congrArg Units.val (e.onPoints_eq_map ℂ (toConv p))
    have h₂ := congrArg Units.val (e.onPoints_mapDomain_eq_map ℂ θ.hom.hom (toConv p))
    rw [mem_twistedRealPointsSubgroup_iff_mapDomain_eq.1 hp', val_onPoints_mapValue_conj] at h₂
    rw [GeneralLinearGroup.val_map_apply, RingHom.coe_coe, ofConv_toConv] at h₁ h₂
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, ← h₁, ← h₂, hS]
    exact hinv (toConv p) hp'
  exact congrFun₂ h i j

/-- **An automorphism which is inverse transpose in some matrix coordinates is a Cartan
involution.** The group need not be connected. -/
theorem GeneralLinear.ClosedImmersion.isCartanInvolution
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

/-- **An automorphism which is the inverse adjoint for a positive-definite form is a Cartan
involution.** The equation `θ(x)ᵀ * S * x = S` is needed only on the universal point `x`, the
identity of `H`. The group need not be connected. -/
theorem GeneralLinear.ClosedImmersion.isCartanInvolution_of_posDef
    {S : Matrix (Fin e.dim) (Fin e.dim) ℝ} (hS : S.PosDef)
    (h : (e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id ℝ H)))).valᵀ *
      S.map (algebraMap ℝ H) * (e.onPoints H (toConv (AlgHom.id ℝ H))).val =
        S.map (algebraMap ℝ H)) : IsCartanInvolution θ :=
  let ⟨e', he'⟩ := exists_coord_inverseTransposeCoordinateIso_of_posDef e hS h
  e'.isCartanInvolution he'

/-- **The inverse-adjoint form of a Cartan involution.** Let `e` be a closed immersion of a
connected affine group over `ℝ` into `GLₙ`. An automorphism `θ` is a Cartan involution exactly when
there is a positive-definite symmetric matrix `S` for which `θ(x)` is the inverse adjoint of `x`,
that is `θ(x)ᵀ * S * x = S`, for the universal point `x`, the identity of `H`. By
`TauCeti.GeneralLinear.ClosedImmersion.transpose_onPoints_mapDomain_mul_mul_eq` the equation then
holds for the points `x` with values in every commutative `ℝ`-algebra. -/
theorem isCartanInvolution_iff_exists_posDef [ConnectedSpace (PrimeSpectrum H)] :
    IsCartanInvolution θ ↔ ∃ S : Matrix (Fin e.dim) (Fin e.dim) ℝ, S.PosDef ∧
      (e.onPoints H (BialgHom.mapDomain θ.hom.hom (toConv (AlgHom.id ℝ H)))).valᵀ *
        S.map (algebraMap ℝ H) * (e.onPoints H (toConv (AlgHom.id ℝ H))).val =
          S.map (algebraMap ℝ H) := by
  refine ⟨fun hθ ↦ ?_, fun ⟨_, hS, h⟩ ↦ e.isCartanInvolution_of_posDef hS h⟩
  obtain ⟨S, hS, hinv⟩ := exists_posDef_of_isCartanInvolution e hθ
  exact ⟨S, hS, transpose_mul_mul_eq_of_forall_mem e hθ.hom_comp_self hinv⟩

/-- **Cartan involutions are inverse transpose in suitable coordinates.** An automorphism `θ` of a
connected affine group of finite type over `ℝ` is a Cartan involution exactly when the group has a
closed immersion into some `GLₙ` under which `θ` is inverse transpose. -/
theorem isCartanInvolution_iff_exists_closedImmersion [Algebra.FiniteType ℝ H]
    [ConnectedSpace (PrimeSpectrum H)] :
    IsCartanInvolution θ ↔ ∃ e : ClosedImmersion ℝ H, ∀ x,
      e.coord ((inverseTransposeCoordinateIso ℝ e.dim).hom.hom x) = θ.hom.hom (e.coord x) := by
  refine ⟨fun hθ ↦ ?_, fun ⟨e, he⟩ ↦ e.isCartanInvolution he⟩
  obtain ⟨e⟩ : Nonempty (ClosedImmersion ℝ H) := inferInstance
  obtain ⟨S, hS, h⟩ := (isCartanInvolution_iff_exists_posDef e).1 hθ
  exact exists_coord_inverseTransposeCoordinateIso_of_posDef e hS h

end TauCeti
