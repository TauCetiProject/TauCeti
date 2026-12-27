/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Basic
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Adjoint.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.DiagonalTorus.Base
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Basic
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Adjoint.TwoWeylCocharacter
import TauCeti.Data.Fin.Adjacent

/-!
# `PGLₙ`-opers through the root datum

The library has two oper conditions for a connection on the trivial `PGLₙ`-torsor. The predicate
`Derivation.IsOper` is stated for any affine group with a homomorphism from a split torus, a root
datum and a base: the connection is `∑ᵢ ψᵢ fᵢ + v` with units `ψᵢ`, generators `fᵢ` of the root
spaces of the negative simple roots, and `v` in the Lie algebra of `P(2ρ^∨)`. The predicate
`TauCeti.ProjectiveGeneralLinear.IsOper` says that the connection is given by an upper Hessenberg
matrix with units on the subdiagonal. This file proves that they agree, for `n = r + 1`, the
diagonal torus of `PGL_{r+1}` and the base of simple roots `ε_i - ε_(i+1)`.

The generators `fᵢ` can be taken to be the matrix units `E_(i+1)i`, and the Lie algebra of `P(2ρ^∨)`
consists of the upper triangular matrices. So the symbol `ψ` of a connection matrix is its
subdiagonal.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.negRootSpaceEquiv`: the root space of `-(ε_i - ε_j)`, with
  generator the matrix unit `E_ji`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.hasOperSymbol_tangentOfMatrix_iff`: the symbol of a connection
  matrix is its subdiagonal.
* `TauCeti.ProjectiveGeneralLinear.derivationIsOper_iff_isOper`: the two oper conditions agree.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.2.1 and §4.2.2.
-/

public section

open Matrix

namespace TauCeti.ProjectiveGeneralLinear

universe u v

variable {R : Type u} [CommRing R] {r : ℕ}
  [Module.Projective R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra (r + 1) R))]

/-- The root space of `PGL_{r+1}` for the negative of the root `ε_i - ε_j`, with generator the
matrix unit `E_ji` (`TauCeti.ProjectiveGeneralLinear.coe_negRootSpaceEquiv_apply`). -/
noncomputable def negRootSpaceEquiv (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    R ≃ₗ[R] Derivation.adjointWeightSpace (diagonalTorusCoordinateMap r R).hom
      (Multiplicative.ofAdd (-(diagonalRootDatum.{u} r).root p)) :=
  (rootSpaceEquiv ((diagonalRootDatum.{u} r).reflectionPerm p p)).trans <|
    LinearEquiv.ofEq _ _ <| by rw [RootPairing.root_reflectionPerm_self]

/-- The parametrization of the root space of `-(ε_i - ε_j)` sends `c` to `c` times the tangent
vector of the matrix unit `E_ji`. -/
@[simp]
theorem coe_negRootSpaceEquiv_apply (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) (c : R) :
    (negRootSpaceEquiv (R := R) p c :
      Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra (r + 1) R))) =
      c • (Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
        (tangentOfMatrix (r + 1) (single p.val.2 p.val.1 1)) := by
  rw [negRootSpaceEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    rootSpaceEquiv_apply_coe]
  congr 1
  rw [LinearEquiv.eq_symm_apply, cotangentLinearEquiv_rootVector, diagonalRootDatum_reflectionPerm]
  simp

/-- The coordinate on the root space of `-(ε_i - ε_j)` is the entry at `(j, i)` of the action on
`E_ii`. -/
@[simp]
theorem negRootSpaceEquiv_symm_apply (p : SplitTorus.CoordinateRootIndex (Fin (r + 1)))
    (x : Derivation.adjointWeightSpace (diagonalTorusCoordinateMap r R).hom
      (Multiplicative.ofAdd (-(diagonalRootDatum.{u} r).root p))) :
    (negRootSpaceEquiv (R := R) p).symm x =
      tangentEnd (R := R) (r + 1) (Derivation.cotangentLinearEquiv (R := R) (B := R) x.val)
        (single p.val.1 p.val.1 1) p.val.2 p.val.1 := by
  rw [negRootSpaceEquiv, LinearEquiv.symm_trans_apply, rootSpaceEquiv_symm_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, diagonalRootDatum_reflectionPerm]
  simp

variable {B : Type v} [CommRing B] [Algebra R B]

/-- The tangent vector `∑ᵢ ψᵢ fᵢ` is given by the matrix with subdiagonal `ψ` and zeros elsewhere,
when the `fᵢ` are the matrix units `E_(i+1)i`. -/
theorem negSimpleTangent_negRootSpaceEquiv (ψ : (diagonalRootBase.{u} r).support → B) :
    Derivation.negSimpleTangent (P := diagonalRootDatum r)
        (fun i ↦ negRootSpaceEquiv (R := R) i.val) ψ =
      tangentOfMatrix (r + 1) (∑ i, single i.val.val.2 i.val.val.1 (ψ i)) := by
  rw [Derivation.negSimpleTangent_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_negRootSpaceEquiv_apply, one_smul, tangentScalarExtensionEquiv_tmul_tangentOfMatrix]
  simp

/-- The matrix with subdiagonal `ψ` and zeros elsewhere has the entry `ψ i` at the subdiagonal
position of `i`. -/
private theorem sum_single_apply (ψ : (diagonalRootBase.{u} r).support → B)
    (i : (diagonalRootBase.{u} r).support) :
    (∑ j, single j.val.val.2 j.val.val.1 (ψ j) : Matrix (Fin (r + 1)) (Fin (r + 1)) B)
      i.val.val.2 i.val.val.1 = ψ i := by
  rw [Matrix.sum_apply, Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp), single_apply_same]
  refine single_apply_of_ne _ _ _ _ _ fun h ↦ hj ?_
  exact Subtype.ext (Subtype.ext (Prod.ext h.2 h.1))

/-- The matrix with subdiagonal `ψ` and zeros elsewhere vanishes below the subdiagonal. -/
private theorem sum_single_apply_of_lt (ψ : (diagonalRootBase.{u} r).support → B)
    {i j : Fin (r + 1)} (hij : (j : ℕ) + 1 < i) :
    (∑ k, single k.val.val.2 k.val.val.1 (ψ k) : Matrix (Fin (r + 1)) (Fin (r + 1)) B) i j = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ single_apply_of_ne _ _ _ _ _ ?_
  obtain ⟨l, hl⟩ := (mem_diagonalRootBase_support r _).1 k.property
  rintro ⟨rfl, rfl⟩
  simp [← hl] at hij

/-- **The symbol of a connection matrix is its subdiagonal.** For the generators `E_(i+1)i` of the
root spaces of the negative simple roots, the tangent vector given by `A` has symbol `ψ` exactly
when `A` is upper Hessenberg with subdiagonal `ψ`. -/
theorem hasOperSymbol_tangentOfMatrix_iff {A : Matrix (Fin (r + 1)) (Fin (r + 1)) B}
    {ψ : (diagonalRootBase.{u} r).support → B} :
    Derivation.HasOperSymbol (P := diagonalRootDatum r)
        (fun i ↦ negRootSpaceEquiv (R := R) i.val) (tangentOfMatrix (r + 1) A) ψ ↔
      A.IsUpperHessenberg ∧ ∀ i, A i.val.val.2 i.val.val.1 = ψ i := by
  rw [Derivation.hasOperSymbol_iff, negSimpleTangent_negRootSpaceEquiv, ← map_sub,
    tangentOfMatrix_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff, isUpperHessenberg_fin_iff]
  constructor
  · refine fun h ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have h0 := h (show j < i by omega)
      rwa [Matrix.sub_apply, sum_single_apply_of_lt ψ hij, sub_zero] at h0
    · obtain ⟨l, hl⟩ := (mem_diagonalRootBase_support r _).1 i.property
      have h0 := h (show i.val.val.1 < i.val.val.2 by simp [← hl])
      rwa [Matrix.sub_apply, sub_eq_zero, sum_single_apply] at h0
  · rintro ⟨hA, hψ⟩ i j (hij : j < i)
    rw [Matrix.sub_apply, sub_eq_zero]
    obtain hi | hi : (j : ℕ) + 1 < i ∨ (j : ℕ) + 1 = i := by omega
    · rw [hA i j hi, sum_single_apply_of_lt ψ hi]
    · let k : (diagonalRootBase.{u} r).support := ⟨⟨(j, i), hij.ne⟩,
        (mem_diagonalRootBase_support r _).2 ⟨⟨j, by omega⟩, by ext <;> simp [hi]⟩⟩
      exact (hψ k).trans (sum_single_apply ψ k).symm

/-- **The two oper conditions for `PGLₙ` agree**, for `n = r + 1`: a connection on the trivial
torsor is an oper relative to the root datum of the diagonal torus, the base of simple roots
`ε_i - ε_(i+1)` and any generators of the root spaces of the negative simple roots, exactly when it
is given by an upper Hessenberg matrix with units on the subdiagonal. -/
theorem derivationIsOper_iff_isOper
    (e : ∀ i : (diagonalRootBase.{u} r).support,
      R ≃ₗ[R] Derivation.adjointWeightSpace (diagonalTorusCoordinateMap r R).hom
        (Multiplicative.ofAdd (-(diagonalRootDatum.{u} r).root i)))
    {d : Derivation R (coordinateHopfAlgebra (r + 1) R)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra (r + 1) R) B)} :
    Derivation.IsOper e d ↔ IsOper d := by
  obtain ⟨A, rfl⟩ := tangentOfMatrix_surjective (r + 1) d
  rw [Derivation.isOper_congr_frame e fun i ↦ negRootSpaceEquiv i.val, Derivation.isOper_iff,
    isOper_tangentOfMatrix_iff, Fin.forall_not_isMax_iff (p := fun j i ↦ IsUnit (A i j))]
  refine (exists_congr fun ψ ↦ hasOperSymbol_tangentOfMatrix_iff).trans <|
    exists_and_left.trans <| and_congr_right fun _ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, hψ⟩ j
    have h := hψ ⟨SpecialLinear.diagonalSimpleRootIndex r j, by simp⟩
    simp only [SpecialLinear.diagonalSimpleRootIndex_fst,
      SpecialLinear.diagonalSimpleRootIndex_snd] at h
    exact h ▸ Units.isUnit _
  · have hu (i : (diagonalRootBase.{u} r).support) : IsUnit (A i.val.val.2 i.val.val.1) := by
      obtain ⟨l, hl⟩ := (mem_diagonalRootBase_support r _).1 i.property
      simpa [← hl] using h l
    exact ⟨fun i ↦ (hu i).unit, fun _ ↦ rfl⟩

end TauCeti.ProjectiveGeneralLinear
