/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
public import TauCeti.RepresentationTheory.DiscreteSeries.TransvectionBound
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection

/-!
# Peaks of bounded holomorphic forms lie away from the cusps

Let `E` be a CM field with a CM type `Φ`, and let `V` be a hermitian space with an adelic frame of
signs `s ∈ {±1}^ι` (`TauCeti.FramedHermitianSpace`), with adelic unitary group
`G(s) = G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup`). At each point `g ∈ G(s)`, the moved space
`V · g` has first minimum `λ(V · g) ∈ (0, 1]` (`TauCeti.FramedHermitianSpace.firstMinimum`), which
measures the distance from the cusps.

This file proves that peaks of bounded holomorphic automorphic forms of principal level stay
bounded away from the cusps:

* If `F : G(s) → ℂ` is left invariant under the rational points `Γ_V`, right invariant under the
  principal congruence subgroup `K(p)` for a purely imaginary algebraic integer `p ∈ 𝓞_E` with
  `0 < Im Φ_w(p) ≤ A'` at every infinite place `w`, bounded by `C`, and at `g` its archimedean
  translate `h ↦ F(g · (h, 1))` is holomorphic of weight `u`
  (`TauCeti.DiscreteSeries.IsHolOfWeight`) for a positive-first order `o`, with holomorphic gap `1`
  and `|u_{w,i}| ≤ A` (`2 ≤ A`, `1 ≤ A A'`), then whenever `λ(V · g) < (A A')⁻¹/²`, a shortest
  nonzero vector of the moved lattice is isotropic and produces an adelic unitary transvection
  fixing `h ↦ F(g · (h, 1))`, so the transvection Schwarz bound
  (`TauCeti.DiscreteSeries.norm_one_le_of_transvection_invariant`) forces
  `‖F g‖ ≤ C · exp(2 - 2π)` (`TauCeti.FramedHermitianSpace.norm_le_mul_exp_of_firstMinimum_lt`).
* Since `exp(2 - 2π) < 1 / 2`, at any **peak** `g` of `F` (`‖F g‖ > (⨆ x, ‖F x‖) / 2`,
  `TauCeti.IsPeak`), the first minimum satisfies `(A A')⁻¹/² ≤ λ(V · g)`
  (`TauCeti.FramedHermitianSpace.le_firstMinimum_of_isPeak`).

## Main definitions

* `TauCeti.fockUnitaryEquiv`: the topological group isomorphism `G_∞(s) ≃ₜ* ∏_w U(s)` sending `g`
  to `(Φ_w g_w)_w` (`TauCeti.fockUnitaryAt`).

## Main results

* `TauCeti.FramedHermitianSpace.finiteRationalEmbedding_unitaryTransvection_mem_principalLevel`:
  the rational unitary transvection along an isotropic vector of `V.lattice` with purely imaginary
  parameter `-p` (`p ∈ 𝓞_E`) has finite part in the principal level `K(p)`.
* `TauCeti.FramedHermitianSpace.norm_le_mul_exp_of_firstMinimum_lt`: bound
  `‖F g‖ ≤ C · exp(2 - 2π)` when the first minimum at `g` is below `(A A')⁻¹/²`.
* `TauCeti.FramedHermitianSpace.le_firstMinimum_of_isPeak`: at every peak `g` of `F`,
  `(A A')⁻¹/² ≤ λ(V · g)`.

## Attribution

Ported and refactored from `New.Rows.IsPeak.le_firstMinimum` in
`src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `6286ac860`, Apache
2.0; it descends from https://github.com/lsernau/grh-lean), reusing `TauCeti.IsPeak` from
`TauCeti.Analysis.Normed.Group.Basic`. Here the rational transvection is constructed directly via
`Matrix.unitaryGroupOf.unitaryTransvection` on `V.gram` and transported through
`V.rationalEmbedding`, and holomorphy is only assumed at the single point `g`.

## References

* C. Poor and D. S. Yuen, *Linear dependence among Siegel modular forms*, Math. Ann. 318 (2000),
  205–234, Theorem 1.3.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

/-! ### Identifying `G_∞(s)` with `∏_w U(s)` via a CM type -/

section FockUnitaryEquiv

variable {E : Type*} [Field E]

private theorem ext_infiniteAdeleToComplex (Φ : CMType E) {a b : InfiniteAdeleRing E}
    (h : ∀ w : InfinitePlace E, Φ.infiniteAdeleToComplex w a = Φ.infiniteAdeleToComplex w b) :
    a = b :=
  funext fun w ↦ (Φ.completionEmbedding w).injective (by simpa using h w)

private theorem ext_map_cmInfiniteAdeleToComplex {κ : Type*} (Φ : CMType E)
    {M N : Matrix κ κ (InfiniteAdeleRing E)}
    (h : ∀ w : InfinitePlace E,
      M.map (Φ.infiniteAdeleToComplex w) = N.map (Φ.infiniteAdeleToComplex w)) :
    M = N := by
  ext i j
  exact ext_infiniteAdeleToComplex Φ fun w ↦ by
    simpa only [Matrix.map_apply] using congrFun (congrFun (h w) i) j

variable [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The element of `G_∞(s)` with prescribed components in `Fock.unitaryGroup s` at each infinite
place `w`, read through the CM type `Φ`. -/
def ofFockUnitary (Φ : CMType E) (s : ι → ℤˣ) (p : InfinitePlace E → Fock.unitaryGroup s) :
    infiniteAdelicUnitaryGroup E s :=
  unitaryGroupOf.ofMatrix (isUnit_diagonal_intCast_units s)
    (Matrix.of fun i j w ↦ (Φ.completionRingEquiv w).symm (((p w : GL ι ℂ) : Matrix ι ι ℂ) i j))
    (ext_map_cmInfiniteAdeleToComplex Φ fun w ↦ by
      have hmap :
          (Matrix.of fun i j (v : InfinitePlace E) ↦
            (Φ.completionRingEquiv v).symm (((p v : GL ι ℂ) : Matrix ι ι ℂ) i j)).map
              (Φ.infiniteAdeleToComplex w) = ((p w : GL ι ℂ) : Matrix ι ι ℂ) := by
        ext i j
        simp [CMType.infiniteAdeleToComplex_apply, ← CMType.completionRingEquiv_apply]
      have hstar (M : Matrix ι ι (InfiniteAdeleRing E)) :
          (star M).map (Φ.infiniteAdeleToComplex w) =
            star (M.map (Φ.infiniteAdeleToComplex w)) := by
        rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_map _ (Φ.infiniteAdeleToComplex_star w)]
      rw [Matrix.map_mul, Matrix.map_mul, hstar, hmap, diagonal_map (map_zero _)]
      simpa only [map_intCast, ← Fock.signMatrix_eq_diagonal] using
        mem_unitaryGroupOf_iff.1 (p w).property)

@[simp]
private theorem coe_ofFockUnitary_map (Φ : CMType E) (s : ι → ℤˣ)
    (p : InfinitePlace E → Fock.unitaryGroup s) (w : InfinitePlace E) :
    (((ofFockUnitary Φ s p : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)).map
      (Φ.infiniteAdeleToComplex w)) = ((p w : GL ι ℂ) : Matrix ι ι ℂ) := by
  ext i j
  simp [ofFockUnitary, CMType.infiniteAdeleToComplex_apply, ← CMType.completionRingEquiv_apply]

/-- The **product identification of `G_∞(s)` through a CM type `Φ`**: the topological group
isomorphism `G_∞(s) ≃ₜ* ∏_w U(s)` whose `w`-th component is `TauCeti.fockUnitaryAt Φ w s`. -/
def fockUnitaryEquiv (Φ : CMType E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s ≃ₜ* (InfinitePlace E → Fock.unitaryGroup s) where
  toFun g w := fockUnitaryAt Φ w s g
  invFun := ofFockUnitary Φ s
  left_inv g := unitaryGroupOf.ext <| ext_map_cmInfiniteAdeleToComplex Φ fun w ↦ by
    rw [coe_ofFockUnitary_map, coe_fockUnitaryAt, CMType.coe_unitaryAt]
  right_inv p := funext fun w ↦ unitaryGroupOf.ext <| by
    rw [coe_fockUnitaryAt, CMType.coe_unitaryAt, coe_ofFockUnitary_map]
  map_mul' g h := funext fun w ↦ map_mul (fockUnitaryAt Φ w s) g h
  continuous_toFun := continuous_pi fun w ↦ continuous_fockUnitaryAt Φ w s
  continuous_invFun := by
    refine (unitaryGroupOf.isClosedEmbedding_val
      (isUnit_diagonal_intCast_units s)).continuous_iff.2 ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun w ↦ ?_
    have h : (fun p : InfinitePlace E → Fock.unitaryGroup s ↦
        (((ofFockUnitary Φ s p : GL ι (InfiniteAdeleRing E)) :
          Matrix ι ι (InfiniteAdeleRing E)) i j) w) =
        fun p ↦ (Φ.completionRingEquiv w).symm (((p w : GL ι ℂ) : Matrix ι ι ℂ) i j) := by
      ext p
      simp [ofFockUnitary]
    change Continuous fun p ↦
      (((ofFockUnitary Φ s p : GL ι (InfiniteAdeleRing E)) :
        Matrix ι ι (InfiniteAdeleRing E)) i j) w
    rw [h]
    exact (Φ.continuous_completionRingEquiv_symm w).comp <|
      ((continuous_apply j).comp ((continuous_apply i).comp
        (unitaryGroupOf.continuous_val.comp (continuous_apply w))))

/-- Evaluating `fockUnitaryEquiv Φ s` at an infinite place `w` gives `fockUnitaryAt Φ w s`. -/
@[simp]
theorem fockUnitaryEquiv_apply (Φ : CMType E) (s : ι → ℤˣ)
    (g : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) :
    fockUnitaryEquiv Φ s g w = fockUnitaryAt Φ w s g :=
  (rfl)

/-- The inverse of `fockUnitaryEquiv Φ s` is `ofFockUnitary Φ s`. -/
@[simp]
theorem fockUnitaryEquiv_symm_apply (Φ : CMType E) (s : ι → ℤˣ)
    (p : InfinitePlace E → Fock.unitaryGroup s) :
    (fockUnitaryEquiv Φ s).symm p = ofFockUnitary Φ s p :=
  (rfl)

end FockUnitaryEquiv

/-! ### Adelic unitary transvections and peaks away from the cusps -/

namespace FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

private theorem star_mulVec_inv_frame_snd (y : ι → E) :
    let u : ι → 𝔸ᶠ[E] := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)
    star u ⬝ᵥ u = algebraMap E 𝔸ᶠ[E] (star y ⬝ᵥ V.gram *ᵥ y) := by
  intro u
  have hcoord : (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) *ᵥ u = algebraMap E 𝔸ᶠ[E] ∘ y :=
    GeneralLinearGroup.mulVec_inv_mulVec V.frame.2 (algebraMap E 𝔸ᶠ[E] ∘ y)
  have hmap : algebraMap E 𝔸ᶠ[E] (star y ⬝ᵥ V.gram *ᵥ y) =
      star (algebraMap E 𝔸ᶠ[E] ∘ y) ⬝ᵥ
        V.gram.map (algebraMap E 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y) := by
    simp [dotProduct, mulVec, map_sum, map_mul]
  rw [hmap, ← hcoord, ← star_dotProduct_conjTranspose_mul_mul_mulVec, ← star_eq_conjTranspose,
    V.star_mul_gram_mul_snd, one_mulVec]

private theorem map_unitaryTransvection_gram {R : Type*} [CommRing R] [StarRing R]
    (f : E →+* R) (hf : ∀ x : E, f (star x) = star (f x)) (y : ι → E) (a : E) :
    (V.gram.unitaryTransvection (starRingEnd E) y a).map f =
      1 + f a • vecMulVec (f ∘ y) (star (f ∘ y) ᵥ* V.gram.map f) := by
  ext r c
  have hstar : ∀ k, f (starRingEnd E (y k)) = star (f (y k)) := fun k ↦ hf (y k)
  simp [unitaryTransvection_def, Matrix.one_apply, vecMulVec_apply, vecMul, dotProduct, map_sum,
    hstar]

private theorem coe_map_unitaryTransvection_gram {R : Type*} [CommRing R] [StarRing R]
    (f : E →+* R) (hf : ∀ x : E, f (star x) = star (f x)) {y : ι → E} {p : 𝓞 E}
    (hp : star (p : E) = -(p : E)) (hy_iso : star y ⬝ᵥ V.gram *ᵥ y = 0) :
    ((GeneralLinearGroup.map f
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-(p : E))
        (by rw [hy_iso, mul_zero, add_zero, star_neg, hp, neg_neg, neg_add_cancel]) :
        GL ι E)) : Matrix ι ι R) =
      1 + (-f (p : E)) • vecMulVec (f ∘ y) (star (f ∘ y) ᵥ* V.gram.map f) := by
  change ((unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-(p : E)) _ : GL ι E) :
    Matrix ι ι E).map f = _
  rw [unitaryGroupOf.val_unitaryTransvection, map_unitaryTransvection_gram V f hf, map_neg]

private theorem coe_integralGL_unitaryTransvection_one
    {u : ι → 𝔸ᶠ[E]} (hu : ∀ i, u i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    {p : 𝓞 E} (hp : star (p : E) = -(p : E)) (hu_iso : star u ⬝ᵥ u = 0) :
    let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
    ∃ h : GL ι O,
      (↑(FiniteAdeleRing.integralGL E ι h) : Matrix ι ι 𝔸ᶠ[E]) =
        1 + (-(algebraMap E 𝔸ᶠ[E] (p : E))) • vecMulVec u (star u) ∧
      ∀ i j, (h : Matrix ι ι O) i j - (1 : Matrix ι ι O) i j ∈
        FiniteAdeleRing.completedIdeal E (Ideal.span {p}) := by
  intro O
  let z : ι → O := fun i ↦ ⟨u i, hu i⟩
  let a : O := -algebraMap (𝓞 E) O p
  have ha_add : a + star a = 0 := Subtype.ext <| by
    change -(algebraMap E 𝔸ᶠ[E] (p : E)) + star (-(algebraMap E 𝔸ᶠ[E] (p : E))) = 0
    rw [star_neg, ← algebraMap_star_comm, hp, map_neg, neg_neg, neg_add_cancel]
  have hz_iso : star z ⬝ᵥ (1 : Matrix ι ι O) *ᵥ z = 0 := Subtype.ext <| by
    have hcoe : ((star z ⬝ᵥ (1 : Matrix ι ι O) *ᵥ z : O) : 𝔸ᶠ[E]) = star u ⬝ᵥ u := by
      change O.val (star z ⬝ᵥ (1 : Matrix ι ι O) *ᵥ z) = star u ⬝ᵥ u
      rw [Matrix.one_mulVec, dotProduct, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hcoe, hu_iso, ZeroMemClass.coe_zero]
  have ha_adm : a + star a + a * star a * (star z ⬝ᵥ (1 : Matrix ι ι O) *ᵥ z) = 0 := by
    rw [ha_add, hz_iso, mul_zero, add_zero]
  refine ⟨(unitaryGroupOf.unitaryTransvection Matrix.isHermitian_one z a ha_adm : GL ι O), ?_, ?_⟩
  · refine Matrix.ext fun r c ↦ ?_
    have hstar_z : ((star (z c) : O) : 𝔸ᶠ[E]) = star (u c) := rfl
    rw [FiniteAdeleRing.integralGL_apply]
    change (((unitaryGroupOf.unitaryTransvection Matrix.isHermitian_one z a ha_adm : GL ι O) :
      Matrix ι ι O) r c : 𝔸ᶠ[E]) = _
    rw [unitaryGroupOf.val_unitaryTransvection, unitaryTransvection_def, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, vecMulVec_apply]
    simp only [Matrix.one_apply, apply_ite, OneMemClass.coe_one, ZeroMemClass.coe_zero,
      AddMemClass.coe_add, MulMemClass.coe_mul, Matrix.vecMul_one, Pi.star_apply,
      Function.comp_apply, starRingEnd_apply, hstar_z]
    rfl
  · intro i j
    rw [FiniteAdeleRing.completedIdeal_span_singleton, Ideal.mem_span_singleton]
    refine ⟨-(z i * star (z j)), ?_⟩
    change ((unitaryGroupOf.unitaryTransvection Matrix.isHermitian_one z a ha_adm : GL ι O) :
      Matrix ι ι O) i j - (1 : Matrix ι ι O) i j = _
    rw [unitaryGroupOf.val_unitaryTransvection, unitaryTransvection_def, Matrix.add_apply,
      add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Matrix.vecMul_one]
    simp only [a, Function.comp_apply, starRingEnd_apply, neg_mul, mul_neg]
    rfl

/-- The **finite component of a rational transvection along an isotropic lattice vector** lies in
the principal congruence level `K(p)`. -/
theorem finiteRationalEmbedding_unitaryTransvection_mem_principalLevel
    {y : ι → E} {p : 𝓞 E} (hp : star (p : E) = -(p : E))
    (hy : y ∈ V.lattice) (hy_iso : star y ⬝ᵥ V.gram *ᵥ y = 0) :
    V.finiteRationalEmbedding
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-(p : E))
        (by rw [hy_iso, mul_zero, add_zero, star_neg, hp, neg_neg, neg_add_cancel])) ∈
      principalUnitaryLevel E ι (Ideal.span {p}) := by
  let u : ι → 𝔸ᶠ[E] := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)
  have hu_iso : star u ⬝ᵥ u = 0 := by rw [star_mulVec_inv_frame_snd V y, hy_iso, map_zero]
  obtain ⟨h, hmat, hmod⟩ :=
    coe_integralGL_unitaryTransvection_one (V.mem_lattice_iff.1 hy) hp hu_iso
  refine mem_principalUnitaryLevel_iff.2 ⟨h, ?_, hmod⟩
  apply Units.ext
  have hvec : star (algebraMap E 𝔸ᶠ[E] ∘ y) ᵥ*
      (V.gram.map (algebraMap E 𝔸ᶠ[E]) * (↑V.frame.2 : Matrix ι ι 𝔸ᶠ[E])) = star u := by
    rw [← V.star_inv_frame_snd, Matrix.star_eq_conjTranspose, ← star_mulVec]
  have hgl := V.coe_map_unitaryTransvection_gram (algebraMap E 𝔸ᶠ[E])
    (fun x ↦ algebraMap_star_comm x) hp hy_iso
  have hinv : (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * (↑V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) = 1 :=
    V.frame.2.inv_mul
  rw [V.coe_finiteRationalEmbedding, hmat]
  simp only [Units.val_mul, hgl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hinv,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_vecMul, hvec]
  rfl

/-- The archimedean inverse-frame coordinates of `y ∈ E^ι` at an infinite place `w`, read in `ℂ`
through a CM type `Φ`. -/
def cmArchCoordsAt (Φ : CMType E) (w : InfinitePlace E) (y : ι → E) : ι → ℂ :=
  fun i ↦ Φ.infiniteAdeleToComplex w
    (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      (algebraMap E (InfiniteAdeleRing E) ∘ y)) i)

/-- The `Φ`-coordinates at `w` have the same entrywise norms as `V.archCoordsAt w y`. -/
theorem norm_cmArchCoordsAt (Φ : CMType E) (w : InfinitePlace E) (y : ι → E) (i : ι) :
    ‖V.cmArchCoordsAt Φ w y i‖ = ‖V.archCoordsAt w y i‖ := by
  rw [cmArchCoordsAt, CMType.infiniteAdeleToComplex_apply, Φ.norm_completionEmbedding,
    archCoordsAt_apply, archCoords_apply,
    (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]

/-- Summing the squared Euclidean norms of `V.cmArchCoordsAt Φ w y` over all infinite places `w`
recovers `V.vectorLength y ^ 2`. -/
theorem sum_norm_cmArchCoordsAt_sq (Φ : CMType E) (y : ι → E) :
    ∑ w : InfinitePlace E, ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2 = V.vectorLength y ^ 2 := by
  rw [V.vectorLength_sq_eq_sum_norm_archCoordsAt_sq]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [V.norm_cmArchCoordsAt Φ w y i]

/-- In `Φ`-coordinates at `w`, the signed pairing of `y` with itself is `Φ_w(⟨y, y⟩_J)`. -/
theorem star_dotProduct_signMatrix_mulVec_cmArchCoordsAt (Φ : CMType E)
    (w : InfinitePlace E) (y : ι → E) :
    star (V.cmArchCoordsAt Φ w y) ⬝ᵥ Fock.signMatrix s *ᵥ V.cmArchCoordsAt Φ w y =
      Φ.embedding w (star y ⬝ᵥ V.gram *ᵥ y) := by
  have h := congrArg (Φ.infiniteAdeleToComplex w) (V.algebraMap_star_dotProduct_gram_mulVec y y)
  have hleft : Φ.infiniteAdeleToComplex w (algebraMap E (InfiniteAdeleRing E)
      (star y ⬝ᵥ V.gram *ᵥ y)) = Φ.embedding w (star y ⬝ᵥ V.gram *ᵥ y) := by
    rw [CMType.infiniteAdeleToComplex_apply]
    exact Φ.completionEmbedding_algebraMap w _
  rw [hleft] at h
  rw [h, Fock.signMatrix_eq_diagonal]
  simp [cmArchCoordsAt, dotProduct, mulVec_diagonal, map_sum, map_mul,
    Φ.infiniteAdeleToComplex_star]

/-- The archimedean component at `w` (read through `Φ`) of the rational unitary transvection along
an isotropic vector `y` with purely imaginary parameter `-p` is the complex unitary transvection
along `V.cmArchCoordsAt Φ w y` with parameter `-Φ_w(p)`. -/
theorem fockUnitaryAt_infiniteRationalEmbedding_unitaryTransvection
    (Φ : CMType E) (w : InfinitePlace E) {y : ι → E} {p : 𝓞 E}
    (hp : star (p : E) = -(p : E)) (hy_iso : star y ⬝ᵥ V.gram *ᵥ y = 0) :
    ((fockUnitaryAt Φ w s (V.infiniteRationalEmbedding
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-(p : E))
        (by rw [hy_iso, mul_zero, add_zero, star_neg, hp, neg_neg, neg_add_cancel]))) : GL ι ℂ) :
      Matrix ι ι ℂ) =
      (Fock.signMatrix s).unitaryTransvection (starRingEnd ℂ) (V.cmArchCoordsAt Φ w y)
        (-(Φ.embedding w (p : E))) := by
  let u : ι → InfiniteAdeleRing E :=
    (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (algebraMap E (InfiniteAdeleRing E) ∘ y)
  have hvec : star (algebraMap E (InfiniteAdeleRing E) ∘ y) ᵥ*
      (V.gram.map (algebraMap E (InfiniteAdeleRing E)) *
        (↑V.frame.1 : Matrix ι ι (InfiniteAdeleRing E))) =
      star u ᵥ* diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) := by
    rw [← V.star_inv_frame_fst_mul_diagonal, ← Matrix.vecMul_vecMul,
      Matrix.star_eq_conjTranspose, ← star_mulVec]
  have hgl := V.coe_map_unitaryTransvection_gram (algebraMap E (InfiniteAdeleRing E))
    (fun x ↦ algebraMap_star_comm x) hp hy_iso
  have hinv : (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *
      (↑V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)) = 1 := V.frame.1.inv_mul
  have hinf : ((V.infiniteRationalEmbedding
      (unitaryGroupOf.unitaryTransvection V.isHermitian_gram y (-(p : E))
        (by rw [hy_iso, mul_zero, add_zero, star_neg, hp, neg_neg, neg_add_cancel])) :
      GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) =
      1 + (-(algebraMap E (InfiniteAdeleRing E) (p : E))) •
        vecMulVec u (star u ᵥ* diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) := by
    rw [V.coe_infiniteRationalEmbedding]
    simp only [Units.val_mul, hgl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hinv,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_vecMul, hvec]
    rfl
  rw [coe_fockUnitaryAt, CMType.coe_unitaryAt, hinf]
  ext r c
  have hp_map : Φ.infiniteAdeleToComplex w (algebraMap E (InfiniteAdeleRing E) (p : E)) =
      Φ.embedding w (p : E) := by
    rw [CMType.infiniteAdeleToComplex_apply]
    exact Φ.completionEmbedding_algebraMap w (p : E)
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, smul_eq_mul, map_mul, map_neg,
    hp_map, unitaryTransvection_def, Fock.signMatrix_eq_diagonal, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.one_apply, apply_ite, map_one, map_zero, vecMulVec_apply, vecMul_diagonal,
    map_mul, map_intCast, Pi.star_apply, Φ.infiniteAdeleToComplex_star, cmArchCoordsAt, u, neg_mul,
    Function.comp_apply, starRingEnd_apply]

private theorem ofInfinite_mul_eq_mul_ofFinite_inv (t : adelicUnitaryGroup E s)
    (h : infiniteAdelicUnitaryGroup E s) :
    adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s t * h) =
      t * adelicUnitaryGroup.ofInfinite E s h *
        adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹ := by
  have ht : adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s t) *
      adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t) = t := by
    rw [adelicUnitaryGroup.ofInfinite_mul_ofFinite,
      adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart]
  calc adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s t * h)
      = adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s t) *
          adelicUnitaryGroup.ofInfinite E s h := map_mul _ _ _
    _ = adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s t) *
          (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t) *
            adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹) *
          adelicUnitaryGroup.ofInfinite E s h := by
          rw [← map_mul (adelicUnitaryGroup.ofFinite E s), mul_inv_cancel, map_one, mul_one]
    _ = t * (adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹ *
          adelicUnitaryGroup.ofInfinite E s h) := by
          rw [← mul_assoc, ht, mul_assoc]
    _ = t * adelicUnitaryGroup.ofInfinite E s h *
          adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹ := by
          rw [← adelicUnitaryGroup.ofInfinite_mul_ofFinite, mul_assoc]

private theorem sum_im_mul_norm_cmArchCoordsAt_sq_le (Φ : CMType E) {y : ι → E} {A A' : ℝ}
    {p : 𝓞 E} (hA : 0 < A) (hAA' : 1 ≤ A * A')
    (hp_im : ∀ w : InfinitePlace E, (Φ.embedding w (p : E)).im ∈ Set.Ioc 0 A')
    (hlen : V.vectorLength y < (√(A * A'))⁻¹) :
    ∑ w : InfinitePlace E, (Φ.embedding w (p : E)).im * ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2 ≤
      A⁻¹ := by
  have hA'pos : 0 < A' := by nlinarith
  have hlen_sq : V.vectorLength y ^ 2 < (A * A')⁻¹ := by
    rw [← Real.sq_sqrt (show 0 ≤ (A * A')⁻¹ by positivity), Real.sqrt_inv]
    exact sq_lt_sq' (by linarith [V.vectorLength_nonneg y]) hlen
  calc ∑ w : InfinitePlace E,
        (Φ.embedding w (p : E)).im * ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2
      ≤ ∑ w : InfinitePlace E, A' * ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2 :=
        Finset.sum_le_sum fun w _ ↦
          mul_le_mul_of_nonneg_right (hp_im w).2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = A' * V.vectorLength y ^ 2 := by
        rw [← Finset.mul_sum, V.sum_norm_cmArchCoordsAt_sq Φ y]
    _ ≤ A' * (A * A')⁻¹ := mul_le_mul_of_nonneg_left hlen_sq.le hA'pos.le
    _ = A⁻¹ := by field_simp

private theorem transvection_fixes_archTranslate (Φ : CMType E)
    {F : adelicUnitaryGroup E s → ℂ} {g : adelicUnitaryGroup E s} {p : 𝓞 E}
    {y : ι → E} (hp : star (p : E) = -(p : E))
    (hy_lat : y ∈ (MulOpposite.op g • V).lattice)
    (hy_iso : star y ⬝ᵥ (MulOpposite.op g • V).gram *ᵥ y = 0)
    (h_rat : ∀ γ ∈ V.rationalPoints, ∀ x, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalUnitaryLevel E ι (Ideal.span {p}), ∀ x,
      F (x * adelicUnitaryGroup.ofFinite E s k) = F x) :
    let W := MulOpposite.op g • V
    let γ : unitaryGroupOf W.gram := unitaryGroupOf.unitaryTransvection W.isHermitian_gram y
      (-(p : E)) (by rw [hy_iso, mul_zero, add_zero, star_neg, hp, neg_neg, neg_add_cancel])
    let t_inf : InfinitePlace E → Fock.unitaryGroup s :=
      fun w ↦ fockUnitaryAt Φ w s (W.infiniteRationalEmbedding γ)
    ∀ h : InfinitePlace E → Fock.unitaryGroup s,
      F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm (t_inf * h))) =
        F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h)) := by
  intro W γ t_inf h
  let t : adelicUnitaryGroup E s := W.rationalEmbedding γ
  have ht_inf : t_inf = fockUnitaryEquiv Φ s (adelicUnitaryGroup.infinitePart E s t) :=
    funext fun w ↦ by rw [fockUnitaryEquiv_apply, W.infinitePart_rationalEmbedding]
  have ht_rat : g * t * g⁻¹ ∈ V.rationalPoints := by
    have ht_mem : t ∈ W.rationalPoints := W.rationalPoints_def ▸ ⟨γ, rfl⟩
    rw [V.rationalPoints_smul] at ht_mem
    obtain ⟨γ', hγ', hγ'_eq⟩ := ht_mem
    have hconj : g * t * g⁻¹ = γ' := by
      rw [← hγ'_eq]
      change g * (g⁻¹ * γ' * g) * g⁻¹ = γ'
      group
    exact hconj ▸ hγ'
  have ht_fin : adelicUnitaryGroup.finitePart E s t ∈ principalUnitaryLevel E ι (Ideal.span {p}) :=
    (W.finitePart_rationalEmbedding γ).symm ▸
      W.finiteRationalEmbedding_unitaryTransvection_mem_principalLevel hp hy_lat hy_iso
  rw [ht_inf, map_mul, (fockUnitaryEquiv Φ s).symm_apply_apply, ofInfinite_mul_eq_mul_ofFinite_inv]
  calc F (g * (t * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h) *
          adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹))
      = F ((g * t * g⁻¹) *
          (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h) *
            adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹)) := by
          congr 1; group
    _ = F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h) *
          adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s t)⁻¹) :=
          h_rat _ ht_rat _
    _ = F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h)) :=
          h_level _ (inv_mem ht_fin) _

/-- **Holomorphic forms are exponentially small near a cusp**: if `F : G(s) → ℂ` is bounded by `C`,
left `Γ_V`-invariant, right `K(p)`-invariant for a purely imaginary `p ∈ 𝓞_E` with
`0 < Im Φ_w(p) ≤ A'` at every infinite place `w`, and at `g` its archimedean translate is
holomorphic of weight `u` (gap `1`, `|u_{w,i}| ≤ A`, `2 ≤ A`, `1 ≤ A A'`), then
`λ(V · g) < (A A')⁻¹/²` implies `‖F g‖ ≤ C · exp(2 - 2π)`. -/
theorem norm_le_mul_exp_of_firstMinimum_lt (Φ : CMType E) {o : ι → ℤ}
    {u : InfinitePlace E → ι → ℤ} {F : adelicUnitaryGroup E s → ℂ} {g : adelicUnitaryGroup E s}
    {A A' C : ℝ} {p : 𝓞 E}
    (ho : DiscreteSeries.IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, DiscreteSeries.HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : ι), |(u w i : ℝ)| ≤ A)
    (hA : 2 ≤ A) (hAA' : 1 ≤ A * A')
    (hp : star (p : E) = -(p : E))
    (hp_im : ∀ w : InfinitePlace E, (Φ.embedding w (p : E)).im ∈ Set.Ioc 0 A')
    (hC : ∀ x, ‖F x‖ ≤ C)
    (h_rat : ∀ γ ∈ V.rationalPoints, ∀ x, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalUnitaryLevel E ι (Ideal.span {p}), ∀ x,
      F (x * adelicUnitaryGroup.ofFinite E s k) = F x)
    (h_hol : DiscreteSeries.IsHolOfWeight s o u
      (fun h ↦ F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h))))
    (hmin : (MulOpposite.op g • V).firstMinimum < (√(A * A'))⁻¹) :
    ‖F g‖ ≤ C * Real.exp (2 - 2 * Real.pi) := by
  let W := MulOpposite.op g • V
  obtain ⟨y, hy_lat, hy_ne, hy_iso, hy_len⟩ :=
    W.exists_isotropic_vectorLength_eq_firstMinimum
      (hmin.trans_le (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hAA')))
  have hY_iso (w : InfinitePlace E) :
      star (W.cmArchCoordsAt Φ w y) ⬝ᵥ Fock.signMatrix s *ᵥ W.cmArchCoordsAt Φ w y = 0 := by
    rw [W.star_dotProduct_signMatrix_mulVec_cmArchCoordsAt Φ w y, hy_iso, map_zero]
  have hη_nonneg (w : InfinitePlace E) :
      0 ≤ (Φ.embedding w (p : E)).im * ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2 :=
    mul_nonneg (hp_im w).1.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hη_sum := W.sum_im_mul_norm_cmArchCoordsAt_sq_le Φ (by linarith) hAA' hp_im (hy_len ▸ hmin)
  have hη_le (w : InfinitePlace E) :=
    (Finset.single_le_sum (fun v _ ↦ hη_nonneg v) (Finset.mem_univ w)).trans <|
      hη_sum.trans (inv_anti₀ (by positivity) hA)
  have hη_pos : ∃ w : InfinitePlace E,
      0 < (Φ.embedding w (p : E)).im * ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2 := by
    by_contra! hall
    have hzero : ∀ w, ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2 ≤ 0 := fun w ↦
      nonpos_of_mul_nonpos_right (hall w) (hp_im w).1
    have hpos : 0 < ∑ w : InfinitePlace E, ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2 := by
      rw [W.sum_norm_cmArchCoordsAt_sq Φ y]
      exact sq_pos_of_pos (W.vectorLength_pos hy_ne)
    linarith [Finset.sum_nonpos fun w (_ : w ∈ Finset.univ) ↦ hzero w]
  have hbound := DiscreteSeries.norm_one_le_of_transvection_invariant ho h_gap h_wt h_hol
    (fun h ↦ hC _) hY_iso hη_nonneg hη_le hη_pos
    (fun w ↦ W.fockUnitaryAt_infiniteRationalEmbedding_unitaryTransvection Φ w hp hy_iso)
    (V.transvection_fixes_archTranslate Φ hp hy_lat hy_iso h_rat h_level)
  simp only [map_one, mul_one] at hbound
  have hexp : 2 * A * (∑ w : InfinitePlace E,
      (Φ.embedding w (p : E)).im * ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2) - 2 * Real.pi ≤
      2 - 2 * Real.pi := by
    have hmul : 2 * A * (∑ w : InfinitePlace E,
        (Φ.embedding w (p : E)).im * ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2) ≤ 2 :=
      calc 2 * A * (∑ w : InfinitePlace E,
              (Φ.embedding w (p : E)).im * ∑ i : ι, ‖W.cmArchCoordsAt Φ w y i‖ ^ 2)
          ≤ 2 * A * A⁻¹ := mul_le_mul_of_nonneg_left hη_sum (by linarith)
        _ = 2 := by field_simp
    linarith
  exact hbound.trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) ((norm_nonneg (F g)).trans (hC g))

/-- **Peaks of a holomorphic form lie away from the cusps** (Poor–Yuen, Theorem 1.3): at every
peak `g` of a bounded, `Γ_V`-left-invariant, `K(p)`-right-invariant function `F : G(s) → ℂ`
whose archimedean translate at `g` is holomorphic of weight `u` (gap `1`, `|u_{w,i}| ≤ A`,
`2 ≤ A`, `1 ≤ A A'`) for a purely imaginary `p ∈ 𝓞_E` with `0 < Im Φ_w(p) ≤ A'`, the first
minimum of `V · g` is at least `(A A')⁻¹/²`. -/
theorem le_firstMinimum_of_isPeak (Φ : CMType E) {o : ι → ℤ}
    {u : InfinitePlace E → ι → ℤ} {F : adelicUnitaryGroup E s → ℂ} {g : adelicUnitaryGroup E s}
    (hg : IsPeak F g) {A A' : ℝ} {p : 𝓞 E}
    (ho : DiscreteSeries.IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, DiscreteSeries.HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : ι), |(u w i : ℝ)| ≤ A)
    (hA : 2 ≤ A) (hAA' : 1 ≤ A * A')
    (hp : star (p : E) = -(p : E))
    (hp_im : ∀ w : InfinitePlace E, (Φ.embedding w (p : E)).im ∈ Set.Ioc 0 A')
    (h_rat : ∀ γ ∈ V.rationalPoints, ∀ x, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalUnitaryLevel E ι (Ideal.span {p}), ∀ x,
      F (x * adelicUnitaryGroup.ofFinite E s k) = F x)
    (h_hol : DiscreteSeries.IsHolOfWeight s o u
      (fun h ↦ F (g * adelicUnitaryGroup.ofInfinite E s ((fockUnitaryEquiv Φ s).symm h)))) :
    (√(A * A'))⁻¹ ≤ (MulOpposite.op g • V).firstMinimum := by
  by_contra! hmin
  let C : ℝ := ⨆ x, ‖F x‖
  have hC : ∀ x, ‖F x‖ ≤ C := le_ciSup hg.bddAbove
  have hC_pos : 0 < C := (norm_pos_iff.mpr hg.ne_zero).trans_le (hC g)
  have hbound := V.norm_le_mul_exp_of_firstMinimum_lt Φ ho h_gap h_wt hA hAA' hp hp_im hC
    h_rat h_level h_hol hmin
  have hexp_lt : Real.exp (2 - 2 * Real.pi) < 2⁻¹ := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h4 : (2 : ℝ) < Real.exp (2 * Real.pi - 2) := by
      have := Real.add_one_le_exp (2 * Real.pi - 2)
      linarith
    rw [show 2 - 2 * Real.pi = -(2 * Real.pi - 2) by ring, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h4
  have hlt : C * Real.exp (2 - 2 * Real.pi) < C / 2 := by
    rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hexp_lt hC_pos
  linarith [hg.half_lt]

end FramedHermitianSpace

end TauCeti
