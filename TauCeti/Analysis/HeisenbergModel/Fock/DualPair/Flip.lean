/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.CompactAction
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import TauCeti.Analysis.HeisenbergModel.Transport
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Flipping the two members of a unitary pair in the Fock model

For a family of complex matrices indexed by `T`, the adjoint for signs `s` on the rows and
`t` on the columns gives a change of coordinates from the pair with signs `(-t, s)` to the
one with signs `(s, t)`. The minus sign compensates for conjugation in the Heisenberg datum.
In holomorphic coordinates the conjugation disappears, leaving the signed transpose.

## Main results

* `TauCeti.Fock.pairFlip` is the linear isometric equivalence of the two Fock spaces
  induced by the adjoint.
* `TauCeti.Fock.pairFlip_polyVector` identifies its action on polynomial vectors with the
  substitution `X_(τ,i,j) ↦ s_i t_j X_(τ,j,i)`.
* `TauCeti.Fock.norm_pairFlipCoords`: the adjoint keeps the sup norm.
* `TauCeti.Fock.pairFlip_mem_homogeneousPolyVectors_iff` shows that the flip identifies
  the homogeneous subspaces of every degree.

## Attribution

Adapted from the real part of `New.flipCoords`, `New.flipPoly` and
`New.realMap_flipCoords_polyVector` in `grh/src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC). Here `T` is an arbitrary finite type.
The source writes the substitution in terms of the new signs `t' = -t`, so its multiplier
`-s_i t'_j` is our `s_i t_j`.
-/

public noncomputable section

open MvPolynomial
open scoped ComplexConjugate

namespace TauCeti.Fock

variable {R S : Type*} (s : R → ℤˣ) (t : S → ℤˣ) {T : Type*}

variable (T) in
/-- The adjoint of a family of matrices for the forms of signs `s` and `t`. -/
def pairFlipCoords : (T × S × R → ℂ) ≃ₜ+ (T × R × S → ℂ) where
  toFun x p := ((pairSigns s t p.2 : ℤ) : ℂ) * conj (x (p.1, p.2.swap))
  invFun x p := ((pairSigns s t p.2.swap : ℤ) : ℂ) * conj (x (p.1, p.2.swap))
  left_inv x := by funext p; simp [← mul_assoc]
  right_inv x := by funext p; simp [← mul_assoc]
  map_add' x y := by
    funext p
    simp only [Pi.add_apply, map_add, mul_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem pairFlipCoords_apply (x : T × S × R → ℂ) (p : T × R × S) :
    pairFlipCoords s t T x p = ((pairSigns s t p.2 : ℤ) : ℂ) * conj (x (p.1, p.2.swap)) :=
  (rfl)

variable (T) in
@[simp]
theorem pairFlipCoords_symm : (pairFlipCoords s t T).symm = pairFlipCoords t s T := by
  apply DFunLike.ext
  intro x
  rw [ContinuousAddEquiv.symm_apply_eq]
  funext p
  simp [← mul_assoc]

/-- The adjoint in holomorphic coordinates is the signed transpose. -/
theorem holomorphicCoord_pairFlipCoords (x : T × S × R → ℂ) (p : T × R × S) :
    holomorphicCoord (blockSign T (pairSigns s t)) (pairFlipCoords s t T x) p =
      ((pairSigns s t p.2 : ℤ) : ℂ) *
        holomorphicCoord (blockSign T (pairSigns (-t) s)) x (p.1, p.2.swap) := by
  simp only [holomorphicCoord_apply, blockSign, pairFlipCoords_apply, pairSigns_neg_swap]
  rcases Int.units_eq_one_or (pairSigns s t p.2) with he | he <;> simp [he]

variable (T) (A : Type*) [CommRing A] in
/-- The algebra equivalence sending `X_(τ,i,j)` to `s_i t_j X_(τ,j,i)`. -/
def pairFlipPoly : MvPolynomial (T × R × S) A ≃ₐ[A] MvPolynomial (T × S × R) A :=
  (rescaleEquiv fun p : T × R × S ↦ Units.map (Int.castRingHom A).toMonoidHom
    (pairSigns s t p.2)).trans (renameEquiv A (.prodCongr (.refl T) (.prodComm R S)))

variable {A : Type*} [CommRing A]

@[simp]
theorem pairFlipPoly_X (p : T × R × S) :
    pairFlipPoly s t T A (X p) = C ((pairSigns s t p.2 : ℤ) : A) * X (p.1, p.2.swap) := by
  simp [pairFlipPoly, Prod.map]

variable (T A) in
/-- Interchanging the two sign vectors gives the inverse substitution. -/
@[simp]
theorem pairFlipPoly_symm : (pairFlipPoly s t T A).symm = pairFlipPoly t s T A := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine algHom_ext fun ⟨τ, i, j⟩ ↦ ?_
  apply (pairFlipPoly s t T A).symm_apply_eq.mpr
  rcases Int.units_eq_one_or (s j) with hs | hs <;>
    rcases Int.units_eq_one_or (t i) with ht | ht <;> simp [hs, ht]

/-- Evaluation after flipping is evaluation at the signed transpose. -/
theorem aeval_pairFlipPoly {B : Type*} [CommSemiring B] [Algebra A B] (x : T × S × R → B)
    (P : MvPolynomial (T × R × S) A) :
    aeval x (pairFlipPoly s t T A P) =
      aeval (fun p : T × R × S ↦ ((pairSigns s t p.2 : ℤ) : A) • x (p.1, p.2.swap)) P := by
  simp [pairFlipPoly, aeval_rename, aeval_rescale, Prod.map]

/-- A signed transpose preserves homogeneity of degree `d`. -/
theorem isHomogeneous_pairFlipPoly {P : MvPolynomial (T × R × S) A} {d : ℕ}
    (hP : P.IsHomogeneous d) : (pairFlipPoly s t T A P).IsHomogeneous d := by
  simp only [pairFlipPoly, AlgEquiv.trans_apply, renameEquiv_apply, rescaleEquiv_apply]
  exact IsHomogeneous.rename_isHomogeneous (IsWeightedHomogeneous.rescale hP _)

variable [Fintype T] [Fintype R] [Fintype S]

/-- The adjoint preserves the Gaussian vacuum. -/
@[simp]
theorem gaussian_pairFlipCoords (x : T × S × R → ℂ) :
    gaussian _ (pairFlipCoords s t T x) = gaussian _ x := by
  simp only [gaussian_apply, pairFlipCoords_apply, norm_mul, norm_sign, one_mul, Complex.norm_conj]
  refine congrArg (fun z : ℂ ↦ Complex.exp (-z / 2)) ?_
  refine Fintype.sum_equiv (Equiv.prodCongr (.refl T) (.prodComm R S)) _ _ fun p ↦ ?_
  simp [Prod.map]

/-- The adjoint keeps the sup norm. -/
@[simp]
theorem norm_pairFlipCoords (x : T × S × R → ℂ) : ‖pairFlipCoords s t T x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p ↦ ?_)
  · rw [pairFlipCoords_apply, norm_mul, norm_sign, one_mul, Complex.norm_conj]
    exact norm_le_pi_norm x _
  · have h := norm_le_pi_norm (pairFlipCoords s t T x) (p.1, p.2.swap)
    rwa [pairFlipCoords_apply, norm_mul, norm_sign, one_mul, Complex.norm_conj, Prod.swap_swap]
      at h

variable [DecidableEq T] [DecidableEq R] [DecidableEq S]

/-- Conjugation exchanges the two terms in the exponent of the Heisenberg datum.
Reversing the column signs cancels the resulting minus sign. -/
@[simp]
theorem heisenbergDatum_pairFlipCoords (x y : T × S × R → ℂ) :
    heisenbergDatum (blockSign T (pairSigns s t)) (pairFlipCoords s t T x)
      (pairFlipCoords s t T y) = heisenbergDatum (blockSign T (pairSigns (-t) s)) x y := by
  simp only [heisenbergDatum_apply, star_dotProduct_signMatrix_mulVec, ← Finset.sum_sub_distrib]
  refine congrArg (fun z : ℂ ↦ Complex.exp (z / 2)) ?_
  refine Fintype.sum_equiv (Equiv.prodCongr (.refl T) (.prodComm R S)) _ _ fun p ↦ ?_
  rcases Int.units_eq_one_or (pairSigns s t p.2) with he | he <;>
    simp [blockSign, Prod.map, -pairSigns_swap, pairSigns_neg_swap, he] <;> ring

variable (T) in
/-- The Fock isometry from `(s, t)` to `(-t, s)`, given by pullback along the adjoint. -/
def pairFlip : FockSpace (blockSign T (pairSigns s t)) ≃ₗᵢ[ℂ]
    FockSpace (blockSign T (pairSigns (-t) s)) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (ReproducingModel.transport (measure (T × R × S)) (measure (T × S × R))
        (σ := RingHom.id ℂ) (φ := pairFlipCoords s t T)
        (heisenbergDatum_pairFlipCoords s t) (gaussian_pairFlipCoords s t)).toLinearMap
      norm_map' := ReproducingModel.norm_transport _ _ }
    (ReproducingModel.transport_surjective _ _)

@[simp]
theorem pairFlip_apply (v : FockSpace (blockSign T (pairSigns s t))) (x : T × S × R → ℂ) :
    pairFlip s t T v x = v (pairFlipCoords s t T x) :=
  ReproducingModel.transport_apply _ _ v x

@[simp]
theorem pairFlip_symm_apply (v : FockSpace (blockSign T (pairSigns (-t) s)))
    (x : T × R × S → ℂ) :
    (pairFlip s t T).symm v x = v (pairFlipCoords t s T x) := by
  rw [← pairFlipCoords_symm]
  simpa only [pairFlip_apply, ContinuousAddEquiv.apply_symm_apply] using
    congrArg (fun w ↦ w ((pairFlipCoords s t T).symm x)) ((pairFlip s t T).apply_symm_apply v)

/-- The flip fixes the Gaussian vacuum. -/
@[simp]
theorem pairFlip_vacuum :
    pairFlip s t T ReproducingModel.vacuum = ReproducingModel.vacuum :=
  ReproducingModel.transport_vacuum _ _

/-- The flip preserves the reproducing model pairing. -/
@[simp]
theorem innerSL_pairFlip (v w : FockSpace (blockSign T (pairSigns s t))) :
    ReproducingModel.innerSL (pairFlip s t T v) (pairFlip s t T w) =
      ReproducingModel.innerSL v w :=
  ReproducingModel.innerSL_transport _ _ v w

/-- The flip intertwines Heisenberg translations under the adjoint. -/
@[simp]
theorem pairFlip_heisenbergRep (x : T × S × R → ℂ)
    (v : FockSpace (blockSign T (pairSigns s t))) :
    pairFlip s t T (ReproducingModel.heisenbergRep (pairFlipCoords s t T x) v) =
      ReproducingModel.heisenbergRep x (pairFlip s t T v) :=
  ReproducingModel.transport_heisenbergRep _ _ x v

/-- The polynomial factor transforms by signed transposition of its variables. -/
@[simp]
theorem pairFlip_polyVector (P : MvPolynomial (T × R × S) ℂ) :
    pairFlip s t T (polyVector (blockSign T (pairSigns s t)) P) =
      polyVector (blockSign T (pairSigns (-t) s)) (pairFlipPoly s t T ℂ P) := by
  refine ReproducingModel.ext fun x ↦ ?_
  rw [pairFlip_apply, polyVector_apply, polyVector_apply, gaussian_pairFlipCoords,
    ← aeval_eq_eval, ← aeval_eq_eval, aeval_pairFlipPoly]
  exact congrArg (fun y ↦ aeval y P * gaussian _ x)
    (funext (holomorphicCoord_pairFlipCoords s t x))

/-- On polynomial vectors the inverse flip uses the same two signs with roles exchanged. -/
@[simp]
theorem pairFlip_symm_polyVector (P : MvPolynomial (T × S × R) ℂ) :
    (pairFlip s t T).symm (polyVector (blockSign T (pairSigns (-t) s)) P) =
      polyVector (blockSign T (pairSigns s t)) (pairFlipPoly t s T ℂ P) := by
  rw [LinearIsometryEquiv.symm_apply_eq, pairFlip_polyVector, ← pairFlipPoly_symm s t,
    AlgEquiv.apply_symm_apply]

/-- Flipping a unitary pair identifies the homogeneous Fock subspaces in every degree. -/
@[simp]
theorem pairFlip_mem_homogeneousPolyVectors_iff (v : FockSpace (blockSign T (pairSigns s t)))
    (d : ℕ) :
    pairFlip s t T v ∈ homogeneousPolyVectors (blockSign T (pairSigns (-t) s)) d ↔
      v ∈ homogeneousPolyVectors (blockSign T (pairSigns s t)) d := by
  constructor
  · intro hv
    obtain ⟨P, hP, h⟩ := mem_homogeneousPolyVectors_iff.mp hv
    rw [← LinearIsometryEquiv.symm_apply_eq, pairFlip_symm_polyVector] at h
    rw [← h, polyVector_mem_homogeneousPolyVectors_iff]
    exact isHomogeneous_pairFlipPoly t s hP
  · intro hv
    obtain ⟨P, hP, rfl⟩ := mem_homogeneousPolyVectors_iff.mp hv
    rw [pairFlip_polyVector, polyVector_mem_homogeneousPolyVectors_iff]
    exact isHomogeneous_pairFlipPoly s t hP

end TauCeti.Fock
