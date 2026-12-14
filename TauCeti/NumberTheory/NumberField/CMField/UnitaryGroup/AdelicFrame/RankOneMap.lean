/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

/-!
# Rank-one maps between two hermitian spaces with an adelic frame

Let `E` be a CM field, `S = (J_S, x_S)` a hermitian space with an adelic frame of signs `s` on
`n` and `T = (J_T, x_T)` one of signs `s′` on `n′`. For `u ∈ E^{n′}` and `v ∈ E^n` the
**rank-one map** `x ↦ u ⟨v, x⟩_S` is the vector `u (v* J_S)` of the space of maps `Hom(S, T)`
(`TauCeti.FramedHermitianSpace.hom`), with entries `u_i (v* J_S)_j`.

Its coordinates in the frame of `Hom(S, T)` are the products of the coordinates of `u` and of the
conjugates of those of `v`: `(x_∞⁻¹ u)_i · conj((x_∞⁻¹ v)_j) · s_j` at the infinite places and
`(x_f⁻¹ u)_i · conj((x_f⁻¹ v)_j)` at the finite places. So rank-one maps of lattice vectors lie in
the lattice of `Hom(S, T)`, their length is at most the product of the lengths, and the form of
`Hom(S, T)` on rank-one maps is `h_T(u, u′) · h_S(v′, v)`.

## Main definitions

* `TauCeti.FramedHermitianSpace.rankOneMap`: the rank-one map `x ↦ u ⟨v, x⟩_S`.

## Main results

* `TauCeti.FramedHermitianSpace.rationalVectors_hom_rankOneMap_fst`,
  `TauCeti.FramedHermitianSpace.rationalVectors_hom_rankOneMap_snd`: the frame coordinates of a
  rank-one map.
* `TauCeti.FramedHermitianSpace.rankOneMap_mem_lattice`: rank-one maps of lattice vectors lie in
  the lattice of `Hom(S, T)`.
* `TauCeti.FramedHermitianSpace.vectorLength_hom_rankOneMap_le`: the length of `u ⟨v, ·⟩` is at
  most the product of the lengths of `u` and `v`.
* `TauCeti.FramedHermitianSpace.gramForm_hom_rankOneMap`: the form of `Hom(S, T)` on rank-one maps
  is `h_T(u, u′) · h_S(v′, v)`.

## Attribution

Adapted from `New.Space.rankOneMaps`, `New.coordMatrix_rankOneMaps`,
`New.col_rankOneMaps_mem_latticeBall` and `New.isotropic_span_rankOneMaps` in
`src/Lib/Weil/DualPair/KernelDecay.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the rank-one maps are the columns of a
Kronecker product of matrices; here they are the outer products `u (v* J_S)` of single columns.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped Kronecker NumberField.AdeleRing ComplexConjugate

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (S : FramedHermitianSpace E s)

/-- The **rank-one map** `x ↦ u ⟨v, x⟩_S` from `S` to `E^{n′}`, as a vector of the space of maps
`Hom(S, T)` on `n′ × n`: the outer product `u (v* J_S)` (`Matrix.vecMulVec`), with entries
`u_i (v* J_S)_j`. -/
def rankOneMap (u : n' → E) (v : n → E) : n' × n → E :=
  Function.uncurry (vecMulVec u (star v ᵥ* S.gram))

/-- The entry `(i, j)` of `u ⟨v, ·⟩_S` is `u_i (v* J_S)_j`. -/
theorem rankOneMap_apply (u : n' → E) (v : n → E) (p : n' × n) :
    S.rankOneMap u v p = u p.1 * (star v ᵥ* S.gram) p.2 := by
  simp only [rankOneMap, Function.uncurry, vecMulVec_apply]

/-- The rank-one map is additive in its target vector. -/
theorem rankOneMap_add_left (u u' : n' → E) (v : n → E) :
    S.rankOneMap (u + u') v = S.rankOneMap u v + S.rankOneMap u' v := by
  funext p
  simp [rankOneMap_apply, add_mul]

/-- The rank-one map is homogeneous in its target vector. -/
theorem rankOneMap_smul_left (a : E) (u : n' → E) (v : n → E) :
    S.rankOneMap (a • u) v = a • S.rankOneMap u v := by
  funext p
  simp [rankOneMap_apply, mul_assoc]

/-- The rank-one map is linear in its target vector: the sum of the `u_j ⟨v, ·⟩_S` is
`(∑ u_j) ⟨v, ·⟩_S`. -/
theorem sum_rankOneMap_left {ι : Type*} (t : Finset ι) (u : ι → n' → E) (v : n → E) :
    ∑ j ∈ t, S.rankOneMap (u j) v = S.rankOneMap (∑ j ∈ t, u j) v := by
  funext p
  simp [rankOneMap_apply, Finset.sum_mul]

variable [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')

/-- **Infinite frame coordinates of a rank-one map.** The rational vector of `u ⟨v, ·⟩_S` in
`Hom(S, T)` has the coordinates `(x_∞⁻¹ u)_i · conj((x_∞⁻¹ v)_j) · s_j` at the infinite places. -/
theorem rationalVectors_hom_rankOneMap_fst (u : n' → E) (v : n → E) :
    ((S.hom T).rationalVectors (S.rankOneMap u v)).1 =
      fun p ↦ (T.rationalVectors u).1 p.1 *
        (star ((S.rationalVectors v).1 p.2) * ((s p.2 : ℤ) : InfiniteAdeleRing E)) := by
  -- The vector `u (v* J)` is a product vector, on which `x_T⁻¹ ⊗ x_Sᵀ` acts factorwise, and
  -- `x_Sᵀ (v* J)ᵀ` is the conjugate of `x_S⁻¹ v` times the signs, by the frame equation.
  have h_vec : algebraMap E (InfiniteAdeleRing E) ∘ S.rankOneMap u v = fun p ↦
      (algebraMap E (InfiniteAdeleRing E) ∘ u) p.1 *
        (star (algebraMap E (InfiniteAdeleRing E) ∘ v) ᵥ*
          S.gram.map (algebraMap E (InfiniteAdeleRing E))) p.2 := by
    funext p
    simp [rankOneMap_apply, vecMul, dotProduct]
  rw [rationalVectors_apply, rationalVectors_apply, rationalVectors_apply, coe_inv_frame_fst_hom,
    h_vec, kronecker_mulVec_mul, mulVec_transpose, vecMul_vecMul,
    ← S.star_inv_frame_fst_mul_diagonal, ← vecMul_vecMul, star_eq_conjTranspose, ← star_mulVec]
  funext p
  simp only [vecMul_diagonal, Pi.star_apply]

/-- **Finite frame coordinates of a rank-one map.** The rational vector of `u ⟨v, ·⟩_S` in
`Hom(S, T)` has the coordinates `(x_f⁻¹ u)_i · conj((x_f⁻¹ v)_j)` at the finite places. -/
theorem rationalVectors_hom_rankOneMap_snd (u : n' → E) (v : n → E) :
    ((S.hom T).rationalVectors (S.rankOneMap u v)).2 =
      fun p ↦ (T.rationalVectors u).2 p.1 * star ((S.rationalVectors v).2 p.2) := by
  -- As for the infinite coordinates, with the frame equation `x_f* J x_f = 1`.
  have h_vec : algebraMap E 𝔸ᶠ[E] ∘ S.rankOneMap u v = fun p ↦
      (algebraMap E 𝔸ᶠ[E] ∘ u) p.1 *
        (star (algebraMap E 𝔸ᶠ[E] ∘ v) ᵥ* S.gram.map (algebraMap E 𝔸ᶠ[E])) p.2 := by
    funext p
    simp [rankOneMap_apply, vecMul, dotProduct]
  rw [rationalVectors_apply, rationalVectors_apply, rationalVectors_apply, coe_inv_frame_snd_hom,
    h_vec, kronecker_mulVec_mul, mulVec_transpose, vecMul_vecMul, ← S.star_inv_frame_snd,
    star_eq_conjTranspose, ← star_mulVec]
  funext p
  simp only [Pi.star_apply]

/-- **Rank-one maps of lattice vectors are lattice vectors**: if `u ∈ Λ_T` and `v ∈ Λ_S`, then
`u ⟨v, ·⟩_S ∈ Λ_{Hom(S, T)}`. -/
theorem rankOneMap_mem_lattice {u : n' → E} {v : n → E} (hu : u ∈ T.lattice)
    (hv : v ∈ S.lattice) : S.rankOneMap u v ∈ (S.hom T).lattice := by
  rw [mem_lattice_iff] at hu hv ⊢
  intro p
  have h := S.rationalVectors_hom_rankOneMap_snd T u v
  simp only [rationalVectors_apply] at h
  rw [congrFun h p]
  exact mul_mem (hu p.1) (star_mem_integralAdeles_iff.2 (hv p.2))

/-- The archimedean coordinates of `u ⟨v, ·⟩_S` are the products of those of `u` with the
conjugates of those of `v`, up to the sign `s_j`. -/
theorem archCoords_hom_rankOneMap (u : n' → E) (v : n → E) (p : n' × n) (w : InfinitePlace E) :
    (S.hom T).archCoords (S.rankOneMap u v) (p, w) =
      T.archCoords u (p.1, w) * (conj (S.archCoords v (p.2, w)) * ((s p.2 : ℤ) : ℂ)) := by
  have h := S.rationalVectors_hom_rankOneMap_fst T u v
  simp only [rationalVectors_apply] at h
  rw [archCoords_apply, archCoords_apply, archCoords_apply, congrFun h p, Pi.mul_apply,
    Pi.mul_apply, map_mul, map_mul, InfiniteAdeleRing.extensionEmbedding_star_apply,
    Pi.intCast_apply, map_intCast]

/-- **Length of a rank-one map**: the length of `u ⟨v, ·⟩_S` in `Hom(S, T)` is at most the product
of the lengths of `u` in `T` and of `v` in `S`. -/
theorem vectorLength_hom_rankOneMap_le (u : n' → E) (v : n → E) :
    (S.hom T).vectorLength (S.rankOneMap u v) ≤ T.vectorLength u * S.vectorLength v := by
  -- At each place the squared length is the product of those of `u` and `v`; the sum over places
  -- of these products is at most the product of the sums.
  refine le_of_sq_le_sq ?_ (mul_nonneg (T.vectorLength_nonneg u) (S.vectorLength_nonneg v))
  have h_place (w : InfinitePlace E) :
      ∑ j : n, ‖S.archCoords v (j, w)‖ ^ 2 ≤ S.vectorLength v ^ 2 := by
    rw [vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    exact Finset.single_le_sum (f := fun w' ↦ ∑ j : n, ‖S.archCoords v (j, w')‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ w)
  calc (S.hom T).vectorLength (S.rankOneMap u v) ^ 2
    _ = ∑ w : InfinitePlace E, ∑ i : n', ‖T.archCoords u (i, w)‖ ^ 2 *
          ∑ j : n, ‖S.archCoords v (j, w)‖ ^ 2 := by
      rw [vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h_sign : ‖((s j : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (s j) with h | h <;> simp [h]
      rw [archCoords_hom_rankOneMap, norm_mul, norm_mul, RCLike.norm_conj, h_sign, mul_one,
        mul_pow]
    _ ≤ ∑ w : InfinitePlace E, ∑ i : n', ‖T.archCoords u (i, w)‖ ^ 2 * S.vectorLength v ^ 2 := by
      gcongr with w _ i _
      exact h_place w
    _ = (T.vectorLength u * S.vectorLength v) ^ 2 := by
      rw [mul_pow, vectorLength_def T, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
        Finset.sum_mul]
      simp only [Finset.sum_mul]

/-- **The form on rank-one maps**:
`h_{Hom(S, T)}(u ⟨v, ·⟩, u′ ⟨v′, ·⟩) = h_T(u, u′) · h_S(v′, v)`. -/
theorem gramForm_hom_rankOneMap (u u' : n' → E) (v v' : n → E) :
    (S.hom T).gramForm (S.rankOneMap u v) (S.rankOneMap u' v') =
      T.gramForm u u' * S.gramForm v' v := by
  -- `conj (v* J) J⁻ᵀ (v′* J)ᵀ = v′* J J⁻¹ J* v = v′* J v`, as `J` is hermitian.
  have hJ : S.gram * S.gram⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 S.isUnit_gram)
  have h_right : star (star v ᵥ* S.gram) ⬝ᵥ (S.gram⁻¹ᵀ *ᵥ (star v' ᵥ* S.gram)) =
      star v' ⬝ᵥ (S.gram *ᵥ v) := by
    rw [mulVec_transpose, vecMul_vecMul, hJ, vecMul_one, star_vecMul, star_star,
      S.isHermitian_gram.eq, dotProduct_comm]
  simp only [gramForm_apply, gram_hom]
  rw [show S.rankOneMap u' v' = fun p ↦ u' p.1 * (star v' ᵥ* S.gram) p.2 from
    funext (S.rankOneMap_apply u' v'), kronecker_mulVec_mul, ← h_right]
  simp only [dotProduct, Fintype.sum_prod_type, rankOneMap_apply, Pi.star_apply, star_mul',
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end TauCeti.FramedHermitianSpace
