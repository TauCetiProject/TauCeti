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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase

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
`Hom(S, T)` on rank-one maps is `h_T(u, u′) · h_S(v′, v)`; in particular rank-one maps built from
pairwise orthogonal vectors span an isotropic subspace.

## Main definitions

* `TauCeti.FramedHermitianSpace.rankOneMap`: the rank-one map `x ↦ u ⟨v, x⟩_S`.
* `TauCeti.FramedHermitianSpace.adelicMulConjTransposeGram`: the continuous additive map from the
  adelic `n × p` matrices `c` to the adelic vectors of `Hom(S, T)` extending `q ↦ ξ q* J_S`.

## Main results

* `TauCeti.FramedHermitianSpace.rankOneMap_smul`: moving `S` does not change its rank-one maps.
* `TauCeti.FramedHermitianSpace.sum_rankOneMap_col`: `∑_j z_j ⟨c_j, ·⟩_S = Z C* J_S` for the columns
  `z_j` of `Z` and `c_j` of `C`.
* `TauCeti.FramedHermitianSpace.span_rankOneMap_eq_of_span_eq_top`: for `u` spanning `E^{n′}` and a
  fixed family `c`, the maps `u_i ⟨c_j, ·⟩_S` span the same subspace as all the maps
  `x ⟨c_j, ·⟩_S`, `x ∈ E^{n′}`.
* `TauCeti.FramedHermitianSpace.rationalVectors_hom_rankOneMap_fst`,
  `TauCeti.FramedHermitianSpace.rationalVectors_hom_rankOneMap_snd`: the frame coordinates of a
  rank-one map.
* `TauCeti.FramedHermitianSpace.rationalVectors_hom_vec_mul_conjTranspose_mul_gram`: the frame
  coordinates of the vector `ξ q* J_S` of `Hom(S, T)`, for rational matrices `ξ` and `q`.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicMulConjTransposeGram_eq_one`: for
  isotropic `ξ`, the adelic Heisenberg datum is trivial on the image of `c ↦ ξ c* J_S`.
* `TauCeti.FramedHermitianSpace.rankOneMap_mem_lattice`: rank-one maps of lattice vectors lie in
  the lattice of `Hom(S, T)`.
* `TauCeti.FramedHermitianSpace.vectorLength_hom_rankOneMap_le`: the length of `u ⟨v, ·⟩` is at
  most the product of the lengths of `u` and `v`.
* `TauCeti.FramedHermitianSpace.gramForm_hom_rankOneMap`: the form of `Hom(S, T)` on rank-one maps
  is `h_T(u, u′) · h_S(v′, v)`.
* `TauCeti.FramedHermitianSpace.gramForm_hom_eq_zero_of_mem_span_rankOneMap`: rank-one maps
  `d_i ⟨c_j, ·⟩_S` span an isotropic subspace when the `d_i` or the `c_j` are pairwise orthogonal.

## Attribution

Adapted from `New.Space.rankOneMaps`, `New.coordMatrix_rankOneMaps`,
`New.col_rankOneMaps_mem_latticeBall` and `New.isotropic_span_rankOneMaps` in
`src/Lib/Weil/DualPair/KernelDecay.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the rank-one maps are the columns of a
Kronecker product of matrices; here they are the outer products `u (v* J_S)` of single columns.
The frame coordinates of `ξ q* J_S` are used for the translates along the unipotent radical in
`New.Exchange.hasSum_constTermAt` (`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of the same
repository and commit).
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
@[simp]
theorem rankOneMap_apply (u : n' → E) (v : n → E) (p : n' × n) :
    S.rankOneMap u v p = u p.1 * (star v ᵥ* S.gram) p.2 := by
  simp only [rankOneMap, Function.uncurry, vecMulVec_apply]

/-- The rank-one map `u ⟨v, ·⟩_S` is the product vector `(i, j) ↦ u_i (v* J_S)_j`. -/
theorem rankOneMap_eq (u : n' → E) (v : n → E) :
    S.rankOneMap u v = fun p ↦ u p.1 * (star v ᵥ* S.gram) p.2 :=
  funext (S.rankOneMap_apply u v)

/-- Over an `E`-algebra `R` with a compatible star, the image of `u ⟨v, ·⟩_S` in `R` is the product
vector `(i, j) ↦ u_i (v* J_S)_j` computed from the images of `u`, `v` and `J_S`. -/
theorem algebraMap_comp_rankOneMap {R : Type*} [CommSemiring R] [StarRing R] [Algebra E R]
    [StarModule E R] (u : n' → E) (v : n → E) :
    algebraMap E R ∘ S.rankOneMap u v = fun p ↦ (algebraMap E R ∘ u) p.1 *
      (star (algebraMap E R ∘ v) ᵥ* S.gram.map (algebraMap E R)) p.2 := by
  have h_star : star (algebraMap E R ∘ v) = algebraMap E R ∘ star v :=
    funext fun j ↦ (algebraMap_star_comm (v j)).symm
  rw [rankOneMap_eq, h_star]
  funext p
  simp only [Function.comp_apply, map_mul, RingHom.map_vecMul]

/-- The rank-one maps of a moved space `S · g` are those of `S`, which has the same Gram
matrix. -/
@[simp]
theorem rankOneMap_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (u : n' → E) (v : n → E) :
    (g • S).rankOneMap u v = S.rankOneMap u v := by
  simp only [rankOneMap_eq, gram_smul]

/-- The rank-one map is additive in its target vector. -/
theorem rankOneMap_add_left (u u' : n' → E) (v : n → E) :
    S.rankOneMap (u + u') v = S.rankOneMap u v + S.rankOneMap u' v := by
  funext p
  simp [add_mul]

/-- The rank-one map of the zero target vector is zero. -/
@[simp]
theorem rankOneMap_zero_left (v : n → E) : S.rankOneMap (0 : n' → E) v = 0 := by
  funext p
  simp

/-- The rank-one map is homogeneous in its target vector. -/
theorem rankOneMap_smul_left (a : E) (u : n' → E) (v : n → E) :
    S.rankOneMap (a • u) v = a • S.rankOneMap u v := by
  funext p
  simp [mul_assoc]

/-- The rank-one map is linear in its target vector: the sum of the `u_j ⟨v, ·⟩_S` is
`(∑ u_j) ⟨v, ·⟩_S`. -/
theorem sum_rankOneMap_left {ι : Type*} (t : Finset ι) (u : ι → n' → E) (v : n → E) :
    ∑ j ∈ t, S.rankOneMap (u j) v = S.rankOneMap (∑ j ∈ t, u j) v := by
  funext p
  simp [Finset.sum_mul]

/-- The rank-one map is additive in its source vector. -/
theorem rankOneMap_add_right (u : n' → E) (v v' : n → E) :
    S.rankOneMap u (v + v') = S.rankOneMap u v + S.rankOneMap u v' := by
  funext p
  simp [add_vecMul, mul_add]

/-- The rank-one map of the zero source vector is zero. -/
@[simp]
theorem rankOneMap_zero_right (u : n' → E) : S.rankOneMap u (0 : n → E) = 0 := by
  funext p
  simp

/-- The rank-one map is conjugate-homogeneous in its source vector:
`u ⟨a v, ·⟩_S = conj(a) u ⟨v, ·⟩_S`. -/
theorem rankOneMap_smul_right (a : E) (u : n' → E) (v : n → E) :
    S.rankOneMap u (a • v) = star a • S.rankOneMap u v := by
  funext p
  simp [star_smul, smul_vecMul, mul_left_comm]

/-- The rank-one map is additive in its source vector over finite sums: the sum of the
`u ⟨v_j, ·⟩_S` is `u ⟨∑ v_j, ·⟩_S`. -/
theorem sum_rankOneMap_right {ι : Type*} (t : Finset ι) (u : n' → E) (v : ι → n → E) :
    ∑ j ∈ t, S.rankOneMap u (v j) = S.rankOneMap u (∑ j ∈ t, v j) := by
  funext p
  simp [star_sum, sum_vecMul, Finset.mul_sum]

/-- The sum of the rank-one maps `z_j ⟨c_j, ·⟩_S` of the columns `c_j` of a matrix `C` is the map
`Z C* J_S`, with `Z` the matrix of columns `z_j`. -/
theorem sum_rankOneMap_col {q : Type*} [Fintype q] (z : q → n' → E) (C : Matrix n q E) :
    ∑ j, S.rankOneMap (z j) (C.col j) = vec ((of fun i j ↦ z j i) * (Cᴴ * S.gram))ᵀ := by
  funext x
  simp only [Finset.sum_apply, rankOneMap_apply, vec, transpose_apply, Matrix.mul_apply, of_apply,
    vecMul, dotProduct, conjTranspose_apply, col_apply, Pi.star_apply]

/-- **Rank-one maps of a spanning family.** If `u` spans `E^{n′}`, the rank-one maps
`u_i ⟨c_j, ·⟩_S` span the same subspace as all the rank-one maps `x ⟨c_j, ·⟩_S`, `x ∈ E^{n′}`. -/
theorem span_rankOneMap_eq_of_span_eq_top {ι q : Type*} {u : ι → n' → E}
    (hu : Submodule.span E (Set.range u) = ⊤) (c : q → n → E) :
    Submodule.span E (Set.range fun ij : ι × q ↦ S.rankOneMap (u ij.1) (c ij.2)) =
      Submodule.span E (Set.range fun xj : (n' → E) × q ↦ S.rankOneMap xj.1 (c xj.2)) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨ij, rfl⟩
    exact ⟨(u ij.1, ij.2), rfl⟩
  -- The `x` with `x ⟨c_j, ·⟩_S` in the span form a subspace, which contains the `u_i`.
  have key (x : n' → E) (j : q) : S.rankOneMap x (c j) ∈
      Submodule.span E (Set.range fun ij : ι × q ↦ S.rankOneMap (u ij.1) (c ij.2)) := by
    have hx : x ∈ Submodule.span E (Set.range u) := hu ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨(i, j), rfl⟩
    | zero =>
      rw [rankOneMap_zero_left]
      exact Submodule.zero_mem _
    | add y y' _ _ hy hy' =>
      rw [rankOneMap_add_left]
      exact Submodule.add_mem _ hy hy'
    | smul a y _ hy =>
      rw [rankOneMap_smul_left]
      exact Submodule.smul_mem _ a hy
  rintro _ ⟨⟨x, j⟩, rfl⟩
  exact key x j

variable [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')

omit [DecidableEq n'] in
/-- The matrix `A ⊗ Xᵀ` acts on the image of `u ⟨v, ·⟩_S` factorwise, and if `Y* D = J_S X` then
the second factor is `(Y v)* D`: `(A ⊗ Xᵀ)(u (v* J_S)) = (A u) ((Y v)* D)`. With `X = x_S` and
`Y = x_S⁻¹` this is the frame-coordinate computation for rank-one maps at the infinite places
(`D = diag(s)`) and at the finite places (`D = 1`). -/
private theorem kronecker_transpose_mulVec_algebraMap_comp_rankOneMap {R : Type*}
    [CommSemiring R] [StarRing R] [Algebra E R] [StarModule E R] (A : Matrix n' n' R)
    {X Y D : Matrix n n R} (h : star Y * D = S.gram.map (algebraMap E R) * X) (u : n' → E)
    (v : n → E) :
    (A ⊗ₖ Xᵀ) *ᵥ (algebraMap E R ∘ S.rankOneMap u v) =
      fun p ↦ (A *ᵥ (algebraMap E R ∘ u)) p.1 * (star (Y *ᵥ (algebraMap E R ∘ v)) ᵥ* D) p.2 := by
  -- `Xᵀ (v* J)ᵀ = (v* J X)ᵀ = (v* Y* D)ᵀ = ((Y v)* D)ᵀ`.
  rw [algebraMap_comp_rankOneMap, kronecker_mulVec_mul, mulVec_transpose, vecMul_vecMul, ← h,
    ← vecMul_vecMul, star_mulVec, star_eq_conjTranspose]

/-- **Infinite frame coordinates of a rank-one map.** The rational vector of `u ⟨v, ·⟩_S` in
`Hom(S, T)` has the coordinates `(x_∞⁻¹ u)_i · conj((x_∞⁻¹ v)_j) · s_j` at the infinite places. -/
theorem rationalVectors_hom_rankOneMap_fst (u : n' → E) (v : n → E) :
    ((S.hom T).rationalVectors (S.rankOneMap u v)).1 =
      fun p ↦ (T.rationalVectors u).1 p.1 *
        (star ((S.rationalVectors v).1 p.2) * ((s p.2 : ℤ) : InfiniteAdeleRing E)) := by
  -- The inverse frame of `Hom(S, T)` is `x_T⁻¹ ⊗ x_Sᵀ`, and `(x_S⁻¹)* diag(s) = J_S x_S`.
  simp only [rationalVectors_apply, coe_inv_frame_fst_hom,
    S.kronecker_transpose_mulVec_algebraMap_comp_rankOneMap _ S.star_inv_frame_fst_mul_diagonal,
    vecMul_diagonal, Pi.star_apply]

/-- **Finite frame coordinates of a rank-one map.** The rational vector of `u ⟨v, ·⟩_S` in
`Hom(S, T)` has the coordinates `(x_f⁻¹ u)_i · conj((x_f⁻¹ v)_j)` at the finite places. -/
theorem rationalVectors_hom_rankOneMap_snd (u : n' → E) (v : n → E) :
    ((S.hom T).rationalVectors (S.rankOneMap u v)).2 =
      fun p ↦ (T.rationalVectors u).2 p.1 * star ((S.rationalVectors v).2 p.2) := by
  -- As for the infinite coordinates, with `(x_f⁻¹)* = J_S x_f`.
  simp only [rationalVectors_apply, coe_inv_frame_snd_hom,
    S.kronecker_transpose_mulVec_algebraMap_comp_rankOneMap _
      ((Matrix.mul_one _).trans S.star_inv_frame_snd), vecMul_one, Pi.star_apply]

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
  have h_sign (j : n) : ‖((s j : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (s j) with h | h <;> simp [h]
  calc (S.hom T).vectorLength (S.rankOneMap u v) ^ 2
    _ = ∑ w : InfinitePlace E, ‖T.archCoordsAt w u‖ ^ 2 * ‖S.archCoordsAt w v‖ ^ 2 := by
      rw [vectorLength_sq_eq_sum_norm_archCoordsAt_sq]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [EuclideanSpace.norm_sq_eq, archCoordsAt_apply, Finset.sum_mul_sum,
        Fintype.sum_prod_type, archCoords_hom_rankOneMap, norm_mul, RCLike.norm_conj, h_sign,
        mul_one, mul_pow]
    _ ≤ ∑ w : InfinitePlace E, ‖T.archCoordsAt w u‖ ^ 2 * S.vectorLength v ^ 2 := by
      gcongr with w
      exact S.norm_archCoordsAt_le_vectorLength w v
    _ = (T.vectorLength u * S.vectorLength v) ^ 2 := by
      rw [mul_pow, T.vectorLength_sq_eq_sum_norm_archCoordsAt_sq, Finset.sum_mul]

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
  rw [S.rankOneMap_eq u' v', kronecker_mulVec_mul, ← h_right]
  simp only [dotProduct, Fintype.sum_prod_type, rankOneMap_apply, Pi.star_apply, star_mul',
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Isotropic spans of rank-one maps.** If the `d_i ∈ E^{n′}` are pairwise orthogonal for the
form of `T`, or the `c_j ∈ E^n` are pairwise orthogonal for the form of `S`, then the rank-one maps
`d_i ⟨c_j, ·⟩_S` span an isotropic subspace of `Hom(S, T)`: the form of `Hom(S, T)` vanishes on any
two vectors `γ`, `η` of the span. -/
theorem gramForm_hom_eq_zero_of_mem_span_rankOneMap {p q : Type*} {d : p → n' → E}
    {c : q → n → E}
    (h : (∀ i i', T.gramForm (d i) (d i') = 0) ∨ ∀ j j', S.gramForm (c j) (c j') = 0)
    {γ η : n' × n → E}
    (hγ : γ ∈ Submodule.span E (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2)))
    (hη : η ∈ Submodule.span E (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2))) :
    (S.hom T).gramForm γ η = 0 := by
  -- On two generators the form is `h_T(d_i, d_i′) h_S(c_j′, c_j) = 0`; the vectors `x` with
  -- `h(x, ·) = 0` on the generators, and then those with `h(γ, x) = 0`, form subspaces.
  have h_gen (ij ij' : p × q) : (S.hom T).gramForm (S.rankOneMap (d ij.1) (c ij.2))
      (S.rankOneMap (d ij'.1) (c ij'.2)) = 0 := by
    rw [gramForm_hom_rankOneMap]
    rcases h with hd | hc
    · rw [hd, zero_mul]
    · rw [hc, mul_zero]
  have h_left (ij' : p × q) :
      γ ∈ LinearMap.ker ((S.hom T).gramForm.flip (S.rankOneMap (d ij'.1) (c ij'.2))) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun ij ↦ ?_) hγ
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
    exact h_gen ij ij'
  refine LinearMap.mem_ker.1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun ij' ↦ ?_) hη)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← LinearMap.flip_apply]
  exact LinearMap.mem_ker.1 (h_left ij')

/-- **Frame coordinates of `ξ q* J_S`.** For rational matrices `ξ ∈ M_{n′ × p}(E)` and
`q ∈ M_{n × p}(E)`, the rational vector of `Hom(S, T)` given by the matrix `ξ q* J_S` has frame
coordinates `X Y* ε` at the infinite places and `X Y*` at the finite places, where `X = x_T⁻¹ ξ`,
`Y = x_S⁻¹ q` and `ε = diag(s)`; for `p = Unit` this is the rank-one map of the columns. -/
theorem rationalVectors_hom_vec_mul_conjTranspose_mul_gram {p : Type*} [Fintype p]
    (ξ : Matrix n' p E) (q : Matrix n p E) :
    (S.hom T).rationalVectors (vec (ξ * qᴴ * S.gram)ᵀ) = adelicUncurry E n' n
      ((((T.frame.1⁻¹ : GL n' (InfiniteAdeleRing E)) :
          Matrix n' n' (InfiniteAdeleRing E)) * ξ.map (algebraMap E (InfiniteAdeleRing E))) *
          ((((S.frame.1⁻¹ : GL n (InfiniteAdeleRing E)) :
              Matrix n n (InfiniteAdeleRing E)) * q.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
            diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))),
        (((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E])) *
          (((S.frame.2⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * q.map (algebraMap E 𝔸ᶠ[E]))ᴴ) := by
  -- Write the inverse frame of `Hom(S, T)` as `x⁻¹ (1 ⊗ 1ᵀ)` and apply
  -- `mulVec_inv_frame_hom_mul_kronecker` to the adelic image of `ξ q* J_S`.
  have hv := adelicUncurry_map (ξ * qᴴ * S.gram)
  have h1₁ : (((S.hom T).frame.1⁻¹ : GL (n' × n) (InfiniteAdeleRing E)) :
      Matrix (n' × n) (n' × n) (InfiniteAdeleRing E)) =
      (((S.hom T).frame.1⁻¹ : GL (n' × n) (InfiniteAdeleRing E)) :
        Matrix (n' × n) (n' × n) (InfiniteAdeleRing E)) *
        ((1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ (1 : Matrix n n (InfiniteAdeleRing E))ᵀ) := by
    rw [transpose_one, one_kronecker_one, Matrix.mul_one]
  have h1₂ : (((S.hom T).frame.2⁻¹ : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) =
      (((S.hom T).frame.2⁻¹ : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) *
        ((1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ (1 : Matrix n n 𝔸ᶠ[E])ᵀ) := by
    rw [transpose_one, one_kronecker_one, Matrix.mul_one]
  have hv₁ : algebraMap E (InfiniteAdeleRing E) ∘ vec (ξ * qᴴ * S.gram)ᵀ =
      (adelicUncurry E n' n ((ξ * qᴴ * S.gram).map (algebraMap E _),
        (ξ * qᴴ * S.gram).map (algebraMap E _))).1 := by rw [hv]
  have hv₂ : algebraMap E 𝔸ᶠ[E] ∘ vec (ξ * qᴴ * S.gram)ᵀ =
      (adelicUncurry E n' n ((ξ * qᴴ * S.gram).map (algebraMap E _),
        (ξ * qᴴ * S.gram).map (algebraMap E _))).2 := by rw [hv]
  rw [rationalVectors_apply, hv₁, hv₂, h1₁, h1₂, mulVec_inv_frame_hom_mul_kronecker]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [Matrix.map_mul, conjTranspose_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
    rw [← star_eq_conjTranspose, S.star_inv_frame_fst_mul_diagonal]
  · simp only [Matrix.map_mul, conjTranspose_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, conjTranspose_map _ fun x ↦ algebraMap_star_comm x]
    rw [← star_eq_conjTranspose, S.star_inv_frame_snd]

section MulConjTransposeGram

variable {p : Type*} [Fintype p]

/-- The **adelic vectors `ξ c* J_S`** of `Hom(S, T)`, for a rational `n′ × p` matrix `ξ`: the
continuous additive map sending an adelic `n × p` matrix `c` to the adelic vector of `Hom(S, T)`
with frame coordinates `X (x_S⁻¹ c)* ε` at the infinite places and `X (x_S⁻¹ c)*` at the finite
places, where `X = x_T⁻¹ ξ` and `ε = diag(s)`. At a rational `c = q` it is the rational vector
`ξ q* J_S` (`TauCeti.FramedHermitianSpace.adelicMulConjTransposeGram_map_algebraMap`). -/
def adelicMulConjTransposeGram (ξ : Matrix n' p E) :
    (Matrix n p (InfiniteAdeleRing E) × Matrix n p 𝔸ᶠ[E]) →ₜ+
      ((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) where
  toFun c := adelicUncurry E n' n
    ((((T.frame.1⁻¹ : GL n' (InfiniteAdeleRing E)) : Matrix n' n' (InfiniteAdeleRing E)) *
        ξ.map (algebraMap E (InfiniteAdeleRing E))) *
      ((((S.frame.1⁻¹ : GL n (InfiniteAdeleRing E)) : Matrix n n (InfiniteAdeleRing E)) * c.1)ᴴ *
        diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))),
      (((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E])) *
        (((S.frame.2⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * c.2)ᴴ)
  map_zero' := by simp [vec_zero]
  map_add' c d := by
    rw [← map_add]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
      Matrix.mul_add, conjTranspose_add, Matrix.add_mul]
  continuous_toFun := by
    simp only [adelicUncurry_apply]
    refine .prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;>
      simp only [vec, transpose_apply] <;>
      exact Continuous.matrix_elem (by fun_prop) _ _

/-- The frame coordinates of the adelic vector `ξ c* J_S`. -/
theorem adelicMulConjTransposeGram_apply (ξ : Matrix n' p E)
    (c : Matrix n p (InfiniteAdeleRing E) × Matrix n p 𝔸ᶠ[E]) :
    (S.adelicMulConjTransposeGram T ξ) c = adelicUncurry E n' n
      ((((T.frame.1⁻¹ : GL n' (InfiniteAdeleRing E)) : Matrix n' n' (InfiniteAdeleRing E)) *
          ξ.map (algebraMap E (InfiniteAdeleRing E))) *
        ((((S.frame.1⁻¹ : GL n (InfiniteAdeleRing E)) : Matrix n n (InfiniteAdeleRing E)) * c.1)ᴴ *
          diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))),
        (((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E])) *
          (((S.frame.2⁻¹ : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) * c.2)ᴴ) :=
  (rfl)

/-- At a rational matrix `q`, the adelic vector `ξ q* J_S` is the rational vector `ξ q* J_S` of
`Hom(S, T)`. -/
theorem adelicMulConjTransposeGram_map_algebraMap (ξ : Matrix n' p E) (q : Matrix n p E) :
    (S.adelicMulConjTransposeGram T ξ) (q.map (algebraMap E _), q.map (algebraMap E _)) =
      (S.hom T).rationalVectors (vec (ξ * qᴴ * S.gram)ᵀ) :=
  (S.rationalVectors_hom_vec_mul_conjTranspose_mul_gram T ξ q).symm

/-- **The adelic vectors `ξ c* J_S` of an isotropic `ξ` are isotropic.** For a rational `n′ × p`
matrix `ξ` with `ξ* J_T ξ = 0`, the adelic Heisenberg datum of the signs of `Hom(S, T)` is trivial
on any two adelic vectors `ξ c* J_S` and `ξ d* J_S`. -/
theorem adelicHeisenbergDatum_adelicMulConjTransposeGram_eq_one (t : E) (ht : t ∈ skewAdjoint E)
    {ξ : Matrix n' p E} (hξ : ξᴴ * T.gram * ξ = 0)
    (c d : Matrix n p (InfiniteAdeleRing E) × Matrix n p 𝔸ᶠ[E]) :
    adelicHeisenbergDatum (n' × n) t ht (pairSigns s' s) ((S.adelicMulConjTransposeGram T ξ) c)
      ((S.adelicMulConjTransposeGram T ξ) d) = 1 := by
  -- `ξ` is isotropic in the frame coordinates of `T`.
  obtain ⟨hG₁, hG₂⟩ := T.pairing_rationalFrameCoords_eq_zero hξ
  have hX₁ : (((T.frame.1⁻¹ : GL n' (InfiniteAdeleRing E)) : Matrix n' n' (InfiniteAdeleRing E)) *
      ξ.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
        diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) *
      (((T.frame.1⁻¹ : GL n' (InfiniteAdeleRing E)) : Matrix n' n' (InfiniteAdeleRing E)) *
        ξ.map (algebraMap E (InfiniteAdeleRing E))) = 0 := by
    simpa only [rationalFrameCoords_fst, coe_units_inv] using hG₁
  have hX₂ : (((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E]))ᴴ *
      (((T.frame.2⁻¹ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) * ξ.map (algebraMap E 𝔸ᶠ[E])) = 0 := by
    simpa only [rationalFrameCoords_snd, coe_units_inv] using hG₂
  rw [adelicMulConjTransposeGram_apply, adelicMulConjTransposeGram_apply]
  exact adelicHeisenbergDatum_adelicUncurry_mul_eq_one (X := (_, _)) t ht hX₁ hX₂ (_, _) (_, _)

end MulConjTransposeGram

end TauCeti.FramedHermitianSpace
