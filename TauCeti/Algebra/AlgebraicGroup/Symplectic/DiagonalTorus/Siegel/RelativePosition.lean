/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.Siegel.KostantSequence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Diagonal.Normalizer
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.LinearAlgebra.Basis.CoordinateSubspace
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-!
# Kostant's sequences as intersection dimensions

Let `e_0, …, e_{2m-1}` be a basis of a module `V`, numbered from `0` as in
`TauCeti.Symplectic.siegelWeylPerm` (the index `k` here is `k + 1` in the numbering of Boxer and
Pilloni). Let `L₀` be the span of the upper half `e_m, …, e_{2m-1}` and `E_i` the span of
`e_m, …, e_{m+i-1}`, so that `0 = E_0 ⊂ E_1 ⊂ ⋯ ⊂ E_m = L₀` (`Module.Basis.siegelFlag`).
In the convention of Boxer and Pilloni the Siegel parabolic `P` stabilizes `L₀`, the Borel
subgroup `B` stabilizes every `E_i`, and a Weyl element `w` has lifts `n` moving each line through
`e_k` to the line through `e_{w k}`. For `x = p n b` in the Bruhat cell `P n B` of `w`, the
subspace `L_x = x⁻¹ L₀` meets the flag in the dimensions given by Kostant's sequence
(`TauCeti.Symplectic.siegelKostantSequence`): `dim (L_x ∩ E_i) = a_i(w)`. These dimensions are
the same at every point of the cell, while `L_x` itself can vary along it: on the cell of the
identity `L_x = L₀` is constant, whereas in genus one `L_x` varies along the cell of the
nontrivial Weyl element.

The general statement is about linear automorphisms `p`, `n` and `b` of a module over a semiring
with the strong rank condition: `p` stabilizes `L₀`, `n` moves each `e_k` into the line of
`e_{w k}`, and `b` stabilizes `E_i`. For the symplectic group `TauCeti.GLSymplecticFin` over a
domain with a unit `c ≠ c⁻¹`, an element of the normalizer of the diagonal torus moves the lines of
the standard basis, taken in the self-dual order of `TauCeti.Symplectic.siegelBasis`, as its Weyl
element does. This can fail without such a unit: the diagonal torus of `Sp₂(𝔽₂)` is trivial.

## Main definitions

* `Module.Basis.siegelFlag`: the subspaces `E_i` of a basis, with `E_m = L₀`.
* `TauCeti.Symplectic.siegelBasis`: the standard basis of `k^{2m}` in the self-dual order.

## Main results

* `Module.Basis.mem_siegelFlag_iff` and `Module.Basis.finrank_siegelFlag`: `E_i` consists of the
  vectors whose coordinates vanish outside `m, …, m + i - 1`, and has dimension `min i m` if the
  semiring satisfies the strong rank condition.
* `TauCeti.Symplectic.finrank_comap_mul_mul_inf_siegelFlag`: `dim (x⁻¹ L₀ ∩ E_i) = a_i(w)` for
  `x = p n b`, over a semiring with the strong rank condition.
* `TauCeti.Symplectic.finrank_comap_mulVecLin_mul_mul_inf_siegelFlag`: the same for invertible
  matrices `p` and `b` and a symplectic matrix `n` normalizing the diagonal torus, over a domain
  with a unit `c ≠ c⁻¹`.
* `TauCeti.Symplectic.comap_mul_mul_siegelFlag_of_apply_mem_span_singleton_self`: on the cell of
  the identity, `L_x = L₀`.
* `TauCeti.Symplectic.comap_mul_mul_siegelFlag_inf_siegelFlag_one_eq_bot_of_ne_one` and
  `TauCeti.Symplectic.exists_comap_mul_siegelFlag_ne`: in genus one, `L_x` meets `E₁` only in `0`
  along the cell of the nontrivial Weyl element, although `L_x` varies along it if the base is a
  nontrivial ring.
* `TauCeti.Symplectic.comap_siegelFlag_two_inf_siegelFlag_of_siegelWeylPerm_eq_swap`: in genus two,
  the intersections at the representative with `(w⁻¹ 2, w⁻¹ 3) = (2, 0)`.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §3.1, p. 34.
-/

public section

open Module Submodule

/-! ### The Siegel flag of a basis -/

namespace Module.Basis

variable {m : ℕ} {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

section Flag

variable (e : Basis (Fin (m + m)) R V)

/-- **The Siegel flag** of a basis `e` numbered by `0, …, 2m - 1`: `E_i` is the span of
`e_m, …, e_{m+i-1}`. It is `0` for `i = 0`, and the span `L₀` of `e_m, …, e_{2m-1}` for
`i ≥ m`. -/
noncomputable def siegelFlag (i : ℕ) : Submodule R V :=
  span R (e '' {k | m ≤ (k : ℕ) ∧ (k : ℕ) < m + i})

/-- `E_i` is the span of the `e_k` with `m ≤ k < m + i`. -/
theorem siegelFlag_eq_span (i : ℕ) :
    e.siegelFlag i = span R (e '' {k | m ≤ (k : ℕ) ∧ (k : ℕ) < m + i}) :=
  (rfl)

/-- `E_i` is the span of the `e_{m+j}` with `j < i`. -/
theorem siegelFlag_eq_span_image_addNat (i : ℕ) :
    e.siegelFlag i = span R (e '' ((Fin.addNat · m) '' {j : Fin m | (j : ℕ) < i})) := by
  rw [siegelFlag_eq_span]
  congr 2
  ext k
  constructor
  · rintro ⟨hk, hki⟩
    exact ⟨⟨k - m, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega,
      Fin.ext (by rw [Fin.val_addNat, Fin.val_mk]; omega)⟩
  · rintro ⟨j, hj, rfl⟩
    simp only [Set.mem_ofPred_eq, Fin.val_addNat] at hj ⊢
    omega

/-- **Membership in `E_i`**: a vector lies in `E_i` if and only if its coordinates vanish outside
`m, …, m + i - 1`. -/
theorem mem_siegelFlag_iff {i : ℕ} {v : V} :
    v ∈ e.siegelFlag i ↔ ∀ k : Fin (m + m), ((k : ℕ) < m ∨ m + i ≤ k) → e.repr v k = 0 := by
  rw [siegelFlag_eq_span, e.mem_span_image_iff_repr_eq_zero]
  refine forall_congr' fun k ↦ ?_
  simp only [Set.mem_ofPred_eq, not_and_or, not_le, not_lt]

/-- The first subspace of the flag is `E_0 = 0`. -/
@[simp]
theorem siegelFlag_zero : e.siegelFlag 0 = ⊥ := by
  simp [siegelFlag_eq_span_image_addNat]

/-- The subspaces `E_i` increase with `i`. -/
theorem siegelFlag_mono : Monotone e.siegelFlag := fun i j hij ↦ by
  rw [siegelFlag_eq_span, siegelFlag_eq_span]
  exact span_mono (Set.image_mono fun k hk ↦ ⟨hk.1, hk.2.trans_le (Nat.add_le_add_left hij m)⟩)

/-- The flag stops at `L₀`: `E_i = E_m` for every `i ≥ m`. -/
theorem siegelFlag_of_le {i : ℕ} (h : m ≤ i) : e.siegelFlag i = e.siegelFlag m := by
  refine le_antisymm ?_ (e.siegelFlag_mono h)
  rw [siegelFlag_eq_span, siegelFlag_eq_span]
  exact span_mono (Set.image_mono fun k hk ↦ ⟨hk.1, k.isLt⟩)

/-- **The dimension of `E_i`** is `min i m`, over a semiring with the strong rank condition. -/
@[simp]
theorem finrank_siegelFlag [StrongRankCondition R] (i : ℕ) :
    finrank R (e.siegelFlag i) = min i m := by
  rw [siegelFlag_eq_span_image_addNat, e.linearIndependent.finrank_span_image,
    Set.ncard_image_of_injective _ (Fin.strictMono_addNat m).injective, min_comm,
    ← Fin.card_filter_val_lt, ← Set.ncard_coe_finset, Finset.coe_filter_univ]

/-- **Intersection dimensions on the cell of the identity**: over a semiring with the strong rank
condition, `L₀` meets `E_i` in dimension `i` for `i ≤ m`. -/
@[simp]
theorem finrank_siegelFlag_inf_siegelFlag [StrongRankCondition R] (i : Fin (m + 1)) :
    finrank R ↥(e.siegelFlag m ⊓ e.siegelFlag i) = i := by
  rw [inf_eq_right.mpr (e.siegelFlag_mono i.is_le), finrank_siegelFlag, min_eq_left i.is_le]

end Flag

/-- In genus one, `E₁` is the line through `e₁`. -/
theorem siegelFlag_one_one (e : Basis (Fin (1 + 1)) R V) : e.siegelFlag 1 = R ∙ e 1 := by
  rw [siegelFlag_eq_span, ← Set.image_singleton]
  congr 2
  ext k
  fin_cases k <;> simp

end Module.Basis

namespace LinearEquiv

variable {m : ℕ} {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  {e : Basis (Fin (m + m)) R V}

/-- **Moving along the Borel subgroup**: if `b` stabilizes `E_i`, then
`(x b)⁻¹ L₀ ∩ E_i = b⁻¹ (x⁻¹ L₀ ∩ E_i)`. -/
theorem comap_mul_inf_siegelFlag (x : V ≃ₗ[R] V) {b : V ≃ₗ[R] V} {i : ℕ}
    (hb : (e.siegelFlag i).comap (b : V →ₗ[R] V) = e.siegelFlag i) :
    (e.siegelFlag m).comap ((x * b : V ≃ₗ[R] V) : V →ₗ[R] V) ⊓ e.siegelFlag i =
      ((e.siegelFlag m).comap (x : V →ₗ[R] V) ⊓ e.siegelFlag i).comap (b : V →ₗ[R] V) := by
  rw [comap_inf, hb, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp, comap_comp]

/-- **Constancy along the Borel subgroup**: if `b` stabilizes `E_i`, then `(x b)⁻¹ L₀` meets `E_i`
in the same dimension as `x⁻¹ L₀`. -/
theorem finrank_comap_mul_inf_siegelFlag (x : V ≃ₗ[R] V) {b : V ≃ₗ[R] V} {i : ℕ}
    (hb : (e.siegelFlag i).comap (b : V →ₗ[R] V) = e.siegelFlag i) :
    finrank R ↥((e.siegelFlag m).comap ((x * b : V ≃ₗ[R] V) : V →ₗ[R] V) ⊓ e.siegelFlag i) =
      finrank R ↥((e.siegelFlag m).comap (x : V →ₗ[R] V) ⊓ e.siegelFlag i) := by
  rw [x.comap_mul_inf_siegelFlag hb, comap_equiv_eq_map_symm, finrank_map_eq]

end LinearEquiv

namespace TauCeti.Symplectic

universe u

variable {m : ℕ}

/-! ### The Siegel flag along a Bruhat cell -/

section Flag

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] {e : Basis (Fin (m + m)) R V}

/-- **Independence of the parabolic representative**: if `p` stabilizes `L₀`, then
`(p x)⁻¹ L₀ = x⁻¹ L₀`. -/
theorem comap_mul_siegelFlag {p : V ≃ₗ[R] V}
    (hp : (e.siegelFlag m).comap (p : V →ₗ[R] V) = e.siegelFlag m) (x : V ≃ₗ[R] V) :
    (e.siegelFlag m).comap ((p * x : V ≃ₗ[R] V) : V →ₗ[R] V) =
      (e.siegelFlag m).comap (x : V →ₗ[R] V) := by
  rw [LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp, comap_comp, hp]

/-- **The subspace `L_n` of a Weyl representative**: if an injective linear map `n` moves each
`e_k` into the line of `e_{w k}`, then `n⁻¹ L₀` is the span of the `e_k` that `w` sends into the
upper half. -/
theorem comap_siegelFlag_of_apply_mem_span_singleton (w : (diagonalRootDatum.{u} m).weylGroup)
    {n : V →ₗ[R] V} (hn : Function.Injective n)
    (hnw : ∀ k, n (e k) ∈ R ∙ e (siegelWeylPerm.{u} m w k)) :
    (e.siegelFlag m).comap n = span R (e '' {k | m ≤ (siegelWeylPerm.{u} m w k : ℕ)}) := by
  rw [e.siegelFlag_eq_span, e.comap_span_image_of_apply_mem_span_singleton e hn hnw]
  congr 2
  ext k
  simp

/-- **Intersection dimensions at a Weyl representative**: over a semiring with the strong rank
condition, if an injective linear map `n` moves each `e_k` into the line of `e_{w k}`, then `n⁻¹ L₀`
meets `E_i` in dimension `a_i(w)`. -/
theorem finrank_comap_inf_siegelFlag_of_apply_mem_span_singleton [StrongRankCondition R]
    (w : (diagonalRootDatum.{u} m).weylGroup) {n : V →ₗ[R] V} (hn : Function.Injective n)
    (hnw : ∀ k, n (e k) ∈ R ∙ e (siegelWeylPerm.{u} m w k)) (i : Fin (m + 1)) :
    finrank R ↥((e.siegelFlag m).comap n ⊓ e.siegelFlag i) = siegelKostantSequence.{u} m w i := by
  rw [inf_comm, comap_siegelFlag_of_apply_mem_span_singleton w hn hnw,
    e.siegelFlag_eq_span_image_addNat, ← e.linearIndependent.span_image_inter,
    e.linearIndependent.finrank_span_image]
  -- Pull the counted indices `m + j` back to the `j < i` that Kostant's sequence counts.
  have hcount : {j : Fin m | (j : ℕ) < i} ∩
      (Fin.addNat · m) ⁻¹' {k | m ≤ (siegelWeylPerm.{u} m w k : ℕ)} =
        ↑(Finset.univ.filter fun j : Fin m ↦
          (j : ℕ) < i ∧ m ≤ (siegelWeylPerm.{u} m w (j.addNat m) : ℕ)) := by
    ext
    simp
  rw [← Set.image_inter_preimage, hcount,
    Set.ncard_image_of_injective _ (Fin.strictMono_addNat m).injective, Set.ncard_coe_finset,
    siegelKostantSequence_eq_card_filter]

/-- **Kostant's sequence as intersection dimensions**, over a semiring with the strong rank
condition. Let `p` stabilize `L₀`, let `n` move each `e_k` into the line of `e_{w k}`, and let `b`
stabilize `E_i`. Then `x = p n b` has `dim (x⁻¹ L₀ ∩ E_i) = a_i(w)`. -/
theorem finrank_comap_mul_mul_inf_siegelFlag [StrongRankCondition R]
    (w : (diagonalRootDatum.{u} m).weylGroup) {p n b : V ≃ₗ[R] V}
    (hp : (e.siegelFlag m).comap (p : V →ₗ[R] V) = e.siegelFlag m)
    (hn : ∀ k, n (e k) ∈ R ∙ e (siegelWeylPerm.{u} m w k)) (i : Fin (m + 1))
    (hb : (e.siegelFlag i).comap (b : V →ₗ[R] V) = e.siegelFlag i) :
    finrank R ↥((e.siegelFlag m).comap ((p * n * b : V ≃ₗ[R] V) : V →ₗ[R] V) ⊓ e.siegelFlag i) =
      siegelKostantSequence.{u} m w i := by
  rw [LinearEquiv.finrank_comap_mul_inf_siegelFlag _ hb, comap_mul_siegelFlag hp]
  exact finrank_comap_inf_siegelFlag_of_apply_mem_span_singleton w (n := (n : V →ₗ[R] V))
    n.injective hn i

end Flag

/-! ### Monomial symplectic matrices -/

section Basis

/-- The standard basis of `k^{2m}` in the self-dual order `u_0, …, u_{m-1}, f_{m-1}, …, f_0`
of `TauCeti.GLSymplecticFin.IsotropicFlag.flagOrder`, in which the symplectic form is antidiagonal
(`TauCeti.JAntidiag_eq_neg_submatrix_flagOrder`): the basis `e_0, …, e_{2m-1}` of Boxer and
Pilloni. -/
noncomputable def siegelBasis (k : Type*) [Semiring k] (m : ℕ) :
    Basis (Fin (m + m)) k (Fin (m + m) → k) :=
  (Pi.basisFun k (Fin (m + m))).reindex (GLSymplecticFin.IsotropicFlag.flagOrder m)

variable {k : Type*} [Semiring k]

@[simp]
theorem siegelBasis_apply (j : Fin (m + m)) :
    siegelBasis k m j = Pi.single (GLSymplecticFin.IsotropicFlag.flagOrder m j) 1 := by
  simp [siegelBasis]

end Basis

section Monomial

variable {k : Type*} [CommRing k] [IsCancelMulZero k] (c : kˣ) (hc : c ≠ c⁻¹)

/-- **Monomial symplectic matrices move the basis by their Weyl element**: over a domain with a unit
`c ≠ c⁻¹`, an element `n` of the normalizer of the diagonal torus of `Sp_{2m}` sends `e_j` into the
line of `e_{w j}`, for `w` the Weyl element of the class of `n`. -/
theorem mulVec_siegelBasis_mem_span_singleton
    (n : Subgroup.normalizer
      (GLSymplecticFin.diagonalTorus k m : Set (GLSymplecticFin m k))) (j : Fin (m + m)) :
    (((n : GLSymplecticFin m k) : GL (Fin (m + m)) k) :
        Matrix (Fin (m + m)) (Fin (m + m)) k).mulVec (siegelBasis k m j) ∈
      k ∙ siegelBasis k m (siegelWeylPerm.{u} m (diagonalNormalizerQuotientMulEquivWeylGroup.{u} m
        c hc (n : Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m))) j) := by
  obtain ⟨i, rfl⟩ := (GLSymplecticFin.IsotropicFlag.flagOrder m).surjective j
  obtain ⟨d, σ, h⟩ := (GLSymplecticFin.mem_normalizer_diagonalTorus_iff_exists c hc).mp n.property
  have hσ := GLSymplecticFin.diagonalNormalizerPerm_eq_of_eq_diagGL_mul_permutationGL c hc n d σ h
  rw [siegelWeylPerm_diagonalNormalizerQuotientMulEquivWeylGroup_flagOrder,
    GLSymplecticFin.diagonalNormalizerQuotientPerm_mk, hσ, mem_span_singleton]
  refine ⟨d (σ i), funext fun j ↦ ?_⟩
  simp only [siegelBasis_apply, GLSymplecticFin.IsotropicFlag.flagOrder_flagOrder,
    Matrix.mulVec_single_one, Matrix.col_apply, h, coe_mul_permutationGL_apply,
    Matrix.GeneralLinearGroup.coe_diagonal_apply_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  split_ifs with hj <;> simp [hj]

/-- **Kostant's sequence as intersection dimensions in `Sp_{2m}`.** Over a domain with a unit
`c ≠ c⁻¹`, let `n` be a symplectic matrix normalizing the diagonal torus, with Weyl element `w`, and
let `p` and `b` be invertible matrices stabilizing `L₀` and `E_i` for the basis
`TauCeti.Symplectic.siegelBasis`. Then `x = p n b` has `dim (x⁻¹ L₀ ∩ E_i) = a_i(w)`. -/
theorem finrank_comap_mulVecLin_mul_mul_inf_siegelFlag {p b : GL (Fin (m + m)) k}
    (n : Subgroup.normalizer
      (GLSymplecticFin.diagonalTorus k m : Set (GLSymplecticFin m k)))
    (hp : ((siegelBasis k m).siegelFlag m).comap
      (p : Matrix (Fin (m + m)) (Fin (m + m)) k).mulVecLin = (siegelBasis k m).siegelFlag m)
    (i : Fin (m + 1))
    (hb : ((siegelBasis k m).siegelFlag i).comap
      (b : Matrix (Fin (m + m)) (Fin (m + m)) k).mulVecLin = (siegelBasis k m).siegelFlag i) :
    finrank k ↥(((siegelBasis k m).siegelFlag m).comap
        ((p * ((n : GLSymplecticFin m k) : GL (Fin (m + m)) k) * b : GL (Fin (m + m)) k) :
          Matrix (Fin (m + m)) (Fin (m + m)) k).mulVecLin ⊓ (siegelBasis k m).siegelFlag i) =
      siegelKostantSequence.{u} m (diagonalNormalizerQuotientMulEquivWeylGroup.{u} m c hc
        (n : Subgroup.normalizerQuotient (GLSymplecticFin.diagonalTorus k m))) i := by
  have : Nontrivial k := nontrivial_of_ne _ _ (Units.val_injective.ne hc)
  -- The linear automorphisms of `k^{2m}` given by invertible matrices.
  let φ := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin (m + m) → k))
  have hφ (g : GL (Fin (m + m)) k) :
      ((φ g : (Fin (m + m) → k) ≃ₗ[k] (Fin (m + m) → k)) : (Fin (m + m) → k) →ₗ[k] _) =
        (g : Matrix (Fin (m + m)) (Fin (m + m)) k).mulVecLin := by
    ext v j
    simp [φ]
  rw [← hφ] at hp hb ⊢
  rw [map_mul, map_mul]
  refine finrank_comap_mul_mul_inf_siegelFlag _ hp (fun j ↦ ?_) i hb
  rw [← LinearEquiv.coe_toLinearMap, hφ, Matrix.mulVecLin_apply]
  exact mulVec_siegelBasis_mem_span_singleton c hc n j

end Monomial

/-! ### Genus one and two -/

section SmallGenus

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- **The cell of the identity**: if `p` and `b` stabilize `L₀` and `n` moves each `e_k` into its
own line, then `x = p n b` has `x⁻¹ L₀ = L₀`. -/
theorem comap_mul_mul_siegelFlag_of_apply_mem_span_singleton_self
    {e : Basis (Fin (m + m)) R V} {p n b : V ≃ₗ[R] V}
    (hp : (e.siegelFlag m).comap (p : V →ₗ[R] V) = e.siegelFlag m) (hn : ∀ k, n (e k) ∈ R ∙ e k)
    (hb : (e.siegelFlag m).comap (b : V →ₗ[R] V) = e.siegelFlag m) :
    (e.siegelFlag m).comap ((p * n * b : V ≃ₗ[R] V) : V →ₗ[R] V) = e.siegelFlag m := by
  have hn' : (e.siegelFlag m).comap (n : V →ₗ[R] V) = e.siegelFlag m := by
    rw [comap_siegelFlag_of_apply_mem_span_singleton (1 : (diagonalRootDatum.{0} m).weylGroup)
      (n := (n : V →ₗ[R] V)) n.injective (by simpa using hn), e.siegelFlag_eq_span]
    congr 2
    ext k
    simp
  rw [LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp, comap_comp, comap_mul_siegelFlag hp,
    hn', hb]

/-- **Genus one, at a Weyl representative**: an injective lift `n` of the nontrivial Weyl element
has `n⁻¹ L₀ = R e₀`. -/
theorem comap_siegelFlag_one_of_ne_one {e : Basis (Fin (1 + 1)) R V}
    {w : (diagonalRootDatum.{u} 1).weylGroup} (hw : w ≠ 1) {n : V →ₗ[R] V}
    (hn : Function.Injective n) (hnw : ∀ k, n (e k) ∈ R ∙ e (siegelWeylPerm.{u} 1 w k)) :
    (e.siegelFlag 1).comap n = R ∙ e 0 := by
  rw [comap_siegelFlag_of_apply_mem_span_singleton w hn hnw, siegelWeylPerm_one_eq_swap hw,
    ← Set.image_singleton]
  congr 2
  ext k
  fin_cases k <;> simp

/-- **Genus one, along the cell**: for `x = p n b` with `n` a lift of the nontrivial Weyl element
and `p` and `b` stabilizing `L₀ = E₁`, `x⁻¹ L₀` meets `E₁ = R e₁` only in `0`. -/
theorem comap_mul_mul_siegelFlag_inf_siegelFlag_one_eq_bot_of_ne_one
    {e : Basis (Fin (1 + 1)) R V} {w : (diagonalRootDatum.{u} 1).weylGroup} (hw : w ≠ 1)
    {p n b : V ≃ₗ[R] V} (hp : (e.siegelFlag 1).comap (p : V →ₗ[R] V) = e.siegelFlag 1)
    (hn : ∀ k, n (e k) ∈ R ∙ e (siegelWeylPerm.{u} 1 w k))
    (hb : (e.siegelFlag 1).comap (b : V →ₗ[R] V) = e.siegelFlag 1) :
    (e.siegelFlag 1).comap ((p * n * b : V ≃ₗ[R] V) : V →ₗ[R] V) ⊓ e.siegelFlag 1 = ⊥ := by
  have h0 : (R ∙ e 0) ⊓ e.siegelFlag 1 = ⊥ := by
    rw [e.siegelFlag_one_one, ← Set.image_singleton (f := e), ← Set.image_singleton (f := e),
      ← e.linearIndependent.span_image_inter]
    simp
  rw [LinearEquiv.comap_mul_inf_siegelFlag _ hb, comap_mul_siegelFlag hp,
    comap_siegelFlag_one_of_ne_one hw (n := (n : V →ₗ[R] V)) n.injective hn, h0, comap_bot,
    LinearEquiv.ker]

/-- **Genus one, `L_x` varies along the cell**: over a nontrivial ring, for a lift `n` of the
nontrivial Weyl element, there is a linear automorphism `b` stabilizing `E₁` with
`(n b)⁻¹ L₀ ≠ n⁻¹ L₀`. -/
theorem exists_comap_mul_siegelFlag_ne {R V : Type*} [Ring R] [Nontrivial R] [AddCommGroup V]
    [Module R V] {e : Basis (Fin (1 + 1)) R V} {w : (diagonalRootDatum.{u} 1).weylGroup}
    (hw : w ≠ 1) {n : V ≃ₗ[R] V} (hn : ∀ k, n (e k) ∈ R ∙ e (siegelWeylPerm.{u} 1 w k)) :
    ∃ b : V ≃ₗ[R] V, (e.siegelFlag 1).comap (b : V →ₗ[R] V) = e.siegelFlag 1 ∧
      (e.siegelFlag 1).comap ((n * b : V ≃ₗ[R] V) : V →ₗ[R] V) ≠
        (e.siegelFlag 1).comap (n : V →ₗ[R] V) := by
  -- Take for `b` the transvection fixing `e₁` and sending `e₀` to `e₀ + e₁`.
  have h01 : e.coord 0 (e 1) = 0 := by simp
  refine ⟨LinearEquiv.transvection h01, ?_, fun h ↦ ?_⟩
  · ext v
    rw [mem_comap, e.siegelFlag_one_one, LinearEquiv.coe_toLinearMap,
      LinearEquiv.transvection.apply,
      Submodule.add_mem_iff_left _ (smul_mem _ _ (mem_span_singleton_self _))]
  · rw [LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp, comap_comp,
      comap_siegelFlag_one_of_ne_one hw (n := (n : V →ₗ[R] V)) n.injective hn] at h
    have h0 : e 0 ∈ (R ∙ e 0).comap (LinearEquiv.transvection h01 : V →ₗ[R] V) := by
      rw [h]
      exact mem_span_singleton_self (e 0)
    rw [mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.transvection.apply,
      mem_span_singleton] at h0
    obtain ⟨r, hr⟩ := h0
    simpa using congrArg (e.coord 1) hr

/-- **Genus two, at the representative with `(w⁻¹ 2, w⁻¹ 3) = (2, 0)`**, whose permutation is the
transposition of `0` and `3` (`TauCeti.Symplectic.exists_siegelWeylPerm_eq_swap_two`): an injective
lift `n` of `w` has `n⁻¹ L₀ = R e₀ + R e₂`. -/
theorem comap_siegelFlag_two_of_siegelWeylPerm_eq_swap {e : Basis (Fin (2 + 2)) R V}
    {w : (diagonalRootDatum.{u} 2).weylGroup} (hw : siegelWeylPerm.{u} 2 w = Equiv.swap 0 3)
    {n : V →ₗ[R] V} (hn : Function.Injective n)
    (hnw : ∀ k, n (e k) ∈ R ∙ e (siegelWeylPerm.{u} 2 w k)) :
    (e.siegelFlag 2).comap n = span R {e 0, e 2} := by
  rw [comap_siegelFlag_of_apply_mem_span_singleton w hn hnw, hw, ← Set.image_pair]
  congr 2
  ext k
  fin_cases k <;> simp [Equiv.swap_apply_def]

/-- **Genus two, at the representative with `(w⁻¹ 2, w⁻¹ 3) = (2, 0)`**: for an injective lift `n`
of `w`, `n⁻¹ L₀` meets `E_i` in the line through `e₂` for every `i ≥ 1`, so that `a = (0, 1, 1)`. -/
theorem comap_siegelFlag_two_inf_siegelFlag_of_siegelWeylPerm_eq_swap
    {e : Basis (Fin (2 + 2)) R V} {w : (diagonalRootDatum.{u} 2).weylGroup}
    (hw : siegelWeylPerm.{u} 2 w = Equiv.swap 0 3) {n : V →ₗ[R] V} (hn : Function.Injective n)
    (hnw : ∀ k, n (e k) ∈ R ∙ e (siegelWeylPerm.{u} 2 w k)) {i : ℕ} (hi : 0 < i) :
    (e.siegelFlag 2).comap n ⊓ e.siegelFlag i = R ∙ e 2 := by
  rw [comap_siegelFlag_of_apply_mem_span_singleton w hn hnw, hw, e.siegelFlag_eq_span,
    ← e.linearIndependent.span_image_inter, ← Set.image_singleton]
  congr 2
  ext k
  fin_cases k <;> simp [Equiv.swap_apply_def, hi]

end SmallGenus

end TauCeti.Symplectic
