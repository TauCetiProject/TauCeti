/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.Basic
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# The standard block `D(s, r)` and its endomorphisms

Let `L` be a field with an automorphism `σ : L ≃ₐ[E] L` and let `π ∈ L` be nonzero. The standard
block `D(s, r)` is the finite isocrystal `L ^ r` whose Frobenius cycles the standard basis and
multiplies the wraparound by `π ^ s`: `Φ e_i = e_(i+1)` for `i < r - 1` and
`Φ e_(r-1) = π ^ s • e_0`. This file packages it as an object of `FiniteIsocrystal σ`, describes
the morphisms out of it, and presents its endomorphism `E`-algebra.

Since `e_i = Φ^i e_0` and `Φ^r e_0 = π ^ s • e_0`, the vector `e_0` is a cyclic generator subject
to one relation: a morphism `D(s, r) → D` is the same as a vector `v ∈ D` with
`Φ^r v = π ^ s • v`, through evaluation at `e_0`.

Now let `E` be a field and suppose that `σ` fixes `π`, and let `E_r` be the field of elements of
`L` fixed by `σ ^ r`. Then the endomorphism `E`-algebra of `D(s, r)` is a cyclic algebra over
`E_r`:

* each `x ∈ E_r` gives the diagonal endomorphism `e_i ↦ σ^i(x) • e_i`, and these form an
  `E`-algebra embedding of `E_r`;
* the endomorphism `Π` with `Π (Φ e_i) = e_i` satisfies `Π ^ r = π ^ (-s)` and `Π x = σ(x) Π` for
  `x ∈ E_r`;
* every endomorphism is uniquely `∑_(i < r) x_i Π ^ i` with `x_i ∈ E_r`, so the endomorphism
  algebra has dimension `r * [E_r : E]` over `E`.

When `L` is the completion of the maximal unramified extension of a nonarchimedean local field `E`
and `σ` is its arithmetic Frobenius, `E_r` is the unramified extension of `E` of degree `r`, and
this is the presentation of the endomorphism algebra of `D(s, r)` as the cyclic algebra
`(E_r / E, σ, π ^ (-s))` of dimension `r ^ 2` (Fargues–Fontaine, Proposition 8.2.8). That `E_r`
has degree `r`, and that the algebra is a central division algebra when `s` and `r` are coprime,
are not proved here.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlock σ hπ s r`: the finite isocrystal `D(s, r)`.
* `TauCeti.FiniteIsocrystal.standardBlockLift`: the morphism `D(s, r) → D` sending `e_0` to a
  vector `v` with `Φ^r v = π ^ s • v`.
* `TauCeti.FiniteIsocrystal.standardBlockHomEquiv`: morphisms `D(s, r) → D` correspond to such
  vectors.
* `TauCeti.FiniteIsocrystal.standardBlockDiagonal`: the `E`-algebra embedding of the field fixed
  by `σ ^ r` into the endomorphisms of `D(s, r)`.
* `TauCeti.FiniteIsocrystal.standardBlockShift`: the endomorphism `Π` of `D(s, r)`.
* `TauCeti.FiniteIsocrystal.standardBlockShiftPowEquiv`: the `E`-linear equivalence
  `(x_i)_(i < r) ↦ ∑ x_i Π ^ i` onto the endomorphisms of `D(s, r)`.

## Main results

* `TauCeti.FiniteIsocrystal.standardBlock_hom_single`: a morphism `f` out of `D(s, r)` sends
  `e_i` to `Φ^i (f e_0)`.
* `TauCeti.FiniteIsocrystal.standardBlock_hom_ext`: morphisms out of `D(s, r)` agree once they
  agree on `e_0`.
* `TauCeti.FiniteIsocrystal.eqToIso_standardBlock_hom_hom_single`: transport along equal
  parameters preserves the standard basis.
* `TauCeti.FiniteIsocrystal.frobenius_iterate_sum_smul_zpow_smul_frobenius_iterate`: from a
  vector `e` with `Φ ^ (d n) e = π ^ (d m) e` and coefficients `y` with `y (j + 1) = σ ^ n (y j)`
  modulo `d`, the sum `v = ∑_(j < d) y j π ^ (-(m j)) Φ ^ (j n) e` satisfies `Φ ^ n v = π ^ m v`.
* `TauCeti.FiniteIsocrystal.standardBlockShift_pow_rank_eq_diagonal`,
  `TauCeti.FiniteIsocrystal.standardBlockShift_pow_rank`: `Π ^ r = π ^ (-s)`, in the
  endomorphism algebra and on the underlying linear map.
* `TauCeti.FiniteIsocrystal.standardBlockShift_mul_diagonal`: `Π x = σ(x) Π`.
* `TauCeti.FiniteIsocrystal.standardBlockShiftPowEquiv_symm_apply_coe`: the coefficient `x_i` of
  an endomorphism `f` is `σ^(-(r-1-i))` of coordinate `r-1-i` of `f e_(r-1)`.
* `TauCeti.FiniteIsocrystal.finrank_end_standardBlock`: the endomorphism algebra has dimension
  `r * [E_r : E]` over `E`.

## Implementation notes

The lemmas evaluating a morphism out of `D(s, r)` on a vector are not `@[simp]`: the domain of
such an application is the carrier of the structure that `standardBlock` unfolds to, a projection
that `simp`'s index does not reduce when it stores a lemma but does reduce when it looks one up,
so these lemmas would never fire. Use them with `rw`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Definition 8.2.7 and Proposition 8.2.8.
-/

public section

open CategoryTheory Function IntermediateField

universe u

namespace TauCeti

namespace FiniteIsocrystal

/-! ### The object `D(s, r)` and its universal property -/

section Lift

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] (σ : L ≃ₐ[E] L)
  {π : L} (hπ : π ≠ 0) (s : ℤ) (r : ℕ)

/-- The standard block `D(s, r)` as a finite isocrystal: `L ^ r` with the Frobenius
`standardBlockFrobenius`, sending `e_i` to `e_(i+1)` for `i < r - 1` and `e_(r-1)` to
`π ^ s • e_0`. -/
abbrev standardBlock : FiniteIsocrystal.{u} σ :=
  of σ (Fin r → L) (standardBlockFrobenius σ.toRingEquiv π s r)
    (standardBlockFrobenius_bijective hπ)

/-- The Frobenius of `D(s, r)` is `standardBlockFrobenius`, as functions; rewriting with this
moves statements about the Frobenius of `D(s, r)` and its iterates to `standardBlockFrobenius`. -/
theorem standardBlock_frobenius :
    ⇑(standardBlock σ hπ s r).frobenius = ⇑(standardBlockFrobenius σ.toRingEquiv π s r) := (rfl)

/-- The standard block `D(s, r)` has rank `r`. -/
theorem finrank_standardBlock : Module.finrank L (standardBlock σ hπ s r) = r :=
  Module.finrank_fin_fun L

variable {σ hπ s r} [NeZero r]

/-- The basis vectors of `D(s, r)` are the iterates of the Frobenius on `e_0`. -/
theorem standardBlock_frobenius_iterate_single_zero (i : Fin r) :
    (standardBlock σ hπ s r).frobenius^[i] (Pi.single 0 1) = Pi.single i 1 := by
  rw [standardBlock_frobenius, standardBlockFrobenius_iterate_single_zero]

/-- The `r`-th iterate of the Frobenius of `D(s, r)` multiplies `e_0` by `π ^ s`. -/
theorem standardBlock_frobenius_iterate_rank_single_zero :
    (standardBlock σ hπ s r).frobenius^[r] (Pi.single 0 1) = π ^ s • Pi.single 0 1 := by
  rw [Pi.smul_single_one, standardBlock_frobenius, standardBlockFrobenius_iterate_rank_single_zero]

variable {D : FiniteIsocrystal.{u} σ}

/-- The linear map `L ^ r → D` sending `e_i` to `Φ^i v`. -/
private noncomputable def liftLinearMap (v : D) : (Fin r → L) →ₗ[L] D :=
  (Pi.basisFun L (Fin r)).constr L fun i => D.frobenius^[i] v

omit [NeZero r] in
private theorem liftLinearMap_single (v : D) (i : Fin r) :
    liftLinearMap v (Pi.single i 1) = D.frobenius^[i] v := by
  rw [← Pi.basisFun_apply L]
  exact Module.Basis.constr_basis _ _ _ _

private theorem liftLinearMap_frobenius (v : D) (hv : D.frobenius^[r] v = π ^ s • v)
    (x : Fin r → L) :
    liftLinearMap v (standardBlockFrobenius σ.toRingEquiv π s r x) =
      D.frobenius (liftLinearMap v x) := by
  -- Both sides are `σ`-semilinear in `x`, so it suffices to compare them on the standard basis.
  have hbasis (i : Fin r) : liftLinearMap v (standardBlockFrobenius σ.toRingEquiv π s r
      (Pi.single i 1)) = D.frobenius (liftLinearMap v (Pi.single i 1)) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne r)
    induction i using Fin.lastCases with
    | last =>
      rw [standardBlockFrobenius_single_last, ← Pi.smul_single_one, map_smul, liftLinearMap_single,
        liftLinearMap_single, ← iterate_succ_apply' D.frobenius]
      simpa using hv.symm
    | cast i =>
      rw [standardBlockFrobenius_single_castSucc, map_one, liftLinearMap_single,
        liftLinearMap_single, Fin.val_succ, Fin.val_castSucc, iterate_succ_apply']
  rw [← (Pi.basisFun L (Fin r)).sum_repr x]
  simp only [map_sum, map_smulₛₗ, Pi.basisFun_apply, hbasis, RingHom.id_apply]
  rw [AlgEquiv.toRingEquiv_toRingHom]

/-- The morphism `D(s, r) → D` sending `e_i` to `Φ^i v`, for a vector `v` with
`Φ^r v = π ^ s • v`. -/
noncomputable def standardBlockLift (v : D) (hv : D.frobenius^[r] v = π ^ s • v) :
    standardBlock σ hπ s r ⟶ D :=
  ofHom (liftLinearMap v) (liftLinearMap_frobenius v hv)

/-- The lift of `v` sends `e_i` to `Φ^i v`. -/
theorem standardBlockLift_hom_single (v : D) (hv : D.frobenius^[r] v = π ^ s • v) (i : Fin r) :
    (standardBlockLift (hπ := hπ) v hv).hom (Pi.single i 1) = D.frobenius^[i] v :=
  liftLinearMap_single v i

/-- The lift of `v` sends `e_0` to `v`. -/
theorem standardBlockLift_hom_single_zero (v : D) (hv : D.frobenius^[r] v = π ^ s • v) :
    (standardBlockLift (hπ := hπ) v hv).hom (Pi.single 0 1) = v := by
  rw [standardBlockLift_hom_single, Fin.val_zero, iterate_zero_apply]

/-- A morphism `f` out of `D(s, r)` sends `e_i` to `Φ^i (f e_0)`. -/
theorem standardBlock_hom_single (f : standardBlock σ hπ s r ⟶ D) (i : Fin r) :
    f.hom (Pi.single i 1) = D.frobenius^[i] (f.hom (Pi.single 0 1)) := by
  rw [← standardBlock_frobenius_iterate_single_zero (σ := σ) (hπ := hπ) (s := s) i,
    Hom.hom_frobenius_iterate]

/-- Morphisms out of `D(s, r)` are determined by their value on `e_0`. -/
theorem standardBlock_hom_ext {f g : standardBlock σ hπ s r ⟶ D}
    (h : f.hom (Pi.single 0 1) = g.hom (Pi.single 0 1)) : f = g := by
  refine hom_ext ((Pi.basisFun L (Fin r)).ext fun i => ?_)
  rw [Pi.basisFun_apply, standardBlock_hom_single f i, standardBlock_hom_single g i, h]

/-- The value on `e_0` of a morphism out of `D(s, r)` satisfies `Φ^r v = π ^ s • v`. -/
theorem standardBlock_frobenius_iterate_rank_hom_single_zero (f : standardBlock σ hπ s r ⟶ D) :
    D.frobenius^[r] (f.hom (Pi.single 0 1)) = π ^ s • f.hom (Pi.single 0 1) := by
  rw [← Hom.hom_frobenius_iterate, standardBlock_frobenius_iterate_rank_single_zero, map_smul]

/-- Endomorphisms of `D(s, r)` are determined by their value on `e_0`. -/
theorem standardBlock_end_ext {f g : End (standardBlock σ hπ s r)}
    (h : f.asHom.hom (Pi.single 0 1) = g.asHom.hom (Pi.single 0 1)) : f = g :=
  End.ext (standardBlock_hom_ext h)

variable (σ hπ s r D)

/-- **Universal property of `D(s, r)`.** Evaluation at `e_0` identifies the morphisms
`D(s, r) → D` with the vectors `v ∈ D` satisfying `Φ^r v = π ^ s • v`. -/
noncomputable def standardBlockHomEquiv :
    (standardBlock σ hπ s r ⟶ D) ≃ {v : D // D.frobenius^[r] v = π ^ s • v} where
  toFun f := ⟨f.hom (Pi.single 0 1), standardBlock_frobenius_iterate_rank_hom_single_zero f⟩
  invFun v := standardBlockLift v.val v.property
  left_inv _ := standardBlock_hom_ext (standardBlockLift_hom_single_zero _ _)
  right_inv _ := Subtype.ext (standardBlockLift_hom_single_zero _ _)

variable {σ hπ s r D}

@[simp]
theorem standardBlockHomEquiv_apply_coe (f : standardBlock σ hπ s r ⟶ D) :
    (standardBlockHomEquiv σ hπ s r D f : D) = f.hom (Pi.single 0 1) := (rfl)

@[simp]
theorem standardBlockHomEquiv_symm_apply (v : {v : D // D.frobenius^[r] v = π ^ s • v}) :
    (standardBlockHomEquiv σ hπ s r D).symm v = standardBlockLift v.val v.property := (rfl)

end Lift

/-! ### Transport along equal parameters -/

section Transport

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {π : L}
  {hπ : π ≠ 0}

/-- The isomorphism given by an equality of standard blocks with equal parameters preserves the
standard basis. -/
theorem eqToIso_standardBlock_hom_hom_single {s s' : ℤ} {r r' : ℕ} (hs : s = s') (hr : r = r')
    (h : standardBlock σ hπ s r = standardBlock σ hπ s' r') (k : Fin r) :
    (eqToIso h).hom.hom (Pi.single k 1 : Fin r → L) =
      (Pi.single (Fin.cast hr k) 1 : Fin r' → L) := by
  subst hs hr
  simp

end Transport

/-! ### Vectors with `Φ ^ n v = π ^ m • v` -/

section Sum

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {π : L}

/-- If `σ` fixes `π ≠ 0`, `Φ ^ (d n) e = π ^ (d m) • e` and the coefficients `y : Fin d → L`
satisfy `y (j + 1) = σ ^ n (y j)`, indices taken modulo `d`, then the vector
`v = ∑_(j < d) y j • π ^ (-(m j)) • Φ ^ (j n) e` satisfies `Φ ^ n v = π ^ m • v`. So it gives a
morphism out of `D(m, n)`; the constant coefficients `y = 1` are always allowed. -/
theorem frobenius_iterate_sum_smul_zpow_smul_frobenius_iterate (hσπ : σ π = π) (hπ : π ≠ 0)
    {D : FiniteIsocrystal.{u} σ} {n d : ℕ} {m : ℤ} {e : D}
    (he : D.frobenius^[d * n] e = π ^ (d * m) • e) {y : Fin d → L}
    (hy : ∀ j, y (finRotate d j) = (σ ^ n) (y j)) :
    D.frobenius^[n] (∑ j : Fin d, y j • π ^ (-(m * (j : ℕ))) • D.frobenius^[(j : ℕ) * n] e) =
      π ^ m • ∑ j : Fin d, y j • π ^ (-(m * (j : ℕ))) • D.frobenius^[(j : ℕ) * n] e := by
  have hσ (k : ℤ) : σ^[n] (π ^ k) = π ^ k := iterate_fixed (by rw [map_zpow₀, hσπ]) n
  rw [TauCeti.iterate_map_sum, Finset.smul_sum, ← Equiv.sum_comp (finRotate d)
    fun j => π ^ m • y j • π ^ (-(m * (j : ℕ))) • D.frobenius^[(j : ℕ) * n] e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frobenius_iterate_smul, frobenius_iterate_smul, hσ, hy, AlgEquiv.coe_pow, smul_comm (π ^ m),
    ← iterate_add_apply, smul_smul (π ^ m), ← zpow_add₀ hπ]
  congr 1
  -- The last term wraps around to the first one, through `Φ ^ (d n) e = π ^ (d m) • e`.
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero j.pos.ne'
  induction j using Fin.lastCases with
  | last =>
    rw [finRotate_last, Fin.val_last, Fin.val_zero, Nat.zero_mul, iterate_zero_apply,
      show n + d * n = (d + 1) * n by ring, he, smul_smul, ← zpow_add₀ hπ]
    congr 2
    push_cast
    ring
  | cast i =>
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i), Fin.val_castSucc,
      show n + i * n = (i + 1) * n by ring]
    congr 2
    push_cast
    ring

end Sum

/-! ### The endomorphism algebra of `D(s, r)` -/

section End

variable {E : Type*} {L : Type u} [Field E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {hπ : π ≠ 0} {s : ℤ} {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- If `σ` fixes `π`, a vector `v` of `D(s, r)` satisfies `Φ^r v = π ^ s • v` iff its
coordinates lie in the field fixed by `σ ^ r`. -/
theorem standardBlock_frobenius_iterate_rank_eq_smul_iff (hσπ : σ π = π) (v : Fin r → L) :
    (standardBlock σ hπ s r).frobenius^[r] v = π ^ s • v ↔
      ∀ i, v i ∈ fixedField (Subgroup.zpowers (σ ^ r)) := by
  simp only [funext_iff, mem_fixedField_zpowers_iff, AlgEquiv.coe_pow, Pi.smul_apply,
    smul_eq_mul]
  refine forall_congr' fun i => ?_
  rw [standardBlock_frobenius,
    standardBlockFrobenius_iterate_rank_apply (σ := σ.toRingEquiv) hσπ v i]
  exact mul_right_inj' (zpow_ne_zero s hπ)

private theorem frobenius_iterate_rank_single_zero_of_mem {x : L}
    (hx : x ∈ fixedField (Subgroup.zpowers (σ ^ r))) :
    (standardBlock σ hπ s r).frobenius^[r] (Pi.single 0 x) = π ^ s • Pi.single 0 x := by
  rw [← Pi.smul_single_one, iterate_map_smulₛₗ, standardBlock_frobenius_iterate_rank_single_zero,
    smul_comm]
  congr 2
  rwa [mem_fixedField_zpowers_iff, AlgEquiv.coe_pow] at hx

/-- The endomorphism of `D(s, r)` sending `e_0` to `x • e_0`. -/
private noncomputable def diagonal (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    End (standardBlock σ hπ s r) :=
  .of (standardBlockLift _ (frobenius_iterate_rank_single_zero_of_mem x.property))

private theorem diagonal_hom_single_zero (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    (diagonal (hπ := hπ) (s := s) x).asHom.hom (Pi.single 0 1) = Pi.single 0 (x : L) :=
  standardBlockLift_hom_single_zero _ (frobenius_iterate_rank_single_zero_of_mem x.property)

variable (hπ s r) in
/-- The `E`-algebra embedding of the field `E_r` of elements fixed by `σ ^ r` into the
endomorphisms of `D(s, r)`: `x ∈ E_r` acts by `e_i ↦ σ^i(x) • e_i`
(`standardBlockDiagonal_hom_single`). -/
noncomputable def standardBlockDiagonal :
    fixedField (Subgroup.zpowers (σ ^ r)) →ₐ[E] End (standardBlock σ hπ s r) where
  toFun := diagonal
  map_one' := standardBlock_end_ext (by rw [diagonal_hom_single_zero]; simp)
  map_mul' x y := standardBlock_end_ext (by
    simp only [End.mul_asHom, hom_comp, LinearMap.comp_apply]
    rw [diagonal_hom_single_zero, diagonal_hom_single_zero, ← Pi.smul_single_one _ (y : L),
      map_smul, diagonal_hom_single_zero]
    simp [← Pi.single_smul, mul_comm])
  map_zero' := standardBlock_end_ext (by rw [diagonal_hom_single_zero]; simp)
  map_add' x y := standardBlock_end_ext (by
    rw [End.add_asHom, hom_add, LinearMap.add_apply, diagonal_hom_single_zero,
      diagonal_hom_single_zero, diagonal_hom_single_zero, IntermediateField.coe_add,
      Pi.single_add])
  commutes' c := standardBlock_end_ext (by
    rw [diagonal_hom_single_zero, ← endRingHom_apply, endRingHom_algebraMap,
      Module.algebraMap_end_apply, Pi.smul_single_one, IntermediateField.coe_algebraMap_apply])

/-- The diagonal endomorphism attached to `x` sends `e_0` to `x • e_0`. -/
theorem standardBlockDiagonal_hom_single_zero (x : fixedField (Subgroup.zpowers (σ ^ r))) :
    (standardBlockDiagonal hπ s r x).asHom.hom (Pi.single 0 1) = Pi.single 0 (x : L) :=
  diagonal_hom_single_zero x

/-- The diagonal endomorphism attached to `x` multiplies `e_i` by `σ^i(x)`. -/
theorem standardBlockDiagonal_hom_single (x : fixedField (Subgroup.zpowers (σ ^ r)))
    (i : Fin r) :
    (standardBlockDiagonal hπ s r x).asHom.hom (Pi.single i 1) = Pi.single i (σ^[i] x) := by
  rw [standardBlock_hom_single, standardBlockDiagonal_hom_single_zero, ← Pi.smul_single_one,
    iterate_map_smulₛₗ, standardBlock_frobenius_iterate_single_zero, Pi.smul_single_one,
    RingHom.coe_coe]

private theorem frobenius_iterate_rank_frobeniusEquiv_symm (hσπ : σ π = π) :
    (standardBlock σ hπ s r).frobenius^[r]
        ((standardBlock σ hπ s r).frobeniusEquiv.symm (Pi.single 0 1)) =
      π ^ s • (standardBlock σ hπ s r).frobeniusEquiv.symm (Pi.single 0 1) := by
  refine (standardBlock σ hπ s r).frobenius_injective ?_
  rw [← iterate_succ_apply' (standardBlock σ hπ s r).frobenius,
    frobenius_iterate_succ_frobeniusEquiv_symm, standardBlock_frobenius_iterate_rank_single_zero,
    map_smulₛₗ, frobenius_frobeniusEquiv_symm, RingHom.coe_coe, map_zpow₀, hσπ]

/-- The endomorphism `Π` of `D(s, r)`, sending `e_0` to `Φ⁻¹ e_0`; it is the unique
endomorphism with `Π (Φ e_i) = e_i` for every basis vector `e_i`
(`standardBlockShift_hom_frobenius_single`). It satisfies `Π ^ r = π ^ (-s)` and
`Π x = σ(x) Π` for `x` fixed by `σ ^ r`. -/
noncomputable def standardBlockShift (hσπ : σ π = π) : End (standardBlock σ hπ s r) :=
  .of (standardBlockLift _ (frobenius_iterate_rank_frobeniusEquiv_symm hσπ))

/-- `Π` sends `e_0` to `Φ⁻¹ e_0`. -/
theorem standardBlockShift_hom_single_zero (hσπ : σ π = π) :
    (standardBlockShift (hπ := hπ) (s := s) hσπ).asHom.hom (Pi.single 0 1) =
      (standardBlock σ hπ s r).frobeniusEquiv.symm (Pi.single 0 1) :=
  standardBlockLift_hom_single_zero _ (frobenius_iterate_rank_frobeniusEquiv_symm hσπ)

/-- `Π` inverts the Frobenius on the standard basis: `Π (Φ e_i) = e_i`. -/
theorem standardBlockShift_hom_frobenius_single (hσπ : σ π = π) (i : Fin r) :
    (standardBlockShift (hπ := hπ) (s := s) hσπ).asHom.hom
      ((standardBlock σ hπ s r).frobenius (Pi.single i 1)) = Pi.single i 1 := by
  rw [Hom.hom_frobenius, standardBlock_hom_single, standardBlockShift_hom_single_zero,
    ← iterate_succ_apply' (standardBlock σ hπ s r).frobenius,
    frobenius_iterate_succ_frobeniusEquiv_symm, standardBlock_frobenius_iterate_single_zero]

/-- The powers of `Π` act on `e_0` as the powers of `Φ⁻¹`. -/
theorem standardBlockShift_pow_hom_single_zero (hσπ : σ π = π) (k : ℕ) :
    (standardBlockShift (hπ := hπ) (s := s) hσπ ^ k).asHom.hom (Pi.single 0 1) =
      (standardBlock σ hπ s r).frobeniusEquiv.symm^[k] (Pi.single 0 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, End.mul_asHom, hom_comp, LinearMap.comp_apply]
    rw [standardBlockShift_hom_single_zero, hom_frobeniusEquiv_symm, ih, iterate_succ_apply']

private theorem frobeniusEquiv_symm_iterate_rank_single_zero (hσπ : σ π = π) :
    (standardBlock σ hπ s r).frobeniusEquiv.symm^[r] (Pi.single 0 1) =
      π ^ (-s) • Pi.single 0 1 := by
  refine (standardBlock σ hπ s r).frobenius_injective.iterate r ?_
  rw [frobenius_iterate_frobeniusEquiv_symm_iterate, iterate_map_smulₛₗ,
    standardBlock_frobenius_iterate_rank_single_zero,
    iterate_fixed (f := (σ : L →+* L)) (by rw [RingHom.coe_coe, map_zpow₀, hσπ]), smul_smul,
    ← zpow_add₀ hπ]
  simp

/-- **The relation `Π ^ r = π ^ (-s)`** in the endomorphism algebra of `D(s, r)`, where
`π ^ (-s)` acts through the diagonal embedding of the field fixed by `σ ^ r`. -/
theorem standardBlockShift_pow_rank_eq_diagonal (hσπ : σ π = π)
    {x : fixedField (Subgroup.zpowers (σ ^ r))} (hx : (x : L) = π ^ (-s)) :
    standardBlockShift (hπ := hπ) hσπ ^ r = standardBlockDiagonal hπ s r x :=
  standardBlock_end_ext (by
    rw [standardBlockShift_pow_hom_single_zero, frobeniusEquiv_symm_iterate_rank_single_zero hσπ,
      standardBlockDiagonal_hom_single_zero, Pi.smul_single_one, hx])

/-- **The relation `Π ^ r = π ^ (-s)`** on the underlying linear map of `Π ^ r`. -/
theorem standardBlockShift_pow_rank (hσπ : σ π = π) :
    (standardBlockShift (hπ := hπ) (s := s) (r := r) hσπ ^ r).asHom.hom =
      π ^ (-s) • LinearMap.id := by
  refine (Pi.basisFun L (Fin r)).ext fun i => ?_
  rw [Pi.basisFun_apply, standardBlock_hom_single, standardBlockShift_pow_hom_single_zero,
    frobeniusEquiv_symm_iterate_rank_single_zero hσπ, iterate_map_smulₛₗ,
    iterate_fixed (f := (σ : L →+* L)) (by rw [RingHom.coe_coe, map_zpow₀, hσπ]),
    standardBlock_frobenius_iterate_single_zero]
  simp

/-- **The relation `Π x = σ(x) Π`** for `x` in the field fixed by `σ ^ r`. -/
theorem standardBlockShift_mul_diagonal (hσπ : σ π = π)
    {x y : fixedField (Subgroup.zpowers (σ ^ r))} (hxy : (y : L) = σ x) :
    standardBlockShift hσπ * standardBlockDiagonal hπ s r x =
      standardBlockDiagonal hπ s r y * standardBlockShift hσπ := by
  refine standardBlock_end_ext ?_
  simp only [End.mul_asHom, hom_comp, LinearMap.comp_apply]
  rw [standardBlockDiagonal_hom_single_zero, standardBlockShift_hom_single_zero,
    hom_frobeniusEquiv_symm, standardBlockDiagonal_hom_single_zero,
    ← Pi.smul_single_one _ (x : L), map_smul, standardBlockShift_hom_single_zero,
    ← Pi.smul_single_one _ (y : L), LinearEquiv.map_smulₛₗ, hxy]
  -- The scalars agree because `σ⁻¹ (σ x) = x`.
  rw [RingHom.coe_coe, AlgEquiv.symm_apply_apply]

/-! ### The cyclic presentation -/

/-- The powers `Π ^ i`, `i < r`, move the last basis vector `e_(r-1)` to `e_(r-1-i)`. -/
theorem standardBlockShift_pow_hom_single_rev_zero (hσπ : σ π = π) (i : Fin r) :
    (standardBlockShift (hπ := hπ) (s := s) hσπ ^ (i : ℕ)).asHom.hom
      (Pi.single (Fin.rev 0) 1) = Pi.single (Fin.rev i) 1 := by
  have hidx : ((Fin.rev (0 : Fin r)) : ℕ) = (Fin.rev i : ℕ) + i := by
    simp only [Fin.val_rev, Fin.val_zero]
    omega
  rw [standardBlock_hom_single, standardBlockShift_pow_hom_single_zero, hidx, iterate_add_apply,
    frobenius_iterate_frobeniusEquiv_symm_iterate, standardBlock_frobenius_iterate_single_zero]

/-- Endomorphisms of `D(s, r)` are determined by their value on the last basis vector. -/
private theorem end_ext_rev_zero {f g : End (standardBlock σ hπ s r)}
    (h : f.asHom.hom (Pi.single (Fin.rev 0) 1) = g.asHom.hom (Pi.single (Fin.rev 0) 1)) :
    f = g := by
  rw [standardBlock_hom_single f.asHom, standardBlock_hom_single g.asHom] at h
  exact standardBlock_end_ext ((standardBlock σ hπ s r).frobenius_injective.iterate _ h)

/-- The `E`-linear map `(x_i)_(i < r) ↦ ∑ x_i Π ^ i`. -/
private noncomputable def shiftPowSum (hσπ : σ π = π) :
    (Fin r → fixedField (Subgroup.zpowers (σ ^ r))) →ₗ[E] End (standardBlock σ hπ s r) where
  toFun x := ∑ i, standardBlockDiagonal hπ s r (x i) * standardBlockShift hσπ ^ (i : ℕ)
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

private theorem shiftPowSum_apply (hσπ : σ π = π)
    (x : Fin r → fixedField (Subgroup.zpowers (σ ^ r))) :
    shiftPowSum (hπ := hπ) (s := s) hσπ x =
      ∑ i, standardBlockDiagonal hπ s r (x i) * standardBlockShift hσπ ^ (i : ℕ) := (rfl)

private theorem shiftPowSum_hom_single_rev_zero (hσπ : σ π = π)
    (x : Fin r → fixedField (Subgroup.zpowers (σ ^ r))) (j : Fin r) :
    (shiftPowSum (hπ := hπ) (s := s) hσπ x).asHom.hom (Pi.single (Fin.rev 0) 1) j =
      σ^[j] (x (Fin.rev j)) := by
  rw [shiftPowSum_apply, End.sum_asHom, hom_sum, LinearMap.sum_apply, Finset.sum_apply]
  simp only [End.mul_asHom, hom_comp, LinearMap.comp_apply]
  rw [Fintype.sum_eq_single (Fin.rev j) fun i hi => ?_]
  · rw [standardBlockShift_pow_hom_single_rev_zero, Fin.rev_rev, standardBlockDiagonal_hom_single,
      Pi.single_eq_same]
  · rw [standardBlockShift_pow_hom_single_rev_zero, standardBlockDiagonal_hom_single,
      Pi.single_eq_of_ne fun h => hi (by rw [h, Fin.rev_rev])]

private theorem shiftPowSum_bijective (hσπ : σ π = π) :
    Bijective (shiftPowSum (hπ := hπ) (s := s) (r := r) hσπ) := by
  refine ⟨fun x y hxy => funext fun i => Subtype.ext ?_, fun f => ?_⟩
  · have h := congrFun (congrArg (fun g : End (standardBlock σ hπ s r) =>
      g.asHom.hom (Pi.single (Fin.rev 0) 1)) hxy) (Fin.rev i)
    rw [shiftPowSum_hom_single_rev_zero, shiftPowSum_hom_single_rev_zero, Fin.rev_rev] at h
    exact σ.injective.iterate _ h
  -- The value of `f` on the last basis vector has coordinates fixed by `σ ^ r`; untwisting them
  -- gives the coefficients of `f`.
  set w := f.asHom.hom (Pi.single (Fin.rev 0) 1)
  have hw : ∀ j, w j ∈ fixedField (Subgroup.zpowers (σ ^ r)) := by
    refine (standardBlock_frobenius_iterate_rank_eq_smul_iff (hπ := hπ) (s := s) hσπ w).1 ?_
    rw [← Hom.hom_frobenius_iterate,
      (standardBlock_frobenius_iterate_rank_eq_smul_iff hσπ _).2 fun j => ?_, map_smul]
    rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  have hmem (k : ℕ) (j : Fin r) :
      σ.symm^[k] (w j) ∈ fixedField (Subgroup.zpowers (σ ^ r)) := by
    have hw' := hw j
    rw [mem_fixedField_zpowers_iff, AlgEquiv.coe_pow] at hw' ⊢
    rw [(Commute.iterate_iterate (f := σ) (g := σ.symm) (fun a => by simp) r k) (w j), hw']
  refine ⟨fun i => ⟨σ.symm^[Fin.rev i] (w (Fin.rev i)), hmem _ _⟩, end_ext_rev_zero (funext ?_)⟩
  intro j
  rw [shiftPowSum_hom_single_rev_zero, Fin.rev_rev]
  exact (RightInverse.iterate σ.apply_symm_apply j) (w j)

/-- **The cyclic presentation of the endomorphisms of `D(s, r)`.** If `σ` fixes `π`, every
endomorphism of `D(s, r)` is uniquely a sum `∑_(i < r) x_i Π ^ i` with each `x_i` in the field
`E_r` fixed by `σ ^ r`. -/
noncomputable def standardBlockShiftPowEquiv (hσπ : σ π = π) :
    (Fin r → fixedField (Subgroup.zpowers (σ ^ r))) ≃ₗ[E] End (standardBlock σ hπ s r) :=
  LinearEquiv.ofBijective (shiftPowSum hσπ) (shiftPowSum_bijective hσπ)

@[simp]
theorem standardBlockShiftPowEquiv_apply (hσπ : σ π = π)
    (x : Fin r → fixedField (Subgroup.zpowers (σ ^ r))) :
    standardBlockShiftPowEquiv (hπ := hπ) (s := s) hσπ x =
      ∑ i, standardBlockDiagonal hπ s r (x i) * standardBlockShift hσπ ^ (i : ℕ) :=
  shiftPowSum_apply hσπ x

/-- The coefficient `x_i` of an endomorphism `f = ∑ x_i Π ^ i` of `D(s, r)` is `σ^(-(r-1-i))`
applied to coordinate `r-1-i` of `f e_(r-1)`. -/
theorem standardBlockShiftPowEquiv_symm_apply_coe (hσπ : σ π = π)
    (f : End (standardBlock σ hπ s r)) (i : Fin r) :
    ((standardBlockShiftPowEquiv hσπ).symm f i : L) =
      σ.symm^[Fin.rev i] (f.asHom.hom (Pi.single (Fin.rev 0) 1) (Fin.rev i)) := by
  have hf : shiftPowSum hσπ ((standardBlockShiftPowEquiv hσπ).symm f) = f :=
    (standardBlockShiftPowEquiv hσπ).apply_symm_apply f
  have h := shiftPowSum_hom_single_rev_zero (hπ := hπ) (s := s) hσπ
    ((standardBlockShiftPowEquiv hσπ).symm f) (Fin.rev i)
  rw [hf, Fin.rev_rev] at h
  rw [h, (LeftInverse.iterate σ.symm_apply_apply _) _]

/-- If `σ` fixes `π`, the endomorphism algebra of `D(s, r)` has dimension `r * [E_r : E]` over
`E`, where `E_r` is the field fixed by `σ ^ r`. -/
theorem finrank_end_standardBlock (hσπ : σ π = π) :
    Module.finrank E (End (standardBlock σ hπ s r)) =
      r * Module.finrank E (fixedField (Subgroup.zpowers (σ ^ r))) := by
  rw [← (standardBlockShiftPowEquiv hσπ).finrank_eq]
  simp [Module.finrank]

end End

end FiniteIsocrystal

end TauCeti
