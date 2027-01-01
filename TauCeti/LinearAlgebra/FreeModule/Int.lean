/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.Index.Inverse
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.ModN
-- Proof-only: torsion modules have rank zero.
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.Algebra.Module.Torsion.Finite
import Mathlib.RingTheory.Int.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.OneAddSmul

/-!
# Homomorphisms of finitely generated abelian groups

An injective `ℤ`-linear map `f : M → N` into a finitely generated abelian group of the same
rank has image of finite index `c`, so `c • y` lies in the image of `f` for every `y : N`.
Dividing by `f` gives a map `g : N → M` such that `f ∘ g` and `g ∘ f` are both multiplication by
`c`: an inverse of `f` up to a nonzero scalar. Over `ℚ` the map `f` becomes invertible with
inverse `c⁻¹ • g`; over `ℤ` an inverse up to a scalar is the best available.

The index of the image of a `ℤ`-linear map between free abelian groups is the absolute value of
the determinant of `f` in any bases of `M` and `N` indexed by the same finite type; a
non-injective `f` has image of infinite index (index `0`) and determinant `0`.

A homomorphism from a free abelian group of finite rank `r` is determined freely by its values on
a basis, so there are `|A| ^ r` homomorphisms to an abelian group `A`. In particular a free
abelian group of rank two has exactly four homomorphisms to `ℤ/2`: given a nonzero `ι` and any
`χ` other than `0` and `ι`, they are `0`, `ι`, `χ` and `χ + ι`. A homomorphism `ℤ × ℤ →+ A` is
the same as its pair of values at `(1, 0)` and `(0, 1)` (`TauCeti.prodIntAddMonoidHomEquiv`).

A subgroup of a finitely generated abelian group, viewed as a `ℤ`-module, is again finitely
generated (`AddSubgroup.finite_int`). On a subgroup `H` of any additive group identified with
`ℤ × ℤ` by `f`, a homomorphism restricts to `φ` exactly when its values on the basis
`f (1, 0)`, `f (0, 1)` match those of `φ` (`AddMonoidHom.domRestrict_eq_iff_of_addEquiv_prod_int`).

## Main results

* `LinearMap.finiteIndex_range_of_injective`: the image of an injective map between finitely
  generated abelian groups of equal rank has finite index.
* `LinearMap.injective_of_finiteIndex_range`: conversely, a map from a finitely generated free
  abelian group to one of equal rank is injective if its image has finite index.
* `LinearMap.finite_quotient_range_toMultiplicative_iff`: the cokernel, written multiplicatively, is
  finite exactly when the image has finite index.
* `LinearMap.exists_comp_eq_nsmul_id_of_injective`: an injective map between finitely generated
  abelian groups of equal rank has an inverse up to multiplication by a nonzero natural
  number.
* `LinearMap.index_range_eq_natAbs_det_toMatrix`: for any `ℤ`-linear map between free abelian
  groups with bases indexed by the same finite type, the index of the image is the absolute value
  of the determinant of its matrix.
* `LinearMap.index_range_eq_natAbs_det`: the image of an endomorphism of a finite free abelian
  group has index equal to the absolute value of its determinant.
* `LinearMap.coprime_index_range_smul_sub_one`: the index of the image of `q • τ - 1` is coprime
  to `q` for every natural number `q` and every such endomorphism `τ`.
* `Submodule.relIndex_toAddSubgroup_eq_natAbs_det_toMatrix`: the index of a sublattice `L' ≤ L`
  with bases indexed by the same finite type is the absolute value of the determinant of the
  coordinates of the basis of `L'` in the basis of `L`.
* `Module.Basis.relIndex_span_int_range_eq_abs_det`: for bases `b` and `c` of a module over an
  ordered commutative ring such that the `ℤ`-span of `c` lies in that of `b`, the index of the
  `ℤ`-span of `c` in that of `b` is the absolute value of the determinant of `c` in the basis `b`.
* `Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det`: the cokernel of a square integer
  matrix `A` has `Nat.card` equal to `|det A|`, which is `0` exactly when the cokernel is
  infinite.
* `Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero`: the cokernel of a square integer matrix
  of nonzero determinant is finite.
* `Module.Basis.card_quotient_span_range_nsmul`: rescaling the vectors of a finite integral basis
  by natural numbers `m k`, the quotient by the span of the `m k • b k` has `Nat.card` equal to
  `∏ k, m k`; by `Module.Basis.finiteIndex_span_range_nsmul` that span has finite index if no
  `m k` vanishes, and by `Module.Basis.finiteIndex_span_range_smul` the same holds for nonzero
  integer weights.
* `LinearIndependent.card_quotient_span_range_nsmul`: rescaling a finite linearly independent
  family `v` by natural numbers `m k` multiplies the `Nat.card` of the quotient by its span by
  `∏ k, m k`; both sides are `0` when one of the quotients is infinite.
* `TauCeti.natCard_addMonoidHom_eq_pow_finrank`: a free abelian group of finite rank `r` has
  `Nat.card A ^ r` homomorphisms to `A`; they are finite in number when `A` is finite
  (`TauCeti.finite_addMonoidHom`).
* `TauCeti.moduleFinite_addMonoidHom`: the homomorphisms from a free abelian group of finite rank
  to a finite `R`-module form a finite `R`-module.
* `TauCeti.forall_addMonoidHom_zmod_apply_eq_zero_iff`: in a free abelian group, the elements on
  which every homomorphism to `ℤ/n` vanishes are the multiples `n • y`.
* `TauCeti.nodup_addMonoidHom_zmod_two`: for a nonzero `ι : G →+ ℤ/2` and a `χ` other than `0`
  and `ι`, the homomorphisms `0`, `ι`, `χ` and `χ + ι` are pairwise distinct.
* `TauCeti.univ_addMonoidHom_zmod_two_eq_of_finrank_eq_two`,
  `TauCeti.addMonoidHom_zmod_two_eq_zero_or_eq_or_eq_or_eq_add_of_finrank_eq_two`: a free abelian
  group of rank two has four homomorphisms to `ℤ/2`, namely `0`, `ι`, `χ` and `χ + ι` for any
  nonzero `ι` and any `χ` other than `0` and `ι`; in particular for every `ι` there is such a `χ`
  (`TauCeti.exists_ne_zero_ne_of_finrank_eq_two`). So a product over them has these four factors
  (`TauCeti.finprod_addMonoidHom_zmod_two_eq_of_finrank_eq_two`), and an element is twice an
  element exactly when `ι` and `χ` vanish there
  (`TauCeti.exists_two_smul_eq_iff_of_finrank_eq_two`).
* `TauCeti.prodIntAddMonoidHomEquiv`: homomorphisms `ℤ × ℤ →+ A` are pairs of elements of `A`.
* `AddMonoidHom.domRestrict_eq_iff_of_addEquiv_prod_int`: when a homomorphism restricts to a
  given one on a subgroup isomorphic to `ℤ × ℤ`, in terms of a basis of the subgroup.
* `AddMonoidHom.ext_of_addEquiv_prod_int`: homomorphisms on a group isomorphic to `ℤ × ℤ` agree
  once they agree on a basis, since their values are given by
  `AddMonoidHom.apply_addEquiv_prod_int`.
* `AddSubgroup.le_of_addEquiv_prod_int`: a subgroup isomorphic to `ℤ × ℤ` lies in another
  subgroup once a basis of it does.
-/

public section

namespace LinearMap

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The image of an injective `ℤ`-linear map into a finitely generated abelian group of the same
rank has finite index. -/
theorem finiteIndex_range_of_injective [Module.Finite ℤ N] {f : M →ₗ[ℤ] N}
    (hf : Function.Injective f) (hrank : Module.finrank ℤ M = Module.finrank ℤ N) :
    (range f).toAddSubgroup.FiniteIndex := by
  have hq := (range f).finrank_quotient_add_finrank
  rw [(finrank_range_of_inj hf).trans hrank] at hq
  have hq0 : Module.finrank ℤ (N ⧸ range f) = 0 := by lia
  have : Finite (N ⧸ range f) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp hq0)
  -- The quotient module is by definition the quotient by the underlying additive subgroup.
  have : Finite (N ⧸ (range f).toAddSubgroup) := ‹Finite (N ⧸ range f)›
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- A `ℤ`-linear map from a finitely generated free abelian group to a finitely generated abelian
group of the same rank is injective if its image has finite index. -/
theorem injective_of_finiteIndex_range [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Finite ℤ N]
    {f : M →ₗ[ℤ] N} (hf : (range f).toAddSubgroup.FiniteIndex)
    (hrank : Module.finrank ℤ M = Module.finrank ℤ N) : Function.Injective f := by
  -- The quotient module is by definition the quotient by the underlying additive subgroup.
  have : Finite (N ⧸ range f) := (range f).toAddSubgroup.finite_quotient_of_finiteIndex
  have h₀ : Module.finrank ℤ (N ⧸ range f) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr Module.isTorsion_of_finite
  have h₁ := (range f).finrank_quotient_add_finrank
  have h₂ := f.finrank_range_add_finrank_ker
  exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by lia))

/-- The cokernel of a `ℤ`-linear map, written multiplicatively as for the characters of
diagonalizable groups, is finite exactly when the image has finite index. -/
theorem finite_quotient_range_toMultiplicative_iff {f : M →ₗ[ℤ] N} :
    Finite (Multiplicative N ⧸ f.toAddMonoidHom.toMultiplicative.range) ↔
      (range f).toAddSubgroup.FiniteIndex := by
  rw [← Subgroup.finiteIndex_iff_finite_quotient, Subgroup.finiteIndex_iff,
    AddSubgroup.finiteIndex_iff, MonoidHom.coe_toMultiplicative_range, AddSubgroup.index_toSubgroup,
    range_toAddSubgroup]

/-- An injective `ℤ`-linear map into a finitely generated abelian group of the same rank
has an inverse up to multiplication by a nonzero natural number `c`. -/
theorem exists_comp_eq_nsmul_id_of_injective [Module.Finite ℤ N] {f : M →ₗ[ℤ] N}
    (hf : Function.Injective f) (hrank : Module.finrank ℤ M = Module.finrank ℤ N) :
    ∃ c : ℕ, c ≠ 0 ∧ ∃ g : N →ₗ[ℤ] M, f ∘ₗ g = c • LinearMap.id ∧ g ∘ₗ f = c • LinearMap.id := by
  have := finiteIndex_range_of_injective hf hrank
  set c := (range f).toAddSubgroup.index
  let g := (f.toAddMonoidHom.indexInverse hf).toIntLinearMap
  refine ⟨c, AddSubgroup.FiniteIndex.index_ne_zero, g, ?_, ?_⟩
  · ext y
    simpa [g, c, LinearMap.range_toAddSubgroup] using f.toAddMonoidHom.apply_indexInverse hf y
  · ext x
    simpa [g, c, LinearMap.range_toAddSubgroup] using f.toAddMonoidHom.indexInverse_apply_apply hf x

/-- **The index of the image of a map is the absolute value of its determinant**: for bases `b` of
`M` and `c` of `N` indexed by the same finite type, the image of a `ℤ`-linear map `f : M → N` has
index `|det (toMatrix b c f)|`. A non-injective `f` has image of infinite index, hence index `0`,
and determinant `0`. -/
theorem index_range_eq_natAbs_det_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ M) (c : Module.Basis ι ℤ N) (f : M →ₗ[ℤ] N) :
    (range f).toAddSubgroup.index = (toMatrix b c f).det.natAbs := by
  by_cases hf : Function.Injective f
  swap
  · -- a non-injective map has vanishing determinant and image of infinite index
    obtain ⟨v, hv, hv0⟩ := (ker f).ne_bot_iff.mp (mt ker_eq_bot.mp hf)
    have hdet : (toMatrix b c f).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun i ↦ b.repr v i, by simpa, ?_⟩
      simpa [toMatrix_mulVec_repr] using hv
    rw [hdet, Int.natAbs_zero, AddSubgroup.index_eq_zero_iff_infinite]
    refine not_finite_iff_infinite.mp fun h ↦ ?_
    have := Module.Finite.of_basis b
    have := Module.Finite.of_basis c
    have := Module.Free.of_basis c
    have := Module.Free.of_basis b
    have h1 := (Submodule.finiteQuotient_iff (range f)).mp h
    have h2 := (ker f).finrank_quotient_add_finrank
    rw [f.quotKerEquivRange.finrank_eq] at h2
    have h3 : 0 < Module.finrank ℤ (ker f) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, by simpa using hv0⟩
    rw [h1, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis c] at h2
    lia
  rw [AddSubgroup.index_eq_natAbs_det c (range f).toAddSubgroup
    (b.map (LinearEquiv.ofInjective f hf)), Module.Basis.det_apply]
  congr 2
  ext i j
  simp only [toMatrix_apply, Module.Basis.toMatrix_apply, Module.Basis.map_apply]
  -- the `j`-th basis vector of the image is `f (b j)`, coerced through `AddSubgroup`
  exact congr(c.repr $(LinearEquiv.ofInjective_apply f (h := hf) (b j)) i)

/-- The index of the image of an endomorphism of a finite free abelian group is the
absolute value of its determinant. -/
theorem index_range_eq_natAbs_det [Module.Free ℤ M] [Module.Finite ℤ M] (f : Module.End ℤ M) :
    (range f).toAddSubgroup.index = f.det.natAbs := by
  let b := Module.Free.chooseBasis ℤ M
  rw [index_range_eq_natAbs_det_toMatrix b b, det_toMatrix]

/-- For any endomorphism `τ` of a finite free abelian group, the index of the image of
`q • τ - 1` is coprime to `q`. Thus every prime dividing `q` is coprime to the index. -/
theorem coprime_index_range_smul_sub_one [Module.Free ℤ M] [Module.Finite ℤ M]
    (τ : Module.End ℤ M) (q : ℕ) :
    q.Coprime (range (q • τ - 1)).toAddSubgroup.index := by
  let b := Module.Free.chooseBasis ℤ M
  let B := toMatrix b b τ
  obtain ⟨Q, hQ⟩ := Matrix.exists_det_one_add_smul_eq (-(q : ℤ)) B
  have h : toMatrix b b (q • τ - 1) = -(1 + (-(q : ℤ)) • B) := by
    rw [map_sub, map_nsmul, toMatrix_one, neg_smul, Nat.cast_smul_eq_nsmul,
      ← sub_eq_add_neg, neg_sub]
  rw [index_range_eq_natAbs_det, ← det_toMatrix b, h, Matrix.det_neg, Int.natAbs_mul,
    Int.natAbs_pow, hQ, neg_mul, ← mul_neg]
  simpa using Int.isCoprime_iff_nat_coprime.mp
    ((isCoprime_one_right : IsCoprime (q : ℤ) 1).add_mul_left_right
      (-(B.trace + -(q : ℤ) * Q)))

end LinearMap

/-- **The index of a sublattice is the absolute value of a determinant**: for submodules `L' ≤ L` of
an abelian group with bases `b'` and `b` indexed by the same finite type, `[L : L']` is the absolute
value of the determinant of the coordinates of `b'` in `b`. -/
theorem Submodule.relIndex_toAddSubgroup_eq_natAbs_det_toMatrix {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommGroup E] {L' L : Submodule ℤ E} (h : L' ≤ L)
    (b' : Module.Basis ι ℤ L') (b : Module.Basis ι ℤ L) :
    L'.toAddSubgroup.relIndex L.toAddSubgroup =
      (b.toMatrix (Submodule.inclusion h ∘ b')).det.natAbs :=
  -- `L'` and `L` are the submodules `L'.toAddSubgroup.toIntSubmodule` and
  -- `L.toAddSubgroup.toIntSubmodule` up to definitional unfolding, so `b'` and `b` are bases of
  -- these. The family `fun i ↦ ⟨b' i, _⟩` in `AddSubgroup.relIndex_eq_natAbs_det` is
  -- `Submodule.inclusion h ∘ b'` by definition.
  (AddSubgroup.relIndex_eq_natAbs_det _ _ h b' b).trans <|
    congrArg Int.natAbs (b.det_apply (Submodule.inclusion h ∘ b'))

open Submodule in
/-- For bases `b` and `c` of a module over an ordered commutative ring, indexed by the same finite
type, such that the `ℤ`-span of `c` lies in that of `b`, the index of the `ℤ`-span of `c` in that of
`b` is the absolute value of the determinant of `c` in the basis `b`. This generalizes Mathlib's
`AddSubgroup.relIndex_eq_abs_det`, which is the case of vector spaces over `ℚ`. -/
theorem Module.Basis.relIndex_span_int_range_eq_abs_det {ι K V : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
    [Module K V] (b c : Module.Basis ι K V)
    (h : span ℤ (Set.range c) ≤ span ℤ (Set.range b)) :
    ((span ℤ (Set.range c)).toAddSubgroup.relIndex (span ℤ (Set.range b)).toAddSubgroup : K) =
      |b.det c| := by
  rw [relIndex_toAddSubgroup_eq_natAbs_det_toMatrix h (c.restrictScalars ℤ) (b.restrictScalars ℤ),
    Nat.cast_natAbs, Int.cast_abs, Int.cast_det, b.det_apply]
  congr 2
  ext i j
  simpa [Module.Basis.toMatrix_apply] using
    b.restrictScalars_repr_apply ℤ (inclusion h (c.restrictScalars ℤ j)) i

/-- **The cokernel of a square integer matrix.** For `A : Matrix ι ι ℤ`, the cokernel
`ℤ^ι ⧸ A ℤ^ι` has `Nat.card` equal to `|det A|`, with no hypothesis on `A`. When `det A ≠ 0` the
cokernel is finite with `|det A|` elements; when `det A = 0` it is infinite
(`LinearMap.infinite_quotient_range_of_det_eq_zero`) and both sides are `0`. For `det A ≠ 0` this
is the case `R = ℤ` of `Matrix.card_quotient_range_mulVecLin_eq_card_quotient_span_det`. -/
theorem Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι ℤ) :
    Nat.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  rw [← Matrix.toLin'_apply']
  -- the quotient module and the quotient group by the underlying subgroup are the same type
  refine (AddSubgroup.index_eq_card _).symm.trans ?_
  simpa [LinearMap.toMatrix_eq_toMatrix'] using
    LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) A.toLin'

/-- The cokernel `ℤ^ι ⧸ A ℤ^ι` of a square integer matrix with `det A ≠ 0` is finite. -/
theorem Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    Finite ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
  Nat.finite_of_card_ne_zero (by
    rw [A.natCard_quotient_range_mulVecLin_eq_natAbs_det]
    exact Int.natAbs_ne_zero.2 hA)

/-! ### Rescaled bases -/

namespace Module.Basis

variable {κ M : Type*} [AddCommGroup M] (b : Basis κ ℤ M) (m : κ → ℕ)

/-- The quotient of `M` by the span of the rescaled basis vectors `m k • b k` has `Nat.card` equal
to `∏ k, m k`. When some `m k` vanishes the quotient is infinite and both sides are `0`. -/
theorem card_quotient_span_range_nsmul [Fintype κ] :
    Nat.card (M ⧸ Submodule.span ℤ (Set.range fun k ↦ m k • b k)) = ∏ k, m k := by
  simp_rw [← natCast_zsmul]
  rw [Nat.card_congr (b.quotientSpanSMulEquiv fun k ↦ (m k : ℤ)).toEquiv, Nat.card_pi]
  simp [Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv]

/-- Rescaling the vectors of a finite integral basis by nonzero integers `a k` gives a family
spanning a subgroup of finite index. -/
theorem finiteIndex_span_range_smul [Finite κ] {a : κ → ℤ} (ha : ∀ k, a k ≠ 0) :
    (Submodule.span ℤ (Set.range fun k ↦ a k • b k)).toAddSubgroup.FiniteIndex := by
  let := Fintype.ofFinite κ
  have (k : κ) : Finite (ℤ ⧸ Ideal.span {a k}) :=
    have : NeZero (a k).natAbs := ⟨Int.natAbs_ne_zero.mpr (ha k)⟩
    Finite.of_equiv _ (Int.quotientSpanEquivZMod (a k)).symm.toEquiv
  have : Finite (M ⧸ Submodule.span ℤ (Set.range fun k ↦ a k • b k)) :=
    Finite.of_equiv _ (b.quotientSpanSMulEquiv a).symm.toEquiv
  exact AddSubgroup.finiteIndex_iff_finite_quotient.mpr this

/-- Rescaling the vectors of a finite integral basis by nonzero natural numbers `m k` gives a
family spanning a subgroup of finite index. -/
theorem finiteIndex_span_range_nsmul [Finite κ] (hm : ∀ k, m k ≠ 0) :
    (Submodule.span ℤ (Set.range fun k ↦ m k • b k)).toAddSubgroup.FiniteIndex := by
  simpa only [natCast_zsmul] using
    b.finiteIndex_span_range_smul fun k ↦ Int.natCast_ne_zero.mpr (hm k)

end Module.Basis

/-- **Rescaling a linearly independent family.** Rescaling a finite linearly independent family
`v` in an abelian group by natural numbers `m k` multiplies the `Nat.card` of the quotient by its
span by `∏ k, m k`. Both sides are `0` when one of the quotients is infinite. -/
theorem LinearIndependent.card_quotient_span_range_nsmul {κ M : Type*} [AddCommGroup M]
    [Fintype κ] {v : κ → M} (hv : LinearIndependent ℤ v) (m : κ → ℕ) :
    Nat.card (M ⧸ Submodule.span ℤ (Set.range fun k ↦ m k • v k)) =
      (∏ k, m k) * Nat.card (M ⧸ Submodule.span ℤ (Set.range v)) := by
  set Q := Submodule.span ℤ (Set.range v)
  set P := Submodule.span ℤ (Set.range fun k ↦ m k • v k)
  have hPQ : P ≤ Q := Submodule.span_le.2 <| by
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- In the basis `b` of `Q` given by `v`, `P` is the span of the rescaled basis vectors.
  let b := Module.Basis.span hv
  have hcomap : P.comap Q.subtype = Submodule.span ℤ (Set.range fun k ↦ m k • b k) := by
    rw [← Submodule.comap_map_eq_of_injective Q.injective_subtype
      (Submodule.span ℤ (Set.range fun k ↦ m k • b k)), Submodule.map_span, ← Set.range_comp]
    have hb : (Q.subtype ∘ fun k ↦ m k • b k) = fun k ↦ m k • v k := by
      ext k
      simp [b, Module.Basis.span_apply]
    rw [hb]
  -- The quotient of `Q` by `P` is the image of `Q` in `M ⧸ P`, by the first isomorphism theorem.
  have hker : LinearMap.ker (P.mkQ ∘ₗ Q.subtype) = P.comap Q.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange : LinearMap.range (P.mkQ ∘ₗ Q.subtype) = Q.map P.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← Submodule.card_quotient_mul_card_quotient Q P hPQ, ← b.card_quotient_span_range_nsmul m,
    ← hcomap]
  congr 1
  exact Nat.card_congr ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((P.mkQ ∘ₗ Q.subtype).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))).toEquiv.symm

namespace TauCeti

/-- A free abelian group of finite rank `r` has `Nat.card A ^ r` additive homomorphisms to an
abelian group `A`, one for each choice of values on a basis. -/
theorem natCard_addMonoidHom_eq_pow_finrank (M A : Type*) [AddCommGroup M] [AddCommGroup A]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    Nat.card (M →+ A) = Nat.card A ^ Module.finrank ℤ M := by
  rw [Nat.card_congr ((addMonoidHomLequivInt ℤ).toEquiv.trans
    ((Module.finBasis ℤ M).constr ℤ).symm.toEquiv), Nat.card_fun, Nat.card_fin]

/-- A free abelian group of finite rank has finitely many homomorphisms to a finite abelian
group. -/
instance finite_addMonoidHom (M A : Type*) [AddCommGroup M] [AddCommGroup A] [Module.Free ℤ M]
    [Module.Finite ℤ M] [Finite A] : Finite (M →+ A) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_addMonoidHom_eq_pow_finrank]
    exact pow_ne_zero _ Nat.card_pos.ne'

/-- For a free abelian group `M` of finite rank and a finite module `N` over a ring `R`, the
additive homomorphisms `M →+ N` form a finite `R`-module. For `R = ℤ` this is Mathlib's
`Module.Finite.addMonoidHom`; for `N = R = ℂ`, it says that the central charges `M →+ ℂ` form a
finite-dimensional complex vector space. -/
instance moduleFinite_addMonoidHom (R M N : Type*) [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R N] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Finite R N] :
    Module.Finite R (M →+ N) :=
  Module.Finite.equiv (addMonoidHomLequivInt R).symm

/-- **Homomorphisms to `ℤ/n` detect multiples of `n`.** In a free abelian group `G`, every
homomorphism `G →+ ℤ/n` vanishes at `g` exactly when `g = n • y` for some `y`: the homomorphisms
from `G / nG`, a free `ℤ/n`-module, to `ℤ/n` separate its points. For a lattice `Λ` and `n = 2`,
the common kernel of the sign characters is `2Λ`. -/
theorem forall_addMonoidHom_zmod_apply_eq_zero_iff {G : Type*} [AddCommGroup G]
    [Module.Free ℤ G] (n : ℕ) [NeZero n] (g : G) :
    (∀ ψ : G →+ ZMod n, ψ g = 0) ↔ ∃ y : G, n • y = g := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : Module.Free (ZMod n) (ModN G n) :=
      .of_basis (ModN.basis (Module.Free.chooseBasis ℤ G))
    have h0 : ModN.mkQ n g = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod n) _).1 fun φ ↦
      h (φ.toAddMonoidHom.comp (ModN.mkQ n))
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact ⟨y, by simpa using hy⟩
  · rintro ⟨y, rfl⟩ ψ
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

/-- For a nonzero homomorphism `ι` to `ℤ/2` and a `χ` other than `0` and `ι`, the homomorphisms
`0`, `ι`, `χ` and `χ + ι` are pairwise distinct. -/
theorem nodup_addMonoidHom_zmod_two {G : Type*} [AddCommGroup G] {ι χ : G →+ ZMod 2}
    (hι : ι ≠ 0) (hχ₀ : χ ≠ 0) (hχι : χ ≠ ι) : [0, ι, χ, χ + ι].Nodup := by
  simp [add_eq_zero_iff_eq_of_charTwo (ZMod 2), hι, hχ₀, hχι, hχι.symm,
    eq_comm (a := (0 : G →+ ZMod 2))]

/-- The homomorphisms `ℤ × ℤ →+ A` correspond to the pairs of elements of `A`: the pair `q` gives
`p ↦ p.1 • q.1 + p.2 • q.2`, whose values at `(1, 0)` and `(0, 1)` are `q.1` and `q.2`. -/
def prodIntAddMonoidHomEquiv (A : Type*) [AddCommGroup A] : A × A ≃+ (ℤ × ℤ →+ A) where
  toFun q := (zmultiplesHom A q.1).coprod (zmultiplesHom A q.2)
  invFun χ := (χ (1, 0), χ (0, 1))
  left_inv q := by simp
  right_inv χ := by
    ext p
    simp only [AddMonoidHom.coprod_apply, zmultiplesHom_apply]
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    simp
  map_add' q q' := by
    ext p
    simp only [AddMonoidHom.coprod_apply, zmultiplesHom_apply, Prod.fst_add, Prod.snd_add,
      smul_add, add_apply]
    abel

@[simp]
theorem prodIntAddMonoidHomEquiv_apply {A : Type*} [AddCommGroup A] (q : A × A) (p : ℤ × ℤ) :
    prodIntAddMonoidHomEquiv A q p = p.1 • q.1 + p.2 • q.2 := by
  simp [prodIntAddMonoidHomEquiv]

@[simp]
theorem prodIntAddMonoidHomEquiv_symm_apply {A : Type*} [AddCommGroup A] (χ : ℤ × ℤ →+ A) :
    (prodIntAddMonoidHomEquiv A).symm χ = (χ (1, 0), χ (0, 1)) := (rfl)

section RankTwo

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]

/-- A lattice of rank two, such as `H₁` of a torus, has four homomorphisms to `ℤ/2`. -/
theorem natCard_addMonoidHom_zmod_two_of_finrank_eq_two (h : Module.finrank ℤ Λ = 2) :
    Nat.card (Λ →+ ZMod 2) = 4 := by
  have : Module.Finite ℤ Λ := Module.finite_of_finrank_eq_succ h
  rw [natCard_addMonoidHom_eq_pow_finrank, h, Nat.card_zmod]
  norm_num

/-- On a lattice of rank two, the homomorphisms to `ℤ/2` are `0`, `ι`, `χ` and `χ + ι` for a
nonzero `ι` and a `χ` other than `0` and `ι`. -/
theorem univ_addMonoidHom_zmod_two_eq_of_finrank_eq_two [Fintype (Λ →+ ZMod 2)]
    [DecidableEq (Λ →+ ZMod 2)] (h : Module.finrank ℤ Λ = 2) {ι χ : Λ →+ ZMod 2} (hι : ι ≠ 0)
    (hχ₀ : χ ≠ 0) (hχι : χ ≠ ι) :
    (Finset.univ : Finset (Λ →+ ZMod 2)) = {0, ι, χ, χ + ι} := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [← Nat.card_eq_fintype_card, natCard_addMonoidHom_zmod_two_of_finrank_eq_two h]
  simpa using List.toFinset_card_of_nodup (nodup_addMonoidHom_zmod_two hι hχ₀ hχι)

/-- On a lattice of rank two, if `ι` is a nonzero homomorphism to `ℤ/2` and `χ` is neither `0`
nor `ι`, every homomorphism to `ℤ/2` is `0`, `ι`, `χ` or `χ + ι`. -/
theorem addMonoidHom_zmod_two_eq_zero_or_eq_or_eq_or_eq_add_of_finrank_eq_two
    (h : Module.finrank ℤ Λ = 2) {ι χ : Λ →+ ZMod 2} (hι : ι ≠ 0) (hχ₀ : χ ≠ 0) (hχι : χ ≠ ι)
    (ψ : Λ →+ ZMod 2) : ψ = 0 ∨ ψ = ι ∨ ψ = χ ∨ ψ = χ + ι := by
  classical
  have : Module.Finite ℤ Λ := Module.finite_of_finrank_eq_succ h
  let _ := Fintype.ofFinite (Λ →+ ZMod 2)
  simpa [univ_addMonoidHom_zmod_two_eq_of_finrank_eq_two h hι hχ₀ hχι] using Finset.mem_univ ψ

/-- A lattice of rank two has, for every homomorphism `ι` to `ℤ/2`, a homomorphism to `ℤ/2` other
than `0` and `ι`, since it has four of them. -/
theorem exists_ne_zero_ne_of_finrank_eq_two (h : Module.finrank ℤ Λ = 2) (ι : Λ →+ ZMod 2) :
    ∃ χ : Λ →+ ZMod 2, χ ≠ 0 ∧ χ ≠ ι := by
  classical
  have : Module.Finite ℤ Λ := Module.finite_of_finrank_eq_succ h
  let _ := Fintype.ofFinite (Λ →+ ZMod 2)
  by_contra! hne
  have hle : (Finset.univ : Finset (Λ →+ ZMod 2)) ⊆ {0, ι} := fun χ _ ↦ by
    rcases eq_or_ne χ 0 with rfl | hχ
    · simp
    · simp [hne χ hχ]
  have := (Finset.card_le_card hle).trans Finset.card_le_two
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
    natCard_addMonoidHom_zmod_two_of_finrank_eq_two h] at this
  omega

/-- **The product over the homomorphisms to `ℤ/2` of a lattice of rank two.** If `ι` is a nonzero
homomorphism to `ℤ/2` and `χ` is neither `0` nor `ι`, a product over all homomorphisms to `ℤ/2` is
the product of the four factors at `0`, `ι`, `χ` and `χ + ι`. -/
theorem finprod_addMonoidHom_zmod_two_eq_of_finrank_eq_two {M : Type*} [CommMonoid M]
    (h : Module.finrank ℤ Λ = 2) {ι χ : Λ →+ ZMod 2} (hι : ι ≠ 0) (hχ₀ : χ ≠ 0) (hχι : χ ≠ ι)
    (f : (Λ →+ ZMod 2) → M) : ∏ᶠ ψ, f ψ = f 0 * f ι * f χ * f (χ + ι) := by
  classical
  have : Module.Finite ℤ Λ := Module.finite_of_finrank_eq_succ h
  let _ := Fintype.ofFinite (Λ →+ ZMod 2)
  rw [finprod_eq_prod_of_fintype, univ_addMonoidHom_zmod_two_eq_of_finrank_eq_two h hι hχ₀ hχι]
  simpa [mul_assoc] using List.prod_toFinset f (nodup_addMonoidHom_zmod_two hι hχ₀ hχι)

/-- **Multiples of two in a lattice of rank two.** If `ι` is a nonzero homomorphism to `ℤ/2` and
`χ` is neither `0` nor `ι`, an element `v` is twice an element exactly when `ι` and `χ` vanish at
`v`: then so do `0` and `χ + ι`, which are all the homomorphisms to `ℤ/2`. -/
theorem exists_two_smul_eq_iff_of_finrank_eq_two (h : Module.finrank ℤ Λ = 2)
    {ι χ : Λ →+ ZMod 2} (hι : ι ≠ 0) (hχ₀ : χ ≠ 0) (hχι : χ ≠ ι) (v : Λ) :
    (∃ y : Λ, 2 • y = v) ↔ ι v = 0 ∧ χ v = 0 := by
  rw [← forall_addMonoidHom_zmod_apply_eq_zero_iff]
  refine ⟨fun hv ↦ ⟨hv ι, hv χ⟩, fun hv ψ ↦ ?_⟩
  rcases addMonoidHom_zmod_two_eq_zero_or_eq_or_eq_or_eq_add_of_finrank_eq_two h hι hχ₀ hχι ψ with
    rfl | rfl | rfl | rfl <;> simp [hv]

end RankTwo

end TauCeti

/-- A subgroup of a finitely generated abelian group is finitely generated. -/
instance AddSubgroup.finite_int {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (H : AddSubgroup M) : Module.Finite ℤ H :=
  inferInstanceAs (Module.Finite ℤ H.toIntSubmodule)

/-- On a group `G` identified with `ℤ × ℤ` by `f`, a homomorphism `χ` takes the value
`m • χ (f (1, 0)) + n • χ (f (0, 1))` at `f (m, n)`. -/
theorem AddMonoidHom.apply_addEquiv_prod_int {G A : Type*} [AddGroup G] [AddGroup A]
    (χ : G →+ A) (f : ℤ × ℤ ≃+ G) (m n : ℤ) :
    χ (f (m, n)) = m • χ (f (1, 0)) + n • χ (f (0, 1)) := by
  have hmn : ((m, n) : ℤ × ℤ) = m • (1, 0) + n • (0, 1) := by ext <;> simp
  rw [hmn]
  simp only [map_add, map_zsmul]

/-- A subgroup `H` of `G` identified with `ℤ × ℤ` by `e` lies in a subgroup `K` once its basis
`e (1, 0)`, `e (0, 1)` does. -/
theorem AddSubgroup.le_of_addEquiv_prod_int {G : Type*} [AddGroup G] {H K : AddSubgroup G}
    (e : ℤ × ℤ ≃+ H) (h₁ : (e (1, 0) : G) ∈ K) (h₂ : (e (0, 1) : G) ∈ K) : H ≤ K := by
  intro x hx
  obtain ⟨⟨m, n⟩, he⟩ := e.surjective ⟨x, hx⟩
  have h := H.subtype.apply_addEquiv_prod_int e m n
  rw [he, AddSubgroup.subtype_apply, AddSubgroup.subtype_apply, AddSubgroup.subtype_apply] at h
  change ((⟨x, hx⟩ : H) : G) ∈ K
  rw [h]
  exact add_mem (zsmul_mem h₁ _) (zsmul_mem h₂ _)

/-- On a group `G` identified with `ℤ × ℤ` by `f`, two homomorphisms agree once they agree on the
basis `f (1, 0)`, `f (0, 1)`. -/
theorem AddMonoidHom.ext_of_addEquiv_prod_int {G A : Type*} [AddGroup G] [AddGroup A]
    (f : ℤ × ℤ ≃+ G) {χ φ : G →+ A} (h₁ : χ (f (1, 0)) = φ (f (1, 0)))
    (h₂ : χ (f (0, 1)) = φ (f (0, 1))) : χ = φ := by
  ext x
  obtain ⟨⟨m, n⟩, rfl⟩ := f.surjective x
  rw [χ.apply_addEquiv_prod_int, φ.apply_addEquiv_prod_int, h₁, h₂]

/-- On a subgroup `H` of `G` identified with `ℤ × ℤ` by `f`, a homomorphism `χ` restricts
to `φ` exactly when `χ` and `φ` agree on the basis `f (1, 0)`, `f (0, 1)` of `H`. -/
theorem AddMonoidHom.domRestrict_eq_iff_of_addEquiv_prod_int {G A : Type*} [AddGroup G]
    [AddCommGroup A] (χ : G →+ A) {H : AddSubgroup G} (f : ℤ × ℤ ≃+ H) {φ : H →+ A} :
    χ.domRestrict H = φ ↔
      χ (f (1, 0)) = φ (f (1, 0)) ∧ χ (f (0, 1)) = φ (f (0, 1)) :=
  ⟨fun h ↦ ⟨by simp [← h], by simp [← h]⟩, fun ⟨h₁, h₂⟩ ↦
    AddMonoidHom.ext_of_addEquiv_prod_int f h₁ h₂⟩
