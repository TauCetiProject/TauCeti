/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.RingTheory.Nilpotent.QuadraticSplitting
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# The companion operator of a quadratic with operator coefficients

For endomorphisms `T` and `U` of a module `M`, the companion operator
`C (x, y) = (T x + U y, -x)` on `M × M` is the block operator `[[T, U], [-1, 0]]`. It is a root
of the quadratic `X² - T X + U` with coefficients acting diagonally on `M × M`:
`C² = diag(T) ∘ C - diag(U)`, with `diag(T)` applied after `C`; in this order no commutation
between `T` and `U` is needed. The operator `C` is invertible exactly when `U` is, the inverse
being `(x, y) ↦ (-y, U⁻¹ x + U⁻¹ (T y))`, again with no commutation hypothesis.

Its eigenvectors are graphs: for an invertible endomorphism `ξ`, the vectors `z` with
`C z = (ξ z.1, ξ z.2)` are those of the form `(f, -ξ⁻¹ f)` with `T f = ξ f + U (ξ⁻¹ f)`. When the
quadratic splits as `(X - a)(X - b)` with commuting `a` and `b`, the companion operator satisfies
`(C - diag(a)) (C - diag(b)) = 0`, the root kernel `ker (C - diag(a))` consists of the vectors
`(-a y, y)`, which is the graph `{(f, -a⁻¹ f)}` when `a` is invertible, and `M × M` is the direct
sum of the two root kernels when `a - b` is invertible. Such a splitting exists whenever `T` and
`U` commute and the quadratic splits modulo nilpotents with roots whose difference is a unit
(`TauCeti.exists_mem_adjoin_add_eq_and_mul_eq_of_isNilpotent`), for instance on a common
generalized eigenspace of `T` and `U`.

This is the operator through which Boxer, Calegari, Gee and Pilloni double ordinary forms of
weight two on Hilbert–Siegel varieties: with `T` the Klingen operator and `U` the second `U`
operator at a place above `p`, the doubling map `(f, g) ↦ f + Z g` intertwines `C` with the
Iwahori operator, and the eigenvector description above turns an eigenvector of `C` in the kernel
of the doubling map into an eigenform `f` with `T f = ξ f + ξ⁻¹ U f`. On a generalized
eigenspace where `T` and `U` reduce to `α + β` and `α β` with `α - β` a unit, the splitting into the
graphs of the two lifted roots is the source of the two ordinary refinements of an ordinary form.

The last part of the file isolates the linear algebra of that doubling map. The source and the
target of the doubling map are different spaces (global sections and sections over an open), so it
is set up with a linear map `r : M → N` (restriction), endomorphisms `T`, `U` of `M` and `A`
(the Iwahori operator), `Z` of `N`, related by `r ∘ T = (A + Z) ∘ r` and `r ∘ U = (A Z) ∘ r`. The
doubling map is then `Δ = r.coprod (Z ∘ₗ r) : (f, g) ↦ r f + Z (r g)`. It satisfies
`Δ ∘ C = A ∘ Δ`, it carries a root kernel `ker (C - diag(S))` into `ker (A - S')` for an `S'`
with `r ∘ S = S' ∘ r` commuting with `Z`, and on the graph `{(f, -ξ⁻¹ f)}` of a root `ξ` with
cofactor `b` (so `U = b ξ`) it satisfies `A (Δ (f, -ξ⁻¹ f)) = A (r f) - r (b f)`, so that for
invertible `A` it is `f ↦ r f - A⁻¹ (r (b f))`.
Over an algebraically closed field, for finite-dimensional `M`, if `T` and `U` commute, `U` is
injective and `A` and `Z` commute, a nonzero vector in its kernel produces, through a common
eigenvector of `C` and `diag(U)`, a nonzero `f` and scalars `α`, `β` with `α β ≠ 0`,
`T f = (α + β) f`, `U f = α β f` and `A (r f) = α (r f)`. So, under the same hypotheses, `Δ` is
injective as soon as no such simultaneous eigenvector exists, which is how Boxer, Calegari, Gee
and Pilloni deduce the injectivity of doubling from the absence of such eigenforms.

## Main declarations

* `Module.End.quadraticCompanion T U`: the operator `(x, y) ↦ (T x + U y, -x)` on `M × M`.
* `Module.End.quadraticCompanion_sq`: `C² = diag(T) ∘ C - diag(U)`.
* `Module.End.commute_prodMap_quadraticCompanion_iff`: `diag(S)` commutes with `C` exactly when
  `S` commutes with `T` and `U`.
* `Module.End.quadraticCompanion_sub_prodMap_mul_sub_prodMap`: if `a + b = T`, `a b = U` and
  `a`, `b` commute, then `(C - diag(a)) (C - diag(b)) = 0`.
* `Module.End.ker_quadraticCompanion_sub_prodMap`: if `a + b = T`, `a b = U` and `a`, `b` commute,
  then `ker (C - diag(a))` is the set of vectors `(-a y, y)`.
* `Module.End.ker_quadraticCompanion_sub_prodMap_eq_graph`: for invertible `a` it is the graph
  `{(f, -a⁻¹ f)}`.
* `Module.End.isCompl_ker_quadraticCompanion_sub_prodMap`: if moreover `a - b` is invertible,
  `M × M` is the direct sum of `ker (C - diag(a))` and `ker (C - diag(b))`.
* `Module.End.exists_isCompl_ker_quadraticCompanion_sub_prodMap_of_isNilpotent`: if `T` and `U`
  commute, `α - β` is a unit, and `T - (α + β)` and `U - α β` are nilpotent, the quadratic splits
  as `(X - a)(X - b)` with `a ≡ α`, `b ≡ β` modulo nilpotents, and `M × M` is the direct sum of
  the two root kernels.
* `Module.End.quadraticCompanionUnit`: for a unit `U`, the companion operator as a unit, with
  inverse `(x, y) ↦ (-y, U⁻¹ x + U⁻¹ (T y))`.
* `Module.End.isUnit_quadraticCompanion_iff`: `C` is invertible exactly when `U` is.
* `Module.End.quadraticCompanion_apply_eq_prodMap_apply_iff`: the eigenvectors of `C` for an
  invertible endomorphism `ξ` are the graphs `(f, -ξ⁻¹ f)` with `T f = ξ f + U (ξ⁻¹ f)`.
* `Module.End.mem_eigenspace_quadraticCompanion_iff`: the eigenvectors of `C` for an invertible
  scalar `ξ` are the graphs `(f, -ξ⁻¹ f)` with `T f = ξ f + ξ⁻¹ U f`.
* `Module.End.coprod_comp_quadraticCompanion`: the doubling map `Δ` satisfies `Δ ∘ C = A ∘ Δ`.
* `Module.End.map_ker_quadraticCompanion_sub_prodMap_le`: if `r ∘ T = (A + Z) ∘ r`,
  `r ∘ U = (A Z) ∘ r`, `r ∘ S = S' ∘ r` and `S'` commutes with `Z`, then `Δ` carries
  `ker (C - diag(S))` into `ker (A - S')`.
* `Module.End.apply_coprod_apply_neg_inv_apply`: if `r ∘ U = (A Z) ∘ r` and `U = b ξ` with `ξ`
  invertible, then `A (Δ (f, -ξ⁻¹ f)) = A (r f) - r (b f)` on the graph `{(f, -ξ⁻¹ f)}`.
* `Module.End.coprod_apply_neg_inv_apply`: if moreover `A` is invertible, the doubling map is
  `f ↦ r f - A⁻¹ (r (b f))` on that graph.
* `Module.End.exists_eigenvector_of_not_coprod_injective`: for `M` finite-dimensional over an
  algebraically closed field, `T` and `U` commuting, `U` injective, and `A` and `Z` commuting,
  with `r ∘ T = (A + Z) ∘ r` and `r ∘ U = (A Z) ∘ r`, a nonzero kernel vector of `Δ` gives a
  nonzero `f` with `T f = (α + β) f`, `U f = α β f`, `A (r f) = α (r f)` and `α β ≠ 0`.
* `Module.End.coprod_injective_of_forall_eq_zero`: under the same hypotheses, if no such `f`
  exists, `Δ` is injective.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Abelian surfaces over totally real fields are
  potentially modular*, Publ. Math. IHÉS 134 (2021): the matrix before Lemma 5.8.2 (p. 133) and
  its inverse in the proof of Lemma 5.8.3 (pp. 133–134), the proof of Theorem 5.8.6 (p. 135) for
  the doubling map, and Remark 5.8.7 (p. 135) for the splitting into two graphs.
-/

public section

namespace Module.End

open LinearMap

section Semiring

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- The companion operator `(x, y) ↦ (T x + U y, -x)` of the quadratic `X² - T X + U` on `M × M`,
the block operator `[[T, U], [-1, 0]]`. -/
def quadraticCompanion (T U : Module.End R M) : Module.End R (M × M) :=
  (T.coprod U).prod (-LinearMap.fst R M M)

/-- The companion operator sends `(x, y)` to `(T x + U y, -x)`. -/
@[simp]
theorem quadraticCompanion_apply (T U : Module.End R M) (z : M × M) :
    quadraticCompanion T U z = (T z.1 + U z.2, -z.1) :=
  (rfl)

/-- **The quadratic relation of the companion operator.** `C² = diag(T) ∘ C - diag(U)`, that is
`C² - diag(T) ∘ C + diag(U) = 0`. No commutation between `T` and `U` is needed in this order of
composition. -/
theorem quadraticCompanion_sq (T U : Module.End R M) :
    quadraticCompanion T U ^ 2 = T.prodMap T * quadraticCompanion T U - U.prodMap U := by
  ext z <;> simp [sq, sub_eq_add_neg]

/-- A diagonal operator `diag(S)` commutes with the companion operator of `T` and `U` exactly
when `S` commutes with both `T` and `U`. -/
theorem commute_prodMap_quadraticCompanion_iff {S T U : Module.End R M} :
    Commute (S.prodMap S) (quadraticCompanion T U) ↔ Commute S T ∧ Commute S U := by
  constructor
  · intro h
    refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
    · simpa using congr_arg Prod.fst (LinearMap.congr_fun h.eq (x, 0))
    · simpa using congr_arg Prod.fst (LinearMap.congr_fun h.eq (0, y))
  · rintro ⟨hT, hU⟩
    have hT' : ∀ x, S (T x) = T (S x) := LinearMap.congr_fun hT.eq
    have hU' : ∀ x, S (U x) = U (S x) := LinearMap.congr_fun hU.eq
    ext z <;> simp [hT', hU']

/-- **Factorization of the quadratic relation.** If the quadratic `X² - T X + U` splits as
`(X - a)(X - b)` with `a` and `b` commuting, then `(C - diag(a)) (C - diag(b)) = 0`. -/
theorem quadraticCompanion_sub_prodMap_mul_sub_prodMap {T U a b : Module.End R M}
    (hab : Commute a b) (hT : a + b = T) (hU : a * b = U) :
    (quadraticCompanion T U - a.prodMap a) * (quadraticCompanion T U - b.prodMap b) = 0 := by
  subst hT hU
  have hb : Commute (b.prodMap b) (quadraticCompanion (a + b) (a * b)) :=
    commute_prodMap_quadraticCompanion_iff.2
      ⟨hab.symm.add_right (Commute.refl b), hab.symm.mul_right (Commute.refl b)⟩
  rw [sub_mul, mul_sub, mul_sub, ← hb.eq, prodMap_mul, ← sq, quadraticCompanion_sq, prodMap_add,
    add_mul]
  abel

/-- **Root kernels of the companion operator.** If `T = a + b` and `U = a b` with `a` and `b`
commuting, the vectors `z` with `C z = (a z.1, a z.2)` are exactly the vectors `(-a y, y)`. -/
theorem ker_quadraticCompanion_sub_prodMap {T U a b : Module.End R M} (hab : Commute a b)
    (hT : a + b = T) (hU : a * b = U) :
    ker (quadraticCompanion T U - a.prodMap a) = range ((-a).prod LinearMap.id) := by
  subst hT hU
  have hab' : ∀ y, a (b y) = b (a y) := LinearMap.congr_fun hab.eq
  ext ⟨x, y⟩
  simp only [mem_ker, mem_range, LinearMap.prod_apply, Function.prod_apply, Prod.ext_iff,
    LinearMap.sub_apply, quadraticCompanion_apply, prodMap_apply, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_zero, Prod.snd_zero, LinearMap.neg_apply, id_apply]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨y, (neg_eq_iff_eq_neg.1 (sub_eq_zero.1 h)).symm, rfl⟩
  · rintro ⟨y, rfl, rfl⟩
    simp only [LinearMap.add_apply, mul_apply_eq_comp, map_neg, hab', neg_neg, sub_self, and_true]
    abel

/-- **Root kernels of the companion operator are graphs.** If `T = ξ + b` and `U = ξ b` with `ξ`
invertible and commuting with `b`, the vectors `z` with `C z = (ξ z.1, ξ z.2)` form the graph
`{(f, -ξ⁻¹ f)}`. -/
theorem ker_quadraticCompanion_sub_prodMap_eq_graph {T U b : Module.End R M}
    (ξ : (Module.End R M)ˣ) (hξb : Commute (ξ : Module.End R M) b) (hT : ξ + b = T)
    (hU : ξ * b = U) :
    ker (quadraticCompanion T U - (ξ : Module.End R M).prodMap ξ) =
      graph (-(↑ξ⁻¹ : Module.End R M)) := by
  rw [ker_quadraticCompanion_sub_prodMap hξb hT hU]
  ext ⟨x, y⟩
  simp only [mem_range, LinearMap.prod_apply, Function.prod_apply, Prod.ext_iff, mem_graph_iff,
    LinearMap.neg_apply, id_apply]
  constructor
  · rintro ⟨y, rfl, rfl⟩
    simp
  · rintro rfl
    exact ⟨_, by simp, rfl⟩

/-- **The companion operator splits along distinct roots.** If `T = a + b` and `U = a b` with `a`
and `b` commuting and `a - b` invertible, then `M × M` is the direct sum of the two root kernels
`ker (C - diag(a))` and `ker (C - diag(b))`. -/
theorem isCompl_ker_quadraticCompanion_sub_prodMap {T U a b : Module.End R M}
    (hab : Commute a b) (hT : a + b = T) (hU : a * b = U) (hunit : IsUnit (a - b)) :
    IsCompl (ker (quadraticCompanion T U - a.prodMap a))
      (ker (quadraticCompanion T U - b.prodMap b)) := by
  rw [ker_quadraticCompanion_sub_prodMap hab hT hU,
    ker_quadraticCompanion_sub_prodMap hab.symm (by rw [add_comm, hT]) (by rw [← hab.eq, hU])]
  rw [Module.End.isUnit_iff] at hunit
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun ⟨x, y⟩ _ ↦ ?_)⟩
  · rintro _ ⟨y, rfl⟩ ⟨y', hy'⟩
    simp only [LinearMap.prod_apply, Function.prod_apply, Prod.ext_iff, LinearMap.neg_apply,
      id_apply, neg_inj] at hy'
    obtain ⟨hy, rfl⟩ := hy'
    have : (a - b) y' = 0 := by rw [LinearMap.sub_apply, hy, sub_self]
    simp [hunit.1 (this.trans (map_zero _).symm)]
  · obtain ⟨v, hv⟩ := hunit.2 (x + b y)
    rw [LinearMap.sub_apply] at hv
    refine Submodule.mem_sup.2 ⟨_, ⟨-v, rfl⟩, _, ⟨y + v, rfl⟩, ?_⟩
    simp only [LinearMap.prod_apply, Function.prod_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, LinearMap.neg_apply, id_apply, map_neg, map_add, neg_neg]
    constructor
    · rw [show x = a v - b v - b y by rw [hv]; abel]
      abel
    · abel

/-- For a unit `U`, the companion operator of `T` and `U` as a unit of `Module.End R (M × M)`, with
inverse `(x, y) ↦ (-y, U⁻¹ x + U⁻¹ (T y))`. -/
def quadraticCompanionUnit (T : Module.End R M) (U : (Module.End R M)ˣ) :
    (Module.End R (M × M))ˣ where
  val := quadraticCompanion T U
  inv := (-LinearMap.snd R M M).prod (↑U⁻¹ ∘ₗ (LinearMap.fst R M M + T ∘ₗ LinearMap.snd R M M))
  val_inv := by ext z <;> simp
  inv_val := by ext z <;> simp

/-- The underlying endomorphism of `quadraticCompanionUnit T U` is the companion operator. -/
@[simp]
theorem coe_quadraticCompanionUnit (T : Module.End R M) (U : (Module.End R M)ˣ) :
    (quadraticCompanionUnit T U : Module.End R (M × M)) = quadraticCompanion T U :=
  (rfl)

/-- The inverse of the companion operator sends `(x, y)` to `(-y, U⁻¹ x + U⁻¹ (T y))`. -/
@[simp]
theorem quadraticCompanionUnit_inv_apply (T : Module.End R M) (U : (Module.End R M)ˣ)
    (z : M × M) :
    (↑(quadraticCompanionUnit T U)⁻¹ : Module.End R (M × M)) z =
      (-z.2, (↑U⁻¹ : Module.End R M) z.1 + (↑U⁻¹ : Module.End R M) (T z.2)) := by
  simp [quadraticCompanionUnit]

/-- The companion operator of `T` and `U` is invertible exactly when `U` is. -/
theorem isUnit_quadraticCompanion_iff {T U : Module.End R M} :
    IsUnit (quadraticCompanion T U) ↔ IsUnit U := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨quadraticCompanionUnit T h.unit, by simp⟩⟩
  rw [Module.End.isUnit_iff] at h ⊢
  refine ⟨fun y y' hy ↦ ?_, fun z ↦ ?_⟩
  · simpa using h.1 (a₁ := (0, y)) (a₂ := (0, y')) (by simp [hy])
  · obtain ⟨⟨x, y⟩, hxy⟩ := h.2 (z, 0)
    simp only [quadraticCompanion_apply, Prod.mk.injEq, neg_eq_zero] at hxy
    exact ⟨y, by simpa [hxy.2] using hxy.1⟩

/-- **Eigenvectors of the companion operator are graphs.** For an invertible endomorphism `ξ` of
`M`, `C z = (ξ z.1, ξ z.2)` exactly when `z = (f, -ξ⁻¹ f)` with `T f = ξ f + U (ξ⁻¹ f)`. -/
theorem quadraticCompanion_apply_eq_prodMap_apply_iff {T U : Module.End R M}
    (ξ : (Module.End R M)ˣ) (z : M × M) :
    quadraticCompanion T U z = (ξ : Module.End R M).prodMap ξ z ↔
      z.2 = -(↑ξ⁻¹ : Module.End R M) z.1 ∧
        T z.1 = (ξ : Module.End R M) z.1 + U ((↑ξ⁻¹ : Module.End R M) z.1) := by
  obtain ⟨f, g⟩ := z
  simp only [quadraticCompanion_apply, prodMap_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hg : g = -(↑ξ⁻¹ : Module.End R M) f := by
      rw [← map_neg (↑ξ⁻¹ : Module.End R M) f, h₂, units_inv_apply_apply]
    refine ⟨hg, ?_⟩
    rw [hg, map_neg] at h₁
    rw [← h₁]
    abel
  · rintro ⟨hg, hT⟩
    refine ⟨?_, by rw [hg, map_neg, units_apply_inv_apply]⟩
    rw [hT, hg, map_neg]
    abel

end Semiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Eigenvectors of the companion operator for a scalar.** For a unit `ξ` of a commutative ring,
`z` is a `ξ`-eigenvector of `C` exactly when `z = (f, -ξ⁻¹ f)` with `T f = ξ f + ξ⁻¹ U f`. -/
theorem mem_eigenspace_quadraticCompanion_iff {T U : Module.End R M} (ξ : Rˣ) (z : M × M) :
    z ∈ (quadraticCompanion T U).eigenspace (ξ : R) ↔
      z.2 = -(((ξ⁻¹ : Rˣ) : R) • z.1) ∧ T z.1 = (ξ : R) • z.1 + ((ξ⁻¹ : Rˣ) : R) • U z.1 := by
  let ξ' : (Module.End R M)ˣ :=
    ⟨(ξ : R) • 1, ((ξ⁻¹ : Rˣ) : R) • 1, by simp [smul_smul], by simp [smul_smul]⟩
  have h := quadraticCompanion_apply_eq_prodMap_apply_iff (T := T) (U := U) ξ' z
  simp only [ξ', Units.inv_mk, Units.val_mk, prodMap_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_smul] at h
  rw [Module.End.mem_eigenspace_iff, Prod.smul_def, h]

/-- **The companion operator of a residually split quadratic.** Let `T` and `U` be commuting
endomorphisms such that `T - (α + β)` and `U - α β` are nilpotent, for scalars `α` and `β` with
`α - β` a unit, as on a common generalized eigenspace. Then `T = a + b` and `U = a b` for some
`a ≡ α` and `b ≡ β` modulo nilpotents in the subalgebra generated by `T` and `U`, and `M × M` is
the direct sum of the root kernels `ker (C - diag(a))` and `ker (C - diag(b))`. -/
theorem exists_isCompl_ker_quadraticCompanion_sub_prodMap_of_isNilpotent {T U : Module.End R M}
    (hTU : Commute T U) {α β : R} (hαβ : IsUnit (α - β))
    (hT : IsNilpotent (T - algebraMap R (Module.End R M) (α + β)))
    (hU : IsNilpotent (U - algebraMap R (Module.End R M) (α * β))) :
    ∃ a ∈ Algebra.adjoin R {T, U}, ∃ b ∈ Algebra.adjoin R {T, U}, a + b = T ∧ a * b = U ∧
      IsNilpotent (a - algebraMap R (Module.End R M) α) ∧
      IsNilpotent (b - algebraMap R (Module.End R M) β) ∧
      IsCompl (ker (quadraticCompanion T U - a.prodMap a))
        (ker (quadraticCompanion T U - b.prodMap b)) := by
  obtain ⟨a, ha, b, hb, hab, hab', hα, hβ⟩ :=
    TauCeti.exists_mem_adjoin_add_eq_and_mul_eq_of_isNilpotent hTU hαβ hT hU
  have hTa : Commute T a := Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha <| by
    simp [hTU]
  have hcomm : Commute a b := by
    rw [show b = T - a by rw [← hab]; abel]
    exact hTa.symm.sub_right (Commute.refl a)
  -- `a - b` is the unit `α - β` plus a nilpotent element commuting with it.
  have hnil : IsNilpotent
      ((a - algebraMap R (Module.End R M) α) - (b - algebraMap R (Module.End R M) β)) :=
    Commute.isNilpotent_sub (((hcomm.sub_right (Algebra.commute_algebraMap_right β a)).sub_left
      (Algebra.commute_algebraMap_left α _))) hα hβ
  have hunit : IsUnit (a - b) := by
    rw [show a - b = algebraMap R (Module.End R M) (α - β) +
        ((a - algebraMap R (Module.End R M) α) - (b - algebraMap R (Module.End R M) β)) by
      rw [map_sub]
      abel]
    exact hnil.isUnit_add_left_of_commute (hαβ.map _) (Algebra.commute_algebraMap_right _ _)
  exact ⟨a, ha, b, hb, hab, hab', hα, hβ,
    isCompl_ker_quadraticCompanion_sub_prodMap hcomm hab hab' hunit⟩

end CommRing

section Doubling

/-! ### The doubling map

Let `r : M → N` be a linear map, `T` and `U` endomorphisms of `M`, and `A` and `Z` endomorphisms of
`N`, such that `r ∘ T = (A + Z) ∘ r` and `r ∘ U = (A Z) ∘ r`. The *doubling map* is
`Δ = r.coprod (Z ∘ₗ r) : (f, g) ↦ r f + Z (r g)` on `M × M`. -/

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {T U : Module.End R M} {A Z : Module.End R N} {r : M →ₗ[R] N}

/-- **The doubling map intertwines the companion operator with `A`.** If `r ∘ T = (A + Z) ∘ r`
and `r ∘ U = (A Z) ∘ r`, then the doubling map `(f, g) ↦ r f + Z (r g)` carries the companion
operator of `T` and `U` to `A`. No commutation hypothesis is needed. -/
theorem coprod_comp_quadraticCompanion (hT : r ∘ₗ T = (A + Z) ∘ₗ r)
    (hU : r ∘ₗ U = (A * Z) ∘ₗ r) :
    r.coprod (Z ∘ₗ r) ∘ₗ quadraticCompanion T U = A ∘ₗ r.coprod (Z ∘ₗ r) := by
  have hT' (x : M) : r (T x) = A (r x) + Z (r x) := by simpa using LinearMap.congr_fun hT x
  have hU' (x : M) : r (U x) = A (Z (r x)) := by simpa using LinearMap.congr_fun hU x
  refine LinearMap.ext fun z ↦ ?_
  simp only [comp_apply, coprod_apply, quadraticCompanion_apply, map_add, map_neg, hT', hU']
  abel

/-- **The doubling map on a root kernel.** Suppose `r ∘ T = (A + Z) ∘ r` and
`r ∘ U = (A Z) ∘ r`, and let `S` and `S'` be endomorphisms of `M` and `N` with
`r ∘ S = S' ∘ r` and `S'` commuting with `Z`. Then the doubling map `(f, g) ↦ r f + Z (r g)`
carries the root kernel `ker (C - diag(S))` of the companion operator into `ker (A - S')`. -/
theorem map_ker_quadraticCompanion_sub_prodMap_le (hT : r ∘ₗ T = (A + Z) ∘ₗ r)
    (hU : r ∘ₗ U = (A * Z) ∘ₗ r) {S : Module.End R M} {S' : Module.End R N}
    (hS : r ∘ₗ S = S' ∘ₗ r) (hS' : Commute S' Z) :
    (ker (quadraticCompanion T U - S.prodMap S)).map (r.coprod (Z ∘ₗ r)) ≤ ker (A - S') := by
  have hS₁ (x : M) : r (S x) = S' (r x) := by simpa using LinearMap.congr_fun hS x
  have hS₂ (y : N) : S' (Z y) = Z (S' y) := LinearMap.congr_fun hS'.eq y
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, mem_ker, LinearMap.sub_apply, sub_eq_zero] at hz
  rw [mem_ker, LinearMap.sub_apply, sub_eq_zero, ← comp_apply A,
    ← coprod_comp_quadraticCompanion hT hU, comp_apply, hz]
  simp [hS₁, hS₂]

/-- **The doubling map on a graph.** If `r ∘ U = (A Z) ∘ r` and `U = b ξ` with `ξ` invertible, then
on the graph `{(f, -ξ⁻¹ f)}` the doubling map satisfies
`A (r f + Z (r (-ξ⁻¹ f))) = A (r f) - r (b f)`. -/
theorem apply_coprod_apply_neg_inv_apply (hU : r ∘ₗ U = (A * Z) ∘ₗ r)
    (ξ : (Module.End R M)ˣ) {b : Module.End R M} (hb : b * ξ = U) (f : M) :
    A (r.coprod (Z ∘ₗ r) (f, -(↑ξ⁻¹ : Module.End R M) f)) = A (r f) - r (b f) := by
  have hU' (x : M) : r (U x) = A (Z (r x)) := by simpa using LinearMap.congr_fun hU x
  have hbf : b f = U ((↑ξ⁻¹ : Module.End R M) f) := by
    rw [← hb, mul_apply_eq_comp, units_apply_inv_apply]
  simp [hbf, hU', sub_eq_add_neg]

/-- **The doubling map on a graph, for invertible `A`.** If `r ∘ U = (A Z) ∘ r` with `A`
invertible and `U = b ξ` with `ξ` invertible, then on the graph `{(f, -ξ⁻¹ f)}` the doubling map is
`f ↦ r f - A⁻¹ (r (b f))`. -/
theorem coprod_apply_neg_inv_apply (A : (Module.End R N)ˣ)
    (hU : r ∘ₗ U = ((A : Module.End R N) * Z) ∘ₗ r) (ξ : (Module.End R M)ˣ) {b : Module.End R M}
    (hb : b * ξ = U) (f : M) :
    r.coprod (Z ∘ₗ r) (f, -(↑ξ⁻¹ : Module.End R M) f) =
      r f - (↑A⁻¹ : Module.End R N) (r (b f)) := by
  rw [← units_inv_apply_apply A (r.coprod (Z ∘ₗ r) _), apply_coprod_apply_neg_inv_apply hU ξ hb,
    map_sub, units_inv_apply_apply]

end Doubling

section Field

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {T U : Module.End K M} {A Z : Module.End K N} {r : M →ₗ[K] N}

/-- **A common eigenvector in the kernel of the doubling map gives an eigenform.** Let `U` be
injective and `r ∘ T = (A + Z) ∘ r`. If a nonzero `(f, g)` in the kernel of the doubling map
`(f, g) ↦ r f + Z (r g)` is an eigenvector of the companion operator of `T` and `U` and of
`diag(U)`, then `f ≠ 0`, and there are scalars `α` and `β` with `α β ≠ 0`, `T f = (α + β) f`,
`U f = α β f` and `A (r f) = α (r f)`. -/
theorem exists_eigenvalues_of_mem_ker_coprod (hUinj : Function.Injective U)
    (hT : r ∘ₗ T = (A + Z) ∘ₗ r) {f g : M} (hfg : (f, g) ≠ 0)
    (hΔ : (f, g) ∈ ker (r.coprod (Z ∘ₗ r))) {ξ u : K}
    (hC : (f, g) ∈ (quadraticCompanion T U).eigenspace ξ)
    (hD : (f, g) ∈ eigenspace (U.prodMap U) u) :
    ∃ α β : K, α * β ≠ 0 ∧ f ≠ 0 ∧ T f = (α + β) • f ∧ U f = (α * β) • f ∧
      A (r f) = α • r f := by
  obtain ⟨hUf, hUg⟩ : U f = u • f ∧ U g = u • g := by simpa using mem_eigenspace_iff.1 hD
  -- The eigenvalues `ξ` of `C` and `u` of `diag(U)` are nonzero.
  have hξ : ξ ≠ 0 := by
    rintro rfl
    obtain ⟨hC₁, rfl⟩ : T f + U g = 0 ∧ f = 0 := by simpa using mem_eigenspace_iff.1 hC
    simp_all [map_eq_zero_iff U hUinj]
  have hu : u ≠ 0 := by
    rintro rfl
    simp_all [map_eq_zero_iff U hUinj]
  -- So `(f, g)` is the graph vector `(f, -ξ⁻¹ f)` with `T f = ξ f + ξ⁻¹ U f`, and `f ≠ 0`.
  obtain ⟨hg, hTf⟩ := (mem_eigenspace_quadraticCompanion_iff (Units.mk0 ξ hξ) (f, g)).1 hC
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0] at hg hTf
  have hf : f ≠ 0 := by
    rintro rfl
    simp_all
  -- `Δ (f, g) = 0` says that `Z (r f) = ξ (r f)`.
  have hZ : Z (r f) = ξ • r f := by
    simp only [mem_ker, coprod_apply, comp_apply, hg, map_neg, map_smul,
      add_neg_eq_zero] at hΔ
    exact ((eq_inv_smul_iff₀ hξ).1 hΔ).symm
  rw [hUf] at hTf
  refine ⟨u * ξ⁻¹, ξ, by simp [hξ, hu], hf, by rw [hTf]; module, by rw [hUf]; field_simp, ?_⟩
  have h : r (T f) = A (r f) + Z (r f) := by simpa using LinearMap.congr_fun hT f
  rw [hTf, hZ] at h
  simp only [map_add, map_smul] at h
  exact add_right_cancel (h.symm.trans (by module))

/-- **A kernel vector of the doubling map gives a simultaneous eigenvector.** Let `M` be
finite-dimensional over an algebraically closed field, `T` and `U` commuting endomorphisms of `M`
with `U` injective, and `A` and `Z` commuting endomorphisms of `N` with `r ∘ T = (A + Z) ∘ r` and
`r ∘ U = (A Z) ∘ r`. If the doubling map `(f, g) ↦ r f + Z (r g)` is not injective, there are
scalars `α` and `β` with `α β ≠ 0` and a nonzero `f` with `T f = (α + β) f`, `U f = α β f` and
`A (r f) = α (r f)`. -/
theorem exists_eigenvector_of_not_coprod_injective [IsAlgClosed K] [FiniteDimensional K M]
    (hTU : Commute T U) (hUinj : Function.Injective U) (hAZ : Commute A Z)
    (hT : r ∘ₗ T = (A + Z) ∘ₗ r) (hU : r ∘ₗ U = (A * Z) ∘ₗ r)
    (hΔ : ¬Function.Injective (r.coprod (Z ∘ₗ r))) :
    ∃ α β : K, α * β ≠ 0 ∧ ∃ f : M, f ≠ 0 ∧ T f = (α + β) • f ∧ U f = (α * β) • f ∧
      A (r f) = α • r f := by
  have hU' (x : M) : r (U x) = A (Z (r x)) := by simpa using LinearMap.congr_fun hU x
  have hAZ' (y : N) : A (Z y) = Z (A y) := LinearMap.congr_fun hAZ.eq y
  set Δ := r.coprod (Z ∘ₗ r) with hΔdef
  -- The kernel of `Δ` is stable under the companion operator `C` and under `diag(U)`.
  have hC : Set.MapsTo (quadraticCompanion T U) (ker Δ) (ker Δ) := fun z hz ↦ by
    rw [SetLike.mem_coe, mem_ker] at hz ⊢
    exact (LinearMap.congr_fun (coprod_comp_quadraticCompanion hT hU) z).trans
      (by rw [comp_apply, ← hΔdef, hz, map_zero])
  have hD : Set.MapsTo (U.prodMap U) (ker Δ) (ker Δ) := fun z hz ↦ by
    rw [SetLike.mem_coe, mem_ker] at hz ⊢
    have h : Δ (U.prodMap U z) = A (Z (Δ z)) := by simp [hΔdef, hU', hAZ']
    rw [h, hz, map_zero, map_zero]
  have : Nontrivial (ker Δ) :=
    Submodule.nontrivial_iff_ne_bot.2 fun h ↦ hΔ (LinearMap.ker_eq_bot.1 h)
  -- `C` and `diag(U)` commute, so they have a common eigenvector `(f, g)` in `ker Δ`.
  have hCD : Commute (quadraticCompanion T U) (U.prodMap U) :=
    (commute_prodMap_quadraticCompanion_iff.2 ⟨hTU.symm, Commute.refl U⟩).symm
  obtain ⟨χ, ⟨⟨f, g⟩, hz⟩, hz0, hχ⟩ :=
    TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed
      (fun b : Bool ↦ cond b ((quadraticCompanion T U).restrict hC) ((U.prodMap U).restrict hD))
      (by
        rintro (_ | _) (_ | _) h
        · exact (h rfl).elim
        · exact (LinearMap.restrict_commute hCD hC hD).symm
        · exact LinearMap.restrict_commute hCD hC hD
        · exact (h rfl).elim)
  obtain ⟨α, β, hαβ, hf, hTf, hUf, hAf⟩ := exists_eigenvalues_of_mem_ker_coprod hUinj hT
    (fun h ↦ hz0 (Subtype.ext h)) hz
    (eigenspace_restrict_le_eigenspace _ hC _ ⟨_, hχ true, rfl⟩)
    (eigenspace_restrict_le_eigenspace _ hD _ ⟨_, hχ false, rfl⟩)
  exact ⟨α, β, hαβ, f, hf, hTf, hUf, hAf⟩

/-- **Injectivity of the doubling map.** Let `M` be finite-dimensional over an algebraically
closed field, `T` and `U` commuting endomorphisms of `M` with `U` injective, and `A` and `Z`
commuting endomorphisms of `N` with `r ∘ T = (A + Z) ∘ r` and `r ∘ U = (A Z) ∘ r`. If no nonzero
`f` satisfies `T f = (α + β) f`, `U f = α β f` and `A (r f) = α (r f)` with `α β ≠ 0`, then the
doubling map `(f, g) ↦ r f + Z (r g)` is injective. -/
theorem coprod_injective_of_forall_eq_zero [IsAlgClosed K] [FiniteDimensional K M]
    (hTU : Commute T U) (hUinj : Function.Injective U) (hAZ : Commute A Z)
    (hT : r ∘ₗ T = (A + Z) ∘ₗ r) (hU : r ∘ₗ U = (A * Z) ∘ₗ r)
    (h : ∀ α β : K, α * β ≠ 0 → ∀ f : M, T f = (α + β) • f → U f = (α * β) • f →
      A (r f) = α • r f → f = 0) :
    Function.Injective (r.coprod (Z ∘ₗ r)) := by
  by_contra hΔ
  obtain ⟨α, β, hαβ, f, hf, hTf, hUf, hAf⟩ :=
    exists_eigenvector_of_not_coprod_injective hTU hUinj hAZ hT hU hΔ
  exact hf (h α β hαβ f hTf hUf hAf)

end Field

end Module.End
