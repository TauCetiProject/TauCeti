/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Reading the `ℤ/2`-grading: ordered products, involution eigenspaces, and exterior bases

The ordered product `(l.map (ι Q)).prod` of a list of vectors — the spelling
`TauCeti/LinearAlgebra/CliffordAlgebra/VolumeElement/Basic.lean` uses for the volume element — is
homogeneous of degree `l.length`, which is Mathlib's `SetLike.list_prod_map_mem_graded` for the
graded monoid `CliffordAlgebra.evenOdd Q` with the degree of each factor read off
`CliffordAlgebra.ι_mem_evenOdd_one`. Reading it off by the parity of the length is what matters
downstream.

The grade involution acts on the graded piece of parity `p` by the sign `(-1) ^ p`, combining
Mathlib's `CliffordAlgebra.involute_eq_of_mem_even` and `CliffordAlgebra.involute_eq_of_mem_odd`
into one statement indexed by the parity. Once `2` is invertible, the two graded pieces are the
eigenspaces of the grade involution: the even part is its fixed space and the odd part its
`-1`-eigenspace. Mathlib proves one implication of each (the two lemmas above) and leaves the
converses as a TODO; they are recorded here. This is the form in which the grading is
transported along maps commuting with the involution, such as extension of scalars. Between two
modules over the Clifford algebra, a linear map anticommuting with Clifford multiplication by
every vector intertwines multiplication by any Clifford element with multiplication by its grade
involute.

The coordinate basis of an exterior algebra is homogeneous for this grading: the basis vector
indexed by `s` has degree `s.card`, and — over a nontrivial ring, where a basis vector is nonzero
and the two graded pieces meet only in `0` — that degree is the *only* one it has. This statement
belongs to the grading API independently of any spin representation.

## Main definitions

* `CliffordAlgebra.evenOddProdEquiv`: linear equivalence `(evenOdd Q 0 × evenOdd Q 1) ≃ₗ[R]
  CliffordAlgebra Q` from the complementary `ℤ/2`-grading.

## Main results

* `CliffordAlgebra.ι_range_pow_le_evenOdd`: the `n`-th power of the range of `ι` lies in the
  graded piece of degree `n`.
* `CliffordAlgebra.prod_map_ι_mem_evenOdd`: an ordered product of `n` generators is homogeneous
  of degree `n`, and `CliffordAlgebra.prod_map_ι_mem_evenOdd_zero_of_even_length` and
  `CliffordAlgebra.prod_map_ι_mem_evenOdd_one_of_odd_length` read that off in the even and the odd
  case.
* `CliffordAlgebra.algebraMap_eq_zero_of_mem_evenOdd_one`: an odd scalar is zero.
* `CliffordAlgebra.evenOddProdEquiv_apply`,
  `CliffordAlgebra.evenOddProdEquiv_symm_apply_of_mem_even`, and
  `CliffordAlgebra.evenOddProdEquiv_symm_apply_of_mem_odd`: forward and homogeneous-summand
  inverse evaluation of `evenOddProdEquiv`.
* `CliffordAlgebra.mem_even_iff_proj_evenOdd_one_eq_zero`: an element is even exactly when its
  odd part vanishes.
* `CliffordAlgebra.involute_eq_uzpow_smul_of_mem_evenOdd`: the grade involution acts on the graded
  piece of parity `p` by `(-1) ^ p`.
* `CliffordAlgebra.apply_smul_eq_involute_smul`: a linear map between Clifford modules
  anticommuting with every vector intertwines Clifford multiplication with the grade involution.
* `CliffordAlgebra.involute_eq_self_iff` and `CliffordAlgebra.involute_eq_neg_iff`: with `2`
  invertible, the even and odd parts are the `±1`-eigenspaces of the grade involution.
* `TensorProduct.involute_lTensor_involute_lTensor`: the grade involution is still an involution
  after tensoring with a module.
* `Module.Basis.exteriorAlgebra_mem_evenOdd_card`: an exterior coordinate-basis vector is
  homogeneous of degree given by the cardinality of its index set, and
  `Module.Basis.exteriorAlgebra_mem_evenOdd_iff` says that this is the only degree it has.
* `Module.Basis.span_image_exteriorAlgebra_card_eq`: the exterior coordinate-basis vectors of a
  given parity span the graded piece of that parity.
* `Module.Basis.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero`: an exterior element is
  homogeneous of a given parity exactly when its coordinates vanish at every index set of the
  other parity.
-/

public section


universe u v w

namespace CliffordAlgebra

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M}

/-- **The `n`-th power of the vectors is homogeneous of degree `n`** for the `ℤ/2` grading: it is
one of the summands defining `CliffordAlgebra.evenOdd Q n`. -/
theorem ι_range_pow_le_evenOdd (n : ℕ) :
    LinearMap.range (ι Q) ^ n ≤ evenOdd Q (n : ZMod 2) := by
  rw [evenOdd]
  exact le_iSup_of_le ⟨n, rfl⟩ le_rfl

/-- **An ordered product of `n` generators is homogeneous of degree `n`** for the `ℤ/2` grading. -/
theorem prod_map_ι_mem_evenOdd (l : List M) :
    (l.map (ι Q)).prod ∈ evenOdd Q (l.length : ZMod 2) := by
  simpa using SetLike.list_prod_map_mem_graded (A := evenOdd Q) l (fun _ => (1 : ZMod 2)) (ι Q)
    fun j _ => ι_mem_evenOdd_one Q j

/-- **The ordered product of an even number of vectors is even.** -/
theorem prod_map_ι_mem_evenOdd_zero_of_even_length {l : List M} (hlen : Even l.length) :
    (l.map (ι Q)).prod ∈ evenOdd Q 0 :=
  hlen.natCast_zmod_two ▸ prod_map_ι_mem_evenOdd l

/-- **The ordered product of an odd number of vectors is odd.** -/
theorem prod_map_ι_mem_evenOdd_one_of_odd_length {l : List M} (hlen : Odd l.length) :
    (l.map (ι Q)).prod ∈ evenOdd Q 1 :=
  hlen.natCast_zmod_two ▸ prod_map_ι_mem_evenOdd l

/-- **An odd scalar is zero**: scalars are even, and the two parts of the grading meet in `0`. -/
theorem algebraMap_eq_zero_of_mem_evenOdd_one {r : R}
    (h : algebraMap R (CliffordAlgebra Q) r ∈ evenOdd Q 1) :
    algebraMap R (CliffordAlgebra Q) r = 0 :=
  Submodule.disjoint_def.mp (evenOdd_isCompl (Q := Q)).disjoint _
    (SetLike.algebraMap_mem_graded _ _) h

/-- The canonical linear equivalence `(evenOdd Q 0 × evenOdd Q 1) ≃ₗ[R] CliffordAlgebra Q` from
the complementary `ℤ/2`-grading of `CliffordAlgebra Q`. -/
noncomputable def evenOddProdEquiv (Q : QuadraticForm R M) :
    (evenOdd Q 0 × evenOdd Q 1) ≃ₗ[R] CliffordAlgebra Q :=
  (evenOdd Q 0).prodEquivOfIsCompl (evenOdd Q 1) (evenOdd_isCompl Q)

/-- `CliffordAlgebra.evenOddProdEquiv` sums the even and odd components. -/
@[simp]
theorem evenOddProdEquiv_apply (x : evenOdd Q 0 × evenOdd Q 1) :
    evenOddProdEquiv Q x = (x.1 : CliffordAlgebra Q) + (x.2 : CliffordAlgebra Q) :=
  Submodule.coe_prodEquivOfIsCompl' (evenOdd Q 0) (evenOdd Q 1) (evenOdd_isCompl Q) x

/-- An even element maps under `(evenOddProdEquiv Q).symm` to `(⟨x, hx⟩, 0)`. -/
@[simp]
theorem evenOddProdEquiv_symm_apply_of_mem_even {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    (evenOddProdEquiv Q).symm x = (⟨x, hx⟩, 0) :=
  Submodule.prodEquivOfIsCompl_symm_apply_left (evenOdd Q 0) (evenOdd Q 1) (evenOdd_isCompl Q)
    ⟨x, hx⟩

/-- An odd element maps under `(evenOddProdEquiv Q).symm` to `(0, ⟨x, hx⟩)`. -/
@[simp]
theorem evenOddProdEquiv_symm_apply_of_mem_odd {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) :
    (evenOddProdEquiv Q).symm x = (0, ⟨x, hx⟩) :=
  Submodule.prodEquivOfIsCompl_symm_apply_right (evenOdd Q 0) (evenOdd Q 1) (evenOdd_isCompl Q)
    ⟨x, hx⟩

/-- A Clifford element is even exactly when its odd part vanishes. -/
theorem mem_even_iff_proj_evenOdd_one_eq_zero {x : CliffordAlgebra Q} :
    x ∈ even Q ↔ GradedAlgebra.proj (evenOdd Q) 1 x = 0 := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule,
    TauCeti.mem_iff_forall_ne_decompose_eq_zero (evenOdd Q), GradedAlgebra.proj_apply]
  refine ⟨fun h ↦ h 1 (by decide), fun h j hj ↦ ?_⟩
  rwa [(by decide : ∀ j : ZMod 2, j ≠ 0 → j = 1) j hj]

/-! ### The graded pieces as eigenspaces of the grade involution -/

section Involute

/-- **The grade involution acts on the graded piece of parity `p` by the sign `(-1) ^ p`.** -/
theorem involute_eq_uzpow_smul_of_mem_evenOdd {p : ZMod 2} {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q p) : involute x = ((-1 : ℤˣ) ^ p) • x := by
  rcases (by decide : ∀ q : ZMod 2, q = 0 ∨ q = 1) p with rfl | rfl
  · rw [involute_eq_of_mem_even hx, uzpow_zero, one_smul]
  · rw [involute_eq_of_mem_odd hx, uzpow_one, Units.neg_smul, one_smul]

/-- **A linear map anticommuting with every vector intertwines the grade involution**: if
`γ (c(v) ψ) = -c(v) γ ψ` for every vector `v`, then `γ (a ψ) = involute a • γ ψ` for every
Clifford element `a`. -/
theorem apply_smul_eq_involute_smul {E F L : Type*} [AddCommMonoid E] [Module R E]
    [Module (CliffordAlgebra Q) E] [IsScalarTower R (CliffordAlgebra Q) E]
    [AddCommGroup F] [Module R F] [Module (CliffordAlgebra Q) F]
    [IsScalarTower R (CliffordAlgebra Q) F] [FunLike L E F] [LinearMapClass L R E F] {γ : L}
    (hγ : ∀ v (ψ : E), γ (ι Q v • ψ) = -(ι Q v • γ ψ)) (a : CliffordAlgebra Q) (ψ : E) :
    γ (a • ψ) = involute a • γ ψ := by
  induction a using CliffordAlgebra.induction generalizing ψ with
  | algebraMap r => rw [AlgHom.commutes, algebraMap_smul, map_smul, algebraMap_smul]
  | ι v => rw [hγ, involute_ι, neg_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]

variable [Invertible (2 : R)]

/-- **The even part is the fixed space of the grade involution** once `2` is invertible. Mathlib's
`CliffordAlgebra.involute_eq_of_mem_even` is the reverse implication. -/
theorem involute_eq_self_iff {x : CliffordAlgebra Q} : involute x = x ↔ x ∈ evenOdd Q 0 := by
  refine ⟨fun hx ↦ ?_, involute_eq_of_mem_even⟩
  obtain ⟨e, o, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl (evenOdd_isCompl Q) x
  rw [map_add, involute_eq_of_mem_even e.property, involute_eq_of_mem_odd o.property] at hx
  have h2 : (2 : R) • (o : CliffordAlgebra Q) = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp (add_left_cancel hx).symm]
  simp [(isUnit_of_invertible (2 : R)).smul_eq_zero.mp h2]

/-- **The odd part is the `-1`-eigenspace of the grade involution** once `2` is invertible.
Mathlib's `CliffordAlgebra.involute_eq_of_mem_odd` is the reverse implication. -/
theorem involute_eq_neg_iff {x : CliffordAlgebra Q} : involute x = -x ↔ x ∈ evenOdd Q 1 := by
  refine ⟨fun hx ↦ ?_, involute_eq_of_mem_odd⟩
  obtain ⟨e, o, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl (evenOdd_isCompl Q) x
  rw [map_add, involute_eq_of_mem_even e.property, involute_eq_of_mem_odd o.property, neg_add] at hx
  have h2 : (2 : R) • (e : CliffordAlgebra Q) = 0 := by
    rw [two_smul, eq_neg_iff_add_eq_zero.mp (add_right_cancel hx)]
  simp [(isUnit_of_invertible (2 : R)).smul_eq_zero.mp h2]

end Involute

end CliffordAlgebra

namespace TensorProduct

open CliffordAlgebra
open scoped TensorProduct

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The grade involution of a Clifford algebra, tensored with `N`, is an involution. For the zero
quadratic form this is the grade involution on `N`-valued exterior forms. -/
@[simp]
theorem involute_lTensor_involute_lTensor {Q : QuadraticForm R M} (x : N ⊗[R] CliffordAlgebra Q) :
    (involute (Q := Q)).toLinearMap.lTensor N ((involute (Q := Q)).toLinearMap.lTensor N x) =
      x := by
  rw [← LinearMap.lTensor_comp_apply, ← AlgHom.comp_toLinearMap, involute_comp_involute,
    AlgHom.toLinearMap_id, LinearMap.lTensor_id_apply]

end TensorProduct

namespace Module.Basis

variable {R : Type u} {M : Type v} {I : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I]

/-- **An exterior coordinate-basis vector is homogeneous of degree its number of coordinates.** -/
@[simp] theorem exteriorAlgebra_mem_evenOdd_card (b : Module.Basis I R M) (s : Finset I) :
    b.ExteriorAlgebra s ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (s.card : ZMod 2) :=
  CliffordAlgebra.ι_range_pow_le_evenOdd s.card <|
    ExteriorAlgebra.basis_eq_coe_basis b ⟨s, rfl⟩ ▸ (b.exteriorPower s.card ⟨s, rfl⟩).property

/-- **The exterior coordinate-basis vectors of parity `i` span the graded piece of parity `i`.** -/
theorem span_image_exteriorAlgebra_card_eq (b : Module.Basis I R M) (i : ZMod 2) :
    Submodule.span R (b.ExteriorAlgebra '' {s | (s.card : ZMod 2) = i}) =
      CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i :=
  TauCeti.span_image_eq_of_span_range_eq_top
    (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) b.ExteriorAlgebra
    (fun s ↦ (s.card : ZMod 2)) b.exteriorAlgebra_mem_evenOdd_card b.ExteriorAlgebra.span_eq i

/-- **An exterior element is homogeneous of parity `i` exactly when it has no coordinates of the
other parity**: its coordinate in the exterior coordinate basis vanishes at every index set whose
cardinality has the other parity. -/
theorem mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero (b : Module.Basis I R M) {i : ZMod 2}
    {x : _root_.ExteriorAlgebra R M} :
    x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i ↔
      ∀ t : Finset I, (t.card : ZMod 2) ≠ i → b.ExteriorAlgebra.repr x t = 0 := by
  rw [← b.span_image_exteriorAlgebra_card_eq i, b.ExteriorAlgebra.mem_span_image,
    Finsupp.support_subset_iff]
  simp

/-- **An exterior coordinate-basis vector is homogeneous of exactly one degree**: it lies in the
graded piece `i` precisely when `i` is the parity of its number of coordinates. -/
@[simp]
theorem exteriorAlgebra_mem_evenOdd_iff [Nontrivial R] (b : Module.Basis I R M) (s : Finset I)
    (i : ZMod 2) :
    b.ExteriorAlgebra s ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) i ↔
      (s.card : ZMod 2) = i := by
  rw [b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero]
  simp only [repr_self, Finsupp.single_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  grind

end Module.Basis
