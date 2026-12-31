/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.AlternatingContraction
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.NumberOperator
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# The Lefschetz operator and primitive elements of a symplectic module

Let `B` be an alternating bilinear form on a module `M` over a commutative ring. Its contraction
restricts to maps `κ : ⋀ⁿ⁺² M → ⋀ⁿ M`, and the **primitive subspace** `Pⁿ ⊆ ⋀ⁿ M` consists of the
elements killed by the contraction.

Suppose that `B` has a symplectic basis `b`, with `eᵢ = b (inl i)` and `fᵢ = b (inr i)` for `i` in
a finite type with `r` elements, so that `B (fᵢ, eⱼ) = δᵢⱼ`. The bivector `Ω = ∑ i, fᵢ ∧ eᵢ` depends
only on `B`, and exterior multiplication by it is the **Lefschetz operator** `L : ⋀ⁿ M → ⋀ⁿ⁺² M`.
Both `κ` and `L` commute with the isometries of `B`, and

`κ (L x) - L (κ x) = (r - n) x` for `x` of degree `n`.

Below the middle degree this makes `κ ∘ L` injective over a ring without `ℤ`-torsion. Over a field
of characteristic zero it is then bijective, so for `n < r` the contraction `⋀ⁿ⁺² M → ⋀ⁿ M` is
surjective, `⋀ⁿ⁺² M = L (⋀ⁿ M) ⊕ Pⁿ⁺²`, and `dim Pⁿ⁺² = C(2r, n + 2) - C(2r, n)`.

## Main definitions

* `LinearMap.BilinForm.IsAlt.exteriorPowerContraction`: the contraction `⋀ⁿ⁺² M → ⋀ⁿ M`.
* `LinearMap.BilinForm.IsAlt.primitiveExteriorPower`: the primitive subspace of `⋀ⁿ M`.
* `Module.Basis.symplecticBivector`: the bivector `Ω`.
* `Module.Basis.symplecticLefschetz`: the Lefschetz operator `⋀ⁿ M → ⋀ⁿ⁺² M`.

## Main results

* `Module.Basis.symplecticBivector_eq_of_toMatrix_eq_J`: `Ω` depends only on the form.
* `Module.Basis.symplecticLefschetz_map_of_isIsometry`: isometries commute with `L`.
* `LinearMap.BilinForm.IsAlt.exteriorContraction_symplecticBivector_mul`: the commutator formula.
* `Module.Basis.symplecticLefschetz_injective`: injectivity of `L` below the middle degree.
* `LinearMap.BilinForm.IsAlt.exteriorPowerContraction_surjective`: surjectivity of `κ`.
* `LinearMap.BilinForm.IsAlt.isCompl_range_symplecticLefschetz_primitiveExteriorPower`: one step of
  the Lefschetz decomposition.
* `LinearMap.BilinForm.IsAlt.finrank_primitiveExteriorPower_add_two`: the dimension of the primitive
  subspace.

## Implementation notes

`TauCeti.AlmostComplexStructure.lefschetz` and `TauCeti.AlmostComplexStructure.primitive` are the
analogues for the Kähler two-vector of a real inner product space with an orthogonal almost complex
structure, where the lowering operator is a metric adjoint. Here there is no inner product, and the
contraction is defined by the form alone.

Injectivity is proved by a direct induction on the degree rather than through
`TauCeti.Algebra.Lie.Sl2.Lefschetz`. The induction gives the injectivity of `κ ∘ L`, from which the
surjectivity of `κ` follows, and it does not need the degree operator on the exterior algebra.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129 (1991), §17.2.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter VIII, §13.3, for the contraction, the
  operator `L` and the primitive subspaces of a symplectic vector space.
-/

public section

noncomputable section

open CliffordAlgebra Module

/-! ### The contraction on exterior powers -/

namespace LinearMap.BilinForm.IsAlt

section Contraction

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
  (hB : B.IsAlt)

/-- The **contraction of exterior powers by an alternating form**, `κ : ⋀ⁿ⁺² M → ⋀ⁿ M`: the
restriction of `LinearMap.BilinForm.IsAlt.exteriorContraction` to degree `n + 2`. In the degrees
`0` and `1` that map vanishes. -/
def exteriorPowerContraction (n : ℕ) : ⋀[R]^(n + 2) M →ₗ[R] ⋀[R]^n M :=
  hB.exteriorContraction.restrict fun _ ↦ hB.exteriorContraction_mem_exteriorPower

@[simp]
theorem coe_exteriorPowerContraction_apply (n : ℕ) (x : ⋀[R]^(n + 2) M) :
    (hB.exteriorPowerContraction n x : ExteriorAlgebra R M) = hB.exteriorContraction x :=
  (rfl)

/-- The contraction on a wedge of vectors is the signed sum over the pairs of deleted vectors. -/
theorem exteriorPowerContraction_ιMulti {n : ℕ} (v : Fin (n + 2) → M) :
    hB.exteriorPowerContraction n (exteriorPower.ιMulti R (n + 2) v) =
      ∑ a : Fin (n + 1), ∑ b ∈ Finset.Ici a,
        ((-1 : R) ^ (a + b : ℕ) * B (v a.castSucc) (v b.succ)) •
          exteriorPower.ιMulti R n (b.removeNth (a.castSucc.removeNth v)) :=
  Subtype.ext <| by
    simp only [coe_exteriorPowerContraction_apply, exteriorPower.ιMulti_apply_coe,
      exteriorContraction_ιMulti, Submodule.coe_sum, Submodule.coe_smul]

/-- The **primitive subspace** of the `n`-th exterior power of a module with an alternating form:
the elements killed by the contraction. It is everything for `n < 2`
(`LinearMap.BilinForm.IsAlt.primitiveExteriorPower_eq_top_of_lt_two`), and the kernel of
`LinearMap.BilinForm.IsAlt.exteriorPowerContraction` in the degrees at least two
(`LinearMap.BilinForm.IsAlt.primitiveExteriorPower_add_two`). -/
def primitiveExteriorPower (n : ℕ) : Submodule R (⋀[R]^n M) :=
  LinearMap.ker (hB.exteriorContraction ∘ₗ (⋀[R]^n M).subtype)

@[simp]
theorem mem_primitiveExteriorPower {n : ℕ} {x : ⋀[R]^n M} :
    x ∈ hB.primitiveExteriorPower n ↔ hB.exteriorContraction (x : ExteriorAlgebra R M) = 0 :=
  (Iff.rfl)

/-- In the degrees `0` and `1` every element is primitive. -/
theorem primitiveExteriorPower_eq_top_of_lt_two {n : ℕ} (hn : n < 2) :
    hB.primitiveExteriorPower n = ⊤ :=
  eq_top_iff.2 fun x _ ↦ (hB.mem_primitiveExteriorPower).2 <|
    hB.exteriorContraction_eq_zero_of_lt_two hn x.property

/-- In degree `n + 2` the primitive subspace is the kernel of the contraction to degree `n`. -/
theorem primitiveExteriorPower_add_two (n : ℕ) :
    hB.primitiveExteriorPower (n + 2) = LinearMap.ker (hB.exteriorPowerContraction n) := by
  rw [primitiveExteriorPower, exteriorPowerContraction, LinearMap.ker_comp, LinearMap.ker_restrict]

/-- A wedge of pairwise orthogonal vectors is primitive. -/
theorem ιMulti_mem_primitiveExteriorPower {n : ℕ} {v : Fin n → M}
    (hv : ∀ i j, i < j → B (v i) (v j) = 0) :
    exteriorPower.ιMulti R n v ∈ hB.primitiveExteriorPower n := by
  rw [mem_primitiveExteriorPower, exteriorPower.ιMulti_apply_coe]
  exact hB.exteriorContraction_ιMulti_eq_zero hv

end Contraction

end LinearMap.BilinForm.IsAlt

/-! ### The inverse-form bivector and the Lefschetz operator -/

namespace Module.Basis

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Fintype ι]

/-- The bivector `Ω = ∑ i, fᵢ ∧ eᵢ` of a basis `b` indexed by `ι ⊕ ι`, where `eᵢ = b (inl i)` and
`fᵢ = b (inr i)`. When `b` is a symplectic basis of a form `B`, that is `B` has matrix `Matrix.J`
in `b`, this is the inverse form of `B` and depends only on `B`
(`Module.Basis.symplecticBivector_eq_of_toMatrix_eq_J`). -/
def symplecticBivector (b : Basis (ι ⊕ ι) R M) : ⋀[R]^2 M :=
  ∑ i, exteriorPower.ιMulti R 2 ![b (.inr i), b (.inl i)]

/-- In the exterior algebra, `Ω` is the sum of the products `fᵢ ∧ eᵢ`. -/
theorem coe_symplecticBivector (b : Basis (ι ⊕ ι) R M) :
    (b.symplecticBivector : _root_.ExteriorAlgebra R M) =
      ∑ i, _root_.ExteriorAlgebra.ι R (b (.inr i)) * _root_.ExteriorAlgebra.ι R (b (.inl i)) := by
  simp [symplecticBivector, _root_.ExteriorAlgebra.ιMulti_apply]

/-- A linear equivalence carries the bivector of a basis to that of the image basis. -/
@[simp]
theorem map_symplecticBivector (b : Basis (ι ⊕ ι) R M) (e : M ≃ₗ[R] N) :
    exteriorPower.map 2 e.toLinearMap b.symplecticBivector = (b.map e).symplecticBivector := by
  simp only [symplecticBivector, map_sum, exteriorPower.map_apply_ιMulti_two, Basis.map_apply,
    LinearEquiv.coe_toLinearMap]

/-- The **Lefschetz operator** `L = Ω ∧ ·` of a basis indexed by `ι ⊕ ι`: exterior multiplication by
the bivector `Ω = ∑ i, fᵢ ∧ eᵢ`, from the `n`-th exterior power to the `(n + 2)`-nd. -/
def symplecticLefschetz (b : Basis (ι ⊕ ι) R M) (n : ℕ) : ⋀[R]^n M →ₗ[R] ⋀[R]^(n + 2) M :=
  (LinearMap.mulLeft R (b.symplecticBivector : _root_.ExteriorAlgebra R M)).restrict fun _ hx ↦
    add_comm 2 n ▸ SetLike.mul_mem_graded b.symplecticBivector.property hx

@[simp]
theorem coe_symplecticLefschetz_apply (b : Basis (ι ⊕ ι) R M) (n : ℕ) (x : ⋀[R]^n M) :
    (b.symplecticLefschetz n x : _root_.ExteriorAlgebra R M) = b.symplecticBivector * x :=
  (rfl)

variable [DecidableEq ι] {B : LinearMap.BilinForm R M} (b : Basis (ι ⊕ ι) R M)

/-- The contraction of the bivector `Ω` of a symplectic basis by the functional `B (v, ·)` is
`-v`. -/
theorem contractLeft_symplecticBivector (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R)
    (v : M) :
    contractLeft (Q := (0 : QuadraticForm R M)) (B v)
      (b.symplecticBivector : _root_.ExteriorAlgebra R M) = -_root_.ExteriorAlgebra.ι R v := by
  have hB := LinearMap.BilinForm.isAlt_of_toMatrix_eq_J hb
  have hl (i : ι) : B v (b (.inl i)) = b.coord (.inr i) v := by
    rw [← hB.neg_eq, LinearMap.BilinForm.apply_inl_eq_neg_coord_of_toMatrix_eq_J hb,
      LinearMap.neg_apply, neg_neg]
  have hr (i : ι) : B v (b (.inr i)) = -b.coord (.inl i) v := by
    rw [← hB.neg_eq, LinearMap.BilinForm.apply_inr_eq_coord_of_toMatrix_eq_J hb]
  have hv := congrArg (_root_.ExteriorAlgebra.ι R) (b.sum_repr v)
  rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at hv
  rw [coe_symplecticBivector, map_sum, ← hv, neg_add_rev, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contractLeft_ι_mul, contractLeft_ι, hl, hr, ← Algebra.commutes, ← Algebra.smul_def]
  simp only [coord_apply, map_smul, neg_smul]
  abel

/-- **The bivector of a symplectic basis depends only on the form.** -/
theorem symplecticBivector_eq_of_toMatrix_eq_J (c : Basis (ι ⊕ ι) R M)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R)
    (hc : LinearMap.BilinForm.toMatrix c B = Matrix.J ι R) :
    b.symplecticBivector = c.symplecticBivector := by
  rw [← sub_eq_zero, ← ZeroMemClass.coe_eq_zero]
  refine b.eq_zero_of_contractLeft_coord_eq_zero
    (b.symplecticBivector - c.symplecticBivector).property fun i ↦ ?_
  have := LinearMap.BilinForm.isPerfPair_of_toMatrix_eq_J hb
  obtain ⟨v, hv⟩ := (LinearMap.IsPerfPair.bijective_left B).surjective (b.coord i)
  rw [← hv, Submodule.coe_sub, map_sub, b.contractLeft_symplecticBivector hb,
    c.contractLeft_symplecticBivector hc, sub_self]

/-- **An isometry of a form fixes the bivector of its symplectic bases.** -/
theorem map_symplecticBivector_of_isIsometry
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R) {f : M →ₗ[R] M}
    (hf : TauCeti.BilinForm.IsIsometry B f) :
    exteriorPower.map 2 f b.symplecticBivector = b.symplecticBivector := by
  have : Module.Free R M := .of_basis b
  have : Module.Finite R M := .of_basis b
  have hdet : IsUnit (LinearMap.det f) := hf.det_eq_one_of_toMatrix_eq_J b hb ▸ isUnit_one
  obtain ⟨e, rfl⟩ : ∃ e : M ≃ₗ[R] M, e.toLinearMap = f :=
    ⟨LinearMap.equivOfIsUnitDet hdet, LinearMap.coe_equivOfIsUnitDet hdet⟩
  rw [map_symplecticBivector]
  refine (b.map e).symplecticBivector_eq_of_toMatrix_eq_J (B := B) b ?_ hb
  rw [← hb]
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, map_apply]
  exact hf.apply _ _

/-- **An isometry of a form commutes with the Lefschetz operator of its symplectic bases.** -/
theorem symplecticLefschetz_map_of_isIsometry
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R) {f : M →ₗ[R] M}
    (hf : TauCeti.BilinForm.IsIsometry B f) (n : ℕ) (x : ⋀[R]^n M) :
    b.symplecticLefschetz n (exteriorPower.map n f x) =
      exteriorPower.map (n + 2) f (b.symplecticLefschetz n x) := by
  apply Subtype.ext
  conv_lhs => rw [coe_symplecticLefschetz_apply, ← b.map_symplecticBivector_of_isIsometry hb hf]
  simp [exteriorPower.coe_map]

end Module.Basis

/-! ### The commutator, and its consequences -/

namespace LinearMap.BilinForm.IsAlt

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  {B : LinearMap.BilinForm R M} {b : Basis (ι ⊕ ι) R M}

/-- An isometry commutes with the contractions of exterior powers. -/
theorem exteriorPowerContraction_map {N : Type*} [AddCommGroup N] [Module R N]
    {C : LinearMap.BilinForm R N} (hB : B.IsAlt) (hC : C.IsAlt) (f : M →ₗ[R] N)
    (hf : ∀ v w, C (f v) (f w) = B v w) (n : ℕ) (x : ⋀[R]^(n + 2) M) :
    hC.exteriorPowerContraction n (exteriorPower.map (n + 2) f x) =
      exteriorPower.map n f (hB.exteriorPowerContraction n x) :=
  Subtype.ext <| by simp [exteriorPower.coe_map, hB.exteriorContraction_map hC f hf]

/-- An isometry carries primitive elements to primitive elements. -/
theorem map_mem_primitiveExteriorPower {N : Type*} [AddCommGroup N] [Module R N]
    {C : LinearMap.BilinForm R N} (hB : B.IsAlt) (hC : C.IsAlt) (f : M →ₗ[R] N)
    (hf : ∀ v w, C (f v) (f w) = B v w) {n : ℕ} {x : ⋀[R]^n M}
    (hx : x ∈ hB.primitiveExteriorPower n) :
    exteriorPower.map n f x ∈ hC.primitiveExteriorPower n := by
  rw [mem_primitiveExteriorPower] at hx ⊢
  rw [exteriorPower.coe_map, hB.exteriorContraction_map hC f hf, hx, map_zero]

/-- **The commutator of the contraction with the Lefschetz operator.** On an element `x` of degree
`n`, `κ (Ω ∧ x) = Ω ∧ κ x + (r - n) x`, where `2 * r` is the rank of the module. The coefficient is
an integer, not a truncated difference of natural numbers. -/
theorem exteriorContraction_symplecticBivector_mul (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R) {n : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^n M) :
    hB.exteriorContraction (b.symplecticBivector * x) =
      b.symplecticBivector * hB.exteriorContraction x + ((Fintype.card ι : ℤ) - n) • x := by
  have hnum := b.sum_ι_mul_contractLeft_coord hx
  rw [Fintype.sum_sum_type] at hnum
  simp only [Basis.coe_symplecticBivector, Finset.sum_mul, map_sum, mul_assoc,
    exteriorContraction_ι_mul_ι_mul,
    LinearMap.BilinForm.apply_inr_eq_coord_of_toMatrix_eq_J hb,
    LinearMap.BilinForm.apply_inl_eq_neg_coord_of_toMatrix_eq_J hb, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_same, one_smul, map_neg, LinearMap.neg_apply, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, sub_smul, natCast_zsmul, ← hnum]
  abel

/-- The commutator formula `κ ∘ L - L ∘ κ = r - (n + 2)` on the exterior power of degree `n + 2` of
a module of rank `2 * r`. -/
theorem exteriorPowerContraction_symplecticLefschetz (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R) (n : ℕ) (x : ⋀[R]^(n + 2) M) :
    hB.exteriorPowerContraction (n + 2) (b.symplecticLefschetz (n + 2) x) =
      b.symplecticLefschetz n (hB.exteriorPowerContraction n x) +
        ((Fintype.card ι : ℤ) - (n + 2 : ℕ)) • x :=
  Subtype.ext <| by
    simpa using hB.exteriorContraction_symplecticBivector_mul hb x.property

/-- On a primitive element of degree `n` the contraction undoes the Lefschetz operator up to the
factor `r - n`, where `2 * r` is the rank of the module. In particular this holds for every element
of degree `0` or `1`. -/
theorem exteriorPowerContraction_symplecticLefschetz_of_mem_primitiveExteriorPower (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R) {n : ℕ} {x : ⋀[R]^n M}
    (hx : x ∈ hB.primitiveExteriorPower n) :
    hB.exteriorPowerContraction n (b.symplecticLefschetz n x) =
      ((Fintype.card ι : ℤ) - n) • x :=
  Subtype.ext <| by
    simpa [(hB.mem_primitiveExteriorPower).1 hx] using
      hB.exteriorContraction_symplecticBivector_mul hb x.property

/-- The inductive step behind the injectivity of `κ ∘ L`: below the middle degree `κ ∘ L + c` is
injective for every natural number `c`. -/
private theorem eq_zero_of_exteriorContraction_symplecticBivector_mul_add
    [HasUniqueDiv (ExteriorAlgebra R M)] (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R) {n : ℕ} (hn : n < Fintype.card ι)
    (c : ℕ) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^n M)
    (h : hB.exteriorContraction (b.symplecticBivector * x) + c • x = 0) : x = 0 := by
  induction n using Nat.strong_induction_on generalizing c x with | _ n ih
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hn
  have hsum : b.symplecticBivector * hB.exteriorContraction x + (d + 1 + c) • x = 0 := by
    rw [← h, hB.exteriorContraction_symplecticBivector_mul hb hx, hd]
    push_cast
    module
  -- `κ x` satisfies the hypothesis for a larger `c`, two degrees lower.
  have hκ : hB.exteriorContraction x = 0 := by
    match n, hn, hx, ih with
    | 0, _, hx, _ => exact hB.exteriorContraction_eq_zero_of_lt_two (by omega) hx
    | 1, _, hx, _ => exact hB.exteriorContraction_eq_zero_of_lt_two (by omega) hx
    | n + 2, hn, hx, ih =>
      refine ih n (by omega) (by omega) (d + 1 + c) (hB.exteriorContraction_mem_exteriorPower hx) ?_
      rw [← map_nsmul, ← map_add, hsum, map_zero]
  rw [hκ, mul_zero, zero_add] at hsum
  exact (nsmul_eq_zero_iff_right (by omega)).1 hsum

/-- **Below the middle degree `κ ∘ L` is injective**, over a ring without `ℤ`-torsion. -/
theorem exteriorPowerContraction_comp_symplecticLefschetz_injective [HasUniqueDiv R] (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R) {n : ℕ} (hn : n < Fintype.card ι) :
    Function.Injective (hB.exteriorPowerContraction n ∘ₗ b.symplecticLefschetz n) := by
  have : Module.Free R M := .of_basis b
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_
  refine hB.eq_zero_of_exteriorContraction_symplecticBivector_mul_add hb hn 0 x.property ?_
  simpa using congrArg Subtype.val hx

section Field

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {b : Basis (ι ⊕ ι) K V}

/-- Over a field of characteristic zero, `κ ∘ L` is bijective below the middle degree. -/
theorem exteriorPowerContraction_comp_symplecticLefschetz_bijective (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι K) {n : ℕ} (hn : n < Fintype.card ι) :
    Function.Bijective (hB.exteriorPowerContraction n ∘ₗ b.symplecticLefschetz n) := by
  have : Module.Finite K V := .of_basis b
  have h := hB.exteriorPowerContraction_comp_symplecticLefschetz_injective hb hn
  exact ⟨h, LinearMap.injective_iff_surjective.1 h⟩

/-- **The contraction `κ : ⋀ⁿ⁺² V → ⋀ⁿ V` is surjective for `n < r`**, for a symplectic vector
space `V` of dimension `2 * r` over a field of characteristic zero. -/
theorem exteriorPowerContraction_surjective (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι K) {n : ℕ} (hn : n < Fintype.card ι) :
    Function.Surjective (hB.exteriorPowerContraction n) :=
  .of_comp (hB.exteriorPowerContraction_comp_symplecticLefschetz_bijective hb hn).surjective

/-- **One step of the Lefschetz decomposition**: `⋀ⁿ⁺² V = L (⋀ⁿ V) ⊕ Pⁿ⁺²` for `n < r`, where `P`
is the primitive subspace of a symplectic vector space `V` of dimension `2 * r` over a field of
characteristic zero. -/
theorem isCompl_range_symplecticLefschetz_primitiveExteriorPower (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι K) {n : ℕ} (hn : n < Fintype.card ι) :
    IsCompl (LinearMap.range (b.symplecticLefschetz n)) (hB.primitiveExteriorPower (n + 2)) := by
  rw [primitiveExteriorPower_add_two]
  exact (LinearMap.bijective_comp_iff.1
    (hB.exteriorPowerContraction_comp_symplecticLefschetz_bijective hb hn)).2.1

/-- **The dimension of the primitive subspace**: `dim Pⁿ⁺² + C(2r, n) = C(2r, n + 2)` for `n < r`,
for a symplectic vector space of dimension `2 * r` over a field of characteristic zero. -/
theorem finrank_primitiveExteriorPower_add_two (hB : B.IsAlt)
    (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι K) {n : ℕ} (hn : n < Fintype.card ι) :
    finrank K (hB.primitiveExteriorPower (n + 2)) + (2 * Fintype.card ι).choose n =
      (2 * Fintype.card ι).choose (n + 2) := by
  have : Module.Finite K V := .of_basis b
  have hV : finrank K V = 2 * Fintype.card ι := by
    rw [finrank_eq_card_basis b, Fintype.card_sum, two_mul]
  have h := (hB.exteriorPowerContraction n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (hB.exteriorPowerContraction_surjective hb hn), finrank_top,
    exteriorPower.finrank_eq, exteriorPower.finrank_eq, hV] at h
  rw [primitiveExteriorPower_add_two, add_comm, h]

end Field

end LinearMap.BilinForm.IsAlt

/-- **The Lefschetz operator of a symplectic basis is injective below the middle degree**, over a
ring without `ℤ`-torsion. -/
theorem Module.Basis.symplecticLefschetz_injective {R M ι : Type*} [CommRing R] [HasUniqueDiv R]
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm R M}
    (b : Basis (ι ⊕ ι) R M) (hb : LinearMap.BilinForm.toMatrix b B = Matrix.J ι R) {n : ℕ}
    (hn : n < Fintype.card ι) : Function.Injective (b.symplecticLefschetz n) :=
  have hB := LinearMap.BilinForm.isAlt_of_toMatrix_eq_J hb
  .of_comp (f := hB.exteriorPowerContraction n)
    (hB.exteriorPowerContraction_comp_symplecticLefschetz_injective hb hn)
