/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.LinearMap.Comp
public import TauCeti.LinearAlgebra.Projection

/-!
# Projections and fixed vectors of a linear map with a left inverse

Let `f : E → F` be a linear map with a linear left inverse `g`, so `g ∘ f = id`. The range of
`f` and the kernel of `g` are complementary (`LinearMap.isCompl_range_ker_of_leftInverse`). This
file identifies the two projections of that decomposition: `f ∘ g` is the projection onto the
range of `f` along the kernel of `g`, and `P = id - f ∘ g` is the projection onto the kernel of
`g` along the range of `f`. Mathlib's API for `Submodule.projection` then applies to `P`: it is
idempotent (`Submodule.isIdempotentElem_projection`), its range is `ker g`
(`Submodule.range_projection`), it fixes `ker g` (`Submodule.projection_apply_of_mem_left`), and
every vector is uniquely `f (g x) + P x` (`Submodule.existsUnique_add_of_isCompl`).

For a linear endomorphism `φ` with a left inverse `ψ`, the map `1 - φ` sends `ψ`-fixed vectors
into the kernel of `ψ`, since `ψ (x - φ x) = ψ x - x = 0` when `ψ x = x`. Its kernel is the
submodule of vectors fixed by both `φ` and `ψ`. It need not be surjective: on polynomials with
`φ = expand 3` and `ψ = contract 3`, the variable `X` lies in the kernel of `ψ`, but no
`ψ`-fixed polynomial `x` has `x - φ x = X`.

The motivating case is a `(φ, Γ)`-module `M` with its Frobenius `φ` and the left inverse `ψ` of
`φ`. Then `P = 1 - φ ∘ ψ` is the projection of `M` onto `M^{ψ = 0}` along `φ(M)`, and the map
`1 - φ : M^{ψ = 1} → M^{ψ = 0}` appears in the study of the `ψ`-cohomology of `M`; its
surjectivity is an arithmetic input, not a formal consequence of `ψ ∘ φ = id`.

## Main definitions

* `LinearMap.fixedSubmoduleToKer`: for `ψ ∘ φ = id`, the map `1 - φ` from the `ψ`-fixed vectors
  to the kernel of `ψ`.

## Main results

* `LinearMap.projection_range_ker_of_leftInverse`: `f ∘ g` is the projection onto `range f`
  along `ker g`.
* `LinearMap.projection_ker_range_of_leftInverse`: `id - f ∘ g` is the projection onto `ker g`
  along `range f`.
* `LinearMap.isIdempotentElem_id_sub_comp_of_leftInverse`: `id - f ∘ g` is idempotent.
* `LinearMap.map_ker_fixedSubmoduleToKer`: the kernel of `1 - φ` on the `ψ`-fixed vectors is the
  submodule of vectors fixed by both `φ` and `ψ`.
* `LinearMap.exists_not_surjective_fixedSubmoduleToKer`: `1 - φ` from the `ψ`-fixed vectors to
  the kernel of `ψ` need not be surjective.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6 and §4.2.
-/

public section

open Function Polynomial

namespace LinearMap

section Projection

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  {f : E →ₗ[R] F} {g : F →ₗ[R] E}

/-- If `g` is a left inverse of `f`, then `f ∘ g` is the projection onto the range of `f` along
the kernel of `g`. -/
theorem projection_range_ker_of_leftInverse (h : LeftInverse g f) :
    (range f).projection (ker g) (isCompl_range_ker_of_leftInverse h) = f ∘ₗ g :=
  ext fun x ↦ Submodule.projection_apply_eq_of_mem_of_sub_mem _ (mem_range_self f (g x))
    (by rw [mem_ker, map_sub, comp_apply, h (g x), sub_self])

/-- If `g` is a left inverse of `f`, then `id - f ∘ g` is the projection onto the kernel of `g`
along the range of `f`. -/
theorem projection_ker_range_of_leftInverse (h : LeftInverse g f) :
    (ker g).projection (range f) (isCompl_range_ker_of_leftInverse h).symm = id - f ∘ₗ g := by
  rw [Submodule.projection_eq_id_sub_projection (isCompl_range_ker_of_leftInverse h),
    projection_range_ker_of_leftInverse h]

/-- If `g` is a left inverse of `f`, then `id - f ∘ g` is idempotent. -/
theorem isIdempotentElem_id_sub_comp_of_leftInverse (h : LeftInverse g f) :
    IsIdempotentElem (id - f ∘ₗ g) :=
  projection_ker_range_of_leftInverse h ▸ Submodule.isIdempotentElem_projection _

end Projection

section FixedSubmodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {φ ψ : M →ₗ[R] M}

/-- For a linear endomorphism `φ` with a left inverse `ψ`, the map `1 - φ` from the `ψ`-fixed
vectors to the kernel of `ψ`. -/
def fixedSubmoduleToKer (h : LeftInverse ψ φ) : ψ.fixedSubmodule →ₗ[R] ker ψ :=
  (id - φ).restrict fun x hx ↦ by
    rw [mem_fixedSubmodule_iff] at hx
    simp [hx, h x]

/-- `1 - φ` sends a `ψ`-fixed vector `x` to `x - φ x`. -/
@[simp]
theorem coe_fixedSubmoduleToKer_apply (h : LeftInverse ψ φ) (x : ψ.fixedSubmodule) :
    (fixedSubmoduleToKer h x : M) = x - φ x :=
  (rfl)

/-- A `ψ`-fixed vector lies in the kernel of `1 - φ` exactly when it is also `φ`-fixed. -/
theorem ker_fixedSubmoduleToKer (h : LeftInverse ψ φ) :
    ker (fixedSubmoduleToKer h) = φ.fixedSubmodule.comap ψ.fixedSubmodule.subtype := by
  ext x
  rw [mem_ker, ← Submodule.coe_eq_zero, coe_fixedSubmoduleToKer_apply, sub_eq_zero, eq_comm,
    Submodule.mem_comap, Submodule.subtype_apply, mem_fixedSubmodule_iff]

/-- The kernel of `1 - φ` on the `ψ`-fixed vectors is the submodule of vectors fixed by both `φ`
and `ψ`. -/
theorem map_ker_fixedSubmoduleToKer (h : LeftInverse ψ φ) :
    (ker (fixedSubmoduleToKer h)).map ψ.fixedSubmodule.subtype =
      φ.fixedSubmodule ⊓ ψ.fixedSubmodule := by
  rw [ker_fixedSubmoduleToKer, Submodule.map_comap_subtype, inf_comm]

/-- The map `1 - φ` from the `ψ`-fixed vectors to the kernel of `ψ` need not be surjective, even
though `ψ ∘ φ = id`. For instance, on `R[X]` take `φ = expand 3` and its left inverse
`ψ = contract 3`: the variable `X` lies in the kernel of `ψ` but is not `x - φ x` for any
`ψ`-fixed `x`. -/
theorem exists_not_surjective_fixedSubmoduleToKer (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (φ ψ : R[X] →ₗ[R] R[X]) (h : LeftInverse ψ φ), ¬ Surjective (fixedSubmoduleToKer h) := by
  have h3 : (3 : ℕ) ≠ 0 := by norm_num
  let ψ : R[X] →ₗ[R] R[X] :=
    { toFun := contract 3
      map_add' := contract_add h3
      map_smul' c x := by ext n; simp [coeff_contract h3] }
  have hψ (x : R[X]) (n : ℕ) : (ψ x).coeff n = x.coeff (n * 3) := coeff_contract h3 x n
  refine ⟨(expand R 3).toLinearMap, ψ, fun x ↦ contract_expand _ h3, fun hs ↦ ?_⟩
  have hX : X ∈ ker ψ := by
    rw [mem_ker]
    ext n
    simp only [hψ, coeff_X, coeff_zero, ite_eq_right_iff]
    omega
  obtain ⟨⟨x, hx⟩, hxX⟩ := hs ⟨X, hX⟩
  rw [mem_fixedSubmodule_iff] at hx
  have hx1 : x.coeff 1 = 1 := by
    have hsub : x - expand R 3 x = X :=
      (coe_fixedSubmoduleToKer_apply _ _).symm.trans (congrArg Subtype.val hxX)
    have := congrArg (fun p : R[X] ↦ p.coeff 1) hsub
    simpa [coeff_expand (by norm_num : 0 < 3)] using this
  -- A `ψ`-fixed polynomial has `x.coeff n = x.coeff (n * 3)`, so `x.coeff 1 = x.coeff (3 ^ k)`.
  have hpow (k : ℕ) : x.coeff (3 ^ k) = 1 := by
    induction k with
    | zero => simpa using hx1
    | succ k ih => rw [pow_succ, ← hψ, hx, ih]
  have hlt : x.natDegree < 3 ^ x.natDegree := Nat.lt_pow_self (by norm_num)
  exact one_ne_zero ((hpow _).symm.trans (coeff_eq_zero_of_natDegree_lt hlt))

end FixedSubmodule

end LinearMap
