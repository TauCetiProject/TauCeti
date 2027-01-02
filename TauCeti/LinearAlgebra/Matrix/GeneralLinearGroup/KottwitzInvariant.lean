/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.RepresentationTheory.Cyclic.ZPowers
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
public import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# The Kottwitz invariant of a twisted conjugacy class in `GL_n`

Let `v` be a `ℤᵐ⁰`-valued valuation of a commutative ring `R`, let `ord` be the additive order of
`v`, and let `σ` be an endomorphism of `R` with `v ∘ σ = v`. Then `ord (det b)` does not change
when an invertible matrix `b` over `R` is replaced by `g b σ(g)⁻¹`, so it is a function on the
`σ`-conjugacy classes in `GL_n(R)`.

When `R` is the completion of the maximal unramified extension of a nonarchimedean local field and
`σ` is its Frobenius, the classes form Kottwitz's set `B(GL_n)`, and this function is the Kottwitz
invariant `κ : B(GL_n) → π₁(GL_n)_Γ = ℤ`.

## Main definitions

* `Matrix.GeneralLinearGroup.kottwitzHom v`: the homomorphism `b ↦ ord (det b)`.
* `Matrix.GeneralLinearGroup.reindexKerKottwitzHom v e`: reindexing along a bijection `e` of the
  index types, as an isomorphism between the kernels of the Kottwitz homomorphisms.
* `MonoidHom.TwistedConjClasses.kottwitzInvariant hv`: the Kottwitz invariant of a class.

## Main results

* `Matrix.GeneralLinearGroup.toAdd_kottwitzHom_scalar`: the value at a scalar matrix.
* `Matrix.GeneralLinearGroup.mem_ker_kottwitzHom_iff`: the kernel of `kottwitzHom v` consists of the
  matrices whose determinant has order zero.
* `Matrix.GeneralLinearGroup.mem_ker_kottwitzHom_discreteNormalization_iff`: this kernel in terms of
  the normalized valuation of a rank-one discrete valuation.
* `Matrix.GeneralLinearGroup.range_map_le_ker_kottwitzHom`: the Kottwitz homomorphism is trivial on
  integral matrices with integral inverse.
* `MonoidHom.TwistedConjClasses.toCoinvariants_kottwitzHom`: this is the general construction
  `MonoidHom.TwistedConjClasses.toCoinvariants` for the homomorphism `b ↦ ord (det b)` and the
  trivial action on `ℤ`.
* `MonoidHom.TwistedConjClasses.kottwitzInvariant_surjective`: in positive rank every integer is a
  Kottwitz invariant, if `v` is surjective.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §4.
-/

public section

open scoped WithZero

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]

namespace Matrix.GeneralLinearGroup

variable [CommRing R] (v : Valuation R ℤᵐ⁰)

/-- The **Kottwitz homomorphism** of `GL_n` for a `ℤᵐ⁰`-valued valuation: the additive order of the
determinant. -/
def kottwitzHom : GeneralLinearGroup ι R →* Multiplicative ℤ :=
  (v.powChar (Multiplicative.ofAdd (-1))).comp det

/-- The Kottwitz homomorphism sends `b` to the order of `det b`. -/
@[simp]
theorem toAdd_kottwitzHom_apply (b : GeneralLinearGroup ι R) :
    (kottwitzHom v b).toAdd = v.ord (b : Matrix ι ι R).det := by
  simp [kottwitzHom, Valuation.ord_def]

/-- The Kottwitz homomorphism sends the scalar matrix of `u` to `n` times the order of `u`. -/
theorem toAdd_kottwitzHom_scalar (u : Rˣ) :
    (kottwitzHom v (scalar ι u)).toAdd = Fintype.card ι * v.ord (u : R) := by
  rw [toAdd_kottwitzHom_apply, ← val_det_apply, det_scalar, Units.val_pow_eq_pow_val, v.ord_pow]

variable {v} in
/-- An invertible matrix lies in the kernel of the Kottwitz homomorphism if and only if its
determinant has order zero. -/
theorem mem_ker_kottwitzHom_iff {b : GeneralLinearGroup ι R} :
    b ∈ (kottwitzHom v).ker ↔ v.ord (b : Matrix ι ι R).det = 0 := by
  rw [MonoidHom.mem_ker, ← toAdd_kottwitzHom_apply, toAdd_eq_zero]

/-- A matrix lies in the kernel of the Kottwitz homomorphism for the normalization of a rank-one
discrete valuation if and only if the normalized valuation of its determinant is trivial. -/
theorem mem_ker_kottwitzHom_discreteNormalization_iff {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation R Γ₀} [w.IsRankOneDiscrete]
    {b : GeneralLinearGroup ι R} :
    b ∈ (kottwitzHom w.discreteNormalization).ker ↔ w.normalizedValuation (det b) = 1 := by
  rw [mem_ker_kottwitzHom_iff, ← val_det_apply, ← w.toAdd_normalizedValuation_apply, toAdd_eq_zero]

section Reindex

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)

/-- Reindexing along a bijection `e : ι ≃ κ`, as an isomorphism between the kernels of the Kottwitz
homomorphisms, the groups of the matrices whose determinant has order zero. -/
def reindexKerKottwitzHom : (kottwitzHom (ι := ι) v).ker ≃* (kottwitzHom (ι := κ) v).ker :=
  TauCeti.Subgroup.congrOfMapEq (e.reindexGL R) <| by
    ext g
    obtain ⟨g, rfl⟩ := (e.reindexGL R).surjective g
    rw [Equiv.mem_map_reindexGL_iff, Equiv.reindexGL_symm_apply_reindexGL, mem_ker_kottwitzHom_iff,
      mem_ker_kottwitzHom_iff, ← val_det_apply, ← val_det_apply, Equiv.det_reindexGL]

@[simp]
theorem coe_reindexKerKottwitzHom_apply (g : (kottwitzHom (ι := ι) v).ker) :
    (reindexKerKottwitzHom v e g : GL κ R) = e.reindexGL R g :=
  TauCeti.Subgroup.coe_congrOfMapEq_apply _ _ g

theorem coe_reindexKerKottwitzHom_symm_apply (g : (kottwitzHom (ι := κ) v).ker) :
    ((reindexKerKottwitzHom v e).symm g : GL ι R) = e.symm.reindexGL R g := by
  rw [← Equiv.reindexGL_symm]
  exact TauCeti.Subgroup.coe_congrOfMapEq_symm_apply _ _ g

/-- Reindexing along the identity is the identity. -/
@[simp]
theorem reindexKerKottwitzHom_refl : reindexKerKottwitzHom v (Equiv.refl ι) = .refl _ := by
  ext1 g
  exact Subtype.ext (by simp)

/-- The inverse of reindexing along `e` is reindexing along `e.symm`. -/
@[simp]
theorem reindexKerKottwitzHom_symm :
    (reindexKerKottwitzHom v e).symm = reindexKerKottwitzHom v e.symm := by
  ext1 g
  exact Subtype.ext (by simp [coe_reindexKerKottwitzHom_symm_apply])

/-- Reindexing along `e` and then along `e'` is reindexing along their composition. -/
@[simp]
theorem reindexKerKottwitzHom_trans_reindexKerKottwitzHom {μ : Type*} [Fintype μ] [DecidableEq μ]
    (e' : κ ≃ μ) : (reindexKerKottwitzHom v e).trans (reindexKerKottwitzHom v e') =
      reindexKerKottwitzHom v (e.trans e') := by
  ext1 g
  exact Subtype.ext (by simp [← Equiv.reindexGL_trans_reindexGL])

end Reindex

variable {v} in
/-- If `σ` preserves `v`, it preserves the Kottwitz homomorphism. -/
theorem kottwitzHom_map {σ : R →+* R} (hv : ∀ x, v (σ x) = v x) (b : GeneralLinearGroup ι R) :
    kottwitzHom v (map σ b) = kottwitzHom v b := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_kottwitzHom_apply, toAdd_kottwitzHom_apply, ← val_det_apply, GeneralLinearGroup.map_det]
  simp [Valuation.ord_def, hv]

variable {v} in
/-- If `v` is at most `1` on the image of `f : S →+* R`, the matrices in the image of `GL_n(S)` lie
in the kernel of the Kottwitz homomorphism. -/
theorem range_map_le_ker_kottwitzHom {S : Type*} [CommRing S] {f : S →+* R}
    (hf : ∀ x, v (f x) ≤ 1) : (map (n := ι) f).range ≤ (kottwitzHom v).ker := by
  rintro _ ⟨g, rfl⟩
  let := f.toAlgebra
  have hone : v (f (g : Matrix ι ι S).det) = 1 :=
    Valuation.Integers.one_of_isUnit' (det g).isUnit hf
  rw [MonoidHom.mem_ker, ← toAdd_eq_zero, toAdd_kottwitzHom_apply, ← val_det_apply,
    GeneralLinearGroup.map_det]
  simp [Valuation.ord_def, hone]

end Matrix.GeneralLinearGroup

namespace MonoidHom.TwistedConjClasses

open Matrix GeneralLinearGroup

section CommRing

variable [CommRing R] {v : Valuation R ℤᵐ⁰} {σ : R →+* R} (hv : ∀ x, v (σ x) = v x)

/-- The **Kottwitz invariant** of a `σ`-conjugacy class in `GL_n(R)`, for an endomorphism `σ` which
preserves the `ℤᵐ⁰`-valued valuation `v`: the class of `b` has the invariant `ord (det b)`. -/
def kottwitzInvariant : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses → ℤ :=
  lift (fun b ↦ (kottwitzHom v b).toAdd) fun g b ↦ by
    simp only [_root_.map_mul, _root_.map_inv, kottwitzHom_map hv, mul_inv_cancel_comm]

/-- The Kottwitz invariant of the class of `b` is the order of `det b`. -/
@[simp]
theorem kottwitzInvariant_mk (b : GeneralLinearGroup ι R) :
    kottwitzInvariant hv (mk (GeneralLinearGroup.map σ) b) = v.ord (b : Matrix ι ι R).det :=
  (lift_mk _ _ b).trans (toAdd_kottwitzHom_apply v b)

/-- The Kottwitz invariant of `GL_n` is the abstract one attached to the homomorphism
`b ↦ ord (det b)`, for the trivial action on `ℤ`. -/
theorem toCoinvariants_kottwitzHom (c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses) :
    toCoinvariants (τ := AddEquiv.refl ℤ) (kottwitzHom v)
        (fun b ↦ by rw [kottwitzHom_map hv, AddEquiv.refl_apply]) c =
      Representation.Coinvariants.mk _ (kottwitzInvariant hv c) := by
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  rw [toCoinvariants_mk, toAdd_kottwitzHom_apply, kottwitzInvariant_mk]

/-- The Kottwitz invariant of the class of a diagonal matrix is the sum of the orders of its
entries. -/
theorem kottwitzInvariant_mk_diagonal (u : ι → Rˣ) :
    kottwitzInvariant hv (mk (GeneralLinearGroup.map σ) (GeneralLinearGroup.diagonal u)) =
      ∑ i, v.ord (u i : R) := by
  rw [kottwitzInvariant_mk, coe_diagonal_apply, det_diagonal,
    v.ord_prod _ fun i _ ↦ ((u i).isUnit.map v).ne_zero]

end CommRing

/-- In positive rank every integer is the Kottwitz invariant of a class, if the valuation is
surjective. -/
theorem kottwitzInvariant_surjective [Nonempty ι] [Field R] {v : Valuation R ℤᵐ⁰} {σ : R →+* R}
    (hv : ∀ x, v (σ x) = v x) (hs : Function.Surjective v) :
    Function.Surjective (kottwitzInvariant (ι := ι) hv) := fun m ↦ by
  obtain ⟨x, hx⟩ := hs (WithZero.exp (-m))
  have hx0 : x ≠ 0 := v.ne_zero_iff.1 (hx ▸ WithZero.exp_ne_zero)
  obtain ⟨b, hb⟩ := det_surjective (n := ι) (Units.mk0 x hx0)
  refine ⟨mk _ b, ?_⟩
  rw [kottwitzInvariant_mk, ← val_det_apply, hb, Units.val_mk0, Valuation.ord_def, hx,
    WithZero.log_exp, neg_neg]

end MonoidHom.TwistedConjClasses
