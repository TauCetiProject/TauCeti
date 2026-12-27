/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.Fin
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.SpecificGroups.Cyclic.GeneratingTuples
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Basic

/-!
# `GL₂(ℤ/Nℤ)` is the automorphism group of `(ℤ/Nℤ)²`

Every additive map between `ℤ/Nℤ`-modules is `ℤ/Nℤ`-linear (`ZMod.map_smul`), so the group
automorphisms of `(ℤ/Nℤ)²` are its linear automorphisms, and those are the invertible `2 × 2`
matrices over `ℤ/Nℤ` in the standard basis (`Module.Basis.toGL`). The group `(ℤ/Nℤ)²` is written
multiplicatively, as `Multiplicative (ZMod N × ZMod N)`, as for the homomorphisms out of it in
`TauCeti.zmodProdMonoidHomEquiv`.

A matrix `g = !![a, b; c, d]` acts on column vectors, `(x, y) ↦ (a x + b y, c x + d y)`
(`TauCeti.zmodProdMulAutEquiv_apply`). Precomposing a homomorphism `φ : (ℤ/Nℤ)² →* G` with this
automorphism replaces the pair `(P, Q) = (φ (1, 0), φ (0, 1))` by `(aP + cQ, bP + dQ)`: it is the
right action of `g` on the row vector `(P, Q)`, the convention used by Katz and Mazur for level
structures on elliptic curves. The actions of `GL₂(ℤ/Nℤ)` on full level structures
(`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction`,
`TauCeti.AlgebraicGeometry.ModuliProblem.gammaAction`) are instead the adjugate right action: they
precompose with the automorphism of the adjugate transpose `adj(g)ᵀ`
(`Matrix.GeneralLinearGroup.adjugateTranspose`), sending the column frame `(P, Q)ᵀ` to
`adj(g) (P, Q)ᵀ = (dP - bQ, -cP + aQ)ᵀ`; in the source coordinates `(A, B) = (Q, -P)` this is the
row action `(A, B) g = (aA + cB, bA + dB)` above.

For `N ≠ 0`, the group `GL₂(ℤ/Nℤ)` acts transitively on the embeddings of `ℤ/Nℤ`, and on those of
`(ℤ/mℤ)²` for `m ∣ N`, into `(ℤ/Nℤ)²`. The stabiliser of the standard embedding of `(ℤ/mℤ)²`,
multiplication by `N/m`, consists of the matrices congruent to the identity modulo `m`.

## Main definitions

* `TauCeti.zmodProdMulAutEquiv N`: the group isomorphism `GL₂(ℤ/Nℤ) ≃* Aut((ℤ/Nℤ)²)`.
* `TauCeti.zmodProdMulCastHom k h`: multiplication by `k`, as a homomorphism from `(ℤ/mℤ)²` to
  `(ℤ/nℤ)²` for `m * k = n`.

## Main results

* `TauCeti.zmodProdMulAutEquiv_apply`: the automorphism of a matrix is multiplication of column
  vectors by it.
* `TauCeti.coe_zmodProdMulAutEquiv_symm_apply`: the matrix of an automorphism `σ` has columns
  `σ (1, 0)` and `σ (0, 1)`.
* `TauCeti.exists_zmodProdMulAutEquiv_comp_inr_eq`: every embedding of `ℤ/Nℤ` into `(ℤ/Nℤ)²` is the
  second coordinate embedding followed by an invertible matrix.
* `TauCeti.exists_zmodProdMulAutEquiv_comp_zmodProdMulCastHom_eq`: every embedding of `(ℤ/mℤ)²` into
  `(ℤ/nℤ)²` is multiplication by `n/m` followed by an invertible matrix.
* `TauCeti.zmodProdMulAutEquiv_comp_zmodProdMulCastHom_eq_iff`: a matrix fixes multiplication by
  `n/m` exactly when it is the identity modulo `m`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.1 and §7.1, for the action of
  `GL₂(ℤ/Nℤ)` on level structures.
-/

public section

open scoped MatrixGroups

namespace TauCeti

variable (N : ℕ)

/-- **`GL₂(ℤ/Nℤ)` is the automorphism group of `(ℤ/Nℤ)²`.** An invertible matrix acts on
`(ℤ/Nℤ)²` by multiplication of column vectors (`zmodProdMulAutEquiv_apply`), and every group
automorphism of `(ℤ/Nℤ)²` arises from a unique invertible matrix, whose columns are the images of
`(1, 0)` and `(0, 1)` (`coe_zmodProdMulAutEquiv_symm_apply`). -/
noncomputable def zmodProdMulAutEquiv :
    GL (Fin 2) (ZMod N) ≃* MulAut (Multiplicative (ZMod N × ZMod N)) where
  toFun g := AddEquiv.toMultiplicative ((Module.Basis.finTwoProd (ZMod N)).toGL.symm g).toAddEquiv
  invFun σ := (Module.Basis.finTwoProd (ZMod N)).toGL
    { AddEquiv.toMultiplicative.symm σ with
      map_smul' := ZMod.map_smul (AddEquiv.toMultiplicative.symm σ) }
  left_inv g := (congrArg _ (LinearEquiv.ext fun _ ↦ by simp)).trans (MulEquiv.apply_symm_apply _ g)
  right_inv _ := MulEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := MulEquiv.ext fun _ ↦ by simp

variable {N}

/-- The automorphism of `(ℤ/Nℤ)²` of an invertible matrix `g` is multiplication of column vectors
by `g`: it sends `(x, y)` to `(g₀₀ x + g₀₁ y, g₁₀ x + g₁₁ y)`. -/
@[simp]
theorem zmodProdMulAutEquiv_apply (g : GL (Fin 2) (ZMod N)) (x y : ZMod N) :
    zmodProdMulAutEquiv N g (.ofAdd (x, y)) =
      .ofAdd (g 0 0 * x + g 0 1 * y, g 1 0 * x + g 1 1 * y) := by
  simp [zmodProdMulAutEquiv]

/-- The matrix of an automorphism `σ` of `(ℤ/Nℤ)²` has columns the images `σ (1, 0)` and
`σ (0, 1)` of the standard basis vectors. -/
@[simp]
theorem coe_zmodProdMulAutEquiv_symm_apply (σ : MulAut (Multiplicative (ZMod N × ZMod N))) :
    ((zmodProdMulAutEquiv N).symm σ : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      !![(σ (.ofAdd (1, 0))).toAdd.1, (σ (.ofAdd (0, 1))).toAdd.1;
        (σ (.ofAdd (1, 0))).toAdd.2, (σ (.ofAdd (0, 1))).toAdd.2] := by
  obtain ⟨g, rfl⟩ := (zmodProdMulAutEquiv N).surjective σ
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### Embeddings into `(ℤ/Nℤ)²` -/

/-- For `N ≠ 0`, every injective endomorphism of `(ℤ/Nℤ)²` is given by an invertible matrix. -/
theorem exists_zmodProdMulAutEquiv_eq [NeZero N]
    {χ : Multiplicative (ZMod N × ZMod N) →* Multiplicative (ZMod N × ZMod N)}
    (hχ : Function.Injective χ) :
    ∃ g : GL (Fin 2) (ZMod N), (zmodProdMulAutEquiv N g).toMonoidHom = χ :=
  ⟨(zmodProdMulAutEquiv N).symm (.ofBijective χ (Finite.injective_iff_bijective.mp hχ)),
    MonoidHom.ext fun _ ↦ by simp⟩

/-- **`GL₂(ℤ/Nℤ)` acts transitively on the embeddings of `ℤ/Nℤ` into `(ℤ/Nℤ)²`** for `N ≠ 0`: every
injective homomorphism `χ : ℤ/Nℤ → (ℤ/Nℤ)²` is `y ↦ (0, y)` followed by an invertible matrix. Its
second column is the unimodular vector `χ 1`. -/
theorem exists_zmodProdMulAutEquiv_comp_inr_eq [NeZero N]
    {χ : Multiplicative (ZMod N) →* Multiplicative (ZMod N × ZMod N)} (hχ : Function.Injective χ) :
    ∃ g : GL (Fin 2) (ZMod N), (zmodProdMulAutEquiv N g).toMonoidHom.comp
      (AddMonoidHom.toMultiplicative (AddMonoidHom.inr (ZMod N) (ZMod N))) = χ := by
  have hχ1 : addOrderOf (χ (.ofAdd 1)).toAdd = N := by
    rw [← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd, orderOf_injective χ hχ,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  obtain ⟨g, h₀, h₁⟩ := ((ZMod.addOrderOf_prod_eq_iff_isCoprime _).mp hχ1).exists_SL2_col 1
  refine ⟨g, MonoidHom.ext_mzmod (Multiplicative.toAdd.injective (Prod.ext ?_ ?_))⟩ <;>
    simp [h₀, h₁]

section MulCast

variable {m n k : ℕ} (h : m * k = n)

variable (k) in
/-- **Multiplication by `k`** as a homomorphism `(ℤ/mℤ)² → (ℤ/nℤ)²`, for `m * k = n`: the map
`ZMod.mulCastHom` on both coordinates. -/
def zmodProdMulCastHom : Multiplicative (ZMod m × ZMod m) →* Multiplicative (ZMod n × ZMod n) :=
  AddMonoidHom.toMultiplicative ((ZMod.mulCastHom k h).prodMap (ZMod.mulCastHom k h))

/-- Multiplication by `k` sends `(x, y)` to `(k x, k y)`. -/
@[simp]
theorem zmodProdMulCastHom_ofAdd (x y : ZMod m) :
    zmodProdMulCastHom k h (.ofAdd (x, y)) =
      .ofAdd (ZMod.mulCastHom k h x, ZMod.mulCastHom k h y) :=
  (rfl)

/-- Multiplication by `k ≠ 0` embeds `(ℤ/mℤ)²` into `(ℤ/nℤ)²`. -/
theorem zmodProdMulCastHom_injective (hk : k ≠ 0) : Function.Injective (zmodProdMulCastHom k h) :=
  (ZMod.mulCastHom_injective k h hk).prodMap (ZMod.mulCastHom_injective k h hk)

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem zmodProdMulCastHom_one : zmodProdMulCastHom 1 (mul_one m) = MonoidHom.id _ :=
  MonoidHom.ext fun x ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp

/-- Multiplication by `k` and then by `k'` is multiplication by `k * k'`. -/
theorem zmodProdMulCastHom_comp_zmodProdMulCastHom {n' k' : ℕ} (h' : n * k' = n')
    (h'' : m * (k * k') = n') :
    (zmodProdMulCastHom k' h').comp (zmodProdMulCastHom k h) = zmodProdMulCastHom (k * k') h'' :=
  MonoidHom.ext fun x ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp only [MonoidHom.comp_apply, zmodProdMulCastHom_ofAdd,
      ZMod.mulCastHom_mulCastHom k h k' h' h'']

/-- Multiplication by `k` carries the action of the reduction of `g` modulo `m` to that of `g`. -/
theorem zmodProdMulAutEquiv_comp_zmodProdMulCastHom (g : GL (Fin 2) (ZMod n)) :
    (zmodProdMulAutEquiv n g).toMonoidHom.comp (zmodProdMulCastHom k h) =
      (zmodProdMulCastHom k h).comp (zmodProdMulAutEquiv m
        (Matrix.GeneralLinearGroup.map (ZMod.castHom (Dvd.intro k h) (ZMod m)) g)).toMonoidHom := by
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
  simp [-ZMod.castHom_apply, ZMod.mulCastHom_castHom_mul]

/-- **The stabiliser of `(ℤ/mℤ)² ⊆ (ℤ/nℤ)²`**: an invertible matrix over `ℤ/nℤ` fixes the embedding
of `(ℤ/mℤ)²` by multiplication by `k ≠ 0` exactly when it is the identity modulo `m`. -/
theorem zmodProdMulAutEquiv_comp_zmodProdMulCastHom_eq_iff (hk : k ≠ 0) {g : GL (Fin 2) (ZMod n)} :
    (zmodProdMulAutEquiv n g).toMonoidHom.comp (zmodProdMulCastHom k h) = zmodProdMulCastHom k h ↔
      Matrix.GeneralLinearGroup.map (ZMod.castHom (Dvd.intro k h) (ZMod m)) g = 1 := by
  rw [zmodProdMulAutEquiv_comp_zmodProdMulCastHom,
    ← map_eq_one_iff _ (zmodProdMulAutEquiv m).injective, ← MulEquiv.toMonoidHom_injective.eq_iff]
  exact MonoidHom.cancel_left (g := zmodProdMulCastHom k h) (f₂ := .id _)
    (zmodProdMulCastHom_injective h hk)

/-- For `n = m * k ≠ 0`, the elements of `(ℤ/nℤ)²` killed by `m` are the multiples of `k`. -/
theorem mem_range_zmodProdMulCastHom_iff [NeZero n] {z : Multiplicative (ZMod n × ZMod n)} :
    z ∈ (zmodProdMulCastHom k h).range ↔ z ^ m = 1 := by
  have hm : m ≠ 0 := left_ne_zero_of_mul (h ▸ NeZero.ne n)
  have key (y : ZMod n) : (∃ x, ZMod.mulCastHom k h x = y) ↔ m • y = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_mul_eq_zero_iff k h hm]
    exact (ZMod.exact_mulCastHom_castHom k h y).symm
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
  rw [← ofAdd_nsmul, ofAdd_eq_one, Prod.smul_mk, Prod.mk_eq_zero, ← key, ← key]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨_, congrArg (·.toAdd.1) hx⟩, ⟨_, congrArg (·.toAdd.2) hx⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    exact ⟨.ofAdd (x, y), zmodProdMulCastHom_ofAdd h x y⟩

/-- **`GL₂(ℤ/nℤ)` acts transitively on the embeddings of `(ℤ/mℤ)²` into `(ℤ/nℤ)²`** for
`n = m * k ≠ 0`: every injective homomorphism is multiplication by `k` followed by an invertible
matrix. It takes values in the multiples of `k`, so it is multiplication by `k` after an
automorphism of `(ℤ/mℤ)²`, whose matrix lifts to `GL₂(ℤ/nℤ)`. -/
theorem exists_zmodProdMulAutEquiv_comp_zmodProdMulCastHom_eq [NeZero n]
    {χ : Multiplicative (ZMod m × ZMod m) →* Multiplicative (ZMod n × ZMod n)}
    (hχ : Function.Injective χ) :
    ∃ g : GL (Fin 2) (ZMod n),
      (zmodProdMulAutEquiv n g).toMonoidHom.comp (zmodProdMulCastHom k h) = χ := by
  have hk : k ≠ 0 := right_ne_zero_of_mul (h ▸ NeZero.ne n)
  have : NeZero m := ⟨left_ne_zero_of_mul (h ▸ NeZero.ne n)⟩
  have hrange (a) : χ a ∈ (zmodProdMulCastHom k h).range := by
    have ha : a ^ m = 1 := Multiplicative.toAdd.injective (by ext <;> simp)
    rw [mem_range_zmodProdMulCastHom_iff, ← map_pow, ha, map_one]
  let e := MonoidHom.ofInjective (zmodProdMulCastHom_injective h hk)
  let χ' := e.symm.toMonoidHom.comp (χ.codRestrict _ hrange)
  have hχ' : (zmodProdMulCastHom k h).comp χ' = χ :=
    MonoidHom.ext fun a ↦ congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange a⟩)
  obtain ⟨g', hg'⟩ := exists_zmodProdMulAutEquiv_eq (χ := χ')
    (Function.Injective.of_comp (f := zmodProdMulCastHom k h) (by rwa [← MonoidHom.coe_comp, hχ']))
  obtain ⟨g, rfl⟩ := Matrix.GeneralLinearGroup.map_zmod_castHom_surjective (Dvd.intro k h) g'
  exact ⟨g, by rw [zmodProdMulAutEquiv_comp_zmodProdMulCastHom, hg', hχ']⟩

end MulCast

end TauCeti
