/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.Algebra.Lie.Matrix.NegTranspose
import TauCeti.Algebra.Module.ZMod.Exponent
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SemidirectProduct.CyclicTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.PGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut.InverseTranspose

/-!
# The group `𝒢_n` of Clozel, Harris and Taylor

For a commutative ring `R` and a finite index type `n`, the group
`𝒢_n(R) = (GL_n(R) × Rˣ) ⋊ {1, j}` (`TauCeti.CHTGroup n R`) is the semidirect product in which
`j (g, μ) j⁻¹ = (μ (g⁻¹)ᵀ, μ)`. Conjugate self-dual (polarized) Galois representations of a CM
field `F` with totally real subfield `F⁺` are homomorphisms `G_{F⁺} → 𝒢_n(R)` sending `G_F` to the
identity component `GL_n(R) × Rˣ`, the range of `SemidirectProduct.inl` (Mathlib's
`SemidirectProduct.range_inl_eq_ker_rightHom` identifies it with the kernel of
`SemidirectProduct.rightHom`); their deformation theory takes place in the groups `𝒢_n(A)`.
The multiplier `ν : 𝒢_n(R) → Rˣ` (`TauCeti.CHTGroup.multiplier`) is `(g, μ) ↦ μ` with `ν(j) = -1`,
and `𝒢_n(R)` is functorial in `R` (`TauCeti.CHTGroup.map`).

The Lie algebra `Mₙ(R)` of `GL_n` carries the adjoint representation of `𝒢_n(R)`
(`TauCeti.CHTGroup.adjoint`): `(g, μ)` acts by conjugation by `g` and `j` by `X ↦ -Xᵀ`. Its
invariants are the scalars `a · 1` with `2a = 0`
(`TauCeti.CHTGroup.mem_invariants_adjoint_iff`). They vanish when `2` is not a zero divisor, but
in characteristic two `j` acts by the transpose and every scalar matrix is invariant; this is one
of the ways in which polarized deformation theory at `p = 2` differs from that at odd `p`.

Two further computations single out the features of `𝒢_n` used at `p = 2`. Conjugation by the
element `(1, a)` of the `GL_1` factor fixes the identity component pointwise but sends `(B, b) j` to
`(a⁻¹ B, b) j` (`TauCeti.CHTGroup.inl_one_mul_inl_mul_j_mul_inv`), so it is not induced by a scalar
matrix when `a` is not a square. And an element `(S, m) j` is an involution of multiplier `-1`,
as the image of a complex conjugation under an odd polarized representation must be, exactly when
`m = 1` and `S` is symmetric
(`TauCeti.CHTGroup.inl_mul_j_sq_eq_one_and_multiplier_eq_neg_one_iff`).

The square of every element `γ` lies in the identity component, `γ² = (h_γ, ν(γ)²)` with
`h_γ ∈ GL_n(R)` (`TauCeti.CHTGroup.squareGL`). For `γ` outside the identity component the
conjugacy class of `h_γ` in `GL_n(R)` depends only on that of `γ` in `𝒢_n(R)`
(`TauCeti.CHTGroup.exists_squareGL_conj_eq`); inside it, conjugation by `j` replaces `h_γ` by
`ν(γ)²` times its inverse transpose. The eigenvalues of `h_γ` are what conditions on Frobenius
elements at inert places of `F⁺` refer to, since the square of such an element is a Frobenius
element of `F`.

## Main definitions

* `TauCeti.CHTGroup n R`: the group `𝒢_n(R)`, with `TauCeti.CHTGroup.j` the element `j`.
* `TauCeti.CHTGroup.multiplier`: the multiplier character `ν : 𝒢_n(R) →* Rˣ`.
* `TauCeti.CHTGroup.squareGL`: the component `h_γ` of `γ²` in `GL_n(R)`.
* `TauCeti.CHTGroup.map`: the homomorphism `𝒢_n(R) →* 𝒢_n(S)` induced by `R →+* S`.
* `TauCeti.CHTGroup.adjoint`: the adjoint representation of `𝒢_n(R)` on `Mₙ(R)`.

## Main results

* `TauCeti.CHTGroup.j_mul_inl_mul_j`: `j (g, μ) j = (μ (g⁻¹)ᵀ, μ)`, and `j² = 1`
  (`TauCeti.CHTGroup.j_mul_j`).
* `TauCeti.CHTGroup.eq_inl_or_eq_inl_mul_j`: every element is `(g, μ)` or `(g, μ) j`.
* `TauCeti.CHTGroup.inl_mul_j_sq`: `((S, m) j)² = (m S (S⁻¹)ᵀ, m²)`.
* `TauCeti.CHTGroup.inl_mul_j_sq_eq_one_and_multiplier_eq_neg_one_iff`: `(S, m) j` squares to
  `1` and has multiplier `-1` exactly when `m = 1` and `S = Sᵀ`.
* `TauCeti.CHTGroup.inl_mul_inl_mul_j_mul_inv`: conjugation by `(g, a)` sends `(B, b) j` to
  `(a⁻¹ g B gᵀ, b) j`; `TauCeti.CHTGroup.inl_one_mul_inl_mul_j_mul_inv` is the case `g = 1`.
* `TauCeti.CHTGroup.map_id`, `TauCeti.CHTGroup.map_comp`, `TauCeti.CHTGroup.multiplier_map`
  and `TauCeti.CHTGroup.adjoint_map`: functoriality in the coefficient ring.
* `TauCeti.CHTGroup.mem_ker_map_iff`: the kernel of `𝒢_n(R) → 𝒢_n(S)` consists of the elements
  of the identity component whose components both map to `1`.
* `TauCeti.CHTGroup.isPGroup_ker_map`: the kernel of `𝒢_n(R) → 𝒢_n(S)` is a `p`-group when `p` is
  nilpotent in `R` and the kernel of `R → S` consists of nilpotent elements.
* `TauCeti.CHTGroup.sq_eq_inl`: `γ² = (h_γ, ν(γ)²)`.
* `TauCeti.CHTGroup.exists_conj_eq_inl_conj`: outside the identity component, every conjugate is a
  conjugate by an element of the identity component.
* `TauCeti.CHTGroup.exists_squareGL_conj_eq`: for `γ` outside the identity component, conjugating
  `γ` conjugates `h_γ` by an element of `GL_n(R)`.
* `TauCeti.CHTGroup.mem_invariants_adjoint_iff`: the invariants of `Mₙ(R)` are the scalars `a · 1`
  with `2a = 0`; hence `TauCeti.CHTGroup.invariants_adjoint_eq_bot` when `2` is not a zero divisor
  and `TauCeti.CHTGroup.scalar_mem_invariants_adjoint` when `2 = 0`.

## Implementation notes

The group `{1, j}` is `Multiplicative (ZMod 2)`, with `j` the image of `Multiplicative.ofAdd 1`.
The index type `n` is arbitrary; `𝒢_n` in the usual notation is `TauCeti.CHTGroup (Fin n) R`. Only
the groups of points are defined here, not the group scheme over `ℤ` they come from.

## References

* L. Clozel, M. Harris, R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l Galois
  representations*, Publ. Math. IHÉS 108 (2008), §2.1.
* J. Thorne, *A 2-adic automorphy lifting theorem for unitary groups over CM fields*, Math. Z. 285
  (2017), §2.
-/

public section

open Matrix SemidirectProduct

namespace TauCeti

namespace CHTGroup

open GeneralLinearGroup

variable (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R]

/-- The involution `(g, μ) ↦ (μ (g⁻¹)ᵀ, μ)` of `GL_n(R) × Rˣ`, by which the element `j` of the
group `𝒢_n(R)` acts on its identity component by conjugation. -/
def involution : (GL n R × Rˣ) ≃* (GL n R × Rˣ) where
  toFun x := (x.2 • inverseTranspose x.1, x.2)
  invFun x := (x.2 • inverseTranspose x.1, x.2)
  left_inv x := by
    ext : 1
    · simp [inverseTranspose_smul, smul_smul]
    · rfl
  right_inv x := by
    ext : 1
    · simp [inverseTranspose_smul, smul_smul]
    · rfl
  map_mul' x y := by
    ext : 1
    · apply Units.ext
      simp [Units.val_smul, smul_mul_smul_comm]
    · rfl

variable {n R} in
/-- `involution` sends `(g, μ)` to `(μ (g⁻¹)ᵀ, μ)`. -/
@[simp]
theorem involution_apply (x : GL n R × Rˣ) :
    involution n R x = (x.2 • inverseTranspose x.1, x.2) :=
  (rfl)

/-- `involution` is an involution. -/
@[simp]
theorem involution_mul_self : involution n R * involution n R = 1 := by
  ext x : 2
  · simp [inverseTranspose_smul, smul_smul]
  · rfl

/-- The action of `C₂ = {1, j}` on `GL_n(R) × Rˣ` in which `j` acts by `involution`. -/
noncomputable def action : Multiplicative (ZMod 2) →* MulAut (GL n R × Rˣ) :=
  (zmodMonoidHomEquiv 2 _).symm ⟨involution n R, by rw [sq, involution_mul_self]⟩

/-- The generator of `C₂` acts by `involution`. -/
@[simp]
theorem action_ofAdd_one : action n R (.ofAdd 1) = involution n R :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

end CHTGroup

/-- **The group `𝒢_n(R)` of Clozel, Harris and Taylor**: the semidirect product
`(GL_n(R) × Rˣ) ⋊ {1, j}` in which `j (g, μ) j⁻¹ = (μ (g⁻¹)ᵀ, μ)`. -/
abbrev CHTGroup (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :=
  (GL n R × Rˣ) ⋊[CHTGroup.action n R] Multiplicative (ZMod 2)

namespace CHTGroup

open GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

variable (n R) in
/-- The element `j` of `𝒢_n(R)`, the generator of the factor `{1, j}`. -/
noncomputable def j : CHTGroup n R := inr (.ofAdd 1)

/-- `j` lies over the generator of `{1, j}`. -/
@[simp]
theorem right_j : (j n R).right = .ofAdd 1 := (rfl)

/-- `j` has trivial component in `GL_n(R) × Rˣ`. -/
@[simp]
theorem left_j : (j n R).left = 1 := (rfl)

/-- `j² = 1`. -/
@[simp]
theorem j_mul_j : j n R * j n R = 1 := by
  rw [j, ← map_mul, ofAdd_one_mul_ofAdd_one, map_one]

/-- `j` is its own inverse. -/
@[simp]
theorem j_inv : (j n R)⁻¹ = j n R :=
  inv_eq_of_mul_eq_one_right j_mul_j

/-- Conjugation by `j`: `j (g, μ) j = (μ (g⁻¹)ᵀ, μ)`. -/
theorem j_mul_inl_mul_j (x : GL n R × Rˣ) :
    j n R * inl x * j n R = inl (x.2 • inverseTranspose x.1, x.2) := by
  calc j n R * inl x * j n R = j n R * inl x * (j n R)⁻¹ := by rw [j_inv]
    _ = inl (action n R (.ofAdd 1) x) := by rw [j, ← map_inv, inl_aut]
    _ = _ := by simp

/-- Moving `j` past an element of the identity component: `j (g, μ) = (μ (g⁻¹)ᵀ, μ) j`. -/
theorem j_mul_inl (x : GL n R × Rˣ) :
    j n R * inl x = inl (x.2 • inverseTranspose x.1, x.2) * j n R := by
  rw [← j_mul_inl_mul_j, mul_assoc, j_mul_j, mul_one]

/-- Every element of `𝒢_n(R)` is `(g, μ)`, in the identity component, or `(g, μ) j`. -/
theorem eq_inl_or_eq_inl_mul_j (x : CHTGroup n R) : x = inl x.left ∨ x = inl x.left * j n R := by
  rcases Multiplicative.eq_one_or_eq_ofAdd_one x.right with h | h
  · exact .inl (by ext <;> simp [h])
  · exact .inr (by ext <;> simp [h, j])

/-- The multiplier character `ν : 𝒢_n(R) →* Rˣ`, with `ν(g, μ) = μ` and `ν(j) = -1`. -/
noncomputable def multiplier : CHTGroup n R →* Rˣ :=
  lift (MonoidHom.snd _ _) (cyclicTwoSign Rˣ) fun c ↦ by
    ext x : 1
    rcases Multiplicative.eq_one_or_eq_ofAdd_one c with rfl | rfl <;> simp

/-- The multiplier of `(g, μ)` is `μ`. -/
@[simp]
theorem multiplier_inl (x : GL n R × Rˣ) : multiplier (inl x : CHTGroup n R) = x.2 := by
  simp [multiplier]

/-- The multiplier of `j` is `-1`. -/
@[simp]
theorem multiplier_j : multiplier (j n R) = -1 := by
  simp [multiplier, j]

/-- The multiplier of `(g, μ) j` is `-μ`. -/
@[simp]
theorem multiplier_inl_mul_j (x : GL n R × Rˣ) :
    multiplier (inl x * j n R : CHTGroup n R) = -x.2 := by
  simp

/-- The element `(1, a)` of the `GL_1` factor commutes with the identity component. -/
theorem commute_inl_one_inl (a : Rˣ) (x : GL n R × Rˣ) :
    Commute (inl (1, a) : CHTGroup n R) (inl x) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  ext : 1
  · simp
  · exact mul_comm _ _

/-- Conjugation of an element `(B, b) j` off the identity component by `(g, a)` gives
`(a⁻¹ g B gᵀ, b) j`; here `gᵀ` is written `inverseTranspose g⁻¹`
(`Matrix.GeneralLinearGroup.coe_inverseTranspose`). So `GL_n(R)` acts on the `GL_n`-components of
such elements by congruence of matrices, and the `GL_1` factor by scaling. -/
theorem inl_mul_inl_mul_j_mul_inv (g : GL n R) (a : Rˣ) (B : GL n R) (b : Rˣ) :
    inl (g, a) * (inl (B, b) * j n R) * (inl (g, a))⁻¹ =
      inl (a⁻¹ • (g * B * inverseTranspose g⁻¹), b) * j n R := by
  rw [← map_inv, mul_assoc, mul_assoc, j_mul_inl, ← mul_assoc,
    ← mul_assoc, ← map_mul, ← map_mul]
  congr 2
  ext : 1
  · apply Units.ext
    simp [Units.val_smul, Matrix.mul_assoc]
  · simp

/-- Conjugation by the element `(1, a)` of the `GL_1` factor sends `(B, b) j` to `(a⁻¹ B, b) j`.
Over a ring in which `a` is not a square, for instance `a = 1 + ε` over `𝔽₂[ε]/(ε²)`, this
conjugation is not induced by a scalar matrix `(c · 1, 1)`, which sends `(B, b) j` to
`(c² B, b) j`. -/
theorem inl_one_mul_inl_mul_j_mul_inv (a : Rˣ) (B : GL n R) (b : Rˣ) :
    inl (1, a) * (inl (B, b) * j n R) * (inl (1, a))⁻¹ = inl (a⁻¹ • B, b) * j n R := by
  simp [inl_mul_inl_mul_j_mul_inv]

/-- The square of an element off the identity component: `((S, m) j)² = (m S (S⁻¹)ᵀ, m²)`. -/
theorem inl_mul_j_sq (S : GL n R) (m : Rˣ) :
    (inl (S, m) * j n R) ^ 2 = inl (m • (S * inverseTranspose S), m ^ 2) := by
  rw [sq, mul_assoc, ← mul_assoc (j n R), j_mul_inl, mul_assoc, j_mul_j, mul_one, ← map_mul]
  congr 1
  ext : 1
  · apply Units.ext
    simp [Units.val_smul]
  · simp [sq]

section squareGL

/-- The component `h_γ` in `GL_n(R)` of the square `γ²` of an element `γ` of `𝒢_n(R)`; the square
lies in the identity component (`TauCeti.CHTGroup.sq_eq_inl`). For `γ = (B, b) j` this is
`b B (B⁻¹)ᵀ`, not the square of `B`. -/
noncomputable def squareGL (x : CHTGroup n R) : GL n R := (x ^ 2).left.1

/-- `h_γ` is the component of `γ²` in `GL_n(R)`. -/
theorem squareGL_def (x : CHTGroup n R) : squareGL x = (x ^ 2).left.1 := (rfl)

/-- The square of an element of `𝒢_n(R)` is `(h_γ, ν(γ)²)`. -/
theorem sq_eq_inl (x : CHTGroup n R) : x ^ 2 = inl (squareGL x, multiplier x ^ 2) := by
  have hx : inl (x ^ 2).left = x ^ 2 := inl_left_of_right_eq_one <| by
    rw [SemidirectProduct.pow_right, Multiplicative.pow_eq_one_of_module_zmod]
  rw [← map_pow, ← hx, multiplier_inl, squareGL, hx]

/-- `h_γ = g²` for `γ = (g, μ)` in the identity component. -/
@[simp]
theorem squareGL_inl (x : GL n R × Rˣ) : squareGL (inl x : CHTGroup n R) = x.1 ^ 2 := by
  rw [squareGL, ← map_pow, left_inl, Prod.pow_fst]

/-- `h_γ = m S (S⁻¹)ᵀ` for `γ = (S, m) j`. -/
@[simp]
theorem squareGL_inl_mul_j (x : GL n R × Rˣ) :
    squareGL (inl x * j n R) = x.2 • (x.1 * inverseTranspose x.1) := by
  rw [squareGL, inl_mul_j_sq, left_inl]

/-- `h_j = 1`, since `j² = 1`. -/
@[simp]
theorem squareGL_j : squareGL (j n R) = 1 := by
  rw [squareGL_def, sq, j_mul_j, one_left, Prod.fst_one]

/-- `h_1 = 1`. -/
@[simp]
theorem squareGL_one : squareGL (1 : CHTGroup n R) = 1 := by
  rw [← map_one inl, squareGL_inl, Prod.fst_one, one_pow]

/-- `h_{γ^k} = h_γ ^ k`. -/
@[simp]
theorem squareGL_pow (x : CHTGroup n R) (k : ℕ) : squareGL (x ^ k) = squareGL x ^ k := by
  rw [squareGL, pow_right_comm, sq_eq_inl, ← map_pow, left_inl, Prod.pow_fst]

/-- The order of `h_γ` divides that of `γ`: the power of `h_γ` by the order of `γ` is `1`. -/
@[simp]
theorem squareGL_pow_orderOf (x : CHTGroup n R) : squareGL x ^ orderOf x = 1 := by
  rw [← squareGL_pow, pow_orderOf_eq_one, squareGL_one]

/-- Off the identity component every conjugate is a conjugate by an element of the identity
component: for `x` outside it, `z x z⁻¹ = w x w⁻¹` for some `w = (g, a)`. If `z` also lies outside
it, then `z = w x` with `w` inside, and `x` commutes with itself. -/
theorem exists_conj_eq_inl_conj {x : CHTGroup n R} (hx : x.right ≠ 1) (z : CHTGroup n R) :
    ∃ w : GL n R × Rˣ, z * x * z⁻¹ = inl w * x * (inl w)⁻¹ := by
  rcases eq_inl_or_eq_inl_mul_j z with hz | hz
  · exact ⟨z.left, by rw [← hz]⟩
  · have hr : (z * x⁻¹).right = 1 := by
      have hzr : z.right = .ofAdd 1 := by rw [hz]; simp
      have hxr := (Multiplicative.eq_one_or_eq_ofAdd_one x.right).resolve_left hx
      rw [mul_right, inv_right, hzr, hxr, mul_inv_cancel]
    have hw : z = inl (z * x⁻¹).left * x := by
      rw [inl_left_of_right_eq_one hr, inv_mul_cancel_right]
    refine ⟨(z * x⁻¹).left, ?_⟩
    conv_lhs => rw [hw]
    group

/-- For `γ` outside the identity component, a conjugate of `γ` in `𝒢_n(R)` has square with
`GL_n(R)`-component conjugate to that of `γ²` in `GL_n(R)`. This fails in the identity component,
where conjugation by `j` replaces `g²` by a multiple of its inverse transpose. -/
theorem exists_squareGL_conj_eq {x : CHTGroup n R} (hx : x.right ≠ 1) (z : CHTGroup n R) :
    ∃ g : GL n R, squareGL (z * x * z⁻¹) = g * squareGL x * g⁻¹ := by
  obtain ⟨w, hw⟩ := exists_conj_eq_inl_conj hx z
  refine ⟨w.1, ?_⟩
  rw [hw, squareGL, conj_pow, sq_eq_inl, ← map_inv, ← map_mul, ← map_mul, left_inl]
  simp

end squareGL

section map

variable {S T : Type*} [CommRing S] [CommRing T]

/-- The homomorphism `𝒢_n(R) →* 𝒢_n(S)` induced by a ring homomorphism `f : R →+* S`, applying
`f` to the entries of `g` and to `μ` and fixing `j`. For the reduction map `A →+* k` of a local
ring to its residue field, its kernel is the group by which lifts to `A` are conjugated
in Thorne's formulation of polarized deformation theory; Clozel, Harris and Taylor conjugate by
the kernel of `GL_n(A) → GL_n(k)` instead, and the two agree when every element of `1 + 𝔪_A` is
a square. -/
noncomputable def map (f : R →+* S) : CHTGroup n R →* CHTGroup n S :=
  SemidirectProduct.map ((GeneralLinearGroup.map f).prodMap (Units.map (f : R →* S)))
    (MonoidHom.id _) fun c ↦ by
      rcases Multiplicative.eq_one_or_eq_ofAdd_one c with rfl | rfl <;> ext x : 2 <;> simp

/-- `map f` applies `f` to `(g, μ)` entrywise. -/
@[simp]
theorem map_inl (f : R →+* S) (x : GL n R × Rˣ) :
    map f (inl x : CHTGroup n R) =
      inl (GeneralLinearGroup.map f x.1, Units.map (f : R →* S) x.2) := by
  simp [map, Prod.map]

/-- `map f` fixes `j`. -/
@[simp]
theorem map_j (f : R →+* S) : map f (j n R) = j n S := by
  simp [map, j]

/-- `map f` preserves the component in `{1, j}`. -/
@[simp]
theorem right_map (f : R →+* S) (x : CHTGroup n R) : (map f x).right = x.right := (rfl)

/-- `map f` applies `f` to the component in `GL_n(R) × Rˣ` entrywise. -/
@[simp]
theorem left_map (f : R →+* S) (x : CHTGroup n R) :
    (map f x).left = (GeneralLinearGroup.map f x.left.1, Units.map (f : R →* S) x.left.2) :=
  (rfl)

/-- An element lies in the kernel of `map f` exactly when it lies in the identity component and
`f` sends both of its components to `1`. -/
theorem mem_ker_map_iff (f : R →+* S) {x : CHTGroup n R} :
    x ∈ (map f).ker ↔ x.right = 1 ∧ GeneralLinearGroup.map f x.left.1 = 1 ∧
      Units.map (f : R →* S) x.left.2 = 1 := by
  rw [MonoidHom.mem_ker, SemidirectProduct.ext_iff, left_map, right_map, one_left, one_right,
    Prod.ext_iff, Prod.fst_one, Prod.snd_one, and_comm]

/-- **Reduction of `𝒢_n` has `p`-group kernel.** If `p` is nilpotent in `R` and the kernel of
`f : R →+* S` consists of nilpotent elements, for instance for `S` the residue field, of
characteristic `p`, of an Artinian local ring `R`, then the kernel of `𝒢_n(R) → 𝒢_n(S)` is a
`p`-group. -/
theorem isPGroup_ker_map {p : ℕ} (f : R →+* S) (hf : RingHom.ker f ≤ nilradical R)
    (hp : IsNilpotent (p : R)) : IsPGroup p (map f : CHTGroup n R →* CHTGroup n S).ker := by
  have hker := (GeneralLinearGroup.isPGroup_ker_map (n := n) f hf hp).ker_prodMap
    (f.isPGroup_ker_unitsMap (fun _ h ↦ mem_nilradical.1 (hf (RingHom.mem_ker.2 h))) hp)
  -- The kernel lies in the identity component, where it is the kernel on `GL_n(R) × Rˣ`.
  rw [map, ker_map_of_injective_right _ _ Function.injective_id]
  exact hker.map inl

/-- The component of the square in `GL_n` is natural in the coefficient ring. -/
@[simp]
theorem squareGL_map (f : R →+* S) (x : CHTGroup n R) :
    squareGL (map f x) = GeneralLinearGroup.map f (squareGL x) := by
  rw [squareGL, ← map_pow, left_map, squareGL]

/-- The multiplier is natural in the coefficient ring. -/
@[simp]
theorem multiplier_map (f : R →+* S) (x : CHTGroup n R) :
    multiplier (map f x) = Units.map (f : R →* S) (multiplier x) := by
  rcases eq_inl_or_eq_inl_mul_j x with h | h <;> rw [h] <;> simp

/-- The identity ring homomorphism induces the identity of `𝒢_n(R)`. -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (CHTGroup n R) := by
  ext x <;> simp [map]

/-- `map` is compatible with composition of ring homomorphisms. -/
theorem map_comp (g : S →+* T) (f : R →+* S) :
    map (g.comp f) = (map g).comp (map f : CHTGroup n R →* CHTGroup n S) := by
  ext x <;> simp [map]

end map

section adjoint

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n R) in
/-- The action of `{1, j}` on `Mₙ(R)`, with `j` acting by negative transpose `X ↦ -Xᵀ`. -/
private noncomputable def negTransposeHom :
    Multiplicative (ZMod 2) →* (Matrix n n R ≃ₗ[R] Matrix n n R) :=
  (zmodMonoidHomEquiv 2 _).symm ⟨(negTransposeLieEquiv n R R).toLinearEquiv,
    LinearEquiv.ext (negTransposeLieEquiv_involutive n R R)⟩

private theorem negTransposeHom_ofAdd_one :
    negTransposeHom n R (.ofAdd 1) = (negTransposeLieEquiv n R R).toLinearEquiv :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

variable (n R) in
/-- The action of the identity component `GL_n(R) × Rˣ` on `Mₙ(R)` by conjugation through the first
factor, that is, by `Matrix.GeneralLinearGroup.innerAut`. -/
private noncomputable def conjHom : GL n R × Rˣ →* (Matrix n n R ≃ₗ[R] Matrix n n R) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R _).toMonoidHom.comp
    (((AlgEquiv.toLinearMapHom R (Matrix n n R)).comp innerAut).toHomUnits.comp
      (MonoidHom.fst _ _))

private theorem conjHom_apply (x : GL n R × Rˣ) (X : Matrix n n R) :
    conjHom n R x X = innerAut x.1 X :=
  (rfl)

/-- Conjugation by `μ (g⁻¹)ᵀ` is conjugation by `g` intertwined with transpose. -/
private theorem conjHom_smul_inverseTranspose (x : GL n R × Rˣ) (X : Matrix n n R) :
    conjHom n R (x.2 • inverseTranspose x.1, x.2) X = (conjHom n R x Xᵀ)ᵀ := by
  rw [conjHom_apply, conjHom_apply, innerAut_units_smul, innerAut_inverseTranspose_apply]

variable (n R) in
/-- The adjoint representation of `𝒢_n(R)` on `Mₙ(R) = Lie GL_n`: `(g, μ)` acts by conjugation by
`g` and `j` by `X ↦ -Xᵀ`. -/
noncomputable def adjoint : Representation R (CHTGroup n R) (Matrix n n R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp <|
    lift (conjHom n R) (negTransposeHom n R) fun c ↦ by
      ext x X : 2
      rcases Multiplicative.eq_one_or_eq_ofAdd_one c with rfl | rfl
      · simp
      · have hsymm : (negTransposeLieEquiv n R R).toLinearEquiv.symm =
            (negTransposeLieEquiv n R R).toLinearEquiv :=
          congrArg LieEquiv.toLinearEquiv (negTransposeLieEquiv_symm n R R)
        simp [negTransposeHom_ofAdd_one, hsymm, conjHom_smul_inverseTranspose]

/-- `(g, μ)` acts on `Mₙ(R)` by conjugation by `g`. -/
@[simp]
theorem adjoint_inl (x : GL n R × Rˣ) (X : Matrix n n R) :
    adjoint n R (inl x) X = x.1 * X * (x.1⁻¹ : GL n R) := by
  simp [adjoint, conjHom_apply]

/-- `j` acts on `Mₙ(R)` by negative transpose. -/
@[simp]
theorem adjoint_j (X : Matrix n n R) : adjoint n R (j n R) X = -Xᵀ := by
  simp [adjoint, j, negTransposeHom_ofAdd_one]

/-- The adjoint representation is natural in the coefficient ring: entrywise application of
`f : R →+* S` intertwines `x` acting on `Mₙ(R)` with its image `map f x` acting on `Mₙ(S)`. -/
theorem adjoint_map {S : Type*} [CommRing S] (f : R →+* S) (x : CHTGroup n R)
    (X : Matrix n n R) : adjoint n S (map f x) (X.map f) = (adjoint n R x X).map f := by
  rcases eq_inl_or_eq_inl_mul_j x with h | h <;> rw [h]
  · simp only [map_inl, adjoint_inl, ← innerAut_apply, map_innerAut_apply]
  · simp only [map_mul, map_inl, map_j, mul_apply_eq_comp, adjoint_inl, adjoint_j,
      ← innerAut_apply, map_innerAut_apply]
    simp [Matrix.map_neg, transpose_map]

/-- **The invariants of the adjoint representation**: a matrix is fixed by `𝒢_n(R)` exactly when
it is a scalar `a · 1` with `2a = 0`. -/
theorem mem_invariants_adjoint_iff {X : Matrix n n R} :
    X ∈ (adjoint n R).invariants ↔ ∃ a : R, 2 * a = 0 ∧ scalar n a = X := by
  have hneg (a : R) : -(scalar n a)ᵀ = scalar n (-a) := by
    rw [map_neg, scalar_apply, diagonal_transpose]
  have htwo (a : R) : -a = a ↔ 2 * a = 0 := by rw [neg_eq_iff_add_eq_zero, two_mul]
  rw [Representation.mem_invariants]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := mem_range_scalar_of_commute_transvectionStruct (M := X) fun t ↦
      (Units.mul_inv_eq_iff_eq_mul (b := ⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩)).mp <|
        by simpa only [adjoint_inl] using h (inl (⟨_, _, t.mul_inv, t.inv_mul⟩, 1))
    rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
    · exact ⟨0, mul_zero 2, Subsingleton.elim _ _⟩
    · refine ⟨a, (htwo a).mp ?_, rfl⟩
      simpa [hneg] using congr_fun₂ (h (j n R)) i i
  · rintro ⟨a, ha, rfl⟩ x
    have hconj (g : GL n R) : (g : Matrix n n R) * scalar n a * (g⁻¹ : GL n R) = scalar n a := by
      rw [← (scalar_commute a (Commute.all a) _).eq, Units.mul_inv_cancel_right]
    rcases eq_inl_or_eq_inl_mul_j x with h | h <;> rw [h]
    · rw [adjoint_inl, hconj]
    · rw [map_mul, mul_apply_eq_comp, adjoint_j, adjoint_inl, hneg, (htwo a).mpr ha, hconj]

/-- If `2` is not a zero divisor in `R`, for instance over `ℤ` or when `2` is invertible, the
adjoint representation of `𝒢_n(R)` has no nonzero invariants. -/
theorem invariants_adjoint_eq_bot (h : IsLeftRegular (2 : R)) : (adjoint n R).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun X hX ↦ ?_
  obtain ⟨a, ha, rfl⟩ := mem_invariants_adjoint_iff.mp hX
  rw [h (ha.trans (mul_zero 2).symm), map_zero]

/-- If `2 = 0` in `R`, every scalar matrix is invariant under the adjoint action of `𝒢_n(R)`. -/
theorem scalar_mem_invariants_adjoint (h : (2 : R) = 0) (a : R) :
    scalar n a ∈ (adjoint n R).invariants :=
  mem_invariants_adjoint_iff.mpr ⟨a, by rw [h, zero_mul], rfl⟩

end adjoint

/-- An element `(S, m) j` off the identity component is an involution of multiplier `-1` exactly
when `m = 1` and `S` is symmetric. -/
theorem inl_mul_j_sq_eq_one_and_multiplier_eq_neg_one_iff (S : GL n R) (m : Rˣ) :
    (inl (S, m) * j n R) ^ 2 = 1 ∧ multiplier (inl (S, m) * j n R) = -1 ↔
      m = 1 ∧ (S : Matrix n n R).IsSymm := by
  rw [multiplier_inl_mul_j, neg_inj, sq_eq_one_iff_of_right_ne_one (by simp),
    ← inverseTranspose_inv_eq_iff_isSymm, map_inv, inv_eq_iff_eq_inv, and_comm]
  refine and_congr_right fun hm ↦ ?_
  subst hm
  -- `j` sends `(S, 1)` to `((S⁻¹)ᵀ, 1)`, and `(S, 1)⁻¹ = (S⁻¹, 1)`
  simp [Prod.ext_iff]

end CHTGroup

end TauCeti
