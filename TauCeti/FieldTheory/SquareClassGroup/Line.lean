/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Order.Setoid.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Square classes of a line

For a line `L` over a field `K`, `SquareClassLine K L` identifies nonzero vectors that differ by
a square unit. It uses `MulAction.orbitRel` for the same subgroup `Subgroup.square Kˣ` that
defines the multiplicative square-class group. The class map `SquareClassLine.mk` does not choose
a basis of the line. The construction and equality criterion also work for general actions of a
commutative monoid on a type with zero.

Over a field, the multiplicative square-class group `Kˣ ⧸ (Kˣ)²` acts freely on these classes by
`[u] • [x] = [u • x]`. When `L` is a line, the action is also transitive, so the square classes of
`L` form a torsor without a preferred origin: the quotient `c₁ /ₛ c₂` of two classes is a scalar
square class, computed by `SquareClassLine.mk_sdiv_mk`. In particular, a nonzero vector `e` and a
class `ν` of `L` give the scalar square class `mk K e /ₛ ν`, and replacing `e` by `u • e` multiplies
it by the class of `u`. Square classes are transported along linear equivalences and multiplied
along tensor products, and every tensor square `L ⊗ L` of a line has the canonical class of
`x ⊗ x`, independent of the nonzero vector `x`. These are the square-root volumes of determinant
lines used to define Reidemeister torsion modulo squares.

## Main definitions and results

* `TauCeti.SquareClassLine`: nonzero vectors modulo squares, with the class map
  `TauCeti.SquareClassLine.mk` and the criterion `TauCeti.SquareClassLine.mk_eq_mk_iff`.
* The action of `TauCeti.MultiplicativeSquareClassGroup K` on `SquareClassLine K L`, computed by
  `TauCeti.SquareClassLine.squareClassHom_smul_mk` and free by
  `TauCeti.SquareClassLine.smul_eq_self_iff`.
* The `Torsor` instance for a line, with `TauCeti.SquareClassLine.mk_sdiv_mk`.
* `TauCeti.SquareClassLine.map`: transport along a linear equivalence, compatible with the
  action and the quotient.
* `TauCeti.SquareClassLine.tmul`: the class of a tensor product of nonzero vectors, compatible
  with the action, the symmetry and associativity of the tensor product, and transport.
* `TauCeti.SquareClassLine.tmulSelf`: the canonical class of `L ⊗ L` for a line `L`, represented
  by `x ⊗ x` for every nonzero `x` (`TauCeti.SquareClassLine.tmulSelf_eq_mk`), natural in `L` and
  compatible with the middle-four interchange of tensor products.

See Abdurrahman–Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
(mod squares)*, arXiv:2303.13436v1, Appendix B.1.1, (B.3)–(B.4).
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

section Monoid

variable (K L : Type*) [CommMonoid K] [Zero L] [MulAction K L]

/-- The orbit relation of the square units of `K`, restricted to the nonzero elements of `L`. -/
def squareClassLineRel : Setoid {x : L // x ≠ 0} :=
  Setoid.comap Subtype.val (MulAction.orbitRel (Subgroup.square Kˣ) L)

variable {L} in
/-- In `squareClassLineRel`, `x` is related to `y` exactly when a square unit sends `y` to `x`. -/
@[simp]
theorem squareClassLineRel_apply (x y : {x : L // x ≠ 0}) :
    squareClassLineRel K L x y ↔ ∃ u : Kˣ, (u ^ 2) • (y : L) = (x : L) := by
  rw [squareClassLineRel, Setoid.comap_rel, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    obtain ⟨u, rfl⟩ := (Subgroup.mem_square.mp ha).exists_sq
    exact ⟨u, by rwa [Subgroup.mk_smul] at h⟩
  · rintro ⟨u, hu⟩
    have hs : u ^ 2 ∈ Subgroup.square Kˣ := Subgroup.mem_square.mpr (IsSquare.sq u)
    exact ⟨⟨u ^ 2, hs⟩, by rwa [Subgroup.mk_smul]⟩

/-- Nonzero elements of `L` modulo multiplication by square units of `K`. -/
abbrev SquareClassLine : Type _ :=
  Quotient (squareClassLineRel K L)

variable {L}

namespace SquareClassLine

/-- The square class of a nonzero element of `L`. -/
abbrev mk (x : {x : L // x ≠ 0}) : SquareClassLine K L :=
  Quotient.mk _ x

/-- Two nonzero elements have the same square class exactly when one is obtained from the other
by the action of a square unit of `K`. -/
@[simp]
theorem mk_eq_mk_iff (x y : {x : L // x ≠ 0}) :
    mk K x = mk K y ↔
      ∃ u : Kˣ, (u ^ 2) • (y : L) = (x : L) :=
  Quotient.eq.trans (squareClassLineRel_apply K x y)

end SquareClassLine

end Monoid

namespace SquareClassLine

section Field

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-! ### The action of scalar square classes -/

/-- The class of a unit `u` acts on square classes of nonzero vectors by
`[u] • [x] = [u • x]`. -/
instance : SMul (MultiplicativeSquareClassGroup K) (SquareClassLine K L) where
  smul q c := Quotient.map₂ (sa := QuotientGroup.leftRel (Subgroup.square Kˣ))
    (fun (u : Kˣ) (x : {x : L // x ≠ 0}) => ⟨u • (x : L), (smul_ne_zero_iff_ne u).mpr x.property⟩)
    (fun u₁ u₂ hu x₁ x₂ hx => by
      -- `u₂ = u₁ w²` and `x₁ = t² x₂`, so `u₁ x₁ = (t w⁻¹)² (u₂ x₂)`.
      obtain ⟨w, hw⟩ := Subgroup.mem_square.mp (QuotientGroup.leftRel_apply.mp hu)
      obtain ⟨t, ht⟩ := (squareClassLineRel_apply K x₁ x₂).mp hx
      refine (squareClassLineRel_apply K _ _).mpr ⟨t * w⁻¹, ?_⟩
      have hu₂ : u₂ = u₁ * (w * w) := by rw [← hw, mul_inv_cancel_left]
      simp only [← ht, smul_smul, hu₂]
      congr 1
      ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      field_simp)
    q c

/-- The class of a unit `u` sends the class of `x` to the class of `u • x`. -/
@[simp]
theorem squareClassHom_smul_mk (u : Kˣ) (x : {x : L // x ≠ 0}) :
    squareClassHom u • mk K x = mk K ⟨u • (x : L), (smul_ne_zero_iff_ne u).mpr x.property⟩ := by
  rw [squareClassHom_apply]
  -- The action is defined on representatives by `Quotient.map₂`.
  rfl

/-- The multiplicative square-class group acts on the square classes of nonzero vectors. -/
instance : MulAction (MultiplicativeSquareClassGroup K) (SquareClassLine K L) where
  one_smul c := by
    induction c using Quotient.inductionOn with | h x =>
    rw [← map_one squareClassHom, squareClassHom_smul_mk]
    exact congrArg (mk K) (Subtype.ext (one_smul Kˣ (x : L)))
  mul_smul q₁ q₂ c := by
    induction q₁ using QuotientGroup.induction_on with | H u₁ =>
    induction q₂ using QuotientGroup.induction_on with | H u₂ =>
    induction c using Quotient.inductionOn with | h x =>
    simp only [← squareClassHom_apply, ← map_mul, squareClassHom_smul_mk]
    exact congrArg (mk K) (Subtype.ext (mul_smul u₁ u₂ (x : L)))

/-- The class of a unit fixes the class of a nonzero vector exactly when the unit is a square. -/
theorem squareClassHom_smul_mk_eq_mk_iff (u : Kˣ) (x : {x : L // x ≠ 0}) :
    squareClassHom u • mk K x = mk K x ↔ IsSquare u := by
  rw [squareClassHom_smul_mk, mk_eq_mk_iff]
  constructor
  · rintro ⟨t, ht⟩
    have h : ((t ^ 2 : Kˣ) : K) • (x : L) = (u : K) • (x : L) := by
      rw [← Units.smul_def, ← Units.smul_def, ht]
    exact ⟨t, Units.ext ((smul_left_injective K x.property h).symm.trans (by simp [sq]))⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [sq]⟩

/-- The multiplicative square-class group acts freely on the square classes of nonzero vectors. -/
theorem smul_eq_self_iff (q : MultiplicativeSquareClassGroup K) (c : SquareClassLine K L) :
    q • c = c ↔ q = 1 := by
  induction q using QuotientGroup.induction_on with | H u =>
  induction c using Quotient.inductionOn with | h x =>
  rw [← squareClassHom_apply, squareClassHom_smul_mk_eq_mk_iff, squareClassHom_eq_one_iff]

/-- Acting on a fixed square class of nonzero vectors is injective in the scalar square class. -/
theorem smul_right_injective (c : SquareClassLine K L) :
    Function.Injective fun q : MultiplicativeSquareClassGroup K => q • c := by
  intro q₁ q₂ (h : q₁ • c = q₂ • c)
  rw [← inv_mul_eq_one, ← smul_eq_self_iff _ c, mul_smul, ← h, inv_smul_smul]

/-! ### The torsor of square classes of a line -/

section Line

variable [Fact (finrank K L = 1)]

variable (K) in
/-- In a line, every nonzero vector is a unit multiple of every other one. -/
theorem exists_units_smul_eq (x y : {x : L // x ≠ 0}) : ∃ u : Kˣ, u • (y : L) = x := by
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' (y : L) y.property).mp (Fact.out : finrank K L = 1) (x : L)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact x.property (by rw [← hc, zero_smul])
  exact ⟨Units.mk0 c hc₀, hc⟩

/-- A line has a nonzero vector, hence a square class. -/
instance : Nonempty (SquareClassLine K L) :=
  have : Nontrivial L := nontrivial_of_finrank_eq_succ (Fact.out : finrank K L = 1)
  let ⟨x, hx⟩ := exists_ne (0 : L)
  ⟨mk K ⟨x, hx⟩⟩

/-- The square classes of a line form a single orbit of the square-class group. -/
instance : MulAction.IsPretransitive (MultiplicativeSquareClassGroup K) (SquareClassLine K L) where
  exists_smul_eq c₁ c₂ := by
    induction c₁ using Quotient.inductionOn with | h x =>
    induction c₂ using Quotient.inductionOn with | h y =>
    obtain ⟨u, hu⟩ := exists_units_smul_eq K y x
    refine ⟨squareClassHom u, ?_⟩
    rw [squareClassHom_smul_mk]
    exact congrArg (mk K) (Subtype.ext hu)

/-- The square classes of nonzero vectors of a line form a torsor under the multiplicative
square-class group, without a preferred origin. The quotient `c₁ /ₛ c₂` of two classes is the
scalar square class carrying `c₂` to `c₁` (`SquareClassLine.mk_sdiv_mk`). -/
noncomputable instance : Torsor (MultiplicativeSquareClassGroup K) (SquareClassLine K L) where
  sdiv c₁ c₂ := (MulAction.exists_smul_eq (MultiplicativeSquareClassGroup K) c₂ c₁).choose
  sdiv_smul' c₁ c₂ :=
    (MulAction.exists_smul_eq (MultiplicativeSquareClassGroup K) c₂ c₁).choose_spec
  smul_sdiv' q c :=
    smul_right_injective c
      (MulAction.exists_smul_eq (MultiplicativeSquareClassGroup K) c (q • c)).choose_spec

/-- The quotient of the classes of `x` and `y` in a line is the class of the unit `u` with
`u • y = x`. -/
theorem mk_sdiv_mk {x y : {x : L // x ≠ 0}} {u : Kˣ} (h : u • (y : L) = x) :
    mk K x /ₛ mk K y = squareClassHom u := by
  rw [← smul_right_cancel_iff (mk K y), sdiv_smul, squareClassHom_smul_mk]
  exact congrArg (mk K) (Subtype.ext h.symm)

end Line

/-! ### Transport along linear equivalences -/

section Map

variable {L' L'' : Type*} [AddCommGroup L'] [Module K L'] [AddCommGroup L''] [Module K L'']

/-- Transport of square classes of nonzero vectors along a linear equivalence. -/
def map (f : L ≃ₗ[K] L') : SquareClassLine K L ≃ SquareClassLine K L' :=
  Quotient.congr (f.toEquiv.subtypeEquiv fun _ => f.map_ne_zero_iff.symm) fun x y => by
    simp only [squareClassLineRel_apply, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv]
    refine exists_congr fun u => ?_
    simp only [Units.smul_def, ← LinearEquiv.map_smul, f.injective.eq_iff]

/-- Transport sends the class of `x` to the class of `f x`. -/
@[simp]
theorem map_mk (f : L ≃ₗ[K] L') (x : {x : L // x ≠ 0}) :
    map f (mk K x) = mk K ⟨f x, f.map_ne_zero_iff.mpr x.property⟩ :=
  (rfl)

/-- Transport along the identity is the identity. -/
@[simp]
theorem map_refl : map (LinearEquiv.refl K L) = Equiv.refl _ := by
  ext c
  induction c using Quotient.inductionOn with | h x =>
  simp only [map_mk, LinearEquiv.refl_apply, Equiv.refl_apply]

/-- Transport along the inverse is the inverse of transport. -/
@[simp]
theorem map_symm (f : L ≃ₗ[K] L') : (map f).symm = map f.symm :=
  (rfl)

/-- Transport along a composite is the composite of the transports. -/
@[simp]
theorem map_trans (f : L ≃ₗ[K] L') (g : L' ≃ₗ[K] L'') :
    map (f.trans g) = (map f).trans (map g) := by
  ext c
  induction c using Quotient.inductionOn with | h x =>
  simp only [map_mk, LinearEquiv.trans_apply, Equiv.trans_apply]

/-- Transport along a linear equivalence commutes with the action of scalar square classes. -/
@[simp]
theorem map_smul (f : L ≃ₗ[K] L') (q : MultiplicativeSquareClassGroup K)
    (c : SquareClassLine K L) : map f (q • c) = q • map f c := by
  induction q using QuotientGroup.induction_on with | H u =>
  induction c using Quotient.inductionOn with | h x =>
  rw [← squareClassHom_apply, squareClassHom_smul_mk, map_mk, map_mk, squareClassHom_smul_mk]
  exact congrArg (mk K) (Subtype.ext (by simp only [Units.smul_def, LinearEquiv.map_smul]))

/-- Transport along an isomorphism of lines preserves the quotient of two square classes. -/
@[simp]
theorem map_sdiv [Fact (finrank K L = 1)] [Fact (finrank K L' = 1)] (f : L ≃ₗ[K] L')
    (c₁ c₂ : SquareClassLine K L) : map f c₁ /ₛ map f c₂ = c₁ /ₛ c₂ := by
  rw [← smul_right_cancel_iff (map f c₂), sdiv_smul, ← map_smul, sdiv_smul]

end Map

/-! ### Tensor products -/

section TensorProduct

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The square class of the tensor product of two nonzero vectors, as a function of their
square classes. -/
def tmul (c : SquareClassLine K L) (d : SquareClassLine K M) : SquareClassLine K (L ⊗[K] M) :=
  Quotient.map₂ (fun (x : {x : L // x ≠ 0}) (y : {y : M // y ≠ 0}) =>
      ⟨(x : L) ⊗ₜ[K] (y : M), tmul_ne_zero x.property y.property⟩)
    (fun x₁ x₂ hx y₁ y₂ hy => by
      obtain ⟨u, hu⟩ := (squareClassLineRel_apply K x₁ x₂).mp hx
      obtain ⟨v, hv⟩ := (squareClassLineRel_apply K y₁ y₂).mp hy
      refine (squareClassLineRel_apply K _ _).mpr ⟨u * v, ?_⟩
      simp only [← hu, ← hv, Units.smul_def, TensorProduct.smul_tmul_smul,
        Units.val_pow_eq_pow_val, Units.val_mul, mul_pow])
    c d

/-- The tensor product of the classes of `x` and `y` is the class of `x ⊗ y`. -/
@[simp]
theorem mk_tmul_mk (x : {x : L // x ≠ 0}) (y : {y : M // y ≠ 0}) :
    tmul (mk K x) (mk K y) = mk K ⟨(x : L) ⊗ₜ[K] (y : M), tmul_ne_zero x.property y.property⟩ :=
  (rfl)

/-- Scalar square classes pass through the left factor of a tensor product. -/
@[simp]
theorem smul_tmul (q : MultiplicativeSquareClassGroup K) (c : SquareClassLine K L)
    (d : SquareClassLine K M) : tmul (q • c) d = q • tmul c d := by
  induction q using QuotientGroup.induction_on with | H u =>
  induction c using Quotient.inductionOn with | h x =>
  induction d using Quotient.inductionOn with | h y =>
  rw [← squareClassHom_apply, squareClassHom_smul_mk, mk_tmul_mk, mk_tmul_mk,
    squareClassHom_smul_mk]
  exact congrArg (mk K) (Subtype.ext (by simp only [Units.smul_def, TensorProduct.smul_tmul']))

/-- Scalar square classes pass through the right factor of a tensor product. -/
@[simp]
theorem tmul_smul (q : MultiplicativeSquareClassGroup K) (c : SquareClassLine K L)
    (d : SquareClassLine K M) : tmul c (q • d) = q • tmul c d := by
  induction q using QuotientGroup.induction_on with | H u =>
  induction c using Quotient.inductionOn with | h x =>
  induction d using Quotient.inductionOn with | h y =>
  rw [← squareClassHom_apply, squareClassHom_smul_mk, mk_tmul_mk, mk_tmul_mk,
    squareClassHom_smul_mk]
  exact congrArg (mk K) (Subtype.ext (by simp only [Units.smul_def, TensorProduct.tmul_smul]))

/-- Swapping the factors of a tensor product swaps the square classes. -/
theorem map_comm_tmul (c : SquareClassLine K L) (d : SquareClassLine K M) :
    map (TensorProduct.comm K L M) (tmul c d) = tmul d c := by
  induction c using Quotient.inductionOn with | h x =>
  induction d using Quotient.inductionOn with | h y =>
  simp only [mk_tmul_mk, map_mk, TensorProduct.comm_tmul]

/-- Reassociating a triple tensor product reassociates the square classes. -/
theorem map_assoc_tmul (c : SquareClassLine K L) (d : SquareClassLine K M)
    (e : SquareClassLine K N) :
    map (TensorProduct.assoc K L M N) (tmul (tmul c d) e) = tmul c (tmul d e) := by
  induction c using Quotient.inductionOn with | h x =>
  induction d using Quotient.inductionOn with | h y =>
  induction e using Quotient.inductionOn with | h z =>
  simp only [mk_tmul_mk, map_mk, TensorProduct.assoc_tmul]

/-- Transport along a tensor product of linear equivalences is the tensor product of the
transports. -/
theorem map_congr_tmul {L' M' : Type*} [AddCommGroup L'] [Module K L'] [AddCommGroup M']
    [Module K M'] (f : L ≃ₗ[K] L') (g : M ≃ₗ[K] M') (c : SquareClassLine K L)
    (d : SquareClassLine K M) :
    map (TensorProduct.congr f g) (tmul c d) = tmul (map f c) (map g d) := by
  induction c using Quotient.inductionOn with | h x =>
  induction d using Quotient.inductionOn with | h y =>
  simp only [mk_tmul_mk, map_mk, TensorProduct.congr_tmul]

end TensorProduct

/-! ### The canonical square class of a tensor square -/

section TensorSquare

variable {M : Type*} [AddCommGroup M] [Module K M] [Fact (finrank K L = 1)]

/-- The tensor product of two lines is a line. -/
instance [Fact (finrank K M = 1)] : Fact (finrank K (L ⊗[K] M) = 1) :=
  ⟨by
    rw [finrank_tensorProduct, Fact.out (p := finrank K L = 1), Fact.out (p := finrank K M = 1)]⟩

variable (K L) in
/-- The canonical square class of `L ⊗ L` for a line `L`: the class of `x ⊗ x` for any nonzero
vector `x` of `L` (`SquareClassLine.tmulSelf_eq_mk`). -/
noncomputable def tmulSelf : SquareClassLine K (L ⊗[K] L) :=
  tmul (Classical.arbitrary (SquareClassLine K L)) (Classical.arbitrary (SquareClassLine K L))

/-- The tensor square of any square class of a line is the canonical square class. -/
theorem tmul_self (c : SquareClassLine K L) : tmul c c = tmulSelf K L := by
  rw [tmulSelf]
  generalize Classical.arbitrary (SquareClassLine K L) = c₀
  induction c using Quotient.inductionOn with | h x =>
  induction c₀ using Quotient.inductionOn with | h y =>
  -- `x = u • y`, so `x ⊗ x = u² • (y ⊗ y)`.
  obtain ⟨u, hu⟩ := exists_units_smul_eq K x y
  rw [mk_tmul_mk, mk_tmul_mk, mk_eq_mk_iff]
  exact ⟨u, by
    simp only [← hu, Units.smul_def, TensorProduct.smul_tmul_smul, Units.val_mul, sq]⟩

/-- The canonical square class of `L ⊗ L` is the class of `x ⊗ x` for every nonzero `x`. -/
theorem tmulSelf_eq_mk (x : {x : L // x ≠ 0}) :
    tmulSelf K L = mk K ⟨(x : L) ⊗ₜ[K] (x : L), tmul_ne_zero x.property x.property⟩ := by
  rw [← tmul_self (mk K x), mk_tmul_mk]

/-- Isomorphisms of lines carry canonical square classes of tensor squares to one another. -/
@[simp]
theorem map_congr_tmulSelf {L' : Type*} [AddCommGroup L'] [Module K L']
    [Fact (finrank K L' = 1)] (f : L ≃ₗ[K] L') :
    map (TensorProduct.congr f f) (tmulSelf K L) = tmulSelf K L' := by
  rw [← tmul_self (Classical.arbitrary (SquareClassLine K L)), map_congr_tmul, tmul_self]

/-- The middle-four interchange `(L ⊗ L) ⊗ (M ⊗ M) ≃ (L ⊗ M) ⊗ (L ⊗ M)` carries the tensor
product of the canonical square classes of `L ⊗ L` and `M ⊗ M` to the canonical square class of
`(L ⊗ M) ⊗ (L ⊗ M)`. -/
theorem map_tensorTensorTensorComm_tmul_tmulSelf [Fact (finrank K M = 1)] :
    map (TensorProduct.tensorTensorTensorComm K L L M M)
        (tmul (tmulSelf K L) (tmulSelf K M)) = tmulSelf K (L ⊗[K] M) := by
  obtain ⟨c⟩ : Nonempty (SquareClassLine K L) := inferInstance
  obtain ⟨d⟩ : Nonempty (SquareClassLine K M) := inferInstance
  induction c using Quotient.inductionOn with | h x =>
  induction d using Quotient.inductionOn with | h y =>
  simp only [tmulSelf_eq_mk x, tmulSelf_eq_mk y,
    tmulSelf_eq_mk ⟨_, tmul_ne_zero x.property y.property⟩, mk_tmul_mk, map_mk,
    TensorProduct.tensorTensorTensorComm_tmul]

end TensorSquare

end Field

end SquareClassLine

end TauCeti
