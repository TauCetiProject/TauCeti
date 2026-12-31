/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Module.TransferInstance

import TauCeti.Algebra.Group.Units.Basic

/-!
# Crossed products with noncommutative coefficients

A normalized crossed system consists of algebra automorphisms `σ_g` and units `a(g,h)`
with `σ_g σ_h = Ad(a(g,h)) σ_(gh)` and the noncommutative cocycle law. The automorphisms
need not form an action. Its crossed product is the finite-support algebra with multiplication
`(d[g])(e[h]) = d σ_g(e) a(g,h)[gh]`.

We construct its left coefficient-module basis, scalar inclusion, and universal property. We give
the coefficients of the elements and of their products with `d[1]`, `Module.Free` and
`Module.Finite` instances, `Module.rank` and `Module.finrank` of the crossed product, a
characterization of when `[g]` is a unit over a monoid, and, over a group, the coefficients of
products with `d[g]` and that every `[g]` is a unit. The
coefficient algebra need not be commutative, and its inclusion need not be central. The scalars of
the base semiring always act centrally; some coefficients may do so as well. This is the algebraic
setting for Clifford theory over nonsplitting fields, where equivariant endomorphisms form a
nonscalar division algebra.

The coordinate construction follows the existing `TauCeti.CrossedProduct` construction for
Galois cocycles, retaining the order of all noncommuting factors.

## References

* G. Karpilovsky, *Projective Representations of Finite Groups* (1985).
-/

public section

namespace TauCeti

universe u v w

variable (k : Type u) (D : Type v) (G : Type w)
  [CommSemiring k] [Monoid G]

section Semiring

variable [Semiring D] [_root_.Algebra k D]

/-- Normalized algebra automorphisms and unit factors satisfying the crossed-system laws.
The automorphisms compose only up to inner conjugation by the factors. -/
@[ext]
structure CrossedSystem where
  /-- The coefficient automorphism attached to each monoid element. -/
  action : G → D ≃ₐ[k] D
  /-- The twisting units in the coefficient algebra. -/
  factor : G → G → Dˣ
  /-- Normalization of the factor at `(1, 1)`. The identity acting trivially and both one-sided
  normalizations follow from it (`TauCeti.CrossedSystem.action_one`,
  `TauCeti.CrossedSystem.factor_one_left`, `TauCeti.CrossedSystem.factor_one_right`). -/
  factor_one_one : factor 1 1 = 1
  /-- The automorphisms compose up to the specified inner conjugation. -/
  action_mul (g h : G) (d : D) :
    action g (action h d) * factor g h = factor g h * action (g * h) d
  /-- The noncommutative cocycle law. -/
  factor_assoc (g h j : G) :
    (factor g h : D) * factor (g * h) j = action g (factor h j) * factor g (h * j)

variable {k D G}

namespace CrossedSystem

variable (c : CrossedSystem k D G)

/-- The identity element acts trivially. -/
@[simp]
theorem action_one : c.action 1 = 1 := by
  ext d
  -- the composition law at `(1, 1)` makes `action 1` an idempotent automorphism
  have h := c.action_mul 1 1 d
  rw [c.factor_one_one, Units.val_one, mul_one, one_mul, one_mul] at h
  simpa using (c.action 1).injective h

/-- Left normalization of the factor: `factor 1 g = 1`. -/
@[simp]
theorem factor_one_left (g : G) : c.factor 1 g = 1 := by
  -- the cocycle law at `(1, 1, g)` makes `factor 1 g` an idempotent unit
  have h := c.factor_assoc 1 1 g
  rw [one_mul, one_mul, c.factor_one_one, c.action_one, Units.val_one, one_mul,
    AlgEquiv.one_apply] at h
  exact mul_eq_left.mp (Units.ext (by simpa [Units.val_mul] using h.symm))

/-- Right normalization of the factor: `factor g 1 = 1`. -/
@[simp]
theorem factor_one_right (g : G) : c.factor g 1 = 1 := by
  -- the cocycle law at `(g, 1, 1)` makes `factor g 1` an idempotent unit
  have h := c.factor_assoc g 1 1
  rw [mul_one, mul_one, c.factor_one_one, Units.val_one, map_one, one_mul] at h
  exact mul_eq_right.mp (Units.ext (by simpa [Units.val_mul] using h))

/-- The crossed-product algebra of a normalized crossed system, with finite-support
coordinates indexed by the acting monoid. -/
@[ext]
structure Algebra (c : CrossedSystem k D G) where
  /-- Construct an element from its coefficient coordinates. -/
  ofFinsupp ::
  /-- The finitely supported coefficients. -/
  toFinsupp : G →₀ D

namespace Algebra

variable (c : CrossedSystem k D G)

noncomputable instance : AddCommMonoid (Algebra c) :=
  Equiv.addCommMonoid ⟨toFinsupp, ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forget multiplication and retain the finite-support coordinates. -/
def equivFinsupp : Algebra c ≃+ (G →₀ D) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The coefficient algebra acts by left multiplication on coordinates. -/
noncomputable instance : Module D (Algebra c) := (equivFinsupp c).module D

noncomputable instance : Module k (Algebra c) := (equivFinsupp c).module k

instance : IsScalarTower k D (Algebra c) where
  smul_assoc r d a := (equivFinsupp c).injective (smul_assoc r d a.toFinsupp)

/-- The coefficient-module basis, with `basis c g` denoting `[g]`. -/
noncomputable def basis : Module.Basis G D (Algebra c) :=
  .ofRepr ((equivFinsupp c).linearEquiv D)

/-- Evaluation of `equivFinsupp` coincides with the coordinates in `basis c`. -/
@[simp]
theorem equivFinsupp_apply (a : Algebra c) : equivFinsupp c a = (basis c).repr a := (rfl)

/-- The inverse of `equivFinsupp` coincides with `(basis c).repr.symm`. -/
@[simp]
theorem equivFinsupp_symm_apply (f : G →₀ D) :
    (equivFinsupp c).symm f = (basis c).repr.symm f := (rfl)

/-- The underlying finite-support coordinates coincide with the coordinates in `basis c`. -/
@[simp]
theorem toFinsupp_eq_repr {c : CrossedSystem k D G} (a : Algebra c) :
    a.toFinsupp = (basis c).repr a := (rfl)

/-- Constructing an element from coordinates is the inverse of `(basis c).repr`.
Not marked `@[simp]`, since simplifying `ofFinsupp` breaks `simpNF` on the generated
`ofFinsupp.injEq` and `ofFinsupp.sizeOf_spec` lemmas. -/
theorem ofFinsupp_eq_repr_symm {c : CrossedSystem k D G} (f : G →₀ D) :
    (ofFinsupp f : Algebra c) = (basis c).repr.symm f := (rfl)

/-- The coordinates of `ofFinsupp f` in `basis c` are `f`. -/
@[simp]
theorem repr_ofFinsupp {c : CrossedSystem k D G} (f : G →₀ D) :
    (basis c).repr (ofFinsupp f) = f := (rfl)

noncomputable instance : Mul (Algebra c) where
  mul a b := ((basis c).repr a).sum fun g d => ((basis c).repr b).sum fun h e =>
    (d * c.action g e * c.factor g h) • basis c (g * h)

noncomputable instance : One (Algebra c) := ⟨basis c 1⟩

variable {c}

/-- Multiplication in coefficient coordinates. -/
theorem mul_def (a b : Algebra c) :
    a * b = ((basis c).repr a).sum fun g d => ((basis c).repr b).sum fun h e =>
      (d * c.action g e * c.factor g h) • basis c (g * h) := (rfl)

/-- The identity is the basis element at the identity of the monoid. -/
theorem one_def : (1 : Algebra c) = basis c 1 := (rfl)

/-- The multiplication table, with the order of the coefficient factors fixed. -/
@[simp]
theorem smul_basis_mul_smul_basis (g h : G) (d e : D) :
    (d • basis c g) * (e • basis c h) =
      (d * c.action g e * c.factor g h) • basis c (g * h) := by
  simp [mul_def, Finsupp.smul_single]

/-- Additive induction on coefficient multiples of basis elements. -/
@[elab_as_elim]
theorem induction_on {motive : Algebra c → Prop} (a : Algebra c) (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul_basis : ∀ (g : G) (d : D), motive (d • basis c g)) : motive a := by
  rw [← (basis c).repr.symm_apply_apply a]
  induction (basis c).repr a using Finsupp.induction_linear with
  | zero => simpa using zero
  | add f g hf hg => simpa using add _ _ hf hg
  | single g d => simpa using smul_basis g d

noncomputable instance : NonUnitalNonAssocSemiring (Algebra c) where
  zero_mul a := by simp [mul_def]
  mul_zero a := by simp [mul_def]
  left_distrib a b d := by
    simp only [mul_def, map_add, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun g _ => Finsupp.sum_add_index' (fun _ => by simp) fun h x y => ?_
    simp only [map_add, mul_add, add_mul, add_smul]
  right_distrib a b d := by
    simp only [mul_def, map_add]
    refine Finsupp.sum_add_index' (fun _ => by simp) fun g x y => ?_
    simp only [add_mul, add_smul, Finsupp.sum_add]

noncomputable instance : NonUnitalSemiring (Algebra c) where
  mul_assoc a b d := by
    induction a using induction_on with
    | zero => simp only [zero_mul]
    | add a a' ha ha' => simp only [add_mul, ha, ha']
    | smul_basis g x =>
    induction b using induction_on with
    | zero => simp only [zero_mul, mul_zero]
    | add b b' hb hb' => simp only [add_mul, mul_add, hb, hb']
    | smul_basis h y =>
    induction d using induction_on with
    | zero => simp only [mul_zero]
    | add d d' hd hd' => simp only [mul_add, hd, hd']
    | smul_basis j z =>
      -- The cocycle law brings the factors together; the twisted action law then moves `z`.
      simp only [smul_basis_mul_smul_basis, map_mul, mul_assoc]
      congr 1
      rw [← c.factor_assoc, ← mul_assoc (c.action g (c.action h z)),
        c.action_mul, mul_assoc]

noncomputable instance : NonAssocSemiring (Algebra c) where
  one_mul a := by
    induction a using induction_on with
    | zero => simp only [mul_zero]
    | add a b ha hb => simp only [mul_add, ha, hb]
    | smul_basis g d =>
      rw [one_def, ← one_smul D (basis c 1), smul_basis_mul_smul_basis]
      simp
  mul_one a := by
    induction a using induction_on with
    | zero => simp only [zero_mul]
    | add a b ha hb => simp only [add_mul, ha, hb]
    | smul_basis g d =>
      rw [one_def, ← one_smul D (basis c 1), smul_basis_mul_smul_basis]
      simp

noncomputable instance : Semiring (Algebra c) where
  __ := (inferInstance : NonUnitalSemiring (Algebra c))
  __ := (inferInstance : NonAssocSemiring (Algebra c))

/-- The left coefficient action associates with multiplication. -/
instance : IsScalarTower D (Algebra c) (Algebra c) where
  smul_assoc d a b := by
    simp only [smul_eq_mul]
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [smul_add, add_mul, ha, ha']
    | smul_basis g x =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, smul_add, hb, hb']
    | smul_basis h y => simp only [smul_smul, smul_basis_mul_smul_basis, mul_assoc]

/-- Base-semiring scalars commute with multiplication, since the coefficient automorphisms
are algebra automorphisms. -/
instance : SMulCommClass k (Algebra c) (Algebra c) where
  smul_comm r a b := by
    simp only [smul_eq_mul]
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, smul_add, ha, ha']
    | smul_basis g x =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, smul_add, hb, hb']
    | smul_basis h y =>
      simp only [← algebraMap_smul (A := D) r, smul_smul, smul_basis_mul_smul_basis,
        map_mul, AlgEquiv.commutes, mul_assoc]
      congr 1
      rw [← mul_assoc, _root_.Algebra.commutes, mul_assoc]

/-- The crossed product is an algebra over the central base semiring. -/
noncomputable instance : _root_.Algebra k (Algebra c) :=
  _root_.Algebra.ofModule
    (fun r a b => by rw [← algebraMap_smul D r a, smul_mul_assoc, algebraMap_smul])
    fun r a b => mul_smul_comm r a b

variable (c) in
/-- The coefficient inclusion `d ↦ d[1]`, which is generally noncentral. -/
noncomputable def inc : D →ₐ[k] Algebra c where
  toFun d := d • basis c 1
  map_one' := by simp [one_def]
  map_mul' d e := by simp
  map_zero' := by simp
  map_add' d e := by simp [add_smul]
  commutes' r := by
    simp only [_root_.Algebra.algebraMap_eq_smul_one, one_def]
    rw [smul_assoc, one_smul]

theorem inc_apply (d : D) : inc c d = d • basis c 1 := (rfl)

/-- The coefficient inclusion is injective. -/
theorem inc_injective : Function.Injective (inc c) := by
  intro d e h
  have := congrArg (fun a => (basis c).repr a 1) h
  simpa [inc_apply] using this

/-- The identity basis element is the algebra identity. -/
@[simp]
theorem basis_one : basis c 1 = 1 := one_def.symm

/-- Left multiplication by the coefficient inclusion is the coefficient-module action. -/
theorem smul_def (d : D) (a : Algebra c) : d • a = inc c d * a := by
  rw [inc_apply, basis_one, smul_mul_assoc, one_mul]

/-- Multiplying by a coefficient on the right applies the corresponding automorphism. -/
@[simp]
theorem basis_mul_inc (g : G) (d : D) :
    basis c g * inc c d = inc c (c.action g d) * basis c g := by
  rw [← smul_def, inc_apply, ← one_smul D (basis c g), smul_basis_mul_smul_basis]
  simp

/-- Basis elements multiply with the specified unit factor. -/
@[simp]
theorem basis_mul_basis (g h : G) :
    basis c g * basis c h = inc c (c.factor g h) * basis c (g * h) := by
  rw [← smul_def, ← one_smul D (basis c g), ← one_smul D (basis c h),
    smul_basis_mul_smul_basis]
  simp

/-- The coefficients of `d[1]`. -/
@[simp]
theorem repr_inc (d : D) : (basis c).repr (inc c d) = Finsupp.single 1 d := by
  rw [inc_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single_one]

/-- The coefficients of the identity. -/
@[simp]
theorem repr_one : (basis c).repr 1 = Finsupp.single 1 1 := by
  rw [← basis_one, Module.Basis.repr_self]

/-- The coefficients of a scalar of the base semiring. -/
@[simp]
theorem repr_algebraMap (r : k) :
    (basis c).repr (algebraMap k (Algebra c) r) = Finsupp.single 1 (algebraMap k D r) := by
  rw [← (inc c).commutes, repr_inc]

/-- Right multiplication by `d[1]` multiplies the coefficient at `g` by `σ_g d`. -/
@[simp]
theorem repr_mul_inc (a : Algebra c) (d : D) (g : G) :
    (basis c).repr (a * inc c d) g = (basis c).repr a g * c.action g d := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, add_apply, ha, hb]
  | smul_basis h x =>
    rw [inc_apply, smul_basis_mul_smul_basis]
    by_cases hg : h = g
    · subst hg; simp
    · simp [hg]

/-- Left multiplication by `d[1]` multiplies each coefficient by `d`. -/
@[simp]
theorem repr_inc_mul (d : D) (a : Algebra c) (g : G) :
    (basis c).repr (inc c d * a) g = d * (basis c).repr a g := by
  rw [← smul_def, map_smul, smul_apply, smul_eq_mul]

/-- Over a monoid, the basis element at a unit index is a unit. -/
theorem isUnit_basis_of_isUnit (c : CrossedSystem k D G) {g : G} (hg : IsUnit g) :
    IsUnit (basis c g) := by
  obtain ⟨u, rfl⟩ := hg
  have hunit (d : Dˣ) : IsUnit (inc c d) := d.isUnit.map (inc c)
  have key (x y : G) (hxy : x * y = 1) : basis c x * basis c y = inc c (c.factor x y) := by
    rw [basis_mul_basis, hxy, basis_one, mul_one]
  exact TauCeti.isUnit_of_isUnit_mul_of_isUnit_mul (y := basis c (↑u⁻¹ : G))
    (by rw [key _ _ u.inv_mul]; exact hunit _)
    (by rw [key _ _ u.mul_inv]; exact hunit _)

/-- An additive endomorphism sending every `d[j]` to an element with zero identity coefficient
cannot attain `1` when the coefficients are nontrivial. -/
private theorem ne_one_of_repr_smul_basis_one_eq_zero [Nontrivial D]
    (f : Algebra c →+ Algebra c)
    (hf : ∀ (j : G) (d : D), (basis c).repr (f (d • basis c j)) 1 = 0) (a : Algebra c) :
    f a ≠ 1 := by
  have h0 : (basis c).repr (f a) 1 = 0 := by
    induction a using induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | smul_basis j d => exact hf j d
  intro h1
  rw [h1, repr_one, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

/-- Over a nontrivial coefficient semiring, `[g]` is a unit if and only if `g` is a unit. -/
@[simp]
theorem isUnit_basis_iff [Nontrivial D] (g : G) : IsUnit (basis c g) ↔ IsUnit g := by
  refine ⟨fun h ↦ ?_, isUnit_basis_of_isUnit c⟩
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := isUnit_iff_exists_and_exists.1 h
  refine isUnit_iff_exists_and_exists.2 ⟨?_, ?_⟩
  · by_contra! hne
    exact ne_one_of_repr_smul_basis_one_eq_zero (AddMonoidHom.mulLeft (basis c g)) (fun j d ↦ by
      simp only [AddMonoidHom.coe_mulLeft]
      rw [← one_smul D (basis c g), smul_basis_mul_smul_basis]
      simp [hne j]) b hb
  · by_contra! hne
    exact ne_one_of_repr_smul_basis_one_eq_zero (AddMonoidHom.mulRight (basis c g)) (fun j d ↦ by
      simp only [AddMonoidHom.coe_mulRight]
      rw [← one_smul D (basis c g), smul_basis_mul_smul_basis]
      simp [hne j]) b' hb'

instance [Subsingleton D] : Subsingleton (Algebra c) :=
  (equivFinsupp c).toEquiv.subsingleton

instance : Module.Free D (Algebra c) :=
  .of_basis (basis c)

instance [Finite G] : Module.Finite D (Algebra c) :=
  .of_basis (basis c)

instance [Module.Free k D] : Module.Free k (Algebra c) :=
  .of_equiv ((equivFinsupp c).linearEquiv k).symm

instance [Module.Finite k D] [Finite G] : Module.Finite k (Algebra c) :=
  .trans D (Algebra c)

variable (c) in
/-- `Module.rank k` of the crossed product is `#G * Module.rank k D` (with universe lifts),
if the coefficient algebra is free over the base semiring and the base semiring has the strong
rank condition. -/
@[simp]
theorem rank_eq_card_mul_rank [Module.Free k D] [StrongRankCondition k] :
    Module.rank k (Algebra c) =
      Cardinal.lift.{v} (Cardinal.mk G) * Cardinal.lift.{w} (Module.rank k D) := by
  simpa only [rank_finsupp] using ((equivFinsupp c).linearEquiv k).rank_eq

variable (c) in
/-- `Module.finrank k` of the crossed product is `Nat.card G * Module.finrank k D`, if the
coefficient algebra is free over the base semiring and the base semiring has the strong rank
condition. Both sides are `0` when `G` is infinite. -/
@[simp]
theorem finrank_eq_card_mul_finrank [Module.Free k D] [StrongRankCondition k] :
    Module.finrank k (Algebra c) = Nat.card G * Module.finrank k D := by
  simp only [Module.finrank, rank_eq_card_mul_rank, Cardinal.toNat_mul, Cardinal.toNat_lift,
    Nat.card]

section Lift

variable {R : Type*} [Semiring R] [_root_.Algebra k R]

/-- An algebra map is determined by the coefficient inclusion and the basis elements. -/
@[ext]
theorem algHom_ext {F H : Algebra c →ₐ[k] R}
    (hinc : ∀ d, F (inc c d) = H (inc c d))
    (hbasis : ∀ g, F (basis c g) = H (basis c g)) : F = H :=
  AlgHom.ext fun a ↦ by
    induction a using induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_basis g d => rw [smul_def, map_mul, map_mul, hinc, hbasis]

variable (fu : {fu : (D →ₐ[k] R) × (G → R) //
      (∀ g d, fu.2 g * fu.1 d = fu.1 (c.action g d) * fu.2 g) ∧
      (∀ g h, fu.2 g * fu.2 h = fu.1 (c.factor g h) * fu.2 (g * h)) ∧
      fu.2 1 = 1})

/-- The forward map of `CrossedSystem.Algebra.lift`, `d[g] ↦ f(d) u(g)`. -/
private noncomputable def liftAux : Algebra c →ₐ[k] R :=
  have hsb (g : G) (d : D) : (Finsupp.lsum k fun g ↦
      LinearMap.mulRight k (fu.val.2 g) ∘ₗ fu.val.1.toLinearMap)
      ((basis c).repr (d • basis c g)) = fu.val.1 d * fu.val.2 g := by simp
  AlgHom.ofLinearMap ((Finsupp.lsum k fun g ↦
      LinearMap.mulRight k (fu.val.2 g) ∘ₗ fu.val.1.toLinearMap) ∘ₗ
      (basis c).repr.toLinearMap.restrictScalars k)
    (by
      rw [LinearMap.comp_apply, one_def, ← one_smul D (basis c 1),
        LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, hsb, map_one,
        fu.property.2.2, mul_one])
    fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        LinearEquiv.coe_toLinearMap]
      induction a using induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
      | smul_basis g d =>
        induction b using induction_on with
        | zero => simp
        | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
        | smul_basis h e =>
          simp only [smul_basis_mul_smul_basis, hsb, map_mul, mul_assoc]
          rw [← fu.property.2.1, ← mul_assoc (fu.val.1 (c.action g e)), ← fu.property.1]
          simp only [mul_assoc]

private theorem liftAux_smul_basis (g : G) (d : D) :
    liftAux fu (d • basis c g) = fu.val.1 d * fu.val.2 g := by simp [liftAux]

private theorem liftAux_basis (g : G) : liftAux fu (basis c g) = fu.val.2 g := by
  rw [← one_smul D (basis c g), liftAux_smul_basis, map_one, one_mul]

private theorem liftAux_inc (d : D) : liftAux fu (inc c d) = fu.val.1 d := by
  rw [inc_apply, liftAux_smul_basis, fu.property.2.2, mul_one]

/-- The **universal property of the crossed-product algebra**: algebra maps out of `Algebra c`
correspond to a coefficient algebra map `f` and images `u g` of the basis elements respecting
the twisting, multiplication, and identity relations. The forward map sends `d[g]` to
`f(d) u(g)`; the inverse restricts to `inc c` and the basis. The shape, a subtype of compatible
pairs, follows Mathlib's `Algebra.TensorProduct.liftEquiv`. -/
noncomputable def lift :
    {fu : (D →ₐ[k] R) × (G → R) //
      (∀ g d, fu.2 g * fu.1 d = fu.1 (c.action g d) * fu.2 g) ∧
      (∀ g h, fu.2 g * fu.2 h = fu.1 (c.factor g h) * fu.2 (g * h)) ∧
      fu.2 1 = 1} ≃ (Algebra c →ₐ[k] R) where
  toFun := liftAux
  invFun F := ⟨(F.comp (inc c), F ∘ basis c),
    fun g d ↦ by simp only [AlgHom.comp_apply, Function.comp_apply, ← map_mul, basis_mul_inc],
    fun g h ↦ by simp only [AlgHom.comp_apply, Function.comp_apply, ← map_mul, basis_mul_basis],
    by simp only [Function.comp_apply, ← one_def, map_one]⟩
  left_inv fu := Subtype.ext <| Prod.ext (AlgHom.ext (liftAux_inc fu)) (funext (liftAux_basis fu))
  right_inv F := algHom_ext (liftAux_inc _) (liftAux_basis _)

/-- The universal map sends a coefficient multiple of `[g]` to `f(d) u(g)`. -/
@[simp]
theorem lift_smul_basis (g : G) (d : D) :
    lift fu (d • basis c g) = fu.val.1 d * fu.val.2 g :=
  liftAux_smul_basis fu g d

/-- The universal map has the specified values on basis elements. -/
@[simp]
theorem lift_basis (g : G) : lift fu (basis c g) = fu.val.2 g :=
  liftAux_basis fu g

/-- The universal map restricts to the given coefficient map. -/
@[simp]
theorem lift_inc (d : D) : lift fu (inc c d) = fu.val.1 d :=
  liftAux_inc fu d

/-- The inverse of the universal map restricts to `inc c` and the basis. -/
@[simp]
theorem lift_symm_apply_coe (F : Algebra c →ₐ[k] R) :
    (lift.symm F : (D →ₐ[k] R) × (G → R)) = (F.comp (inc c), F ∘ basis c) :=
  (rfl)

end Lift

instance [Nontrivial D] : Nontrivial (Algebra c) :=
  Function.Injective.nontrivial (f := inc c) inc_injective

end Algebra
end CrossedSystem

end Semiring

namespace CrossedSystem.Algebra

variable {k D G} [Ring D] [_root_.Algebra k D] {c : CrossedSystem k D G}

noncomputable instance : AddCommGroup (Algebra c) :=
  Equiv.addCommGroup ⟨toFinsupp, ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

noncomputable instance : Ring (Algebra c) where
  __ := (inferInstance : Semiring (Algebra c))
  __ := (inferInstance : AddCommGroup (Algebra c))

end CrossedSystem.Algebra

namespace CrossedSystem.Algebra

section Group

variable {k : Type u} {D : Type v} {G : Type w} [CommSemiring k] [Group G] [Semiring D]
  [_root_.Algebra k D] {c : CrossedSystem k D G}

/-- The coefficients of the product of `a` with `e[h]` on the right. -/
@[simp]
theorem repr_mul_smul_basis (a : Algebra c) (e : D) (h g : G) :
    (basis c).repr (a * (e • basis c h)) g =
      (basis c).repr a (g * h⁻¹) * c.action (g * h⁻¹) e * c.factor (g * h⁻¹) h := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, add_apply, ha, hb]
  | smul_basis j x =>
    rw [smul_basis_mul_smul_basis]
    by_cases hj : j = g * h⁻¹
    · subst hj; simp
    · have hj' : j * h ≠ g := fun hg => hj (eq_mul_inv_of_mul_eq hg)
      simp [hj, hj']

/-- Right multiplication by `[h]` translates the coefficients and twists them by the factor. -/
@[simp]
theorem repr_mul_basis (a : Algebra c) (h g : G) :
    (basis c).repr (a * basis c h) g =
      (basis c).repr a (g * h⁻¹) * c.factor (g * h⁻¹) h := by
  simpa using repr_mul_smul_basis a 1 h g

/-- The coefficients of the product of `a` with `d[h]` on the left. -/
@[simp]
theorem repr_smul_basis_mul (a : Algebra c) (d : D) (h g : G) :
    (basis c).repr ((d • basis c h) * a) g =
      d * c.action h ((basis c).repr a (h⁻¹ * g)) * c.factor h (h⁻¹ * g) := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp only [mul_add, map_add, add_apply, ha, hb, add_mul]
  | smul_basis j x =>
    rw [smul_basis_mul_smul_basis]
    by_cases hj : j = h⁻¹ * g
    · subst hj; simp
    · have hj' : h * j ≠ g := fun hg => hj (eq_inv_mul_of_mul_eq hg)
      simp [hj, hj']

/-- Left multiplication by `[h]` translates the coefficients, applies `σ_h` and multiplies by
the factor. -/
@[simp]
theorem repr_basis_mul (a : Algebra c) (h g : G) :
    (basis c).repr (basis c h * a) g =
      c.action h ((basis c).repr a (h⁻¹ * g)) * c.factor h (h⁻¹ * g) := by
  simpa using repr_smul_basis_mul a 1 h g

/-- Over a group, each basis element of the crossed product is a unit. -/
@[simp]
theorem isUnit_basis (c : CrossedSystem k D G) (g : G) : IsUnit (basis c g) :=
  isUnit_basis_of_isUnit c (Group.isUnit g)

end Group

end CrossedSystem.Algebra
end TauCeti
