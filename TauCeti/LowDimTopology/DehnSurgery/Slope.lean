/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Algebra.Module.Primitive.Basic

/-!
# Slopes on a framed boundary torus

A *slope* on the boundary torus `T` of a knot or link complement is the datum needed to specify a
Dehn filling: the isotopy class of an unoriented essential simple closed curve on `T`, equivalently
a primitive class in `H₁(T; ℤ)` taken modulo sign (Rolfsen, *Knots and Links*, Chapter 9). This is
*basis-free*: it refers only to the homology group `H₁(T; ℤ)`, an abstract rank-two free `ℤ`-module,
with no coordinates chosen. Once `T` is *framed* by an ordered basis `(μ, λ)` of meridian and
longitude, `H₁(T; ℤ)` is identified with `ℤ × ℤ` (first coordinate the `μ`-coefficient, second the
`λ`-coefficient) and every slope acquires a value `p / q ∈ ℚ ∪ {∞}`, the ratio of its coordinates;
the filling then sends the solid torus's meridian to `p · μ + q · λ`.

This file builds the slope arithmetic for the framed model. It keeps two objects distinct: the
sign-quotient `Slope`, which is basis-free, and the `ℚ ∪ {∞}` parametrisation, which depends on a
basis. So `TauCeti.Slope M` is the set of primitive classes modulo sign in an abstract `ℤ`-module
`M`, and every framing-dependent notion — `meridian`, `longitude`, `value`, and the bijection
`slopeEquiv` — belongs to `TauCeti.FramedBoundaryTorus`, which carries its own ordered basis.
For a topological boundary torus, `H₁(T; ℤ)` is `BoundaryTorus.firstHomology`, its degree-one
singular homology; the framed boundary torus of a knot exterior is built in
`TauCeti.LowDimTopology.DehnSurgery.Framing`, as
`TauCeti.IsSolidTorusNeighborhood.framedBoundaryTorus` via
`TauCeti.FramedBoundaryTorus.ofHomeomorph`.

Primitivity of `v : M` is expressed basis-freely: `v` is primitive when some `ℤ`-linear functional
`M →ₗ[ℤ] ℤ` sends it to `1`, so `v` splits off a copy of `ℤ`. Over the standard lattice
`ℤ × ℤ` this is exactly coprimality of the two coordinates, and that concrete arithmetic supplies
the `ℚ ∪ {∞}` bijection through any framing's coordinate isomorphism.

## Main definitions

* `TauCeti.IsPrimitive v`: the class `v : M` is primitive, i.e. some `ℤ`-functional sends it to `1`.
* `TauCeti.Slope M`: primitive classes in `M` modulo the sign action `v ↦ -v` (basis-free).
* `TauCeti.Slope.lift`: a function of primitive classes invariant under `v ↦ -v`, descended to
  slopes.
* `TauCeti.Slope.congr`: transport of `Slope` along a `ℤ`-linear equivalence.
* `TauCeti.slopeValue v`: the value `p / q ∈ ℚ ∪ {∞}` of a class `v = (p, q) : ℤ × ℤ`, being `∞`
  when `q = 0`.
* `TauCeti.slopeEquivStd`: the bijection `Slope (ℤ × ℤ) ≃ ℚ ∪ {∞}` for the standard lattice.
* `TauCeti.BoundaryTorus`: a topological space homeomorphic to the standard two-torus.
* `TauCeti.BoundaryTorus.firstHomology`: its degree-one singular homology with integer coefficients.
* `TauCeti.BoundaryTorus.secondHomology`: its integral second singular homology.
* `TauCeti.FramedBoundaryTorus`: a boundary torus with an ordered meridian-longitude basis of its
  first integral homology group.
* `TauCeti.FramedBoundaryTorus.meridian` / `.longitude`: the slopes `(1, 0)` and `(0, 1)` of the
  framing.
* `TauCeti.FramedBoundaryTorus.value`: the framing-dependent `ℚ ∪ {∞}` value of a slope.
* `TauCeti.FramedBoundaryTorus.slopeEquiv`: the bijection `Slope T.H ≃ ℚ ∪ {∞}` a framing produces.
* `TauCeti.FramedBoundaryTorus.shiftLongitude`: the framing with the same meridian and the
  longitude `λ + n · μ`.

## Main results

* `TauCeti.smul_slopeValue` / `TauCeti.slopeEquivStd_congr`: slope values are equivariant for
  `GL₂(ℤ)`, acting on classes `(p, q)` as on column vectors and on `ℚ ∪ {∞}` by Möbius
  transformations.
* `TauCeti.FramedBoundaryTorus.value_meridian` / `.value_longitude`: the meridian is `∞` and the
  longitude is `0`, fixing the meridian-longitude convention.
* `TauCeti.FramedBoundaryTorus.slopeEquiv_symm_coe_ne_meridian`: a slope of finite value is not
  the meridian.
* `TauCeti.FramedBoundaryTorus.value_mk` / `.slopeEquiv_symm_apply`: the parametrisation in
  coordinates, in each direction — a primitive class has the value of its `(μ, λ)`-coordinates, and
  a value comes from the slope whose coordinates are the corresponding reduced pair.
* `TauCeti.FramedBoundaryTorus.coord_symm_apply`: a pair of coordinates `(p, q)` names the class
  `p · μ + q · λ`, so the filling class of a slope is reachable without unfolding `coord`.
* `TauCeti.FramedBoundaryTorus.value_shiftLongitude`: replacing the longitude `λ` by `λ + n · μ`
  lowers every finite slope value by `n`.

`ℚ ∪ {∞}` is Mathlib's one-point extension `OnePoint ℚ` from
`Mathlib/Topology/Compactification/OnePoint/Basic.lean`; the reduced-fraction bookkeeping reuses
Mathlib's `Rat` normalisation (`Rat.num_div_den`, `Rat.num_div_eq_of_coprime`,
`Rat.den_div_eq_of_coprime`). The Möbius action of `GL (Fin 2) ℚ` on `OnePoint ℚ` is Mathlib's
`OnePoint.instGLAction` from `Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean`.
-/

public section

open scoped OnePoint

open Module

namespace TauCeti

/-! ### Primitive classes and the basis-free slope type

The `Quotient` model of `Slope`, and the bodies of the maps into and out of it, are implementation
details: the underlying setoid is `private` and the bodies stay unexposed, so consumers work
through the public defining equations (`Slope.congr_mk`, `Slope.value_mk`, `slopeOfValue_infty`,
`slopeEquivStd_apply`, …). Those equations are proved by a parenthesised `(rfl)`, which keeps them
ordinary propositional lemmas instead of implicitly `@[defeq]` ones; an exported `@[defeq]` theorem
would have to expose every definition it unfolds. -/

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Two primitive classes represent the same slope when they agree up to sign. This is an
equivalence relation on primitive classes. -/
private def slopeSetoid (M : Type*) [AddCommGroup M] :
    Setoid {v : M // IsPrimitive v} where
  r a b := a.val = b.val ∨ a.val = -b.val
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {a b} h => h.imp Eq.symm fun hab => by rw [hab, neg_neg]
      trans := fun {a b c} hab hbc => by
        rcases hab with hab | hab <;> rcases hbc with hbc | hbc
        · exact Or.inl (hab.trans hbc)
        · exact Or.inr (hab.trans hbc)
        · exact Or.inr (by rw [hab, hbc])
        · exact Or.inl (by rw [hab, hbc, neg_neg]) }

/-- Characterization of the relation defining slopes: representatives agree up to sign. This is
internal to the quotient construction; consumers use `Slope.mk_eq_mk_iff`. -/
private theorem slopeSetoid_rel_iff {a b : {v : M // IsPrimitive v}} :
    slopeSetoid M a b ↔ a.val = b.val ∨ a.val = -b.val :=
  Iff.rfl

/-- A **slope** on a boundary torus with homology `M`: a primitive homology class taken modulo the
sign action, i.e. an unoriented essential simple closed curve up to isotopy. This is basis-free — it
refers only to the abstract module `M`, not to any choice of meridian-longitude basis. -/
def Slope (M : Type*) [AddCommGroup M] : Type _ :=
  Quotient (slopeSetoid M)

namespace Slope

/-- The slope represented by a primitive class `v : M`. -/
def mk (v : M) (h : IsPrimitive v) : Slope M := Quotient.mk (slopeSetoid M) ⟨v, h⟩

/-- Primitive classes that agree up to sign represent the same slope. -/
theorem mk_eq_mk {v w : M} (hv : IsPrimitive v) (hw : IsPrimitive w)
    (h : v = w ∨ v = -w) : mk v hv = mk w hw :=
  Quotient.sound h

/-- Two primitive representatives define the same slope exactly when they agree up to sign. -/
@[simp]
theorem mk_eq_mk_iff {v w : M} (hv : IsPrimitive v) (hw : IsPrimitive w) :
    mk v hv = mk w hw ↔ v = w ∨ v = -w :=
  Quotient.eq

/-- Induction principle for slopes: it suffices to prove a property for `Slope.mk v hv` with `v`
primitive. -/
@[elab_as_elim]
theorem induction_on {C : Slope M → Prop} (s : Slope M)
    (h : ∀ (v : M) (hv : IsPrimitive v), C (mk v hv)) : C s :=
  Quotient.inductionOn s fun v => h v.val v.property

/-- A function of primitive classes that is invariant under the sign action `v ↦ -v` descends to
slopes. -/
def lift {α : Sort*} (f : ∀ v : M, IsPrimitive v → α)
    (hf : ∀ (v : M) (hv : IsPrimitive v), f (-v) hv.neg = f v hv) : Slope M → α :=
  Quotient.lift (fun v => f v.val v.property) fun a b h => by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    rcases h with h | h
    · subst h
      rfl
    · subst h
      exact hf b hb

/-- The descended function takes the value of `f` on the slope of a primitive class. -/
@[simp]
theorem lift_mk {α : Sort*} (f : ∀ v : M, IsPrimitive v → α)
    (hf : ∀ (v : M) (hv : IsPrimitive v), f (-v) hv.neg = f v hv) (v : M) (hv : IsPrimitive v) :
    lift f hf (mk v hv) = f v hv :=
  (rfl)

variable [Module ℤ M] [Module ℤ N]

/-- A `ℤ`-linear equivalence `M ≃ₗ[ℤ] N` transports slopes bijectively; a framing's coordinate
isomorphism uses this to carry a slope to the standard lattice. -/
def congr (φ : M ≃ₗ[ℤ] N) : Slope M ≃ Slope N :=
  Quotient.congr
    { toFun := fun v => ⟨φ v.val, φ.isPrimitive_iff.mpr v.property⟩
      invFun := fun w => ⟨φ.symm w.val, φ.symm.isPrimitive_iff.mpr w.property⟩
      left_inv := fun v => Subtype.ext (φ.symm_apply_apply v.val)
      right_inv := fun w => Subtype.ext (φ.apply_symm_apply w.val) }
    fun a b => by simp only [slopeSetoid_rel_iff, Equiv.coe_fn_mk, ← map_neg, φ.injective.eq_iff]

/-- Transporting the slope of a primitive class `v` along `φ` gives the slope of `φ v`. -/
@[simp]
theorem congr_mk (φ : M ≃ₗ[ℤ] N) (v : M) (h : IsPrimitive v) :
    congr φ (mk v h) = mk (φ v) (φ.isPrimitive_iff.mpr h) :=
  (rfl)

/-- Transporting slopes along `φ` and along `φ.symm` are inverse to one another. -/
@[simp]
theorem congr_symm (φ : M ≃ₗ[ℤ] N) : (congr φ).symm = congr φ.symm := by
  ext s
  induction s using Slope.induction_on with
  | h w hw =>
    rw [Equiv.symm_apply_eq, congr_mk, congr_mk]
    exact mk_eq_mk _ _ (Or.inl (φ.apply_symm_apply w).symm)

end Slope

/-! ### The standard lattice `ℤ × ℤ`

For the standard lattice `ℤ × ℤ`, primitivity is coprimality of the coordinates, and the reduced
fraction `p / q` supplies the `ℚ ∪ {∞}` parametrisation. Every framing produces its own copy of this
bijection through its coordinate isomorphism. -/

/-- The first standard basis vector of `ℤ × ℤ` is primitive. -/
theorem isPrimitive_prod_one_zero : IsPrimitive ((1, 0) : ℤ × ℤ) :=
  isPrimitive_prod_iff.mpr isCoprime_one_left

/-- The second standard basis vector of `ℤ × ℤ` is primitive. -/
theorem isPrimitive_prod_zero_one : IsPrimitive ((0, 1) : ℤ × ℤ) :=
  isPrimitive_prod_iff.mpr isCoprime_one_right

/-- The reduced form `(r.num, r.den)` of a rational is a primitive class. -/
theorem isPrimitive_num_den (r : ℚ) : IsPrimitive ((r.num, (r.den : ℤ)) : ℤ × ℤ) := by
  rw [isPrimitive_prod_iff, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact r.reduced

/-- A primitive class of `ℤ × ℤ` with vanishing second coordinate has first coordinate `±1`. -/
theorem isPrimitive_prod_fst_eq_one_or_neg_one_of_snd_eq_zero {v : ℤ × ℤ} (h : IsPrimitive v)
    (hq : v.2 = 0) : v.1 = 1 ∨ v.1 = -1 := by
  rw [isPrimitive_prod_iff, hq, isCoprime_zero_right, Int.isUnit_iff] at h
  exact h

/-- The value `p / q ∈ ℚ ∪ {∞}` of a class `v = (p, q)`, taken to be `∞` when `q = 0`. This is the
ratio of the meridian- and longitude-coordinates in a framing. -/
def slopeValue (v : ℤ × ℤ) : OnePoint ℚ :=
  if v.2 = 0 then ∞ else ((v.1 : ℚ) / (v.2 : ℚ) : ℚ)

/-- The value of a class `(p, 0)` with vanishing second coordinate is `∞`. -/
@[simp]
theorem slopeValue_of_snd_eq_zero {v : ℤ × ℤ} (hq : v.2 = 0) : slopeValue v = ∞ := ite_eq_left hq

/-- The value of a class `(p, q)` with `q ≠ 0` is the rational `p / q`. -/
@[simp]
theorem slopeValue_of_snd_ne_zero {v : ℤ × ℤ} (hq : v.2 ≠ 0) :
    slopeValue v = ((v.1 : ℚ) / (v.2 : ℚ) : ℚ) := ite_eq_right hq

/-- The value of a class is unchanged by the sign action `v ↦ -v`. -/
theorem slopeValue_neg (v : ℤ × ℤ) : slopeValue (-v) = slopeValue v := by
  simp only [slopeValue, Prod.fst_neg, Prod.snd_neg, neg_eq_zero]
  split_ifs with h
  · rfl
  · congr 1
    push_cast
    rw [neg_div_neg_eq]

/-- The `ℚ ∪ {∞}` value of a standard-lattice slope, the ratio of its coordinates. -/
def Slope.value : Slope (ℤ × ℤ) → OnePoint ℚ :=
  Quotient.lift (fun v => slopeValue v.val) fun _ _ h => by
    rcases h with h | h
    · rw [h]
    · rw [h, slopeValue_neg]

/-- The value of the slope of a primitive class `v` of `ℤ × ℤ` is `slopeValue v`. -/
@[simp]
theorem Slope.value_mk (v : ℤ × ℤ) (h : IsPrimitive v) :
    Slope.value (Slope.mk v h) = slopeValue v := (rfl)

/-- The primitive class attached to a value in `ℚ ∪ {∞}`: the class `(1, 0)` for `∞`, and the
reduced fraction `(r.num, r.den)` for a rational `r`. -/
def slopeOfValue : OnePoint ℚ → Slope (ℤ × ℤ)
  | ∞ => Slope.mk (1, 0) isPrimitive_prod_one_zero
  | (r : ℚ) => Slope.mk (r.num, (r.den : ℤ)) (isPrimitive_num_den r)

/-- The slope attached to `∞` is the class `(1, 0)`. -/
@[simp]
theorem slopeOfValue_infty : slopeOfValue ∞ = Slope.mk (1, 0) isPrimitive_prod_one_zero := (rfl)

/-- The slope attached to a rational `r` is the class of its reduced fraction
`(r.num, r.den)`. -/
@[simp]
theorem slopeOfValue_coe (r : ℚ) :
    slopeOfValue (r : OnePoint ℚ) = Slope.mk (r.num, (r.den : ℤ)) (isPrimitive_num_den r) := (rfl)

/-- Reading off the value of a standard-lattice slope and rebuilding a slope from it recovers the
original slope. -/
theorem slopeOfValue_value (s : Slope (ℤ × ℤ)) : slopeOfValue (Slope.value s) = s := by
  induction s using Slope.induction_on with
  | h v hv =>
    obtain ⟨p, q⟩ := v
    by_cases hq : q = 0
    · subst hq
      rw [Slope.value_mk, slopeValue_of_snd_eq_zero rfl, slopeOfValue_infty]
      rcases isPrimitive_prod_fst_eq_one_or_neg_one_of_snd_eq_zero hv rfl with hp | hp <;> subst hp
      · rfl
      · exact Slope.mk_eq_mk _ _ (Or.inr rfl)
    · rw [Slope.value_mk, slopeValue_of_snd_ne_zero hq, slopeOfValue_coe]
      have hcop : Nat.Coprime p.natAbs q.natAbs :=
        Int.isCoprime_iff_nat_coprime.mp (isPrimitive_prod_iff.mp hv)
      rcases lt_or_gt_of_ne hq with hqneg | hqpos
      · -- `q < 0`: the reduced form of `p / q` is `(-p, -q)`, agreeing with `(p, q)` up to sign.
        have hpos : (0 : ℤ) < -q := by omega
        have hcop' : Nat.Coprime (-p).natAbs (-q).natAbs := by
          rwa [Int.natAbs_neg, Int.natAbs_neg]
        have hval : ((p : ℚ) / (q : ℚ)) = ((-p : ℤ) : ℚ) / ((-q : ℤ) : ℚ) := by
          push_cast; rw [neg_div_neg_eq]
        rw [hval]
        refine Slope.mk_eq_mk _ _ (Or.inr ?_)
        rw [Rat.num_div_eq_of_coprime hpos hcop', Rat.den_div_eq_of_coprime hpos hcop']
        simp
      · -- `q > 0`: the reduced form of `p / q` is exactly `(p, q)`.
        refine Slope.mk_eq_mk _ _ (Or.inl ?_)
        rw [Rat.num_div_eq_of_coprime hqpos hcop, Rat.den_div_eq_of_coprime hqpos hcop]

/-- The standard-lattice slope built from a value in `ℚ ∪ {∞}` has that value again. -/
theorem value_slopeOfValue (x : OnePoint ℚ) : Slope.value (slopeOfValue x) = x := by
  induction x with
  | infty => rw [slopeOfValue_infty, Slope.value_mk, slopeValue_of_snd_eq_zero rfl]
  | coe r =>
    have hd : ((r.den : ℤ)) ≠ 0 := Int.natCast_ne_zero.mpr r.den_ne_zero
    rw [slopeOfValue_coe, Slope.value_mk, slopeValue_of_snd_ne_zero hd,
      Int.cast_natCast, Rat.num_div_den]

/-- **The standard slope parametrisation.** For the standard lattice `ℤ × ℤ`, primitive homology
classes modulo sign biject with `ℚ ∪ {∞}`: a reduced fraction `p / q` corresponds to the primitive
class `(p, q)`, with `∞` the class `(1, 0)`. A framing produces the corresponding bijection on
any boundary torus through its coordinate isomorphism (`TauCeti.FramedBoundaryTorus.slopeEquiv`). -/
def slopeEquivStd : Slope (ℤ × ℤ) ≃ OnePoint ℚ where
  toFun := Slope.value
  invFun := slopeOfValue
  left_inv := slopeOfValue_value
  right_inv := value_slopeOfValue

/-- The standard slope parametrisation sends a slope to its value. -/
@[simp]
theorem slopeEquivStd_apply (s : Slope (ℤ × ℤ)) : slopeEquivStd s = Slope.value s := (rfl)

/-- The inverse of the standard slope parametrisation is `slopeOfValue`. -/
@[simp]
theorem slopeEquivStd_symm_apply (x : OnePoint ℚ) : slopeEquivStd.symm x = slopeOfValue x := (rfl)

/-- Two primitive classes of `ℤ × ℤ` have the same value in `ℚ ∪ {∞}` exactly when they agree up
to sign. -/
theorem slopeValue_eq_slopeValue_iff {v w : ℤ × ℤ} (hv : IsPrimitive v) (hw : IsPrimitive w) :
    slopeValue v = slopeValue w ↔ v = w ∨ v = -w := by
  rw [← Slope.value_mk v hv, ← Slope.value_mk w hw, ← slopeEquivStd_apply, ← slopeEquivStd_apply,
    slopeEquivStd.apply_eq_iff_eq, Slope.mk_eq_mk_iff]

/-! ### Change of basis

`GL₂(ℤ)` acts on the classes `(p, q)` of `ℤ × ℤ` as on column vectors, and through its image in
`GL (Fin 2) ℚ` on `ℚ ∪ {∞}` by Möbius transformations. Slope values intertwine the two actions. -/

/-- **Slope values under a change of basis.** For `g = [[a, b], [c, d]]` in `GL₂(ℤ)` and a nonzero
class `(p, q)`, the Möbius transformation of `g` sends the value `p / q` to the value
`(a p + b q) / (c p + d q)` of the class `(a p + b q, c p + d q)`. -/
theorem smul_slopeValue (g : GL (Fin 2) ℤ) {v : ℤ × ℤ} (hv : v ≠ 0) :
    Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) g • slopeValue v =
      slopeValue (g 0 0 * v.1 + g 0 1 * v.2, g 1 0 * v.1 + g 1 1 * v.2) := by
  obtain ⟨p, q⟩ := v
  by_cases hq : q = 0
  · subst hq
    have hp : p ≠ 0 := by rintro rfl; exact hv rfl
    rw [slopeValue_of_snd_eq_zero (v := (p, 0)) rfl, OnePoint.smul_infty_eq_ite]
    dsimp only
    simp only [mul_zero, add_zero, Matrix.GeneralLinearGroup.map_apply, eq_intCast,
      Int.cast_eq_zero]
    by_cases hc : g 1 0 = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      rw [slopeValue_of_snd_ne_zero (mul_ne_zero hc hp)]
      push_cast
      congr 1
      field_simp
  · rw [slopeValue_of_snd_ne_zero (v := (p, q)) hq, OnePoint.smul_some_eq_ite]
    dsimp only
    simp only [Matrix.GeneralLinearGroup.map_apply, eq_intCast]
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    have key : (g 1 0 : ℚ) * (p / q) + g 1 1 = ((g 1 0 * p + g 1 1 * q : ℤ) : ℚ) / q := by
      push_cast; field_simp
    simp only [key, div_eq_zero_iff, hq', or_false, Int.cast_eq_zero]
    split_ifs with h
    · exact (slopeValue_of_snd_eq_zero h).symm
    · rw [slopeValue_of_snd_ne_zero h]
      congr 1
      have h' : ((g 1 0 * p + g 1 1 * q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
      push_cast at h' ⊢
      field_simp

/-- **The standard slope parametrisation is `GL₂(ℤ)`-equivariant.** Transporting a slope along a
matrix `g : GL₂(ℤ)`, acting on classes `(p, q)` as on column vectors, moves its value by the
Möbius transformation of the image of `g` in `GL (Fin 2) ℚ`. Through the coordinates `T.coord` of
a framed torus, `TauCeti.FramedBoundaryTorus.value_shiftLongitude` corresponds to
`g = [[1, -n], [0, 1]]`, that is, to `x ↦ x - n`. -/
theorem slopeEquivStd_congr (g : GL (Fin 2) ℤ) (s : Slope (ℤ × ℤ)) :
    slopeEquivStd (Slope.congr ((LinearEquiv.finTwoArrow ℤ ℤ).symm ≪≫ₗ
        LinearMap.GeneralLinearGroup.toLinearEquiv (Matrix.GeneralLinearGroup.toLin g) ≪≫ₗ
        LinearEquiv.finTwoArrow ℤ ℤ) s) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) g • slopeEquivStd s := by
  induction s using Slope.induction_on with
  | h v hv =>
    rw [Slope.congr_mk, slopeEquivStd_apply, slopeEquivStd_apply, Slope.value_mk, Slope.value_mk,
      smul_slopeValue g hv.ne_zero]
    simp [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, LinearEquiv.finTwoArrow_apply]

/-! ### Boundary tori and framings

A framing supplies the coordinate isomorphism `H₁(T; ℤ) ≃ ℤ × ℤ` that turns the basis-free `Slope`
into the `ℚ ∪ {∞}` parametrisation. The homology object and the ordered meridian-longitude basis are
carried explicitly, keeping the basis-dependent notions (`meridian`, `longitude`, `value`,
`slopeEquiv`) genuinely parametrised by the framing rather than globally canonical. -/

/-- A **boundary torus** is a topological space that is homeomorphic to the standard two-torus; no
particular homeomorphism is chosen. Its first homology, rather than an unrelated abstract lattice,
is the carrier on which slopes are defined. -/
structure BoundaryTorus where
  /-- The underlying topological space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  /-- The assertion that the space is homeomorphic to the standard two-torus. Only the existence of
  such a homeomorphism is recorded, keeping this field a `Prop`, so it never obstructs equality:
  two boundary tori with the same carrier and the same topology are equal. -/
  parametrization : Nonempty (carrier ≃ₜ UnitAddTorus (Fin 2))

namespace BoundaryTorus

attribute [instance] BoundaryTorus.topologicalSpace

/-- The first singular homology of a boundary torus with integer coefficients. -/
abbrev firstHomology (T : BoundaryTorus) : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of T.carrier)

/-- The second singular homology of a boundary torus with integer coefficients. -/
abbrev secondHomology (T : BoundaryTorus) : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of T.carrier)

end BoundaryTorus

/-- A **framed boundary torus**: a boundary torus together with an ordered
meridian-longitude basis `(μ, λ) = (basis 0, basis 1)` of its actual singular homology group.
The framing is exactly this ordered basis; it is what identifies `H₁(T; ℤ)` with `ℤ × ℤ` and so
what the `ℚ ∪ {∞}` parametrisation depends on. -/
structure FramedBoundaryTorus where
  /-- The boundary torus being framed. -/
  torus : BoundaryTorus
  /-- The ordered meridian-longitude basis `(μ, λ)` framing the torus. -/
  basis : Basis (Fin 2) ℤ torus.firstHomology

namespace FramedBoundaryTorus

/-- The first singular homology group of the underlying boundary torus. -/
abbrev H (T : FramedBoundaryTorus) := T.torus.firstHomology

variable (T : FramedBoundaryTorus)

/-- The coordinate isomorphism `H₁(T; ℤ) ≃ ℤ × ℤ` induced by the ordered basis `(μ, λ)`, sending a
class to its `(μ, λ)`-coordinates. This is the data that makes the parametrisation
basis-dependent. -/
noncomputable def coord : T.H ≃ₗ[ℤ] ℤ × ℤ :=
  T.basis.equivFun ≪≫ₗ LinearEquiv.finTwoArrow ℤ ℤ

/-- The coordinates of a class are its `μ`- and `λ`-coordinates in the framing basis. -/
theorem coord_apply (v : T.H) : T.coord v = (T.basis.repr v 0, T.basis.repr v 1) := by
  simp [coord, LinearEquiv.finTwoArrow_apply]

/-- The coordinates of the first basis vector `μ` of a framing are `(1, 0)`. -/
@[simp]
theorem coord_basis_zero : T.coord (T.basis 0) = (1, 0) := by
  simp [coord, LinearEquiv.finTwoArrow_apply]

/-- The coordinates of the second basis vector `λ` of a framing are `(0, 1)`. -/
@[simp]
theorem coord_basis_one : T.coord (T.basis 1) = (0, 1) := by
  simp [coord, LinearEquiv.finTwoArrow_apply]

/-- The inverse coordinate isomorphism reads a pair of coordinates as the corresponding
combination `p · μ + q · λ` of the framing basis. -/
@[simp]
theorem coord_symm_apply (v : ℤ × ℤ) : T.coord.symm v = v.1 • T.basis 0 + v.2 • T.basis 1 := by
  -- the statement's `•` is the `AddCommGroup` `zsmul`, while the basis expansion produces the
  -- `Module ℤ` action of the homology object; the two agree by `Int.cast_smul_eq_zsmul`
  rw [← Int.cast_smul_eq_zsmul ℤ v.1 (T.basis 0), ← Int.cast_smul_eq_zsmul ℤ v.2 (T.basis 1)]
  simp [coord, Basis.equivFun_symm_apply, Fin.sum_univ_two]

/-- The meridian slope `μ = basis 0` of the framing. -/
noncomputable def meridian : Slope T.H := Slope.mk (T.basis 0) (T.basis.isPrimitive 0)

/-- The meridian slope is the slope of the first basis vector `μ` of the framing. -/
theorem meridian_def : T.meridian = Slope.mk (T.basis 0) (T.basis.isPrimitive 0) := (rfl)

/-- The longitude slope `λ = basis 1` of the framing. -/
noncomputable def longitude : Slope T.H := Slope.mk (T.basis 1) (T.basis.isPrimitive 1)

/-- The longitude slope is the slope of the second basis vector `λ` of the framing. -/
theorem longitude_def : T.longitude = Slope.mk (T.basis 1) (T.basis.isPrimitive 1) := (rfl)

/-- The framing-dependent value `p / q ∈ ℚ ∪ {∞}` of a slope: the ratio of its `(μ, λ)`-coordinates.
Different framings give different values, which is why this is an operation of the framing rather
than of the basis-free `Slope`. -/
noncomputable def value (s : Slope T.H) : OnePoint ℚ :=
  Slope.value (Slope.congr T.coord s)

/-- **The framed slope parametrisation.** A framing makes primitive homology classes modulo sign
biject with `ℚ ∪ {∞}`, a reduced fraction `p / q` corresponding to the class with
`(μ, λ)`-coordinates `(p, q)` and `∞` to the meridian. -/
noncomputable def slopeEquiv : Slope T.H ≃ OnePoint ℚ :=
  (Slope.congr T.coord).trans slopeEquivStd

/-- The framed slope parametrisation sends a slope to its framed value. -/
@[simp]
theorem slopeEquiv_apply (s : Slope T.H) : T.slopeEquiv s = T.value s := (rfl)

/-- The value of the slope of a primitive class is the ratio of its `(μ, λ)`-coordinates. -/
@[simp]
theorem value_mk (v : T.H) (hv : IsPrimitive v) :
    T.value (Slope.mk v hv) = slopeValue (T.coord v) := (rfl)

/-- **The framed parametrisation in the inverse direction.** The slope with value `x ∈ ℚ ∪ {∞}` is
the one whose `(μ, λ)`-coordinates are the standard reduced pair `slopeOfValue x`; for a rational
`p / q` in lowest terms that is the class `p · μ + q · λ`, by
`TauCeti.FramedBoundaryTorus.coord_symm_apply`. -/
@[simp]
theorem slopeEquiv_symm_apply (x : OnePoint ℚ) :
    T.slopeEquiv.symm x = Slope.congr T.coord.symm (slopeOfValue x) := by
  simp [slopeEquiv]

/-- The framed meridian has slope value `∞`. -/
@[simp]
theorem value_meridian : T.value T.meridian = ∞ := by
  simp [meridian]

/-- The framed longitude has slope value `0`. -/
@[simp]
theorem value_longitude : T.value T.longitude = (0 : ℚ) := by
  simp [longitude]

/-- A slope of finite value is not the meridian, whose value is `∞`. -/
theorem slopeEquiv_symm_coe_ne_meridian (x : ℚ) : T.slopeEquiv.symm x ≠ T.meridian := by
  intro hx
  have hv := congrArg T.slopeEquiv hx
  rw [Equiv.apply_symm_apply, slopeEquiv_apply, value_meridian] at hv
  exact OnePoint.coe_ne_infty x hv

/-! ### Changing the longitude -/

/-- The change of `(μ, λ)`-coordinates `(p, q) ↦ (p - n q, q)` that accompanies replacing the
longitude `λ` by `λ + n · μ`. -/
@[simps apply]
private def shiftCoord (n : ℤ) : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ where
  toFun v := (v.1 - n * v.2, v.2)
  invFun v := (v.1 + n * v.2, v.2)
  map_add' v w := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c v := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
  left_inv v := by simp
  right_inv v := by simp

/-- The basis `(μ, λ + n · μ)` of `H₁(T; ℤ)`. -/
noncomputable def shiftLongitudeBasis (n : ℤ) : Basis (Fin 2) ℤ T.H :=
  .ofEquivFun (T.coord ≪≫ₗ shiftCoord n ≪≫ₗ (LinearEquiv.finTwoArrow ℤ ℤ).symm)

/-- The framing of the same torus with the same meridian `μ` and the longitude `λ + n · μ`. For
the boundary torus of a knot exterior this is the framing changed by `n` twists about the
meridian.

This is reducible so that the torus of the new framing is that of `T` for consumers, and hence
that classes of `T.H` are classes of `(T.shiftLongitude n).H`. -/
noncomputable abbrev shiftLongitude (n : ℤ) : FramedBoundaryTorus where
  torus := T.torus
  basis := T.shiftLongitudeBasis n

/-- The coordinates of a class for the shifted framing: `p · μ + q · λ = (p - n q) · μ +
q · (λ + n · μ)`. -/
@[simp]
theorem coord_shiftLongitude (n : ℤ) (x : T.H) :
    (T.shiftLongitude n).coord x = ((T.coord x).1 - n * (T.coord x).2, (T.coord x).2) := by
  have h : (T.shiftLongitude n).basis.equivFun =
      T.coord ≪≫ₗ shiftCoord n ≪≫ₗ (LinearEquiv.finTwoArrow ℤ ℤ).symm :=
    Basis.equivFun_ofEquivFun _
  rw [coord, LinearEquiv.trans_apply, h]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, shiftCoord_apply]

/-- The shifted framing keeps the meridian. -/
@[simp]
theorem shiftLongitudeBasis_zero (n : ℤ) : T.shiftLongitudeBasis n 0 = T.basis 0 := by
  -- `shiftLongitude` is reducible, so the `basis` lemmas of the shifted framing apply here.
  apply (T.shiftLongitude n).coord.injective
  rw [coord_basis_zero, coord_shiftLongitude, coord_basis_zero]
  simp

/-- The longitude of the shifted framing is `λ + n · μ`. -/
@[simp]
theorem shiftLongitudeBasis_one (n : ℤ) :
    T.shiftLongitudeBasis n 1 = T.basis 1 + n • T.basis 0 := by
  -- `shiftLongitude` is reducible, so the `basis` lemmas of the shifted framing apply here.
  apply (T.shiftLongitude n).coord.injective
  rw [coord_basis_one, coord_shiftLongitude, map_add, map_zsmul, coord_basis_one,
    coord_basis_zero]
  simp

/-- **Slope values under a change of longitude.** Replacing the longitude `λ` by `λ + n · μ`
lowers every finite slope value by `n` and keeps `∞`: the class `p · μ + q · λ` is
`(p - n q) · μ + q · (λ + n · μ)`.

This is not a `simp` lemma: framings such as the preferred framing of a knot are reducible
`shiftLongitude`s, and this rewrite would preempt the specialised meridian and longitude rules. -/
theorem value_shiftLongitude (n : ℤ) (s : Slope T.H) :
    (T.shiftLongitude n).value s = (T.value s).map (· - (n : ℚ)) := by
  induction s using Slope.induction_on with
  | h v hv =>
    rw [value_mk, value_mk, coord_shiftLongitude]
    by_cases hq : (T.coord v).2 = 0
    · simp [hq]
    · rw [slopeValue_of_snd_ne_zero hq, slopeValue_of_snd_ne_zero (by exact hq), OnePoint.map_some]
      congr 1
      push_cast
      field_simp

/-- The original meridian retains slope value `∞` after shifting the longitude. -/
@[simp]
theorem value_shiftLongitude_meridian (n : ℤ) :
    (T.shiftLongitude n).value T.meridian = ∞ := by
  simp only [value_shiftLongitude, value_meridian, OnePoint.map_infty]

/-- The original longitude has slope value `-n` after shifting the longitude by `n`. -/
@[simp]
theorem value_shiftLongitude_longitude (n : ℤ) :
    (T.shiftLongitude n).value T.longitude = ((-n : ℤ) : ℚ) := by
  rw [value_shiftLongitude, value_longitude]
  simp

/-- Shifting the longitude by `0` leaves the framing unchanged. -/
@[simp]
theorem shiftLongitude_zero : T.shiftLongitude 0 = T := by
  obtain ⟨torus, basis⟩ := T
  dsimp only [shiftLongitude]
  congr 1
  refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
  fin_cases i
  · exact shiftLongitudeBasis_zero _ 0
  · simp [shiftLongitudeBasis_one]

end FramedBoundaryTorus

end TauCeti
