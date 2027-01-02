/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points

import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.Polynomial.Laurent.Scale

/-!
# The dynamic parabolic, unipotent and Levi subgroups of a cocharacter

Let `H` be a commutative Hopf algebra over `R`, so that `Spec H` is an affine group scheme `G`,
and let `l : H →ₐc[R] R[T;T⁻¹]` be a **cocharacter**, that is, a homomorphism of group schemes
`𝔾ₘ → G` written contravariantly on coordinate rings. The *dynamic method* attaches to `l`
three subgroups
of the convolution group `G(A) = H →ₐ[R] A` of `A`-points, for every commutative `R`-algebra `A`,
using only limits of one-parameter conjugation and no root data:

* the **parabolic** `P(l)(A)`: the points `g` for which `t ↦ l(t) · g · l(t)⁻¹` extends over
  `t = 0`;
* the **Levi** `Z(l)(A)`: the points centralized by `l`;
* the **unipotent** subgroup `U(l)(A)`: the points whose limit at `t = 0` is the identity.

Everything is phrased on the functor of points, which is where these conditions are honest: the
conjugate of `g` by the *generic* point `l(T)` is a point of `G` with values in the Laurent
polynomial ring `A[T;T⁻¹]`, and `g` lies in `P(l)(A)` exactly when that conjugate lies in the
image of the points with values in `A[X]`. Since `A[X] → A[T;T⁻¹]` is injective the extension is
unique, so extending and then evaluating at `X = 0` is a group homomorphism
`limit : P(l)(A) → G(A)`, whose kernel is `U(l)(A)`.

The main theorem is the **Levi decomposition on points**: `limit` takes values in `Z(l)(A)` and
restricts to the identity there, so it is a retraction of `P(l)(A)` onto `Z(l)(A)`. Consequently
`U(l)(A)` and `Z(l)(A)` generate `P(l)(A)`, meet trivially, and the resulting factorization is
unique; `U(l)(A)` is moreover normalized by `P(l)(A)`. That `limit g` is centralized by `l` is
the generic identity `l(T) · F(X) · l(T)⁻¹ = F(T · X)` over `A[X][T;T⁻¹]`, proved by comparing
two substitutions inside `A[T;T⁻¹][T';T'⁻¹]`, where the cocycle relation
`l(T · T') = l(T) · l(T')` is available; specializing that identity at `X = 0` gives the
statement.

All three subgroups are preserved by change of value algebra, so they are subgroup functors of
the functor of points, and `limit` is natural. Representability of these subfunctors by closed
subschemes is not addressed here. For a commutative affine group the whole construction
degenerates: `P(l)` and `Z(l)` are everything and `U(l)` is trivial.

## Main declarations

* `TauCeti.Cocharacter.parabolic`, `TauCeti.Cocharacter.levi` and
  `TauCeti.Cocharacter.unipotent`: the three dynamic subgroups.
* `TauCeti.Cocharacter.mem_parabolic_iff_forall_coeff_conjugate_eq_zero` and
  `TauCeti.Cocharacter.mem_levi_iff_forall_coeff_conjugate_eq_zero`: membership as the vanishing
  of the negative, respectively the nonzero, Laurent coefficients of the conjugate.
* `TauCeti.Cocharacter.limit`: the limit homomorphism `P(l)(A) → G(A)`.
* `TauCeti.Cocharacter.limit_eq_of_conjugate_eq`: the limit of a point depends only on its conjugate
  by the cocharacter.
* `TauCeti.Cocharacter.limit_eq_one_iff_coeff_conjugate`: the limit is the identity exactly when the
  constant coefficient of the conjugate is the counit.
* `TauCeti.Cocharacter.toConv_aeval_unit_comp_extend`: the extension over `t = 0` of the conjugates
  of a point has the value `l(u) · g · l(u)⁻¹` at each unit `u`.
* `TauCeti.Cocharacter.pointsHom_mul_mul_inv_mem_range_of_mem_parabolic`: for a point of `P(l)(A)`
  and a unit `u` of an `A`-algebra that comes from `A`, that value comes from an `A`-valued point,
  the value of the extension (`TauCeti.Cocharacter.mapValue_mapValue_aeval_extend`).
* `TauCeti.Cocharacter.limit_of_mem_levi` and `TauCeti.Cocharacter.limit_mem_levi`: the limit is
  a retraction of the dynamic parabolic onto its Levi subgroup.
* `TauCeti.Cocharacter.eq_limit_mul_mul_limit_inv`: if a point of `P(l)(A)` conjugates a point of
  `Z(l)(A)` into `Z(l)(A)`, then its limit does so with the same result.
* `TauCeti.Cocharacter.coeff_coeff_conjugate_conjugate`: the cocycle identity for conjugation by
  the generic point, on coefficients.
* `TauCeti.Cocharacter.unipotent_sup_levi`, `TauCeti.Cocharacter.unipotent_inf_levi`,
  `TauCeti.Cocharacter.conj_mem_unipotent` and
  `TauCeti.Cocharacter.eq_of_unipotent_mul_levi_eq`: the Levi decomposition.
* `TauCeti.Cocharacter.parabolic_le_normalizer_unipotent` and
  `TauCeti.Cocharacter.normal_unipotent_subgroupOf_parabolic`: `P(l)(A)` normalizes `U(l)(A)`,
  and so does `Z(l)(A)` (`BialgHom.range_subtype_levi_le_normalizer_unipotent`).
* `TauCeti.Cocharacter.parabolic_le_comap`, `TauCeti.Cocharacter.levi_le_comap` and
  `TauCeti.Cocharacter.unipotent_le_comap`: the three subgroups are subgroup functors.
* `BialgHom.pointsHom_mem_center_levi`: the values of a cocharacter are central in `Z(l)(A)`.
* `BialgHom.conj_genericPoint_mem_levi_iff`: a point of `P(l)` conjugates the generic point
  `l(T)` into `Z(l)` exactly when it lies in `Z(l)`.

## References

* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), §2.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.

The point maps and conjugation by the generic point (`TauCeti.Cocharacter.conjugate`) are
defined in `TauCeti.Algebra.AlgebraicGroup.Dynamic.Points`. The subgroup constructions here
apply to possibly noncommutative Hopf algebras as well.
-/

public section

open WithConv

namespace TauCeti

namespace Cocharacter

variable {R H A B : Type*} [CommSemiring R] [Semiring H]
variable [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

variable [_root_.HopfAlgebra R H]

/-! ### Conjugation by the generic point -/

section Naturality

variable (φ : A →ₐ[R] B) (l : H →ₐc[R] LaurentPolynomial R)

/-- **Conjugation by the generic point, pushed forward along an arbitrary homomorphism `ψ` out of
`A[T;T⁻¹]`**: it becomes conjugation by the value of the cocharacter at the image of `T`. -/
theorem mapValue_conjugate {C : Type*} [CommSemiring C] [Algebra R C]
    (ψ : LaurentPolynomial A →ₐ[R] C) (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue ψ (conjugate A l g) =
      pointsHom C l (Units.map ψ.toMonoidHom (LaurentPolynomial.genericUnit A)) *
        AlgHom.mapValue (ψ.comp (IsScalarTower.toAlgHom R A (LaurentPolynomial A))) g *
        (pointsHom C l (Units.map ψ.toMonoidHom (LaurentPolynomial.genericUnit A)))⁻¹ := by
  rw [conjugate_apply, map_mul, map_mul, map_inv, genericPoint_eq_pointsHom,
    mapValue_pointsHom, constPoint_apply, ← AlgHom.mapValue_apply, AlgHom.mapValue_comp,
    MonoidHom.comp_apply]

/-- Evaluating generic conjugation at a unit `u` is conjugation by the value of the cocharacter
at `u`. -/
theorem _root_.BialgHom.mapValue_laurentEval_conjugate (u : Aˣ) (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue ((laurentEval (R := A) u).restrictScalars R) (conjugate A l g) =
      pointsHom A l u * g * (pointsHom A l u)⁻¹ := by
  set e : LaurentPolynomial A →ₐ[R] A := (laurentEval (R := A) u).restrictScalars R
  rw [mapValue_conjugate]
  have hu : Units.map e.toMonoidHom (LaurentPolynomial.genericUnit A) = u :=
    (LaurentPolynomial.map_genericUnit A (laurentEval (R := A) u)).trans
      (laurentEvalEquiv_symm_laurentEval u)
  have hc : e.comp (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) = AlgHom.id R A := by
    ext a
    simp [e]
  rw [hu, hc]
  simp

/-- The value of `l(u) g l(u)⁻¹` on the function `h` is the Laurent polynomial `h(l(T) g l(T)⁻¹)`
evaluated at `u`. -/
theorem _root_.BialgHom.ofConv_pointsHom_mul_mul_inv_apply (u : Aˣ) (g : WithConv (H →ₐ[R] A))
    (h : H) :
    (pointsHom A l u * g * (pointsHom A l u)⁻¹).ofConv h =
      laurentEval u ((conjugate A l g).ofConv h) := by
  rw [← l.mapValue_laurentEval_conjugate u g, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply, AlgHom.restrictScalars_apply]

/-- Evaluating generic conjugation at the Laurent parameter one recovers the original point. -/
theorem mapValue_laurentEval_one_conjugate (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue ((laurentEval (R := A) (1 : Aˣ)).restrictScalars R)
      (conjugate A l g) = g := by
  simpa using l.mapValue_laurentEval_conjugate 1 g

/-- **Conjugation by the generic point is natural in the value algebra.** -/
theorem mapValue_conjugate_mapAlgHom (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ φ) (conjugate A l g) =
      conjugate B l (AlgHom.mapValue φ g) := by
  simp only [conjugate_apply, map_mul, map_inv, mapValue_genericPoint, mapValue_constPoint]

end Naturality

/-! ### The dynamic parabolic and its limit homomorphism -/

variable (A) in
/-- **The dynamic parabolic subgroup `P(l)(A)`**: the `A`-points `g` of the affine group such
that the conjugate `l(T) · g · l(T)⁻¹` extends over the origin, that is, lies in the image of
the `A[X]`-points. Geometrically, these are the points for which `lim_{t → 0} l(t) g l(t)⁻¹`
exists. -/
noncomputable def parabolic (l : H →ₐc[R] LaurentPolynomial R) :
    Subgroup (WithConv (H →ₐ[R] A)) :=
  (ofPolyPoint (R := R) (H := H) A).range.comap (conjugate A l)

variable {l : H →ₐc[R] LaurentPolynomial R}

/-- Membership in the dynamic parabolic is the existence of an extension over the origin. -/
theorem mem_parabolic_iff {g : WithConv (H →ₐ[R] A)} :
    g ∈ parabolic A l ↔ ∃ F : WithConv (H →ₐ[R] Polynomial A), ofPolyPoint A F = conjugate A l g :=
  Iff.rfl

/-- An extension over the origin exhibits membership in the dynamic parabolic. -/
theorem mem_parabolic_of_eq {g : WithConv (H →ₐ[R] A)} {F : WithConv (H →ₐ[R] Polynomial A)}
    (hF : ofPolyPoint A F = conjugate A l g) : g ∈ parabolic A l :=
  ⟨F, hF⟩

/-- Membership in the dynamic parabolic is the vanishing of every negative coefficient of the
conjugation family. -/
theorem mem_parabolic_iff_forall_coeff_conjugate_eq_zero {g : WithConv (H →ₐ[R] A)} :
    g ∈ parabolic A l ↔
      ∀ h : H, ∀ n : ℤ, n < 0 → ((conjugate A l g).ofConv h).coeff n = 0 := by
  rw [mem_parabolic_iff, exists_ofPolyPoint_eq_iff]

variable (A l) in
/-- The unique `A[X]`-point extending the conjugate of a point of the dynamic parabolic. -/
noncomputable def extend : parabolic A l →* WithConv (H →ₐ[R] Polynomial A) :=
  (MonoidHom.ofInjective (ofPolyPoint_injective (R := R) (H := H) A)).symm.toMonoidHom.comp
    (MonoidHom.codRestrict ((conjugate A l).comp (parabolic A l).subtype) _ fun g => g.property)

/-- The chosen extension does induce the conjugate it extends. -/
@[simp]
theorem ofPolyPoint_extend (g : parabolic A l) :
    ofPolyPoint A (extend A l g) = conjugate A l (g : WithConv (H →ₐ[R] A)) := by
  have := (MonoidHom.ofInjective (ofPolyPoint_injective (R := R) (H := H) A)).apply_symm_apply
    (⟨conjugate A l (g : WithConv (H →ₐ[R] A)), g.property⟩ : (ofPolyPoint (R := R) (H
        := H) A).range)
  exact congrArg Subtype.val this

/-- The extension over the origin is unique. -/
theorem extend_unique {g : parabolic A l} {F : WithConv (H →ₐ[R] Polynomial A)}
    (hF : ofPolyPoint A F = conjugate A l (g : WithConv (H →ₐ[R] A))) : extend A l g = F :=
  ofPolyPoint_injective A (by rw [ofPolyPoint_extend, hF])

variable (A l) in
/-- **The limit homomorphism** `P(l)(A) → G(A)`, `g ↦ lim_{t → 0} l(t) g l(t)⁻¹`. It is a group
homomorphism because it is the composite of two group homomorphisms: extension over the origin
and evaluation there. -/
noncomputable def limit : parabolic A l →* WithConv (H →ₐ[R] A) :=
  (evalZeroPoint A).comp (extend A l)

/-- The limit is the extension over the origin, evaluated there. -/
theorem limit_apply (g : parabolic A l) : limit A l g = evalZeroPoint A (extend A l g) := by
  rw [limit, MonoidHom.comp_apply]

/-- The dynamic limit evaluates the constant coefficient of the conjugation family. -/
theorem limit_apply_eq_coeff_conjugate (g : parabolic A l) (h : H) :
    (limit A l g).ofConv h = ((conjugate A l g.val).ofConv h).coeff 0 := by
  rw [← ofPolyPoint_extend g, limit_apply, coeff_zero_ofPolyPoint_ofConv_apply]

/-- The limit of a point `g` depends only on the conjugate of `g` by the cocharacter. -/
theorem limit_eq_of_conjugate_eq {l' : H →ₐc[R] LaurentPolynomial R} {g : WithConv (H →ₐ[R] A)}
    (h : conjugate A l' g = conjugate A l g) (hg : g ∈ parabolic A l)
    (hg' : g ∈ parabolic A l') : limit A l' ⟨g, hg'⟩ = limit A l ⟨g, hg⟩ :=
  WithConv.ext <| AlgHom.ext fun x ↦ by
    rw [limit_apply_eq_coeff_conjugate, limit_apply_eq_coeff_conjugate, h]

/-- The limit of a point is the identity exactly when the constant coefficient of its conjugation
family is the counit. -/
theorem limit_eq_one_iff_coeff_conjugate {g : parabolic A l} :
    limit A l g = 1 ↔
      ∀ h : H, ((conjugate A l g.val).ofConv h).coeff 0 = algebraMap R A (Coalgebra.counit h) := by
  simp only [← limit_apply_eq_coeff_conjugate]
  refine ⟨fun hg h ↦ ?_, fun hg ↦ WithConv.ext (AlgHom.ext fun h ↦ ?_)⟩
  all_goals rw [hg, AlgHom.convOne_apply]

/-- Evaluating the extending conjugation family at a unit `u` gives the conjugate of the original
point by the value of the cocharacter at `u`. -/
theorem toConv_aeval_unit_comp_extend (g : parabolic A l) (u : Aˣ) :
    toConv (((Polynomial.aeval (u : A)).restrictScalars R).comp (extend A l g).ofConv) =
      pointsHom A l u * g.val * (pointsHom A l u)⁻¹ := by
  rw [← AlgHom.mapValue_apply]
  let e : LaurentPolynomial A →ₐ[R] A := (laurentEval (R := A) u).restrictScalars R
  have he : e.comp (Polynomial.toLaurentAlg.restrictScalars R) =
      (Polynomial.aeval (u : A)).restrictScalars R := by
    simpa only [e, AlgHom.restrictScalars_comp] using
      congrArg (fun φ : Polynomial A →ₐ[A] A ↦ φ.restrictScalars R)
        (laurentEval_comp_toLaurentAlg (R := A) u)
  rw [← he, AlgHom.mapValue_comp, MonoidHom.comp_apply,
    AlgHom.mapValue_apply (Polynomial.toLaurentAlg.restrictScalars R),
    ← ofPolyPoint_apply, ofPolyPoint_extend]
  exact l.mapValue_laurentEval_conjugate u g.val

/-- Evaluating the extending conjugation family at one recovers the original point. -/
@[simp]
theorem toConv_aeval_one_comp_extend (g : parabolic A l) :
    toConv (((Polynomial.aeval (1 : A)).restrictScalars R).comp (extend A l g).ofConv) =
      g.val := by
  simpa using toConv_aeval_unit_comp_extend g 1

/-- Evaluating the extending conjugation family at zero gives the limit. -/
@[simp]
theorem toConv_aeval_zero_comp_extend (g : parabolic A l) :
    toConv (((Polynomial.aeval (0 : A)).restrictScalars R).comp (extend A l g).ofConv) =
      limit A l g := by
  rw [limit_apply, evalZeroPoint_apply]

/-! ### The Levi and unipotent parts -/

variable (A) in
/-- **The dynamic Levi subgroup `Z(l)(A)`**: the `A`-points centralized by the cocharacter, that
is, those fixed by conjugation by the generic point `l(T)`. -/
noncomputable def levi (l : H →ₐc[R] LaurentPolynomial R) :
    Subgroup (WithConv (H →ₐ[R] A)) :=
  MonoidHom.eqLocus (conjugate A l) (constPoint A)

/-- Membership in the Levi subgroup means being fixed by conjugation by `l(T)`. -/
theorem mem_levi_iff {g : WithConv (H →ₐ[R] A)} :
    g ∈ levi A l ↔ conjugate A l g = constPoint A g :=
  Iff.rfl

/-- Membership in the dynamic Levi is the vanishing of every nonconstant coefficient of the
conjugation family. -/
theorem mem_levi_iff_forall_coeff_conjugate_eq_zero {g : WithConv (H →ₐ[R] A)} :
    g ∈ levi A l ↔
      ∀ h : H, ∀ n : ℤ, n ≠ 0 → ((conjugate A l g).ofConv h).coeff n = 0 := by
  rw [mem_levi_iff]
  refine ⟨fun hg h n hn ↦ ?_, fun hg ↦ WithConv.ext (AlgHom.ext fun h ↦ ?_)⟩
  · rw [hg, constPoint_ofConv_apply, LaurentPolynomial.C_apply, ite_eq_right hn]
  · -- The conjugate of `h` is constant, and its value at `T = 1` is `g h`.
    have hc : (conjugate A l g).ofConv h =
        LaurentPolynomial.C (((conjugate A l g).ofConv h).coeff 0) := by
      ext n
      rw [LaurentPolynomial.C_apply]
      split_ifs with hn
      · rw [hn]
      · exact hg h n hn
    have h1 := congrArg (fun x : WithConv (H →ₐ[R] A) ↦ x.ofConv h)
      (mapValue_laurentEval_one_conjugate l g)
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] at h1
    rw [constPoint_ofConv_apply, ← h1, hc]
    simp

/-- The Levi subgroup is contained in the dynamic parabolic: a fixed point extends by a
constant. -/
theorem levi_le_parabolic : levi A l ≤ parabolic A l := fun g hg =>
  mem_parabolic_of_eq (F := constPolyPoint A g) <| by
    rw [ofPolyPoint_constPolyPoint]
    exact (mem_levi_iff.mp hg).symm

/-- The extension of a point of the Levi subgroup is the constant point. -/
theorem extend_of_mem_levi {g : WithConv (H →ₐ[R] A)} (hg : g ∈ levi A l) :
    extend A l ⟨g, levi_le_parabolic hg⟩ = constPolyPoint A g :=
  extend_unique <| by
    rw [ofPolyPoint_constPolyPoint]
    exact (mem_levi_iff.mp hg).symm

/-- The limit homomorphism restricts to the identity on the Levi subgroup: it is a retraction of
the dynamic parabolic onto its Levi part. -/
theorem limit_of_mem_levi {g : WithConv (H →ₐ[R] A)} (hg : g ∈ levi A l) :
    limit A l ⟨g, levi_le_parabolic hg⟩ = g := by
  rw [limit_apply, extend_of_mem_levi hg, evalZeroPoint_constPolyPoint]

/-- If a point `p` of `P(l)` conjugates a point `x` of `Z(l)` to a point `y` of `Z(l)`, then so does
the limit of `p`. -/
theorem eq_limit_mul_mul_limit_inv {p x y : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l)
    (hx : x ∈ levi A l) (hy : y ∈ levi A l) (h : y = p * x * p⁻¹) :
    y = limit A l ⟨p, hp⟩ * x * (limit A l ⟨p, hp⟩)⁻¹ := by
  have hsub : (⟨y, levi_le_parabolic hy⟩ : parabolic A l) =
      ⟨p, hp⟩ * ⟨x, levi_le_parabolic hx⟩ * ⟨p, hp⟩⁻¹ := Subtype.ext h
  have key := congrArg (limit A l) hsub
  rwa [map_mul, map_mul, map_inv, limit_of_mem_levi hy, limit_of_mem_levi hx] at key

variable (A l) in
/-- **The dynamic unipotent subgroup `U(l)(A)`**: the points of the dynamic parabolic whose limit
is the identity. It is the kernel of the limit homomorphism, hence normal in `P(l)(A)`. -/
noncomputable def unipotent : Subgroup (WithConv (H →ₐ[R] A)) :=
  (limit A l).ker.map (parabolic A l).subtype

/-- Membership in the dynamic unipotent subgroup means lying in the parabolic with trivial
limit. -/
theorem mem_unipotent_iff {g : WithConv (H →ₐ[R] A)} :
    g ∈ unipotent A l ↔ ∃ hg : g ∈ parabolic A l, limit A l ⟨g, hg⟩ = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, hg⟩, h, rfl⟩

/-- The dynamic unipotent subgroup is contained in the dynamic parabolic. -/
theorem unipotent_le_parabolic : unipotent A l ≤ parabolic A l :=
  Subgroup.map_subtype_le _

/-- The dynamic unipotent subgroup meets the Levi subgroup trivially. -/
theorem unipotent_inf_levi : unipotent A l ⊓ levi A l = ⊥ := by
  refine le_antisymm (fun g hg => ?_) bot_le
  obtain ⟨hgP, hg1⟩ := mem_unipotent_iff.mp hg.1
  rw [Subgroup.mem_bot, ← limit_of_mem_levi hg.2, ← hg1]

/-- A point lying in both the dynamic unipotent subgroup and the Levi subgroup is trivial. -/
theorem eq_one_of_mem_unipotent_of_mem_levi {g : WithConv (H →ₐ[R] A)} (hu : g ∈ unipotent A l)
    (hz : g ∈ levi A l) : g = 1 := by
  have hg : g ∈ unipotent A l ⊓ levi A l := ⟨hu, hz⟩
  rwa [unipotent_inf_levi, Subgroup.mem_bot] at hg

/-! ### Cocharacter values, and the commutative case -/

/-- **The values of the cocharacter lie in its own Levi subgroup.** They commute with the generic
point because the multiplicative group is commutative. -/
theorem pointsHom_mem_levi (u : Aˣ) : pointsHom A l u ∈ levi A l := by
  set v := Units.map (IsScalarTower.toAlgHom R A (LaurentPolynomial A)).toMonoidHom u
  have h : constPoint A (pointsHom A l u) = pointsHom (LaurentPolynomial A) l v := by
    rw [constPoint_apply, ← AlgHom.mapValue_apply]
    exact mapValue_pointsHom _ l u
  rw [mem_levi_iff, conjugate_apply, h, genericPoint_eq_pointsHom,
    (pointsHom_commute (A := LaurentPolynomial A) l (LaurentPolynomial.genericUnit A) v).eq,
    mul_assoc,
    mul_inv_cancel, mul_one]

variable (l) in
/-- The generic point `λ(T)` of a cocharacter lies in its own Levi subgroup. -/
theorem genericPoint_mem_levi : genericPoint A l ∈ levi (LaurentPolynomial A) l := by
  rw [genericPoint_eq_pointsHom]
  exact pointsHom_mem_levi _

/-- For a commutative affine group every point is fixed by conjugation, so the dynamic Levi
subgroup attached to any cocharacter is everything. -/
theorem levi_eq_top [Coalgebra.IsCocomm R H] : levi A l = ⊤ :=
  eq_top_iff.mpr fun g _ => by
    rw [mem_levi_iff, conjugate_apply, mul_comm (genericPoint A l), mul_assoc, mul_inv_cancel,
      mul_one]

/-- For a commutative affine group the dynamic parabolic attached to any cocharacter is
everything. -/
theorem parabolic_eq_top [Coalgebra.IsCocomm R H] : parabolic A l = ⊤ :=
  eq_top_iff.mpr ((levi_eq_top (A := A) (l := l)).symm.le.trans levi_le_parabolic)

/-- For a commutative affine group the dynamic unipotent subgroup attached to any cocharacter is
trivial. -/
theorem unipotent_eq_bot [Coalgebra.IsCocomm R H] : unipotent A l = ⊥ := by
  have h := unipotent_inf_levi (A := A) (l := l)
  rwa [levi_eq_top, inf_top_eq] at h

/-! ### Functoriality of the dynamic subgroups in the value algebra -/

section Functoriality

variable (φ : A →ₐ[R] B)

/-- **The dynamic parabolic is a subgroup functor**: it is preserved by change of value
algebra. -/
theorem parabolic_le_comap : parabolic A l ≤ (parabolic B l).comap (AlgHom.mapValue φ) := by
  intro g hg
  obtain ⟨F, hF⟩ := mem_parabolic_iff.mp hg
  refine Subgroup.mem_comap.mpr
    (mem_parabolic_of_eq (F := AlgHom.mapValue (Polynomial.mapAlgHom φ) F) ?_)
  rw [← mapValue_ofPolyPoint, hF, mapValue_conjugate_mapAlgHom]

/-- The Levi subgroup is preserved by change of value algebra. -/
theorem levi_le_comap : levi A l ≤ (levi B l).comap (AlgHom.mapValue φ) := fun g hg => by
  rw [Subgroup.mem_comap, mem_levi_iff, ← mapValue_conjugate_mapAlgHom, mem_levi_iff.mp hg,
    mapValue_constPoint]

/-- The extension over the origin is natural in the value algebra. -/
theorem extend_mapValue (g : parabolic A l) :
    extend B l ⟨AlgHom.mapValue φ (g : WithConv (H →ₐ[R] A)), parabolic_le_comap φ g.property⟩ =
      AlgHom.mapValue (Polynomial.mapAlgHom φ) (extend A l g) :=
  extend_unique (by
    rw [← mapValue_ofPolyPoint, ofPolyPoint_extend, mapValue_conjugate_mapAlgHom])

/-- The limit homomorphism is natural in the value algebra. -/
theorem mapValue_limit (g : parabolic A l) :
    AlgHom.mapValue φ (limit A l g) =
      limit B l ⟨AlgHom.mapValue φ (g : WithConv (H →ₐ[R] A)), parabolic_le_comap φ g.property⟩
          := by
  rw [limit_apply, limit_apply, extend_mapValue, mapValue_evalZeroPoint]

/-- The unipotent subgroup is preserved by change of value algebra. -/
theorem unipotent_le_comap : unipotent A l ≤ (unipotent B l).comap (AlgHom.mapValue φ) := by
  intro g hg
  obtain ⟨hgP, hg1⟩ := mem_unipotent_iff.mp hg
  refine Subgroup.mem_comap.mpr (mem_unipotent_iff.mpr ⟨parabolic_le_comap φ hgP, ?_⟩)
  rw [← mapValue_limit φ ⟨g, hgP⟩, hg1, map_one]

end Functoriality

section BaseChange

variable [Algebra A B] [IsScalarTower R A B] {ϖ : A} {t : Bˣ} {g : WithConv (H →ₐ[R] A)}

/-- Let `g ∈ G(A)` lie in the dynamic parabolic `P(l)`, and let the unit `t` of `B` be the image of
`ϖ ∈ A`. The value at `ϖ` of the extension of the conjugates of `g` over the origin is a point of
`G(A)` whose image in `G(B)` is `l(t) g l(t)⁻¹`. -/
theorem mapValue_mapValue_aeval_extend (ht : algebraMap A B ϖ = t) (hg : g ∈ parabolic A l) :
    AlgHom.mapValue (IsScalarTower.toAlgHom R A B)
        (AlgHom.mapValue ((Polynomial.aeval ϖ).restrictScalars R) (extend A l ⟨g, hg⟩)) =
      pointsHom B l t * AlgHom.mapValue (IsScalarTower.toAlgHom R A B) g *
        (pointsHom B l t)⁻¹ := by
  let φ := IsScalarTower.toAlgHom R A B
  have h := toConv_aeval_unit_comp_extend ⟨_, parabolic_le_comap φ hg⟩ t
  rw [← AlgHom.mapValue_apply, extend_mapValue φ ⟨g, hg⟩, AlgHom.mapValue_mapValue] at h
  rw [← h, AlgHom.mapValue_mapValue]
  refine congrArg (fun ψ ↦ AlgHom.mapValue ψ _) (AlgHom.ext fun p ↦ ?_)
  simp [φ, ← ht, Polynomial.aeval_def]

/-- If `g ∈ G(A)` lies in the dynamic parabolic `P(l)` and the unit `t` of `B` comes from `A`, then
`l(t) g l(t)⁻¹` comes from `G(A)`. The point it comes from is given by
`TauCeti.Cocharacter.mapValue_mapValue_aeval_extend`. -/
theorem pointsHom_mul_mul_inv_mem_range_of_mem_parabolic (ht : algebraMap A B ϖ = t)
    (hg : g ∈ parabolic A l) :
    pointsHom B l t * AlgHom.mapValue (IsScalarTower.toAlgHom R A B) g * (pointsHom B l t)⁻¹ ∈
      (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom R A B)).range :=
  ⟨_, mapValue_mapValue_aeval_extend ht hg⟩

end BaseChange

/-- Constant points of the dynamic parabolic are Laurent-valued points of the dynamic
parabolic. -/
theorem constPoint_mem_parabolic {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) :
    constPoint A g ∈ parabolic (LaurentPolynomial A) l := by
  simpa only [Subgroup.mem_comap, constPoint_apply, AlgHom.mapValue_apply] using
    parabolic_le_comap (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) hg

/-- Constant points of the Levi subgroup are Laurent-valued points of the Levi subgroup. -/
theorem constPoint_mem_levi {g : WithConv (H →ₐ[R] A)} (hg : g ∈ levi A l) :
    constPoint A g ∈ levi (LaurentPolynomial A) l := by
  simpa only [Subgroup.mem_comap, constPoint_apply, AlgHom.mapValue_apply] using
    levi_le_comap (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) hg

/-- Constant points of the unipotent subgroup are Laurent-valued points of the unipotent
subgroup. -/
theorem constPoint_mem_unipotent {g : WithConv (H →ₐ[R] A)} (hg : g ∈ unipotent A l) :
    constPoint A g ∈ unipotent (LaurentPolynomial A) l := by
  simpa only [Subgroup.mem_comap, constPoint_apply, AlgHom.mapValue_apply] using
    unipotent_le_comap (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) hg

/-! ### The limit lies in the Levi subgroup -/

section LeviRetraction

variable (R A) in
/-- The substitution `T ↦ T · T'`, as an `R`-algebra homomorphism
`A[T;T⁻¹] → A[T;T⁻¹][T';T'⁻¹]`: the Laurent comultiplication `LaurentPolynomial.comulRingHom`. -/
private noncomputable def prodSubst :
    LaurentPolynomial A →ₐ[R] LaurentPolynomial (LaurentPolynomial A) :=
  { LaurentPolynomial.comulRingHom A with
    commutes' r := by
      simp [LaurentPolynomial.algebraMap_apply] }

/-- The substitution `T ↦ T · T'` agrees pointwise with `LaurentPolynomial.comulRingHom`. -/
private theorem prodSubst_apply (p : LaurentPolynomial A) :
    prodSubst R A p = LaurentPolynomial.comulRingHom A p :=
  rfl

private theorem map_prodSubst_genericUnit :
    Units.map (prodSubst R A).toMonoidHom (LaurentPolynomial.genericUnit A) =
      LaurentPolynomial.genericUnit (LaurentPolynomial A) *
        Units.map (IsScalarTower.toAlgHom R (LaurentPolynomial A)
          (LaurentPolynomial (LaurentPolynomial A))).toMonoidHom
            (LaurentPolynomial.genericUnit A) :=
  Units.ext <| by simp [prodSubst_apply]

private theorem prodSubst_comp_const :
    (prodSubst R A).comp (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) =
      (IsScalarTower.toAlgHom R (LaurentPolynomial A)
        (LaurentPolynomial (LaurentPolynomial A))).comp
          (IsScalarTower.toAlgHom R A (LaurentPolynomial A)) :=
  AlgHom.ext fun a => by simp [prodSubst_apply]

private theorem prodSubst_comp_toLaurent :
    (prodSubst R A).comp (Polynomial.toLaurentAlg.restrictScalars R) =
      (AddMonoidAlgebra.mapAlgHom ℤ (Polynomial.toLaurentAlg.restrictScalars R)).comp
        ((Polynomial.scaleAlgHom A).restrictScalars R) :=
  AlgHom.ext fun p => by
    ext n : 1
    simp only [AlgHom.comp_apply, prodSubst_apply, AlgHom.restrictScalars_apply,
      Polynomial.toLaurentAlg_apply, ← Polynomial.mapRingHom_toLaurent_scaleAlgHom,
      AddMonoidAlgebra.coeff_mapAlgHom, AddMonoidAlgebra.coeff_mapRingHom]

private theorem mapAlgHom_evalZero_comp_scaleAlgHom :
    (AddMonoidAlgebra.mapAlgHom ℤ ((Polynomial.aeval (0 : A)).restrictScalars R)).comp
        ((Polynomial.scaleAlgHom A).restrictScalars R) =
      (IsScalarTower.toAlgHom R A (LaurentPolynomial A)).comp
        ((Polynomial.aeval (0 : A)).restrictScalars R) := by
  ext a <;> simp

/-- **The cocycle identity for generic conjugation**: conjugating by `l(T)` and then by `l(T')`
is conjugating by `l(T · T')`. -/
private theorem conjugate_conjugate (g : WithConv (H →ₐ[R] A)) :
    conjugate (LaurentPolynomial A) l (conjugate A l g) =
      AlgHom.mapValue (prodSubst R A) (conjugate A l g) := by
  rw [conjugate_apply, constPoint_apply, ← AlgHom.mapValue_apply,
    mapValue_conjugate, genericPoint_eq_pointsHom]
  have hconj (a b x : WithConv (H →ₐ[R]
      LaurentPolynomial (LaurentPolynomial A))) :
      a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by
    simpa only [MulAut.conj_apply, MulAut.mul_apply] using
      congrArg (fun f : MulAut _ => f x)
        ((MulAut.conj : _ →* MulAut _).map_mul a b)
  rw [← hconj, ← map_mul, mapValue_conjugate, map_prodSubst_genericUnit,
    prodSubst_comp_const]

/-- The coefficients of the substitution `T ↦ T · T'` are concentrated on the diagonal. -/
private theorem coeff_coeff_prodSubst (p : LaurentPolynomial A) (m n : ℤ) :
    ((prodSubst R A p).coeff n).coeff m = if m = n then p.coeff n else 0 := by
  rw [prodSubst_apply, LaurentPolynomial.coeff_comulRingHom,
    ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- **The cocycle identity for generic conjugation, on coefficients.** Conjugating
`l(T) · g · l(T)⁻¹` once more by `l(T')` only produces monomials in `T · T'`: the coefficient of
`T'ⁿ Tᵐ` is the coefficient of `Tⁿ` in `l(T) · g · l(T)⁻¹` when `m = n`, and zero otherwise. -/
theorem coeff_coeff_conjugate_conjugate (g : WithConv (H →ₐ[R] A)) (h : H) (m n : ℤ) :
    (((conjugate (LaurentPolynomial A) l (conjugate A l g)).ofConv h).coeff n).coeff m =
      if m = n then ((conjugate A l g).ofConv h).coeff n else 0 := by
  rw [conjugate_conjugate, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    coeff_coeff_prodSubst]

/-- **The limit of a point of the dynamic parabolic lies in the Levi subgroup.** Together with
`limit_of_mem_levi` this exhibits the limit homomorphism as a retraction of the dynamic parabolic
onto its Levi subgroup. -/
theorem limit_mem_levi (g : parabolic A l) : limit A l g ∈ levi A l := by
  have hF : AlgHom.mapValue (Polynomial.toLaurentAlg.restrictScalars R) (extend A l g) =
      conjugate A l (g : WithConv (H →ₐ[R] A)) := by
    rw [AlgHom.mapValue_apply, ← ofPolyPoint_apply, ofPolyPoint_extend]
  -- The generic identity `l(T) · F(X) · l(T)⁻¹ = F(T · X)` over `A[X][T;T⁻¹]`.
  have key : conjugate (Polynomial A) l (extend A l g) =
      AlgHom.mapValue ((Polynomial.scaleAlgHom A).restrictScalars R) (extend A l g) := by
    have hinj : Function.Injective (AddMonoidAlgebra.mapAlgHom ℤ
        (Polynomial.toLaurentAlg.restrictScalars R : Polynomial A →ₐ[R] LaurentPolynomial A)) :=
      AddMonoidAlgebra.map_injective _ Polynomial.toLaurent_injective
    refine AlgHom.mapValue_injective hinj ?_
    have hl : AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ
          (Polynomial.toLaurentAlg.restrictScalars R))
          (conjugate (Polynomial A) l (extend A l g)) =
        conjugate (LaurentPolynomial A) l (conjugate A l (g : WithConv (H →ₐ[R] A))) := by
      rw [mapValue_conjugate_mapAlgHom, hF]
    have hr : AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ
          (Polynomial.toLaurentAlg.restrictScalars R))
          (AlgHom.mapValue ((Polynomial.scaleAlgHom A).restrictScalars R) (extend A l g)) =
        AlgHom.mapValue (prodSubst R A) (conjugate A l (g : WithConv (H →ₐ[R] A))) := by
      rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, ← prodSubst_comp_toLaurent,
        AlgHom.mapValue_comp, MonoidHom.comp_apply, hF]
    rw [hl, hr]
    exact conjugate_conjugate _
  -- Specialize the generic identity at `X = 0`.
  rw [mem_levi_iff, limit_apply]
  simp only [evalZeroPoint_apply, constPoint_apply, ← AlgHom.mapValue_apply]
  rw [← mapValue_conjugate_mapAlgHom, key,
    ← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, mapAlgHom_evalZero_comp_scaleAlgHom,
    AlgHom.mapValue_comp, MonoidHom.comp_apply]

end LeviRetraction

/-! ### The Levi decomposition of the dynamic parabolic -/

/-- Dividing a point of the dynamic parabolic by its limit lands in the unipotent part. -/
theorem mul_limit_inv_mem_unipotent {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) :
    g * (limit A l ⟨g, hg⟩)⁻¹ ∈ unipotent A l := by
  have hz : limit A l ⟨g, hg⟩ ∈ levi A l := limit_mem_levi ⟨g, hg⟩
  have hmem : g * (limit A l ⟨g, hg⟩)⁻¹ ∈ parabolic A l :=
    mul_mem hg (inv_mem (levi_le_parabolic hz))
  refine mem_unipotent_iff.mpr ⟨hmem, ?_⟩
  have hsplit : (⟨g * (limit A l ⟨g, hg⟩)⁻¹, hmem⟩ : parabolic A l) =
      ⟨g, hg⟩ * (⟨limit A l ⟨g, hg⟩, levi_le_parabolic hz⟩ : parabolic A l)⁻¹ := rfl
  rw [hsplit, map_mul, map_inv, limit_of_mem_levi hz, mul_inv_cancel]

/-- The unipotent coordinate when the Levi factor is written on the left. -/
theorem limit_inv_mul_mem_unipotent {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) :
    (limit A l ⟨g, hg⟩)⁻¹ * g ∈ unipotent A l := by
  have h := inv_mem (mul_limit_inv_mem_unipotent (inv_mem hg))
  rw [mul_inv_rev, inv_inv, inv_inv] at h
  rw [← map_inv]
  exact h

/-- **The dynamic Levi decomposition, on points**: every point of the dynamic parabolic is a
point of its unipotent part times a point of its Levi part. -/
theorem exists_mem_unipotent_mem_levi {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) :
    ∃ u ∈ unipotent A l, ∃ z ∈ levi A l, g = u * z :=
  ⟨g * (limit A l ⟨g, hg⟩)⁻¹, mul_limit_inv_mem_unipotent hg, limit A l ⟨g, hg⟩,
    limit_mem_levi ⟨g, hg⟩, (inv_mul_cancel_right g _).symm⟩

/-- The unipotent part and the Levi part generate the dynamic parabolic. -/
theorem unipotent_sup_levi : unipotent A l ⊔ levi A l = parabolic A l := by
  refine le_antisymm (sup_le unipotent_le_parabolic levi_le_parabolic) fun g hg => ?_
  obtain ⟨u, hu, z, hz, rfl⟩ := exists_mem_unipotent_mem_levi hg
  exact mul_mem (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right hz)

/-- The dynamic unipotent subgroup is normalized by the dynamic parabolic: it is the kernel of a
homomorphism defined on the parabolic. -/
theorem conj_mem_unipotent {p u : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l)
    (hu : u ∈ unipotent A l) : p * u * p⁻¹ ∈ unipotent A l := by
  obtain ⟨huP, hu1⟩ := mem_unipotent_iff.mp hu
  have hmem : p * u * p⁻¹ ∈ parabolic A l := mul_mem (mul_mem hp huP) (inv_mem hp)
  refine mem_unipotent_iff.mpr ⟨hmem, ?_⟩
  have hsplit : (⟨p * u * p⁻¹, hmem⟩ : parabolic A l) =
      (⟨p, hp⟩ : parabolic A l) * ⟨u, huP⟩ * (⟨p, hp⟩ : parabolic A l)⁻¹ := rfl
  rw [hsplit, map_mul, map_mul, map_inv, hu1, mul_one, mul_inv_cancel]

/-- The points of the dynamic parabolic `P(l)`, with values in any algebra, normalize those of the
dynamic unipotent subgroup `U(l)`. -/
theorem parabolic_le_normalizer_unipotent :
    parabolic A l ≤ Subgroup.normalizer (unipotent A l : Set (WithConv (H →ₐ[R] A))) :=
  Subgroup.le_normalizer_iff.mpr fun _ hp _ hu ↦ conj_mem_unipotent hp hu

/-- The dynamic unipotent subgroup is a normal subgroup of the dynamic parabolic. -/
instance normal_unipotent_subgroupOf_parabolic :
    ((unipotent A l).subgroupOf (parabolic A l)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer unipotent_le_parabolic).2
    parabolic_le_normalizer_unipotent

/-- Generic conjugation carries a dynamic unipotent point to a dynamic unipotent point
with Laurent-polynomial values. -/
theorem conjugate_mem_unipotent {g : WithConv (H →ₐ[R] A)} (hg : g ∈ unipotent A l) :
    conjugate A l g ∈ unipotent (LaurentPolynomial A) l := by
  rw [conjugate_apply]
  exact conj_mem_unipotent (levi_le_parabolic (genericPoint_mem_levi l))
    (constPoint_mem_unipotent hg)

/-- The Levi decomposition of a point of the dynamic parabolic is unique. -/
theorem eq_of_unipotent_mul_levi_eq {u₁ u₂ z₁ z₂ : WithConv (H →ₐ[R] A)}
    (hu₁ : u₁ ∈ unipotent A l) (hu₂ : u₂ ∈ unipotent A l)
    (hz₁ : z₁ ∈ levi A l) (hz₂ : z₂ ∈ levi A l) (h : u₁ * z₁ = u₂ * z₂) :
    u₁ = u₂ ∧ z₁ = z₂ := by
  have hcross : u₂⁻¹ * u₁ = z₂ * z₁⁻¹ := by
    have h' := congrArg (fun t => u₂⁻¹ * t * z₁⁻¹) h
    simpa [mul_assoc] using h'
  have hbot := eq_one_of_mem_unipotent_of_mem_levi (mul_mem (inv_mem hu₂) hu₁)
    (hcross ▸ mul_mem hz₂ (inv_mem hz₁))
  rw [inv_mul_eq_one] at hbot
  refine ⟨hbot.symm, ?_⟩
  rw [hbot] at h
  exact mul_left_cancel h

end Cocharacter

end TauCeti

namespace BialgHom

open TauCeti TauCeti.Cocharacter

universe u v w

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable {A : Type w} [CommSemiring A] [Algebra R A]

/-- A dynamic Levi point commutes with every value of its cocharacter over the same algebra.
The converse requires testing after extensions of the value algebra. -/
theorem commute_pointsHom_of_mem_levi (l : H →ₐc[R] LaurentPolynomial R)
    {g : WithConv (H →ₐ[R] A)} (hg : g ∈ levi A l) (t : Aˣ) :
    Commute g (pointsHom A l t) := by
  have h := mem_levi_iff.mp hg
  rw [conjugate_apply, mul_inv_eq_iff_eq_mul] at h
  simpa only [commute_iff_eq, AlgHom.mapValue_id, MonoidHom.id_apply] using
    mapValue_mul_pointsHom_of_constPoint_mul_genericPoint h.symm (AlgHom.id R A) t

/-- The dynamic Levi subgroup `Z(l)` normalizes the dynamic unipotent subgroup `U(l)`. -/
theorem range_subtype_levi_le_normalizer_unipotent (l : H →ₐc[R] LaurentPolynomial R) :
    (levi A l).subtype.range ≤
      Subgroup.normalizer (unipotent A l : Set (WithConv (H →ₐ[R] A))) := by
  rw [Subgroup.range_subtype]
  exact levi_le_parabolic.trans parabolic_le_normalizer_unipotent

/-- The values of a cocharacter `λ` are central in the points of its dynamic Levi subgroup
`Z(λ)`. -/
theorem pointsHom_mem_center_levi (l : H →ₐc[R] LaurentPolynomial R) (t : Aˣ) :
    (⟨pointsHom A l t, pointsHom_mem_levi t⟩ : levi A l) ∈ Subgroup.center (levi A l) :=
  Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext (l.commute_pointsHom_of_mem_levi g.property t)

/-- **The normalizer of the dynamic Levi in the dynamic parabolic, on points.** A point `p` of
`P(λ)` conjugates the generic point `λ(T)` into `Z(λ)` exactly when `p` lies in `Z(λ)`. -/
theorem conj_genericPoint_mem_levi_iff (l : H →ₐc[R] LaurentPolynomial R)
    {p : WithConv (H →ₐ[R] A)} (hp : p ∈ parabolic A l) :
    constPoint A p * genericPoint A l * (constPoint A p)⁻¹ ∈ levi (LaurentPolynomial A) l ↔
      p ∈ levi A l := by
  refine ⟨fun h => ?_, fun h => mul_mem (mul_mem (constPoint_mem_levi h)
    (genericPoint_mem_levi l)) (inv_mem (constPoint_mem_levi h))⟩
  obtain ⟨u, hu, z, hz, rfl⟩ := exists_mem_unipotent_mem_levi hp
  -- The Levi factor `z` commutes with `λ(T)`, so `u` alone conjugates `λ(T)` into the Levi.
  have hzT : constPoint A z * genericPoint A l * (constPoint A z)⁻¹ = genericPoint A l := by
    have hz' := mem_levi_iff.mp hz
    rw [conjugate_apply, mul_inv_eq_iff_eq_mul] at hz'
    rw [mul_inv_eq_iff_eq_mul, hz']
  have hu' : constPoint A u * genericPoint A l * (constPoint A u)⁻¹ ∈
      levi (LaurentPolynomial A) l := by
    have hsplit : constPoint A (u * z) * genericPoint A l * (constPoint A (u * z))⁻¹ =
        constPoint A u * (constPoint A z * genericPoint A l * (constPoint A z)⁻¹) *
          (constPoint A u)⁻¹ := by
      simp only [map_mul, mul_inv_rev, mul_assoc]
    rwa [hsplit, hzT] at h
  -- The commutator of `u` with `λ(T)` lies in both the unipotent and the Levi subgroup.
  have hc : constPoint A u * conjugate A l u⁻¹ =
      constPoint A u * genericPoint A l * (constPoint A u)⁻¹ * (genericPoint A l)⁻¹ := by
    rw [conjugate_apply, map_inv]
    group
  have hw := eq_one_of_mem_unipotent_of_mem_levi
    (mul_mem (constPoint_mem_unipotent hu) (conjugate_mem_unipotent (inv_mem hu)))
    (by
      rw [hc]
      exact mul_mem hu' (inv_mem (genericPoint_mem_levi l)))
  rw [mul_eq_one_iff_eq_inv, ← map_inv, inv_inv] at hw
  rwa [eq_one_of_mem_unipotent_of_mem_levi hu (mem_levi_iff.mpr hw.symm), one_mul]

end BialgHom
