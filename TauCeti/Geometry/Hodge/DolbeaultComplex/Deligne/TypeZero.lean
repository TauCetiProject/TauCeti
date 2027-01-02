/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Cohomology.Ring
public import TauCeti.Geometry.Hodge.DolbeaultComplex.TypeZero
import TauCeti.Algebra.DirectSum.Internal

/-!
# Deligne cohomology of a complex concentrated in type `(0, 0)`

Let `A` be a real Dolbeault complex all of whose vectors have type `(0, 0)`, such as the
differential forms on a finite set of points. Its Deligne complex `D(A, p)` has a single nonzero
term: the real twist `A_ℝ(p)` in degree `0` if `p ≤ 0`, and the real twist `A_ℝ(p - 1)` in degree
`1` if `0 < p`. So the Deligne cohomology of `A` is

* `H⁰(A, p) = A_ℝ(p)` for `p ≤ 0`,
* `H¹(A, p) = A / A_ℝ(p)` for `0 < p`, the class of `z` being represented in `D¹(A, p)` by its
  projection `(z + (-1) ^ (p - 1) conj z) / 2` to `A_ℝ(p - 1)`,

and zero in all other twists and degrees. This is the long exact sequence of the Deligne cone
`fib(A_ℝ(p) ⊕ FᵖA → A)`, since `FᵖA` is `A` for `p ≤ 0` and zero for `0 < p`: for `0 < p` the
vector `(0, 0, z)` is a cocycle of the cone, its projection to `D¹(A, p)` is the above
representative, and it is the coboundary of `(-z, 0, 0)` if `z ∈ A_ℝ(p)`.

The product of a class of degree `0` and a class of degree `0` or `1` is given by the product of
`A`, and the product of two classes of degree `1` is zero.

The hypothesis that `A` is concentrated in type `(0, 0)` is stated as `∀ i, i ≠ 0 → 𝒜 i = ⊥`.

## Main definitions

* `TauCeti.Hodge.DolbeaultComplex.twistEquivDeligneCohomologyZeroOfConcentrated`: the isomorphism
  `A_ℝ(p) ≃ H⁰(A, p)` for `p ≤ 0`.
* `TauCeti.Hodge.DolbeaultComplex.quotientTwistEquivDeligneCohomologyOneOfConcentrated`: the
  isomorphism `A / A_ℝ(p) ≃ H¹(A, p)` for `0 < p`.

## Main results

* `TauCeti.Hodge.DolbeaultComplex.isZero_deligneCohomology_of_concentrated`: the Deligne cohomology
  vanishes in all other twists and degrees.
* `TauCeti.Hodge.DolbeaultComplex.finrank_deligneCohomology_of_concentrated`: each of the nonzero
  groups has the dimension of `A` over `ℂ`.
* `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_zero_zero_of_concentrated`,
  `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_zero_one_of_concentrated` and
  `TauCeti.Hodge.DolbeaultAlgebra.deligneCohomologyMul_one_one_eq_zero_of_concentrated`: the
  products.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), Definitions 5.7–5.14 and Proposition 5.12.
-/

public section

open CategoryTheory TauCeti.DirectSum

namespace TauCeti.Hodge

universe u

namespace DolbeaultComplex

section Complex

variable {A : Type u} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  [DirectSum.Decomposition 𝒜] {X : DolbeaultComplex 𝒜} (h : ∀ i, i ≠ 0 → 𝒜 i = ⊥)
include h

/-! ### The Deligne complex -/

/-- If `A` is concentrated in type `(0, 0)` and `p ≤ 0`, the term `D⁰(A, p)` is the real twist
`A_ℝ(p)`. -/
theorem delignePiece_zero_of_concentrated {p : ℤ} (hp : p ≤ 0) :
    X.delignePiece p 0 = X.conj.twist p := by
  ext x
  rw [mem_delignePiece_of_le (by omega), iSup_eq_top_of_concentrated h (by simpa using hp)]
  exact and_iff_right Submodule.mem_top

/-- If `A` is concentrated in type `(0, 0)` and `0 < p`, the term `D¹(A, p)` is the real twist
`A_ℝ(p - 1)`. -/
theorem delignePiece_one_of_concentrated {p : ℤ} (hp : 0 < p) :
    X.delignePiece p 1 = X.conj.twist (p - 1) := by
  ext x
  rw [mem_delignePiece_of_lt (by omega), iSup_eq_top_of_concentrated h (by simpa using hp)]
  exact and_iff_right Submodule.mem_top

omit [DirectSum.Decomposition 𝒜] in
/-- If `A` is concentrated in type `(0, 0)`, the terms of `D(A, p)` other than `D⁰(A, p)` for
`p ≤ 0` and `D¹(A, p)` for `0 < p` vanish. -/
theorem delignePiece_eq_bot_of_concentrated {p n : ℤ} (h₀ : n = 0 → 0 < p) (h₁ : n = 1 → p ≤ 0) :
    X.delignePiece p n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  rcases lt_or_ge n (2 * p) with hn | hn
  · rw [mem_delignePiece_of_lt hn, iSup_eq_bot_of_concentrated h fun hi ↦ by
      simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero] at hi; omega] at hx
    exact (Submodule.mem_bot ℂ).1 hx.1
  · rw [mem_delignePiece_of_le hn, iSup_eq_bot_of_concentrated h fun hi ↦ by
      simp only [Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero] at hi; omega] at hx
    exact (Submodule.mem_bot ℂ).1 hx.1

variable (X) in
/-- The Deligne differentials of a complex concentrated in type `(0, 0)` vanish. -/
theorem deligneDiff_eq_zero_of_concentrated (p n : ℤ) : X.deligneDiff p n = 0 := by
  ext x
  rcases lt_trichotomy (n + 1) (2 * p) with hn | hn | hn
  · simp [deligneDiff_of_lt hn, X.d_eq_zero_of_concentrated h]
  · simp [deligneDiff_of_eq hn, X.del_eq_zero_of_concentrated h]
  · simp [deligneDiff_of_le (Int.lt_add_one_iff.1 hn), X.d_eq_zero_of_concentrated h]

/-- If `A` is concentrated in type `(0, 0)` and `p ≤ 0`, the cocycles of degree `0` are the vectors
of the real twist `A_ℝ(p)`. -/
theorem deligneCocycles_zero_of_concentrated {p : ℤ} (hp : p ≤ 0) :
    X.deligneCocycles p 0 = X.conj.twist p := by
  ext x
  simp [← delignePiece_zero_of_concentrated h hp, X.deligneDiff_eq_zero_of_concentrated h]

/-- If `A` is concentrated in type `(0, 0)` and `0 < p`, the cocycles of degree `1` are the vectors
of the real twist `A_ℝ(p - 1)`. -/
theorem deligneCocycles_one_of_concentrated {p : ℤ} (hp : 0 < p) :
    X.deligneCocycles p 1 = X.conj.twist (p - 1) := by
  ext x
  simp [← delignePiece_one_of_concentrated h hp, X.deligneDiff_eq_zero_of_concentrated h]

/-- If `A` is concentrated in type `(0, 0)` and `0 < p`, the projection of the Deligne cone onto the
Deligne complex sends the cocycle `(0, 0, z)` of degree `1` to the projection of `z` to
`A_ℝ(p - 1)`. -/
theorem coneToDeligneMap_one_of_concentrated {p : ℤ} (hp : 0 < p) (z : A) :
    X.coneToDeligneMap p 1 (0, 0, z) = X.conj.twistProj (p - 1) z := by
  have hz : z ∈ 𝒜 0 := mem_of_forall_ne_eq_bot h z
  rw [coneToDeligneMap_of_lt (by omega),
    supportedProj_of_mem (S := {i : ℤ × ℤ | i.1 < p ∧ i.2 < p}) hz ⟨hp, hp⟩]

/-! ### The cohomology -/

/-- Cocycles of a complex concentrated in type `(0, 0)` with the same Deligne class are equal. -/
theorem deligneCohomologyClass_injective_of_concentrated (p n : ℤ) :
    Function.Injective (X.deligneCohomologyClass p n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, -, hy⟩ := (deligneCohomologyClass_eq_zero_iff (sub_add_cancel n 1) x).1 hx
  exact Subtype.ext (by rw [← hy, X.deligneDiff_eq_zero_of_concentrated h]; rfl)

variable (X) in
/-- The Deligne cohomology of a complex concentrated in type `(0, 0)` vanishes, except in degree `0`
for twists `p ≤ 0` and in degree `1` for twists `0 < p`. -/
theorem isZero_deligneCohomology_of_concentrated {p n : ℤ} (h₀ : n = 0 → 0 < p)
    (h₁ : n = 1 → p ≤ 0) : Limits.IsZero (X.deligneCohomology p n) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have : Subsingleton (X.deligneCocycles p n) := Submodule.subsingleton_iff_eq_bot.2
    (eq_bot_mono (X.deligneCocycles_le_delignePiece p n)
      (delignePiece_eq_bot_of_concentrated h h₀ h₁))
  exact (deligneCohomologyClass_surjective p n).subsingleton

variable (X) in
/-- **Deligne cohomology in degree `0`.** If `A` is concentrated in type `(0, 0)` and `p ≤ 0`, then
`H⁰(A, p)` is the real twist `A_ℝ(p)`. -/
noncomputable def twistEquivDeligneCohomologyZeroOfConcentrated {p : ℤ} (hp : p ≤ 0) :
    X.conj.twist p ≃ₗ[ℝ] X.deligneCohomology p 0 :=
  (LinearEquiv.ofEq _ _ (deligneCocycles_zero_of_concentrated h hp).symm).trans
    (LinearEquiv.ofBijective _
      ⟨deligneCohomologyClass_injective_of_concentrated h p 0,
        deligneCohomologyClass_surjective p 0⟩)

/-- The isomorphism `A_ℝ(p) ≃ H⁰(A, p)` sends a vector to its class. -/
theorem twistEquivDeligneCohomologyZeroOfConcentrated_apply {p : ℤ} (hp : p ≤ 0)
    (x : X.conj.twist p) :
    X.twistEquivDeligneCohomologyZeroOfConcentrated h hp x = X.deligneCohomologyClass p 0
      ⟨x, (deligneCocycles_zero_of_concentrated h hp).ge x.property⟩ :=
  (rfl)

variable (X) in
/-- **Deligne cohomology in degree `1`.** If `A` is concentrated in type `(0, 0)` and `0 < p`, then
`H¹(A, p)` is the quotient of `A` by the real twist `A_ℝ(p)`. -/
noncomputable def quotientTwistEquivDeligneCohomologyOneOfConcentrated {p : ℤ} (hp : 0 < p) :
    (A ⧸ X.conj.twist p) ≃ₗ[ℝ] X.deligneCohomology p 1 :=
  (X.conj.quotientTwistEquiv p).trans <|
    (LinearEquiv.ofEq _ _ (deligneCocycles_one_of_concentrated h hp).symm).trans
      (LinearEquiv.ofBijective _
        ⟨deligneCohomologyClass_injective_of_concentrated h p 1,
          deligneCohomologyClass_surjective p 1⟩)

/-- The isomorphism `A / A_ℝ(p) ≃ H¹(A, p)` sends the class of `z` to the class of the projection of
`z` to `A_ℝ(p - 1)`. -/
theorem quotientTwistEquivDeligneCohomologyOneOfConcentrated_mk {p : ℤ} (hp : 0 < p) (z : A) :
    X.quotientTwistEquivDeligneCohomologyOneOfConcentrated h hp (Submodule.Quotient.mk z) =
      X.deligneCohomologyClass p 1 ⟨X.conj.twistProj (p - 1) z,
        (deligneCocycles_one_of_concentrated h hp).ge (X.conj.twistProj_mem _ z)⟩ :=
  congrArg (X.deligneCohomologyClass p 1)
    (Subtype.ext (X.conj.coe_quotientTwistEquiv_mk p z))

/-- The class in `H¹(A, p)` of a vector `x` of `A_ℝ(p - 1)` corresponds to the class of `x` in
`A / A_ℝ(p)`. -/
theorem quotientTwistEquivDeligneCohomologyOneOfConcentrated_mk_of_mem {p : ℤ} (hp : 0 < p) {x : A}
    (hx : x ∈ X.conj.twist (p - 1)) :
    X.quotientTwistEquivDeligneCohomologyOneOfConcentrated h hp (Submodule.Quotient.mk x) =
      X.deligneCohomologyClass p 1 ⟨x, (deligneCocycles_one_of_concentrated h hp).ge hx⟩ := by
  rw [quotientTwistEquivDeligneCohomologyOneOfConcentrated_mk]
  exact congrArg _ (Subtype.ext (X.conj.twistProj_of_mem hx))

variable (X) in
/-- The dimension over `ℝ` of the Deligne cohomology `Hⁿ(A, p)` of a complex concentrated in type
`(0, 0)`: it is the dimension of `A` over `ℂ` in degree `0` for `p ≤ 0` and in degree `1` for
`0 < p`, and `0` otherwise. -/
theorem finrank_deligneCohomology_of_concentrated (p n : ℤ) :
    Module.finrank ℝ (X.deligneCohomology p n) =
      if n = 0 ∧ p ≤ 0 ∨ n = 1 ∧ 0 < p then Module.finrank ℂ A else 0 := by
  split_ifs with hpn
  · rcases hpn with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · rw [← (X.twistEquivDeligneCohomologyZeroOfConcentrated h hp).finrank_eq,
        Conjugation.finrank_twist]
    · rw [← (X.quotientTwistEquivDeligneCohomologyOneOfConcentrated h hp).finrank_eq,
        (X.conj.quotientTwistEquiv p).finrank_eq, Conjugation.finrank_twist]
  · have := ModuleCat.isZero_iff_subsingleton.1
      (X.isZero_deligneCohomology_of_concentrated h (p := p) (n := n) (by omega) (by omega))
    exact Module.finrank_zero_of_subsingleton

section Hom

variable {B : Type u} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  [DirectSum.Decomposition ℬ] {Y : DolbeaultComplex ℬ} (h' : ∀ i, i ≠ 0 → ℬ i = ⊥)
include h'

-- `simp` proves the hypothesis `h'` of the two lemmas below only with `+contextual`, from `h'`
-- itself or, for a point, from `InternalGrading.concentrated_piece_of_ne`.

/-- The isomorphism `A_ℝ(p) ≃ H⁰(A, p)` is natural. -/
@[simp]
theorem homologyMap_deligneMap_twistEquivDeligneCohomologyZeroOfConcentrated (f : Hom X Y) {p : ℤ}
    (hp : p ≤ 0) (x : X.conj.twist p) :
    HomologicalComplex.homologyMap (deligneMap f p) 0
        (X.twistEquivDeligneCohomologyZeroOfConcentrated h hp x) =
      Y.twistEquivDeligneCohomologyZeroOfConcentrated h' hp
        ⟨f x, X.conj.map_mem_twist Y.conj (fun y ↦ (f.map_conj y).symm) x.property⟩ := by
  simp only [twistEquivDeligneCohomologyZeroOfConcentrated_apply,
    homologyMap_deligneMap_deligneCohomologyClass]

/-- The isomorphism `A / A_ℝ(p) ≃ H¹(A, p)` is natural. -/
@[simp]
theorem homologyMap_deligneMap_quotientTwistEquivDeligneCohomologyOneOfConcentrated_mk
    (f : Hom X Y) {p : ℤ} (hp : 0 < p) (z : A) :
    HomologicalComplex.homologyMap (deligneMap f p) 1
        (X.quotientTwistEquivDeligneCohomologyOneOfConcentrated h hp (Submodule.Quotient.mk z)) =
      Y.quotientTwistEquivDeligneCohomologyOneOfConcentrated h' hp
        (Submodule.Quotient.mk (f z)) := by
  simp only [quotientTwistEquivDeligneCohomologyOneOfConcentrated_mk,
    homologyMap_deligneMap_deligneCohomologyClass,
    X.conj.map_twistProj Y.conj fun y ↦ (f.map_conj y).symm]

end Hom

end Complex

end DolbeaultComplex

/-! ### Products -/

namespace DolbeaultAlgebra

open DolbeaultComplex

variable {A : Type u} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {𝒜 : ℤ × ℤ → Submodule ℂ A} [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
  {X : DolbeaultAlgebra 𝒜} (h : ∀ i, i ≠ 0 → 𝒜 i = ⊥)
include h

/-- The product of two classes of degree `0` is the product of the vectors representing them. -/
-- `simp↓`: the lemma has to apply before `simp` evaluates the sum `0 + 0` in the types.
@[simp↓]
theorem deligneCohomologyMul_zero_zero_of_concentrated {p q : ℤ} (hp : p ≤ 0) (hq : q ≤ 0)
    (x : X.conj.twist p) (y : X.conj.twist q) :
    X.deligneCohomologyMul p q 0 0 (X.twistEquivDeligneCohomologyZeroOfConcentrated h hp x)
        (X.twistEquivDeligneCohomologyZeroOfConcentrated h hq y) =
      X.twistEquivDeligneCohomologyZeroOfConcentrated h (add_nonpos hp hq)
        ⟨x * y, X.mul_mem_twist x.property y.property⟩ := by
  simp only [twistEquivDeligneCohomologyZeroOfConcentrated_apply,
    deligneCohomologyMul_deligneCohomologyClass]
  refine congrArg (X.deligneCohomologyClass (p + q) 0) (Subtype.ext ?_)
  exact deligneMul_of_le_of_le (by omega) (by omega)
    ((delignePiece_zero_of_concentrated h hp).ge x.property)
    ((delignePiece_zero_of_concentrated h hq).ge y.property)

/-- The product of the class of degree `0` of `x ∈ A_ℝ(p)` and the class of degree `1` of `z ∈ A` is
the class of degree `1` of `x z`. -/
-- `simp↓`: the lemma has to apply before `simp` evaluates the sum `0 + 1` in the types.
@[simp↓]
theorem deligneCohomologyMul_zero_one_of_concentrated {p q : ℤ} (hp : p ≤ 0) (hq : 0 < q)
    (hpq : 0 < p + q) (x : X.conj.twist p) (z : A) :
    X.deligneCohomologyMul p q 0 1 (X.twistEquivDeligneCohomologyZeroOfConcentrated h hp x)
        (X.quotientTwistEquivDeligneCohomologyOneOfConcentrated h hq (Submodule.Quotient.mk z)) =
      X.quotientTwistEquivDeligneCohomologyOneOfConcentrated h hpq
        (Submodule.Quotient.mk (x * z)) := by
  simp only [twistEquivDeligneCohomologyZeroOfConcentrated_apply,
    quotientTwistEquivDeligneCohomologyOneOfConcentrated_mk,
    deligneCohomologyMul_deligneCohomologyClass]
  refine congrArg (X.deligneCohomologyClass (p + q) 1) (Subtype.ext ?_)
  have hz := (delignePiece_one_of_concentrated h hq).ge (X.conj.twistProj_mem (q - 1) z)
  have hxz : (x : A) * X.conj.twistProj (q - 1) z ∈ 𝒜 0 :=
    mem_of_forall_ne_eq_bot h _
  refine (deligneMul_of_le_of_lt_of_lt (by omega) (by omega) (by omega)
    ((delignePiece_zero_of_concentrated h hp).ge x.property) hz).trans ?_
  rw [Int.negOnePow_zero, one_smul,
    supportedProj_of_mem (S := {i : ℤ × ℤ | i.1 < p + q ∧ i.2 < p + q}) hxz ⟨hpq, hpq⟩]
  have hmul := X.twistProj_mul_of_mem_twist_left x.property (q - 1) z
  rw [← add_sub_assoc] at hmul
  exact hmul.symm

/-- The product of two classes of degree `1` is zero. -/
theorem deligneCohomologyMul_one_one_eq_zero_of_concentrated (p q : ℤ) (a : X.deligneCohomology p 1)
    (b : X.deligneCohomology q 1) : X.deligneCohomologyMul p q 1 1 a b = 0 :=
  have := ModuleCat.isZero_iff_subsingleton.1
    (X.isZero_deligneCohomology_of_concentrated h (p := p + q) (n := 1 + 1) (by simp) (by simp))
  Subsingleton.elim _ _

end DolbeaultAlgebra

end TauCeti.Hodge
