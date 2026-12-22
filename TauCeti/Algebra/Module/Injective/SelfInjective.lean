/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Hom
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Self-injective algebras

A ring is **self-injective** when its regular left module is injective, `Module.Injective A A`.
This file proves the criterion producing the examples which come from a Frobenius structure: an
algebra over a field carrying an associative perfect bilinear form is self-injective.

The form is a `k`-bilinear `B : A →ₗ[k] A →ₗ[k] k` which is *associative*,
`B (x * y) z = B x (y * z)`, and *perfect* in the sense of `LinearMap.IsPerfPair`. Associativity
already forces `B x y = B 1 (x * y)`, so the form is multiplication followed by the linear
functional `B 1`, the Frobenius trace; perfectness is nondegeneracy in the strong form which also
makes every functional on `A` of the shape `B · a`.

Two general facts about retracts and idempotent corners are proved along the way. A retract of a
Baer module is Baer (`Module.Baer.of_leftInverse`). Consequently the left ideal cut out by an
idempotent is Baer over a self-injective ring (`Module.Baer.of_isIdempotentElem`): over a
self-injective ring the principal projective modules are injective. More generally, every finitely
generated projective module over a self-injective ring is injective
(`Module.Injective.of_finite_projective`). The Baer facts are stated for
`Module.Baer` because `Module.Baer.of_isIdempotentElem` is a statement about ideals and the
conversion `Module.Baer.of_injective` from injective modules costs a smallness hypothesis on the
ring.

Over a self-injective commutative ring, every finitely generated ideal is its double
annihilator, by the Ikeda--Nakayama criterion
`TauCeti.exists_eq_sum_mul_of_forall_mul_eq_zero`.

## Main results

* `Function.Bijective.moduleBaer_self` and `Function.Bijective.moduleInjective_self`: an algebra
  over a field carrying an associative bilinear form whose flip is bijective is self-injective.
* `TauCeti.moduleInjective_self_of_isSemisimpleRing`: a semisimple ring is self-injective.
* `Module.Baer.of_leftInverse`: a retract of a Baer module is Baer.
* `Module.Baer.of_isIdempotentElem`: over a self-injective ring, a left ideal consisting of the
  elements fixed by right multiplication by an idempotent is Baer.
* `Module.Injective.of_finite_projective`: every finitely generated projective module over a
  self-injective ring is injective.
* `TauCeti.dvd_iff_forall_mul_eq_zero_imp_mul_eq_zero`: in a left self-injective ring, `d ∣ x` if
  and only if every left annihilator of `d` also annihilates `x`.
* `Ideal.annihilator_annihilator_of_fg`: a finitely generated ideal of a self-injective
  commutative ring equals its double annihilator.

## References

See Curtis--Reiner, *Methods of representation theory* I, Section 9, and Lam, *Lectures on modules
and rings*, Sections 3 and 16, for Frobenius algebras and self-injectivity, and Section 15
for the double-annihilator argument in quasi-Frobenius theory.
-/

public section

namespace TauCeti

universe u v w

/-! ### Retracts and idempotent corners of a Baer module -/

section Retract

variable {R : Type u} [Ring R] {Q : Type v} [AddCommGroup Q] [Module R Q]
  {M : Type w} [AddCommGroup M] [Module R M]

/-- **Baer modules are closed under retracts.** If `M` admits a split inclusion into a Baer module
`Q`, then `M` is Baer. In particular, this criterion applies to projective summands of a
self-injective regular module. -/
theorem _root_.Module.Baer.of_leftInverse (hQ : Module.Baer R Q) (s : M →ₗ[R] Q) (r : Q →ₗ[R] M)
    (hrs : ∀ m, r (s m) = m) : Module.Baer R M := fun I g => by
  obtain ⟨g', hg'⟩ := hQ I (s ∘ₗ g)
  exact ⟨r ∘ₗ g', fun x hx => by rw [LinearMap.comp_apply, hg' x hx, LinearMap.comp_apply, hrs]⟩

end Retract

section Idempotent

variable {A : Type u} [Ring A]

/-- **Over a self-injective ring the principal projective modules are injective**, in Baer's form:
if the regular module is Baer then so is a left ideal `p` consisting of the elements fixed by right
multiplication by an idempotent `e`, such a `p` being a retract of the regular module by right
multiplication by `e`. For `p = Ideal.span {e}` the hypothesis `hp` is
`TauCeti.mem_span_singleton_iff_mul_eq_self`. -/
theorem _root_.Module.Baer.of_isIdempotentElem (hA : Module.Baer A A) {e : A}
    (he : IsIdempotentElem e) {p : Ideal A} (hp : ∀ x : A, x ∈ p ↔ x * e = x) :
    Module.Baer A p :=
  hA.of_leftInverse p.subtype
    { toFun := fun x => ⟨x * e, (hp _).2 (by rw [mul_assoc, he.eq])⟩
      map_add' := fun x y => Subtype.ext (add_mul x y e)
      map_smul' := fun a x => Subtype.ext (by simp [mul_assoc]) }
    fun m => Subtype.ext ((hp m).1 m.property)

end Idempotent

/-! ### Semisimple rings -/

section Semisimple

/-- **A semisimple ring is self-injective**, for instance a field: every module over it is
injective. -/
instance moduleInjective_self_of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R] :
    Module.Injective R R :=
  Module.injective_of_isSemisimpleRing R R

end Semisimple

/-! ### Finite projective modules over a self-injective ring -/

section FiniteProjective

variable {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]

/-- A finitely generated projective module over a self-injective ring is injective. -/
theorem _root_.Module.Injective.of_finite_projective (hR : Module.Injective R R)
    [Module.Finite R P] [Module.Projective R P] : Module.Injective R P := by
  obtain ⟨n, f, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  let _ : Module.Injective R R := hR
  let _ : Module.Injective R (Fin n → R) := Module.Injective.pi R fun _ : Fin n ↦ R
  exact Module.Baer.injective <|
    (Module.Baer.of_injective (inferInstance : Module.Injective R (Fin n → R))).of_leftInverse
      s f fun x ↦ LinearMap.congr_fun hs x

end FiniteProjective

/-! ### Annihilators over a self-injective ring -/

section Annihilator

variable {R : Type u} [Ring R] {ι : Type w} [Fintype ι] {a : ι → R} {x : R}

/-- **The Ikeda--Nakayama annihilator criterion**, for a left self-injective ring: if every `r`
with `r * a i = 0` for all `i` also satisfies `r * x = 0`, then `x` lies in the right ideal
generated by the `a i`. -/
theorem exists_eq_sum_mul_of_forall_mul_eq_zero [Module.Injective R R]
    (h : ∀ r : R, (∀ i, r * a i = 0) → r * x = 0) :
    ∃ c : ι → R, x = ∑ i, a i * c i := by
  classical
  obtain ⟨f, rfl⟩ :=
    (exists_linearMap_apply_eq_iff_forall_smul_eq_zero (S := R) (a := a) (x := x)).2
      fun r hr => h r fun i => congr_fun hr i
  refine ⟨fun i => f (Pi.single i 1), ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using
    map_smul f (a i) (Pi.single i 1)

/-- **The Ikeda--Nakayama annihilator criterion**, for a right self-injective ring: if every `r`
with `a i * r = 0` for all `i` also satisfies `x * r = 0`, then `x` lies in the left ideal
generated by the `a i`. -/
theorem exists_eq_sum_mul_of_forall_mul_eq_zero' [Module.Injective Rᵐᵒᵖ R]
    (h : ∀ r : R, (∀ i, a i * r = 0) → x * r = 0) :
    ∃ c : ι → R, x = ∑ i, c i * a i := by
  classical
  obtain ⟨f, rfl⟩ :=
    (exists_linearMap_apply_eq_iff_forall_smul_eq_zero (S := Rᵐᵒᵖ) (a := a) (x := x)).2
    fun s hs => by
      simpa [MulOpposite.smul_eq_mul_unop] using
        h s.unop (by simpa [MulOpposite.smul_eq_mul_unop] using fun i => congr_fun hs i)
  refine ⟨fun i => f (Pi.single i 1), ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsingle : Pi.single i (a i) =
      MulOpposite.op (a i) • (Pi.single i 1 : ι → R) := by
    rw [← Pi.single_smul, MulOpposite.smul_eq_mul_unop, one_mul,
      MulOpposite.unop_op]
  rw [hsingle, map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

end Annihilator

/-- **Divisibility from annihilators in a left self-injective ring.** In a ring `R` that is
injective as a left module over itself, `d ∣ x` if and only if every left annihilator of `d` also
annihilates `x`. -/
theorem dvd_iff_forall_mul_eq_zero_imp_mul_eq_zero {R : Type*} [Ring R] [Module.Injective R R]
    {d x : R} : d ∣ x ↔ ∀ r : R, r * d = 0 → r * x = 0 := by
  refine ⟨by rintro ⟨c, rfl⟩ r hr; rw [← mul_assoc, hr, zero_mul], fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_sum_mul_of_forall_mul_eq_zero (a := fun _ : Unit ↦ d)
    fun r hr ↦ h r (hr ())
  exact ⟨c (), by simpa only [Fintype.sum_unique] using hc⟩

/-- A finitely generated ideal in a self-injective commutative ring is its double
annihilator. -/
@[simp]
theorem _root_.Ideal.annihilator_annihilator_of_fg {R : Type*} [CommRing R] [Module.Injective R R]
    (I : Ideal R) (hI : I.FG) : I.annihilator.annihilator = I := by
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc⟩ := TauCeti.exists_eq_sum_mul_of_forall_mul_eq_zero (a := a) (x := x)
      fun r hr ↦ by
        rw [mul_comm, ← smul_eq_mul]
        exact Submodule.mem_annihilator.mp hx r (by
          rw [← ha, Submodule.mem_annihilator_span]
          rintro ⟨_, i, rfl⟩
          simpa only [smul_eq_mul] using hr i)
    rw [← ha]
    exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, by simpa only [mul_comm] using hc.symm⟩
  · rw [Submodule.le_annihilator_iff, Ideal.smul_eq_mul]
    exact Submodule.mul_annihilator I

/-! ### Self-injectivity from an associative perfect form -/

section Frobenius

variable {k : Type w} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {B : A →ₗ[k] A →ₗ[k] k}

/-- **An algebra over a field carrying an associative bilinear form whose flip is bijective is
self-injective**, in Baer's form: every linear map from a left ideal to the regular module extends
to the algebra. -/
theorem _root_.Function.Bijective.moduleBaer_self (hB : Function.Bijective B.flip)
    (hassoc : ∀ x y z : A, B (x * y) z = B x (y * z)) : Module.Baer A A := by
  -- The form is multiplication followed by the trace `B 1`.
  have hone : ∀ x y : A, B x y = B 1 (x * y) := fun x y => by rw [← hassoc, one_mul]
  intro I f
  -- The trace turns `f` into a `k`-linear functional on `I`, which extends to all of `A`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A →ₗ[k] k, ∀ (x : A) (hx : x ∈ I), ψ x = B 1 (f ⟨x, hx⟩) := by
    let e : I.restrictScalars k →ₗ[k] I :=
      { toFun := fun x => ⟨x, x.property⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
      ((B 1).comp ((f.restrictScalars k).comp e))
    exact ⟨ψ, fun x hx => congr($hψ ⟨x, hx⟩)⟩
  -- Bijectivity of the flip writes that functional as the pairing against a fixed element `a`.
  obtain ⟨a, ha⟩ := hB.surjective ψ
  have hax : ∀ x : A, B x a = ψ x := fun x => congr($ha x)
  refine ⟨LinearMap.mulRight A a, fun x hx => ?_⟩
  rw [LinearMap.mulRight_apply]
  -- The two candidates pair identically against every element, since `f` is `A`-linear.
  refine hB.injective (LinearMap.ext fun y => ?_)
  have hyx : y * x ∈ I := I.mul_mem_left y hx
  have hf : f ⟨y * x, hyx⟩ = y * f ⟨x, hx⟩ := by
    calc
      f ⟨y * x, hyx⟩ = f (y • (⟨x, hx⟩ : I)) := by
        exact congrArg f (Subtype.ext (smul_eq_mul y x).symm)
      _ = y • f ⟨x, hx⟩ := map_smul f y ⟨x, hx⟩
      _ = y * f ⟨x, hx⟩ := smul_eq_mul y _
  simp only [LinearMap.flip_apply]
  rw [← hassoc, hax, hψ _ hyx, hf, ← hone]

/-- **An algebra over a field carrying an associative bilinear form whose flip is bijective is
self-injective**: its regular left module is an injective module. -/
theorem _root_.Function.Bijective.moduleInjective_self (hB : Function.Bijective B.flip)
    (hassoc : ∀ x y z : A, B (x * y) z = B x (y * z)) : Module.Injective A A :=
  Module.Baer.injective (hB.moduleBaer_self hassoc)

end Frobenius

end TauCeti
