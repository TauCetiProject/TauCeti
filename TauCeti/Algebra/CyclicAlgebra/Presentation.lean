/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Data.Fin.Basic
import TauCeti.LinearAlgebra.End.Adjoin
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.NumberTheory.HeckeStacks.ADLV.LeadingIndex

/-!
# Presentations of cyclic algebras and of their standard orders

Let `B` be a commutative `R`-algebra, `σ` an endomorphism of `B` over `R`, `π ∈ R` and `n : ℕ`. A
presentation `TauCeti.CyclicAlgebraPresentation σ π n D` of an `R`-algebra `D` consists of a map
`B → D` and an element `Π ∈ D` with

`Π b = σ(b) Π`, `Π ^ n = π`, and `D = B ⊕ B Π ⊕ ⋯ ⊕ B Π ^ (n - 1)`,

the last sum being a free left `B`-module on the powers of `Π`. The element `π` need not be a unit.
If `B / R` is a cyclic field extension of degree `n` with generator `σ` and `π ≠ 0`, then `D` is the
cyclic algebra `(B / R, σ, π)`. If `R` is the ring of integers of a nonarchimedean local field, `B`
that of its unramified extension of degree `n`, `σ` the Frobenius and `π` a uniformizer, then `D` is
the maximal order of the division algebra of invariant `1 / n`.

## Main definitions

* `TauCeti.CyclicAlgebraPresentation σ π n D`: the presentation.
* `TauCeti.CyclicAlgebraPresentation.coord`: the coordinates `D ≃ₗ[R] (Fin n → B)` in the left
  basis `1, Π, …, Π ^ (n - 1)`.
* `TauCeti.CyclicAlgebraPresentation.lift`: the algebra map out of `D` given by an algebra map `f`
  on `B` and an element `u` with `u f(b) = f(σ b) u` and `u ^ n = π`.
* `TauCeti.CyclicAlgebraPresentation.algEquiv`: the isomorphism between two algebras with
  presentations for the same `σ`, `π` and `n`.
* `TauCeti.CyclicAlgebraPresentation.baseChange`: the presentation of `S ⊗[R] D` for a commutative
  `R`-algebra `S`.
* `TauCeti.cyclicAlgebra σ π n hσ`: for `σ ^ n = 1`, an algebra with such a presentation
  (`TauCeti.cyclicAlgebraPresentation`), realized by endomorphisms of `B ^ n`
  (`TauCeti.mem_cyclicAlgebra_iff`).

## Main results

* `TauCeti.CyclicAlgebraPresentation.coord_ι_mul`,
  `TauCeti.CyclicAlgebraPresentation.coord_gen_mul`: left multiplication by `B` and by `Π` in
  coordinates.
* `TauCeti.CyclicAlgebraPresentation.adjoin_eq_top`: `B` and `Π` generate `D`.
* `TauCeti.CyclicAlgebraPresentation.algHom_ext`: an algebra map out of `D` is determined by its
  values on `B` and `Π`.
* `TauCeti.CyclicAlgebraPresentation.forall_mulLeft_mem_invtSubmodule_iff`: after a base change, a
  submodule is stable under `D` as soon as it is stable under `Π` and generators of `B`.

## References

* I. Reiner, *Maximal Orders*, London Mathematical Society Monographs 5 (1975), §14 and §30.
-/

public section

open TensorProduct

namespace TauCeti

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- A **presentation** of an `R`-algebra `D` by a commutative `R`-algebra `B` with an endomorphism
`σ` and an element `Π` with `Π b = σ(b) Π` and `Π ^ n = π`, such that the powers
`1, Π, …, Π ^ (n - 1)` are a left `B`-basis of `D`. -/
structure CyclicAlgebraPresentation (σ : B →ₐ[R] B) (π : R) (n : ℕ) (D : Type*) [Ring D]
    [Algebra R D] where
  /-- The map from the coefficients. -/
  ι : B →ₐ[R] D
  /-- The generator `Π`. -/
  gen : D
  /-- Moving `Π` past a coefficient applies `σ` to it. -/
  gen_mul_ι (b : B) : gen * ι b = ι (σ b) * gen
  /-- The `n`th power of `Π` is `π`. -/
  gen_pow : gen ^ n = algebraMap R D π
  /-- The powers `1, Π, …, Π ^ (n - 1)` are a left basis over the coefficients. -/
  bijective_sum : Function.Bijective fun x : Fin n → B ↦ ∑ j, ι (x j) * gen ^ (j : ℕ)

namespace CyclicAlgebraPresentation

variable {σ : B →ₐ[R] B} {π : R} {n : ℕ} {D : Type*} [Ring D] [Algebra R D]
  (h : CyclicAlgebraPresentation σ π n D)

/-- The linear map `x ↦ ∑ j, f (x j) * u ^ j`. -/
private noncomputable def sumMulPow {E : Type*} [Semiring E] [Algebra R E] (n : ℕ) (f : B →ₐ[R] E)
    (u : E) : (Fin n → B) →ₗ[R] E :=
  ∑ j : Fin n, LinearMap.mulRight R (u ^ (j : ℕ)) ∘ₗ f.toLinearMap ∘ₗ LinearMap.proj j

private theorem sumMulPow_apply {E : Type*} [Semiring E] [Algebra R E] (f : B →ₐ[R] E) (u : E)
    (x : Fin n → B) : sumMulPow n f u x = ∑ j, f (x j) * u ^ (j : ℕ) := by
  simp [sumMulPow]

/-- The coordinates in the left basis `1, Π, …, Π ^ (n - 1)`. -/
noncomputable def coord : D ≃ₗ[R] (Fin n → B) :=
  (LinearEquiv.ofBijective (sumMulPow n h.ι h.gen)
    (by simpa only [← sumMulPow_apply] using h.bijective_sum)).symm

/-- The element with coordinates `x` is `∑ j, x j Π ^ j`. This is not a simp lemma, because it would
hide `h.coord.symm` from the cancellation lemmas for `h.coord (h.coord.symm x)`. -/
theorem coord_symm_apply (x : Fin n → B) :
    h.coord.symm x = ∑ j, h.ι (x j) * h.gen ^ (j : ℕ) := by
  simp [coord, sumMulPow_apply]

/-- Every element is the combination of the powers of `Π` with its coordinates. -/
theorem sum_ι_coord_mul_gen_pow (d : D) :
    ∑ j, h.ι (h.coord d j) * h.gen ^ (j : ℕ) = d := by
  rw [← coord_symm_apply, LinearEquiv.symm_apply_apply]

/-- Left multiplication by a coefficient multiplies the coordinates by it. -/
@[simp]
theorem coord_ι_mul (b : B) (d : D) : h.coord (h.ι b * d) = b • h.coord d := by
  rw [← LinearEquiv.eq_symm_apply, coord_symm_apply]
  conv_lhs => rw [← h.sum_ι_coord_mul_gen_pow d]
  simp [Finset.mul_sum, mul_assoc]

/-- The powers of `Π` are the standard basis in the coordinates. -/
@[simp]
theorem coord_gen_pow (j : Fin n) : h.coord (h.gen ^ (j : ℕ)) = Pi.single j 1 := by
  rw [← LinearEquiv.eq_symm_apply, coord_symm_apply, Finset.sum_eq_single j] <;> simp +contextual

@[simp]
theorem coord_one [NeZero n] : h.coord 1 = Pi.single 0 1 := by
  simpa using h.coord_gen_pow 0

/-- A coefficient has only the coordinate at the place `0`. -/
@[simp]
theorem coord_ι [NeZero n] (b : B) : h.coord (h.ι b) = Pi.single 0 b := by
  simpa [← Pi.single_smul] using h.coord_ι_mul b 1

/-- Left multiplication by `u` on the sums `∑ j, f (x j) * u ^ j`, if `u` satisfies the relations of
`Π`. -/
private theorem mul_sumMulPow [NeZero n] {E : Type*} [Semiring E] [Algebra R E] (f : B →ₐ[R] E)
    (u : E) (hu : ∀ b, u * f b = f (σ b) * u) (hpow : u ^ n = algebraMap R E π) (x : Fin n → B) :
    u * sumMulPow n f u x =
      sumMulPow n f u fun j ↦ (if j = 0 then algebraMap R B π else 1) * σ (x (j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [sumMulPow_apply, sumMulPow_apply, Finset.mul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ,
    add_comm]
  congr 1
  · -- the last power of `u` becomes `π`
    rw [← mul_assoc, hu, mul_assoc, ← pow_succ', Fin.val_last, hpow, Fin.zero_sub_one_eq_last]
    simp [mul_comm (algebraMap R B π)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, hu, mul_assoc, ← pow_succ', Fin.succ_sub_one_eq_castSucc]
    simp [Fin.succ_ne_zero]

/-- Left multiplication by `Π` applies `σ` to the coordinates and shifts them cyclically by one
place; the coordinate which comes back to the place `0` is multiplied by `π`. -/
@[simp]
theorem coord_gen_mul [NeZero n] (d : D) (j : Fin n) :
    h.coord (h.gen * d) j =
      (if j = 0 then algebraMap R B π else 1) * σ (h.coord d (j - 1)) := by
  suffices h.gen * d = h.coord.symm fun j ↦
      (if j = 0 then algebraMap R B π else 1) * σ (h.coord d (j - 1)) by
    rw [this, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [← h.sum_ι_coord_mul_gen_pow d]
  rw [← sumMulPow_apply, mul_sumMulPow h.ι h.gen h.gen_mul_ι h.gen_pow, sumMulPow_apply,
    coord_symm_apply]

/-- `Π` has only the coordinate at the place `1`. For `n = 1` this is the place `0`, and the
coordinate is `π`. -/
@[simp]
theorem coord_gen [NeZero n] :
    h.coord h.gen = Pi.single 1 (if (1 : Fin n) = 0 then algebraMap R B π else 1) := by
  ext j
  rw [← mul_one h.gen, coord_gen_mul, coord_one]
  rcases eq_or_ne j 1 with rfl | hj
  · simp
  · simp [hj, sub_eq_zero]

/-- The coefficients and `Π` generate the algebra. -/
theorem adjoin_eq_top : Algebra.adjoin R (insert h.gen (Set.range h.ι)) = ⊤ := by
  refine eq_top_iff.2 fun d _ ↦ ?_
  rw [← h.sum_ι_coord_mul_gen_pow d]
  exact sum_mem fun j _ ↦ mul_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
    (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)

/-- An algebra map out of `D` is determined by its values on the coefficients and on `Π`. -/
theorem algHom_ext {E : Type*} [Semiring E] [Algebra R E] {f g : D →ₐ[R] E}
    (hc : f.comp h.ι = g.comp h.ι) (hu : f h.gen = g h.gen) : f = g :=
  AlgHom.ext_of_adjoin_eq_top h.adjoin_eq_top <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [hu, DFunLike.congr_fun hc b]

section Lift

variable {E : Type*} [Semiring E] [Algebra R E] (f : B →ₐ[R] E) (u : E)

/-- The linear map underlying `TauCeti.CyclicAlgebraPresentation.lift`. -/
private noncomputable def liftLinear : D →ₗ[R] E :=
  sumMulPow n f u ∘ₗ h.coord.toLinearMap

private theorem liftLinear_apply (d : D) :
    h.liftLinear f u d = ∑ j, f (h.coord d j) * u ^ (j : ℕ) := by
  simp [liftLinear, sumMulPow_apply]

private theorem liftLinear_one [NeZero n] : h.liftLinear f u 1 = 1 := by
  simp [liftLinear_apply, Pi.single_apply, apply_ite f, ite_mul]

variable (hu : ∀ b, u * f b = f (σ b) * u) (hpow : u ^ n = algebraMap R E π)

include hu hpow in
private theorem liftLinear_gen_mul (d : D) :
    h.liftLinear f u (h.gen * d) = u * h.liftLinear f u d := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [liftLinear_apply]
  · have : NeZero n := ⟨hn⟩
    simp only [liftLinear_apply, ← sumMulPow_apply, mul_sumMulPow f u hu hpow, coord_gen_mul]

include hu hpow in
private theorem liftLinear_mul (d e : D) :
    h.liftLinear f u (d * e) = h.liftLinear f u d * h.liftLinear f u e := by
  have hgen (k : ℕ) : h.liftLinear f u (h.gen ^ k * e) = u ^ k * h.liftLinear f u e := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', mul_assoc, h.liftLinear_gen_mul f u hu hpow, ih]
  have hι (b : B) (x : D) : h.liftLinear f u (h.ι b * x) = f b * h.liftLinear f u x := by
    simp [liftLinear_apply, Finset.mul_sum, mul_assoc]
  conv_lhs => rw [← h.sum_ι_coord_mul_gen_pow d]
  simp only [Finset.sum_mul, map_sum, mul_assoc, hι, hgen, liftLinear_apply _ _ _ d]

variable [NeZero n]

/-- **The universal property**: an algebra map `f` on the coefficients and an element `u` which
satisfies the relations of `Π` define an algebra map out of `D`. -/
noncomputable def lift : D →ₐ[R] E :=
  .ofLinearMap (h.liftLinear f u) (h.liftLinear_one f u) (h.liftLinear_mul f u hu hpow)

/-- The value of `lift` in terms of the coordinates. -/
theorem lift_apply (d : D) :
    h.lift f u hu hpow d = ∑ j, f (h.coord d j) * u ^ (j : ℕ) := by
  simp [lift, liftLinear_apply]

@[simp]
theorem lift_ι (b : B) : h.lift f u hu hpow (h.ι b) = f b := by
  simp [lift_apply, Pi.single_apply, apply_ite f, ite_mul]

@[simp]
theorem lift_gen : h.lift f u hu hpow h.gen = u := by
  simpa [lift, liftLinear_one] using h.liftLinear_gen_mul f u hu hpow 1

end Lift

section AlgEquiv

variable {D' : Type*} [Ring D'] [Algebra R D'] (h' : CyclicAlgebraPresentation σ π n D')

include h in
/-- For `n = 0` the algebra is zero, so an equation in it may be proved for `n ≠ 0` only. -/
private theorem eq_of_neZero {d e : D} (H : ∀ _ : NeZero n, d = e) : d = e := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact h.coord.injective (Subsingleton.elim _ _)
  · exact H ⟨hn⟩

private theorem coord_symm_coord_eq_lift [NeZero n] (d : D) :
    h'.coord.symm (h.coord d) = h.lift h'.ι h'.gen h'.gen_mul_ι h'.gen_pow d := by
  rw [coord_symm_apply, lift_apply]

/-- **Uniqueness**: two algebras with presentations for the same `σ`, `π` and `n` are isomorphic, by
the map which preserves the coordinates. -/
noncomputable def algEquiv : D ≃ₐ[R] D' :=
  .ofLinearEquiv (h.coord.trans h'.coord.symm) fun d e ↦ h'.eq_of_neZero fun _ ↦ by
    simp only [LinearEquiv.trans_apply, coord_symm_coord_eq_lift, map_mul]

/-- The comparison isomorphism preserves the coordinates. -/
@[simp]
theorem coord_algEquiv (d : D) : h'.coord (h.algEquiv h' d) = h.coord d := by
  simp [algEquiv]

@[simp]
theorem algEquiv_ι (b : B) : h.algEquiv h' (h.ι b) = h'.ι b :=
  h'.eq_of_neZero fun _ ↦ h'.coord.injective (by simp)

@[simp]
theorem algEquiv_gen : h.algEquiv h' h.gen = h'.gen :=
  h'.eq_of_neZero fun _ ↦ h'.coord.injective (by simp)

@[simp]
theorem algEquiv_self : h.algEquiv h = .refl :=
  AlgEquiv.ext fun d ↦ h.coord.injective (by simp)

@[simp]
theorem algEquiv_symm : (h.algEquiv h').symm = h'.algEquiv h :=
  AlgEquiv.ext fun d ↦ h.coord.injective (by
    rw [coord_algEquiv, ← h.coord_algEquiv h', AlgEquiv.apply_symm_apply])

@[simp]
theorem algEquiv_trans {D'' : Type*} [Ring D''] [Algebra R D'']
    (h'' : CyclicAlgebraPresentation σ π n D'') :
    (h.algEquiv h').trans (h'.algEquiv h'') = h.algEquiv h'' :=
  AlgEquiv.ext fun d ↦ h''.coord.injective (by simp)

end AlgEquiv

/-- If the family `b` generates the algebra `B`, a submodule of `A ⊗[R] D` is stable under left
multiplication by `D` as soon as it is stable under `Π` and the elements `b k`. -/
theorem forall_mulLeft_mem_invtSubmodule_iff {A κ : Type*} [Semiring A] [Algebra R A]
    {b : κ → B} (hb : Algebra.adjoin R (Set.range b) = ⊤) (N : Submodule A (A ⊗[R] D)) :
    (∀ d, N ∈ Module.End.invtSubmodule ((LinearMap.mulLeft R d).baseChange A)) ↔
      N ∈ Module.End.invtSubmodule ((LinearMap.mulLeft R h.gen).baseChange A) ∧
        ∀ k, N ∈ Module.End.invtSubmodule ((LinearMap.mulLeft R (h.ι (b k))).baseChange A) := by
  refine ⟨fun H ↦ ⟨H _, fun _ ↦ H _⟩, fun ⟨hu, hc⟩ d ↦ ?_⟩
  -- the action of `D` on the base change, as an algebra map
  let φ : D →ₐ[R] Module.End A (A ⊗[R] D) :=
    (Module.End.baseChangeHom R A D).comp (Algebra.lmul R D)
  have hφ (d : D) : φ d = (LinearMap.mulLeft R d).baseChange A := by
    rw [AlgHom.comp_apply, Module.End.baseChangeHom_apply, TauCeti.Algebra.lmul_eq_mulLeft]
  simp only [← hφ] at hu hc ⊢
  have htop : Algebra.adjoin R (insert h.gen (h.ι '' Set.range b)) = ⊤ := by
    rw [← Algebra.adjoin_insert_adjoin, ← AlgHom.map_adjoin, hb, Algebra.map_top,
      AlgHom.coe_range, h.adjoin_eq_top]
  refine mem_invtSubmodule_of_mem_adjoin (R := R)
    (s := φ '' insert h.gen (h.ι '' Set.range b)) ?_ ?_
  · rintro _ ⟨_, rfl | ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
    exacts [hu, hc k]
  · rw [← AlgHom.map_adjoin, htop]
    exact ⟨d, Algebra.mem_top, rfl⟩

include h in
/-- The algebra is a finite module over the base if the coefficients are. -/
theorem moduleFinite [Module.Finite R B] : Module.Finite R D :=
  .equiv h.coord.symm

include h in
/-- The algebra is a projective module over the base if the coefficients are. -/
theorem moduleProjective [Module.Projective R B] : Module.Projective R D :=
  .of_equiv h.coord.symm

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

/-- **Base change of a presentation**: for a commutative `R`-algebra `S`, the algebra `S ⊗[R] D` has
the presentation with coefficients `S ⊗[R] B`, endomorphism `id ⊗ σ` and generator `1 ⊗ Π`. -/
noncomputable def baseChange :
    CyclicAlgebraPresentation (Algebra.TensorProduct.map (.id S S) σ) (algebraMap R S π) n
      (S ⊗[R] D) where
  ι := Algebra.TensorProduct.map (.id S S) h.ι
  gen := 1 ⊗ₜ h.gen
  gen_mul_ι b := by
    induction b with
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
    | tmul s b => simp [h.gen_mul_ι]
  gen_pow := by
    simp [Algebra.TensorProduct.tmul_pow, h.gen_pow, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_one_eq_one_tmul]
  bijective_sum := by
    let e := (h.coord.baseChange R S _ _).trans (piRight R S S fun _ : Fin n ↦ B)
    have he (y : S ⊗[R] B) (k : Fin n) :
        e (Algebra.TensorProduct.map (.id S S) h.ι y * (1 ⊗ₜ h.gen) ^ (k : ℕ)) = Pi.single k y := by
      induction y with
      | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, Pi.single_add]
      | tmul s b =>
        ext j
        obtain rfl | hj := eq_or_ne j k <;> simp [e, Algebra.TensorProduct.tmul_pow, *]
    convert e.symm.bijective with x
    rw [LinearEquiv.eq_symm_apply, map_sum]
    simp only [he, Finset.univ_sum_single]

@[simp]
theorem baseChange_ι : (h.baseChange S).ι = Algebra.TensorProduct.map (.id S S) h.ι := (rfl)

@[simp]
theorem baseChange_gen : (h.baseChange S).gen = 1 ⊗ₜ h.gen := (rfl)

/-- The coordinates for the base change of a presentation are the base changes of the
coordinates. -/
@[simp]
theorem coord_baseChange_tmul (s : S) (d : D) (j : Fin n) :
    (h.baseChange S).coord (s ⊗ₜ d) j = s ⊗ₜ h.coord d j := by
  suffices hs : s ⊗ₜ d = (h.baseChange S).coord.symm fun j ↦ s ⊗ₜ h.coord d j by
    rw [hs, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [← h.sum_ι_coord_mul_gen_pow d]
  simp [coord_symm_apply, tmul_sum, Algebra.TensorProduct.tmul_pow]

/-- If `1` is a combination of the elements `b k` in `D`, with coefficients in `Z`, then it is a
combination of the elements `1 ⊗ b k` in `S ⊗[R] D`, with coefficients in a `Z`-algebra `A`. -/
theorem one_mem_span_range_baseChange_ι {Z A κ : Type*} [CommSemiring Z] [Algebra Z R] [Algebra Z D]
    [IsScalarTower Z R D] [CommSemiring A] [Algebra Z A] [Algebra A S] [Algebra Z S]
    [IsScalarTower Z A S] [IsScalarTower Z R S] {b : κ → B}
    (hb : 1 ∈ Submodule.span Z (Set.range fun k ↦ h.ι (b k))) :
    1 ∈ Submodule.span A (Set.range fun k ↦ (h.baseChange S).ι (1 ⊗ₜ b k)) := by
  have := Submodule.mem_map_of_mem (f := ((Algebra.TensorProduct.includeRight :
    D →ₐ[R] S ⊗[R] D).restrictScalars Z).toLinearMap) hb
  rw [Submodule.map_span, ← Set.range_comp] at this
  simpa [Function.comp_def, Algebra.TensorProduct.one_def] using
    Submodule.span_le_restrictScalars Z A _ this

end BaseChange

end CyclicAlgebraPresentation

/-! ### Existence -/

section Existence

variable (σ : B →ₐ[R] B) (π : R) (n : ℕ)

/-- Left multiplication by `Π` on `B ^ n = B ⊕ B Π ⊕ ⋯ ⊕ B Π ^ (n - 1)`: the `σ`-semilinear map
`TauCeti.ADLV.superbasicFrobenius` of slope `1 / n`, as an `R`-linear map. -/
private def shift [NeZero n] : Module.End R (Fin n → B) where
  __ := (ADLV.superbasicFrobenius 1 (σ : B →+* B) (algebraMap R B π)).toAddHom
  map_smul' r x := by
    simpa [algebraMap_smul] using
      (ADLV.superbasicFrobenius 1 (σ : B →+* B) (algebraMap R B π)).map_smulₛₗ (algebraMap R B r) x

private theorem shift_eq_superbasicFrobenius [NeZero n] (x : Fin n → B) :
    shift σ π n x = ADLV.superbasicFrobenius 1 (σ : B →+* B) (algebraMap R B π) x := rfl

private theorem shift_apply [NeZero n] (x : Fin n → B) (j : Fin n) :
    shift σ π n x j = (if j = 0 then π else 1) • σ (x (j - 1)) := by
  rw [shift_eq_superbasicFrobenius, ADLV.superbasicFrobenius_one_apply]
  split_ifs <;> simp [Algebra.smul_def]

private theorem shift_smul [NeZero n] (b : B) (x : Fin n → B) :
    shift σ π n (b • x) = σ b • shift σ π n x :=
  map_smulₛₗ (ADLV.superbasicFrobenius 1 (σ : B →+* B) (algebraMap R B π)) b x

private theorem shift_mul_lsmul [NeZero n] (b : B) :
    shift σ π n * Algebra.lsmul R R (Fin n → B) b =
      Algebra.lsmul R R (Fin n → B) (σ b) * shift σ π n :=
  LinearMap.ext fun x ↦ by simp [shift_smul]

private theorem shift_pow_apply [NeZero n] (k : ℕ) (x : Fin n → B) :
    (shift σ π n ^ k) x =
      ADLV.superbasicFrobenius k ((σ : B →+* B) ^ k) (algebraMap R B π) x := by
  have h := ADLV.superbasicFrobenius_iterate (σ := (σ : B →+* B)) (σ.commutes π) 1 k x
  rw [mul_one] at h
  rw [pow_apply_eq_iterate, ← h, funext (shift_eq_superbasicFrobenius σ π n)]

private theorem shift_pow_single [NeZero n] (j : Fin n) :
    (shift σ π n ^ (j : ℕ)) (Pi.single 0 1) = Pi.single j 1 := by
  simp [shift_pow_apply, ADLV.superbasicFrobenius_single, Nat.div_eq_of_lt]

private theorem shift_pow_card [NeZero n] (hσ : σ ^ n = 1) : shift σ π n ^ n = π • 1 := by
  have hσ' : (σ : B →+* B) ^ n = 1 := RingHom.ext fun b ↦ by
    simpa [RingHom.coe_pow, AlgHom.coe_pow] using DFunLike.congr_fun hσ b
  refine LinearMap.ext fun x ↦ ?_
  have h := ADLV.superbasicFrobenius_add_mul 0 1 (1 : B →+* B) (algebraMap R B π) x
  rw [one_mul, zero_add] at h
  rw [shift_pow_apply, hσ', h]
  ext j
  simp [Algebra.smul_def]

/-- The left multiplication by `∑ j, x j Π ^ j`. -/
private noncomputable def lmulSum [NeZero n] : (Fin n → B) →ₗ[R] Module.End R (Fin n → B) :=
  CyclicAlgebraPresentation.sumMulPow n (Algebra.lsmul R R (Fin n → B)) (shift σ π n)

private theorem lmulSum_apply [NeZero n] (x : Fin n → B) :
    lmulSum σ π n x =
      ∑ j : Fin n, Algebra.lsmul R R (Fin n → B) (x j) * shift σ π n ^ (j : ℕ) := by
  simp [lmulSum, CyclicAlgebraPresentation.sumMulPow_apply]

private theorem lmulSum_apply_single [NeZero n] (x : Fin n → B) :
    lmulSum σ π n x (Pi.single 0 1) = x := by
  rw [lmulSum_apply, LinearMap.sum_apply]
  simp only [mul_apply_eq_comp, shift_pow_single]
  exact (pi_eq_sum_univ' x).symm

private theorem lsmul_mul_mem [NeZero n] (b : B) {f : Module.End R (Fin n → B)}
    (hf : f ∈ (lmulSum σ π n).range) :
    Algebra.lsmul R R (Fin n → B) b * f ∈ (lmulSum σ π n).range := by
  obtain ⟨x, rfl⟩ := hf
  exact ⟨b • x, by simp [lmulSum_apply, Finset.mul_sum, mul_assoc]⟩

private theorem lsmul_mul_shift_pow_mem [NeZero n] (b : B) (j : Fin n) :
    Algebra.lsmul R R (Fin n → B) b * shift σ π n ^ (j : ℕ) ∈ (lmulSum σ π n).range := by
  refine ⟨Pi.single j b, ?_⟩
  rw [lmulSum_apply, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp

private theorem shift_mul_mem [NeZero n] (hσ : σ ^ n = 1) {f : Module.End R (Fin n → B)}
    (hf : f ∈ (lmulSum σ π n).range) : shift σ π n * f ∈ (lmulSum σ π n).range := by
  obtain ⟨x, rfl⟩ := hf
  exact ⟨_, (CyclicAlgebraPresentation.mul_sumMulPow (Algebra.lsmul R R (Fin n → B)) (shift σ π n)
    (shift_mul_lsmul σ π n) (by rw [shift_pow_card σ π n hσ, Algebra.algebraMap_eq_smul_one])
    x).symm⟩

/-- **The cyclic algebra** `(B / R, σ, π)` for an endomorphism `σ` with `σ ^ n = 1` and an arbitrary
`π ∈ R`: the algebra of the endomorphisms `∑ j, b_j Π ^ j` of
`B ^ n = B ⊕ B Π ⊕ ⋯ ⊕ B Π ^ (n - 1)`. Its structure is `TauCeti.cyclicAlgebraPresentation`. -/
noncomputable def cyclicAlgebra [NeZero n] (hσ : σ ^ n = 1) :
    Subalgebra R (Module.End R (Fin n → B)) :=
  (lmulSum σ π n).range.toSubalgebra (by simpa using lsmul_mul_shift_pow_mem σ π n 1 0)
    fun f g ⟨x, hx⟩ hg ↦ by
      rw [← hx, lmulSum_apply, Finset.sum_mul]
      refine sum_mem fun j _ ↦ ?_
      rw [mul_assoc]
      refine lsmul_mul_mem σ π n _ ?_
      induction (j : ℕ) with
      | zero => simpa using hg
      | succ k ih => rw [pow_succ', mul_assoc]; exact shift_mul_mem σ π n hσ ih

/-- The map from the coefficients to the cyclic algebra. -/
private noncomputable def cyclicAlgebraι [NeZero n] (hσ : σ ^ n = 1) :
    B →ₐ[R] cyclicAlgebra σ π n hσ :=
  (Algebra.lsmul R R (Fin n → B)).codRestrict _ fun b ↦ by
    have h := lsmul_mul_shift_pow_mem σ π n b 0
    rwa [Fin.val_zero, pow_zero, mul_one] at h

/-- The generator `Π` of the cyclic algebra. -/
private noncomputable def cyclicAlgebraGen [NeZero n] (hσ : σ ^ n = 1) :
    cyclicAlgebra σ π n hσ :=
  ⟨shift σ π n, by
    have h := shift_mul_mem σ π n hσ (lsmul_mul_shift_pow_mem σ π n 1 0)
    rwa [Fin.val_zero, pow_zero, map_one, mul_one, mul_one] at h⟩

@[simp]
private theorem val_cyclicAlgebraι [NeZero n] (hσ : σ ^ n = 1) (b : B) :
    (cyclicAlgebraι σ π n hσ b).val = Algebra.lsmul R R (Fin n → B) b := rfl

@[simp]
private theorem val_cyclicAlgebraGen [NeZero n] (hσ : σ ^ n = 1) :
    (cyclicAlgebraGen σ π n hσ).val = shift σ π n := rfl

private theorem val_sum_cyclicAlgebra [NeZero n] (hσ : σ ^ n = 1) (x : Fin n → B) :
    (∑ j, cyclicAlgebraι σ π n hσ (x j) * cyclicAlgebraGen σ π n hσ ^ (j : ℕ) :
      cyclicAlgebra σ π n hσ).val = lmulSum σ π n x := by
  simp [lmulSum_apply]

/-- The presentation of the cyclic algebra `TauCeti.cyclicAlgebra σ π n hσ`. In particular the
relations of `TauCeti.CyclicAlgebraPresentation` are consistent as soon as `σ ^ n = 1`. -/
noncomputable def cyclicAlgebraPresentation [NeZero n] (hσ : σ ^ n = 1) :
    CyclicAlgebraPresentation σ π n (cyclicAlgebra σ π n hσ) where
  ι := cyclicAlgebraι σ π n hσ
  gen := cyclicAlgebraGen σ π n hσ
  gen_mul_ι b := Subtype.ext (by simpa using shift_mul_lsmul σ π n b)
  gen_pow := Subtype.ext (by simpa [Algebra.algebraMap_eq_smul_one] using shift_pow_card σ π n hσ)
  bijective_sum := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨f, x, hx⟩ ↦
      ⟨x, Subtype.ext ((val_sum_cyclicAlgebra σ π n hσ x).trans hx)⟩⟩
    have h := (val_sum_cyclicAlgebra σ π n hσ x).symm.trans
      ((congrArg Subtype.val hxy).trans (val_sum_cyclicAlgebra σ π n hσ y))
    rw [← lmulSum_apply_single σ π n x, h, lmulSum_apply_single]

/-- A coefficient of the cyclic algebra acts on `B ^ n` by scalar multiplication. -/
@[simp]
theorem cyclicAlgebraPresentation_ι_apply [NeZero n] (hσ : σ ^ n = 1) (b : B) (x : Fin n → B) :
    ((cyclicAlgebraPresentation σ π n hσ).ι b).val x = b • x := by
  simp [cyclicAlgebraPresentation]

/-- The generator `Π` of the cyclic algebra acts on `B ^ n` by applying `σ` to the coordinates and
shifting them cyclically by one place, with a factor `π` at the place `0`. -/
@[simp]
theorem cyclicAlgebraPresentation_gen_apply [NeZero n] (hσ : σ ^ n = 1) (x : Fin n → B)
    (j : Fin n) :
    (cyclicAlgebraPresentation σ π n hσ).gen.val x j =
      (if j = 0 then π else 1) • σ (x (j - 1)) := by
  simp [cyclicAlgebraPresentation, shift_apply]

/-- The cyclic algebra consists of the endomorphisms `∑ j, b_j Π ^ j` of `B ^ n`. -/
theorem mem_cyclicAlgebra_iff [NeZero n] (hσ : σ ^ n = 1) {f : Module.End R (Fin n → B)} :
    f ∈ cyclicAlgebra σ π n hσ ↔ ∃ x : Fin n → B,
      f = ∑ j, ((cyclicAlgebraPresentation σ π n hσ).ι (x j)).val *
        (cyclicAlgebraPresentation σ π n hσ).gen.val ^ (j : ℕ) := by
  let h := cyclicAlgebraPresentation σ π n hσ
  refine ⟨fun hf ↦ ⟨h.coord ⟨f, hf⟩, ?_⟩, ?_⟩
  · simpa [h] using congrArg Subtype.val (h.sum_ι_coord_mul_gen_pow ⟨f, hf⟩).symm
  · rintro ⟨x, rfl⟩
    exact sum_mem fun j _ ↦ mul_mem (h.ι (x j)).property (pow_mem h.gen.property _)

end Existence

end TauCeti
