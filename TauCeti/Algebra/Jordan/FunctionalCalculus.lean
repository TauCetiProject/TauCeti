/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.FieldTheory.IsRealClosed.Real
public import TauCeti.Algebra.Group.Action.Basic
public import TauCeti.Algebra.Jordan.Spectral
import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# Functional calculus in a formally real Jordan algebra

A function on the distinct eigenvalues of an element acts on any complete system representing
it, even when several coefficients coincide. The values outside this finite set are immaterial.
Over a real closed field, `spectralResolution` supplies such a system for each element of a
finite-dimensional formally real commutative Jordan algebra. The calculus then identifies
functions on the spectrum with the span of the recursive powers. In particular,
the inverse and the principal square root belong to the algebra of one element and their
multiplication operators commute with its multiplication operator.

* `spectralEigenvalues` uses `TauCeti.NatPowAssoc.eigenvalues` with the recursive Jordan powers.
* `spectralMapLinearMap` evaluates the Lagrange interpolant by `Polynomial.smeval.linearMap`.
  In the formally real finite-dimensional setting, `spectralMapHom` also preserves products
  and `spectralMap_one` gives preservation of the unit.
* `spectralMap_eq_sum_of_isCompleteSystem` gives the coefficient formula.
  `spectralMap_eq_iff` and `range_spectralMap` describe its fibers and image.
* `jordanInv` sends zero eigenvalues to zero. It is an inverse exactly when zero is absent.
* `jordanSqrt` applies `Real.sqrt`, sending negative eigenvalues to zero. It squares to the
  original element precisely on the cone of squares.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Proposition II.3.1 and Theorem III.1.1.
* The interpolation formula uses `IsCompleteSystem.smeval_sum_smul` and
  `Lagrange.eval_interpolate_at_node`. The range uses `TauCeti.NatPowAssoc.range_smevalRingHom`.
-/

public section

open Polynomial

namespace TauCeti.Jordan

/-! ## Calculus on a given complete system -/

namespace IsCompleteSystem

/-- A spectral coefficient occurs exactly when its grouped idempotent is nonzero. -/
theorem sum_filter_ne_zero_iff {ι β A : Type*} [Fintype ι] [DecidableEq β]
    [NonAssocSemiring A] {p : ι → A} (hp : IsCompleteSystem p) (a : ι → β) (t : β) :
    ∑ i with a i = t, p i ≠ 0 ↔ t ∈ Set.range a := by
  classical
  constructor
  · intro hn
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, rfl⟩ hz
    apply hp.nonzero i
    simpa [Finset.mul_sum, hp.mul_eq] using congrArg (p i * ·) hz

section Field

variable {ι κ K A : Type*} [Fintype ι] [Fintype κ] [Field K] [NonAssocSemiring A]
  [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
  {p : ι → A} {q : κ → A} {a : ι → K} {b : κ → K}

/-- Interpolation on any set containing the coefficients acts coordinatewise. -/
theorem smeval_interpolate_sum_smul [DecidableEq K] (hp : IsCompleteSystem p)
    {s : Finset K} (ha : ∀ i, a i ∈ s) (f : K → K) :
    let _ : Pow A ℕ := ⟨fun x n ↦ npowRec n x⟩
    (Lagrange.interpolate s id f).smeval (∑ i, a i • p i) = ∑ i, f (a i) • p i := by
  intro _
  rw [hp.smeval_sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (· • p i) (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (ha i))

/-- The range of coefficients is intrinsic, including for repeated coefficients. -/
theorem range_eq_of_sum_smul_eq_sum_smul (hp : IsCompleteSystem p) (hq : IsCompleteSystem q)
    (h : ∑ i, a i • p i = ∑ j, b j • q j) : Set.range a = Set.range b := by
  classical
  ext t
  rw [← hp.sum_filter_ne_zero_iff, ← hq.sum_filter_ne_zero_iff,
    hp.sum_filter_eq_of_sum_smul_eq_sum_smul hq h]

/-- A scalar function has the same value on any two representations of the same element. -/
theorem sum_smul_comp_eq_of_sum_smul_eq (hp : IsCompleteSystem p) (hq : IsCompleteSystem q)
    (h : ∑ i, a i • p i = ∑ j, b j • q j) (f : K → K) :
    ∑ i, f (a i) • p i = ∑ j, f (b j) • q j := by
  classical
  have hab := hp.range_eq_of_sum_smul_eq_sum_smul hq h
  have ha (i) : a i ∈ Finset.univ.image a := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hb (j) : b j ∈ Finset.univ.image a := by
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range, hab] using
      Set.mem_range_self (f := b) j
  rw [← hp.smeval_interpolate_sum_smul ha, ← hq.smeval_interpolate_sum_smul hb, h]

end Field

attribute [local instance] IsScalarTower.of_commMagma

variable {ι R A : Type*} [Fintype ι] [CommSemiring R] [NonAssocCommRing A]
  [Module R A] [SMulCommClass R A A] [IsCommJordan A] {p : ι → A}

/-- Left multiplication operators of two combinations of one complete system commute. -/
theorem commute_mulLeft_sum_smul (hp : IsCompleteSystem p) (h2 : IsSMulRegular A (2 : ℕ))
    (a b : ι → R) :
    Commute (LinearMap.mulLeft R (∑ i, a i • p i)) (LinearMap.mulLeft R (∑ j, b j • p j)) := by
  have hL (x : A) : LinearMap.mulLeft R x = LinearMap.mul R A x :=
    LinearMap.ext fun y ↦ by simp
  simp only [hL, map_sum, map_smul]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
  apply Commute.smul_left
  apply Commute.smul_right
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  · exact LinearMap.ext (mul_left_comm_of_mul_eq_self_or_zero h2 (hp.isIdempotentElem i).eq
      (Or.inr (hp.orthogonal hij)))

/-- The pointwise commutation law for linear combinations of a complete system. -/
theorem mul_left_comm_sum_smul (hp : IsCompleteSystem p) (h2 : IsSMulRegular A (2 : ℕ))
    (a b : ι → R) (w : A) :
    (∑ i, a i • p i) * ((∑ j, b j • p j) * w) =
      (∑ j, b j • p j) * ((∑ i, a i • p i) * w) := by
  simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply] using
    LinearMap.congr_fun (hp.commute_mulLeft_sum_smul h2 a b).eq w

end IsCompleteSystem

attribute [local instance] IsScalarTower.of_commMagma

variable {K A : Type*} [Field K] [NonAssocCommRing A] [Module K A] [SMulCommClass K A A]
  [IsCommJordan A]

/-! ## Eigenvalues without a power instance -/

section Eigenvalues

variable [NeZero (2 : K)]

variable (K) in
open Classical in
/-- The distinct roots of the minimal polynomial for the recursive Jordan powers.
This definition requires no global choice of powers on the algebra. -/
noncomputable def spectralEigenvalues (x : A) : Finset K :=
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
  let : NatPowAssoc A := natPowAssoc (TauCeti.isSMulRegular_two K A)
  NatPowAssoc.eigenvalues K x

/-- The spectrum agrees with the minimal-polynomial spectrum for any power-associative power. -/
theorem spectralEigenvalues_eq_eigenvalues [DecidableEq K] [P : Pow A ℕ] [NatPowAssoc A]
    (x : A) : spectralEigenvalues K x = NatPowAssoc.eigenvalues K x := by
  have h : P = ⟨fun y n ↦ npowRec n y⟩ := by
    let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
    have hp (y : A) (n : ℕ) : y ^ n = npowRec n y :=
      @NatPowAssoc.map_npow A A _ _ P _ _ ⟨fun x n ↦ npowRec n x⟩
        (natPowAssoc (TauCeti.isSMulRegular_two K A)) _ _ (MonoidHom.id A) y n
    exact congrArg Pow.mk (funext fun y ↦ funext (hp y))
  subst P
  have hd : ‹DecidableEq K› = Classical.typeDecidableEq K := Subsingleton.elim _ _
  rw [spectralEigenvalues, hd]
  rfl

/-- In a complete system, the eigenvalues are exactly the distinct coefficients. -/
theorem spectralEigenvalues_eq_image_of_isCompleteSystem [DecidableEq K] {ι : Type*} [Fintype ι]
    {p : ι → A} {a : ι → K} (hp : IsCompleteSystem p) {x : A} (hx : x = ∑ i, a i • p i) :
    spectralEigenvalues K x = Finset.univ.image a := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
  let : NatPowAssoc A := natPowAssoc (TauCeti.isSMulRegular_two K A)
  rw [spectralEigenvalues_eq_eigenvalues, hx, hp.eigenvalues_sum_smul]

/-- Membership in the spectrum can be tested in any complete system. -/
theorem mem_spectralEigenvalues_iff_of_isCompleteSystem {ι : Type*} [Fintype ι] {p : ι → A}
    {a : ι → K} (hp : IsCompleteSystem p) {x : A} (hx : x = ∑ i, a i • p i) {μ : K} :
    μ ∈ spectralEigenvalues K x ↔ ∃ i, a i = μ := by
  classical
  simp [spectralEigenvalues_eq_image_of_isCompleteSystem hp hx]

/-- In a nontrivial algebra a scalar has just one eigenvalue. -/
@[simp]
theorem spectralEigenvalues_smul_one [Nontrivial A] (c : K) :
    spectralEigenvalues K (c • (1 : A)) = {c} := by
  classical
  have hp : IsCompleteSystem (fun _ : Unit ↦ (1 : A)) :=
    ⟨fun _ ↦ one_ne_zero, fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim, by simp⟩
  exact (spectralEigenvalues_eq_image_of_isCompleteSystem (a := fun _ ↦ c) hp
    (by simp)).trans (Finset.image_const Finset.univ_nonempty c)

/-- The spectrum of the unit in a nontrivial algebra. -/
@[simp]
theorem spectralEigenvalues_one [Nontrivial A] : spectralEigenvalues K (1 : A) = {1} := by
  simpa using spectralEigenvalues_smul_one (A := A) (1 : K)

/-- The spectrum of zero in a nontrivial algebra. -/
@[simp]
theorem spectralEigenvalues_zero [Nontrivial A] : spectralEigenvalues K (0 : A) = {0} := by
  simpa using spectralEigenvalues_smul_one (A := A) (0 : K)

/-! ## The functional calculus -/

variable (K) in
open Classical in
/-- Interpolation followed by evaluation is linear even before assuming a spectral theorem. -/
noncomputable def spectralMapLinearMap (x : A) : (K → K) →ₗ[K] A :=
  let _ : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
  (smeval.linearMap K x).comp (Lagrange.interpolate (spectralEigenvalues K x) id)

variable (K) in
/-- Evaluate the interpolant of a scalar function on the roots in `K` of the minimal
polynomial. The coefficient formula needs a complete system representing the element.
The algebra laws below use the spectral theorem to obtain such representations. -/
noncomputable def spectralMap (f : K → K) (x : A) : A :=
  spectralMapLinearMap K x f

/-- Applying the linear map computes the functional calculus. -/
@[simp]
theorem spectralMapLinearMap_apply (x : A) (f : K → K) :
    spectralMapLinearMap K x f = spectralMap K f x := (rfl)

/-- The calculus evaluates the interpolant on the distinct eigenvalues. -/
theorem spectralMap_def [DecidableEq K] (f : K → K) (x : A) :
    let _ : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
    spectralMap K f x = (Lagrange.interpolate (spectralEigenvalues K x) id f).smeval x := by
  have hd : ‹DecidableEq K› = Classical.typeDecidableEq K := Subsingleton.elim _ _
  rw [hd]
  rfl

/-- The coefficient formula works for every complete system, even with repeated coefficients. -/
theorem spectralMap_eq_sum_of_isCompleteSystem {ι : Type*} [Fintype ι] {p : ι → A} {a : ι → K}
    (hp : IsCompleteSystem p) {x : A} (hx : x = ∑ i, a i • p i) (f : K → K) :
    spectralMap K f x = ∑ i, f (a i) • p i := by
  classical
  rw [spectralMap_def, hx]
  apply hp.smeval_interpolate_sum_smul
  intro i
  exact (mem_spectralEigenvalues_iff_of_isCompleteSystem hp rfl).mpr ⟨i, rfl⟩

@[simp]
theorem spectralMap_zero (x : A) : spectralMap K 0 x = 0 := by
  simpa only [spectralMapLinearMap_apply] using map_zero (spectralMapLinearMap K x)

theorem spectralMap_add (f g : K → K) (x : A) :
    spectralMap K (f + g) x = spectralMap K f x + spectralMap K g x := by
  simpa only [spectralMapLinearMap_apply] using map_add (spectralMapLinearMap K x) f g

theorem spectralMap_neg (f : K → K) (x : A) :
    spectralMap K (-f) x = -spectralMap K f x := by
  simpa only [spectralMapLinearMap_apply] using map_neg (spectralMapLinearMap K x) f

theorem spectralMap_sub (f g : K → K) (x : A) :
    spectralMap K (f - g) x = spectralMap K f x - spectralMap K g x := by
  simpa only [spectralMapLinearMap_apply] using map_sub (spectralMapLinearMap K x) f g

theorem spectralMap_smul (c : K) (f : K → K) (x : A) :
    spectralMap K (c • f) x = c • spectralMap K f x := by
  simpa only [spectralMapLinearMap_apply] using map_smul (spectralMapLinearMap K x) c f

/-- A function of an element belongs to the span of its powers. -/
theorem spectralMap_mem_span_range_npowRec (f : K → K) (x : A) :
    spectralMap K f x ∈ Submodule.span K (Set.range fun n ↦ npowRec n x) := by
  classical
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
  have : NatPowAssoc A := natPowAssoc (TauCeti.isSMulRegular_two K A)
  apply (NatPowAssoc.range_smevalRingHom (R := K) x).subset
  exact ⟨_, (NatPowAssoc.smevalRingHom_apply x _).trans (spectralMap_def f x).symm⟩

/-- Functions of a single element have commuting left multiplications. -/
theorem mul_left_comm_spectralMap (f g : K → K) (x w : A) :
    spectralMap K f x * (spectralMap K g x * w) =
      spectralMap K g x * (spectralMap K f x * w) := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  exact mul_left_comm_of_mem_span_range_npowRec (TauCeti.isSMulRegular_two K A)
    (spectralMap_mem_span_range_npowRec f x) (spectralMap_mem_span_range_npowRec g x) w

/-- The left multiplication operators of functions of one element commute. -/
theorem commute_mulLeft_spectralMap (f g : K → K) (x : A) :
    Commute (LinearMap.mulLeft K (spectralMap K f x))
      (LinearMap.mulLeft K (spectralMap K g x)) :=
  LinearMap.ext (mul_left_comm_spectralMap f g x)

/-- Evaluating at a scalar multiple of the unit applies the function to that scalar. -/
@[simp]
theorem spectralMap_smul_one (f : K → K) (c : K) :
    spectralMap K f (c • (1 : A)) = f c • (1 : A) := by
  classical
  cases subsingleton_or_nontrivial A with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    rw [spectralMap_def, spectralEigenvalues_smul_one]
    let : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
    have hc : (C (f c)).smeval (c • (1 : A)) = f c • (1 : A) := by
      rw [smeval_C]
      rfl
    simpa only [Lagrange.interpolate_singleton] using hc

@[simp]
theorem spectralMap_apply_zero (f : K → K) : spectralMap K f (0 : A) = f 0 • (1 : A) := by
  simpa only [zero_smul] using spectralMap_smul_one (A := A) f (0 : K)

@[simp]
theorem spectralMap_apply_one (f : K → K) : spectralMap K f (1 : A) = f 1 • (1 : A) := by
  simpa only [one_smul] using spectralMap_smul_one (A := A) f (1 : K)

/-- Left multiplication by a function of `x` commutes with left multiplication by `x`. -/
theorem commute_mulLeft_spectralMap_self (f : K → K) (x : A) :
    Commute (LinearMap.mulLeft K (spectralMap K f x)) (LinearMap.mulLeft K x) := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  have hx : x ∈ Submodule.span K (Set.range fun n ↦ npowRec n x) :=
    Submodule.subset_span ⟨1, by simp [npowRec]⟩
  exact LinearMap.ext (mul_left_comm_of_mem_span_range_npowRec (TauCeti.isSMulRegular_two K A)
    (spectralMap_mem_span_range_npowRec f x) hx)

end Eigenvalues

section Calculus

variable [IsRealClosed K] [Module.Finite K A] [IsFormallyReal A]

/-- Two functions give the same element exactly when they agree on its spectrum. -/
theorem spectralMap_eq_iff {f g : K → K} {x : A} :
    spectralMap K f x = spectralMap K g x ↔ Set.EqOn f g ↑(spectralEigenvalues K x) := by
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  rw [spectralMap_eq_sum_of_isCompleteSystem hp hx, spectralMap_eq_sum_of_isCompleteSystem hp hx]
  constructor
  · intro h μ hμ
    obtain ⟨i, rfl⟩ := (mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx).mp hμ
    exact Fintype.linearIndependent_iffₛ.mp (hp.linearIndependent (R := K)) (f ∘ a) (g ∘ a) h i
  · intro h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h ((mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx).mpr ⟨i, rfl⟩)]

/-- The spectrum of a function of an element is the image of its spectrum. -/
theorem spectralEigenvalues_spectralMap [DecidableEq K] (f : K → K) (x : A) :
    spectralEigenvalues K (spectralMap K f x) = (spectralEigenvalues K x).image f := by
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  rw [spectralEigenvalues_eq_image_of_isCompleteSystem hp
    (spectralMap_eq_sum_of_isCompleteSystem hp hx f),
    spectralEigenvalues_eq_image_of_isCompleteSystem hp hx, Finset.image_image, Function.comp_def]

/-- Spectral mapping in membership form, independent of a choice of decidable equality. -/
@[simp]
theorem mem_spectralEigenvalues_spectralMap (f : K → K) (x : A) {μ : K} :
    μ ∈ spectralEigenvalues K (spectralMap K f x) ↔
      ∃ t ∈ spectralEigenvalues K x, f t = μ := by
  classical
  rw [spectralEigenvalues_spectralMap, Finset.mem_image]

/-- The identity function evaluates to its argument. -/
@[simp]
theorem spectralMap_id (x : A) : spectralMap K id x = x := by
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  exact (spectralMap_eq_sum_of_isCompleteSystem hp hx id).trans hx.symm

/-- A constant function evaluates to a scalar multiple of the unit. -/
@[simp]
theorem spectralMap_const (c : K) (x : A) : spectralMap K (fun _ ↦ c) x = c • (1 : A) := by
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  rw [spectralMap_eq_sum_of_isCompleteSystem hp hx, ← Finset.smul_sum, hp.sum_eq_one]

/-- The calculus carries pointwise multiplication to the Jordan product. -/
theorem spectralMap_mul (f g : K → K) (x : A) :
    spectralMap K (f * g) x = spectralMap K f x * spectralMap K g x := by
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  simp only [spectralMap_eq_sum_of_isCompleteSystem hp hx, Pi.mul_apply, hp.sum_smul_mul_sum_smul]

variable (K) in
/-- The linear, multiplicative map evaluating scalar functions at `x`. Its value on `1` is `1`.
The nonassociative codomain calls for `NonUnitalAlgHom`. -/
noncomputable def spectralMapHom (x : A) : (K → K) →ₙₐ[K] A :=
  { toDistribMulActionHom := (spectralMapLinearMap K x).toDistribMulActionHom
    map_mul' := fun f g ↦ spectralMap_mul f g x }

/-- The bundled map evaluates to the functional calculus. -/
@[simp]
theorem spectralMapHom_apply (x : A) (f : K → K) :
    spectralMapHom K x f = spectralMap K f x := (rfl)

/-- The calculus preserves the unit, including in the zero algebra. -/
@[simp]
theorem spectralMap_one (x : A) : spectralMap K 1 x = 1 := by
  have h : (1 : K → K) = fun _ ↦ 1 := funext fun _ ↦ Pi.one_apply _
  rw [h, spectralMap_const, one_smul]

/-- Composition of scalar functions agrees with successive evaluation. -/
theorem spectralMap_comp (g f : K → K) (x : A) :
    spectralMap K (g ∘ f) x = spectralMap K g (spectralMap K f x) := by
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  rw [spectralMap_eq_sum_of_isCompleteSystem hp hx,
    spectralMap_eq_sum_of_isCompleteSystem hp (spectralMap_eq_sum_of_isCompleteSystem hp hx f)]
  simp only [Function.comp_apply]

/-- Monomials give the recursive Jordan powers. -/
theorem spectralMap_npowRec (x : A) (n : ℕ) :
    spectralMap K (fun t ↦ t ^ n) x = npowRec n x := by
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  rw [spectralMap_eq_sum_of_isCompleteSystem hp hx, hx, hp.npowRec_sum_smul]

/-- Polynomial functions give the usual ring homomorphism for any associative choice of powers. -/
theorem spectralMap_eval_eq_smevalRingHom [Pow A ℕ] [NatPowAssoc A] (g : K[X]) (x : A) :
    spectralMap K g.eval x = NatPowAssoc.smevalRingHom K x g := by
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  rw [spectralMap_eq_sum_of_isCompleteSystem hp hx, hx, hp.smevalRingHom_sum_smul]

/-- Evaluation of a polynomial with the recursive Jordan powers. -/
theorem spectralMap_eval (g : K[X]) (x : A) :
    let _ : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
    spectralMap K g.eval x = g.smeval x := by
  intro _
  have : NatPowAssoc A := natPowAssoc (nsmul_right_injective two_ne_zero)
  rw [spectralMap_eval_eq_smevalRingHom, NatPowAssoc.smevalRingHom_apply]

/-- Scaling the argument multiplies the input of the scalar function. -/
theorem spectralMap_apply_smul (f : K → K) (c : K) (x : A) :
    spectralMap K f (c • x) = spectralMap K (fun t ↦ f (c * t)) x := by
  have h : spectralMap K (c • id) x = c • x := by rw [spectralMap_smul, spectralMap_id]
  rw [← h, ← spectralMap_comp]
  simp only [Function.comp_def, Pi.smul_apply, id_eq, smul_eq_mul]

/-- The image of the calculus is exactly the algebra of one element. -/
theorem range_spectralMap (x : A) :
    Set.range (fun f ↦ spectralMap K f x) = Submodule.span K (Set.range fun n ↦ npowRec n x) := by
  classical
  let : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
  have : NatPowAssoc A := natPowAssoc (nsmul_right_injective two_ne_zero)
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    exact spectralMap_mem_span_range_npowRec f x
  · intro y hy
    obtain ⟨g, rfl⟩ := (NatPowAssoc.range_smevalRingHom (R := K) x).symm.subset hy
    exact ⟨g.eval, spectralMap_eval_eq_smevalRingHom g x⟩

section Map

variable {B F : Type*} [NonAssocCommRing B] [Module K B] [SMulCommClass K B B]
  [IsCommJordan B] [Module.Finite K B] [IsFormallyReal B] [FunLike F A B]
  [NonUnitalRingHomClass F A B] [MulActionHomClass F K A B]

/-- For a possibly nonunital Jordan homomorphism, the missing summand is the value at zero
times the complementary idempotent. -/
theorem spectralMap_map (φ : F) (f : K → K) (x : A) :
    spectralMap K f (φ x) = φ (spectralMap K f x) + f 0 • (1 - φ 1) := by
  classical
  let : Pow A ℕ := ⟨fun y n ↦ npowRec n y⟩
  let : Pow B ℕ := ⟨fun y n ↦ npowRec n y⟩
  have : NatPowAssoc A := natPowAssoc (nsmul_right_injective two_ne_zero)
  have : NatPowAssoc B := natPowAssoc (nsmul_right_injective two_ne_zero)
  let s := insert 0 (spectralEigenvalues K x ∪ spectralEigenvalues K (φ x))
  let p := Lagrange.interpolate s id f
  have he (t) (ht : t ∈ s) : p.eval t = f t :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hA : spectralMap K p.eval x = spectralMap K f x :=
    spectralMap_eq_iff.mpr fun t ht ↦ he t (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))
  have hB : spectralMap K p.eval (φ x) = spectralMap K f (φ x) :=
    spectralMap_eq_iff.mpr fun t ht ↦ he t (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
  rw [← hA, ← hB, ← he 0 (Finset.mem_insert_self _ _),
    spectralMap_eval_eq_smevalRingHom, spectralMap_eval_eq_smevalRingHom]
  have hz : (1 - φ 1) * φ x = 0 := by rw [sub_mul, one_mul, ← map_mul, one_mul, sub_self]
  induction p using Polynomial.induction_on with
  | C c => simp [smul_sub]
  | add p q hp hq => simp only [map_add, hp, hq, eval_add, add_smul, add_add_add_comm]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    simp only [map_mul, NatPowAssoc.smevalRingHom_X, ih, add_mul, smul_mul_assoc, hz, smul_zero,
      add_zero, eval_mul, eval_X, mul_zero, zero_smul]

/-- Unital Jordan homomorphisms commute with every scalar function. -/
theorem map_spectralMap (φ : F) (h1 : φ 1 = 1) (f : K → K) (x : A) :
    φ (spectralMap K f x) = spectralMap K f (φ x) := by
  simp [spectralMap_map, h1]

end Map

end Calculus

/-! ## Inversion -/

section JordanInv

section

variable [NeZero (2 : K)]

variable (K) in
/-- The spectral inverse takes the reciprocal on the nonzero spectrum and fixes zero. -/
noncomputable def jordanInv (x : A) : A := spectralMap K Inv.inv x

/-- Inversion is the functional calculus of the total reciprocal function. -/
theorem jordanInv_def (x : A) : jordanInv K x = spectralMap K Inv.inv x := (rfl)

/-- Inversion takes reciprocals in any complete-system representation. -/
theorem jordanInv_eq_sum_of_isCompleteSystem {ι : Type*} [Fintype ι] {p : ι → A} {a : ι → K}
    (hp : IsCompleteSystem p) {x : A} (hx : x = ∑ i, a i • p i) :
    jordanInv K x = ∑ i, (a i)⁻¹ • p i := by
  rw [jordanInv_def, spectralMap_eq_sum_of_isCompleteSystem hp hx]

/-- The spectral inverse lies in the algebra generated by its argument. -/
theorem jordanInv_mem_span_range_npowRec (x : A) :
    jordanInv K x ∈ Submodule.span K (Set.range fun n ↦ npowRec n x) := by
  rw [jordanInv_def]
  exact spectralMap_mem_span_range_npowRec _ _

@[simp]
theorem jordanInv_zero : jordanInv K (0 : A) = 0 := by simp [jordanInv_def]

@[simp]
theorem jordanInv_one : jordanInv K (1 : A) = 1 := by simp [jordanInv_def]

/-- The inverse operator commutes with multiplication by the original element. -/
theorem commute_mulLeft_jordanInv (x : A) :
    Commute (LinearMap.mulLeft K (jordanInv K x)) (LinearMap.mulLeft K x) := by
  rw [jordanInv_def]
  exact commute_mulLeft_spectralMap_self Inv.inv x

end

variable [IsRealClosed K] [Module.Finite K A] [IsFormallyReal A]

/-- Scaling commutes with inversion after inverting the scalar, including zero. -/
theorem jordanInv_smul (c : K) (x : A) : jordanInv K (c • x) = c⁻¹ • jordanInv K x := by
  rw [jordanInv_def, jordanInv_def, spectralMap_apply_smul, ← spectralMap_smul]
  exact spectralMap_eq_iff.mpr fun t _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_inv]

/-- Spectral inversion is an involution, also at singular elements. -/
@[simp]
theorem jordanInv_jordanInv (x : A) : jordanInv K (jordanInv K x) = x := by
  rw [jordanInv_def, jordanInv_def, ← spectralMap_comp, inv_comp_inv, spectralMap_id]

/-- Quadratic cancellation holds even at singular elements. -/
@[simp]
theorem mul_self_mul_jordanInv (x : A) : x * x * jordanInv K x = x := by
  have h : spectralMap K (id * id * Inv.inv) x = spectralMap K id x :=
    spectralMap_eq_iff.mpr fun t _ ↦ mul_self_mul_inv t
  simpa only [spectralMap_mul, spectralMap_id, jordanInv_def] using h

/-- The dual quadratic cancellation law. -/
@[simp]
theorem mul_jordanInv_mul_self (x : A) :
    x * (jordanInv K x * jordanInv K x) = jordanInv K x := by
  rw [mul_comm]
  simpa only [jordanInv_jordanInv] using mul_self_mul_jordanInv (K := K) (jordanInv K x)

/-- Away from zero in the spectrum the spectral inverse multiplies back to the unit. -/
theorem mul_jordanInv_eq_one {x : A} (hx : ∀ μ ∈ spectralEigenvalues K x, μ ≠ 0) :
    x * jordanInv K x = 1 := by
  have h : spectralMap K (id * Inv.inv) x = spectralMap K 1 x :=
    spectralMap_eq_iff.mpr fun t ht ↦ mul_inv_cancel₀ (hx t ht)
  simpa only [spectralMap_mul, spectralMap_id, spectralMap_one, jordanInv_def] using h

/-- Jordan homomorphisms preserve the spectral inverse, even without preserving the unit. -/
theorem map_jordanInv {B F : Type*} [NonAssocCommRing B] [Module K B] [SMulCommClass K B B]
    [IsCommJordan B] [Module.Finite K B] [IsFormallyReal B] [FunLike F A B]
    [NonUnitalRingHomClass F A B] [MulActionHomClass F K A B]
    (φ : F) (x : A) : φ (jordanInv K x) = jordanInv K (φ x) := by
  simp [jordanInv_def, spectralMap_map]

/-- Even the single equation `x * y = 1` rules out zero in the spectrum of `x`. -/
theorem zero_notMem_spectralEigenvalues_of_mul_eq_one {x y : A} (hxy : x * y = 1) :
    (0 : K) ∉ spectralEigenvalues K x := by
  intro h0
  obtain ⟨_, p, a, hp, -, hx⟩ := spectralResolution K x
  obtain ⟨i, hi⟩ := (mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx).mp h0
  have he := (hp.isIdempotentElem i).eq
  have hpx : p i * x = 0 := by rw [hx, hp.mul_sum_smul, hi, zero_smul]
  have h2 : IsSMulRegular A (2 : ℕ) := nsmul_right_injective two_ne_zero
  have hc := mul_left_comm_of_mul_eq_self_or_zero h2 he (Or.inr hpx)
  -- The linearized identity forces x * (pᵢ * (pᵢ * y)) = 0, but commutation gives pᵢ.
  have h := mul_mul_mul_sub_add_add_eq_zero h2 x (p i) y (p i)
  apply hp.nonzero i
  simpa [mul_comm y x, mul_comm (p i * y) (p i), mul_comm x (p i), hpx, hxy, he, ← hc] using h

/-- **Uniqueness of the Jordan inverse.** Both product equations identify the spectral inverse. -/
theorem eq_jordanInv_of_mul_eq_one_of_mul_self_mul_eq {x y : A} (h1 : x * y = 1)
    (h2 : x * x * y = x) : y = jordanInv K x := by
  have hn : ∀ μ ∈ spectralEigenvalues K x, μ ≠ 0 := fun _ h e ↦
    zero_notMem_spectralEigenvalues_of_mul_eq_one h1 (e ▸ h)
  let z := jordanInv K x
  have hz : x * z = 1 := mul_jordanInv_eq_one hn
  -- The two commutators involving x * y vanish since x * y is the unit.
  have hc (w : A) : y * (x * x * w) = x * x * (y * w) := by
    have h := mul_mul_mul_sub_add_add_eq_zero (nsmul_right_injective two_ne_zero) x x y w
    simpa only [mul_comm y x, h1, one_mul, sub_self, zero_add, sub_eq_zero] using h
  have hr : IsSMulRegular A (2 : ℕ) := nsmul_right_injective two_ne_zero
  have hx2 : x * x ∈ Submodule.span K (Set.range fun n ↦ npowRec n x) :=
    Submodule.subset_span ⟨2, by simp [npowRec]⟩
  have hm : z ∈ Submodule.span K (Set.range fun n ↦ npowRec n x) :=
    jordanInv_mem_span_range_npowRec x
  have hz2 : x * x * (z * z) = 1 := by
    have hx : x * x * z = x := mul_self_mul_jordanInv x
    rw [mul_left_comm_of_mem_span_range_npowRec hr hx2 hm, hx, mul_comm, hz]
  calc
    y = y * (x * x * (z * z)) := by rw [hz2, mul_one]
    _ = x * x * (y * (z * z)) := hc _
    _ = z * z * (x * x * y) := by
      rw [mul_comm y]
      exact mul_left_comm_of_mem_span_range_npowRec hr hx2
        (mul_mem_span_range_npowRec hr hm hm) y
    _ = z := by
      rw [h2, mul_comm]
      exact mul_jordanInv_mul_self x

/-- A Jordan inverse exists exactly when no spectral coefficient vanishes. -/
theorem exists_jordanInv_iff (x : A) :
    (∃ y : A, x * y = 1 ∧ x * x * y = x) ↔ ∀ μ ∈ spectralEigenvalues K x, μ ≠ 0 := by
  constructor
  · rintro ⟨y, h1, -⟩ μ hμ e
    exact zero_notMem_spectralEigenvalues_of_mul_eq_one h1 (e ▸ hμ)
  · exact fun hx ↦ ⟨jordanInv K x, mul_jordanInv_eq_one hx, mul_self_mul_jordanInv x⟩

/-- On the nonvanishing spectrum the two Jordan inverse equations have a unique solution. -/
theorem existsUnique_jordanInv {x : A} (hx : ∀ μ ∈ spectralEigenvalues K x, μ ≠ 0) :
    ∃! y : A, x * y = 1 ∧ x * x * y = x :=
  ⟨jordanInv K x, ⟨mul_jordanInv_eq_one hx, mul_self_mul_jordanInv x⟩,
    fun _ hy ↦ eq_jordanInv_of_mul_eq_one_of_mul_self_mul_eq hy.1 hy.2⟩

end JordanInv

/-! ## Squares and principal square roots -/

section

variable [IsRealClosed K] [Module.Finite K A] [IsFormallyReal A]

/-- Squares are exactly the elements with nonnegative spectrum over an ordered real closed
field. The criterion includes the zero algebra. -/
theorem isSquare_iff_forall_mem_spectralEigenvalues_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    (x : A) : IsSquare x ↔ ∀ μ ∈ spectralEigenvalues K x, 0 ≤ μ := by
  constructor
  · rintro ⟨y, rfl⟩ μ hμ
    have h : spectralMap K (id * id) y = y * y := by rw [spectralMap_mul, spectralMap_id]
    rw [← h, mem_spectralEigenvalues_spectralMap] at hμ
    obtain ⟨t, -, rfl⟩ := hμ
    exact mul_self_nonneg t
  · intro hx
    obtain ⟨_, p, a, hp, -, he⟩ := spectralResolution K x
    have hs (i) : IsSquare (a i) := IsSquare.of_nonneg
      (hx _ ((mem_spectralEigenvalues_iff_of_isCompleteSystem hp he).mpr ⟨i, rfl⟩))
    choose b hb using fun i ↦ (hs i).exists_mul_self
    exact ⟨∑ i, b i • p i, by simp only [hp.sum_smul_mul_sum_smul, ← hb, ← he]⟩

end

section JordanSqrt

variable {J : Type*} [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J]

/-- The principal square root on the cone of squares, extended by applying `Real.sqrt`
to each eigenvalue. Negative eigenvalues contribute zero. -/
noncomputable def jordanSqrt (x : J) : J := spectralMap ℝ Real.sqrt x

/-- The real square root acts on the scalar spectrum. -/
theorem jordanSqrt_def (x : J) : jordanSqrt x = spectralMap ℝ Real.sqrt x := (rfl)

/-- Square roots can be evaluated in any complete system. -/
theorem jordanSqrt_eq_sum_of_isCompleteSystem {ι : Type*} [Fintype ι] {p : ι → J} {a : ι → ℝ}
    (hp : IsCompleteSystem p) {x : J} (hx : x = ∑ i, a i • p i) :
    jordanSqrt x = ∑ i, Real.sqrt (a i) • p i := by
  rw [jordanSqrt_def, spectralMap_eq_sum_of_isCompleteSystem hp hx]

/-- The principal square root lies in the algebra generated by its argument. -/
theorem jordanSqrt_mem_span_range_npowRec (x : J) :
    jordanSqrt x ∈ Submodule.span ℝ (Set.range fun n ↦ npowRec n x) := by
  rw [jordanSqrt_def]
  exact spectralMap_mem_span_range_npowRec _ _

@[simp]
theorem jordanSqrt_zero : jordanSqrt (0 : J) = 0 := by simp [jordanSqrt_def]

@[simp]
theorem jordanSqrt_one : jordanSqrt (1 : J) = 1 := by simp [jordanSqrt_def]

/-- Multiplication by the principal square root commutes with multiplication by its argument. -/
theorem commute_mulLeft_jordanSqrt (x : J) :
    Commute (LinearMap.mulLeft ℝ (jordanSqrt x)) (LinearMap.mulLeft ℝ x) := by
  rw [jordanSqrt_def]
  exact commute_mulLeft_spectralMap_self Real.sqrt x

variable [Module.Finite ℝ J] [IsFormallyReal J]

/-- The principal square root is homogeneous of degree one half for nonnegative scalars. -/
theorem jordanSqrt_smul {c : ℝ} (hc : 0 ≤ c) (x : J) :
    jordanSqrt (c • x) = Real.sqrt c • jordanSqrt x := by
  rw [jordanSqrt_def, jordanSqrt_def, spectralMap_apply_smul, ← spectralMap_smul]
  exact spectralMap_eq_iff.mpr fun t _ ↦ by simp [Real.sqrt_mul hc]

/-- Every eigenvalue of the principal square root is nonnegative. -/
theorem nonneg_of_mem_spectralEigenvalues_jordanSqrt (x : J) {μ : ℝ}
    (hμ : μ ∈ spectralEigenvalues ℝ (jordanSqrt x)) : 0 ≤ μ := by
  rw [jordanSqrt_def, mem_spectralEigenvalues_spectralMap] at hμ
  obtain ⟨t, -, rfl⟩ := hμ
  exact Real.sqrt_nonneg t

/-- Squaring the principal square root recovers an element with nonnegative spectrum. -/
theorem jordanSqrt_mul_jordanSqrt {x : J} (hx : ∀ μ ∈ spectralEigenvalues ℝ x, 0 ≤ μ) :
    jordanSqrt x * jordanSqrt x = x := by
  have h : spectralMap ℝ (Real.sqrt * Real.sqrt) x = spectralMap ℝ id x :=
    spectralMap_eq_iff.mpr fun μ hμ ↦ Real.mul_self_sqrt (hx μ hμ)
  simpa only [jordanSqrt_def, spectralMap_mul, spectralMap_id] using h

/-- The principal square root recovers the original factor of a square if it has
nonnegative spectrum. -/
theorem jordanSqrt_mul_self_of_nonneg {y : J} (hy : ∀ μ ∈ spectralEigenvalues ℝ y, 0 ≤ μ) :
    jordanSqrt (y * y) = y := by
  have h : spectralMap ℝ (Real.sqrt ∘ (id * id)) y = spectralMap ℝ id y :=
    spectralMap_eq_iff.mpr fun μ hμ ↦ Real.sqrt_mul_self (hy μ hμ)
  simpa only [jordanSqrt_def, spectralMap_comp, spectralMap_mul, spectralMap_id] using h

/-- **Uniqueness of the principal square root.** Every element with nonnegative spectrum
has exactly one square root with nonnegative spectrum. -/
theorem existsUnique_jordanSqrt {x : J} (hx : ∀ μ ∈ spectralEigenvalues ℝ x, 0 ≤ μ) :
    ∃! y : J, (∀ μ ∈ spectralEigenvalues ℝ y, 0 ≤ μ) ∧ y * y = x := by
  refine ⟨jordanSqrt x, ⟨fun _ h ↦ nonneg_of_mem_spectralEigenvalues_jordanSqrt x h,
    jordanSqrt_mul_jordanSqrt hx⟩, ?_⟩
  rintro y ⟨hy, rfl⟩
  exact (jordanSqrt_mul_self_of_nonneg hy).symm

/-- On the cone of squares the principal square root is the unique square factor
which itself lies in the cone. -/
theorem jordanSqrt_spec {x : J} (hx : IsSquare x) :
    IsSquare (jordanSqrt x) ∧ jordanSqrt x * jordanSqrt x = x ∧
      ∀ y : J, IsSquare y → y * y = x → y = jordanSqrt x := by
  simp only [isSquare_iff_forall_mem_spectralEigenvalues_nonneg (K := ℝ)] at hx ⊢
  refine ⟨fun _ h ↦ nonneg_of_mem_spectralEigenvalues_jordanSqrt x h,
    jordanSqrt_mul_jordanSqrt hx, ?_⟩
  rintro y hy rfl
  exact (jordanSqrt_mul_self_of_nonneg hy).symm

/-- Real Jordan homomorphisms preserve principal square roots, even without preserving the unit. -/
theorem map_jordanSqrt {B F : Type*} [NonAssocCommRing B] [Module ℝ B] [SMulCommClass ℝ B B]
    [IsCommJordan B] [Module.Finite ℝ B] [IsFormallyReal B] [FunLike F J B]
    [NonUnitalRingHomClass F J B] [MulActionHomClass F ℝ J B]
    (φ : F) (x : J) : φ (jordanSqrt x) = jordanSqrt (φ x) := by
  simp [jordanSqrt_def, spectralMap_map]

end JordanSqrt

end TauCeti.Jordan
