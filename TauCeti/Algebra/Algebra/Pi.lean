/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: `Pi.evalAlgHom` and `AlgHom.eq_piEvalAlgHom` both occur in the statements below.
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.RingTheory.Idempotents.Combination
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The algebra homomorphisms out of a finite power of the base ring

Let `R` be a nontrivial commutative semiring without zero divisors and `ι` a finite index type.
Mathlib's `AlgHom.eq_piEvalAlgHom` says that every `R`-algebra homomorphism `(ι → R) →ₐ[R] R` is a
coordinate evaluation `Pi.evalAlgHom R _ s`. Distinct coordinates give distinct evaluations, since
they disagree on `Pi.single s 1`, so the evaluations enumerate those homomorphisms **without
repetition**: `Pi.evalAlgHomEquiv` packages that as an equivalence `ι ≃ ((ι → R) →ₐ[R] R)`.
More generally, `AlgHom.sigmaEquivPi` identifies algebra maps from a finite product into a
nontrivial semiring without zero divisors with maps from one factor, precomposed with its
projection, so a sum over the maps from a finite product splits along the factors
(`AlgHom.finsum_apply_pi`).

The injectivity half, `Pi.evalAlgHom_injective`, is what Mathlib does not record, and it is what
makes the equivalence useful for counting: a split commutative algebra has exactly as many
characters as it has factors. The Burnside--Dixon--Schneider algorithm consumes it in that form, to
count the central characters of a group algebra whose centre has been split into coordinates.

For any algebra over a field, `AlgHom.surjective_pi_of_injective` supplies finite
interpolation at distinct augmentations, without commutativity or finite generation. It follows
from Mathlib's `linearIndependent_monoidHom` (Dedekind independence) and
`span_flip_eq_top_iff_linearIndependent` (finite duality). This supplies polynomial interpolation
on finite Weyl orbits for the Harish-Chandra central-character theorem.

Over any nontrivial commutative semiring, an algebra map `φ : (ι → T) →ₐ[T] (κ → T)` whose matrix
entries `φ (Pi.single i 1) j` are all `0` or `1` is induced by a map of index sets `κ → ι`
(`AlgHom.exists_apply_eq_comp_of_entries`). This computes equalizers of algebra maps between split
algebras.

For a finite-dimensional algebra over a field, `TauCeti.AlgHom.pi_bijective_of_injective`
identifies evaluation at a finite family of distinct characters with the function algebra,
provided those characters separate elements. The same evaluation, at all characters, is bijective
as soon as there are at least as many characters as the dimension
(`TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card`): such an algebra is split, a finite product
of copies of the base field. This is how a finite scheme over a field with as many rational points
as its degree is shown to be étale. Over any commutative ring `A`, evaluation at sections
`sᵢ : B →ₐ[A] A` is bijective as soon as their matrix `(sᵢ(bⱼ))` on a basis `(bⱼ)` of `B` has unit
determinant (`TauCeti.AlgHom.pi_bijective_of_isUnit_det`); for a finite étale algebra or the
splitting of `R ⊗ 𝓞 L`, that determinant squares to a discriminant.

When a family of characters `χ` separates the elements of `C` and a finite family `ψ` of
characters of `D` identifies `D` with a function algebra,
`Algebra.TensorProduct.eq_of_pi_injective_of_pi_bijective` says that the products
`Algebra.TensorProduct.lift (χ i) (ψ j)` separate the elements of `C ⊗[R] D`: they are the
characters `χ i` applied to the coordinates of `C ⊗[R] D ≅ C ⊗[R] (κ → R) ≅ (κ → C)`.

A standard basis vector of `ι → A` has its coordinates in the base ring: it is the image of the
standard basis vector of `ι → R` under `algebraMap R A` (`Pi.single_one_eq_algebraMap_comp`).

The linear map `Pi.algebraMap ι R S : (ι → R) →ₗ[R] (ι → S)` applies `algebraMap R S` to each
coordinate (`TauCeti.piAlgebraMap_apply`). Mathlib's `Pi.algebraMap_apply` is instead about the
algebra map `R → (ι → A)` of the product algebra.

## Main definitions

* `AlgEquiv.mul_symm_single_one`: multiplication by a split algebra element on a coordinate
  idempotent is scalar multiplication by its coordinate.
* `AlgHom.surjective_pi_of_injective`: distinct finitely many augmentations admit arbitrary
  simultaneous values.
* `AlgHom.exists_apply_eq_comp_of_entries`: an algebra map `(ι → T) →ₐ[T] (κ → T)` whose matrix
  entries are all `0` or `1` is induced by a map `κ → ι`.
* `AlgHom.exists_eq_comp_piEvalAlgHom_of_mul_eq_zero`, `AlgHom.exists_eq_comp_piEvalAlgHom`: an
  algebra homomorphism from a finite product of algebras into an algebra without nontrivial
  idempotents, for example a domain, factors through one of the projections.
* `RingHom.exists_comp_evalRingHom_eq`: the version for homomorphisms of semirings into a nontrivial
  semiring without zero divisors.
* `AlgHom.sigmaEquivPi`: maps from a finite product into a nontrivial semiring without zero divisors
  are precisely maps from one factor, precomposed with its projection.
* `AlgHom.finsum_apply_pi`: `∑_{φ : ∏ Aᵢ → B} φ x = ∑ᵢ ∑_{σ : Aᵢ → B} σ (xᵢ)`.
* `Pi.evalAlgHom_injective`: distinct coordinates give distinct evaluation homomorphisms.
* `Pi.evalAlgHomEquiv`: the coordinates of `ι → R` are exactly the `R`-algebra homomorphisms
  `(ι → R) →ₐ[R] R`.
* `Algebra.TensorProduct.eq_of_pi_injective_of_pi_bijective`: separating characters of `C` and
  characters identifying `D` with a function algebra give separating characters of `C ⊗[R] D`.
* `TauCeti.AlgHom.pi_id_bijective_of_finrank_le_card`: a finite-dimensional algebra over a field
  with at least as many characters as its dimension is the algebra of functions on its characters.
* `AlgHom.piConvolution` convolves two algebra maps out of `G → B`. For composable points of
  the action groupoid, this operation gives their composition.
* `AlgHom.piConvolution_assoc` states associativity when `G` is a finite semigroup.
* `TauCeti.AlgHom.funLeft`: precomposition of a dependent product algebra with an index map.
* `TauCeti.AlgHom.pi_bijective_of_isUnit_det`: over any commutative ring, evaluation at sections
  whose matrix on some basis has unit determinant is bijective.
* `Pi.single_one_eq_algebraMap_comp`: a standard basis vector of `ι → A` is the image of a
  standard basis vector of `ι → R`.
-/

public section

namespace AlgEquiv

variable {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [DecidableEq ι]

/-- On a coordinate idempotent, multiplication by an element of a split algebra is scalar
multiplication by the corresponding coordinate of that element. -/
theorem mul_symm_single_one (e : A ≃ₐ[R] (ι → R)) (i : ι) (a : A) :
    a * e.symm (Pi.single i 1) = algebraMap R A (e a i) * e.symm (Pi.single i 1) := by
  apply e.injective
  simp only [map_mul, apply_symm_apply, commutes, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ← Pi.single_mul_right, mul_one]

end AlgEquiv

namespace Pi

section AlgebraMap

variable (R : Type*) {A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [DecidableEq ι]

/-- A standard basis vector of `ι → A` has its coordinates in `R`: it is the image of the standard
basis vector of `ι → R` under `algebraMap R A`. -/
theorem single_one_eq_algebraMap_comp (k : ι) :
    (Pi.single k 1 : ι → A) = algebraMap R A ∘ Pi.single k 1 := by
  ext l
  by_cases h : l = k <;> simp [h]

end AlgebraMap

variable (R ι : Type*) [CommSemiring R]

/-- Distinct coordinates give distinct evaluation homomorphisms out of a power of a nontrivial
`R`-algebra. -/
theorem evalAlgHom_injective (A : Type*) [Semiring A] [Algebra R A] [Nontrivial A] :
    Function.Injective (Pi.evalAlgHom R fun _ : ι => A) := by
  classical
  intro s t hst
  by_contra hne
  have h := DFunLike.congr_fun hst (Pi.single s 1)
  rw [evalAlgHom_apply, evalAlgHom_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (Ne.symm hne)] at h
  exact one_ne_zero h

variable [NoZeroDivisors R] [Nontrivial R] [Finite ι]

/-- **The `R`-algebra homomorphisms out of `ι → R` are the coordinate evaluations, each occurring
once.** Surjectivity is Mathlib's `AlgHom.eq_piEvalAlgHom`; injectivity holds because the
evaluations at two distinct coordinates take the values `1` and `0` on `Pi.single`. -/
noncomputable def evalAlgHomEquiv : ι ≃ ((ι → R) →ₐ[R] R) :=
  Equiv.ofBijective (Pi.evalAlgHom R fun _ => R)
    ⟨evalAlgHom_injective R ι R,
      fun φ => φ.eq_piEvalAlgHom.imp fun _ hs => hs.symm⟩

@[simp]
theorem evalAlgHomEquiv_apply (s : ι) :
    evalAlgHomEquiv R ι s = Pi.evalAlgHom R (fun _ => R) s :=
  (rfl)

end Pi

namespace AlgHom

/-- Distinct finitely many augmentations to the ground field admit arbitrary simultaneous
values: their product algebra homomorphism is surjective. -/
theorem surjective_pi_of_injective {K A ι : Type*} [Field K] [Semiring A] [Algebra K A]
    [_root_.Finite ι] (f : ι → A →ₐ[K] K) (hf : Function.Injective f) :
    Function.Surjective (AlgHom.pi f) := by
  have hli : LinearIndependent K (fun i : ι ↦ (f i : A → K)) :=
    (linearIndependent_monoidHom A K).comp
      (fun i ↦ (f i).toRingHom.toMonoidHom)
      (fun i j hij ↦ hf <| AlgHom.ext fun x ↦ congrArg (fun m : A →* K ↦ m x) hij)
  have hspan : Submodule.span K (Set.range (AlgHom.pi f).toLinearMap) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr hli
  have hr : LinearMap.range (AlgHom.pi f).toLinearMap = ⊤ := by
    simpa only [← LinearMap.coe_range, Submodule.span_eq] using hspan
  exact LinearMap.range_eq_top.mp hr

/-- An algebra map between function algebras whose matrix entries `φ (Pi.single i 1) j` are all `0`
or `1` is induced by a map of the index sets. -/
theorem exists_apply_eq_comp_of_entries {T ι κ : Type*} [CommSemiring T] [Nontrivial T]
    [_root_.Finite ι] [DecidableEq ι] (φ : (ι → T) →ₐ[T] (κ → T))
    (hφ : ∀ i j, φ (Pi.single i 1) j = 0 ∨ φ (Pi.single i 1) j = 1) :
    ∃ u : κ → ι, ∀ s j, φ s j = s (u j) := by
  have := Fintype.ofFinite ι
  have hsum (j : κ) : ∑ i, φ (Pi.single i 1) j = 1 := by
    have h1 : ∑ i, (Pi.single i 1 : ι → T) = 1 := by
      simpa using Finset.univ_sum_single (1 : ι → T)
    rw [← Finset.sum_apply, ← map_sum, h1, map_one, Pi.one_apply]
  have hone (j : κ) : ∃ i, φ (Pi.single i 1) j = 1 := by
    by_contra! h
    have h0 (i : ι) : φ (Pi.single i 1) j = 0 := (hφ i j).resolve_right (h i)
    exact one_ne_zero ((hsum j).symm.trans (by simp [h0]))
  choose u hu using hone
  refine ⟨u, fun s j ↦ ?_⟩
  have hs : s = ∑ i, s i • (Pi.single i 1 : ι → T) := by
    conv_lhs => rw [← Finset.univ_sum_single s]
    simp [← Pi.single_smul']
  have hφs : φ s j = ∑ i, s i * φ (Pi.single i 1) j := by
    conv_lhs => rw [hs]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hφs, Finset.sum_eq_single (u j) (fun i _ hi ↦ ?_) (by simp), hu j, mul_one]
  have hprod : (Pi.single i 1 : ι → T) * Pi.single (u j) 1 = 0 := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp [hi]
    · simp [Pi.single_apply, hk]
  have h0 := congrFun (congrArg φ hprod) j
  simp [hu j] at h0
  simp [h0]

/-- **The characters of a finite power are the coordinate evaluations.** If `1` is not the sum of
two nonzero elements of `R` with product `0`, every `R`-algebra homomorphism `(ι → R) →ₐ[R] R` from
a finite power of `R` is evaluation at a coordinate. The hypothesis holds when `R` has no zero
divisors, which is Mathlib's `AlgHom.eq_piEvalAlgHom`, and also when the only idempotents of `R` are
`0` and `1`. -/
theorem exists_eq_piEvalAlgHom_of_mul_eq_zero {R ι : Type*} [CommSemiring R] [Nontrivial R]
    [_root_.Finite ι] (hR : ∀ e f : R, e * f = 0 → e + f = 1 → e = 0 ∨ f = 0)
    (ψ : (ι → R) →ₐ[R] R) : ∃ i, ψ = Pi.evalAlgHom R (fun _ ↦ R) i := by
  classical
  have hentries (i : ι) : ψ (Pi.single i 1) = 0 ∨ ψ (Pi.single i 1) = 1 := by
    -- `Pi.single i 1` and its complement `Function.update 1 i 0` are orthogonal with sum `1`.
    have hadd : ψ (Pi.single i 1) + ψ (Function.update 1 i 0) = 1 := by
      rw [← map_add, ← map_one ψ]
      congr 1
      ext j
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
    have hmul : ψ (Pi.single i 1) * ψ (Function.update 1 i 0) = 0 := by
      rw [← map_mul, ← map_zero ψ]
      congr 1
      ext j
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
    exact (hR _ _ hmul hadd).imp id fun h ↦ by simpa [h] using hadd
  obtain ⟨u, hu⟩ := (AlgHom.pi fun _ : Unit ↦ ψ).exists_apply_eq_comp_of_entries
    (fun i _ ↦ hentries i)
  exact ⟨u (), AlgHom.ext fun s ↦ hu s ()⟩

/-- **An algebra homomorphism from a finite product into an algebra without nontrivial idempotents
factors through a projection.** Let `A i` be a finite family of `R`-algebras and `B` a nontrivial
`R`-algebra in which `1` is not a sum `a + b` of nonzero elements with `a * b = 0`. For a ring `B`
this means that `0` and `1` are its only idempotents. Then every `φ : (Π i, A i) →ₐ[R] B` is
`ψ ∘ Pi.evalAlgHom R A i` for some `i` and `ψ : A i →ₐ[R] B`. -/
theorem exists_eq_comp_piEvalAlgHom_of_mul_eq_zero {R ι : Type*} [CommSemiring R]
    [_root_.Finite ι] {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] {B : Type*}
    [Semiring B] [Algebra R B] [Nontrivial B]
    (hB : ∀ a b : B, a * b = 0 → a + b = 1 → a = 0 ∨ b = 0)
    (φ : (Π i, A i) →ₐ[R] B) :
    ∃ i, ∃ ψ : A i →ₐ[R] B, φ = ψ.comp (Pi.evalAlgHom R A i) := by
  classical
  have := Fintype.ofFinite ι
  have h1 := map_one φ
  rw [← Finset.univ_sum_single (1 : Π i, A i), map_sum] at h1
  simp only [Pi.one_apply] at h1
  obtain ⟨i, hi⟩ : ∃ i, φ (Pi.single i 1) ≠ 0 := by
    by_contra! h
    simp_all
  have hadd : φ (Pi.single i 1) + φ (Function.update 1 i 0) = 1 := by
    rw [← map_add, ← map_one φ]
    congr 1
    ext k
    obtain rfl | hk := eq_or_ne k i <;> simp [*]
  have h0 : φ (Function.update 1 i 0) = 0 := (hB _ _ (by
    rw [← map_mul, ← map_zero φ]
    congr 1
    ext k
    obtain rfl | hk := eq_or_ne k i <;> simp [*]) hadd).resolve_left hi
  have h3 : φ (Pi.single i 1) = 1 := by rwa [h0, add_zero] at hadd
  have h2 : ∀ j ≠ i, φ (Pi.single j 1) = 0 := by
    intro j hj
    rw [← mul_zero (φ (Pi.single j 1)), ← h0, ← map_mul]
    congr 1
    ext k
    obtain rfl | hk := eq_or_ne k i <;> simp [hj.symm, *]
  -- `φ` only sees the `i`-th coordinate: the other summands of `x` are killed by `Pi.single j 1`.
  have h4 (x : Π i, A i) : φ x = φ (Pi.single i (x i)) := by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Fintype.sum_eq_single i fun j hj ↦ ?_
    rw [← mul_one (x j), Pi.single_mul, map_mul, h2 j hj, mul_zero]
  refine ⟨i,
    { toFun a := φ (Pi.single i a)
      map_one' := h3
      map_mul' a b := by rw [Pi.single_mul, map_mul]
      map_zero' := by simp
      map_add' a b := by rw [Pi.single_add, map_add]
      commutes' r := by rw [← Pi.algebraMap_apply ι A r i, ← h4, AlgHom.commutes] },
    AlgHom.ext h4⟩

/-- **An algebra homomorphism from a finite product into a domain factors through a projection.**
For a finite family of `R`-algebras `A i` and an `R`-algebra `B` without zero divisors, every
`φ : (Π i, A i) →ₐ[R] B` is `ψ ∘ Pi.evalAlgHom R A i` for some `i` and `ψ : A i →ₐ[R] B`. This
generalises Mathlib's `AlgHom.eq_piEvalAlgHom`, the case `A i = B = R`. -/
theorem exists_eq_comp_piEvalAlgHom {R ι : Type*} [CommSemiring R] [_root_.Finite ι]
    {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] {B : Type*} [Semiring B]
    [Algebra R B] [NoZeroDivisors B] [Nontrivial B] (φ : (Π i, A i) →ₐ[R] B) :
    ∃ i, ∃ ψ : A i →ₐ[R] B, φ = ψ.comp (Pi.evalAlgHom R A i) :=
  exists_eq_comp_piEvalAlgHom_of_mul_eq_zero (fun _ _ h _ ↦ eq_zero_or_eq_zero_of_mul_eq_zero h) φ

/-- Maps from a finite product into a nontrivial domain are precisely maps from one factor,
precomposed with the corresponding projection. This includes the empty product, which has no
maps to a nontrivial domain. -/
noncomputable def sigmaEquivPi {R ι : Type*} [CommSemiring R] [_root_.Finite ι]
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (B : Type*) [Semiring B] [Algebra R B] [NoZeroDivisors B] [Nontrivial B] :
    (Σ i, A i →ₐ[R] B) ≃ ((Π i, A i) →ₐ[R] B) := by
  classical
  refine Equiv.ofBijective (fun f ↦ f.2.comp (Pi.evalAlgHom R A f.1)) ⟨?_, ?_⟩
  · rintro ⟨i, φ⟩ ⟨j, ψ⟩ h
    have hij : i = j := by
      by_contra hne
      have := DFunLike.congr_fun h (Pi.single i 1)
      simp [Ne.symm hne] at this
    subst j
    congr 1
    ext a
    have := DFunLike.congr_fun h (Pi.single i a)
    simpa using this
  · intro φ
    obtain ⟨i, ψ, rfl⟩ := φ.exists_eq_comp_piEvalAlgHom
    exact ⟨⟨i, ψ⟩, rfl⟩

/-- The factor-map equivalence is composition with coordinate evaluation. -/
@[simp]
theorem sigmaEquivPi_apply {R ι : Type*} [CommSemiring R] [_root_.Finite ι]
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (B : Type*) [Semiring B] [Algebra R B] [NoZeroDivisors B] [Nontrivial B]
    (i : ι) (φ : A i →ₐ[R] B) :
    sigmaEquivPi A B ⟨i, φ⟩ = φ.comp (Pi.evalAlgHom R A i) :=
  (rfl)

/-- **Sums over the maps from a finite product.** The sum of `φ x` over the algebra maps `φ` from a
finite product into a semiring without zero divisors splits along the factors:
`∑_{φ : ∏ Aᵢ → B} φ x = ∑ᵢ ∑_{σ : Aᵢ → B} σ (xᵢ)`. -/
theorem finsum_apply_pi {R ι : Type*} [CommSemiring R] [_root_.Finite ι]
    {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (B : Type*) [Semiring B] [Algebra R B] [NoZeroDivisors B]
    [∀ i, _root_.Finite (A i →ₐ[R] B)] (x : Π i, A i) :
    ∑ᶠ φ : (Π i, A i) →ₐ[R] B, φ x = ∑ᶠ i, ∑ᶠ σ : A i →ₐ[R] B, σ (x i) := by
  -- Over the zero ring both sides vanish.
  cases subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  have := Fintype.ofFinite ι
  have (i : ι) := Fintype.ofFinite (A i →ₐ[R] B)
  rw [← finsum_comp_equiv (sigmaEquivPi A B), finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  simp [finsum_eq_sum_of_fintype]

end AlgHom

/-- A homomorphism from a finite product of semirings to a nontrivial semiring without zero divisors
factors through one of the projections. This is `AlgHom.exists_eq_comp_piEvalAlgHom` for
homomorphisms of semirings. -/
theorem RingHom.exists_comp_evalRingHom_eq {ι : Type*} [_root_.Finite ι] {B : ι → Type*}
    [∀ i, Semiring (B i)] {D : Type*} [Semiring D] [NoZeroDivisors D] [Nontrivial D]
    (g : (Π i, B i) →+* D) :
    ∃ (i : ι) (h : B i →+* D), h.comp (Pi.evalRingHom B i) = g := by
  obtain ⟨i, ψ, h⟩ := g.toNatAlgHom.exists_eq_comp_piEvalAlgHom
  exact ⟨i, ψ, RingHom.ext fun x ↦ (AlgHom.congr_fun h x).symm⟩

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R C D ι κ : Type*} [CommSemiring R] [Semiring C] [Algebra R C] [Semiring D]
  [Algebra R D] [_root_.Finite κ]

/-- If a family of characters `χ` separates the elements of `C` and a finite family `ψ` of
characters of `D` identifies `D` with the function algebra `κ → R`, then the characters
`lift (χ i) (ψ j)` separate the elements of `C ⊗[R] D`: through
`C ⊗[R] D ≅ C ⊗[R] (κ → R) ≅ (κ → C)` they are the characters `χ i` applied to the
coordinates. -/
theorem eq_of_pi_injective_of_pi_bijective {χ : ι → C →ₐ[R] R} {ψ : κ → D →ₐ[R] R}
    (hχ : Function.Injective (AlgHom.pi χ)) (hψ : Function.Bijective (AlgHom.pi ψ))
    {x y : C ⊗[R] D}
    (h : ∀ i j,
      lift (χ i) (ψ j) (fun _ _ ↦ .all _ _) x = lift (χ i) (ψ j) (fun _ _ ↦ .all _ _) y) :
    x = y := by
  classical
  have := Fintype.ofFinite κ
  let F := (_root_.TensorProduct.congr (LinearEquiv.refl R C)
    (AlgEquiv.ofBijective _ hψ).toLinearEquiv).trans
      (_root_.TensorProduct.piScalarRight R R C κ)
  have hF (z : C ⊗[R] D) (i : ι) (j : κ) :
      χ i (F z j) = lift (χ i) (ψ j) (fun _ _ ↦ .all _ _) z := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul c d => simp [F, _root_.TensorProduct.piScalarRightHom_tmul, mul_comm]
    | add z z' hz hz' =>
        simp only [map_add, Pi.add_apply] at hz hz' ⊢
        rw [hz, hz']
  exact F.injective <| funext fun j ↦ hχ <| funext fun i ↦ by
    rw [_root_.AlgHom.pi_apply, _root_.AlgHom.pi_apply, hF, hF, h]

end Algebra.TensorProduct

namespace TauCeti

section PiAlgebraMap

variable {κ R : Type*} (S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]

/-- `Pi.algebraMap` applies `algebraMap` coordinatewise. -/
@[simp]
theorem piAlgebraMap_apply (x : κ → R) (j : κ) :
    Pi.algebraMap κ R S x j = algebraMap R S (x j) :=
  rfl

end PiAlgebraMap

section IsUnitDet

variable {A B ι : Type*} [CommRing A] [Semiring B] [Algebra A B] [Fintype ι] [DecidableEq ι]

/-- Evaluation at a family of sections `sᵢ : B →ₐ[A] A` is bijective when, for a basis `(bⱼ)` of
`B` indexed by the same type, the evaluation matrix `(sᵢ(bⱼ))` has unit determinant: in that basis
and the coordinate basis of `ι → A`, evaluation is the invertible matrix `(sᵢ(bⱼ))`. -/
theorem AlgHom.pi_bijective_of_isUnit_det {s : ι → B →ₐ[A] A} (b : Module.Basis ι A B)
    (h : IsUnit (Matrix.of fun i j ↦ s i (b j)).det) : Function.Bijective (AlgHom.pi s) := by
  let e := b.equivFun.trans (Matrix.toLinearEquiv (Pi.basisFun A ι) _ h)
  have he (x : B) : e x = AlgHom.pi s x := by
    ext i
    simp only [e, LinearEquiv.trans_apply, Matrix.toLinearEquiv_apply,
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      Module.Basis.equivFun_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      _root_.AlgHom.pi_apply]
    simpa [map_smul, Algebra.smul_def, mul_comm] using congrArg (s i) (b.sum_repr x)
  exact (funext he : (e : B → ι → A) = AlgHom.pi s) ▸ e.bijective

end IsUnitDet

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A]
  [Module.Finite K A]

/-- Evaluation at distinct characters that separate elements identifies a finite-dimensional
algebra with the algebra of functions on the character index set. -/
theorem AlgHom.pi_bijective_of_injective (χ : ι → A →ₐ[K] K)
    (hχ : Function.Injective χ) (hinj : Function.Injective (AlgHom.pi χ)) :
    Function.Bijective (AlgHom.pi χ) := by
  have := Finite.of_injective χ hχ
  exact ⟨hinj, _root_.AlgHom.surjective_pi_of_injective χ hχ⟩

/-- Evaluation at an injective family of characters with at least as many indices as the
dimension of the algebra is bijective. -/
theorem AlgHom.pi_bijective_of_finrank_le_natCard (χ : ι → A →ₐ[K] K)
    (hχ : Function.Injective χ) (h : Module.finrank K A ≤ Nat.card ι) :
    Function.Bijective (AlgHom.pi χ) := by
  classical
  have : Finite ι := Finite.of_injective χ hχ
  let := Fintype.ofFinite ι
  apply OrzechProperty.bijective_of_surjective_of_finrank_le (AlgHom.pi χ).toLinearMap
    (_root_.AlgHom.surjective_pi_of_injective χ hχ)
  simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] using h

/-- **A finite-dimensional algebra with as many characters as its dimension is split.** If a
finite-dimensional algebra `A` over a field `K` has at least `finrank K A` characters
`A →ₐ[K] K`, then evaluation at all of them identifies `A` with the algebra of `K`-valued functions
on its characters. -/
theorem AlgHom.pi_id_bijective_of_finrank_le_card
    (h : Module.finrank K A ≤ Nat.card (A →ₐ[K] K)) :
    Function.Bijective (AlgHom.pi fun χ : A →ₐ[K] K ↦ χ) :=
  AlgHom.pi_bijective_of_finrank_le_natCard id Function.injective_id h

section FunLeft

variable (R : Type*) {ι : Type*} (A : ι → Type*) [CommSemiring R]
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] {ι' : Type*}

/-- Precomposition with an index map `f : ι' → ι` as an `R`-algebra homomorphism
`(Π i, A i) →ₐ[R] (Π j, A (f j))`. -/
def AlgHom.funLeft (f : ι' → ι) : (Π i, A i) →ₐ[R] (Π j, A (f j)) :=
  AlgHom.pi (fun j ↦ Pi.evalAlgHom R A (f j))

variable {R A}

/-- Precomposition with `f` evaluates at `j` as evaluation at `f j`. -/
@[simp]
theorem AlgHom.funLeft_apply (f : ι' → ι) (g : Π i, A i) (j : ι') :
    AlgHom.funLeft R A f g j = g (f j) := by
  rfl

/-- Precomposition with the identity map is the identity algebra homomorphism. -/
@[simp]
theorem AlgHom.funLeft_id :
    AlgHom.funLeft R A (_root_.id : ι → ι) = _root_.AlgHom.id R (Π i, A i) := by
  ext
  simp

/-- Precomposition reverses composition of index maps. -/
theorem AlgHom.funLeft_comp {ι'' : Type*} (f₁ : ι' → ι) (f₂ : ι'' → ι') :
    AlgHom.funLeft R A (f₁ ∘ f₂) =
      (AlgHom.funLeft R (fun j ↦ A (f₁ j)) f₂).comp (AlgHom.funLeft R A f₁) := by
  ext
  simp

end FunLeft

end TauCeti

namespace AlgHom

variable {k B R G : Type*} [CommSemiring k] [CommSemiring B] [CommSemiring R] [Algebra k B]
  [Algebra k R] [Fintype G] [DecidableEq G] (u v : (G → B) →ₐ[k] R)

section Mul

variable [Mul G]

/-- Convolution of two algebra maps on functions on a finite type with multiplication.
For each `h`, evaluate `u` on the right translate by `h`. The idempotents of `v` select the
resulting coordinates. The two maps need not agree on the constants. -/
noncomputable def piConvolution : (G → B) →ₐ[k] R :=
  let he := (CompleteOrthogonalIdempotents.single fun _ : G ↦ B).map v.toRingHom
  ((he.linearCombinationAlgHom (R := R)).restrictScalars k).comp
    (AlgHom.pi fun h ↦ u.comp (TauCeti.AlgHom.funLeft k (fun _ : G ↦ B) (· * h)))

/-- Expand convolution in the coordinate idempotents of the two maps. -/
theorem piConvolution_apply (φ : G → B) :
    piConvolution u v φ =
      ∑ g : G, ∑ h : G, u (Pi.single g (φ (g * h))) * v (Pi.single h 1) := by
  let F : G → R := fun h ↦ u (TauCeti.AlgHom.funLeft k (fun _ : G ↦ B) (· * h) φ)
  have he : (AlgHom.pi fun h ↦ u.comp
      (TauCeti.AlgHom.funLeft k (fun _ : G ↦ B) (· * h))) φ = F := by
    funext h
    rw [AlgHom.pi_apply, AlgHom.comp_apply]
  simp only [piConvolution, comp_apply, he, restrictScalars_apply,
    CompleteOrthogonalIdempotents.linearCombinationAlgHom_apply, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]
  have e := Finset.univ_sum_single (TauCeti.AlgHom.funLeft k (fun _ : G ↦ B) (· * h) φ)
  simp only [TauCeti.AlgHom.funLeft_apply] at e
  rw [e]

@[simp]
theorem piConvolution_const (b : B) :
    piConvolution u v (Function.const G b) = u (Function.const G b) := by
  simp only [piConvolution_apply, Function.const_apply]
  simp only [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul]
  have e := Finset.univ_sum_single (1 : G → B)
  simp only [Pi.one_apply] at e
  rw [e, map_one, mul_one]
  exact congrArg u (Finset.univ_sum_single (Function.const G b))

end Mul

variable [Semigroup G]

/-- Convolution of algebra maps on functions on a finite semigroup is associative. -/
theorem piConvolution_assoc (t : (G → B) →ₐ[k] R) :
    piConvolution (piConvolution u v) t = piConvolution u (piConvolution v t) := by
  refine AlgHom.ext fun φ ↦ ?_
  simp only [piConvolution_apply]
  -- Both sides are the sum over all triples `(a, b, c)`, labelled by `φ (a * b * c)`.
  trans ∑ a : G, ∑ b : G, ∑ c : G,
    u (Pi.single a (φ (a * b * c))) * v (Pi.single b 1) * t (Pi.single c 1)
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ c : G, ∑ a : G, ∑ b : G,
      u (Pi.single a (φ (a * b * c))) * v (Pi.single b 1) * t (Pi.single c 1)
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [← Finset.sum_mul, ← map_sum]
      have collapse := congrArg (AddMonoidHom.single (fun _ : G ↦ B) a)
        (Fintype.sum_pi_single (a * b) (fun g ↦ φ (g * c)))
      simp only [map_sum, AddMonoidHom.single_apply] at collapse
      rw [collapse]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (b * c)]
    · rw [Pi.single_eq_same, _root_.mul_assoc a b c, _root_.mul_assoc]
    · intro g _ hg
      simp [hg.symm]
    · simp

end AlgHom
