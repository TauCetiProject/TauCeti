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
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.Finite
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
* `AlgHom.exists_eq_comp_piEvalAlgHom`: an algebra homomorphism from a finite product of algebras
  into a domain factors through one of the projections.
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
* `TauCeti.AlgHom.funLeft`: precomposition of a dependent product algebra with an index map.
* `TauCeti.AlgHom.pi_bijective_of_isUnit_det`: over any commutative ring, evaluation at sections
  whose matrix on some basis has unit determinant is bijective.
* `Pi.single_one_eq_algebraMap_comp`: a standard basis vector of `ι → A` is the image of a
  standard basis vector of `ι → R`.
* `CompleteOrthogonalIdempotents.algHomPiEquiv`: algebra maps `(ι → R) →ₐ[R] A` from a finite
  product of copies of `R` are the same as complete orthogonal families of idempotents of `A`.
* `CompleteOrthogonalIdempotents.toAlgHomPi`: the algebra map of a complete orthogonal family.
* `CompleteOrthogonalIdempotents.eq_of_smul_eq`, `CompleteOrthogonalIdempotents.smul_sum_smul`:
  a module element is determined by its multiples by the idempotents, and `e i` cuts out the
  `i`th term of a combination with coefficients `e j`.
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


/-- **An algebra homomorphism from a finite product into a domain factors through a projection.**
For a finite family of `R`-algebras `A i` and an `R`-algebra `B` without zero divisors, every
`φ : (Π i, A i) →ₐ[R] B` is `ψ ∘ Pi.evalAlgHom R A i` for some `i` and `ψ : A i →ₐ[R] B`. This
generalises Mathlib's `AlgHom.eq_piEvalAlgHom`, the case `A i = B = R`. -/
theorem exists_eq_comp_piEvalAlgHom {R ι : Type*} [CommSemiring R] [_root_.Finite ι]
    {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] {B : Type*} [Semiring B]
    [Algebra R B] [NoZeroDivisors B] [Nontrivial B] (φ : (Π i, A i) →ₐ[R] B) :
    ∃ i, ∃ ψ : A i →ₐ[R] B, φ = ψ.comp (Pi.evalAlgHom R A i) := by
  classical
  have := Fintype.ofFinite ι
  have h1 := map_one φ
  rw [← Finset.univ_sum_single (1 : Π i, A i), map_sum] at h1
  simp only [Pi.one_apply] at h1
  obtain ⟨i, hi⟩ : ∃ i, φ (Pi.single i 1) ≠ 0 := by
    by_contra! h
    simp_all
  have h2 : ∀ j ≠ i, φ (Pi.single j 1) = 0 := by
    refine fun j hj ↦ (eq_zero_or_eq_zero_of_mul_eq_zero ?_).resolve_left hi
    rw [← map_mul]
    convert map_zero φ
    ext k
    by_cases hk : k = i
    · subst hk
      simp [hj]
    · simp [hk]
  have h3 : φ (Pi.single i 1) = 1 := by rwa [Fintype.sum_eq_single i h2] at h1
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

section CompleteOrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

variable {R A B ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Fintype ι] {e : ι → A}

variable (R) in
/-- The `R`-algebra map `(ι → R) →ₐ[R] A` that sends `a` to `∑ i, e i * algebraMap R A (a i)`,
for a complete orthogonal family of idempotents `e` of an `R`-algebra `A`.
The idempotents `e i` need not be central. -/
def toAlgHomPi (he : CompleteOrthogonalIdempotents e) : (ι → R) →ₐ[R] A where
  toFun a := ∑ i, e i * algebraMap R A (a i)
  map_one' := by simp [he.complete]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_mul' a b := by
    -- The scalars `algebraMap R A r` are central, so they move past the idempotents.
    have key (i j : ι) (r s : R) : e i * algebraMap R A r * (e j * algebraMap R A s) =
        e i * e j * algebraMap R A (r * s) := by
      rw [mul_assoc, ← mul_assoc (algebraMap R A r), Algebra.commutes r (e j), map_mul]
      simp only [mul_assoc]
    simp only [Finset.sum_mul_sum, key, Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i, (he.idem i).eq]
    · intro j _ hj
      rw [show e i * e j = 0 from he.ortho hj.symm, zero_mul]
    · simp
  commutes' r := by simp [← Finset.sum_mul, he.complete]

variable (R) in
@[simp]
theorem toAlgHomPi_apply (he : CompleteOrthogonalIdempotents e) (a : ι → R) :
    he.toAlgHomPi R a = ∑ i, e i * algebraMap R A (a i) := (rfl)

/-- Two elements of an `A`-module are equal if every idempotent of a complete orthogonal family
of `A` gives the same multiple of them. -/
theorem eq_of_smul_eq {M : Type*} [AddCommMonoid M] [Module A M]
    (he : CompleteOrthogonalIdempotents e) {v w : M} (h : ∀ i, e i • v = e i • w) : v = w :=
  calc v = (∑ i, e i) • v := by rw [he.complete, one_smul]
    _ = ∑ i, e i • v := Finset.sum_smul
    _ = ∑ i, e i • w := Finset.sum_congr rfl fun i _ => h i
    _ = w := by rw [← Finset.sum_smul, he.complete, one_smul]

/-- Multiplying a combination of the `m j` with coefficients `e j` by `e i` leaves only `m i`. -/
theorem smul_sum_smul {M : Type*} [AddCommMonoid M] [Module A M]
    (he : CompleteOrthogonalIdempotents e) (m : ι → M) (i : ι) :
    e i • ∑ j, e j • m j = e i • m i := by
  rw [Finset.smul_sum, Finset.sum_eq_single i, smul_smul, (he.idem i).eq]
  · intro j _ hj
    rw [smul_smul, show e i * e j = 0 from he.ortho hj.symm, zero_smul]
  · simp

variable (R A ι) [DecidableEq ι]

/-- Algebra maps `(ι → R) →ₐ[R] A` out of a finite product of copies of `R` correspond to complete
orthogonal families of idempotents of `A`. The family of `f` is `fun i => f (Pi.single i 1)`. -/
def algHomPiEquiv : ((ι → R) →ₐ[R] A) ≃ {e : ι → A // CompleteOrthogonalIdempotents e} where
  toFun f := ⟨fun i => f (Pi.single i 1),
    (CompleteOrthogonalIdempotents.single fun _ : ι => R).map f.toRingHom⟩
  invFun e := e.property.toAlgHomPi R
  left_inv f := by
    refine AlgHom.ext fun a => ?_
    simp only [toAlgHomPi_apply]
    conv_rhs => rw [← Finset.univ_sum_single a, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (Pi.single i (a i) : ι → R) = a i • Pi.single i 1 := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [h, map_smul, Algebra.smul_def]
    exact (Algebra.commutes _ _).symm
  right_inv e := by
    refine Subtype.ext (funext fun i => ?_)
    simp only [toAlgHomPi_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

variable {R A ι}

/-- The idempotent of `algHomPiEquiv` at `i` is the image of `Pi.single i 1`. -/
@[simp]
theorem algHomPiEquiv_apply_coe (f : (ι → R) →ₐ[R] A) (i : ι) :
    (algHomPiEquiv R A ι f).val i = f (Pi.single i 1) := (rfl)

/-- The inverse of `algHomPiEquiv` is `toAlgHomPi`. -/
@[simp]
theorem algHomPiEquiv_symm_apply (e : {e : ι → A // CompleteOrthogonalIdempotents e}) :
    (algHomPiEquiv R A ι).symm e = e.property.toAlgHomPi R := (rfl)

/-- Naturality of `algHomPiEquiv`: composing with an algebra map `g : A →ₐ[R] B` applies `g` to
each idempotent. -/
theorem algHomPiEquiv_comp_coe (g : A →ₐ[R] B) (f : (ι → R) →ₐ[R] A) :
    (algHomPiEquiv R B ι (g.comp f)).val = g ∘ (algHomPiEquiv R A ι f).val :=
  funext fun i => by simp

end CompleteOrthogonalIdempotents

end CompleteOrthogonalIdempotents
