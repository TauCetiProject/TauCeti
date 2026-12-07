/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Serre

/-!
# The quantized enveloping algebra defined by Lusztig's radical

Given a Cartan datum `D` and a parameter `q` in a field, take the full torus and mixed relations
and impose the vanishing of the radical of Lusztig's form in both halves. Both copies of the half
algebra and the group algebra of the full torus have canonical maps into
`TauCeti.QuantizedEnvelopingAlgebra.RadicalQuotient`. Homomorphisms out of the radical presentation
are determined by their values on `Eᵢ`, `Fᵢ`, and `K_y` (`RadicalQuotient.hom_ext`).

When the factorials of the Serre lengths are nonzero, the Serre elements belong to the radical.
The Drinfeld–Jimbo presentation therefore maps onto the radical presentation, by the identity
assignment on generators.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.
-/

public section

noncomputable section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
variable (D : CartanDatum ι X Y) (q : K)

/-- Lusztig's presentation with the pairing radical as the relation ideal in each half. -/
abbrev RadicalQuotient := Presentation D q (halfRadical (cartanBraiding D q) : Set _)

namespace RadicalQuotient

/-- The quotient map imposing the positive and negative radical relations. -/
abbrev ofWithoutSerre : WithoutSerre D q →ₐ[K] RadicalQuotient D q :=
  Presentation.ofWithoutSerre D q _

/-- The raising generator `Eᵢ` in the radical presentation. -/
abbrev e (i : ι) : RadicalQuotient D q := Presentation.e D q _ i

/-- The lowering generator `Fᵢ` in the radical presentation. -/
abbrev f (i : ι) : RadicalQuotient D q := Presentation.f D q _ i

/-- The toral generator `K_y` in the radical presentation. -/
abbrev k (y : Y) : RadicalQuotient D q := Presentation.k D q _ y

/-- The algebra homomorphism from Lusztig's half sending the simple generators to the `Eᵢ`. -/
def positiveHalf : Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[K] RadicalQuotient D q :=
  halfLift _ _ ((ofWithoutSerre D q).comp (WithoutSerre.positiveAlgHom D q))
    fun _ hx => Presentation.ofWithoutSerre_positiveAlgHom_eq_zero hx

/-- The algebra homomorphism from Lusztig's half sending the simple generators to the `Fᵢ`. -/
def negativeHalf : Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[K] RadicalQuotient D q :=
  halfLift _ _ ((ofWithoutSerre D q).comp (WithoutSerre.negativeAlgHom D q))
    fun _ hx => Presentation.ofWithoutSerre_negativeAlgHom_eq_zero hx

/-- The map from the group algebra of the full torus sending its basis element at `y` to `K_y`. -/
def torusAlgHom : AddMonoidAlgebra K Y →ₐ[K] RadicalQuotient D q :=
  (ofWithoutSerre D q).comp (WithoutSerre.torusAlgHom D q)

@[simp] theorem positiveHalf_halfMk (x : FreeAlgebra K ι) :
    positiveHalf D q (halfMk _ (cartanBraiding_symm D q) x) =
      ofWithoutSerre D q (WithoutSerre.positiveAlgHom D q x) :=
  halfLift_halfMk _ _ _ _ x

@[simp] theorem negativeHalf_halfMk (x : FreeAlgebra K ι) :
    negativeHalf D q (halfMk _ (cartanBraiding_symm D q) x) =
      ofWithoutSerre D q (WithoutSerre.negativeAlgHom D q x) :=
  halfLift_halfMk _ _ _ _ x

@[simp] theorem positiveHalf_generator (i : ι) :
    positiveHalf D q (halfGenerator _ (cartanBraiding_symm D q) i) = e D q i := by
  rw [← halfMk_ι, positiveHalf_halfMk, WithoutSerre.positiveAlgHom_ι, Presentation.ofWithoutSerre_e]

@[simp] theorem negativeHalf_generator (i : ι) :
    negativeHalf D q (halfGenerator _ (cartanBraiding_symm D q) i) = f D q i := by
  rw [← halfMk_ι, negativeHalf_halfMk, WithoutSerre.negativeAlgHom_ι, Presentation.ofWithoutSerre_f]

@[simp] theorem torusAlgHom_single (y : Y) (c : K) :
    torusAlgHom D q (AddMonoidAlgebra.single y c) = c • k D q y := by
  simp [torusAlgHom]

variable {D q}

/-- Two algebra maps from the radical presentation agreeing on the raising, lowering and toral
generators are equal. -/
@[ext high]
theorem hom_ext {A : Type*} [Ring A] [Algebra K A]
    {φ ψ : RadicalQuotient D q →ₐ[K] A}
    (he : ∀ i, φ (e D q i) = ψ (e D q i)) (hf : ∀ i, φ (f D q i) = ψ (f D q i))
    (hk : ∀ y, φ (k D q y) = ψ (k D q y)) : φ = ψ := by
  have h : φ.comp (ofWithoutSerre D q) = ψ.comp (ofWithoutSerre D q) :=
    WithoutSerre.hom_ext (by simpa using he) (by simpa using hf) (by simpa using hk)
  exact Presentation.hom_ext h

variable (D q)

section Serre

variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-- The comparison from the Drinfeld–Jimbo presentation to the radical presentation. -/
def ofSerre : QuantizedEnvelopingAlgebra D q →ₐ[K] RadicalQuotient D q :=
  QuantizedEnvelopingAlgebra.lift
    { toGeneratorTuple := WithoutSerre.liftEquiv (ofWithoutSerre D q)
      serre_e := fun {i j} hij => by
        rw [serreSum_congr D q (y := e D q) (by simp) (by simp)]
        exact Presentation.serreSum_e_eq_zero (serreSum_mem_halfRadical D q hij (hfac i j hij))
      serre_f := fun {i j} hij => by
        rw [serreSum_congr D q (y := f D q) (by simp) (by simp)]
        exact Presentation.serreSum_f_eq_zero (serreSum_mem_halfRadical D q hij (hfac i j hij)) }

/-- The comparison commutes with the maps from the algebra with just the torus and mixed
relations. -/
@[simp] theorem ofSerre_comp_ofWithoutSerre :
    (ofSerre D q hfac).comp (QuantizedEnvelopingAlgebra.ofWithoutSerre D q) =
      ofWithoutSerre D q := by
  simp only [ofSerre, QuantizedEnvelopingAlgebra.lift_comp_ofWithoutSerre,
    ← WithoutSerre.liftEquiv_symm_apply, Equiv.symm_apply_apply]

@[simp] theorem ofSerre_e (i : ι) :
    ofSerre D q hfac (QuantizedEnvelopingAlgebra.e D q i) = e D q i := by
  simp [ofSerre]

@[simp] theorem ofSerre_f (i : ι) :
    ofSerre D q hfac (QuantizedEnvelopingAlgebra.f D q i) = f D q i := by
  simp [ofSerre]

@[simp] theorem ofSerre_k (y : Y) :
    ofSerre D q hfac (QuantizedEnvelopingAlgebra.k D q y) = k D q y := by
  simp [ofSerre]

/-- The comparison from the Drinfeld–Jimbo presentation is surjective. -/
theorem ofSerre_surjective : Function.Surjective (ofSerre D q hfac) := by
  intro u
  obtain ⟨v, rfl⟩ := Presentation.ofWithoutSerre_surjective D q _ u
  exact ⟨QuantizedEnvelopingAlgebra.ofWithoutSerre D q v,
    DFunLike.congr_fun (ofSerre_comp_ofWithoutSerre D q hfac) v⟩

end Serre

end RadicalQuotient

end TauCeti.QuantizedEnvelopingAlgebra
