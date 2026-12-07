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
are determined by their values on `Eᵢ`, `Fᵢ`, and `K_y` (`Presentation.hom_ext_generators`).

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

section Serre

variable (hfac : ∀ i j, i ≠ j → quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)

/-- The comparison from the Drinfeld–Jimbo presentation to the radical presentation. -/
def ofSerre : QuantizedEnvelopingAlgebra D q →ₐ[K] RadicalQuotient D q := by
  refine (Presentation.map D q ?_).comp (equivPresentation D q).toAlgHom
  intro x hx
  obtain ⟨i, j, hij, rfl⟩ := mem_serreElements.mp hx
  exact TwoSidedIdeal.subset_span (serreSum_mem_halfRadical D q hij (hfac i j hij))

/-- The comparison commutes with the maps from the algebra with just the torus and mixed
relations. -/
@[simp] theorem ofSerre_comp_ofWithoutSerre :
    (ofSerre D q hfac).comp (QuantizedEnvelopingAlgebra.ofWithoutSerre D q) =
      ofWithoutSerre D q := by
  apply AlgHom.ext
  intro u
  simp only [ofSerre, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, equivPresentation_ofWithoutSerre]
  exact Presentation.map_ofWithoutSerre D q _ u

@[simp] theorem ofSerre_e (i : ι) :
    ofSerre D q hfac (QuantizedEnvelopingAlgebra.e D q i) = e D q i := by
  simp only [ofSerre, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, equivPresentation_e]
  exact Presentation.map_e D q _ i

@[simp] theorem ofSerre_f (i : ι) :
    ofSerre D q hfac (QuantizedEnvelopingAlgebra.f D q i) = f D q i := by
  simp only [ofSerre, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, equivPresentation_f]
  exact Presentation.map_f D q _ i

@[simp] theorem ofSerre_k (y : Y) :
    ofSerre D q hfac (QuantizedEnvelopingAlgebra.k D q y) = k D q y := by
  simp only [ofSerre, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, equivPresentation_k]
  exact Presentation.map_k D q _ y

/-- The comparison from the Drinfeld–Jimbo presentation is surjective. -/
theorem ofSerre_surjective : Function.Surjective (ofSerre D q hfac) :=
  (Presentation.map_surjective D q _).comp (equivPresentation D q).surjective

end Serre

end RadicalQuotient

end TauCeti.QuantizedEnvelopingAlgebra
