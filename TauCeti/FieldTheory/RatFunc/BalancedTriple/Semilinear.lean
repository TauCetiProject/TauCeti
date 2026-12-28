/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basic

import TauCeti.FieldTheory.RatFunc.BalancedTriple.Basis
import TauCeti.LinearAlgebra.Span.ScalarTower

/-!
# Balanced triples from a basis fixed by a semilinear map

Let `A₀ ⊆ K(T)` be the ring of functions regular at `T = 0` and `A_∞` the ring of functions regular
at `T = ∞`. Let `τ` be an endomorphism of `K(T)` that maps `A₀` into `A_∞`, for example `T ↦ T⁻¹`,
and let `ψ` be a `τ`-semilinear map of a vector space `V` over `K(T)`. In the theory of global bases
`ψ` is a bar involution, `L₀` is a crystal lattice, and the lattice at infinity is the `A_∞`-span of
`ψ(L₀)`. If `ψ` fixes the vectors of a basis `b` of `V`, and `Q` and `L₀` are the spans of `b` over
`K[T, T⁻¹]` and `A₀`, then this triple is balanced.

## Main results

* `TauCeti.span_integers_infty_image_span_range`: the lattice at infinity is the `A_∞`-span of `b`.
* `Module.Basis.isBalancedTriple_span_image`: the triple is balanced.
* `TauCeti.IsBalancedTriple.coe_globalBasis_mk`: in a balanced triple, the global basis map sends
  the class of `x ∈ Q ∩ L₀ ∩ L_∞` to `x`. This applies to the vectors of `b`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §2.1.
-/

public section

open _root_.Submodule

namespace TauCeti

open RationalSpecialization

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module (RatFunc K) V]

/-- Let `τ` map the functions regular at `T = 0` to functions regular at `T = ∞`, and let the
`τ`-semilinear map `ψ` fix every `v i`. Then the image under `ψ` of the span of the `v i` over the
functions regular at `T = 0` has the same span over the functions regular at `T = ∞` as the
`v i`. -/
theorem span_integers_infty_image_span_range {τ : RatFunc K →+* RatFunc K}
    (hτ : ∀ f ∈ regularSubring (0 : K), τ f ∈ (Place.infty K).integers) (ψ : V →ₛₗ[τ] V)
    {v : ι → V} (hv : ∀ i, ψ (v i) = v i) :
    span (Place.infty K).integers (ψ '' (span (regularSubring (0 : K)) (Set.range v) : Set V)) =
      span (Place.infty K).integers (Set.range v) := by
  let σ : regularSubring (0 : K) →+* (Place.infty K).integers :=
    (τ.comp (regularSubring (0 : K)).subtype).codRestrict _ fun f => hτ f f.property
  let ψ' : V →ₛₗ[σ] V :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun f x => ψ.map_smulₛₗ (f : RatFunc K) x }
  have h := span_image_span (S := (Place.infty K).integers) ψ' (Set.range v)
  rw [← Set.range_comp] at h
  exact h.trans (congrArg (fun w => span _ (Set.range w)) (funext hv))

variable [Module K V] [IsScalarTower K (RatFunc K) V]

/-- **A basis fixed by a semilinear map gives a balanced triple.** Let `τ` map the functions regular
at `T = 0` to functions regular at `T = ∞`, and let the `τ`-semilinear map `ψ` fix the vectors of
the basis `b`. Then the spans of `b` over the Laurent polynomials and over the functions regular at
`T = 0`, with the span over the functions regular at `T = ∞` of the image of the latter under `ψ`,
form a balanced triple. -/
theorem _root_.Module.Basis.isBalancedTriple_span_image (b : Module.Basis ι (RatFunc K) V)
    {τ : RatFunc K →+* RatFunc K}
    (hτ : ∀ f ∈ regularSubring (0 : K), τ f ∈ (Place.infty K).integers) (ψ : V →ₛₗ[τ] V)
    (hψ : ∀ i, ψ (b i) = b i) :
    IsBalancedTriple (span (laurentToRatFunc K).range (Set.range b))
      (span (regularSubring (0 : K)) (Set.range b))
      (span (Place.infty K).integers
        (ψ '' (span (regularSubring (0 : K)) (Set.range b) : Set V))) := by
  rw [span_integers_infty_image_span_range hτ ψ hψ]
  exact b.isBalancedTriple_span_range

/-- In a balanced triple, the global basis map sends the class of `x ∈ Q ∩ L₀ ∩ L_∞` to `x`. -/
theorem IsBalancedTriple.coe_globalBasis_mk {Q : Submodule (laurentToRatFunc K).range V}
    {L₀ : Submodule (regularSubring (0 : K)) V} {L_inf : Submodule (Place.infty K).integers V}
    (h : IsBalancedTriple Q L₀ L_inf) {x : V} (hQ : x ∈ Q) (h₀ : x ∈ L₀) (h_inf : x ∈ L_inf) :
    (h.globalBasis (Submodule.Quotient.mk ⟨x, h₀⟩) : V) = x := by
  have hx : x ∈ latticeSections Q L₀ L_inf := mem_latticeSections.2 ⟨hQ, h₀, h_inf⟩
  have h1 := congrArg Subtype.val (h.globalBasis_latticeSectionsToZeroLattice ⟨x, hx⟩)
  rw [latticeSectionsToZeroLattice_apply] at h1
  have h2 : latticeSectionsInclZeroLattice Q L₀ L_inf ⟨x, hx⟩ = ⟨x, h₀⟩ :=
    Subtype.ext (coe_latticeSectionsInclZeroLattice Q L₀ L_inf _)
  rwa [h2] at h1

end TauCeti
