/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.ResidueGL
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.LatticeBasis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL

/-!
# The finite-adelic lattice-basis unitary group of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes and a definite index set `κ`, and fix an index `k₀ ∈ κ`. The space is
`V = (ϱ hyperbolic planes) ⊕ X₀ ⊕ E z` with `X₀` definite of rank `k = #κ` and `h(z, z) = -N`.
Its Gram matrix in the standard basis `e₁, …, e_ϱ, x_i, z, e*₁, …, e*_ϱ` is
`splitGram ϱ (middleGram N)`; its Gram matrix in the *lattice basis*, where `x_{k₀}` is replaced by
`x'_{k₀} = x_{k₀}/(star π) + z/N`, is `splitGram ϱ (latticeMiddleGram κ k₀ N)`
(`TauCeti.latticeMiddleGram`), which is invertible over every ring containing `N`.

The **finite-adelic lattice-basis unitary group** `S.GFin k₀` is the unitary group of
`splitGram ϱ (latticeMiddleGram κ k₀ N)` over the finite adeles `𝔸ᶠ[E]`. Its integral points form
the group `S.integralLatticeGroup k₀` over the integral adeles `Ô`, and the entrywise inclusion
`Ô ⊆ 𝔸ᶠ[E]` embeds the latter into the former (`S.integralInclusion k₀`); its image is the integral
stabiliser `S.latticeStabilizer k₀`, the maximal compact level `K`. Reducing the integral entries
of an element of `K` modulo each chosen place above the two level primes gives the reduction
homomorphism `S.reduction k₀` onto the finite residue group `S.ResidueGL`, whose kernel, read inside
`S.GFin k₀`, is the principal congruence level `K(M) = S.principalLevel k₀`.

## Main definitions

* `TauCeti.SecondMoment.Filling.GFin`: the unitary group of the lattice-basis form over `𝔸ᶠ[E]`.
* `TauCeti.SecondMoment.Filling.integralLatticeGroup`: its integral points, over `Ô`.
* `TauCeti.SecondMoment.Filling.integralInclusion`,
  `TauCeti.SecondMoment.Filling.latticeStabilizer`: the embedding of the integral points into
  `GFin` and its image, the maximal compact `K`.
* `TauCeti.SecondMoment.Filling.reduction`: the reduction `K → ResidueGL` at the chosen places.
* `TauCeti.SecondMoment.Filling.principalLevel`: the principal congruence level `K(M)`.

## References

* Adapted from `New.Filling.GFin`, `New.Filling.latticeStabilizer`, `New.Filling.reduction` and
  `New.Filling.principalLevel` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Unfolding/Setup.lean`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq) (k₀ : κ)

/-- The **finite-adelic lattice-basis unitary group** `S.GFin k₀ = U(V)(𝔸ᶠ)`: the unitary group of
`splitGram ϱ (latticeMiddleGram κ k₀ N)`, the Gram matrix of `V` in the lattice basis, over the
finite adeles. -/
abbrev GFin : Subgroup (GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
  unitaryGroupOf (splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])))

/-- The **integral lattice-basis unitary group** `S.integralLatticeGroup k₀`: the unitary group of
the lattice-basis form `splitGram ϱ (latticeMiddleGram κ k₀ N)` over the integral finite adeles
`Ô = FiniteAdeleRing.integralAdeles (𝓞 E) E`. -/
abbrev integralLatticeGroup :
    Subgroup (GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)) :=
  unitaryGroupOf (splitGram ϱ (latticeMiddleGram κ k₀
    (S.N : FiniteAdeleRing.integralAdeles (𝓞 E) E)))

/-- The entrywise inclusion `Ô ⊆ 𝔸ᶠ[E]` embeds the integral lattice-basis unitary group into
`S.GFin k₀`. The lattice-basis form over `Ô` maps to the one over `𝔸ᶠ[E]`, so the base change of a
unitary matrix over `Ô` is a unitary matrix over `𝔸ᶠ[E]`. -/
def integralInclusion : S.integralLatticeGroup k₀ →* S.GFin k₀ :=
  ((FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).comp
      (S.integralLatticeGroup k₀).subtype).codRestrict (S.GFin k₀) fun g ↦ by
    have h := map_mem_unitaryGroupOf
      (f := (FiniteAdeleRing.integralAdeles (𝓞 E) E).val.toRingHom)
      (fun r ↦ coe_star_integralAdeles r) g.property
    rw [map_splitGram, map_latticeMiddleGram, map_natCast] at h
    rw [MonoidHom.comp_apply, FiniteAdeleRing.integralGL_def]
    exact h

/-- The image under `S.integralInclusion k₀` of an integral unitary matrix is its image under the
entrywise inclusion `Ô ⊆ 𝔸ᶠ[E]` (`FiniteAdeleRing.integralGL`). -/
@[simp]
theorem coe_integralInclusion (g : S.integralLatticeGroup k₀) :
    (S.integralInclusion k₀ g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)
        (g : GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)) :=
  (rfl)

/-- The inclusion of the integral lattice-basis unitary group into `S.GFin k₀` is injective: the
entrywise inclusion `Ô ⊆ 𝔸ᶠ[E]` is injective. -/
theorem integralInclusion_injective : Function.Injective (S.integralInclusion k₀) :=
  fun _a _b hab ↦
    Subtype.ext <| FiniteAdeleRing.integralGL_injective E (BesselIndex ϱ κ) <|
      congrArg (fun g : S.GFin k₀ ↦ (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])) hab

/-- The **integral stabiliser** `S.latticeStabilizer k₀ = K`, the maximal compact level: the
subgroup of `S.GFin k₀` of elements that are integral matrices with integral inverse, equivalently
the image of the integral lattice-basis unitary group under `S.integralInclusion k₀`. -/
def latticeStabilizer : Subgroup (S.GFin k₀) := (S.integralInclusion k₀).range

/-- An element of `S.GFin k₀` lies in the integral stabiliser `K` exactly when it is the image of an
integral unitary matrix under `S.integralInclusion k₀`. -/
theorem mem_latticeStabilizer_iff {g : S.GFin k₀} :
    g ∈ S.latticeStabilizer k₀ ↔ ∃ h : S.integralLatticeGroup k₀, S.integralInclusion k₀ h = g :=
  Iff.rfl

/-- The inclusion `S.integralInclusion k₀` restricts to an isomorphism from the integral
lattice-basis unitary group onto the integral stabiliser `K = S.latticeStabilizer k₀`. -/
noncomputable def latticeStabilizerEquiv :
    S.integralLatticeGroup k₀ ≃* S.latticeStabilizer k₀ :=
  MonoidHom.ofInjective (S.integralInclusion_injective k₀)

/-- The canonical lift of an element of the integral stabiliser `K` to its matrix over the integral
adeles `Ô`, the inverse of `S.integralInclusion k₀` on its image. -/
noncomputable def toIntegralMatrix :
    S.latticeStabilizer k₀ →* GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E) :=
  (S.integralLatticeGroup k₀).subtype.comp (S.latticeStabilizerEquiv k₀).symm.toMonoidHom

/-- The **reduction homomorphism** `K → ResidueGL`: at each chosen place `w` above a level prime, it
reduces the integral entries of the lift `S.toIntegralMatrix k₀` modulo `w`, through the composite
`Ô → 𝒪_w → k_w` of the integral projection and the residue map. -/
protected noncomputable def reduction : S.latticeStabilizer k₀ →* S.ResidueGL :=
  MonoidHom.pi fun i ↦ MonoidHom.pi fun w : S.chosen i ↦
    (GeneralLinearGroup.map ((IsLocalRing.residue (w.val.adicCompletionIntegers E)).comp
      (FiniteAdeleRing.integralProj E w.val))).comp (S.toIntegralMatrix k₀)

/-- The component of `S.reduction k₀ g` at a chosen place `w` above the `i`-th level prime is the
entrywise residue, modulo `w`, of the integral lift of `g`. -/
@[simp]
theorem reduction_apply (g : S.latticeStabilizer k₀) (i : Fin 2) (w : S.chosen i) :
    S.reduction k₀ g i w =
      GeneralLinearGroup.map ((IsLocalRing.residue (w.val.adicCompletionIntegers E)).comp
        (FiniteAdeleRing.integralProj E w.val)) (S.toIntegralMatrix k₀ g) :=
  (rfl)

/-- The **principal congruence level** `K(M) = S.principalLevel k₀`: the kernel of the reduction
`S.reduction k₀`, read as a subgroup of `S.GFin k₀`. It consists of the elements of `K` congruent
to the identity modulo every chosen place above the two level primes. -/
def principalLevel : Subgroup (S.GFin k₀) :=
  (S.reduction k₀).ker.map (S.latticeStabilizer k₀).subtype

end TauCeti.SecondMoment.Filling
