/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Plane
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Stages
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Twist

/-!
# The terms along a line, and Poisson's formula between them

Let `A` split a framed hermitian space `S′` over `S` along `p` and `X` split `T′` over `T` along
`q`; for `p = q = Unit` these are the splittings of `S′ = S ⊥ H` and `T′ = T ⊥ H` off one hyperbolic
plane. The space of maps `Hom(S′, T′)` (`TauCeti.FramedHermitianSpace.hom`) is split over
`Hom(S, T′)` by `A` (`TauCeti.IsotropicSplitting.homSource`) and over `Hom(S′, T)` by `X`
(`TauCeti.IsotropicSplitting.homTarget`). For an adelic `q × p` matrix `α` there are two
families of maps from the space of data of `Hom(S′, T′)` to that of `Hom(S, T)`:

* the **term along the line** `λ₊(α)`: the slice at `k_X α` of the splitting induced by `A`,
  followed by the zero term of the splitting of `Hom(S, T′)` induced by `X`;
* the **dual term along the line** `λ₋(α)`: the translate by the map `l_X α lCoord_A`, followed
  by the zero terms of the splitting induced by `X` and of the splitting of `Hom(S′, T)` induced
  by `A`.

The maps `k_X ξ kCoord_A` and `l_X ξ lCoord_A` span `q × p` hyperbolic planes in `Hom(S′, T′)`,
and `Hom(S′, T′)` splits over the orthogonal sum `H_{q × p} ⊕ Hom(S, T)` of these planes and
`Hom(S, T)` (`TauCeti.IsotropicSplitting.homPlane`). Removing the planes with `k` the second or the
first copy of `q × p` gives the two mixed models of `H_{q × p} ⊕ Hom(S, T)`, and `λ₊`, `λ₋` are the
slices of the zero term of `homPlane` in these two models. The theta expansion in each model then
gives Poisson's formula `∑_ξ θ₀(λ₊(ξ) f) = ∑_ξ θ₀(λ₋(ξ) f)`, the sums running over the rational
`q × p` matrices.

## Main definitions

* `TauCeti.IsotropicSplitting.lineTerm`, `TauCeti.IsotropicSplitting.dualLineTerm`: the two
  families of terms along the line.

## Main results

* `TauCeti.IsotropicSplitting.lineTerm_eq_slice_comp_zeroTerm`,
  `TauCeti.IsotropicSplitting.dualLineTerm_eq_slice_comp_zeroTerm`: `λ₊(α)` and `λ₋(α)` are the
  slices at `α` of the zero term of `homPlane`, for the splitting that removes the planes and for
  the one with its frames exchanged.
* `TauCeti.IsotropicSplitting.hasSum_apply_lineTerm`,
  `TauCeti.IsotropicSplitting.hasSum_apply_dualLineTerm`: both theta sums over the rational
  `q × p` matrices converge to the theta value of the zero term of `homPlane`.
* `TauCeti.IsotropicSplitting.tsum_apply_lineTerm_eq_tsum_apply_dualLineTerm`: **Poisson's
  formula along the line**, `∑_ξ θ₀(λ₊(ξ) f) = ∑_ξ θ₀(λ₋(ξ) f)`.
* `TauCeti.IsotropicSplitting.lineTerm_eq_zeroTerm_comp_homSlice`: `λ₊(α)` is the matrix slice
  at `x_{T′}⁻¹ k_X α` followed by the zero term of the splitting induced by `X`.
* `TauCeti.IsotropicSplitting.onHom_adelicLevi_smul_homTarget_lVec`: the Levi elements
  `(m_A(u, g), m_X(v, h))` move the translation of `λ₋(v* Z (u⁻¹)*)` to that of `λ₋(Z)`.
* `TauCeti.IsotropicSplitting.lineTerm_pairWeilRep_adelicLevi`,
  `TauCeti.IsotropicSplitting.dualLineTerm_pairWeilRep_adelicLevi`: **Levi equivariance**. For the
  adelic Levi elements `m_A(u, g)` and `m_X(v, h)`, applying them in `ω_{a υ_1^{|p|}, b υ_1^{|q|}}`
  and then `λ₊(α)`, respectively `λ₋(α)`, is a scalar times `ω_{a,b}(g, h) λ₊(v⁻¹ α u)`,
  respectively `ω_{a,b}(g, h) λ₋(v* α (u⁻¹)*)`; the scalar is a product of rank twists of `a`
  and `b` and of powers of the norms at `det u` and `det v`.

## References

Poisson's formula along the line is an adaptation, through the mixed models of one plane space, of
the computation of the terms along an isotropic line in the tower property of theta lifts:
S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), Theorem I.1.1, and, for
unitary groups, C. Wu, *Irreducibility of theta lifting for unitary groups*, J. Number Theory 133
(2013), Proposition 3.1.

The formalization is ported from `New.Exchange.lineTerm`, `New.Exchange.planeSplitting`,
`New.Exchange.planeModel`, `New.Exchange.lineTerm_eq_comp_zeroTerm` and
`New.Exchange.tsum_lineTerm` in `src/Lib/SiegelWeil/Tower/LineTerms.lean` of the community
Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). The source treats
one line in each space (`p = q = Unit`), indexes the two families by a boolean, fixes the theta
functionals and takes the Haar probability measures; here the frames have any rank, the two
families are separate definitions, the forms `θ` are any lattice-invariant forms or theta
functionals and the measures are any right-invariant probability measures.

The Levi equivariance is ported from `New.Exchange.lineTerm_pairWeil_levi`,
`New.Exchange.lineLevi_inv_mul_kAdelic_mul_levi`, `New.Exchange.lineLevi_inv_mul_lAdelic_mul_levi`
and the two zero term laws `New.Exchange.homTarget_zeroTerm_pairWeil_lineLevi` and
`New.Exchange.homSource_zeroTerm_pairWeil_levi` in the same file. The source acts by ideles `u`
and `c⁻¹` on the two lines, takes `a = b`, and, assuming `u = 1` or that `S` and `T` have equal
rank, combines the scalars into one factor in `x = c u`; here the Levi elements act by any
`u ∈ GL_p(𝔸)` and `v ∈ GL_q(𝔸)` on the frames, the characters `a`, `b` are independent, and the
scalar is kept as the product of the factors of `u` and of `v`, which needs no condition on the
ranks.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField LieAlgebra.Orthogonal
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram q)

/-! ### The terms along a line -/

section LineTerm

variable {Φ : CMType E} (W : WeilData Φ)

section Positive

variable (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- The **term along the line** `λ₊(α)` at an adelic `q × p` matrix `α`: the slice at `k_X α` of
the splitting of `Hom(S′, T′)` induced by `A`, followed by the zero term of the splitting of
`Hom(S, T′)` induced by `X`. The zero terms are those of the forms `θ`, `θ₁`, `θ₀` on the spaces
of data of `Hom(S′, T′)`, `Hom(S, T′)`, `Hom(S, T)` and of the measures `μ`, `μ′` on
`𝔸^{m′ × p} / E^{m′ × p}` and `𝔸^{q × n} / E^{q × n}`. -/
def lineTerm (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s) :=
  (X.homTarget S).zeroTerm W μ' θ₁ θ₀ ∘L (A.homSource T').slice W μ θ θ₁
    (adelicUncurry E m' p (X.k.map (algebraMap E _) * α.1, X.k.map (algebraMap E _) * α.2))

/-- `λ₊(α)` is the slice at `k_X α` of the splitting induced by `A`, followed by the zero term of
the splitting induced by `X`. -/
theorem lineTerm_def (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α = (X.homTarget S).zeroTerm W μ' θ₁ θ₀ ∘L
      (A.homSource T').slice W μ θ θ₁
        (adelicUncurry E m' p (X.k.map (algebraMap E _) * α.1, X.k.map (algebraMap E _) * α.2)) :=
  (rfl)

end Positive

section Negative

variable (μ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- The **dual term along the line** `λ₋(α)` at an adelic `q × p` matrix `α`: the translate by the
map `l_X α lCoord_A`, followed by the zero term of the splitting of `Hom(S′, T′)` induced by `X`
and the zero term of the splitting of `Hom(S′, T)` induced by `A`. The zero terms are those of the
forms `θ`, `θ₂`, `θ₀` on the spaces of data of `Hom(S′, T′)`, `Hom(S′, T)`, `Hom(S, T)` and of the
measures `μ`, `μ′` on `𝔸^{q × n′} / E^{q × n′}` and `𝔸^{m × p} / E^{m × p}`. -/
def dualLineTerm (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s) :=
  (A.homSource T).zeroTerm W μ' θ₂ θ₀ ∘L (X.homTarget S').slice W μ θ θ₂
    (adelicUncurry E q n' (α.1 * A.lCoord.map (algebraMap E _),
      α.2 * A.lCoord.map (algebraMap E _)))

/-- `λ₋(α)` is the slice at `α lCoord_A` of the splitting induced by `X`, that is the zero term of
the translate by `l_X α lCoord_A`, followed by the zero term of the splitting induced by `A`. -/
theorem dualLineTerm_def (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.dualLineTerm X W μ μ' θ θ₂ θ₀ α = (A.homSource T).zeroTerm W μ' θ₂ θ₀ ∘L
      (X.homTarget S').slice W μ θ θ₂ (adelicUncurry E q n' (α.1 * A.lCoord.map (algebraMap E _),
        α.2 * A.lCoord.map (algebraMap E _))) :=
  (rfl)

end Negative

end LineTerm

/-! ### The two families of terms as slices of one zero term -/

section Expansion

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
    ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range))
  (μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] [IsProbabilityMeasure μP] [μP.IsAddRightInvariant]
  [IsProbabilityMeasure μR] [μR.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  {θP : W.spaceOfData (Sum.elim (Sum.elim (1 : q × p → ℤˣ) (-1)) (pairSigns t s)) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  {νP : Measure ((((q × p ⊕ q × p) ⊕ m × n → InfiniteAdeleRing E) ×
    ((q × p ⊕ q × p) ⊕ m × n → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum (S.hom T)).rationalVectors.range)}
  [IsProbabilityMeasure νP] [νP.IsAddRightInvariant]
  (hθP : IsThetaFunctional ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum
    (S.hom T)).rationalVectors νP θP)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include hθ hθ₁ hθ₀ hθP h₄ h₇ in
/-- **The terms along the line are slices of one zero term**: `λ₊(α)` is the zero term of
`homPlane` followed by the slice at `α` of the splitting of `H_{q × p} ⊕ Hom(S, T)` that removes the
planes. Here `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under the
rational vectors of `Hom(S′, T′)`, `θ₁`, `θ₀` and `θ_P` are theta functionals of `Hom(S, T′)`,
`Hom(S, T)` and `H_{q × p} ⊕ Hom(S, T)` for right-invariant probability measures, and all zero
terms are taken against right-invariant probability measures. -/
theorem lineTerm_eq_slice_comp_zeroTerm
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α =
      (removeHyperbolic hc hε (S.hom T) (q × p)).slice W μR θP θ₀ (adelicUncurry E q p α) ∘L
        (A.homPlane X hc hε).zeroTerm W μP θ θP :=
  zeroTerm_comp_slice_eq_slice_comp_zeroTerm W μ μ' hθ h₄ h₇ hθ₁ hθ₀ μP μR hθP (A.homSource T')
    (X.homTarget S) (A.homPlane X hc hε) (removeHyperbolic hc hε (S.hom T) (q × p))
    (by
      rw [comp_ι, homPlane_ι_mul_removeHyperbolic_ι, homSource_comp_homTarget_ι])
    (A.homSource_comp_homTarget_k_gram_homPlane_comp_removeHyperbolic_k_eq_zero X hc hε)
    (homPlane_coreVec_removeHyperbolic_lVec A X hc hε α)

section Dual

variable (μ₂ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ₂' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant] [IsProbabilityMeasure μ₂']
  [μ₂'.IsAddRightInvariant] {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)

include hθ hθ₂ hθ₀ hθP h₄ h₇ in
/-- **The dual terms along the line are slices of one zero term**: `λ₋(α)` is the zero term of
`homPlane` followed by the slice at `α` of the splitting of `H_{q × p} ⊕ Hom(S, T)` that removes the
planes with its frames exchanged. Here `E` contains primitive fourth and seventh roots of unity,
`θ` is invariant under the rational vectors of `Hom(S′, T′)`, `θ₂`, `θ₀` and `θ_P` are theta
functionals of `Hom(S′, T)`, `Hom(S, T)` and `H_{q × p} ⊕ Hom(S, T)` for right-invariant
probability measures, and all zero terms are taken against right-invariant probability
measures. -/
theorem dualLineTerm_eq_slice_comp_zeroTerm
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀ α =
      (removeHyperbolic hc hε (S.hom T) (q × p)).swap.slice W μR θP θ₀ (adelicUncurry E q p α) ∘L
        (A.homPlane X hc hε).zeroTerm W μP θ θP :=
  zeroTerm_comp_slice_eq_slice_comp_zeroTerm W μ₂ μ₂' hθ h₄ h₇ hθ₂ hθ₀ μP μR hθP (X.homTarget S')
    (A.homSource T) (A.homPlane X hc hε) (removeHyperbolic hc hε (S.hom T) (q × p)).swap
    (by
      rw [comp_ι, swap_ι, homPlane_ι_mul_removeHyperbolic_ι, homTarget_comp_homSource_ι])
    (A.homTarget_comp_homSource_k_gram_homPlane_comp_swap_removeHyperbolic_k_eq_zero X hc hε)
    (by rw [swap_lVec, homPlane_coreVec_removeHyperbolic_kVec])

end Dual

end Expansion

/-! ### Poisson's formula along the line -/

section Poisson

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (μ₂ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ₂' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ']
  [μ'.IsAddRightInvariant] [IsProbabilityMeasure μ₂] [μ₂.IsAddRightInvariant]
  [IsProbabilityMeasure μ₂'] [μ₂'.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ}
  {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1)
  (μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
    ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range))
  [IsProbabilityMeasure μP] [μP.IsAddRightInvariant]
  {θP : W.spaceOfData (Sum.elim (Sum.elim (1 : q × p → ℤˣ) (-1)) (pairSigns t s)) →L[ℂ] ℂ}
  {νP : Measure ((((q × p ⊕ q × p) ⊕ m × n → InfiniteAdeleRing E) ×
    ((q × p ⊕ q × p) ⊕ m × n → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum (S.hom T)).rationalVectors.range)}
  [IsProbabilityMeasure νP] [νP.IsAddRightInvariant]
  (hθP : IsThetaFunctional ((FramedHermitianSpace.hyperbolic (q × p) hc hε).sum
    (S.hom T)).rationalVectors νP θP)

include hθ hθ₁ hθ₀ h₄ h₇ hθP in
/-- **The theta expansion of the terms along the line**: `∑_ξ θ₀(λ₊(ξ) f) = θ_P(ev_P f)`, the
sum running over the rational `q × p` matrices `ξ`, where `ev_P` is the zero term of `homPlane`
for a theta functional `θ_P` of `H_{q × p} ⊕ Hom(S, T)`. Here `E` contains primitive fourth and
seventh roots of unity, `θ` is invariant under the rational vectors of `Hom(S′, T′)`, `θ₁`, `θ₀`
and `θ_P` are theta functionals of `Hom(S, T′)`, `Hom(S, T)` and `H_{q × p} ⊕ Hom(S, T)` for
right-invariant probability measures, and all zero terms are taken against right-invariant
probability measures. -/
theorem hasSum_apply_lineTerm (f : W.spaceOfData (pairSigns t' s')) :
    HasSum (fun ξ : Matrix q p E ↦ θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f))
      (θP ((A.homPlane X hc hε).zeroTerm W μP θ θP f)) := by
  let μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (q × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μR := ⟨Measure.addHaarMeasure_self⟩
  simpa only [A.lineTerm_eq_slice_comp_zeroTerm X hc hε W μ μ' μP μR hθ hθ₁ hθ₀ hθP h₄ h₇,
    ContinuousLinearMap.comp_apply] using
    (removeHyperbolic hc hε (S.hom T) (q × p)).hasSum_apply_slice_adelicUncurry_map W μR
      hθP.isLatticeInvariant h₄ h₇ hθ₀ _

include hθ hθ₂ hθ₀ h₄ h₇ hθP in
/-- **The theta expansion of the dual terms along the line**: `∑_ξ θ₀(λ₋(ξ) f) = θ_P(ev_P f)`,
the sum running over the rational `q × p` matrices `ξ`, where `ev_P` is the zero term of
`homPlane` for a theta functional `θ_P` of `H_{q × p} ⊕ Hom(S, T)`. Here `E` contains primitive
fourth and seventh roots of unity, `θ` is invariant under the rational vectors of `Hom(S′, T′)`,
`θ₂`, `θ₀` and `θ_P` are theta functionals of `Hom(S′, T)`, `Hom(S, T)` and
`H_{q × p} ⊕ Hom(S, T)` for right-invariant probability measures, and all zero terms are taken
against right-invariant probability measures. -/
theorem hasSum_apply_dualLineTerm (f : W.spaceOfData (pairSigns t' s')) :
    HasSum (fun ξ : Matrix q p E ↦ θ₀ (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f))
      (θP ((A.homPlane X hc hε).zeroTerm W μP θ θP f)) := by
  let μR : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (q × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μR := ⟨Measure.addHaarMeasure_self⟩
  simpa only [A.dualLineTerm_eq_slice_comp_zeroTerm X hc hε W μP μR hθ hθ₀ hθP h₄ h₇ μ₂ μ₂' hθ₂,
    ContinuousLinearMap.comp_apply] using
    (removeHyperbolic hc hε (S.hom T) (q × p)).swap.hasSum_apply_slice_adelicUncurry_map W μR
      hθP.isLatticeInvariant h₄ h₇ hθ₀ _

omit [IsProbabilityMeasure μP] [μP.IsAddRightInvariant] in
include hθ hθ₁ hθ₂ hθ₀ h₄ h₇ in
/-- **Poisson's formula along the line**: the theta values of the terms `λ₊(ξ) f` and of the dual
terms `λ₋(ξ) f` along the line have the same sum over the rational `q × p` matrices `ξ`. Here `E`
contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational vectors
of `Hom(S′, T′)`, `θ₁`, `θ₂` and `θ₀` are theta functionals of `Hom(S, T′)`, `Hom(S′, T)` and
`Hom(S, T)` for right-invariant probability measures, and all zero terms are taken against
right-invariant probability measures. -/
theorem tsum_apply_lineTerm_eq_tsum_apply_dualLineTerm (f : W.spaceOfData (pairSigns t' s')) :
    ∑' ξ : Matrix q p E, θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f) =
      ∑' ξ : Matrix q p E, θ₀ (A.dualLineTerm X W μ₂ μ₂' θ θ₂ θ₀
        (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f) := by
  obtain ⟨c, hc⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  have hc' := IsCMField.coe_star_mul_self_eq_neg_one hc
  have hε : algebraMap E 𝔸ᶠ[E] W.traceOne + star (algebraMap E 𝔸ᶠ[E] W.traceOne) = 1 := by
    rw [← algebraMap_star_comm, ← map_add, W.traceOne_add_star, map_one]
  obtain ⟨νP, θP, _, _, hθP⟩ := W.exists_isProbabilityMeasure_isThetaFunctional
    ((FramedHermitianSpace.hyperbolic (q × p) hc' hε).sum (S.hom T))
  let μP : Measure ((((q × n ⊕ q × p) ⊕ m × p → InfiniteAdeleRing E) ×
      ((q × n ⊕ q × p) ⊕ m × p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E ((q × n ⊕ q × p) ⊕ m × p)).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μP := ⟨Measure.addHaarMeasure_self⟩
  rw [(A.hasSum_apply_lineTerm X W μ μ' hθ hθ₁ hθ₀ h₄ h₇ hc' hε μP hθP f).tsum_eq,
    (A.hasSum_apply_dualLineTerm X W μ₂ μ₂' hθ hθ₂ hθ₀ h₄ h₇ hc' hε μP hθP f).tsum_eq]

end Poisson

/-! ### Levi equivariance of the terms along the line -/

section Levi

open GlobalNumberFields HeckeCharacter _root_.NumberField.IsCMField

variable {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)

/-- **The Levi elements move the translations of the dual terms**: the pair
`(m_A(u, g), m_X(v, h))`, acting by `x ↦ m_X(v, h) x m_A(u, g)⁻¹`, maps the vector `x⁻¹ l Z'` of
the splitting of `Hom(S′, T′)` induced by `X`, at `Z' = v* Z (u⁻¹)* lCoord_A`, to its vector at
`Z lCoord_A`, for every adelic `q × p` matrix `Z`. -/
theorem onHom_adelicLevi_smul_homTarget_lVec (u : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) (v : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E])
    (h : adelicUnitaryGroup E t) (Z : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.onHom E s' t' (A.adelicLevi (u, g), X.adelicLevi (v, h)) •
        (X.homTarget S').lVec (adelicUncurry E q n'
          ((v.1 : Matrix q q _)ᴴ * Z.1 * ((u.1⁻¹ : GL p _) : Matrix p p _)ᴴ *
              A.lCoord.map (algebraMap E _),
            (v.2 : Matrix q q _)ᴴ * Z.2 * ((u.2⁻¹ : GL p _) : Matrix p p _)ᴴ *
              A.lCoord.map (algebraMap E _))) =
      (X.homTarget S').lVec (adelicUncurry E q n'
        (Z.1 * A.lCoord.map (algebraMap E _), Z.2 * A.lCoord.map (algebraMap E _))) := by
  -- `m_A(u, g)⁻¹ = m_A(u⁻¹, g⁻¹)`.
  have hinv : ((A.adelicLevi (u, g) : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]))⁻¹ =
      (A.adelicLevi (u⁻¹, g⁻¹) : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]) := by
    rw [← InvMemClass.coe_inv, ← map_inv, Prod.inv_mk]
  -- In each component, `m_X(v, h) l_X = l_X (v⁻¹)*` and `lCoord_A x m_A(u, g)⁻¹ = u* lCoord_A x`.
  have hl₁ (Z : Matrix q n' (InfiniteAdeleRing E)) :
      ((X.adelicLevi (v, h) : GL m' (InfiniteAdeleRing E) × GL m' 𝔸ᶠ[E]).1 :
        Matrix m' m' _) * (X.infiniteSplitting.l * Z) =
        X.infiniteSplitting.l * ((v.1 : Matrix q q _)⁻¹ᴴ * Z) := by
    rw [← Matrix.mul_assoc, adelicLevi_fst, levi_mul_l, Matrix.mul_assoc]
  have hl₂ (Z : Matrix q n' 𝔸ᶠ[E]) :
      ((X.adelicLevi (v, h) : GL m' (InfiniteAdeleRing E) × GL m' 𝔸ᶠ[E]).2 :
        Matrix m' m' _) * (X.finiteSplitting.l * Z) =
        X.finiteSplitting.l * ((v.2 : Matrix q q _)⁻¹ᴴ * Z) := by
    rw [← Matrix.mul_assoc, adelicLevi_snd, levi_mul_l, Matrix.mul_assoc]
  have hc₁ : A.lCoord.map (algebraMap E _) * ((S'.frame.1 : Matrix n' n' (InfiniteAdeleRing E)) *
      (((A.adelicLevi (u, g) : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
        Matrix n' n' _)) =
      ((u.1⁻¹ : GL p _) : Matrix p p _)⁻¹ᴴ *
        (A.lCoord.map (algebraMap E _) * (S'.frame.1 : Matrix n' n' _)) := by
    rw [← Prod.fst_inv, hinv, ← Matrix.mul_assoc, ← infiniteSplitting_lCoord, adelicLevi_fst,
      lCoord_mul_levi, infiniteSplitting_lCoord, Prod.fst_inv]
  have hc₂ : A.lCoord.map (algebraMap E _) * ((S'.frame.2 : Matrix n' n' 𝔸ᶠ[E]) *
      (((A.adelicLevi (u, g) : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) :
        Matrix n' n' _)) =
      ((u.2⁻¹ : GL p _) : Matrix p p _)⁻¹ᴴ *
        (A.lCoord.map (algebraMap E _) * (S'.frame.2 : Matrix n' n' _)) := by
    rw [← Prod.snd_inv, hinv, ← Matrix.mul_assoc, ← finiteSplitting_lCoord, adelicLevi_snd,
      lCoord_mul_levi, finiteSplitting_lCoord, Prod.snd_inv]
  rw [homTarget_lVec, homTarget_lVec, adelicUnitaryGroup.onHom_smul_adelicUncurry]
  congr 1
  -- `(v⁻¹)* v* = 1` and `(u⁻¹)* u* = 1` in each component.
  refine Prod.ext ?_ ?_ <;>
    simp only [Matrix.mul_assoc, hl₁, hl₂, hc₁, hc₂] <;>
    rw [← Matrix.mul_assoc (_⁻¹ᴴ), ← conjTranspose_mul, Matrix.mul_nonsing_inv _
        (isUnits_det_units _), conjTranspose_one, Matrix.one_mul, ← Matrix.mul_assoc (_ᴴ),
      ← conjTranspose_mul, Matrix.nonsing_inv_mul _ (isUnits_det_units _), conjTranspose_one,
      Matrix.one_mul]

section Positive

variable (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ)

/-- `λ₊(α)` is the matrix slice of `Hom(S′, T′)` at `x_{T′}⁻¹ k_X α`, followed by the zero term of
the splitting of `Hom(S, T′)` induced by `X`. -/
theorem lineTerm_eq_zeroTerm_comp_homSlice
    (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E]) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α = (X.homTarget S).zeroTerm W μ' θ₁ θ₀ ∘L
      A.homSlice T' W μ θ θ₁ (X.infiniteSplitting.k * α.1, X.finiteSplitting.k * α.2) := by
  rw [lineTerm_def, homSlice_def, infiniteSplitting_k, finiteSplitting_k, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _),
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _)]

variable [μ.IsAddRightInvariant] [μ'.IsAddRightInvariant] {θ θ₁ θ₀}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsFiniteMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₁ hθ₀ in
/-- **Levi equivariance of the terms along the line**: for the adelic Levi elements `m_A(u, g)` of
`A` and `m_X(v, h)` of `X`, with `u ∈ GL_p(𝔸)`, `v ∈ GL_q(𝔸)`, `g ∈ G(S)` and `h ∈ G(T)`,
`λ₊(α)(ω_{a υ_1^{|p|}, b υ_1^{|q|}}(m_A(u, g), m_X(v, h)) f)` is
`b_{|m|}(det u)⁻¹ · |det u|^{|m′|/2} · a_{|n|}(det v) · |det v|^{|n|/2}` times
`ω_{a,b}(g, h)(λ₊(v⁻¹ α u) f)`. Here `υ_1` is the restriction of the splitting character `υ` to
the norm-one ideles, `c_k = c(· / conj ·) υ^{−k}` is the rank twist of the base change of a
character `c`, and `|m|`, `|m′|`, `|n|` are the ranks of `T`, `T′`, `S`. The form `θ` is
invariant under the rational vectors of `Hom(S′, T′)`, `θ₁` and `θ₀` are theta functionals of
`Hom(S, T′)` and `Hom(S, T)` for finite right-invariant measures, the zero terms are taken against
right-invariant measures, and `E` contains primitive fourth and seventh roots of unity. -/
theorem lineTerm_pairWeilRep_adelicLevi (u : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) (v : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E])
    (h : adelicUnitaryGroup E t) (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns t' s')) :
    A.lineTerm X W μ μ' θ θ₁ θ₀ α (W.pairWeilRep s' t'
        (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p)
        (b * normOneAutomorphicRestriction W.υ ^ Fintype.card q) h₄ h₇
        (A.adelicLevi (u, g), X.adelicLevi (v, h)) f) =
      ((((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card m)
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card m') *
        (((ofNormOneHom a * W.υ⁻¹ ^ Fintype.card n)
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.2)) : ℂ) *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n)) •
        W.pairWeilRep s t a b h₄ h₇ (g, h) (A.lineTerm X W μ μ' θ θ₁ θ₀
          (((v.1⁻¹ : GL q _) : Matrix q q _) * α.1 * (u.1 : Matrix p p _),
            ((v.2⁻¹ : GL q _) : Matrix q q _) * α.2 * (u.2 : Matrix p p _)) f) := by
  -- `m_X(v, h)⁻¹ = m_X(v⁻¹, h⁻¹)` acts on the adelic frames `k` of `X` by `v⁻¹`.
  have hinv : ((X.adelicLevi (v, h) : GL m' (InfiniteAdeleRing E) × GL m' 𝔸ᶠ[E]))⁻¹ =
      (X.adelicLevi (v⁻¹, h⁻¹) : GL m' (InfiniteAdeleRing E) × GL m' 𝔸ᶠ[E]) := by
    rw [← InvMemClass.coe_inv, ← map_inv, Prod.inv_mk]
  have h₁ : (((X.adelicLevi (v, h) : GL m' (InfiniteAdeleRing E) × GL m' 𝔸ᶠ[E]).1⁻¹ :
      GL m' _) : Matrix m' m' _) * (X.infiniteSplitting.k * α.1) * (u.1 : Matrix p p _) =
      X.infiniteSplitting.k * (((v.1⁻¹ : GL q _) : Matrix q q _) * α.1 * (u.1 : Matrix p p _)) := by
    rw [← Prod.fst_inv, hinv, adelicLevi_fst, ← Matrix.mul_assoc, levi_mul_k]
    simp only [Prod.fst_inv, Matrix.mul_assoc]
  have h₂ : (((X.adelicLevi (v, h) : GL m' (InfiniteAdeleRing E) × GL m' 𝔸ᶠ[E]).2⁻¹ :
      GL m' _) : Matrix m' m' _) * (X.finiteSplitting.k * α.2) * (u.2 : Matrix p p _) =
      X.finiteSplitting.k * (((v.2⁻¹ : GL q _) : Matrix q q _) * α.2 * (u.2 : Matrix p p _)) := by
    rw [← Prod.snd_inv, hinv, adelicLevi_snd, ← Matrix.mul_assoc, levi_mul_k]
    simp only [Prod.snd_inv, Matrix.mul_assoc]
  -- `(b υ_1^{|q|})_{|m′|} = b_{|m|}`, since `|m′| = |m| + 2 |q|`.
  have htwist : ofNormOneHom (b * normOneAutomorphicRestriction W.υ ^ Fintype.card q) *
      W.υ⁻¹ ^ Fintype.card m' = ofNormOneHom b * W.υ⁻¹ ^ Fintype.card m := by
    rw [X.card_eq]
    exact ofNormOneHom_mul_normOneAutomorphicRestriction_pow_mul_inv_pow_add_two_mul
      W.isSplitting.apply_conj b _ _
  rw [lineTerm_eq_zeroTerm_comp_homSlice, ContinuousLinearMap.comp_apply,
    homSlice_pairWeilRep_adelicLevi A T' W μ hθ h₄ h₇ hθ₁ a, map_smul,
    zeroTerm_homTarget_pairWeilRep_of_smul_kVec X S W μ' hθ₁.isLatticeInvariant h₄ h₇ hθ₀ a b
      (m := v) (g₀ := h) (fun x ↦ X.adelicLevi_smul_kVec (v, h) x)
      (fun w ↦ ⟨0, by rw [adelicLevi_smul_coreVec, map_zero, add_zero]⟩),
    smul_smul, h₁, h₂, htwist, lineTerm_eq_zeroTerm_comp_homSlice, ContinuousLinearMap.comp_apply]

end Positive

section Negative

variable (μ : Measure (((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × n')).rationalVectors.range))
  (μ' : Measure (((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × p)).rationalVectors.range))
  [μ.IsAddRightInvariant] [μ'.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₂ : Measure (((m × n' → InfiniteAdeleRing E) × (m × n' → 𝔸ᶠ[E])) ⧸
    (S'.hom T).rationalVectors.range)} [IsFiniteMeasure ν₂] [ν₂.IsAddRightInvariant]
  (hθ₂ : IsThetaFunctional (S'.hom T).rationalVectors ν₂ θ₂)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₂ hθ₀ in
/-- **Levi equivariance of the dual terms along the line**: for the adelic Levi elements
`m_A(u, g)` of `A` and `m_X(v, h)` of `X`, with `u ∈ GL_p(𝔸)`, `v ∈ GL_q(𝔸)`, `g ∈ G(S)` and
`h ∈ G(T)`, `λ₋(α)(ω_{a υ_1^{|p|}, b υ_1^{|q|}}(m_A(u, g), m_X(v, h)) f)` is
`b_{|m|}(det u)⁻¹ · |det u|^{|m|/2} · a_{|n|}(det v) · |det v|^{|n′|/2}` times
`ω_{a,b}(g, h)(λ₋(v* α (u⁻¹)*) f)`. Here `υ_1` is the restriction of the splitting character `υ`
to the norm-one ideles, `c_k = c(· / conj ·) υ^{−k}` is the rank twist of the base change of a
character `c`, and `|m|`, `|n|`, `|n′|` are the ranks of `T`, `S`, `S′`. The form `θ` is
invariant under the rational vectors of `Hom(S′, T′)`, `θ₂` and `θ₀` are theta functionals of
`Hom(S′, T)` and `Hom(S, T)` for finite right-invariant measures, the zero terms are taken against
right-invariant measures, and `E` contains primitive fourth and seventh roots of unity. -/
theorem dualLineTerm_pairWeilRep_adelicLevi (u : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) (v : GL q (InfiniteAdeleRing E) × GL q 𝔸ᶠ[E])
    (h : adelicUnitaryGroup E t) (α : Matrix q p (InfiniteAdeleRing E) × Matrix q p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns t' s')) :
    A.dualLineTerm X W μ μ' θ θ₂ θ₀ α (W.pairWeilRep s' t'
        (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p)
        (b * normOneAutomorphicRestriction W.υ ^ Fintype.card q) h₄ h₇
        (A.adelicLevi (u, g), X.adelicLevi (v, h)) f) =
      ((((ofNormOneHom b * W.υ⁻¹ ^ Fintype.card m)
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.2)) : ℂ)⁻¹ *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det u.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card m) *
        (((ofNormOneHom a * W.υ⁻¹ ^ Fintype.card n)
          (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.1) *
            IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.2)) : ℂ) *
        (√((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.1) *
          IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det v.2)) : NNReal) : ℝ) : ℂ) ^
            Fintype.card n')) •
        W.pairWeilRep s t a b h₄ h₇ (g, h) (A.dualLineTerm X W μ μ' θ θ₂ θ₀
          ((v.1 : Matrix q q _)ᴴ * α.1 * ((u.1⁻¹ : GL p _) : Matrix p p _)ᴴ,
            (v.2 : Matrix q q _)ᴴ * α.2 * ((u.2⁻¹ : GL p _) : Matrix p p _)ᴴ) f) := by
  -- `(a υ_1^{|p|})_{|n′|} = a_{|n|}`, since `|n′| = |n| + 2 |p|`.
  have htwist : ofNormOneHom (a * normOneAutomorphicRestriction W.υ ^ Fintype.card p) *
      W.υ⁻¹ ^ Fintype.card n' = ofNormOneHom a * W.υ⁻¹ ^ Fintype.card n := by
    rw [A.card_eq]
    exact ofNormOneHom_mul_normOneAutomorphicRestriction_pow_mul_inv_pow_add_two_mul
      W.isSplitting.apply_conj a _ _
  rw [dualLineTerm_def, ContinuousLinearMap.comp_apply, slice_apply,
    ← onHom_adelicLevi_smul_homTarget_lVec A X u g v h α, pairWeilRep_apply,
    map_smul, ← dataWeilRep_dataHeisenbergRep, ← pairWeilRep_apply,
    zeroTerm_homTarget_pairWeilRep_of_smul_kVec X S' W μ hθ h₄ h₇ hθ₂ _ b (m := v) (g₀ := h)
      (fun x ↦ X.adelicLevi_smul_kVec (v, h) x)
      (fun w ↦ ⟨0, by rw [adelicLevi_smul_coreVec, map_zero, add_zero]⟩),
    map_smul, zeroTerm_homSource_pairWeilRep_of_smul_kVec A T W μ' hθ₂.isLatticeInvariant h₄ h₇
      hθ₀ a b (m := u) (g₀ := g) (fun x ↦ A.adelicLevi_smul_kVec (u, g) x)
      (fun w ↦ ⟨0, by rw [adelicLevi_smul_coreVec, map_zero, add_zero]⟩),
    smul_smul, htwist, mul_comm, dualLineTerm_def, ContinuousLinearMap.comp_apply, slice_apply]

end Negative

end Levi

end IsotropicSplitting

end TauCeti
