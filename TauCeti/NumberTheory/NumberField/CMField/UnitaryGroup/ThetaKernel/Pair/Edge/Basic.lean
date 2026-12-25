/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Arrow
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus

/-!
# Edges of pairs of hermitian spaces

For hermitian spaces `S`, `T`, families `a i`, `b i` of automorphic characters of `U(1)` and a
polynomial `P` in the real coordinates of `Hom(S, T)`, the pair `(S, T)` is an *edge* from the type
`e` on `S` to the type `e'` on `T` when, for every member `i` of the family, every conjugation-free
modulus `𝔪` and every function `Ψ` of residues modulo `𝔪`, the datum of `Ψ` and of the Fock vector
of `P` lifts forms of type `e` to forms of type `e'`, and with the groups exchanged lifts forms of
type `conj e'` to forms of type `conj e`. The types `e` and `conj e'` are cusp kernels of order `0`.
For any polynomial `Q`, the lift from `S` to `T` by `Q` is the right convolution of the lift by `P`
with one integrable function for the entire family, all moduli and all residue functions.

## Main definitions

* `TauCeti.WeilData.IsPairEdge`: the pair `(S, T)` is an edge from `e` to `e'` for the families of
  characters `a`, `b` and the polynomial `P`.

## Main results

* `TauCeti.WeilData.IsPairEdge.isArrow_swap`: along an edge between conjugate types, the transposed
  lift takes forms of type `e'` to forms of type `e`.

## Attribution

Adapted from `New.Exchange.IsPairEdge`, `New.Exchange.IsPairEdge.isArrow`,
`New.Exchange.IsPairEdge.isArrow_swap` and `New.Exchange.IsPairEdge.exists_lift_eq_realConv` in
`src/Lib/Weil/Seesaw.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There an edge is given by weights of the
characters and an edge of the real Weil representation, from which the arrows and the convolutions
are derived. Here the arrows in both directions, the forward convolution and the two cusp-kernel
conditions are the defining clauses.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel FramedHermitianSpace adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ}
  {t : m → ℤˣ} {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  [MeasurableSpace (adelicUnitaryGroup E s)] [MeasurableSpace (adelicUnitaryGroup E t)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E t)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E t)]

/-- The pair `(S, T)` is an **edge** from the type `e` on `S` to the type `e'` on `T`, for the
families `a i`, `b i` of automorphic characters of `U(1)` (`a i` on `U(T)`, `b i` on `U(S)`), the
theta functional `θ` of `Hom(S, T)`, the measures `μ`, `μ'` on the adelic groups and `ρ`, `ρ'` on
the real groups, and the polynomial `P`. Requirements include that
`e` and `conj e'` are cusp kernels of order `0`, the datum of a
function `Ψ` modulo a conjugation-free `𝔪` and of the Fock vector of `P` is an arrow from `e` to
`e'`, and for the kernel with the groups exchanged from `conj e'` to `conj e`, and the lift by any
other polynomial `Q` from `S` to `T` is the right convolution of the lift by `P` with one
integrable function. -/
structure IsPairEdge {I : Type*} (a b : I → normOneAutomorphicCharacters E)
    {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
    (μ : Measure (adelicUnitaryGroup E s)) (μ' : Measure (adelicUnitaryGroup E t))
    (ρ : Measure (infiniteAdelicUnitaryGroup E s)) (ρ' : Measure (infiniteAdelicUnitaryGroup E t))
    (e : infiniteAdelicUnitaryGroup E s → ℂ) (e' : infiniteAdelicUnitaryGroup E t → ℂ)
    (P : MvPolynomial (InfinitePlace E × m × n) ℂ) : Prop where
  /-- The source type is a cusp kernel of order `0`. -/
  isCuspKernel_source : IsCuspKernel ρ 0 e
  /-- The conjugate of the target type is a cusp kernel of order `0`. -/
  isCuspKernel_star_target : IsCuspKernel ρ' 0 (star e')
  /-- The lift by a datum of `P` takes forms of type `e` to forms of type `e'`. -/
  isArrow (i : I) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (Ψ : (m × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    (W.pairThetaKernel (a i) (b i) h₄ h₇ hθ).IsArrow μ ρ ρ' e e'
      (W.modDatum (ε := pairSigns t s) h𝔪 Ψ (Fock.polyVector _ P))
  /-- The transposed lift takes forms of type `conj e'` to forms of type `conj e`. -/
  isArrow_swap_star (i : I) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (Ψ : (m × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    (W.pairThetaKernel (a i) (b i) h₄ h₇ hθ).swap.IsArrow μ' ρ' ρ (star e') (star e)
      (W.modDatum (ε := pairSigns t s) h𝔪 Ψ (Fock.polyVector _ P))
  /-- The lift from `S` to `T` by `Q` is the right convolution of the lift by `P` with one
  integrable function, for all members of the family, all moduli and all functions modulo them. -/
  exists_lift_eq_infiniteConv (Q : MvPolynomial (InfinitePlace E × m × n) ℂ) :
    ∃ α : infiniteAdelicUnitaryGroup E t → ℂ, Integrable α ρ' ∧
      ∀ (i : I) {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
        (Ψ : (m × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
        (y : (S.formsOfType ρ e).toSubmodule),
        (W.pairThetaKernel (a i) (b i) h₄ h₇ hθ).lift μ
            (W.modDatum (ε := pairSigns t s) h𝔪 Ψ (Fock.polyVector _ Q)) y.val =
          infiniteConv ρ' α ((W.pairThetaKernel (a i) (b i) h₄ h₇ hθ).lift μ
            (W.modDatum (ε := pairSigns t s) h𝔪 Ψ (Fock.polyVector _ P)) y.val)

variable {W h₄ h₇}

namespace IsPairEdge

variable {I : Type*} {a b : I → normOneAutomorphicCharacters E}
  {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ} {hθ : IsLatticeInvariant (S.hom T).rationalVectors θ}
  {μ : Measure (adelicUnitaryGroup E s)} {μ' : Measure (adelicUnitaryGroup E t)}
  {ρ : Measure (infiniteAdelicUnitaryGroup E s)} {ρ' : Measure (infiniteAdelicUnitaryGroup E t)}
  {e : infiniteAdelicUnitaryGroup E s → ℂ} {e' : infiniteAdelicUnitaryGroup E t → ℂ}
  {P : MvPolynomial (InfinitePlace E × m × n) ℂ}

/-- Along an edge between the conjugate types `conj e` and `conj e'`, the transposed lift takes
forms of type `e'` to forms of type `e`. -/
theorem isArrow_swap (h : W.IsPairEdge h₄ h₇ a b hθ μ μ' ρ ρ' (star e) (star e') P) (i : I)
    {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (Ψ : (m × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    (W.pairThetaKernel (a i) (b i) h₄ h₇ hθ).swap.IsArrow μ' ρ' ρ e' e
      (W.modDatum (ε := pairSigns t s) h𝔪 Ψ (Fock.polyVector _ P)) := by
  simpa only [star_star] using h.isArrow_swap_star i h𝔪 Ψ

/-- Along an edge between the conjugate types `conj e` and `conj e'`, the type `e'` is a cusp
kernel of order `0`. -/
theorem isCuspKernel_target_of_star (h : W.IsPairEdge h₄ h₇ a b hθ μ μ' ρ ρ' (star e) (star e') P) :
    IsCuspKernel ρ' 0 e' := by
  simpa only [star_star] using h.isCuspKernel_star_target

end IsPairEdge

end TauCeti.WeilData
