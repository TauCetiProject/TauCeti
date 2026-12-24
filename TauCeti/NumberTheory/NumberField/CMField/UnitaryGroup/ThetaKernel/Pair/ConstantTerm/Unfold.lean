/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.RationalParabolic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.ConstantTerm.Line.Basic
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.FrameUnfolding

/-!
# Unfolding the constant term of the theta kernel along isotropic frames

Let `A` split a framed hermitian space `S′` over `S` and `X` split `T′` over `T`, both along `p`.
The constant term along `A` of the theta kernel of the pair `(S′, T′)` is the sum of the terms
`CT_ξ(ω_{a,b}(g, h) f)` over the rational matrices `ξ` with `|p|` columns in `T′`, and the terms of
matrices that are not isotropic vanish (`TauCeti.IsotropicSplitting.radicalThetaTerm`). When the
terms of matrices with dependent columns vanish too, the integral of the constant term over
`Γ_{T′} \ G(t′)` unfolds to an integral over `P_X(E) \ G(t′)` of the theta values of the terms along
the line `λ₊(c)`, summed over `c ∈ GL_p(E)`. For `p = Unit` the only matrix with dependent columns
is `0`, and the sum is over `c ∈ Eˣ`.

## Main definitions

* `TauCeti.IsotropicSplitting.lineSum`: the function
  `h ↦ ∑_{c ∈ GL_p(E)} θ₀(λ₊(c)(ω_{a,b}(g, h) f))` on `G(t′)`.

## Main results

* `TauCeti.IsotropicSplitting.lineSum_adelicUnipotent_mul`,
  `TauCeti.IsotropicSplitting.lineSum_mul_of_mem_rationalParabolic`: `lineSum` is invariant under
  the adelic unipotent elements and the rational parabolic subgroup of `X`.
* `TauCeti.IsotropicSplitting.integral_tsum_radicalThetaTerm_eq_integral_lineSum`: the unfolding.
* `TauCeti.IsotropicSplitting.integral_tsum_radicalThetaTerm_eq_integral_lineSum_of_unique`: the
  unfolding for one line, when `CT_0` vanishes; `TauCeti.IsotropicSplitting.lineSum_of_unique`
  writes the sum over `Eˣ`.

## References

S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), Theorem I.1.1, and, for
unitary groups, C. Wu, *Irreducibility of theta lifting for unitary groups*, J. Number Theory 133
(2013), Proposition 3.1.

## Attribution

Ported from `New.Exchange.lineSum`, `New.Exchange.lineSum_splittingLine`,
`New.Exchange.lineSum_smul`, `New.Exchange.measurable_lineSum` and the unfolding step of
`New.Exchange.exists_unfold_constant_term` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There each space has one line and the theta functionals are
fixed; here the frames have any rank and the theta functionals are parameters.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped MatrixGroups NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram p) {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  (μ : Measure (((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m' × p)).rationalVectors.range))
  (μ' : Measure (((p × n → InfiniteAdeleRing E) × (p × n → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (p × n)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ) (θ₁ : W.spaceOfData (pairSigns t' s) →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ) (g : adelicUnitaryGroup E s')
  (f : W.spaceOfData (pairSigns t' s'))

/-- The **sum of the terms along the frames of `X`**, a function of `h ∈ G(t′)`: the sum over
`c ∈ GL_p(E)` of the theta values `θ₀(λ₊(c)(ω_{a,b}(g, h) f))` of the terms along the line. For
`p = Unit` it is a sum over `Eˣ` (`TauCeti.IsotropicSplitting.lineSum_of_unique`). -/
def lineSum (h : adelicUnitaryGroup E t') : ℂ :=
  ∑' c : GL p E, θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
    ((c : Matrix p p E).map (algebraMap E _), (c : Matrix p p E).map (algebraMap E _))
    (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f))

/-- The definition of `lineSum`. -/
theorem lineSum_def (h : adelicUnitaryGroup E t') :
    A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f h =
      ∑' c : GL p E, θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
        ((c : Matrix p p E).map (algebraMap E _), (c : Matrix p p E).map (algebraMap E _))
        (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f)) :=
  (rfl)

/-- **The sum along one line.** When `X` splits off one line, the sum of the terms along the frames
of `X` is the sum over `u ∈ Eˣ` of the theta values `θ₀(λ₊(u)(ω_{a,b}(g, h) f))`. -/
theorem lineSum_of_unique [Unique p] (h : adelicUnitaryGroup E t') :
    A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f h =
      ∑' u : Eˣ, θ₀ (A.lineTerm X W μ μ' θ θ₁ θ₀
        (of fun _ _ ↦ algebraMap E _ (u : E), of fun _ _ ↦ algebraMap E _ (u : E))
        (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f)) := by
  -- `Matrix.uniqueRingEquiv` multiplies matrices with the instance `Unique.fintype`, so the
  -- `Fintype p` instance is replaced by it (they are equal, `Fintype p` being a subsingleton).
  obtain rfl : ‹Fintype p› = Unique.fintype := Subsingleton.elim _ _
  rw [lineSum_def, ← (Units.mapEquiv (uniqueRingEquiv (m := p) (A := E)).symm.toMulEquiv).tsum_eq]
  refine tsum_congr fun u ↦ ?_
  have hu (R : Type) [CommRing R] [Algebra E R] :
      ((Units.mapEquiv (uniqueRingEquiv (m := p) (A := E)).symm.toMulEquiv).toEquiv u :
        Matrix p p E).map (algebraMap E R) = of fun _ _ ↦ algebraMap E R (u : E) := by
    ext i j
    simp [Units.coe_mapEquiv, uniqueRingEquiv_symm_apply]
  rw [hu, hu]

/-- The sum of the terms along the frames of `X` is a measurable function on `G(t′)`. -/
@[fun_prop]
theorem measurable_lineSum : Measurable (A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f) := by
  simp only [funext (A.lineSum_def X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f)]
  exact .tsum fun c ↦ Continuous.measurable (by fun_prop)

variable {θ θ₁ θ₀} [μ.IsAddRightInvariant] [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (S'.hom T').rationalVectors θ)
  {ν₁ : Measure (((m' × n → InfiniteAdeleRing E) × (m' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T').rationalVectors.range)} [IsFiniteMeasure ν₁] [ν₁.IsAddRightInvariant]
  (hθ₁ : IsThetaFunctional (S.hom T').rationalVectors ν₁ θ₁)
  {ν₀ : Measure (((m × n → InfiniteAdeleRing E) × (m × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (S.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₁ hθ₀ in
/-- The sum of the terms along the frames of `X` is the sum over `c ∈ GL_p(E)` of the terms
`CT_{k_X c}(ω_{a,b}(g, h) f)` in the constant term along `A` of the theta kernel. Here `θ` is
invariant under the rational vectors of `Hom(S′, T′)`, `θ₁` and `θ₀` are theta functionals of
`Hom(S, T′)` and `Hom(S, T)` for a finite right-invariant measure and a right-invariant probability
measure, `μ` is right-invariant and `μ′` is a right-invariant probability measure. -/
theorem lineSum_eq_tsum_radicalThetaTerm (h : adelicUnitaryGroup E t') :
    A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f h =
      ∑' c : GL p E, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ (X.k * (c : Matrix p p E))
        (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f) :=
  tsum_congr fun c ↦
    (A.radicalThetaTerm_k_mul X W h₄ h₇ μ μ' hθ hθ₁ hθ₀ a b c.mul_inv _).symm

omit [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν₀] in
include hθ hθ₁ hθ₀ in
/-- The sum of the terms along the frames of `X` is invariant under left multiplication by the
adelic unipotent elements `n_X(c, z)` of `X`. The hypotheses on `θ`, `θ₁` and `μ` are those of
`TauCeti.IsotropicSplitting.lineSum_eq_tsum_radicalThetaTerm`, `θ₀` is a theta functional for a
finite right-invariant measure, and `μ′` is right-invariant. -/
theorem lineSum_adelicUnipotent_mul [IsFiniteMeasure ν₀] {j : Eˣ} (hj : star (j : E) = -j)
    (c : Matrix m p (InfiniteAdeleRing E) × Matrix m p 𝔸ᶠ[E])
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (h : adelicUnitaryGroup E t') :
    A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f (X.adelicUnipotent hj c z * h) =
      A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f h := by
  have h_mul : (g, X.adelicUnipotent hj c z * h) = (1, X.adelicUnipotent hj c z) * (g, h) := by
    rw [Prod.mk_mul_mk, one_mul]
  simp only [lineSum_def, h_mul, map_mul, mul_apply_eq_comp,
    A.lineTerm_pairWeilRep_one_adelicUnipotent X W h₄ h₇ a b μ μ' hθ hθ₁ hθ₀ hj]

include hθ hθ₁ hθ₀ in
/-- The sum of the terms along the frames of `X` is invariant under left multiplication by the
rational parabolic subgroup of `X`. The hypotheses on `θ`, `θ₁`, `θ₀`, `μ` and `μ′` are
those of `TauCeti.IsotropicSplitting.lineSum_eq_tsum_radicalThetaTerm`. -/
theorem lineSum_mul_of_mem_rationalParabolic {γ : adelicUnitaryGroup E t'}
    (hγ : γ ∈ X.rationalParabolic) (h : adelicUnitaryGroup E t') :
    A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f (γ * h) =
      A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f h := by
  simp only [A.lineSum_eq_tsum_radicalThetaTerm X W h₄ h₇ a b μ μ' g f hθ hθ₁ hθ₀]
  exact X.tsum_k_mul_mul_of_mem_rationalParabolic
    (f := fun ξ h ↦ A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ
      (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f))
    (fun γ ξ h ↦ A.radicalThetaTerm_smul_pairWeilRep T' W μ a b h₄ h₇ hθ hθ₁ γ f ξ g h) hγ h

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁]

include hθ hθ₁ hθ₀ in
/-- **Unfolding the constant term of the theta kernel along the isotropic frames.** Suppose that the
terms `CT_ξ(ω_{a,b}(g, h) f)` vanish for the rational matrices `ξ` with dependent columns, and that
the sum of the terms along the frames of `X` is integrable over `P_X(E) \ G(t′)`. Then
`∑_ξ CT_ξ(ω_{a,b}(g, h) f)` is integrable over `Γ_{T′} \ G(t′)`, and its integral is the integral
over `P_X(E) \ G(t′)` of `∑_{c ∈ GL_p(E)} θ₀(λ₊(c)(ω_{a,b}(g, h) f))`. The hypotheses on `θ`, `θ₁`,
`θ₀`, `μ` and `μ′` are those of `TauCeti.IsotropicSplitting.lineSum_eq_tsum_radicalThetaTerm`, and
the measures of `θ₁` and `μ` are probability measures. -/
theorem integral_tsum_radicalThetaTerm_eq_integral_lineSum
    {ρ : Measure (adelicUnitaryGroup E t')} [ρ.IsHaarMeasure]
    (h_deg : ∀ ξ : Matrix m' p E, ¬ Function.Injective ξ.mulVec → ∀ h,
      A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f) = 0)
    (h_int : Integrable (A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f)
      (X.rationalParabolic.cutoffMeasure ρ)) :
    Integrable (fun h ↦ ∑' ξ : Matrix m' p E, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ
        (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f)) (T'.rationalPoints.cutoffMeasure ρ) ∧
      ∫ h, ∑' ξ : Matrix m' p E, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ
          (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f) ∂T'.rationalPoints.cutoffMeasure ρ =
        ∫ h, A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f h ∂X.rationalParabolic.cutoffMeasure ρ := by
  rw [funext (A.lineSum_eq_tsum_radicalThetaTerm X W h₄ h₇ a b μ μ' g f hθ hθ₁ hθ₀)] at h_int ⊢
  refine (fun h ↦ ⟨h.1, h.2.2⟩) <| X.integral_tsum_eq_integral_tsum_k_mul
    (f := fun ξ h ↦ A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ
      (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f)) ?_
    (fun γ ξ h ↦ A.radicalThetaTerm_smul_pairWeilRep T' W μ a b h₄ h₇ hθ hθ₁ γ f ξ g h)
    (fun ξ hξ ↦ ⟨?_, ?_⟩)
    (fun h ↦ (A.hasSum_radicalThetaTerm T' W μ a b h₄ h₇ hθ hθ₁ _).summable) (.inr h_int)
  · have := A.continuous_radicalThetaTerm T' W μ a b h₄ h₇ hθ hθ₁ X.k
    exact Continuous.measurable (by fun_prop)
  · by_contra h_inj
    exact hξ (funext (h_deg ξ h_inj))
  · by_contra h_iso
    exact hξ (funext fun h ↦ A.radicalThetaTerm_eq_zero_of_ne T' W μ θ θ₁ a b h₄ h₇ h_iso _)

include hθ hθ₁ hθ₀ in
/-- **Unfolding the constant term of the theta kernel along the isotropic lines.** Let `X` split off
one line. Suppose that the term `CT_0(ω_{a,b}(g, h) f)` of the zero vector vanishes for every `h`,
and that the sum of the terms along the line of `X` is integrable over `P_X(E) \ G(t′)`. Then
`∑_ξ CT_ξ(ω_{a,b}(g, h) f)` is integrable over `Γ_{T′} \ G(t′)`, and its integral is the integral
over `P_X(E) \ G(t′)` of `lineSum`, the sum over `c ∈ GL_p(E)` of `θ₀(λ₊(c)(ω_{a,b}(g, h) f))`,
which is the sum over `u ∈ Eˣ` of `θ₀(λ₊(u)(ω_{a,b}(g, h) f))` by
`TauCeti.IsotropicSplitting.lineSum_of_unique`. The other hypotheses are those of
`TauCeti.IsotropicSplitting.integral_tsum_radicalThetaTerm_eq_integral_lineSum`. -/
theorem integral_tsum_radicalThetaTerm_eq_integral_lineSum_of_unique [Unique p]
    {ρ : Measure (adelicUnitaryGroup E t')} [ρ.IsHaarMeasure]
    (h_zero : ∀ h, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ 0
      (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f) = 0)
    (h_int : Integrable (A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f)
      (X.rationalParabolic.cutoffMeasure ρ)) :
    Integrable (fun h ↦ ∑' ξ : Matrix m' p E, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ
        (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f)) (T'.rationalPoints.cutoffMeasure ρ) ∧
      ∫ h, ∑' ξ : Matrix m' p E, A.radicalThetaTerm T' W μ θ θ₁ a b h₄ h₇ ξ
          (W.pairWeilRep s' t' a b h₄ h₇ (g, h) f) ∂T'.rationalPoints.cutoffMeasure ρ =
        ∫ h, A.lineSum X W h₄ h₇ a b μ μ' θ θ₁ θ₀ g f h ∂X.rationalParabolic.cutoffMeasure ρ := by
  refine A.integral_tsum_radicalThetaTerm_eq_integral_lineSum X W h₄ h₇ a b μ μ' g f hθ hθ₁ hθ₀
    (fun ξ hξ h ↦ ?_) h_int
  -- A matrix with one column has independent columns unless it is zero. The lemmas on one-column
  -- matrices multiply with the instance `Unique.fintype`, which is the `Fintype p` instance.
  obtain rfl : ‹Fintype p› = Unique.fintype := Subsingleton.elim _ _
  rw [← replicateCol_col_default ξ, mulVec_replicateCol_injective_iff, not_not] at hξ
  rw [← replicateCol_col_default ξ, hξ, replicateCol_zero, h_zero h]

end IsotropicSplitting

end TauCeti
