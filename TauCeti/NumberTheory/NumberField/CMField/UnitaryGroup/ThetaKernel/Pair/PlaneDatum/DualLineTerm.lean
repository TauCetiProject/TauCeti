/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaussSum.Local
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.HomLocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum.IntegralFrame
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# The dual term along a line on the plane datum

Let `D` split a framed hermitian space `S′` over `S` and `X` split `T′` over `T`, both along lines
and base-adapted, let `π : 𝔸_f → F` read a set `P` of finite places disjoint from its conjugate,
and let `χ` be a tame character of the units of `O`: `χ⁻¹` is inflated from a primitive character
of a finite quotient `R = O / ϖ O`. This file evaluates the dual term `λ₋(α)` along the line of
`X` (`TauCeti.IsotropicSplitting.dualLineTerm`) on the plane datum of a Fock vector `v` and an
integral `b × n` matrix `y` (`TauCeti.WeilData.planeDatum`).

The dual term is the zero slice of the splitting of `Hom(S′, T)` induced by `D` after the slice
at `z = κ⁻¹ α_f lCoord_D` of the splitting of `Hom(S′, T′)` induced by `X`
(`TauCeti.IsotropicSplitting.dualLineTerm_realIntegrated_schrodingerOp_dataVacuum`). In the frame
variable of the first slice, written in the transposed dual adapted frame of `D`, the plane row
datum factors over the coordinates
(`TauCeti.IsotropicSplitting.exists_planeRowDatum_homTarget_toGL_eq`): the character pairs
`a lCoord_D` only with the coordinate of the first line, where the integral is a tame Gauss sum
`γ χ(ϖ π(ā))` (`TauCeti.exists_setIntegral_inv_mulChar_subring_mul_addChar_eq`), and the other
coordinates contribute `1`. The second slice then reads the standard row datum of `y`
(`TauCeti.IsotropicSplitting.sliceDatum_homSource_zero_apply`).

## Main results

* `TauCeti.IsotropicSplitting.exists_sliceDatum_homTarget_planeRowDatum_eq_setIntegral`: the
  first slice of `λ₋` on the plane row datum is an integral over `O` times the standard row datum.
* `TauCeti.IsotropicSplitting.exists_sliceDatum_homTarget_planeRowDatum_eq`: for tame `χ`, that
  integral is a tame Gauss sum.
* `TauCeti.IsotropicSplitting.exists_dualLineTerm_planeDatum_eq`: `λ₋(α)` on the plane datum is a
  tame Gauss sum times the local datum of the real dual line term and the standard row datum.

## References

Ported from `New.Exchange.exists_lineTerm_localDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which treats both signs `β` of the term
along the line at once by one integral over the frame of the composite splitting
`New.Exchange.lineTermSplitting`; here the dual term is computed as the two slices of the induced
splittings, the first in the transposed dual adapted frame of `D`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {P : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {n n' b m m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'}
  {D : IsotropicSplitting S'.gram S.gram Unit} (hD : IsBaseAdapted S' S D)
  {X : IsotropicSplitting T'.gram T.gram Unit} (hX : IsBaseAdapted T' T X) (h : ReadsAt O P π)
  (σ : b ⊕ m' ≃ n') (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
  {μ : Measure (((Unit × n' → InfiniteAdeleRing E) × (Unit × n' → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (Unit × n')).rationalVectors.range)}
  {μ' : Measure (((m × Unit → InfiniteAdeleRing E) × (m × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (m × Unit)).rationalVectors.range)}
  {θ : W.spaceOfData (pairSigns t' s') →L[ℂ] ℂ} {θ₂ : W.spaceOfData (pairSigns t s') →L[ℂ] ℂ}
  {θ₀ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}

/-- The point `a lCoord_D` of the first slice of `λ₋` pairs, through `π`, with the column `j` of
the transpose `V ∈ GL_{1 × n′}(O)` of the dual frame of the adapted frame of `D` to `π(ā)` if `e`
sends `j` to the first line, and to `0` otherwise. -/
theorem sum_star_finiteSplitting_lCoord_mul_toGL (e : Unit × n' ≃ Unit ⊕ (n ⊕ Unit))
    (a : 𝔸ᶠ[E]) (j : Unit × n') :
    ∑ i, π (star (a * D.finiteSplitting.lCoord () i.2)) *
        (((adaptedFrame hD h).transpose.toGL (Equiv.punitProd n') e :
          Matrix (Unit × n') (Unit × n') O) i j : F) =
      if e j = .inl () then π (star a) else 0 := by
  set PA := adaptedFrame hD h
  have h_dual : fromRows PA.dualK (fromRows PA.dualI PA.dualL) * PA.K =
      fromRows 1 (fromRows 0 0) := by
    simp [fromRows_mul]
  calc ∑ i, π (star (a * D.finiteSplitting.lCoord () i.2)) *
        ((PA.transpose.toGL (Equiv.punitProd n') e : Matrix (Unit × n') (Unit × n') O) i j : F)
      = π (star a) * (fromRows PA.dualK (fromRows PA.dualI PA.dualL) * PA.K) (e j) () := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← (Equiv.punitProd n').sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_mul', map_mul, map_star_finiteSplitting_lCoord hD h, IntegralFrame.coe_toGL_apply]
        simp only [Equiv.punitProd_apply, IntegralFrame.transpose_K, IntegralFrame.transpose_I,
          IntegralFrame.transpose_L, ← transpose_fromRows, transpose_apply]
        ring
    _ = _ := by
        rw [h_dual]
        rcases e j with _ | _ | _ <;> simp

open scoped Classical in
include hX in
/-- **The first slice of the dual term along a line on the plane row datum, as an integral.** Let
`D` split `S′` over `S` and `X` split `T′` over `T` along lines, both base-adapted, and let `μ` be
a left invariant measure on `F` with `μ O = 1`. There is a unit `u` of `O` such that, for every
integral `b × n` matrix `y`, every finite adele `a` and every `y′` read through `π` as
`Y I^∨ + v L^∨` in the dual adapted frame of `D`, the slice at `a lCoord_D` of the splitting of
`Hom(S′, T′)` induced by `X` sends the plane row datum of `y` (read through `π`) at `y′` to
`χ(u)⁻¹ χ⁻¹(π a) ∫_O χ⁻¹(w) ψ_F(π(ā) w) dμ(w)` times the standard row datum of `y` at `Y` (both
read in coordinates `σ_X : b ⊕ m ≃ n` of `S`) when `v` is integral, and to `0` otherwise. Here
`χ⁻¹` is extended by zero off `O` and `ψ_F` is the character of `F` induced by `π`. -/
theorem exists_sliceDatum_homTarget_planeRowDatum_eq_setIntegral [MeasurableSpace F]
    [BorelSpace F] (μ : Measure F) [μ.IsAddLeftInvariant] (hμ : μ O = 1) (σX : b ⊕ m ≃ n) :
    ∃ u : Oˣ, ∀ (y : Matrix b n O) (a : 𝔸ᶠ[E]) (Y : Matrix m n F) (v : m → F)
      (y' : m × n' → 𝔸ᶠ[E]),
      π ∘ y' = (fun q ↦ (Y * (adaptedFrame hD h).dualI +
        of (fun i _ ↦ v i) * (adaptedFrame hD h).dualL : Matrix m n' F) q.1 q.2) →
      (X.homTarget S').sliceDatum 1 (S'.homTargetScaling Unit) W P
          (fun u ↦ (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (π ∘ u))
          (fun q ↦ a * D.finiteSplitting.lCoord () q.2) y' =
        (χ u)⁻¹ * ((if ∀ i, v i ∈ O then 1 else 0) * O.invExtend χ (π a) *
          O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j))) *
          ∫ w in (O : Set F), O.invExtend χ w *
            (h.addChar W.selfDualAddChar (π (star a) * w) : ℂ) ∂μ := by
  have := h.isTopologicalRing
  have := h.secondCountableTopology
  set PA := adaptedFrame hD h
  -- Coordinates of the frame variable in the dual frame of `D`.
  have h_card : Fintype.card (Unit × n') = Fintype.card (Unit ⊕ (n ⊕ Unit)) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, one_mul, D.card_eq]
    omega
  set e := Fintype.equivOfCardEq h_card
  obtain ⟨u, hu⟩ := exists_planeRowDatum_homTarget_toGL_eq hD h σ χ hχ hX σX e
  refine ⟨u, fun y a Y v y' hy' ↦ ?_⟩
  set f : Unit × n' → F → ℂ := fun i w ↦ if e i = .inl () then O.invExtend χ w else 1
  set c := (χ u)⁻¹ * ((if ∀ i, v i ∈ O then 1 else 0) * O.invExtend χ (π a) *
    O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j)))
  have h_x : π ∘ (fun q : Unit × n' ↦ a * D.finiteSplitting.lCoord () q.2) =
      fun q ↦ π a * PA.dualL () q.2 := by
    ext q
    simp [PA, adaptedFrame_dualL]
  have h_prod (w : Unit × n' → F) :
      (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ)
        (((X.homTarget S').adelicFramesAt 1 (S'.homTargetScaling Unit)).2.map π *ᵥ
          Sum.elim (Sum.elim (π ∘ fun q ↦ a * D.finiteSplitting.lCoord () q.2)
            ((PA.transpose.toGL (Equiv.punitProd n') e :
              Matrix (Unit × n') (Unit × n') O).map O.subtype *ᵥ w)) (π ∘ y')) =
        (∏ i, if w i ∈ O then f i (w i) else 0) * c := by
    rw [h_x, hy', hu]
  rw [sliceDatum_comp_apply_eq_prod_setIntegral_mul_of_mulVec W μ h hμ
    (planeRowDatum hD h σ y χ hχ).val.continuous.measurable _ f _ y' c h_prod]
  -- The character pairs `a lCoord_D` with the frame variable only along the first line.
  have h_int (j : Unit × n') : ∫ w in (O : Set F), (h.addChar W.selfDualAddChar ((∑ i, π (star
      (a * D.finiteSplitting.lCoord () i.2)) *
        ((PA.transpose.toGL (Equiv.punitProd n') e : Matrix (Unit × n') (Unit × n') O) i j :
          F)) * w) : ℂ) * f j w ∂μ =
        if e j = .inl () then ∫ w in (O : Set F), O.invExtend χ w *
          (h.addChar W.selfDualAddChar (π (star a) * w) : ℂ) ∂μ else 1 := by
    rw [sum_star_finiteSplitting_lCoord_mul_toGL hD h e a j]
    by_cases hj : e j = .inl ()
    · simp only [hj, ↓reduceIte]
      exact setIntegral_congr_fun h.isOpen.measurableSet fun w _ ↦ by
        simp only [f, hj, ↓reduceIte]
        exact mul_comm _ _
    · simp [f, hj, measureReal_def, hμ]
  simp only [h_int]
  rw [← e.symm.prod_comp]
  simp only [Equiv.apply_symm_apply, ReadsAt.addChar_apply, Finset.prod_ite_eq', Finset.mem_univ,
    ↓reduceIte, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, c]
  split_ifs <;> ring

open scoped Classical in
include hD hX in
/-- **The first slice of the dual term along a line on the plane row datum.** Let `D` split `S′`
over `S` and `X` split `T′` over `T` along lines, both base-adapted, and let `χ` be tame: `χ⁻¹` is
inflated on the units of `O` from a primitive character `η` of a finite quotient `R = O / ϖ O`.
There is `γ` with `‖γ‖² = 1 / #R`, independent of `y`, such that, for every integral `b × n`
matrix `y`, every finite adele `a` and every `y′` read through `π` as `Y I^∨ + v L^∨` in the dual
adapted frame of `D`, the slice at `a lCoord_D` of the
splitting of `Hom(S′, T′)` induced by `X` sends the plane row datum of `y` (read through `π`) to
`χ⁻¹(π a) γ χ(ϖ π(ā))` times the standard row datum of `y` at `Y` (both read in coordinates
`σ_X : b ⊕ m ≃ n` of `S`) at `y′` when `v` is integral and `ϖ π(ā) ∈ O`, and to `0` otherwise.
Here `χ⁻¹` is extended by zero off `O`. -/
theorem exists_sliceDatum_homTarget_planeRowDatum_eq {R : Type*} [CommRing R] [Fintype R]
    {ϖ : Fˣ} (hϖ : (ϖ : F) ∈ O) {πR : O →+* R} [IsLocalHom πR]
    (hπR : Function.Surjective πR) (hker : RingHom.ker πR = Ideal.span {⟨ϖ, hϖ⟩})
    {η : MulChar R ℂ} (hη : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ η (1 + c * a) ≠ 1)
    (hχη : ∀ x : O, IsUnit x → η (πR x) = χ⁻¹ x) (σX : b ⊕ m ≃ n) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Fintype.card R : ℝ)⁻¹ ∧ ∀ (y : Matrix b n O) (a : 𝔸ᶠ[E])
      (Y : Matrix m n F) (v : m → F) (y' : m × n' → 𝔸ᶠ[E]),
      π ∘ y' = (fun q ↦ (Y * (adaptedFrame hD h).dualI +
        of (fun i _ ↦ v i) * (adaptedFrame hD h).dualL : Matrix m n' F) q.1 q.2) →
      (X.homTarget S').sliceDatum 1 (S'.homTargetScaling Unit) W P
          (fun u ↦ (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ) (π ∘ u))
          (fun q ↦ a * D.finiteSplitting.lCoord () q.2) y' =
        (if ∀ i, v i ∈ O then 1 else 0) * O.invExtend χ (π a) *
          (if hu : (ϖ : F) * π (star a) ∈ O then γ * χ ⟨_, hu⟩ else 0) *
            O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j)) := by
  have := h.isTopologicalRing
  borelize F
  -- Integrate against an additive Haar measure giving `O` mass one.
  obtain ⟨μ, _, hμ⟩ := h.exists_isAddHaarMeasure_eq_one
  -- The tame Gauss sum on the coordinate of the first line.
  obtain ⟨γ₀, hγ₀, h_gauss⟩ := exists_setIntegral_inv_mulChar_subring_mul_addChar_eq (μ := μ)
    h.isOpen hμ hϖ hπR hker hη hχη (ψ := Circle.coeHom.compAddChar (h.addChar W.selfDualAddChar))
      fun z ↦ by
        simp only [MonoidHom.coe_compAddChar, Function.comp_apply]
        exact (forall₂_congr fun x _ ↦ Circle.coe_eq_one).trans
          (h.forall_addChar_mul_eq_one_iff W.selfDualAddChar
            W.forall_selfDualAddChar_mul_eq_one_iff z)
  obtain ⟨u, hu⟩ :=
    exists_sliceDatum_homTarget_planeRowDatum_eq_setIntegral hD hX h σ χ hχ W μ hμ σX
  -- `χ` takes values of norm one at units, being inflated from a character of a finite ring.
  have hχu : ‖(χ u)⁻¹‖ = 1 := by
    rw [← MulChar.inv_apply_eq_inv', ← hχη _ u.isUnit, ← IsUnit.unit_spec (u.isUnit.map πR),
      ← MulChar.coe_equivToUnitHom]
    exact Complex.norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity _)
  refine ⟨(χ u)⁻¹ * γ₀, by rw [norm_mul, mul_pow, hχu, one_pow, one_mul, hγ₀], ?_⟩
  intro y a Y v y' hy'
  -- `Circle.coeHom.compAddChar ψ` is `ψ` followed by the coercion of `Circle` to `ℂ` only up to
  -- unfolding `Circle`: `Circle.coeHom_apply` does not rewrite, being typed in the unit sphere.
  rw [hu y a Y v y' hy', show (∫ w in (O : Set F), O.invExtend χ w *
      (h.addChar W.selfDualAddChar (π (star a) * w) : ℂ) ∂μ) = _ from
    h_gauss (O.invExtend χ) (O.invExtend_coe χ) (π (star a))]
  split_ifs <;> ring

open scoped Classical in
include hD hX in
/-- **The dual term along a line on the plane datum.** Let `D` split `S′` over `S` and `X` split
`T′` over `T` along lines, both base-adapted, and let the slices of the splittings of
`Hom(S′, T′)` and `Hom(S′, T)` induced by `X` and `D` have the mixed law, be nonzero at `0`, and
send the vacuum to `c₁ vac` and `c₂ vac` at `0`. Let `π` read a set `P` of finite places disjoint
from its conjugate, and let `χ` be tame: `χ⁻¹` is inflated on the units of `O` from a primitive
character of a finite quotient `R = O / ϖ O`. There is `γ` with `‖γ‖² = 1 / #R`, independent of
`y`, such that for every integral `b × n` matrix `y`, `λ₋(α)` sends the plane datum of `v` and
`y` to `c_z c₂ χ⁻¹(π a) γ χ(ϖ π(ā))` times the local
datum of `λ^ℝ₋(α_∞) v` and the standard row datum of `y` (read in coordinates `σ_X : b ⊕ m ≃ n`
of `S`) when `ϖ π(ā) ∈ O`, and to `0` otherwise. Here `a = κ⁻¹ α_f` with `κ` the scaling idele
of `W`, `χ⁻¹` is extended by zero off `O`, and `c_z = c₁` if `z = κ⁻¹ α_f lCoord_D` is integral
at every place outside `P ∪ conj P` and `0` otherwise. -/
theorem exists_dualLineTerm_planeDatum_eq [DecidableEq (InfinitePlace E)] {R : Type*}
    [CommRing R] [Fintype R] {ϖ : Fˣ} (hϖ : (ϖ : F) ∈ O) {πR : O →+* R}
    [IsLocalHom πR] (hπR : Function.Surjective πR)
    (hker : RingHom.ker πR = Ideal.span {⟨ϖ, hϖ⟩}) {η : MulChar R ℂ}
    (hη : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ η (1 + c * a) ≠ 1)
    (hχη : ∀ x : O, IsUnit x → η (πR x) = χ⁻¹ x) (σX : b ⊕ m ≃ n)
    (hT₃ : (X.homTarget S').IsMixedLaw W ((X.homTarget S').slice W μ θ θ₂))
    (hT₃0 : (X.homTarget S').slice W μ θ θ₂ 0 ≠ 0)
    (hT₄ : (D.homSource T).IsMixedLaw W ((D.homSource T).slice W μ' θ₂ θ₀))
    (hT₄0 : (D.homSource T).slice W μ' θ₂ θ₀ 0 ≠ 0) {c₁ c₂ : ℂ}
    (hc₁ : (X.homTarget S').slice W μ θ θ₂ 0 (W.dataVacuum _) = c₁ • W.dataVacuum _)
    (hc₂ : (D.homSource T).slice W μ' θ₂ θ₀ 0 (W.dataVacuum _) = c₂ • W.dataVacuum _) :
    ∃ γ : ℂ, ‖γ‖ ^ 2 = (Fintype.card R : ℝ)⁻¹ ∧
      ∀ (y : Matrix b n O) (α : Matrix Unit Unit (InfiniteAdeleRing E) ×
        Matrix Unit Unit 𝔸ᶠ[E])
        (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t' s'))),
        D.dualLineTerm X W μ μ' θ θ₂ θ₀ α (W.planeDatum hD hc h σ y χ hχ v) =
          ((if W.α⁻¹ • vec (α.2 * D.finiteSplitting.lCoord)ᵀ ∈
              integralBox (K := E) (P ∪ HeightOneSpectrum.conjPlace ⁻¹' P)ᶜ
            then c₁ * c₂ else 0) *
            (O.invExtend χ (π (↑W.α⁻¹ * α.2 () ())) *
              if hu : (ϖ : F) * π (star (↑W.α⁻¹ * α.2 () ())) ∈ O then γ * χ ⟨_, hu⟩
              else 0)) •
            W.localDatum _ hc h (h.standardRowSchwartzBruhat χ hχ σX y)
              (D.realDualLineTerm X W h₄ h₇ hD hX hT₃ hT₃0 hT₄ hT₄0 α.1 v) := by
  obtain ⟨γ, hγ, h_inner⟩ :=
    exists_sliceDatum_homTarget_planeRowDatum_eq hD hX h σ χ hχ W hϖ hπR hker hη hχη σX
  refine ⟨γ, hγ, fun y α v ↦ ?_⟩
  have := h.isTopologicalRing
  set Ψ := planeRowDatum hD h σ y χ hχ
  set Ψ₀ := h.standardRowSchwartzBruhat χ hχ σX y
  set a : 𝔸ᶠ[E] := ↑W.α⁻¹ * α.2 () ()
  set C := O.invExtend χ (π a) *
    if hu : (ϖ : F) * π (star a) ∈ O then γ * χ ⟨_, hu⟩ else 0
  have hΨ := h.isSchwartzBruhatAbove_comp (Φ := Ψ.val) Ψ.val.isLocallyConstant
    (LocallyConstant.mem_compactlySupported.1 Ψ.property)
  have hΨ₀ := h.isSchwartzBruhatAbove_comp (Φ := Ψ₀.val) Ψ₀.val.isLocallyConstant
    (LocallyConstant.mem_compactlySupported.1 Ψ₀.property)
  -- The slice index of the first slice is `a lCoord_D`.
  have h_z : W.α⁻¹ • vec (α.2 * D.finiteSplitting.lCoord)ᵀ =
      fun q ↦ a * D.finiteSplitting.lCoord () q.2 := by
    ext ⟨⟨⟩, j⟩
    rw [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    simp only [vec, transpose_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, a]
    exact (mul_assoc _ _ _).symm
  -- The two slices send the plane row datum to `C` times the standard row datum.
  have h_slice : (⟨(D.homSource T).sliceDatum 1 (T.homScaling Unit) W P
      ((X.homTarget S').sliceDatum 1 (S'.homTargetScaling Unit) W P (fun x ↦ Ψ.val (π ∘ x))
        (W.α⁻¹ • vec (α.2 * D.finiteSplitting.lCoord)ᵀ)) 0,
      W.mem_range_schrodingerCombination hc
        ((isAdapted_homSource D T hD).isSchwartzBruhatAbove_sliceDatum W P hc
          ((isAdapted_homTarget X S' hX).isSchwartzBruhatAbove_sliceDatum W P hc hΨ _) 0)⟩ :
        LinearMap.range (W.schrodingerCombination (n := m × n) P)) =
      C • ⟨fun x ↦ Ψ₀.val (π ∘ x), W.mem_range_schrodingerCombination hc hΨ₀⟩ := by
    refine Subtype.ext (funext fun y₀ ↦ ?_)
    dsimp only
    rw [h_z, sliceDatum_homSource_zero_apply hD h W _ (fun Y ↦ C * O.standardRowDatum χ
      (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j))) ?_ y₀]
    · simp [Ψ₀, submatrix]
    · intro V Y y' hy'
      have h_V : (of fun i (c : Unit) ↦ V (i, c) : Matrix m Unit F) = of fun i _ ↦ V (i, ()) := by
        ext i c
        -- `c = ()` by eta for `Unit`.
        rfl
      rw [h_inner y a Y (fun i ↦ V (i, ())) y' (by rw [hy', h_V])]
      simp only [C, Prod.forall, Unique.forall_iff]
      split_ifs <;> ring
  rw [planeDatum_def, localDatum_def, D.dualLineTerm_realIntegrated_schrodingerOp_dataVacuum X W h₄
    h₇ hD hX hT₃ hT₃0 hT₄ hT₄0 hc₁ hc₂ hc hΨ α v, h_slice]
  simp only [map_smul, _root_.smul_apply, smul_smul, localDatum_def]

end IsotropicSplitting

end TauCeti
