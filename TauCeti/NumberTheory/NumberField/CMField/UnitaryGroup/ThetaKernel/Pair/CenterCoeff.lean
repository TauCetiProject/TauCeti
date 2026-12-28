/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Terms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalFramePeriod
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.CentralPhase
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Unipotent
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient

/-!
# Fourier coefficients of theta lifts along the centre of a radical

Let `D` be an isotropic splitting of a framed hermitian space `V` (signs `s`) over `V₀` along `p`,
`T` a framed hermitian space (signs `s′` on `n′`) with Gram matrix `J_T`, and `W` Weil data with
imaginary unit `j`. For a datum `f` of `Hom(V, T)` and a weight `y` on `G(s′)`, the theta lift
`F(g) = ∫ θ(ω_{a,b}(g, h) f) y(h) dν(h)` is a function on `G(s)`. Its Fourier coefficient along the
centre of the unipotent radical of `D` at `T₀ ∈ M_p(E)` (`TauCeti.IsotropicSplitting.centerCoeff`)
is the mean over `M ∈ M_p(𝔸) / M_p(E)` of `ψ(tr(T₀ M)) F(z_D(M) g)`.

The central element `z_D(M)` acts on the term `θ_ξ(f; g, h)` of the kernel at a rational
`n′ × p` matrix `ξ` (`TauCeti.IsotropicSplitting.thetaTerm`) by the character `ψ(tr(-j β M))` of
the Gram matrix `β = ξ* J_T ξ`. Hence the coefficient at `j β` keeps exactly the terms with Gram
matrix `β`, and when `β` is invertible these form one orbit of the rational unitary group of `J_T`
(Witt), whose sum unfolds to a single integral over the quotient by the rational stabiliser of
`ξ`. This computes the Fourier coefficients of theta lifts as periods over stabilisers.

## Main results

* `TauCeti.IsotropicSplitting.thetaTerm_adelicUnipotent_mul`: the term `θ_ξ(f; n(c, z) g, h)` is
  `ψ(½ tr(z ξ* J_T ξ))` times the value of `θ₀` at a Heisenberg translate of the matrix slice of
  `ω_{a,b}(g, h) f` at `x_T⁻¹ ξ`.
* `TauCeti.IsotropicSplitting.thetaTerm_adelicCenter_mul`:
  `θ_ξ(f; z_D(M) g, h) = ψ(tr(-j ξ* J_T ξ M)) θ_ξ(f; g, h)`.
* `TauCeti.IsotropicSplitting.HasIntegrableTerms.adelicCenter_mul`: integrability of the terms is
  preserved by `g ↦ z_D(M) g`.
* `TauCeti.IsotropicSplitting.integral_mul_adelicCenter_mul_eq_tsum`: for data with integrable
  terms against an a.e. strongly measurable weight `y`,
  `F(z_D(M) g) = ∑_ξ ψ(tr(-j ξ* J_T ξ M)) ∫ θ_ξ(f; g, h) y(h) dν(h)`.
* `TauCeti.IsotropicSplitting.centerCoeff_eq_tsum_of_eq_tsum`: for `j ≠ 0` in `E`, if
  `F(z_D(M) g) = ∑_i ψ(tr(-j L_i M)) c_i` with `∑ ‖c_i‖ < ∞`, the coefficient of `F` at `j β` is
  `∑_{L_i = β} c_i`.
* `TauCeti.IsotropicSplitting.centerCoeff_pairWeilRep_eq_tsum`: the coefficient at `j β` of the
  theta kernel `k ↦ θ(ω_{a,b}(k, h) f)` is `∑_{ξ* J_T ξ = β} θ_ξ(f; g, h)`.
* `TauCeti.IsotropicSplitting.centerCoeff_integral_eq_tsum`: for data with integrable terms
  against an a.e. strongly measurable weight `y`, the coefficient of `F` at `j β` is
  `∑_{ξ* J_T ξ = β} ∫ θ_ξ(f; g, h) y(h) dν(h)`.
* `TauCeti.IsotropicSplitting.centerCoeff_eq_integral_rationalFrameStabilizer`: for `y` measurable
  and left invariant under `Γ_T`, `ν` the measure of `[T]` and `ξ* J_T ξ` invertible, the term of
  `ξ` times `y` is integrable over `Stab(ξ)(E) \ G(s′)`, and the coefficient at `j ξ* J_T ξ` is its
  integral there.

## References

* P. Walls, *The theta correspondence, periods of automorphic forms and special values of standard
  automorphic L-functions*, arXiv:1501.01565 (2015), Section 2.1 and Proposition 2.1.1.
* S. Rallis, *On the Howe duality conjecture*, Compositio Math. 51 (1984), 333-399, Section 1.1.

## Attribution

Ported from `New.Space.Splitting.thetaTerm_radicalCentre_mul`,
`New.Space.Splitting.integral_pairTheta_radicalCentre_mul`,
`New.Space.Splitting.centreCoeff_integral_eq_tsum` and
`New.Space.Splitting.centreCoeff_eq_integral_ratStabilizer` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the subgroup of `G(s′)` in the unfolding may
also be given by a membership criterion (`centreCoeff_eq_integral_stabilizer`); here it is
`TauCeti.FramedHermitianSpace.rationalFrameStabilizer`, characterized by
`TauCeti.FramedHermitianSpace.mem_rationalFrameStabilizer_iff`. The expansion for the kernel
itself, `TauCeti.IsotropicSplitting.centerCoeff_pairWeilRep_eq_tsum`, is the centre step of
`New.Exchange.hasSum_constTermAt` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of the same
repository and commit. The centre law is the case `c = 0` of the law for `n(c, z)`, the
unipotent factor of `New.Exchange.thetaTerm_localDatum_of_eq_stdDatum` in
`src/New/Determinant/Exchange/LargeTriple.lean` of the same repository and commit.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

omit [NumberField E] [IsCMField E] [DecidableEq p] in
/-- Half the trace of `(-2 j N) β` is the trace of `(-j β) N`, in any commutative algebra over `E`
in which `2` is invertible. -/
private theorem invOf_two_mul_trace_smul_mul_map {R : Type*} [CommRing R] [Algebra E R]
    [Invertible (2 : R)] (j : E) (β : Matrix p p E) (N : Matrix p p R) :
    ⅟2 * ((algebraMap E R (-(2 * j)) • N) * β.map (algebraMap E R)).trace =
      ((-(j • β)).map (algebraMap E R) * N).trace := by
  have hmap : (-(j • β)).map (algebraMap E R) = algebraMap E R (-j) • β.map (algebraMap E R) := by
    ext
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, map_neg,
      map_mul, neg_mul]
  simp only [hmap, Matrix.smul_mul, trace_smul, smul_eq_mul, map_neg, map_mul, map_ofNat,
    trace_mul_comm N]
  linear_combination (-(algebraMap E R j * (β.map (algebraMap E R) * N).trace)) *
    invOf_mul_self (2 : R)

section Law

variable [μ.IsAddRightInvariant] (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The term of the kernel at a unipotent translate.** For adelic matrices `c`, `z`, with
`X = x_T⁻¹ ξ`,
`θ_ξ(f; n(c, z) g, h) = ψ(½ tr(z ξ* J_T ξ)) θ₀(ϱ(X c* ε₀) (ω_{a,b}(g, h) f)[X])`, where `ε₀` is
`diag(s₀)` at the infinite places and `1` at the finite places. Here `θ` is invariant under the
rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a finite
right-invariant measure on its core quotient, and `μ` is right-invariant. -/
theorem thetaTerm_adelicUnipotent_mul
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s') :
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f
        (D.adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j c z * g) ξ h =
      (adeleAddChar E (⅟2 * (z.1 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace,
        ⅟2 * (z.2 * (ξᴴ * T.gram * ξ).map (algebraMap E _)).trace) : ℂ) *
      θ₀ (W.dataHeisenbergRep (pairSigns s' s₀) (adelicUncurry E n' n₀
          ((((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.1ᴴ *
              diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)),
            (((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) * c.2ᴴ))
        (D.homSlice T W μ θ θ₀
          (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
            ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
          (W.pairWeilRep s s' a b h₄ h₇ (g, h) f))) := by
  have h_split (u : adelicUnitaryGroup E s) : W.pairWeilRep s s' a b h₄ h₇ (u * g, h) f =
      W.pairWeilRep s s' a b h₄ h₇ (u, 1) (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) := by
    rw [show (u * g, h) = (u, 1) * (g, h) by simp, map_mul, mul_apply_eq_comp]
  rw [thetaTerm_def, h_split, D.homSlice_pairWeilRep_adelicUnipotent T W μ hθ hθ₀ h₄ h₇ a b,
    map_smul, smul_eq_mul, T.pairing_rationalFrameCoords_fst, T.pairing_rationalFrameCoords_snd,
    adeleAddChar_apply, Circle.coe_mul]

include hθ hθ₀ in
/-- **The centre law of the terms of the theta kernel.** Translating `g` by the central element
`z_D(M)` multiplies the term of the rational matrix `ξ` by the standard additive character of
`tr(-j β M)`, where `β = ξ* J_T ξ` is the Gram matrix of `ξ` and `j` the imaginary unit of the Weil
data: `θ_ξ(f; z_D(M) g, h) = ψ(tr(-j β M)) θ_ξ(f; g, h)`. Here the trace pairs with the archimedean
and the finite components of `M`; `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀`
is a theta functional of `Hom(V₀, T)` for a finite right-invariant measure on its core quotient,
and `μ` is right-invariant. -/
theorem thetaTerm_adelicCenter_mul (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E)
    (h : adelicUnitaryGroup E s') :
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f (D.adelicCenter M * g) ξ h =
      (adeleAddChar E (((-(W.j • (ξᴴ * T.gram * ξ))).map (algebraMap E _) * M.1).trace,
        ((-(W.j • (ξᴴ * T.gram * ξ))).map (algebraMap E _) * M.2).trace) : ℂ) *
        D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h := by
  let j : Eˣ := Units.mk0 W.j W.j_ne_zero
  have hj : star (j : E) = -j := W.star_j
  -- `z_D(M) = n(0, -2 j M)`, so the Heisenberg translate in the unipotent law is trivial.
  rw [D.adelicCenter_eq_adelicUnipotent_smul hj,
    D.thetaTerm_adelicUnipotent_mul T W μ a b h₄ h₇ hθ hθ₀, thetaTerm_def]
  simp only [Prod.fst_zero, Prod.snd_zero, conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
    Prod.mk_zero_zero, map_zero, HeisenbergDatum.Representation.zero_apply, j, Units.val_mk0,
    invOf_two_mul_trace_smul_mul_map]

include hθ hθ₀ in
/-- Translating `g` by the central element `z_D(M)` preserves integrability of the terms: the terms
at `z_D(M) g` differ from those at `g` by factors of modulus one
(`TauCeti.IsotropicSplitting.thetaTerm_adelicCenter_mul`). -/
theorem HasIntegrableTerms.adelicCenter_mul [MeasurableSpace (adelicUnitaryGroup E s')]
    {ν : Measure (adelicUnitaryGroup E s')} {f : W.spaceOfData (pairSigns s' s)}
    {g : adelicUnitaryGroup E s} {y : adelicUnitaryGroup E s' → ℂ}
    (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f g y)
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f (D.adelicCenter M * g) y := by
  simpa only [hasIntegrableTerms_iff, D.thetaTerm_adelicCenter_mul T W μ a b h₄ h₇ hθ hθ₀,
    mul_assoc, eNorm_mul, Circle.eNorm_coe, one_mul] using hf

end Law

section Fibre

/-- **Fourier coefficients along the centre from a character expansion.** Let `j ∈ E` be nonzero
and `(L i)` a family of matrices in `M_p(E)`. If `F(z_D(M) g) = ∑_i ψ(tr(-j L_i M)) c_i` for every
adelic `M ∈ M_p(𝔸)`, with `∑_i ‖c_i‖ < ∞`, then for every `β ∈ M_p(E)` the Fourier coefficient of
`F` at `j β` along the centre, at `g`, is the sum of the `c_i` over the `i` with `L_i = β`. -/
theorem centerCoeff_eq_tsum_of_eq_tsum {ι : Type*} (L : ι → Matrix p p E) {j : E} (hj : j ≠ 0)
    {F : adelicUnitaryGroup E s → ℂ} {g : adelicUnitaryGroup E s} {c : ι → ℂ}
    (hc : Summable fun i ↦ ‖c i‖)
    (hF : ∀ M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E],
      F (D.adelicCenter M * g) = ∑' i,
        (adeleAddChar E (((-(j • L i)).map (algebraMap E _) * M.1).trace,
          ((-(j • L i)).map (algebraMap E _) * M.2).trace) : ℂ) * c i)
    (β : Matrix p p E) :
    D.centerCoeff (j • β) F g = ∑' i : {i | L i = β}, c i := by
  -- The character `ψ(tr(j β M))` of the coefficient is the inverse of that of `-j β`; the term of
  -- `i` carries the character of `-j L_i`, and these labels agree exactly on the fibre.
  have h_neg (L : Matrix p p E) (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
      (adeleAddChar E ((L.map (algebraMap E _) * M.1).trace,
        (L.map (algebraMap E _) * M.2).trace) : ℂ) =
        (adeleAddChar E (((-L).map (algebraMap E _) * M.1).trace,
          ((-L).map (algebraMap E _) * M.2).trace) : ℂ)⁻¹ := by
    rw [← matrixProdTracePairing_apply, ← matrixProdTracePairing_apply, matrixProdTracePairing_neg,
      AddChar.map_neg_eq_inv, Circle.coe_inv, inv_inv]
  have h_fibre : {i | -(j • L i) = -(j • β)} = {i | L i = β} :=
    Set.ext fun i ↦ by simp only [Set.mem_ofPred_eq, neg_inj, smul_right_inj hj]
  rw [centerCoeff_def, ← h_fibre, ← quotientMean_inv_mul_tsum_adeleAddChar_trace_mul _ _ _ hc]
  congr with M
  rw [h_neg, hF]

end Fibre

section Coefficient

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  [MeasurableSpace (adelicUnitaryGroup E s')] [OpensMeasurableSpace (adelicUnitaryGroup E s')]

include hθ hθ₀ in
/-- **The theta lift at a central translate.** If `f` has integrable terms at `g` against an a.e.
strongly measurable weight `y`, then
`∫ θ(ω_{a,b}(z_D(M) g, h) f) y(h) dν(h) = ∑_ξ ψ(tr(-j ξ* J_T ξ M)) ∫ θ_ξ(f; g, h) y(h) dν(h)`,
the sum running over the rational `n′ × p` matrices `ξ`. The hypotheses on `θ`, `θ₀` and `μ` are
those of `TauCeti.IsotropicSplitting.hasSum_thetaTerm`. -/
theorem integral_mul_adelicCenter_mul_eq_tsum {ν : Measure (adelicUnitaryGroup E s')}
    {f : W.spaceOfData (pairSigns s' s)} {g : adelicUnitaryGroup E s}
    {y : adelicUnitaryGroup E s' → ℂ} (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f g y)
    (hy : AEStronglyMeasurable y ν) (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    ∫ h, θ (W.pairWeilRep s s' a b h₄ h₇ (D.adelicCenter M * g, h) f) * y h ∂ν =
      ∑' ξ : Matrix n' p E,
        (adeleAddChar E (((-(W.j • (ξᴴ * T.gram * ξ))).map (algebraMap E _) * M.1).trace,
          ((-(W.j • (ξᴴ * T.gram * ξ))).map (algebraMap E _) * M.2).trace) : ℂ) *
          ∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h ∂ν := by
  rw [(hf.adelicCenter_mul D T W μ a b h₄ h₇ hθ hθ₀ M).integral_mul_eq_tsum D T W μ a b h₄ h₇
    hθ hθ₀ hy]
  simp only [D.thetaTerm_adelicCenter_mul T W μ a b h₄ h₇ hθ hθ₀, mul_assoc, integral_const_mul]

include hθ hθ₀ in
/-- **Fourier coefficients of theta lifts along the centre as sums over a Gram fibre.** Let `f`
have integrable terms at `g` against an a.e. strongly measurable weight `y` on `G(s′)`, for a
measure `ν`. Then for every
`β ∈ M_p(E)`, the Fourier coefficient at `j β` of the theta lift
`k ↦ ∫ θ(ω_{a,b}(k, h) f) y(h) dν(h)`, at `g`, is the sum, over the rational `n′ × p` matrices `ξ`
with `ξ* J_T ξ = β`, of `∫ θ_ξ(f; g, h) y(h) dν(h)`. Here `j` is the imaginary unit of the Weil
data, and the hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.hasSum_thetaTerm`. -/
theorem centerCoeff_integral_eq_tsum {ν : Measure (adelicUnitaryGroup E s')}
    {f : W.spaceOfData (pairSigns s' s)} {g : adelicUnitaryGroup E s}
    {y : adelicUnitaryGroup E s' → ℂ} (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f g y)
    (hy : AEStronglyMeasurable y ν) (β : Matrix p p E) :
    D.centerCoeff (W.j • β) (fun k ↦ ∫ h, θ (W.pairWeilRep s s' a b h₄ h₇ (k, h) f) * y h ∂ν) g =
      ∑' ξ : {ξ : Matrix n' p E | ξᴴ * T.gram * ξ = β},
        ∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h ∂ν :=
  D.centerCoeff_eq_tsum_of_eq_tsum (fun ξ ↦ ξᴴ * T.gram * ξ) W.j_ne_zero
    (hf.summable_norm_integral D T W μ θ θ₀ a b h₄ h₇ hy)
    (fun M ↦ D.integral_mul_adelicCenter_mul_eq_tsum T W μ a b h₄ h₇ hθ hθ₀ hf hy M) β

end Coefficient

section Kernel

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **Fourier coefficients of the theta kernel along the centre as sums over a Gram fibre.** For
every `β ∈ M_p(E)`, the Fourier coefficient at `j β` along the centre of the theta kernel
`k ↦ θ(ω_{a,b}(k, h) f)`, at `g`, is the sum of the terms `θ_ξ(f; g, h)` over the rational
`n′ × p` matrices `ξ` with `ξ* J_T ξ = β`. Here `j` is the imaginary unit of the Weil data, and
the hypotheses on `θ`, `θ₀` and `μ` are those of `TauCeti.IsotropicSplitting.hasSum_thetaTerm`. -/
theorem centerCoeff_pairWeilRep_eq_tsum (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s') (β : Matrix p p E) :
    D.centerCoeff (W.j • β) (fun k ↦ θ (W.pairWeilRep s s' a b h₄ h₇ (k, h) f)) g =
      ∑' ξ : {ξ : Matrix n' p E | ξᴴ * T.gram * ξ = β},
        D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h := by
  refine D.centerCoeff_eq_tsum_of_eq_tsum (fun ξ ↦ ξᴴ * T.gram * ξ) W.j_ne_zero
    (c := fun ξ ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h)
    (D.hasSum_thetaTerm T W μ a b h₄ h₇ hθ hθ₀ f g h).summable.norm (fun M ↦ ?_) β
  rw [← (D.hasSum_thetaTerm T W μ a b h₄ h₇ hθ hθ₀ f (D.adelicCenter M * g) h).tsum_eq]
  simp only [D.thetaTerm_adelicCenter_mul T W μ a b h₄ h₇ hθ hθ₀]

end Kernel

section Stabilizer

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **Fourier coefficients of theta lifts along the centre as periods over stabilisers.** Let `ν`
be a Haar measure on `G(s′)`, `y` a measurable function on `G(s′)` left invariant under the rational
points `Γ_T`, and `f` a datum with integrable terms at `g` against `y` for the measure of `[T]`
(the cutoff measure of `Γ_T`). Let `ξ` be a rational `n′ × p` matrix with invertible Gram matrix
`ξ* J_T ξ`. Then `h ↦ θ_ξ(f; g, h) y(h)` is integrable for the measure of
`Stab(ξ)(E) \ G(s′)` (the cutoff measure of the rational stabiliser of `ξ`), and the Fourier
coefficient at `j ξ* J_T ξ` of the theta lift `k ↦ ∫_{[T]} θ(ω_{a,b}(k, h) f) y(h) dh`, at `g`, is
its integral there. The hypotheses on `θ`, `θ₀` and `μ` are those of
`TauCeti.IsotropicSplitting.hasSum_thetaTerm`. -/
theorem centerCoeff_eq_integral_rationalFrameStabilizer
    {ν : Measure (adelicUnitaryGroup E s')} [ν.IsHaarMeasure]
    {f : W.spaceOfData (pairSigns s' s)} {g : adelicUnitaryGroup E s}
    {y : adelicUnitaryGroup E s' → ℂ}
    (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ (T.rationalPoints.cutoffMeasure ν) f g y)
    (hy : Measurable y) (hΓ : ∀ γ ∈ T.rationalPoints, ∀ h, y (γ * h) = y h) {ξ : Matrix n' p E}
    (hξ : IsUnit (ξᴴ * T.gram * ξ)) :
    Integrable (fun h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h)
        ((T.rationalFrameStabilizer ξ).cutoffMeasure ν) ∧
      D.centerCoeff (W.j • (ξᴴ * T.gram * ξ))
          (fun k ↦ ∫ h, θ (W.pairWeilRep s s' a b h₄ h₇ (k, h) f) * y h
            ∂T.rationalPoints.cutoffMeasure ν) g =
        ∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h
          ∂(T.rationalFrameStabilizer ξ).cutoffMeasure ν := by
  -- By Witt's theorem the Gram fibre of `ξ` is one orbit of `U(J_T)(E)`, on which the terms times
  -- `y` are equivariant, so the sum over it unfolds.
  rw [D.centerCoeff_integral_eq_tsum T W μ a b h₄ h₇ hθ hθ₀ hf hy.aestronglyMeasurable]
  refine T.tsum_integral_gramFiber_eq_integral_rationalFrameStabilizer ξ hξ
    (fun Z h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g Z h * y h)
    ((D.continuous_thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ).measurable.mul hy)
    (fun γ h ↦ ?_) (Or.inl ((lintegral_mono fun h ↦ ?_).trans_lt
      ((D.hasIntegrableTerms_iff T W μ θ θ₀ a b h₄ h₇ _ f g y).mp hf)))
  · have hγ : T.rationalEmbedding γ ∈ T.rationalPoints := by
      rw [FramedHermitianSpace.rationalPoints_def]
      exact MonoidHom.mem_range.2 ⟨γ, rfl⟩
    rw [hΓ _ hγ h]
    exact congrArg (· * y h)
      (D.thetaTerm_mul_rationalEmbedding_mul T W μ a b h₄ h₇ hθ hθ₀ γ f g ξ h)
  · exact tsum_comp_le_tsum_of_injective Subtype.val_injective fun Z ↦
      ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g Z h * y h‖ₑ

end Stabilizer

end IsotropicSplitting

end TauCeti
