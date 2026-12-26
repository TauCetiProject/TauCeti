/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Variation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Along
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Piecewise
import TauCeti.Analysis.Calculus.FDeriv.InitialPositivity
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.EndpointVariation
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Exponential variations of a curve

Let `γ : ℝ → M` be a curve in a Riemannian manifold and `V` a tangent field along `γ`. The
**exponential variation** `TauCeti.Manifold.exponentialVariation I γ V` is the two-parameter
family `(s, t) ↦ exp_(γ t) (s • V t)`. Its central curve is `γ` and its variation field is `V`.
It is jointly `C^n` at every point `(s, t)` with `s • V t` in the domain of the exponential map
at `γ t`, as soon as the lift of `V` to the tangent bundle is `C^n` at `t`. In particular it is
`C^n` along the central curve. Neither completeness nor a normal neighbourhood containing the
curve is needed.

For each `t`, the transverse curve `s ↦ exp_(γ t) (s • V t)` is the maximal geodesic from `γ t`
with initial velocity `V t`. Over an open set `S` of parameters `t` on which the lift of `V` is
continuous, the pairs `(s, t)` with `s • V t` in the domain of the exponential map at `γ t` form an
open subset of the plane, on which the exponential variation is as regular as the lift of `V`.
When `γ` is a curve in a surface and `V` a unit normal field along it, this is the map of the
Fermi coordinates of `γ`. If `γ` lies on the zero set of a function `ρ` whose derivative is
positive on `V`, the transverse geodesics from all the points of `γ` near a given one enter
`{ρ > 0}` at once and stay there on a common initial interval: for instance, normal geodesics
leaving the boundary of a domain inwards enter the domain.

Combined with an endpoint correction in a chart, the exponential variation realizes every `C^n`
field `V` along `γ` on the segment between `a` and `b ≠ a` as the variation field of a `C^n`
variation whose curves pass through a prescribed curve `σ` at parameter `a` for `s` near `0`,
with `σ 0 = γ a` and velocity `V a`, and follow the geodesic `s ↦ exp_(γ b) (s • V b)` at
parameter `b`, which is fixed when `V b = 0`. The prescribed moving endpoint may be either end.
For two fields `V, W` on adjacent intervals `[a, c]` and `[c, b]`, with `a < c ≤ b` and
`V c = W c`, the two variation branches can be chosen with matching moving vertices at `c`,
while the left endpoint follows `σ` near `0` and the right endpoint is fixed when `W b = 0`.
The assembled family agrees with each branch on its closed interval. This realizes fields
with a corner as piecewise curve variations for variational arguments.

Every continuous piecewise `C^n` interval section also has an exponential realization on a
common interval of variation parameters. A finite partition witnesses joint `C^n` regularity
within each closed piece, and every nearby curve is piecewise `C^n`. The construction uses
only the interval values of the section; any endpoint where the section vanishes is fixed.

## Main definitions and results

* `TauCeti.Manifold.exponentialVariation`: the exponential variation of a curve along a field.
* `TauCeti.Manifold.exponentialVariation_eq_riemannianExpAlong`: it is the exponential map along
  the field over the curve (`TauCeti.Manifold.riemannianExpAlong`), with the parameters swapped;
  its open domain, regularity and transverse geodesics are deduced from that general map.
* `TauCeti.Manifold.exponentialVariation_zero`: its central curve is the original curve.
* `TauCeti.Manifold.variationField_exponentialVariation` and
  `TauCeti.Manifold.variationField_exponentialVariation_eq`: its variation field is the given field.
* `TauCeti.Manifold.contMDiffAt_exponentialVariation`: its joint regularity on the domain of the
  exponential map.
* `TauCeti.Manifold.contMDiffAt_exponentialVariation_zero`: its joint regularity along the
  central curve.
* `TauCeti.Manifold.exponentialVariation_apply_eq_of_eq`: an endpoint-periodic field has
  exponential variation with equal endpoint values; with the regularity and domain hypotheses of
  the homotopy results, these are closed loops.
* `TauCeti.Manifold.eventually_forall_smul_mem_expDomain` and
  `TauCeti.Manifold.eventually_forall_unitInterval_smul_mem_expDomain`: scaled field values stay
  in the exponential domain for all small parameters, uniformly on an interval (and on a unit
  interval in the factor).
* `TauCeti.Manifold.contMDiffOn_exponentialVariation_of_mem_expDomain`: a fixed slice of the
  exponential variation is `C^n` on `S` when its scaled values stay in the exponential domain on
  `S`.
* `TauCeti.Manifold.isGeodesicCurveOnFrom_exponentialVariation`: its transverse curves are the
  geodesics leaving the curve with the velocities given by the field.
* `TauCeti.Manifold.acceleration_exponentialVariation_zero`: its transverse curves have zero
  covariant acceleration at `s = 0`.
* `TauCeti.Manifold.isLocalMin_pathELength_exponentialVariation_of_eq_edist`: a length-minimizing
  curve is a local minimum along fixed-endpoint exponential variations.
* `TauCeti.Manifold.isFixedEndpointVariation_exponentialVariation`: when `V` has a `ContMDiffAt`
  lift at every point of `uIcc a b` (including both endpoints) and vanishes at `a` and `b`, the
  exponential variation is a fixed-endpoint variation.
* `TauCeti.Manifold.exists_contMDiffAt_exponentialVariation_eqOn`: a closed-interval `C^k`
  section lift agrees on `uIcc a b` with a two-sided `C^k` lift having the same exponential
  variation on `uIcc a b`.
* `TauCeti.Manifold.isOpen_setOfPred_smul_mem_expDomain`: its natural domain over an open set of
  parameters is open.
* `TauCeti.Manifold.contMDiffOn_exponentialVariation`: its joint regularity on that domain.
* `TauCeti.Manifold.eventually_pos_on_initial_interval_comp_exponentialVariation`: its transverse
  geodesics from a zero set of `ρ` enter `{ρ > 0}` on a common initial interval.
* `TauCeti.Manifold.exists_contMDiffAt_variationField_eq`: every `C^n` field along a curve is the
  variation field of a `C^n` variation with a prescribed moving endpoint at either end.
* `TauCeti.Manifold.exists_contMDiffAt_variationField_pair_eq`: two fields agreeing at their
  join are realized by a piecewise family with regular branches and matching moving vertices.
* `TauCeti.Manifold.PiecewiseContMDiffSectionAlong.exists_contMDiffOn_variationField_eq`:
  a piecewise smooth interval section is realized on a finite partition, with a common
  interval of variation parameters and its exact exponential endpoint values.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 5 (tubular neighbourhoods and Fermi coordinates) and Chapter 6 (variations of curves).
-/

public section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t))

variable (I) in
/-- The exponential variation `(s, t) ↦ exp_(γ t) (s • V t)` of the curve `γ` along the tangent
field `V`. -/
def exponentialVariation (s t : ℝ) : M :=
  riemannianExp I M (γ t) (s • V t)

omit [I.Boundaryless] [T2Space M] in
/-- The defining formula of the exponential variation. -/
@[simp]
theorem exponentialVariation_apply (s t : ℝ) :
    exponentialVariation I γ V s t = riemannianExp I M (γ t) (s • V t) :=
  (rfl)

omit [I.Boundaryless] [T2Space M] in
/-- The exponential variation is the exponential map along the field `V` over the curve `γ`, with
the two parameters swapped. -/
theorem exponentialVariation_eq_riemannianExpAlong (s t : ℝ) :
    exponentialVariation I γ V s t = riemannianExpAlong I γ V (t, s) :=
  (riemannianExpAlong_def (t, s)).symm

omit [I.Boundaryless] [T2Space M] in
/-- The natural domain of the exponential variation over a set `S` of parameters is that of the
exponential map along `V` over `γ`, with the parameters swapped. -/
theorem setOfPred_smul_mem_expDomain_eq_preimage_swap (S : Set ℝ) :
    {z : ℝ × ℝ | z.2 ∈ S ∧ z.1 • V z.2 ∈ expDomain I M (γ z.2)} =
      Prod.swap ⁻¹' (Prod.fst ⁻¹' S ∩ riemannianExpAlongDomain I γ V) := by
  ext z
  exact and_congr Iff.rfl (mem_riemannianExpAlongDomain (p := z.swap)).symm

omit [I.Boundaryless] [T2Space M] in
/-- The central curve of the exponential variation is the original curve. -/
@[simp]
theorem exponentialVariation_zero : exponentialVariation I γ V 0 = γ := by
  funext t
  simp only [exponentialVariation_apply, zero_smul, riemannianExp_zero]

/-- The variation field of the exponential variation is the given field. -/
@[simp]
theorem variationField_exponentialVariation (t : ℝ) :
    variationField I (exponentialVariation I γ V) t = V t := by
  rw [variationField_apply]
  exact curveVelocity_riemannianExp_smul_zero (γ t) (V t)

/-- The variation field of the exponential variation equals the given field as a function. -/
theorem variationField_exponentialVariation_eq :
    variationField I (exponentialVariation I γ V) = V :=
  funext (variationField_exponentialVariation γ V)

/-- The exponential variation is jointly `C^n` at every `(s, t)` with `s • V t` in the domain of
the exponential map at `γ t`, when the lift of `V` to the tangent bundle is `C^n` at `t`. -/
theorem contMDiffAt_exponentialVariation {n : ℕ∞} {s t : ℝ}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t)
    (hv : s • V t ∈ expDomain I M (γ t)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2) (s, t) := by
  have hinput : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent n
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (γ z.2) (z.1 • V z.2)) (s, t) :=
    contDiff_fst.contMDiff.contMDiffAt.smul_totalSpace
      (hV.comp (s, t) contDiff_snd.contMDiff.contMDiffAt)
  have hexp : ContMDiffAt I.tangent I n
      (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
      (TotalSpace.mk' E (γ t) (s • V t)) :=
    (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hv)).of_le (by exact_mod_cast le_top)
  exact hexp.comp (s, t) hinput

/-- The exponential variation is jointly `C^n` at every point `(0, t)` of the central curve where
the lift of `V` to the tangent bundle is `C^n`. -/
theorem contMDiffAt_exponentialVariation_zero {n : ℕ∞} {t : ℝ}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2) (0, t) :=
  contMDiffAt_exponentialVariation γ V hV (by simp)

omit [I.Boundaryless] [T2Space M] in
/-- Replacing the field `V` by `-V` reverses the variation parameter of the exponential
variation. -/
@[simp]
theorem exponentialVariation_neg (s : ℝ) :
    exponentialVariation I γ (-V) s = exponentialVariation I γ V (-s) := by
  funext t
  simp only [exponentialVariation_apply, Pi.neg_apply, smul_neg, neg_smul]

/-- For each `t`, the transverse curve `s ↦ exp_(γ t) (s • V t)` of the exponential variation is a
geodesic on the maximal geodesic interval of `V t`, leaving `γ t` with velocity `V t`. -/
theorem isGeodesicCurveOnFrom_exponentialVariation (t : ℝ) :
    IsGeodesicCurveOnFrom I (fun s ↦ exponentialVariation I γ V s t)
      (geodesicInterval I M (γ t) (V t)) (γ t) (V t) := by
  rw [show (fun s ↦ exponentialVariation I γ V s t) = maximalGeodesic I M (γ t) (V t) from
    funext fun s ↦ (exponentialVariation_eq_riemannianExpAlong γ V s t).trans
      (congrFun (riemannianExpAlong_mk t) s)]
  exact isGeodesicCurveOnFrom_maximalGeodesic (γ t) (V t)

/-- At `s = 0`, every transverse curve `s ↦ exp_(γ t) (s • V t)` of the exponential variation has
zero covariant acceleration. -/
@[simp]
theorem acceleration_exponentialVariation_zero (t : ℝ) :
    acceleration (leviCivitaConnection I M) (fun s ↦ exponentialVariation I γ V s t) 0 = 0 := by
  have hcurve : (fun s ↦ exponentialVariation I γ V s t) = maximalGeodesic I M (γ t) (V t) := by
    funext s
    rw [exponentialVariation_apply, riemannianExp_smul]
  rw [hcurve]
  exact acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval

/-- If `V` vanishes at `a` and `b` and its tangent-bundle lift is `ContMDiffAt` (`C^n`) at every
point of `uIcc a b`, including both endpoints `a` and `b` (two-sided regularity rather than mere
`ContMDiffOn`), then its exponential variation is a `C^n` fixed-endpoint variation between `a`
and `b`. -/
theorem isFixedEndpointVariation_exponentialVariation {n : ℕ∞} {a b : ℝ}
    (hV : ∀ t ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t)
    (ha : V a = 0) (hb : V b = 0) :
    IsFixedEndpointVariation I n (exponentialVariation I γ V) a b where
  contMDiffAt t ht := contMDiffAt_exponentialVariation_zero γ V (hV t ht)
  eventually_apply_left := Eventually.of_forall fun s ↦ by
    simp only [exponentialVariation_apply, ha, smul_zero, riemannianExp_zero]
  eventually_apply_right := Eventually.of_forall fun s ↦ by
    simp only [exponentialVariation_apply, hb, smul_zero, riemannianExp_zero]

/-- A length-minimizing curve is a local minimum of length under an exponential
variation whose field vanishes at the endpoints. -/
theorem isLocalMin_pathELength_exponentialVariation_of_eq_edist
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [PseudoEMetricSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    {V : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t)
    (ha : V a = 0) (hb : V b = 0)
    (hmin : Manifold.pathELength I γ a b = edist (γ a) (γ b)) :
    IsLocalMin (fun s ↦ Manifold.pathELength I (exponentialVariation I γ V s) a b) 0 := by
  let F := exponentialVariation I γ V
  have hF := isFixedEndpointVariation_exponentialVariation (I := I) (γ := γ) (V := V)
    hV ha hb
  obtain ⟨U, V', hU, _, h0, hV', hsm⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (by simp) hF.contMDiffAt
  filter_upwards [hU.mem_nhds h0, hF.eventually_apply_left,
    hF.eventually_apply_right] with s hs hsa hsb
  have hcurve : ContMDiffOn 𝓘(ℝ) I 1 (F s) (Icc a b) :=
    hsm.comp (contDiff_prodMk_right s).contMDiff.contMDiffOn
      (fun t ht ↦ ⟨hs, hV' (Icc_subset_uIcc ht)⟩)
  have hdist := TauCeti.IsRiemannianManifold.edist_le_pathELength hcurve hab
  rw [exponentialVariation_zero, hmin]
  simpa only [F, hsa, hsb, exponentialVariation_zero] using hdist

omit [T2Space M] in
/-- A `C^k` (`k : ℕ`) section lift `(γ, V)` on `uIcc a b` agrees on `uIcc a b` with a pair
`(γ', V')` whose tangent-bundle lift is two-sided `C^k` at every point of `uIcc a b`, and whose
exponential variation agrees with `exponentialVariation I γ V` on `uIcc a b` for every `s`. -/
theorem exists_contMDiffAt_exponentialVariation_eqOn {k : ℕ} {a b : ℝ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent k (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b)) :
    ∃ (γ' : ℝ → M) (V' : ∀ t, TangentSpace I (γ' t)),
      (∀ t ∈ uIcc a b,
        ContMDiffAt 𝓘(ℝ, ℝ) I.tangent k (fun r ↦ TotalSpace.mk' E (γ' r) (V' r)) t) ∧
      (∀ t ∈ uIcc a b, TotalSpace.mk' E (γ' t) (V' t) = TotalSpace.mk' E (γ t) (V t)) ∧
      ∀ s, EqOn (exponentialVariation I γ' V' s) (exponentialVariation I γ V s) (uIcc a b) := by
  have : IsManifold I.tangent k (TangentBundle I M) :=
    IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨σ, hσ, hEq⟩ := hV.exists_contMDiffAt_Icc
  refine ⟨fun t ↦ (σ t).proj, fun t ↦ (σ t).snd, hσ, fun t ht ↦ hEq ht, fun s t ht ↦ ?_⟩
  exact congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj (s • z.snd)) (hEq ht)

/-- Let `S` be an open set of parameters on which the lift of `V` to the tangent bundle is
continuous. The pairs `(s, t)` with `t ∈ S` and `s • V t` in the domain of the exponential map at
`γ t` form an open subset of the plane. -/
theorem isOpen_setOfPred_smul_mem_expDomain {S : Set ℝ} (hS : IsOpen S)
    (hV : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V t)) S) :
    IsOpen {z : ℝ × ℝ | z.2 ∈ S ∧ z.1 • V z.2 ∈ expDomain I M (γ z.2)} := by
  rw [setOfPred_smul_mem_expDomain_eq_preimage_swap]
  exact (isOpen_inter_riemannianExpAlongDomain hS hV).preimage continuous_swap

/-- If the lift of `V` to the tangent bundle is `C^n` on a set `S` of parameters, the exponential
variation is jointly `C^n` on the set of pairs `(s, t)` with `t ∈ S` and `s • V t` in the domain of
the exponential map at `γ t`. -/
theorem contMDiffOn_exponentialVariation {n : ℕ∞} {S : Set ℝ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (V t)) S) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2)
      {z : ℝ × ℝ | z.2 ∈ S ∧ z.1 • V z.2 ∈ expDomain I M (γ z.2)} := by
  have hfun : (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2) =
      riemannianExpAlong I γ V ∘ Prod.swap :=
    funext fun z ↦ exponentialVariation_eq_riemannianExpAlong γ V z.1 z.2
  have hswap : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) n (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_snd.prodMk contMDiff_fst
  rw [hfun, setOfPred_smul_mem_expDomain_eq_preimage_swap]
  exact (contMDiffOn_riemannianExpAlong_of_contMDiffOn hV).comp hswap.contMDiffOn fun _ hz ↦ hz

/-- The derivative at `s = 0` of a function `f` along the transverse geodesic
`s ↦ exp_(γ t) (s • V t)` is the derivative of `f` at `γ t` in the direction `V t`. -/
theorem hasDerivAt_comp_exponentialVariation_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : M → F} {t : ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, F) f (γ t)) :
    HasDerivAt (fun s ↦ f (exponentialVariation I γ V s t)) (mvfderiv I f (γ t) (V t)) 0 := by
  have key (x : M) (hx : exponentialVariation I γ V 0 t = x)
      (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) :
      HasDerivAt (fun s ↦ f (exponentialVariation I γ V s t)) (mvfderiv I f x (V t)) 0 := by
    subst hx
    exact hasDerivAt_comp_curve hf
      ((isGeodesicCurveOnFrom_exponentialVariation γ V t).hasMFDerivAt_zero
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval))
  exact key (γ t) (by simp) hf

/-- **Transverse geodesics enter a superlevel set at once.** Let `ρ` be a `C¹` function vanishing
on `γ` near `t`, whose derivative at `γ t` is positive on `V t`, and let the lift of `V` be `C¹` at
`t`. Then there is `τ > 0` such that `ρ (exp_(γ u) (s • V u)) > 0` for all `u` near `t` and all
`s ∈ (0, τ]`. -/
theorem eventually_pos_on_initial_interval_comp_exponentialVariation {t : ℝ} {ρ : M → ℝ}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1 (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t)
    (hρ : ContMDiffAt I 𝓘(ℝ, ℝ) 1 ρ (γ t)) (hzero : ∀ᶠ u in 𝓝 t, ρ (γ u) = 0)
    (hpos : 0 < mvfderiv I ρ (γ t) (V t)) :
    ∃ τ > 0, ∀ᶠ u in 𝓝 t, ∀ s ∈ Ioc 0 τ, 0 < ρ (exponentialVariation I γ V s u) := by
  have hρ' : ContMDiffAt I 𝓘(ℝ, ℝ) 1 ρ (exponentialVariation I γ V 0 t) := by
    simpa only [exponentialVariation_zero] using hρ
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.2 z.1) (t, 0) :=
    (contMDiffAt_exponentialVariation_zero γ V hV).comp (t, 0)
      (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
  have hφ : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ ρ (exponentialVariation I γ V z.2 z.1)) (t, 0) :=
    contMDiffAt_iff_contDiffAt.1 (hρ'.comp (t, 0) hG)
  have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ))
  have hd := (hφ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  rw [← hd.unique (hasDerivAt_comp_exponentialVariation_zero γ V
    (hρ.mdifferentiableAt one_ne_zero))] at hpos
  obtain ⟨τ, hτ, -, h⟩ := TauCeti.eventually_pos_on_initial_interval_of_partial_deriv_pos
    zero_lt_one hφ hpos (hzero.mono fun u hu ↦ by simpa only [exponentialVariation_zero] using hu)
  exact ⟨τ, hτ, h.mono fun u hu s hs ↦ hu s (by rwa [zero_add])⟩

/-- **Realization of a field with a moving endpoint.** Let `γ` be continuous at `a`, and let
`σ` be `C^n` at `0`, with `1 ≤ n`, `σ 0 = γ a` and velocity `V a` at `0`. For `a ≠ b` there is a
variation of `γ` with variation field `V` at every parameter. It is jointly `C^n` at `(0, t)`
wherever the lift of `V` to the tangent bundle is `C^n` at `t`. Its curves pass through `σ s`
at `a` for `s` near `0` and through `exp_(γ b) (s • V b)` at `b`. In particular the endpoint at
`b` is fixed when `V b = 0`. -/
theorem exists_contMDiffAt_variationField_eq {n : ℕ∞} (hn : 1 ≤ n) {σ : ℝ → M} {a b : ℝ}
    (hab : a ≠ b) (hγ : ContinuousAt γ a)
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I n σ 0) (hbase : γ a = σ 0) (hvel : curveVelocity I σ 0 = V a) :
    ∃ F : ℝ → ℝ → M, F 0 = γ ∧
      (∀ t, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) ∧
      (∀ᶠ s in 𝓝 0, F s a = σ s) ∧ (∀ s, F s b = exponentialVariation I γ V s b) ∧
      ∀ t, variationField I F t = V t := by
  have hslice (t : ℝ) :
      ContMDiffAt 𝓘(ℝ, ℝ) I n (fun s ↦ exponentialVariation I γ V s t) 0 :=
    (contMDiffAt_riemannianExp_smul_zero (γ t) (V t)).of_le (by exact_mod_cast le_top)
  obtain ⟨F, hF₀, hF, hFa, hFb, hFV⟩ := exists_contMDiffAt_endpointCorrection hab
    (by simpa only [exponentialVariation_zero] using hγ) (hslice a) hσ
    (by rw [exponentialVariation_zero]; exact hbase)
  refine ⟨F, hF₀.trans (exponentialVariation_zero γ V),
    fun t ht ↦ hF t (contMDiffAt_exponentialVariation_zero γ V ht), hFa, hFb, fun t ↦ ?_⟩
  exact (hFV hn (by rw [variationField_exponentialVariation]; exact hvel) t
    ((hslice t).mdifferentiableAt (by exact_mod_cast (zero_lt_one.trans_le hn).ne'))).trans
      (variationField_exponentialVariation γ V t)

/-- Two fields `V, W` whose tangent-bundle lifts are `C^n`, `1 ≤ n`, on `Icc a c` and
`Icc c b`, respectively, with `a < c ≤ b` and `V c = W c`, are realized by variation branches
jointly `C^n` along `{0} × Icc a c` and `{0} × Icc c b`, with matching moving vertices.
If `σ` is `C^n` at `0`, starts at `γ a` and has velocity `V a`, the left endpoint follows
`σ s` for `s` near `0`. The assembled family ends at `exp_(γ b) (s • W b)`, so its terminal
value is fixed when `W b = 0`. The central curves and both variation fields remain exact.
The assembled family `F` agrees with the branches on `Icc a c` and `Icc c b`, respectively. -/
theorem exists_contMDiffAt_variationField_pair_eq (W : ∀ t, TangentSpace I (γ t))
    {n : ℕ∞} (hn : 1 ≤ n) {σ : ℝ → M} {a c b : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hV : ∀ t ∈ Icc a c, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t)
    (hW : ∀ t ∈ Icc c b, ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) t)
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I n σ 0) (hbase : γ a = σ 0)
    (hvel : curveVelocity I σ 0 = V a) (hjoin : V c = W c) :
    ∃ F G₁ G₂ : ℝ → ℝ → M, F 0 = γ ∧ G₁ 0 = γ ∧ G₂ 0 = γ ∧
      (∀ s, EqOn (F s) (G₁ s) (Icc a c)) ∧
      (∀ s, EqOn (F s) (G₂ s) (Icc c b)) ∧
      (∀ t ∈ Icc a c,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ G₁ z.1 z.2) (0, t)) ∧
      (∀ t ∈ Icc c b,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I n (fun z : ℝ × ℝ ↦ G₂ z.1 z.2) (0, t)) ∧
      (∀ᶠ s in 𝓝 0, G₁ s a = σ s) ∧ (∀ s, G₁ s c = G₂ s c) ∧
      (∀ s, G₂ s b = exponentialVariation I γ W s b) ∧
      (∀ t ∈ Icc a c, variationField I G₁ t = V t) ∧
      (∀ t ∈ Icc c b, variationField I G₂ t = W t) ∧
      (∀ s, F s b = exponentialVariation I γ W s b) := by
  have hγa : ContinuousAt γ a :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp
      (hV a ⟨le_rfl, hac.le⟩).continuousAt
  obtain ⟨G₁, hG₁₀, hG₁, hG₁a, hG₁c, hG₁V⟩ :=
    exists_contMDiffAt_variationField_eq γ V hn hac.ne hγa hσ hbase hvel
  have hmatch (s : ℝ) : G₁ s c = exponentialVariation I γ W s c := by
    rw [hG₁c]
    simp only [exponentialVariation_apply, hjoin]
  let F : ℝ → ℝ → M := fun s t ↦ if t ≤ c then G₁ s t else exponentialVariation I γ W s t
  have hF₂ (s : ℝ) : EqOn (F s) (exponentialVariation I γ W s) (Icc c b) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simpa only [F, le_refl, ↓reduceIte] using hmatch s
    · simp only [F, ite_eq_right (not_le.mpr h)]
  refine ⟨F, G₁, exponentialVariation I γ W, ?_, hG₁₀, exponentialVariation_zero γ W,
    ?_, hF₂, fun t ht ↦ hG₁ t (hV t ht),
    fun t ht ↦ contMDiffAt_exponentialVariation_zero γ W (hW t ht),
    hG₁a, hmatch, fun _ ↦ rfl, fun t _ ↦ hG₁V t,
    fun t _ ↦ variationField_exponentialVariation γ W t,
    fun s ↦ hF₂ s ⟨hcb, le_rfl⟩⟩
  · funext t
    simp only [F, hG₁₀, exponentialVariation_zero, ite_self]
  · intro s t ht
    simp only [F, ite_eq_left ht.2]

/-- Compactness gives a common variation interval on which all scaled field values lie in
the domain of the exponential map. -/
theorem eventually_forall_smul_mem_expDomain {a b : ℝ}
    (hV : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, s • V t ∈ expDomain I M (γ t) := by
  have hscale : Continuous (fun z : ℝ × TangentBundle I M ↦
      TotalSpace.mk' E z.2.proj (z.1 • z.2.snd)) :=
    ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := I.tangent) (n := 0)).smul_totalSpace
      (I := I) contMDiff_snd).continuous
  have hinput : Continuous (fun z : ℝ × Icc a b ↦
      TotalSpace.mk' E (γ z.2) (z.1 • V z.2)) :=
    hscale.comp (continuous_fst.prodMk
      ((hV.comp_continuous continuous_subtypeVal (fun t ↦ t.property)).comp continuous_snd))
  have hopen : IsOpen {z : ℝ × Icc a b | z.1 • V z.2 ∈ expDomain I M (γ z.2)} :=
    isOpen_setOfPred_mem_expDomain.preimage hinput
  have hzero (t : Icc a b) : (0, t) ∈
      {z : ℝ × Icc a b | z.1 • V z.2 ∈ expDomain I M (γ z.2)} := by simp
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun s (t : Icc a b) ↦ s • V t ∈ expDomain I M (γ t))
    (fun (t : Icc a b) _ ↦ hopen.mem_nhds (hzero t))
  filter_upwards [h] with s hs t ht
  exact hs ⟨t, ht⟩ (mem_univ _)

/-- Realize a continuous piecewise `C^n` interval section by exponential variation.
There is a single positive parameter radius and a finite strict partition on whose closed
pieces the variation is jointly `C^n` (within the piece, including its endpoints). Every
nearby curve is piecewise `C^n`, the variation field is the given interval section, and the
pointwise exponential formula fixes every endpoint at which that section vanishes.
The partition is only a witness; no choice of extension changes the interval values. -/
theorem PiecewiseContMDiffSectionAlong.exists_contMDiffOn_variationField_eq
    {γ : ℝ → M} {n : ℕ∞} {a b : ℝ} {hγ : IsPiecewiseContMDiffOn I n γ a b}
    (W : PiecewiseContMDiffSectionAlong (F := E) (V := TangentSpace I) hγ) :
    ∃ (F : ℝ → ℝ → M) (ε : ℝ) (k : ℕ) (τ : Fin (k + 2) → ℝ),
      0 < ε ∧ F 0 = γ ∧ τ 0 = a ∧ τ (Fin.last (k + 1)) = b ∧
      (∀ i : Fin (k + 1), τ i.castSucc < τ i.succ) ∧
      (∀ s (t : Icc a b), F s t = riemannianExp I M (γ t) (s • W.val t)) ∧
      (∀ t : Icc a b, variationField I F t = W.val t) ∧
      (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n
        (fun z : ℝ × ℝ ↦ F z.1 z.2)
        (Metric.ball 0 ε ×ˢ Icc (τ i.castSucc) (τ i.succ))) ∧
      ∀ s ∈ Metric.ball 0 ε, IsPiecewiseContMDiffOn I n (F s) a b := by
  obtain ⟨U, hU, hUW⟩ := W.exists_extension
  obtain ⟨ε, hε, hdom⟩ := Metric.eventually_nhds_iff.mp
    (eventually_forall_smul_mem_expDomain γ U hU.continuousOn)
  obtain ⟨k, τ, hτa, hτb, hτ, hpieces⟩ := hU.exists_partition
  have hmono : Monotone τ := Fin.monotone_iff_le_succ.mpr (fun i ↦ (hτ i).le)
  have hjoint (i : Fin (k + 1)) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ U z.1 z.2)
      (Metric.ball 0 ε ×ˢ Icc (τ i.castSucc) (τ i.succ)) :=
    (contMDiffOn_exponentialVariation γ U (hpieces i)).mono (fun z hz ↦
      ⟨hz.2, hdom hz.1 z.2 ⟨hτa ▸ (hmono (Fin.zero_le _)).trans hz.2.1,
          hτb ▸ hz.2.2.trans (hmono (Fin.le_last _))⟩⟩)
  refine ⟨exponentialVariation I γ U, ε, k, τ, hε, exponentialVariation_zero γ U,
    hτa, hτb, hτ, ?_, ?_, hjoint, ?_⟩
  · intro s t
    simp only [exponentialVariation_apply, hUW]
  · intro t
    rw [variationField_exponentialVariation, hUW]
  · intro s hs
    exact .of_partition τ hτa hτb hτ (fun i ↦
      (hjoint i).comp (contDiff_prodMk_right s).contMDiff.contMDiffOn
        (fun t ht ↦ ⟨hs, ht⟩))

omit [I.Boundaryless] [T2Space M] in
/-- **Exponential variation at matching endpoints.** If `γ t₁ = γ t₀` and the fields match after
transport along this equality (`hV : h ▸ V t₁ = V t₀`), then the exponential variation has equal
values at `t₁` and `t₀`. -/
theorem exponentialVariation_apply_eq_of_eq {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    {t₀ t₁ : ℝ} (h : γ t₁ = γ t₀) (hV : h ▸ V t₁ = V t₀) (s : ℝ) :
    exponentialVariation I γ V s t₁ = exponentialVariation I γ V s t₀ := by
  have htot : TotalSpace.mk' E (γ t₀) (V t₀) = TotalSpace.mk' E (γ t₁) (V t₁) := by
    rw [← hV, eqRec_eq_cast]
    exact TotalSpace.mk_cast h (V t₁)
  have hsmul : TotalSpace.mk' E (γ t₀) (s • V t₀) = TotalSpace.mk' E (γ t₁) (s • V t₁) :=
    congrArg (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (s • z.snd)) htot
  have hexp :=
    congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) hsmul
  simpa only [exponentialVariation_apply] using hexp.symm

/-- Uniform domain control near `s = 0` for rescaling by a factor `u ∈ [0, 1]`. -/
theorem eventually_forall_unitInterval_smul_mem_expDomain {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hV : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b,
      (u * s) • V t ∈ expDomain I M (γ t) := by
  have hsmall := eventually_forall_smul_mem_expDomain (γ := γ) (V := V) (a := a) (b := b) hV
  filter_upwards [hsmall] with s hs u hu t ht
  rw [← smul_smul]
  exact (starConvex_expDomain (I := I) (γ t)).smul_mem (hs t ht) hu.1 hu.2

/-- **Smoothness of a fixed slice of the exponential variation.** If `s • V t` lies in the
exponential domain for `t ∈ S`, and the lift of `V` is `C^n` on `S`, then
`t ↦ exp_{γ t}(s • V t)` is `C^n` on `S`. -/
theorem contMDiffOn_exponentialVariation_of_mem_expDomain {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)} {n : ℕ∞} {S : Set ℝ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) S)
    {s : ℝ} (hs : ∀ t ∈ S, s • V t ∈ expDomain I M (γ t)) :
    ContMDiffOn 𝓘(ℝ) I n (fun t ↦ exponentialVariation I γ V s t) S := by
  intro t ht
  have hjoint : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I n
      (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2)
      {z : ℝ × ℝ | z.2 ∈ S ∧ z.1 • V z.2 ∈ expDomain I M (γ z.2)} (s, t) :=
    contMDiffOn_exponentialVariation (γ := γ) (V := V) (n := n) (S := S) hV
      (s, t) ⟨ht, hs t ht⟩
  have hφ : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) n (fun r : ℝ ↦ (s, r)) S t :=
    (contDiffWithinAt_const.prodMk contDiffWithinAt_id).contMDiffWithinAt
  exact hjoint.comp t hφ fun r hr ↦ ⟨hr, hs r hr⟩

end TauCeti.Manifold
