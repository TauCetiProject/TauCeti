/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Compactness
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Universal.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Linearization
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Reducible.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.GaugeVariation
import TauCeti.Analysis.PDE.SeibergWitten.GaugeLaplacian
import TauCeti.Geometry.Manifold.DeRham.Harmonic.Function
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.Prod.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.Semilinear.Perturbation
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Prod
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Generic perturbations of the Seiberg–Witten equations

Let `X` be a closed connected oriented Riemannian four-manifold with a smooth `Spinᶜ` structure `s`.
For a smooth two-form `η` the perturbed Seiberg–Witten equations for a configuration `(A, ψ)` are
`F_A⁺ = q(ψ) + η⁺` and `D_A⁺ ψ = 0`. The perturbation `η` is regular if the gauge-fixed
linearization

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

is onto at every solution `(A, ψ)`. This file proves that regular perturbations are generic near a
smooth two-form `η₀` with the following property: at every solution for `η₀`, the universal
linearization `((θ, φ), h) ↦ ℒ(θ, φ) - (0, h, 0)`, in which the perturbation varies as well, is
onto. More precisely, there are finitely many smooth two-forms `β i` such that `η₀ + ∑ i, a i • β i`
is regular for all small parameters `a` outside a nowhere dense set. All perturbations and all
solutions are smooth, and no completion of the space of perturbations is used.

By the unique continuation theorem for the Dirac operator, `η₀` has this property whenever the
equations for `η₀` have no reducible solution. That theorem is not used here: the property is a
hypothesis of the results below.

## The proof

Fix a connection `A₀`. By the a priori estimates, every solution whose perturbation has a self-dual
part bounded in `H^t`, `t > 2`, is gauge equivalent to a configuration `(A₀ + i θ, ψ)` with
`div θ♯ = 0` and with `σ = (θ, ψ)` bounded in `H^(t + 1)`. For such `σ` the equations read

`ℒ₀ σ = Q(σ, σ) + f`,

where `ℒ₀` is the elliptic operator `ℒ` at `(A₀, 0)`, the bilinear map `Q` is of order zero, and `f`
depends on the perturbation. To this equation we apply the theorem on generic perturbations of
elliptic equations with a quadratic term
(`TauCeti.IsSectionElliptic.exists_isNowhereDense_forall_range_quadraticLinearization_sup_eq_top`).

The linearization `ℒ₀ - Q(σ, ·) - Q(·, σ)` is not `ℒ` but `ℒ` without the term `Re⟪i ψ, φ⟫` of the
gauge row. It is never onto, since `∫ div θ♯ = 0`. The two operators are compared on the variations
`(-2 df, f i ψ)` along the gauge action. On these, `ℒ` takes the value `(-4 Δf + |ψ|² f, 0, 0)` and
the linearization of the quadratic equation the value `(-4 Δf, 0, 0)`. The first operator is
invertible on functions if `ψ ≠ 0`, and the second is onto up to the harmonic functions. Hence `ℒ`
is onto at an irreducible solution as soon as the linearization of the quadratic equation is onto up
to the harmonic functions. Solutions for perturbations near `η₀` are irreducible: `η₀` is not on the
wall of reducible solutions, as the universal linearization is not onto at a reducible solution.

## Main results

* `TauCeti.SpinCStructure.exists_isNowhereDense_forall_surjective_gaugeFixedLinearizationSection`:
  generic small perturbations in a suitable finite-dimensional family are regular.
* `TauCeti.SpinCStructure.exists_norm_sub_lt_forall_surjective_gaugeFixedLinearizationSection`:
  there are regular perturbations with self-dual part arbitrarily close to `η₀⁺` in every Sobolev
  norm.

## References

* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace TauCeti.SpinCStructure

open TwoFormModel Orientation.HalfSpinModel

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => selfDual o hQ b
local notation "Λ¹" => CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ¹X" => fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_regularPerturbationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; S⁺, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth variations `(θ, φ)`, as sections of `Λ¹ T*X ⊕ W⁺`. -/
local notation "Γ(Λ¹⊕W⁺)" => Cₛ^∞⟮I₀; Λ¹ × S⁺,
  Λ¹X ×ᵇ SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth self-dual two-forms, as sections of `Λ⁺_s`. -/
local notation "Γ(Λ⁺)" => Cₛ^∞⟮I₀; Λ⁺, SpinCStructure.selfDualTwoFormBundle o hQ b s⟯

/-- The smooth sections of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
local notation "Γ(ℝ⊕Λ⁺⊕W⁻)" => Cₛ^∞⟮I₀; (ℝ × Λ⁺) × S⁻,
  SpinCStructure.gaugeFixedTargetBundle o hQ b ρ hρ s⟯

/-- The one-form of a variation. -/
local notation "θ[" σ "]" => SmoothBundleForm.ofContMDiffSection
  (ContMDiffSection.fstLinearMap ℝ I₀ Λ¹ S⁺ ∞ Λ¹X
    (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ)

/-- The spinor of a variation, as a section of `W⁺`. -/
local notation "φₛ[" σ "]" => ContMDiffSection.sndLinearMap ℝ I₀ Λ¹ S⁺ ∞ Λ¹X
  (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ

/-- The proof that the Levi-Civita connection is compatible with the metric. -/
local notation "hLC" => isMetricCompatible_leviCivitaConnection (M := X) I₀

variable (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

/-! ### Preliminaries on finite-dimensional families -/

private theorem map_sub_map_add_sum_smul {E E' E'' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [AddCommGroup E''] [Module ℝ E''] (P : E' →ₗ[ℝ] E'')
    (S : E →ₗ[ℝ] E') (F : E') (v₀ : E) {k : ℕ} {v : Fin k → E} {w : Fin k → E'}
    (h : ∀ i, S (v i) = -w i) (a : Fin k → ℝ) :
    P (F - S (v₀ + ∑ i, a i • v i)) = P (F - S v₀) + ∑ i, a i • P (w i) := by
  simp only [map_add, map_sub, map_sum, map_smul, h, smul_neg, Finset.sum_neg_distrib,
    sub_neg_eq_add, ← sub_sub]

/-- A linear map is continuous along finite-dimensional families. -/
private theorem eventually_norm_apply_add_sum_smul_sub_lt {E N : Type*} [AddCommGroup E]
    [Module ℝ E] [SeminormedAddCommGroup N] [NormedSpace ℝ N] (S : E →ₗ[ℝ] N) (v₀ : E) {k : ℕ}
    (v : Fin k → E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : Fin k → ℝ in 𝓝 0, ‖S (v₀ + ∑ i, a i • v i) - S v₀‖ < ε := by
  have hcont : Continuous fun a : Fin k → ℝ ↦ ‖∑ i, a i • S (v i)‖ := by fun_prop
  have h := hcont.tendsto 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, norm_zero] at h
  filter_upwards [h.eventually_lt_const hε] with a ha
  simpa only [map_add, map_sum, map_smul, add_sub_cancel_left] using ha

/-- An affine subspace which does not contain `v₀` avoids `v₀ + ∑ i, a i • v i` for small `a`. -/
private theorem eventually_add_sum_smul_notMem {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : AffineSubspace ℝ E) {v₀ : E} (hv₀ : v₀ ∉ S) {k : ℕ} (v : Fin k → E) :
    ∀ᶠ a : Fin k → ℝ in 𝓝 0, v₀ + ∑ i, a i • v i ∉ S := by
  let φ : (Fin k → ℝ) →ᵃ[ℝ] E :=
    AffineMap.const ℝ _ v₀ + (Fintype.linearCombination ℝ v).toAffineMap
  have hφ (a) : φ a = v₀ + ∑ i, a i • v i := by simp [φ, Fintype.linearCombination_apply]
  have h₀ : (0 : Fin k → ℝ) ∈ ((S.comap φ : Set (Fin k → ℝ)))ᶜ := by simpa [hφ] using hv₀
  filter_upwards [(S.comap φ).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds h₀] with a ha
  rw [← hφ]
  exact ha

/-! ### The self-dual part of a two-form -/

variable (o hQ b) in
/-- The self-dual part of a smooth two-form, as a section of `Λ⁺_s`. -/
private def selfDualPartMap : SmoothForm I₀ X ℝ 2 →ₗ[ℝ] Γ(Λ⁺) :=
  s.selfDualPartSection o hQ b hs ∘ₗ
    (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial X ℝ) 2).toLinearMap

omit [CompactSpace X] [T2Space X] [ContMDiffFiberBundle ∞ SpinC s.P I₀ IC] in
private theorem selfDualPartMap_apply (η : SmoothForm I₀ X ℝ 2) :
    selfDualPartMap o hQ b hs η =
      s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η) := by
  rw [selfDualPartMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine congrArg _ (ContMDiffSection.ext fun x ↦ ?_)
  rw [SmoothForm.toContMDiffSectionEquiv_apply, SmoothForm.toContMDiffSection_apply,
    SmoothBundleForm.toContMDiffSection_apply]

omit [CompactSpace X] in
/-- Every smooth section of `Λ⁺_s` is the self-dual part of a smooth two-form. -/
private theorem surjective_selfDualPartMap {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x) :
    Function.Surjective (selfDualPartMap o hQ b hs) := fun w ↦ by
  refine ⟨((s.selfDualFormsEquivSection o hQ b hs hom).symm w).val, ContMDiffSection.ext fun x ↦ ?_⟩
  rw [selfDualPartMap_apply, selfDualPartSection_apply, SmoothBundleForm.toContMDiffSection_apply,
    ← selfDualFormsEquivSection_apply hs hom, LinearEquiv.apply_symm_apply]

/-! ### The equations in Coulomb gauge as an elliptic equation with a quadratic term -/

variable (o hQ b ρ hρ) in
/-- The quadratic term of the Seiberg–Witten equations relative to a reference connection: the
fibrewise bilinear map `((θ, ψ), (θ', φ)) ↦ (0, q'(ψ, φ) / 2, -(i / 2) c(θ♯) φ)`. -/
private def quadraticTerm :=
  ContMDiffSection.prodBilin
    (ContMDiffSection.inrBilin ℝ (Trivial X ℝ) 2⁻¹
      (AssociatedBundle.bilinearSection ∞ I₀ s.P (quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
        quadraticTwoFormSelfDualPolarL_smul_smul))
    (-s.halfCliffordOneFormSection o hQ b ρ hρ hs (Eq.refl (-(1 : ℂ))))

omit [CompactSpace X] in
private theorem quadraticTerm_apply (x : X)
    (v w : (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) × s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    quadraticTerm o hQ b ρ hρ hs x v w =
      ((0, (2⁻¹ : ℝ) • s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x v.2 w.2),
        -s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x v.1 w.2) := by
  rw [quadraticTerm, ContMDiffSection.prodBilin_apply, ContMDiffSection.inrBilin_apply,
    bilinearSection_quadraticTwoFormSelfDualPolarL_apply]
  rfl

/-- The configuration `(A₀ + i θ, ψ)` of a pair `σ = (θ, ψ)`, for a reference connection `A₀`. -/
private def translate (A₀ : s.DetConnection I₀) (σ : Γ(Λ¹⊕W⁺)) :
    s.MonopoleConfiguration o hQ b ρ hρ I₀ :=
  ⟨⟨_, mem_connectionForms_iff.2 (A₀.isConnectionForm.add_mpullback_proj
    (SmoothForm.mapCoeff realToCircleLieAlgebra θ[σ]))⟩, φₛ[σ]⟩

private theorem inv_two_smul_add_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (a c : E) :
    a - 0 - ((2⁻¹ : ℝ) • c + (2⁻¹ : ℝ) • c) = a - c - 0 := by
  rw [← add_smul]
  norm_num

private theorem sub_neg_add_neg {E : Type*} [AddCommGroup E] (a c d : E) :
    a + 0 - (-c + -d) = a + c + d - 0 := by
  abel

/-- The linearization at `σ` of the equations relative to `A₀`: the operator `ℒ` at `A₀ + i θ` and
`ψ`, where `σ = (θ, ψ)`, without the term `Re⟪i ψ, φ⟫` of its gauge row. -/
private def relativeLinearization (A₀ : s.DetConnection I₀) (σ : Γ(Λ¹⊕W⁺)) :
    Γ(Λ¹⊕W⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  quadraticLinearization (s.gaugeFixedLinearizationSection hs A₀.isConnectionForm (0 : Γ(W⁺)))
    (quadraticTerm o hQ b ρ hρ hs) σ

private theorem relativeLinearization_apply_eq_sub (A₀ : s.DetConnection I₀)
    (σ τ : Γ(Λ¹⊕W⁺)) (x : X) :
    relativeLinearization hs A₀ σ τ x =
      s.gaugeFixedLinearizationSection hs A₀.isConnectionForm (0 : Γ(W⁺)) τ x -
        (quadraticTerm o hQ b ρ hρ hs x (σ x) (τ x) +
          quadraticTerm o hQ b ρ hρ hs x (τ x) (σ x)) :=
  quadraticLinearization_apply_apply ..

/-- **The linearization of the equations relative to `A₀`** at `(θ, ψ)` is the gauge-fixed
linearization `ℒ` at `(A₀ + i θ, ψ)` without the term `Re⟪i ψ, φ⟫` of its gauge row. -/
private theorem relativeLinearization_apply (A₀ : s.DetConnection I₀) (σ τ : Γ(Λ¹⊕W⁺)) (x : X) :
    relativeLinearization hs A₀ σ τ x =
      s.gaugeFixedLinearizationSection hs (translate A₀ σ).connection.isConnectionForm
        (translate A₀ σ).spinor τ x - (((⟪Complex.I • (σ x).2, (τ x).2⟫_ℂ).re, 0), 0) := by
  have hD := s.halfSpinorDiracSection_add_mpullback_proj_mapCoeff_apply hs
    (leviCivitaConnection I₀ X) (Eq.refl (-(1 : ℂ))) hLC A₀.isConnectionForm θ[σ]
    (translate A₀ σ).connection.isConnectionForm φₛ[τ] x
  rw [relativeLinearization_apply_eq_sub, quadraticTerm_apply, quadraticTerm_apply,
    gaugeFixedLinearizationSection_apply, gaugeFixedLinearizationSection_apply]
  have hψ : (translate A₀ σ).spinor x = (σ x).2 := ContMDiffSection.sndLinearMap_apply ..
  have hθ : θ[σ].val x = (σ x).1 := by
    rw [SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.fstLinearMap_apply]
  rw [hθ, ContMDiffSection.sndLinearMap_apply] at hD
  rw [hψ]
  have h₁ : s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ((0 : Γ(W⁺)) x) (τ x).2 = 0 :=
    ContinuousLinearMap.map_zero₂ _ _
  have h₂ : s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (τ x).1 ((0 : Γ(W⁺)) x) = 0 :=
    map_zero _
  rw [h₁, h₂, s.quadraticTwoFormSelfDualPolar_comm (τ x).2 (σ x).2]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp
  · exact inv_two_smul_add_sub _ _
  · exact (sub_neg_add_neg _ _ _).trans (congrArg (· + _ - 0) hD.symm)

private theorem coulombRow_eq_iff {E F : Type*} [AddCommGroup E] [AddCommGroup F] (d : ℝ)
    (D q a h : E) (P c : F) :
    ((2 * d + 0, D - 0), P + 0) = ((0, q), -c) + ((0, -(a - h)), 0) ↔
      d = 0 ∧ a + D = q + h ∧ P + c = 0 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, sub_zero, and_assoc,
    ← eq_neg_iff_add_eq_zero (a := P)]
  refine and_congr (by simp) (and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ Iff.rfl)
  · rw [h]; abel
  · rw [← sub_eq_iff_eq_add'.2 h.symm]; abel

/-- **The Seiberg–Witten equations in Coulomb gauge** as an equation `L σ = Q (σ, σ) + f`. -/
private theorem gaugeFixedLinearizationSection_eq_iff (A₀ : s.DetConnection I₀) (σ : Γ(Λ¹⊕W⁺))
    (η : SmoothForm I₀ X ℝ 2) :
    (∀ x, s.gaugeFixedLinearizationSection hs A₀.isConnectionForm (0 : Γ(W⁺)) σ x =
        quadraticTerm o hQ b ρ hρ hs x (σ x) (σ x) + s.perturbationSection o hQ b ρ hρ
          (s.selfDualCurvatureSection o hQ b hs A₀.isConnectionForm -
            selfDualPartMap o hQ b hs η) x) ↔
      (∀ x, TauCeti.Manifold.divergence I₀ (RoughForm.metricDual fun y ↦ (σ y).1) x = 0) ∧
        (translate A₀ σ).IsSolution hs hLC η := by
  have hψ (x : X) : (translate A₀ σ).spinor x = (σ x).2 := ContMDiffSection.sndLinearMap_apply ..
  have hθ (x : X) : θ[σ].val x = (σ x).1 := by
    rw [SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.fstLinearMap_apply]
  rw [MonopoleConfiguration.isSolution_def, monopoleMap_eq_zero_iff, ← forall_and, ← forall_and]
  refine forall_congr' fun x ↦ ?_
  have hD := s.halfSpinorDiracSection_add_mpullback_proj_mapCoeff_apply hs
    (leviCivitaConnection I₀ X) (Eq.refl (-(1 : ℂ))) hLC A₀.isConnectionForm θ[σ]
    (translate A₀ σ).connection.isConnectionForm φₛ[σ] x
  have hF := DFunLike.congr_fun (s.selfDualCurvatureSection_add_mpullback_proj_mapCoeff
    (o := o) (hQ := hQ) (b := b) hs A₀.isConnectionForm θ[σ]
    (translate A₀ σ).connection.isConnectionForm) x
  rw [SmoothBundleForm.toContMDiffSection_ofContMDiffSection] at hF
  rw [hθ, ContMDiffSection.sndLinearMap_apply] at hD
  have h₀ : (⟪Complex.I • (0 : Γ(W⁺)) x, (σ x).2⟫_ℂ).re = 0 := by simp
  have h₁ : s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x ((0 : Γ(W⁺)) x) (σ x).2 = 0 :=
    ContinuousLinearMap.map_zero₂ _ _
  have h₂ : s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1 ((0 : Γ(W⁺)) x) = 0 :=
    map_zero _
  rw [gaugeFixedLinearizationSection_apply, quadraticTerm_apply, perturbationSection_apply,
    quadraticTwoFormSelfDualPolar_self, inv_smul_smul₀ two_ne_zero, h₀, h₁, h₂,
    ← halfSpinorDiracSection_apply s hs _ rfl _ (translate A₀ σ).connection.isConnectionForm]
  refine (coulombRow_eq_iff _ _ _ _ _ _ _).trans (and_congr Iff.rfl (and_congr ?_ ?_))
  · exact Eq.congr hF.symm (by rw [hψ, selfDualPartMap_apply])
  · exact Eq.congr hD.symm rfl

/-! ### The gauge row -/

variable (o hQ b ρ hρ s) in
/-- The smooth functions, as the sections `((g, 0), 0)` of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
private def gaugeRow : SmoothForm I₀ X ℝ 0 →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  ContMDiffSection.inlLinearMap ℝ I₀ (ℝ × Λ⁺) S⁻ ∞
      (Trivial X ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1)) ∘ₗ
    ContMDiffSection.inlLinearMap ℝ I₀ ℝ Λ⁺ ∞ (Trivial X ℝ) (s.selfDualTwoFormBundle o hQ b) ∘ₗ
      SmoothBundleForm.degreeZeroEquiv.toLinearMap

omit [T2Space X] [CompactSpace X]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  [ContMDiffFiberBundle ∞ SpinC s.P I₀ IC] in
private theorem gaugeRow_apply (α : SmoothForm I₀ X ℝ 0) (x : X) :
    gaugeRow o hQ b ρ hρ s α x = ((α.val x 0, 0), 0) := by
  rw [gaugeRow, LinearMap.comp_apply, LinearMap.comp_apply, ContMDiffSection.inlLinearMap_apply,
    ContMDiffSection.inlLinearMap_apply, LinearEquiv.coe_toLinearMap,
    SmoothBundleForm.degreeZeroEquiv_apply]

variable (o hQ b ρ hρ s) in
omit [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  [ContMDiffFiberBundle ∞ SpinC s.P I₀ IC] in
/-- Up to a finite-dimensional space of functions, the harmonic ones, every smooth function is a
value of `-4 Δ`. -/
private theorem exists_finiteDimensional_forall_exists_laplaceBeltrami
    (om : Manifold.Orientation I₀ X (Fin (2 + 2))) :
    ∃ T : Submodule ℝ Γ(ℝ⊕Λ⁺⊕W⁻), FiniteDimensional ℝ T ∧
      (∀ w ∈ T, ∃ g : C^∞⟮I₀, X; ℝ⟯, ∀ x, w x = ((g x, 0), 0)) ∧
        ∀ g : C^∞⟮I₀, X; ℝ⟯, ∃ f : C^∞⟮I₀, X; ℝ⟯, ∃ w ∈ T, ∀ x,
          w x = ((g x + 4 * TauCeti.Manifold.laplaceBeltrami I₀ f x, 0), 0) := by
  have hl : 0 + (2 + 2) = 2 + 2 := rfl
  have := finiteDimensional_harmonicForms om hl
  refine ⟨(harmonicForms om hl).map (gaugeRow o hQ b ρ hρ s), inferInstance, ?_, fun g ↦ ?_⟩
  · rintro _ ⟨α, -, rfl⟩
    exact ⟨⟨_, α.contMDiff_apply_zero⟩, gaugeRow_apply α⟩
  · -- Solve `Δ⁺ u = g / 4 - H (g / 4)`.
    let g' : SmoothForm I₀ X ℝ 0 := SmoothForm.ofFunction ((4⁻¹ : ℝ) • g)
    obtain ⟨u, hu⟩ := exists_hodgeLaplacian_eq_sub_harmonicProjectionZero om hl g'
    let f : C^∞⟮I₀, X; ℝ⟯ := ⟨_, u.contMDiff_apply_zero⟩
    refine ⟨f, _, ⟨_, Submodule.smul_mem _ (4 : ℝ) (Submodule.coe_mem
      (harmonicProjectionZero om hl g')), rfl⟩, fun x ↦ ?_⟩
    have hx := SmoothForm.hodgeLaplacian_ofFunction_apply_zero om hl f x
    have hg : g'.val x 0 = 4⁻¹ * g x := congrFun (SmoothForm.ofFunction_apply_zero _) x
    rw [← SmoothForm.eq_ofFunction u, hu] at hx
    replace hx : g'.val x 0 - (harmonicProjectionZero om hl g' : SmoothForm I₀ X ℝ 0).val x 0 =
      -TauCeti.Manifold.laplaceBeltrami I₀ f x := hx
    rw [gaugeRow_apply]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change 4 * (harmonicProjectionZero om hl g' : SmoothForm I₀ X ℝ 0).val x 0 = _
    linarith

/-- At a reducible configuration the universal linearization is not onto: its gauge row is the
divergence `2 div θ♯`, whose integral vanishes. -/
private theorem not_surjective_universalLinearizationSection_zero [Nonempty X]
    (A : s.DetConnection I₀) :
    ¬ Function.Surjective
      (s.universalLinearizationSection hs A.isConnectionForm (0 : Γ(W⁺))) := by
  intro h
  borelize X
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) X
  obtain ⟨⟨σ, k⟩, hσ⟩ := h (gaugeRow o hQ b ρ hρ s (SmoothForm.ofFunction 1))
  have hdiv (x : X) :
      TauCeti.Manifold.divergence I₀ (RoughForm.metricDual θ[σ].val) x = 2⁻¹ := by
    have hθ : θ[σ].val = fun y ↦ (σ y).1 := funext fun y ↦ by
      rw [SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.fstLinearMap_apply]
    have h := congrArg (fun u : Γ(ℝ⊕Λ⁺⊕W⁻) ↦ (u x).1.1) hσ
    simp only [universalLinearizationSection_apply, ContMDiffSection.coe_add, Pi.add_apply,
      gaugeFixedLinearizationSection_apply, perturbationSection_apply, gaugeRow_apply,
      Prod.fst_add, add_zero, ContMDiffSection.coe_zero, Pi.zero_apply, smul_zero,
      inner_zero_left, Complex.zero_re, ← hθ] at h
    have h₁ : (SmoothForm.ofFunction (1 : C^∞⟮I₀, X; ℝ⟯)).val x 0 = 1 :=
      congrFun (SmoothForm.ofFunction_apply_zero _) x
    rw [h₁] at h
    linarith
  have hint := TauCeti.Manifold.integral_divergence_eq_zero (I := I₀)
    ((SmoothForm.contMDiff_metricDual θ[σ]).of_le (by simp)) (.of_compactSpace _)
  simp only [hdiv] at hint
  have := isOpenPosMeasure_riemannianVolume (I := I₀) (M := X)
  have h₀ := (continuous_const (y := (2⁻¹ : ℝ))).eq_zero_of_integral_eq_zero_of_nonneg
    (fun _ ↦ by simp) hint
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using congrFun h₀ x

/-- **The linearization along the gauge action** at a solution `(A, ψ)`: the variation `d₀ f` is
sent to `(d₀* d₀ f, 0, 0)`. -/
private theorem exists_gaugeFixedLinearizationSection_eq {η : SmoothForm I₀ X ℝ 2}
    {c : s.MonopoleConfiguration o hQ b ρ hρ I₀} (hc : c.IsSolution hs hLC η)
    (f : C^∞⟮I₀, X; ℝ⟯) :
    ∃ σ : Γ(Λ¹⊕W⁺), ∀ x,
      (⟪Complex.I • c.spinor x, (σ x).2⟫_ℂ).re = ‖c.spinor x‖ ^ 2 * f x ∧
        s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor σ x =
          ((SeibergWitten.gaugeAdjoint I₀ c.spinor
            (SeibergWitten.gaugeDirection I₀ c.spinor f) x, 0), 0) := by
  have hD := ((s.monopoleMap_eq_zero_iff ..).1 (MonopoleConfiguration.isSolution_def.1 hc)).2
  obtain ⟨σ, hθ, hφ⟩ := s.exists_variation_eq (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
    (s.gaugeVariation c.spinor f).1 ⟨_, s.contMDiff_gaugeVariation_snd c.spinor.contMDiff f⟩
  refine ⟨σ, fun x ↦ ⟨?_, ?_⟩⟩
  · have h := SeibergWitten.re_inner_I_smul_gaugeDirection_snd (I := I₀) c.spinor f x
    rw [← s.metricDual_gaugeVariation] at h
    exact (congrArg (fun z ↦ (⟪Complex.I • c.spinor x, z⟫_ℂ).re) (congrFun hφ x)).trans h
  · have h := s.gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization hs
      c.connection.isConnectionForm c.spinor σ x
    rw [hθ, hφ] at h
    have h' := h.trans (s.gaugeFixedLinearization_gaugeVariation hs f
      ((c.spinor.contMDiff x).mdifferentiableAt (by simp)))
    rw [hD, smul_zero, smul_zero] at h'
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (Prod.ext h'.1 ((s.selfDualTwoVector o hQ b x).injective
      (h'.2.1.trans (map_zero _).symm))) h'.2.2

/-- To be onto, the gauge-fixed linearization at an irreducible solution only has to reach every
section up to a section `((g, 0), 0)`. -/
private theorem surjective_gaugeFixedLinearizationSection_of_forall_exists [PreconnectedSpace X]
    {η : SmoothForm I₀ X ℝ 2}
    {c : s.MonopoleConfiguration o hQ b ρ hρ I₀} (hc : c.IsSolution hs hLC η) (hψ : c.spinor ≠ 0)
    (h : ∀ w : Γ(ℝ⊕Λ⁺⊕W⁻), ∃ (τ : Γ(Λ¹⊕W⁺)) (g : C^∞⟮I₀, X; ℝ⟯), ∀ x, w x =
      s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor τ x +
        ((g x, 0), 0)) :
    Function.Surjective
      (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor) := by
  intro w
  borelize X
  obtain ⟨τ, g, hw⟩ := h w
  have hψ₀ : ∃ x, c.spinor x ≠ 0 := by
    by_contra! h₀
    exact hψ (ContMDiffSection.ext h₀)
  have hψ' : ContMDiff I₀ 𝓘(ℝ) ∞ fun x ↦ ‖c.spinor x‖ ^ 2 :=
    (Complex.reCLM.contMDiff.comp (c.spinor.contMDiff.inner_associatedBundle (𝕜 := ℂ)
      c.spinor.contMDiff)).congr fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (c.spinor x)).symm
  obtain ⟨f, hf, -⟩ := SeibergWitten.existsUnique_gaugeAdjoint_smul_left_gaugeDirection_eq
    one_pos hψ' hψ₀ g
  obtain ⟨σ, hσ⟩ := exists_gaugeFixedLinearizationSection_eq hs hc f
  refine ⟨τ + σ, ContMDiffSection.ext fun x ↦ ?_⟩
  have hfx := hf x
  rw [one_smul] at hfx
  rw [map_add, ContMDiffSection.coe_add, Pi.add_apply, hw, (hσ x).2, hfx]

/-! ### Regularity of a Coulomb representative -/

omit [T2Space X] [CompactSpace X]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  [ContMDiffFiberBundle ∞ SpinC s.P I₀ IC] in
/-- The first component of a smooth section of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻` is a smooth function. -/
private theorem exists_contMDiffMap_eq_fst_fst (w : Γ(ℝ⊕Λ⁺⊕W⁻)) :
    ∃ g : C^∞⟮I₀, X; ℝ⟯, ∀ x, g x = (w x).1.1 := by
  let f := ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _
    (ContMDiffSection.fstLinearMap ℝ I₀ _ _ ∞ _ _ w)
  refine ⟨⟨f, (Bundle.Trivial.contMDiff_mk_iff.1 f.contMDiff).2⟩, fun x ↦ ?_⟩
  simp only [f, ContMDiffMap.coeFn_mk, ContMDiffSection.fstLinearMap_apply]

/-- The linearization relative to `A₀` differs from `ℒ` by the smooth function `Re⟪i ψ, φ⟫` in the
gauge row. -/
private theorem exists_relativeLinearization_apply_eq (A₀ : s.DetConnection I₀)
    (σ τ : Γ(Λ¹⊕W⁺)) : ∃ g : C^∞⟮I₀, X; ℝ⟯, ∀ x,
      g x = (⟪Complex.I • (translate A₀ σ).spinor x, (τ x).2⟫_ℂ).re ∧
        relativeLinearization hs A₀ σ τ x =
          s.gaugeFixedLinearizationSection hs (translate A₀ σ).connection.isConnectionForm
            (translate A₀ σ).spinor τ x - ((g x, 0), 0) := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eq_fst_fst
    (s.gaugeFixedLinearizationSection hs (translate A₀ σ).connection.isConnectionForm
        (translate A₀ σ).spinor τ -
      relativeLinearization hs A₀ σ τ)
  have hψ (x : X) : (translate A₀ σ).spinor x = (σ x).2 := ContMDiffSection.sndLinearMap_apply ..
  have hg' (x : X) : g x = (⟪Complex.I • (translate A₀ σ).spinor x, (τ x).2⟫_ℂ).re := by
    rw [hg, ContMDiffSection.coe_sub, Pi.sub_apply, relativeLinearization_apply, sub_sub_cancel,
      hψ]
  exact ⟨g, fun x ↦ ⟨hg' x, by rw [relativeLinearization_apply, hg', hψ]⟩⟩

/-- **Regularity with varying perturbations** at a Coulomb representative, for the linearization
relative to `A₀` and up to the space `T` of functions which are not values of `Δ`. -/
private theorem range_relativeLinearization_sup_sup_eq_top (A₀ : s.DetConnection I₀)
    {η : SmoothForm I₀ X ℝ 2} {σ : Γ(Λ¹⊕W⁺)} (hc : (translate A₀ σ).IsSolution hs hLC η)
    (hsurj : Function.Surjective (s.universalLinearizationSection hs
      (translate A₀ σ).connection.isConnectionForm (translate A₀ σ).spinor))
    {T : Submodule ℝ Γ(ℝ⊕Λ⁺⊕W⁻)}
    (hT : ∀ g : C^∞⟮I₀, X; ℝ⟯, ∃ f : C^∞⟮I₀, X; ℝ⟯, ∃ w ∈ T, ∀ x,
      w x = ((g x + 4 * TauCeti.Manifold.laplaceBeltrami I₀ f x, 0), 0)) :
    LinearMap.range (relativeLinearization hs A₀ σ) ⊔ T ⊔
      LinearMap.range (s.perturbationSection o hQ b ρ hρ) = ⊤ := by
  refine eq_top_iff.2 fun w _ ↦ ?_
  obtain ⟨⟨τ, k⟩, rfl⟩ := hsurj w
  obtain ⟨g, hg⟩ := exists_relativeLinearization_apply_eq hs A₀ σ τ
  obtain ⟨f, t, ht, hft⟩ := hT g
  obtain ⟨τ', hτ'⟩ := exists_gaugeFixedLinearizationSection_eq hs hc f
  obtain ⟨g', hg'⟩ := exists_relativeLinearization_apply_eq hs A₀ σ τ'
  rw [universalLinearizationSection_apply]
  refine Submodule.add_mem_sup ?_ ⟨k, rfl⟩
  refine Submodule.mem_sup.2 ⟨_, ⟨τ + τ', rfl⟩, t, ht, ContMDiffSection.ext fun x ↦ ?_⟩
  rw [map_add, ContMDiffSection.coe_add, ContMDiffSection.coe_add, Pi.add_apply, Pi.add_apply,
    (hg x).2, (hg' x).2, (hτ' x).2, hft, (hg' x).1, (hτ' x).1,
    SeibergWitten.gaugeAdjoint_gaugeDirection _ (f.contMDiff.of_le (by simp))]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [Prod.fst_add, Prod.fst_sub]
    ring
  · simp
  · simp

/-- **Regularity at an irreducible Coulomb representative** follows from that of the linearization
relative to `A₀`, up to a space `T` of sections `((g, 0), 0)`. -/
private theorem surjective_gaugeFixedLinearizationSection_translate [PreconnectedSpace X]
    (A₀ : s.DetConnection I₀) {η : SmoothForm I₀ X ℝ 2} {σ : Γ(Λ¹⊕W⁺)}
    (hc : (translate A₀ σ).IsSolution hs hLC η) (hψ : (translate A₀ σ).spinor ≠ 0)
    {T : Submodule ℝ Γ(ℝ⊕Λ⁺⊕W⁻)}
    (hT : ∀ w ∈ T, ∃ g : C^∞⟮I₀, X; ℝ⟯, ∀ x, w x = ((g x, 0), 0))
    (h : LinearMap.range (relativeLinearization hs A₀ σ) ⊔ T = ⊤) :
    Function.Surjective (s.gaugeFixedLinearizationSection hs
      (translate A₀ σ).connection.isConnectionForm (translate A₀ σ).spinor) := by
  refine surjective_gaugeFixedLinearizationSection_of_forall_exists hs hc hψ fun w ↦ ?_
  obtain ⟨_, ⟨τ, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := w)))
  obtain ⟨g, hg⟩ := exists_relativeLinearization_apply_eq hs A₀ σ τ
  obtain ⟨g', hg'⟩ := hT t ht
  refine ⟨τ, g' - g, fun x ↦ ?_⟩
  rw [ContMDiffSection.coe_add, Pi.add_apply, (hg x).2, hg', ContMDiffMap.coe_sub, Pi.sub_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [Prod.fst_add, Prod.fst_sub]
    ring
  · simp
  · simp

/-! ### Bounded Coulomb representatives -/

omit [T2Space X] [CompactSpace X]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))] in
/-- A configuration whose connection is `A₀ + i θ` with `d* θ = 0` is a translate of `A₀` by a pair
in Coulomb gauge. -/
private theorem exists_eq_translate {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (A₀ : s.DetConnection I₀) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀)
    {θ : SmoothForm I₀ X ℝ 1}
    (hc : c.connection.val = A₀.val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ))
    (hθ : SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl) θ = 0) :
    ∃ σ : Γ(Λ¹⊕W⁺), c = translate A₀ σ ∧
      (∀ x, TauCeti.Manifold.divergence I₀ (RoughForm.metricDual fun y ↦ (σ y).1) x = 0) ∧
        ContMDiffSection.fstLinearMap ℝ I₀ Λ¹ S⁺ ∞ Λ¹X (s.halfSpinorBundle o hQ b ρ hρ 1) σ =
          SmoothBundleForm.toContMDiffSection θ ∧ φₛ[σ] = c.spinor := by
  obtain ⟨σ, hσ, hσ'⟩ := s.exists_variation_eq (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
    θ c.spinor
  have hσ₂ : φₛ[σ] = c.spinor := ContMDiffSection.ext fun x ↦
    (ContMDiffSection.sndLinearMap_apply ..).trans (congrFun hσ' x)
  have hσ₁ : θ.val = fun y ↦ (σ y).1 := by
    rw [← hσ]
    funext y
    rw [SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.fstLinearMap_apply]
  have h₁ : (translate A₀ σ).connection.val = A₀.val +
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle _ I₀ (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ[σ]) := rfl
  have h₂ : (translate A₀ σ).spinor = φₛ[σ] := rfl
  rw [hσ] at h₁
  refine ⟨σ, MonopoleConfiguration.ext (Subtype.ext (hc.trans h₁.symm)) (hσ₂.symm.trans h₂.symm),
    fun x ↦ ?_, ?_, hσ₂⟩
  · have h := SmoothForm.codifferential_apply_eq_neg_divergence_metricDual om
      (show 0 + 1 + 3 = 2 + 2 from rfl) θ x
    rw [hθ, hσ₁] at h
    exact neg_eq_zero.1 h.symm
  · rw [← hσ, SmoothBundleForm.toContMDiffSection_ofContMDiffSection]

/-- **Bounded Coulomb representatives.** A family of solutions for perturbations whose self-dual
parts are bounded in `H^t`, `t > 2`, consists up to gauge transformations of configurations
`(A₀ + i θ, ψ)` with `div θ♯ = 0` and with `(θ, ψ)` bounded in `H^(t + 1)`. -/
private theorem exists_forall_exists_smul_eq_translate [PathConnectedSpace X]
    {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : SquareChartPartition ι I₀ (Λ¹ × S⁺ →L[ℝ] ℝ)
      fun x ↦ (Λ¹X ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1) x →L[ℝ] DensityBundle I₀ X x)
    (B : SquareChartPartition κ I₀ (Λ⁺ →L[ℝ] ℝ)
      fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
    {t : ℝ} (ht : 2 < t) (A₀ : s.DetConnection I₀) {J : Type*}
    {c : J → s.MonopoleConfiguration o hQ b ρ hρ I₀} {η : J → SmoothForm I₀ X ℝ 2}
    (hc : ∀ j, (c j).IsSolution hs hLC (η j))
    (hη : ∃ K, ∀ j, ‖B.ofContMDiffSection t (s.selfDualPartSection o hQ b hs
      (SmoothBundleForm.toContMDiffSection (η j)))‖ ≤ K) :
    ∃ C, ∀ j, ∃ (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) (σ : Γ(Λ¹⊕W⁺)), u • c j = translate A₀ σ ∧
      (∀ x, TauCeti.Manifold.divergence I₀ (RoughForm.metricDual fun y ↦ (σ y).1) x = 0) ∧
        ‖A.ofContMDiffSection (t + 1) σ‖ ≤ C := by
  borelize X
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) X
  obtain ⟨_, ⟨P₁⟩⟩ := exists_squareChartPartition (I := I₀) (F := Λ¹ →L[ℝ] ℝ)
    (V := fun x : X ↦ (TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P₂⟩⟩ := exists_squareChartPartition (I := I₀) (F := S⁺ →L[ℝ] ℝ)
    (V := fun x ↦ s.halfSpinorBundle o hQ b ρ hρ 1 x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨u, θ, hu, hθ, -, R, hR⟩ := exists_smul_forall_norm_ofContMDiffSection_le_of_isSolution hom
    P₁ P₂ B h₂ hc ht hη A₀.isConnectionForm
  obtain ⟨C, hC⟩ := P₁.exists_forall_norm_ofContMDiffSection_le_mul_max P₂ A (t + 1)
  refine ⟨|C| * R, fun j ↦ ?_⟩
  obtain ⟨σ, hσ, hdiv, hσ₁, hσ₂⟩ := exists_eq_translate A₀ (u j • c j) (hu j) (hθ j)
  refine ⟨u j, σ, hσ, hdiv, (hC σ).trans ?_⟩
  rw [hσ₁, hσ₂]
  exact mul_le_mul (le_abs_self C) (max_le (hR j).1 (hR j).2) (by positivity) (abs_nonneg C)

/-- **Bounded Coulomb representatives** of all solutions for the perturbations `η` with
`‖η⁺‖ ≤ K` in `H^t`. -/
private theorem exists_forall_isSolution_exists_smul_eq_translate [PathConnectedSpace X]
    {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : SquareChartPartition ι I₀ (Λ¹ × S⁺ →L[ℝ] ℝ)
      fun x ↦ (Λ¹X ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1) x →L[ℝ] DensityBundle I₀ X x)
    (B : SquareChartPartition κ I₀ (Λ⁺ →L[ℝ] ℝ)
      fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
    {t : ℝ} (ht : 2 < t) (A₀ : s.DetConnection I₀) (K : ℝ) :
    ∃ C, ∀ (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) (η : SmoothForm I₀ X ℝ 2),
      c.IsSolution hs hLC η → ‖B.ofContMDiffSection t (selfDualPartMap o hQ b hs η)‖ ≤ K →
        ∃ (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) (σ : Γ(Λ¹⊕W⁺)), u • c = translate A₀ σ ∧
          (∀ x, TauCeti.Manifold.divergence I₀ (RoughForm.metricDual fun y ↦ (σ y).1) x = 0) ∧
            ‖A.ofContMDiffSection (t + 1) σ‖ ≤ C := by
  by_contra! h
  choose c η hc hη hno using fun j : ℕ ↦ h j
  simp only [selfDualPartMap_apply] at hη
  obtain ⟨C, hC⟩ := exists_forall_exists_smul_eq_translate hs hom h₂ A B ht A₀ hc ⟨K, hη⟩
  obtain ⟨j, hj⟩ := exists_nat_ge C
  obtain ⟨u, σ, hu, hdiv, hσ⟩ := hC j
  exact (hno j u σ hu hdiv).not_ge (hσ.trans hj)

/-! ### Generic perturbations -/

/-- The theorem on generic perturbations of elliptic equations with a quadratic term, for the
equations relative to `A₀`. -/
private theorem exists_isNowhereDense_forall_range_sup_eq_top_of_forall (A₀ : s.DetConnection I₀)
    {T : Submodule ℝ Γ(ℝ⊕Λ⁺⊕W⁻)} [FiniteDimensional ℝ T]
    {ι : Type*} [Fintype ι] (A : SquareChartPartition ι I₀ (Λ¹ × S⁺ →L[ℝ] ℝ)
      fun x ↦ (Λ¹X ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1) x →L[ℝ] DensityBundle I₀ X x)
    {t : ℝ} (ht : 2 < t) (C : ℝ) {f : Γ(ℝ⊕Λ⁺⊕W⁻)}
    (h : ∀ σ, (∀ x, s.gaugeFixedLinearizationSection hs A₀.isConnectionForm (0 : Γ(W⁺)) σ x =
        quadraticTerm o hQ b ρ hρ hs x (σ x) (σ x) + f x) →
      LinearMap.range (relativeLinearization hs A₀ σ) ⊔ T ⊔
        LinearMap.range (s.perturbationSection o hQ b ρ hρ) = ⊤) :
    ∃ (k : ℕ) (p : Fin k → Γ(ℝ⊕Λ⁺⊕W⁻)),
      (∀ i, p i ∈ LinearMap.range (s.perturbationSection o hQ b ρ hρ)) ∧
      ∃ Z : Set (Fin k → ℝ), IsNowhereDense Z ∧ ∀ᶠ a in 𝓝 0, a ∉ Z → ∀ σ,
        (∀ x, s.gaugeFixedLinearizationSection hs A₀.isConnectionForm (0 : Γ(W⁺)) σ x =
          quadraticTerm o hQ b ρ hρ hs x (σ x) (σ x) + (f + ∑ i, a i • p i) x) →
        ‖A.ofContMDiffSection (t + 1) σ‖ ≤ C →
          LinearMap.range (relativeLinearization hs A₀ σ) ⊔ T = ⊤ := by
  have hn : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * 3 := by
    rw [← (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)),
      finrank_euclideanSpace_fin]
    norm_num
  exact (s.isSectionElliptic_gaugeFixedLinearizationSection hs A₀.isConnectionForm (0 : Γ(W⁺))
    ).exists_isNowhereDense_forall_range_quadraticLinearization_sup_eq_top (m := 0)
      (quadraticTerm o hQ b ρ hρ hs) A hn (show (3 : ℝ) < t + 1 by linarith) C h

/-- **Generic regularity of bounded Coulomb representatives**, for the linearization relative to
`A₀` and up to the space `T` of functions which are not values of `Δ`. -/
private theorem exists_isNowhereDense_forall_translate_range_sup_eq_top
    {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    {η₀ : SmoothForm I₀ X ℝ 2}
    (hreg : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η₀ →
      Function.Surjective
        (s.universalLinearizationSection hs c.connection.isConnectionForm c.spinor))
    (A₀ : s.DetConnection I₀) {T : Submodule ℝ Γ(ℝ⊕Λ⁺⊕W⁻)} [FiniteDimensional ℝ T]
    (hT : ∀ g : C^∞⟮I₀, X; ℝ⟯, ∃ f : C^∞⟮I₀, X; ℝ⟯, ∃ w ∈ T, ∀ x,
      w x = ((g x + 4 * TauCeti.Manifold.laplaceBeltrami I₀ f x, 0), 0))
    {ι : Type*} [Fintype ι] (A : SquareChartPartition ι I₀ (Λ¹ × S⁺ →L[ℝ] ℝ)
      fun x ↦ (Λ¹X ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1) x →L[ℝ] DensityBundle I₀ X x)
    {t : ℝ} (ht : 2 < t) (C : ℝ) :
    ∃ (k : ℕ) (β : Fin k → SmoothForm I₀ X ℝ 2) (Z : Set (Fin k → ℝ)), IsNowhereDense Z ∧
      ∀ᶠ a in 𝓝 0, a ∉ Z → ∀ σ : Γ(Λ¹⊕W⁺),
        (∀ x, TauCeti.Manifold.divergence I₀ (RoughForm.metricDual fun y ↦ (σ y).1) x = 0) →
          (translate A₀ σ).IsSolution hs hLC (η₀ + ∑ i, a i • β i) →
            ‖A.ofContMDiffSection (t + 1) σ‖ ≤ C →
              LinearMap.range (relativeLinearization hs A₀ σ) ⊔ T = ⊤ := by
  obtain ⟨k, p, hp, Z, hZ, hev⟩ :=
    exists_isNowhereDense_forall_range_sup_eq_top_of_forall hs A₀ (T := T) A ht C fun σ hσ ↦ by
      have h := ((gaugeFixedLinearizationSection_eq_iff hs A₀ σ η₀).1 hσ).2
      exact range_relativeLinearization_sup_sup_eq_top hs A₀ h (hreg _ h) hT
  choose κ hκ using hp
  obtain rfl : (fun i ↦ s.perturbationSection o hQ b ρ hρ (κ i)) = p := funext hκ
  choose β hβ using fun i ↦ surjective_selfDualPartMap hs hom (-κ i)
  refine ⟨k, β, Z, hZ, hev.mono fun a ha haZ σ hdiv hσ hC ↦ ha haZ σ (fun x ↦ ?_) hC⟩
  -- The perturbation `η₀ + ∑ i, a i • β i` changes the equation by a section `∑ i, a i • p i`.
  have h := (gaugeFixedLinearizationSection_eq_iff hs A₀ σ _).2 ⟨hdiv, hσ⟩ x
  rwa [map_sub_map_add_sum_smul _ _ _ η₀ hβ a] at h

/-- **Generic regularity of Coulomb representatives**: every solution for a generic perturbation
near `η₀` is gauge equivalent to a translate of `A₀` at which the linearization relative to `A₀` is
onto up to the space `T` of functions which are not values of `Δ`. -/
private theorem exists_isNowhereDense_forall_exists_smul_eq_translate [PathConnectedSpace X]
    {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {η₀ : SmoothForm I₀ X ℝ 2}
    (hreg : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η₀ →
      Function.Surjective
        (s.universalLinearizationSection hs c.connection.isConnectionForm c.spinor))
    (A₀ : s.DetConnection I₀) {T : Submodule ℝ Γ(ℝ⊕Λ⁺⊕W⁻)} [FiniteDimensional ℝ T]
    (hT : ∀ g : C^∞⟮I₀, X; ℝ⟯, ∃ f : C^∞⟮I₀, X; ℝ⟯, ∃ w ∈ T, ∀ x,
      w x = ((g x + 4 * TauCeti.Manifold.laplaceBeltrami I₀ f x, 0), 0)) :
    ∃ (k : ℕ) (β : Fin k → SmoothForm I₀ X ℝ 2) (Z : Set (Fin k → ℝ)), IsNowhereDense Z ∧
      ∀ᶠ a in 𝓝 0, a ∉ Z → ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
        c.IsSolution hs hLC (η₀ + ∑ i, a i • β i) →
          ∃ (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯) (σ : Γ(Λ¹⊕W⁺)), u • c = translate A₀ σ ∧
            LinearMap.range (relativeLinearization hs A₀ σ) ⊔ T = ⊤ := by
  obtain ⟨_, ⟨A⟩⟩ := exists_squareChartPartition (I := I₀) (F := Λ¹ × S⁺ →L[ℝ] ℝ)
    (V := fun x ↦ (Λ¹X ×ᵇ s.halfSpinorBundle o hQ b ρ hρ 1) x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀) (F := Λ⁺ →L[ℝ] ℝ)
    (V := fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 2 < t := exists_gt 2
  -- The solutions for all perturbations `η` with `η⁺` close to `η₀⁺` are uniformly bounded.
  let N : SmoothForm I₀ X ℝ 2 →ₗ[ℝ] B.sobolevSpace t :=
    B.ofContMDiffSection t ∘ₗ selfDualPartMap o hQ b hs
  obtain ⟨C, hC⟩ := exists_forall_isSolution_exists_smul_eq_translate hs hom h₂ A B ht A₀
    (‖N η₀‖ + 1)
  obtain ⟨k, β, Z, hZ, hev⟩ :=
    exists_isNowhereDense_forall_translate_range_sup_eq_top hs hom hreg A₀ hT A ht C
  refine ⟨k, β, Z, hZ, ?_⟩
  filter_upwards [hev, eventually_norm_apply_add_sum_smul_sub_lt N η₀ β one_pos] with a ha haN haZ
    c hc
  have hN : ‖N (η₀ + ∑ i, a i • β i)‖ ≤ ‖N η₀‖ + 1 := by
    linarith [norm_le_norm_add_norm_sub' (N (η₀ + ∑ i, a i • β i)) (N η₀)]
  obtain ⟨u, σ, hu, hdiv, hσC⟩ := hC c _ hc hN
  have hσ := (MonopoleConfiguration.isSolution_smul_iff (hs := hs) (hcov := hLC) u).2 hc
  rw [hu] at hσ
  exact ⟨u, σ, hu, ha haZ σ hdiv hσ hσC⟩

/-- If the universal linearization is onto at every solution for `η₀`, then `η₀` is off the wall. -/
private theorem notMem_reducibleWall_of_forall_surjective [Nonempty X]
    {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    {η₀ : SmoothForm I₀ X ℝ 2}
    (hreg : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η₀ →
      Function.Surjective
        (s.universalLinearizationSection hs c.connection.isConnectionForm c.spinor)) :
    η₀ ∉ s.reducibleWall om := fun h ↦ by
  obtain ⟨c, hc, hψ⟩ := (exists_isSolution_and_spinor_eq_zero_iff (hs := hs) (hcov := hLC)
    (ρ := ρ) (hρ := hρ) (hQ := hQ) hom).2 h
  exact not_surjective_universalLinearizationSection_zero hs c.connection (hψ ▸ hreg c hc)

/-- **Generic perturbations of the Seiberg–Witten equations are regular.** On a closed connected
oriented Riemannian four-manifold with a smooth `Spinᶜ` structure whose positive half-spinors have
complex dimension two, let `η₀` be a smooth two-form such that the universal linearization, in which
the perturbation varies as well, is onto at every solution `(A, ψ)` of the equations perturbed by
`η₀`. Then there are finitely many smooth two-forms `β i` and a nowhere dense set `Z` of parameters
such that, for all small `a ∉ Z`, the gauge-fixed linearization is onto at every solution for the
perturbation `η₀ + ∑ i, a i • β i`. -/
theorem exists_isNowhereDense_forall_surjective_gaugeFixedLinearizationSection
    [PathConnectedSpace X] {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {η₀ : SmoothForm I₀ X ℝ 2}
    (hreg : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η₀ →
      Function.Surjective
        (s.universalLinearizationSection hs c.connection.isConnectionForm c.spinor)) :
    ∃ (k : ℕ) (β : Fin k → SmoothForm I₀ X ℝ 2) (Z : Set (Fin k → ℝ)), IsNowhereDense Z ∧
      ∀ᶠ a in 𝓝 0, a ∉ Z → ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀,
        c.IsSolution hs hLC (η₀ + ∑ i, a i • β i) → Function.Surjective
          (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor) := by
  obtain ⟨A', hA'⟩ := exists_isConnectionForm (IB := I₀) (IG := 𝓡 1) (G := Circle)
    (P := spinCDetCircleBundle 4 hpos s.P)
  let A₀ : s.DetConnection I₀ := ⟨A', mem_connectionForms_iff.2 hA'⟩
  obtain ⟨T, _, hT, hT'⟩ :=
    exists_finiteDimensional_forall_exists_laplaceBeltrami o hQ b ρ hρ s om
  obtain ⟨k, β, Z, hZ, hev⟩ :=
    exists_isNowhereDense_forall_exists_smul_eq_translate hs hom h₂ hreg A₀ hT'
  refine ⟨k, β, Z, hZ, ?_⟩
  filter_upwards [hev, eventually_add_sum_smul_notMem _
    (notMem_reducibleWall_of_forall_surjective hs hom hreg) β] with a ha haw haZ c hc
  obtain ⟨u, σ, hu, hσT⟩ := ha haZ c hc
  have hσ : (translate A₀ σ).IsSolution hs hLC (η₀ + ∑ i, a i • β i) :=
    hu ▸ (MonopoleConfiguration.isSolution_smul_iff u).2 hc
  have h := surjective_gaugeFixedLinearizationSection_translate hs A₀ hσ
    (hσ.spinor_ne_zero hom haw) hT hσT
  rw [← hu] at h
  -- The linearizations at `u • c` and at `c` are intertwined by isomorphisms.
  refine fun w ↦ ?_
  obtain ⟨τ, hτ⟩ := h (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u w)
  obtain ⟨τ, rfl⟩ := (s.variationGaugeEquiv o hQ b ρ hρ u).surjective τ
  exact ⟨τ, (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u).injective
    ((gaugeFixedLinearizationSection_smul hs u c τ).symm.trans hτ)⟩

/-- **Regular perturbations exist arbitrarily close to a given one.** In the situation of
`TauCeti.SpinCStructure.exists_isNowhereDense_forall_surjective_gaugeFixedLinearizationSection`,
for each real `t` and each `ε > 0` there is a smooth two-form `η` with `‖η⁺ - η₀⁺‖_{H^t} < ε` such
that the gauge-fixed linearization is onto at every solution for the perturbation `η`. -/
theorem exists_norm_sub_lt_forall_surjective_gaugeFixedLinearizationSection
    [PathConnectedSpace X] {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {η₀ : SmoothForm I₀ X ℝ 2}
    (hreg : ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η₀ →
      Function.Surjective
        (s.universalLinearizationSection hs c.connection.isConnectionForm c.spinor))
    {κ : Type*} [Fintype κ] (B : SquareChartPartition κ I₀ (Λ⁺ →L[ℝ] ℝ)
      fun x ↦ s.selfDualTwoFormBundle o hQ b x →L[ℝ] DensityBundle I₀ X x) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : SmoothForm I₀ X ℝ 2,
      ‖B.ofContMDiffSection t
          (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η)) -
        B.ofContMDiffSection t
          (s.selfDualPartSection o hQ b hs (SmoothBundleForm.toContMDiffSection η₀))‖ < ε ∧
        ∀ c : s.MonopoleConfiguration o hQ b ρ hρ I₀, c.IsSolution hs hLC η → Function.Surjective
          (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor) := by
  obtain ⟨k, β, Z, hZ, hev⟩ :=
    exists_isNowhereDense_forall_surjective_gaugeFixedLinearizationSection hs hom h₂ hreg
  let N := B.ofContMDiffSection t ∘ₗ selfDualPartMap o hQ b hs
  obtain ⟨U, hU, hUo, hU₀⟩ :=
    mem_nhds_iff.1 (hev.and (eventually_norm_apply_add_sum_smul_sub_lt N η₀ β hε))
  obtain ⟨a, haU, haZ⟩ :=
    (interior_eq_empty_iff_dense_compl.1 hZ).inter_open_nonempty U hUo ⟨0, hU₀⟩
  refine ⟨η₀ + ∑ i, a i • β i, ?_, (hU haU).1 fun h ↦ haZ (subset_closure h)⟩
  rw [← selfDualPartMap_apply, ← selfDualPartMap_apply]
  exact (hU haU).2

end TauCeti.SpinCStructure
