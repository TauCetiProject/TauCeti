/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Sequence
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# The connection splitting of the first-jet bundle is smooth

Let `V → M` be a vector bundle with first-jet bundle `J¹V`, which sits in the exact sequence

`0 → Hom(TM, V) → J¹V → V → 0`.

At each point, a covariant derivative `∇` on `V` splits it by the linear isomorphism
`J¹Vₓ ≃ Vₓ × Hom(TₓM, Vₓ)`, `j ↦ (value j, ∇ j)` (`TauCeti.FirstJetBundle.connectionEquiv`). This
file shows that these isomorphisms vary smoothly, so that a smooth connection splits the sequence
as a sequence of smooth vector bundles. This is what allows one to transport differential forms
and maps between the first-jet bundle and the direct sum `V ⊕ Hom(TM, V)`, where a first jet is
the pair of a value and a covariant derivative.

* **Coordinates.** In the first-jet chart at `x₀`, a first jet over `y` is a pair `(w, A)`: a value
  and a chart derivative. Read in the trivializations of `TM` and `V` at `x₀`, its covariant
  derivative is `A + Γ_y w` (`TauCeti.FirstJetBundle.inCoordinates_covariantDerivative`), with `Γ`
  the Christoffel map of `∇` in these trivializations (`TauCeti.Manifold.bundleChristoffelMap`).
  The jet is the first jet of the section which reads `z ↦ w + A (z - φ y)` in the chart `φ` and
  the trivialization at `x₀` (`TauCeti.FirstJetBundle.jet_affineSection`), and the coordinate
  formula for `∇` on such sections gives `A + Γ_y w`.
* **Smoothness.** The projection `J¹V → V` and the inclusion `Hom(TM, V) → J¹V` are smooth with no
  connection (`TauCeti.FirstJetBundle.contMDiff_totalSpace_value`,
  `TauCeti.FirstJetBundle.contMDiff_totalSpace_ofDeriv`). For a covariant derivative `∇` which is
  `C^n` over the base set of every preferred trivialization of `V`, the map `J¹V → Hom(TM, V)`,
  `j ↦ ∇ j`, is `C^n` (`TauCeti.FirstJetBundle.contMDiff_totalSpace_covariantDerivative`),
  since `Γ` is `C^n` (`TauCeti.Manifold.contMDiffOn_bundleChristoffelMap`). For a `C^n`
  connection `cov : CovariantDerivative I F V` on a real manifold, the smoothness hypothesis is
  `CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen` applied to the base sets.
* **The splitting.** Together they give the `C^n` diffeomorphism of total spaces
  `J¹V ≃ V ⊕ Hom(TM, V)` over the identity of `M`
  (`TauCeti.FirstJetBundle.connectionDiffeomorph`), whose inverse sends `(v, A)` to the sum of the
  horizontal lift of `v` and the first jet of `A`. It sends the first jet of a section `s` to
  `(s, ∇ s)` (`TauCeti.FirstJetBundle.connectionDiffeomorph_jet`).
* **Change of connection.** Passing from the splitting of `∇` to that of `∇'` is the fibre shift
  `(v, A) ↦ (v, A - (∇ - ∇') v)` (`TauCeti.FirstJetBundle.connectionDiffeomorph_symm_trans_apply`),
  by the difference-of-connections law of the fibrewise splittings
  (`TauCeti.FirstJetBundle.covariantDerivative_sub_covariantDerivative`).

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §17 (connections and first jets).
* D. J. Saunders, *The Geometry of Jet Bundles*, London Math. Soc. Lecture Note Series 142,
  Cambridge University Press (1989), Chapter 4.
-/

public section

noncomputable section

open Bundle FiberBundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti.FirstJetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

section Coordinates

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}

/-- **The covariant derivative of a first jet in coordinates.** Let `y` lie in the first-jet chart
domain at `x₀`, and let `(w, A)` be the coordinates there of a first jet `j` over `y`. Read in the
trivializations of `TM` and `V` at `x₀`, its covariant derivative is `A + Γ_y w`, where
`Γ = Manifold.bundleChristoffelMap` is the Christoffel map of `∇` in these trivializations. -/
theorem inCoordinates_covariantDerivative (hcov : IsCovariantDerivativeOn F cov) {x₀ y : M}
    (hy : y ∈ baseSet (H := H) F V x₀) (j : FirstJetBundle I F V y) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) F V x₀ y x₀ y
        (covariantDerivative hcov y j) =
      (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀ ⟨y, j⟩).2.2 +
        Manifold.bundleChristoffelMap (Module.finBasis 𝕜 F) (trivializationAt E (TangentSpace I) x₀)
          (hcov.mono (subset_univ (trivializationAt F V x₀).baseSet)) y
          (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀ ⟨y, j⟩).2.1 := by
  have hy' := (mem_baseSet_iff F V).1 hy
  have hyT := mem_baseSet_trivializationAt_tangentSpace_of_mem_baseSet I hy
  set w := (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀ ⟨y, j⟩).2.1
  set A := (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x₀ ⟨y, j⟩).2.2
  -- The jet `j` is the first jet of the affine section with coordinates `(w, A)`, which is
  -- `e.symm z (g z)` for `g = a ∘ φ` and the affine map `a z = w + A (z - φ y)`.
  set a : E → F := fun z ↦ w + A (z - extChartAt I x₀ y)
  have ha := A.hasFDerivAt_const_add_comp_sub w (extChartAt I x₀ y) (extChartAt I x₀ y)
  have hφ := mdifferentiableAt_extChartAt_of_mem_baseSet I hy
  have hg : MDifferentiableAt I 𝓘(𝕜, F) (a ∘ extChartAt I x₀) y :=
    ha.differentiableAt.mdifferentiableAt.comp y hφ
  rw [← jet_affineSection I F hy j, covariantDerivative_jet hcov (mem_univ y)
    (mdifferentiableAt_of_eventually_trivializationAt_eq_affine I F hy
      (eventually_trivializationAt_affineSection I F hy y w A))]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hyT]
  -- The affine section is `e.symm z (g z)` by definition.
  have hs : affineSection I F (V := V) x₀ y w A =
      fun z ↦ (trivializationAt F V x₀).symm z ((a ∘ extChartAt I x₀) z) :=
    funext (affineSection_apply I F x₀ y w A)
  -- Reading a vector of `V y` back through the trivialization at `x₀` recovers its coordinates.
  have hV (v : F) : (trivializationAt F V x₀).continuousLinearMapAt 𝕜 y
      ((trivializationAt F V x₀).symm y v) = v := by
    rw [← Trivialization.symmL_apply (R := 𝕜) _ hy'.1]
    exact Trivialization.continuousLinearMapAt_symmL (R := 𝕜) _ hy'.1 v
  -- The derivative of the chart at `x₀` inverts the trivialization of `TM` at `x₀`.
  have hu : mfderiv I 𝓘(𝕜, E) (extChartAt I x₀) y
      ((trivializationAt E (TangentSpace I) x₀).symm y u) = u := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy'.2,
      ← Trivialization.symmL_apply (R := 𝕜) _ hyT]
    exact Trivialization.continuousLinearMapAt_symmL (R := 𝕜) _ hyT u
  -- By the chain rule, `g = a ∘ φ` has derivative `A` in the trivialization of `TM` at `x₀`.
  have hgd : mvfderiv I (a ∘ extChartAt I x₀) y
      ((trivializationAt E (TangentSpace I) x₀).symm y u) = A u := by
    rw [mvfderiv_comp_apply y ha.differentiableAt.mdifferentiableAt hφ, hu, mvfderiv_eq_fderiv,
      ha.fderiv]
    exact congrArg A (NormedSpace.fromTangentSpace_apply (𝕜 := 𝕜) (extChartAt I x₀ y) u)
  rw [hs, Manifold.covariantDerivative_symm_comp_apply_symm_bundle (Module.finBasis 𝕜 F)
      (trivializationAt E (TangentSpace I) x₀) (hcov.mono (subset_univ _)) hy'.1 hyT hg u, hV,
    hgd]
  simp [a, add_comm]

end Coordinates

section Smooth

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] {n : ℕ∞ω}
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]

/-- **The covariant derivative of first jets is smooth.** For a covariant derivative `∇` on `V`
which is `C^n` over the base set of every preferred trivialization of `V`, the map
`J¹V → Hom(TM, V)`, `j ↦ ∇ j`, is a `C^n` map of total spaces. -/
theorem contMDiff_totalSpace_covariantDerivative (hcov : IsCovariantDerivativeOn F cov)
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    [ContMDiffVectorBundle (n + 1) F V I]
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V x).baseSet) :
    ContMDiff (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, E →L[𝕜] F)) n
      (fun p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V) ↦
        TotalSpace.mk' (E →L[𝕜] F) (E := fun x ↦ TangentSpace I x →L[𝕜] V x) p.proj
          (covariantDerivative hcov p.proj p.snd)) := by
  intro p₀
  have := hsm p₀.proj
  have hp₀ := (mem_baseSet_iff F V).1 (mem_baseSet_self (H := H) F V p₀.proj)
  -- The Christoffel map in the trivializations at the base point of `p₀` is smooth there.
  have hΓ := (Manifold.contMDiffOn_bundleChristoffelMap (n := n) (Module.finBasis 𝕜 F)
    (trivializationAt E (TangentSpace I) p₀.proj)
    (hcov.mono (subset_univ (trivializationAt F V p₀.proj).baseSet))).contMDiffAt
      (((trivializationAt F V p₀.proj).open_baseSet.inter
        (trivializationAt E (TangentSpace I) p₀.proj).open_baseSet).mem_nhds
        ⟨hp₀.1, mem_baseSet_trivializationAt_tangentSpace_of_mem_baseSet I
          (mem_baseSet_self (H := H) F V p₀.proj)⟩)
  -- The coordinates of first jets in the first-jet chart at the base point of `p₀`.
  have hJ := (contMDiffAt_totalSpace_iff.1
    (contMDiffAt_id (I := I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (n := n) (x := p₀))).2
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_proj _, ?_⟩
  refine (((ContinuousLinearMap.snd 𝕜 F (E →L[𝕜] F)).contMDiff.contMDiffAt.comp p₀ hJ).add
    ((hΓ.comp p₀ (contMDiffAt_proj _)).clm_apply
      ((ContinuousLinearMap.fst 𝕜 F (E →L[𝕜] F)).contMDiff.contMDiffAt.comp p₀
        hJ))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_proj_mem_baseSet (H := H) F V p₀] with p hp
  exact inCoordinates_covariantDerivative hcov hp p.snd

end Smooth

section Diffeomorph

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] {n : ℕ∞ω}
  [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I] [ContMDiffVectorBundle (n + 1) F V I]
  {cov cov' : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}

omit [FiniteDimensional 𝕜 E] in
/-- The fibrewise connection splitting is a `C^n` map of total spaces. -/
private theorem contMDiff_totalSpace_connectionEquiv (hcov : IsCovariantDerivativeOn F cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V x).baseSet) :
    ContMDiff (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) n
      (fun p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V) ↦
        TotalSpace.mk' (F × (E →L[𝕜] F)) (E := V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) p.proj
          (connectionEquiv hcov p.proj p.snd)) := fun p ↦ by
  refine Bundle.contMDiffAt_totalSpace_prod_iff.2 ⟨?_, ?_⟩ <;> simp only [connectionEquiv_apply]
  exacts [contMDiff_totalSpace_value p, contMDiff_totalSpace_covariantDerivative hcov hsm p]

/-- **The connection splitting of the first-jet bundle.** A covariant derivative `∇` on `V` which
is `C^n` over the base set of every preferred trivialization of `V` splits the exact sequence
`0 → Hom(TM, V) → J¹V → V → 0` of vector bundles: the fibrewise isomorphisms
`j ↦ (value j, ∇ j)` of `TauCeti.FirstJetBundle.connectionEquiv` form a `C^n` diffeomorphism of
total spaces `J¹V ≃ V ⊕ Hom(TM, V)` over the identity of `M`. -/
def connectionDiffeomorph (hcov : IsCovariantDerivativeOn F cov)
    (hsm : ∀ x, ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V x).baseSet) :
    TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V) ≃ₘ^n⟮I.prod 𝓘(𝕜, F × (E →L[𝕜] F)),
      I.prod 𝓘(𝕜, F × (E →L[𝕜] F))⟯
      TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x) :=
  bundleDiffeomorph (connectionEquiv hcov) (contMDiff_totalSpace_connectionEquiv hcov hsm)

variable (hcov : IsCovariantDerivativeOn F cov)
  (hsm : ∀ x, ContMDiffCovariantDerivativeOn F n cov (trivializationAt F V x).baseSet)

/-- The connection splitting sends a first jet to its value and its covariant derivative. -/
@[simp]
theorem connectionDiffeomorph_apply (p : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    connectionDiffeomorph hcov hsm p =
      ⟨p.proj, (value I F p.proj p.snd, covariantDerivative hcov p.proj p.snd)⟩ := by
  rw [connectionDiffeomorph, bundleDiffeomorph_apply, connectionEquiv_apply]

/-- The inverse of the connection splitting sends a value and a homomorphism to the sum of the
horizontal lift of the value and the first jet of the homomorphism. -/
@[simp]
theorem connectionDiffeomorph_symm_apply
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    (connectionDiffeomorph hcov hsm).symm q =
      ⟨q.proj, horizontalLift hcov q.proj q.snd.1 + ofDeriv I F q.proj q.snd.2⟩ := by
  rw [connectionDiffeomorph, bundleDiffeomorph_symm_apply, connectionEquiv_symm_apply]

/-- The connection splitting sends the first jet of a section differentiable at `x` to its value
and its covariant derivative at `x`. -/
theorem connectionDiffeomorph_jet {s : Π x : M, V x} {x : M} (hs : MDiffAt (T% s) x) :
    connectionDiffeomorph hcov hsm ⟨x, jet I F s x⟩ =
      ⟨x, ((s x, cov s x) : V x × (TangentSpace I x →L[𝕜] V x))⟩ := by
  rw [connectionDiffeomorph_apply, value_jet, covariantDerivative_jet hcov (mem_univ x) hs]

/-- **Change of connection.** Passing from the splitting of `∇` to the splitting of `∇'` fixes
the value and adds to the homomorphism the difference `∇' - ∇` applied to the value:
`(v, A) ↦ (v, A - (∇ - ∇') v)`. -/
theorem connectionDiffeomorph_symm_trans_apply (hcov' : IsCovariantDerivativeOn F cov')
    (hsm' : ∀ x, ContMDiffCovariantDerivativeOn F n cov' (trivializationAt F V x).baseSet)
    (q : TotalSpace (F × (E →L[𝕜] F)) (V ×ᵇ fun x ↦ TangentSpace I x →L[𝕜] V x)) :
    (connectionDiffeomorph hcov hsm).symm.trans (connectionDiffeomorph hcov' hsm') q =
      ⟨q.proj, ((q.snd.1, q.snd.2 - hcov.difference hcov' q.proj q.snd.1) :
        V q.proj × (TangentSpace I q.proj →L[𝕜] V q.proj))⟩ := by
  -- The jet `j` with value `v` and covariant derivative `A` for `∇`.
  set j := (connectionEquiv hcov q.proj).symm q.snd
  have hj := (connectionEquiv hcov q.proj).apply_symm_apply q.snd
  simp only [connectionEquiv_apply, Prod.ext_iff] at hj
  have hsymm : (connectionDiffeomorph hcov hsm).symm q = ⟨q.proj, j⟩ := by
    rw [connectionDiffeomorph_symm_apply]
    simp only [j, connectionEquiv_symm_apply]
  have hsub := covariantDerivative_sub_covariantDerivative hcov hcov' (mem_univ q.proj) j
  rw [hj.1, hj.2] at hsub
  rw [Diffeomorph.coe_trans, Function.comp_apply, hsymm, connectionDiffeomorph_apply, hj.1,
    ← hsub, sub_sub_cancel]

end Diffeomorph

end TauCeti.FirstJetBundle
