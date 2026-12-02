/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smoothness of the covariant derivative induced on an associated bundle

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, and let `G` act smoothly
and linearly on a finite-dimensional real normed space `F`. This file proves that the covariant
derivative `∇ = TauCeti.AssociatedBundle.covariantDerivative A` induced on `V = P ×_G F` is smooth:
it sends `C^(n + 1)` sections to `C^n` sections of `Hom(TB, V)`, that is, it is a
`ContMDiffCovariantDerivative` of every order `n ≤ ∞`
(`TauCeti.AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative`).

The induced covariant derivative is built point by point, from the preferred charts at each base
point. Its smoothness comes from a single chart: over the base set of the preferred trivialization
of `P` at `x₀`, every section `σ` with coordinate `u` in the preferred chart of `V` at `x₀` has

`∇σ y v = [s₀ y, du_y v + (s₀^* A)_y(v)_F (u y)]`,

where `s₀` is the preferred section of `P` at `x₀`
(`TauCeti.AssociatedBundle.covariantDerivative_apply_eq_symmL`). This is the local expression
`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk` along `s₀`, read in the
fixed chart at `x₀`, and `s₀` is smooth over that whole base set
(`TauCeti.PrincipalBundle.contMDiffOn_preferredSection`). Testing `∇σ` on a local frame of the
tangent bundle, each term is smooth: the derivative of the smooth coordinate `u`, and the action on
`u` of the form `A` pulled back along `s₀` and evaluated on the frame
(`ContMDiffAt.mpullback_form_apply`, `ContMDiffOn.fundamentalLinearMap_apply`).

Results about covariant derivatives that assume `ContMDiffCovariantDerivative`, such as the
regularity of `∇_X σ` and the Weitzenböck formulas for Dirac operators, therefore apply to the
connections induced on associated bundles, for instance on spinor bundles.

## Main results

* `TauCeti.AssociatedBundle.covariantDerivative_apply_eq_symmL`: the local expression of the
  induced covariant derivative over the base set of a fixed preferred chart.
* `TauCeti.AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative`: the covariant
  derivative induced by a connection form is `C^n` for every `n ≤ ∞`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (covariant differentiation on associated vector bundles).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.10 (induced covariant derivatives).
-/

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

/-- **The induced covariant derivative in a fixed preferred chart.** Let `A` be a connection form
and `x₀` a point of `B`. Over the base set of the preferred trivialization of `P` at `x₀`, a
section `σ` of `P ×_G F` differentiable at `y`, with coordinate `u` in the preferred chart of the
associated bundle at `x₀`, has covariant derivative

`∇σ y v = [s₀ y, du_y v + (s₀^* A)_y(v)_F (u y)]`,

written through the inverse of that chart, where `s₀` is the preferred section of `P` at `x₀`. -/
theorem covariantDerivative_apply_eq_symmL
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {σ : ∀ y, AssociatedBundle G P F y} {x₀ y : B}
    (hy : y ∈ (trivializationAt G P x₀).baseSet)
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F z (σ z)) y)
    (v : TangentSpace IB y) :
    covariantDerivative A σ y v =
      (trivializationAt F (AssociatedBundle G P F) x₀).symmL ℝ y
        (mvfderiv IB (fun z ↦ (trivializationAt F (AssociatedBundle G P F) x₀ ⟨z, σ z⟩).2) y v +
          fundamentalLinearMap IG G F
            (mpullback (F := EG) IB (IB.prod IG) (PrincipalBundle.preferredSection G P x₀) A.val
              y ![v])
            (trivializationAt F (AssociatedBundle G P F) x₀ ⟨y, σ y⟩).2) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
  set e := trivializationAt F (AssociatedBundle G P F) x₀
  have hye : y ∈ e.baseSet := by rwa [baseSet_trivializationAt]
  have hu : MDifferentiableAt IB 𝓘(ℝ, F) (fun z ↦ (e ⟨z, σ z⟩).2) y :=
    (e.mdifferentiableAt_section_iff IB σ hye).mp hσ
  have hs := ((PrincipalBundle.contMDiffOn_preferredSection (n := ∞) (IB := IB) (IG := IG)
    x₀).contMDiffAt ((trivializationAt G P x₀).open_baseSet.mem_nhds hy)).mdifferentiableAt
    (by simp)
  rw [PrincipalBundle.preferredSection_def] at hs
  have hσu : ∀ᶠ z in 𝓝 y, σ z = mk G ((trivializationAt G P x₀).symm z 1) (e ⟨z, σ z⟩).2 := by
    filter_upwards [(trivializationAt G P x₀).open_baseSet.mem_nhds hy] with z hz
    exact (mk_symm_one_trivializationAt_snd hz (σ z)).symm
  rw [covariantDerivative_apply_of_eventuallyEq_mk hA hs hu hσu, mk_eq_symmL (𝕜 := ℝ) hy,
    (trivializationAt G P x₀).apply_mk_symm hy, one_smul, PrincipalBundle.preferredSection_def]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The local potential of a smooth `𝔤`-valued one-form `A` along the preferred section of `P` at
`x₀`, evaluated on a tangent field which is `C^n` on an open subset `s` of the base set of the
preferred trivialization at `x₀`, is `C^n` on `s`. -/
private theorem contMDiffOn_mpullback_preferredSection_apply
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x₀ : B) {n : ℕ∞}
    (hn : (n : WithTop ℕ∞) + 1 ≤ ∞) {s : Set B} (hs : s ⊆ (trivializationAt G P x₀).baseSet)
    (hso : IsOpen s) {X : ∀ y : B, TangentSpace IB y}
    (hX : ContMDiffOn IB IB.tangent n (fun y ↦ TotalSpace.mk' EB y (X y)) s) :
    ContMDiffOn IB 𝓘(ℝ, EG) n (fun y ↦ mpullback (F := EG) IB (IB.prod IG)
      (PrincipalBundle.preferredSection G P x₀) A.val y ![X y]) s := by
  intro y hy
  have hsec : ContMDiffAt IB (IB.prod IG) ∞ (PrincipalBundle.preferredSection G P x₀) y :=
    (PrincipalBundle.contMDiffOn_preferredSection x₀).contMDiffAt
      ((trivializationAt G P x₀).open_baseSet.mem_nhds (hs hy))
  have hA := ((isSmoothBundleForm_def ∞ A.val).mp (mem_smoothBundleForms.mp A.property))
    (PrincipalBundle.preferredSection G P x₀ y)
  refine ((hA.of_le (by exact_mod_cast le_top)).mpullback_form_apply hsec hn (X := fun _ ↦ X)
    fun _ ↦ (hX y hy).contMDiffAt (hso.mem_nhds hy)).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
  filter_upwards with z
  simp only [Matrix.vec_single_eq_const]

variable [FiniteDimensional ℝ EB] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]

/-- **The induced covariant derivative is smooth.** For a connection form `A` on `P` and a smooth
linear action of `G` on `F`, the covariant derivative induced by `A` on `P ×_G F` is `C^n` for every
`n ≤ ∞`: it sends `C^(n + 1)` sections to `C^n` sections of `Hom(TB, P ×_G F)`. -/
theorem contMDiffCovariantDerivative_covariantDerivative
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) (n : ℕ∞) :
    (covariantDerivative (F := F) A).ContMDiffCovariantDerivative n := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have := contMDiffVectorBundle (𝕜 := ℝ) (n := ∞) (G := G) (F := F) (P := P) (IB := IB) IG
  have hn : (n : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  refine ⟨⟨fun {σ} hσ ↦ contMDiffOn_of_locally_contMDiffOn fun x₀ _ ↦ ?_⟩⟩
  set e := trivializationAt F (AssociatedBundle G P F) x₀
  set eT := trivializationAt EB (TangentSpace IB : B → Type _) x₀
  set W := e.baseSet ∩ eT.baseSet
  have hW : IsOpen W := e.open_baseSet.inter eT.open_baseSet
  have heP : e.baseSet = (trivializationAt G P x₀).baseSet := baseSet_trivializationAt x₀
  refine ⟨W, hW, ⟨FiberBundle.mem_baseSet_trivializationAt' x₀,
    FiberBundle.mem_baseSet_trivializationAt' x₀⟩, ?_⟩
  rw [univ_inter]
  -- Test `∇σ` on the frame of the tangent bundle given by the chart at `x₀`.
  refine Manifold.contMDiffOn_hom_of_localFrame (b := Module.Basis.ofVectorSpace ℝ EB) (e := eT)
    (e' := e) (f := id) (u := W) contMDiffOn_id (fun y hy ↦ ⟨hy.2, hy.1⟩) fun j ↦ ?_
  set X : ∀ y : B, TangentSpace IB y := eT.localFrame (Module.Basis.ofVectorSpace ℝ EB) j
  have hX : ContMDiffOn IB IB.tangent n (fun y ↦ TotalSpace.mk' EB y (X y)) eT.baseSet :=
    eT.contMDiffOn_localFrame_baseSet n _ j
  -- The coordinate `u` of `σ` in the chart at `x₀` is `C^(n + 1)`.
  set u : B → F := fun z ↦ (e ⟨z, σ z⟩).2
  have hu : ContMDiffOn IB 𝓘(ℝ, F) (n + 1) u W :=
    (e.contMDiffOn_section_baseSet_iff.mp (hσ.mono (subset_univ _))).mono inter_subset_left
  -- The local potential of `A` along the preferred section at `x₀`, evaluated on `X`, is `C^n`.
  have ha := contMDiffOn_mpullback_preferredSection_apply (A := A) x₀ hn
    (inter_subset_left.trans heP.subset) hW (hX.mono inter_subset_right)
  have hρ := ha.fundamentalLinearMap_apply (I := IG) (G := G) (hu.of_le le_self_add)
  have hg := (hu.contMDiffOn_mvfderiv_apply hW (hX.mono inter_subset_right) le_rfl).add hρ
  -- On `W`, the coordinate of `∇σ (X)` in the chart at `x₀` is the sum of the two terms.
  rw [e.contMDiffOn_iff fun y (hy : y ∈ W) ↦ e.mem_source.mpr hy.1]
  refine ⟨contMDiffOn_id, hg.congr fun y hy ↦ ?_⟩
  have hyP : y ∈ (trivializationAt G P x₀).baseSet := heP ▸ hy.1
  have hσy : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F z (σ z)) y :=
    ((hσ y (mem_univ y)).contMDiffAt univ_mem).mdifferentiableAt (by simp)
  rw [id, covariantDerivative_apply_eq_symmL hA hyP hσy, e.symmL_apply (R := ℝ) hy.1,
    e.apply_mk_symm hy.1, Pi.add_apply]

end TauCeti.AssociatedBundle
