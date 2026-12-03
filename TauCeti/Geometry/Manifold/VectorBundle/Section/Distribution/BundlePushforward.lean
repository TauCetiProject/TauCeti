/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM

/-!
# Pushforward of bundle-valued distribution densities along smooth maps

Let `f : X → Y` be a smooth map of manifolds modelled on finite-dimensional spaces and `V → Y` a
smooth real vector bundle. A test `s` of `V`, a compactly supported smooth section, pulls back to
the smooth section `x ↦ s (f x)` of the pullback bundle `f*V` over `X`, whose fibre over `x` is
`V (f x)` (`ContMDiffSection.pullback`). It is not compactly supported in general; cut off by a
smooth compactly supported function `χ` it is the test `χ f^*s` of `f*V`, and this is a continuous
linear map of the test spaces (`TauCeti.BundleTest.Pullback.cutoffCompCLM`). Its transpose is the
pushforward of functionals on the tests of `f*V`, cut off by `χ`,
`T ↦ (s ↦ T (χ f^*s))` (`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`).

When `V = B*` is the dual of a vector bundle `B → Y`, with no density factor, the continuous
linear functionals on the tests of `V` are the distribution densities on `Y` with values in `B`,
just as in the scalar case the distribution densities are the functionals on plain test
functions. Since `f*V = (f*B)*` fibrewise, `(f*B*)_x = B*_(f x)`, the functionals on the tests of
`f*V` over `X` are the distribution densities with values in `f*B`, and the pushforward sends
these to distribution densities on `Y` with values in `B`. This generalizes the scalar pushforward
of `TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward`, which treats the
trivial bundles `X × G` and `Y × G`. (For `V = B* ⊗ |Λ|` the functionals on the tests of `V` are
instead the distributional sections of `B`, `TauCeti.BundleDistribution`; these are not what this
file pushes forward, since the tests of `f*V` then carry the density factor `f*|Λ_Y|` rather than
`|Λ_X|`.)

As in the scalar case, the pushforward cut off by `χ` does not depend on `χ` near the support of
`T` (`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM_congr`), is supported in
`f (supp χ ∩ supp T)` (`TauCeti.BundleTest.Pullback.dsupport_cutoffPushforwardCLM_subset`), obeys
the projection formula (`TauCeti.BundleTest.Pullback.smulLeftDualCLM_cutoffPushforwardCLM`) and
sends `δ_x ℓ`, for a functional `ℓ` on `V (f x)`, to `χ(x) δ_(f x) ℓ`. When `f` is proper on the
support of `T` (`TauCeti.BundleTest.IsProperOnSupport`), `T` has a **pushforward**
`f_* T` (`TauCeti.BundleTest.Pullback.pushforward`), the functional `s ↦ T (χ f^*s)` with `χ` equal
to one near `supp T ∩ f⁻¹(supp s)`; it does not depend on the cutoffs, is linear in `T`, is
supported in `f (supp T)` and sends `δ_x ℓ` to `δ_(f x) ℓ`. The cutoff pullbacks form a family of
cutoff pullbacks along `f` (`TauCeti.BundleTest.Pullback.isCutoffPullback_cutoffCompCLM`), so
the pushforward, its cutoff independence, support bounds and linearity specialize the generic
results for `TauCeti.BundleTest.IsCutoffPullback`, shared with the scalar pushforward.

The pushforward is functorial. The fibres of the pullback `id*V` along the identity are those of
`V`, and the fibres of the iterated pullback `f*(g*V)` are those of the pullback `(g ∘ f)*V` along
a composite, so their tests are identified (`TauCeti.BundleTest.Pullback.idTestCLM`,
`TauCeti.BundleTest.Pullback.compTestCLM`). Through these identifications, the pushforward along the
identity is the identity (`TauCeti.BundleTest.Pullback.pushforward_id`), and pushing forward along
`f` and then along `g` is pushing forward along `g ∘ f`
(`TauCeti.BundleTest.Pullback.pushforward_pushforward`).

## Main declarations

* `TauCeti.BundleTest.Pullback.cutoffCompCLM`: the cutoff pullback `s ↦ χ f^*s` of tests.
* `TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`: its transpose, the pushforward of
  functionals cut off by `χ`.
* `TauCeti.BundleTest.Pullback.pushforward`: the pushforward `f_* T` along a map proper on the
  support of `T`, with `TauCeti.BundleTest.Pullback.pushforward_apply_of_eventuallyEq`,
  `TauCeti.BundleTest.Pullback.pushforward_apply_eq_cutoffCompCLM` and
  `TauCeti.BundleTest.Pullback.pushforward_eq_cutoffPushforwardCLM`.
* `TauCeti.BundleTest.Pullback.dsupport_pushforward_subset`: `supp (f_* T) ⊆ f (supp T)`.
* `TauCeti.BundleTest.Pullback.idTestCLM`, `TauCeti.BundleTest.Pullback.compTestCLM`: the tests of
  `V` as tests of `id*V`, and the tests of `(g ∘ f)*V` as tests of `f*(g*V)`.
* `TauCeti.BundleTest.Pullback.pushforward_id`,
  `TauCeti.BundleTest.Pullback.pushforward_pushforward`: functoriality of the pushforward.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions and densities on manifolds, with values in vector bundles)
  and §8.2 (the pushforward of a distribution along a map proper on its support).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, §3
  (pushforward along maps proper on the support).
-/

public noncomputable section

open Bundle Set Filter Function TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold Topology CompactConvergenceCLM

namespace TauCeti.BundleTest.Pullback

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [LocallyCompactSpace E] [IsManifold I ∞ X] [LocallyCompactSpace E'] [IsManifold J ∞ Y]
  [ContMDiffVectorBundle ∞ F V J]

/-! ### Pulling tests back along a smooth map -/

section CutoffComp

/-- The linear map underlying `TauCeti.BundleTest.Pullback.cutoffCompCLM`. -/
private def cutoffCompLinearMap (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J,
        Y⟯) : BundleTest J F V →ₗ[ℝ] BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) where
  toFun s := ofCompactlySupported I F _
    ⟨χ • ((ofCompactlySupported J F V).symm s).val.pullback f,
      smul_function_mem_compactlySupported_of_hasCompactSupport χ hχ _⟩
  map_add' s t := by
    ext x
    simp only [map_add, Submodule.coe_add, pullback_add,
      LinearEquiv.symm_apply_apply, ContMDiffSection.smul_apply, coe_add, Pi.add_apply,
      AddMemClass.mk_add_mk]
    -- The fibre of `f*V` at `x` is `V (f x)`.
    exact smul_add (χ x) ((((ofCompactlySupported J F V).symm s).val.pullback f) x)
      ((((ofCompactlySupported J F V).symm t).val.pullback f) x)
  map_smul' a s := by
    ext x
    simp only [map_smul, SetLike.val_smul, pullback_smul,
      LinearEquiv.symm_apply_apply, ContMDiffSection.smul_apply, coe_smul, Pi.smul_apply,
      RingHom.id_apply, SetLike.mk_smul_mk]
    -- The fibre of `f*V` at `x` is `V (f x)`.
    exact smul_comm (χ x) a ((((ofCompactlySupported J F V).symm s).val.pullback f) x)

/-- The **pullback of tests along a smooth map `f : X → Y`, cut off by `χ`**: a test `s` of a
vector bundle `V` over `Y` is sent to the test `x ↦ χ x • s (f x)` of the pullback bundle `f*V`
over `X`, for a smooth compactly supported function `χ` on `X`. It is a continuous linear map for
the test topologies. Its transpose is the pushforward of a functional cut off by `χ`
(`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`). -/
def cutoffCompCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest J F V →L[ℝ] BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) where
  toLinearMap := cutoffCompLinearMap χ hχ f
  -- On sections, the map is the pullback along `f` followed by multiplication by `χ`, and it
  -- sends every test into the tests supported in `tsupport χ`.
  cont := by
    -- The fibre maps are multiplication by `χ`, in the fibres `(f*V) x = V (f x)`.
    let ϕ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x → ((ContinuousMap.ofClass f) *ᵖ V) x :=
      fun x v ↦ χ x • v
    have hT (s : BundleTest J F V) (x : X) : cutoffCompLinearMap χ hχ f s x = ϕ x (s (f x)) := by
      simp only [ϕ, cutoffCompLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.symm_apply_apply, ContMDiffSection.smul_apply]
      -- The fibre of `f*V` at `x` is `V (f x)`.
      erw [pullback_apply]
    refine continuous_of_apply_eq_pullback f ϕ
      ((χ.contMDiff.comp (contMDiff_proj _)).smul_totalSpace contMDiff_id) _ hT
      fun _ ↦ ⟨⟨tsupport χ, hχ.isCompact⟩, fun s _ ↦ ?_⟩
    rw [Compacts.coe_mk]
    refine closure_minimal (fun x hx ↦ subset_tsupport χ ?_) (isClosed_tsupport χ)
    rw [Set.mem_ofPred_eq, hT] at hx
    exact left_ne_zero_of_smul hx

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass f *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
theorem cutoffCompCLM_apply (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest J F V) (x : X) :
    cutoffCompCLM χ hχ f s x = χ x • s (f x) := by
  simp only [cutoffCompCLM, cutoffCompLinearMap,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply,
    ContMDiffSection.smul_apply]
  -- The fibre of `f*V` at `x` is `V (f x)`.
  erw [pullback_apply]
  rfl

/-- The cutoff pullback of a test `s` agrees with `s ∘ f` near every point of a set `S`, when the
cutoff is one near the points of `S` mapped into the support of `s`. -/
theorem cutoffCompCLM_eventuallyEq {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (s : BundleTest J F V) {S : Set X}
    (hχ : ∀ᶠ x in 𝓝ˢ (S ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) {x : X} (hx : x ∈ S) :
    ∀ᶠ z in 𝓝 x, cutoffCompCLM χ hχc f s z = s (f z) := by
  by_cases hfx : f x ∈ closure {y | s y ≠ 0}
  · filter_upwards [hχ.filter_mono (nhds_le_nhdsSet
      (show x ∈ S ∩ f ⁻¹' closure {y | s y ≠ 0} from ⟨hx, hfx⟩))] with z hz
    exact (cutoffCompCLM_apply χ hχc f s z).trans (by rw [hz, one_smul])
  · -- Near `x`, `f` takes values off the support of `s`, where `s` vanishes.
    filter_upwards [BundleTest.eventually_apply_comp_eq_zero f.contMDiff.continuous s hfx] with z hz
    exact (cutoffCompCLM_apply χ hχc f s z).trans (by rw [hz, smul_zero])

/-- The cutoff pullback of `s` is supported in the part of the support of `χ` that `f` maps into
the support of `s`. -/
theorem closure_cutoffCompCLM_ne_zero_subset (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (s : BundleTest J F V) :
    closure {x | cutoffCompCLM χ hχ f s x ≠ 0} ⊆
      _root_.tsupport χ ∩ f ⁻¹' closure {y | s y ≠ 0} :=
  closure_minimal (fun x hx ↦ by
      -- The fibre of `f*V` at `x` is `V (f x)`.
      have hx' : χ x • s (f x) ≠ 0 := by
        simp only [mem_ofPred_eq, cutoffCompCLM_apply] at hx
        exact hx
      rw [smul_ne_zero_iff] at hx'
      exact ⟨subset_tsupport _ hx'.1, subset_closure hx'.2⟩)
    ((_root_.isClosed_tsupport _).inter (isClosed_closure.preimage f.contMDiff.continuous))

/-- Cutoff pullbacks with two cutoffs differ by a test supported where the cutoffs differ. -/
theorem closure_cutoffCompCLM_sub_ne_zero_subset {χ χ' : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) (hχ' : HasCompactSupport χ') (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest J F V) :
    closure {x | (cutoffCompCLM χ hχ f s - cutoffCompCLM χ' hχ' f s) x ≠ 0} ⊆
      closure {x | χ x ≠ χ' x} :=
  closure_mono fun x hx ↦ by
    -- The fibre of `f*V` at `x` is `V (f x)`.
    have hx' : χ x • s (f x) - χ' x • s (f x) ≠ 0 := by
      simp only [mem_ofPred_eq, sub_apply, cutoffCompCLM_apply] at hx
      exact hx
    rw [← sub_smul, smul_ne_zero_iff] at hx'
    exact sub_ne_zero.1 hx'.1

variable (f) in
/-- The cutoff pullbacks `s ↦ χ f^*s` form a family of cutoff pullbacks along `f`, so the generic
pushforward theory of `TauCeti.BundleTest.IsCutoffPullback` applies to them. -/
theorem isCutoffPullback_cutoffCompCLM (f : C^∞⟮I, X; J, Y⟯) :
    IsCutoffPullback (I := I) (J := J) (F := F) (V := V) (F' := F)
      (V' := (ContinuousMap.ofClass f) *ᵖ V) f fun χ hχ ↦ cutoffCompCLM χ hχ f where
  closure_ne_zero_subset χ hχ := closure_cutoffCompCLM_ne_zero_subset χ hχ f
  closure_sub_ne_zero_subset hχ hχ' := closure_cutoffCompCLM_sub_ne_zero_subset hχ hχ' f

/-- Multiplying a cutoff pullback by a smooth function `ψ` on `X` multiplies the cutoff by `ψ`. -/
theorem smulLeftCLM_cutoffCompCLM (ψ : C^∞⟮I, X; ℝ⟯) (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (s : BundleTest J F V) :
    smulLeftCLM ψ (cutoffCompCLM χ hχ f s) = cutoffCompCLM (ψ * χ) hχ.mul_left f s := by
  ext x
  simp only [smulLeftCLM_apply, cutoffCompCLM_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply]
  exact smul_smul (ψ x) (χ x) (s (f x))

/-- The cutoff pullback of `g s`, for a smooth function `g` on `Y`, is the cutoff pullback of `s`
with the cutoff `χ · (g ∘ f)`. -/
theorem cutoffCompCLM_smulLeftCLM (g : C^∞⟮J, Y; ℝ⟯) (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (s : BundleTest J F V) :
    cutoffCompCLM χ hχ f (smulLeftCLM g s) = cutoffCompCLM (χ * g.comp f) hχ.mul_right f s := by
  ext x
  simp only [cutoffCompCLM_apply, smulLeftCLM_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply,
    ContMDiffMap.comp_apply, mul_smul]
  -- The fibre of `f*V` at `x` is `V (f x)`.
  rfl

end CutoffComp

/-! ### Pushforward of functionals with a cutoff -/

section Dual

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℝ W]

/-- The **pushforward of a functional cut off by `χ`**: the transpose `T ↦ T ∘ (χ f^*)` of the
cutoff pullback of tests (`TauCeti.BundleTest.Pullback.cutoffCompCLM`), from the functionals on the
tests of the pullback bundle `f*V` over `X` to the functionals on the tests of `V` over `Y`. It is
a continuous linear map for the topologies of uniform convergence on compact sets of tests. For
`T` compactly supported and `χ` equal to one near its support, it is the pushforward `f_* T`
(`TauCeti.BundleTest.Pullback.pushforward_eq_cutoffPushforwardCLM`). -/
def cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯) :
    (BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) →L[ℝ] BundleTest J F V →L_c[ℝ] W :=
  (cutoffCompCLM χ hχ f).precompCompactConvergenceCLM W

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass f *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
theorem cutoffPushforwardCLM_apply (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W)
    (s : BundleTest J F V) :
    cutoffPushforwardCLM χ hχ f T s = T (cutoffCompCLM χ hχ f s) :=
  (rfl)

/-- **Independence of the cutoff.** If `T` vanishes on the tests supported in a set `O`, then
cutoffs `χ` and `χ'` that agree off a closed subset of `O` give the same pushforward of `T`. In
particular all cutoffs equal to `1` near the support of `T` give the same pushforward. -/
theorem cutoffPushforwardCLM_congr {χ χ' : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ)
    (hχ' : HasCompactSupport χ') (f : C^∞⟮I, X; J, Y⟯)
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W} {O : Set X}
    (hT : ∀ s : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V),
        closure {x | s x ≠ 0} ⊆ O → T s = 0)
    (hχχ' : closure {x | χ x ≠ χ' x} ⊆ O) :
    cutoffPushforwardCLM χ hχ f T = cutoffPushforwardCLM χ' hχ' f T := by
  ext s
  exact (isCutoffPullback_cutoffCompCLM f).map_congr hχ hχ' hT hχχ' s

/-- **The support of a pushforward.** If `T` vanishes on the tests supported in `O`, then
`f_* (χ T)` vanishes on the tests whose support avoids the image under `f` of the part of the
support of `χ` outside `O`. With `O` the complement of the support of `T`, this says that the
support of `f_* (χ T)` lies in `f (supp χ ∩ supp T)`. -/
theorem cutoffPushforwardCLM_apply_eq_zero_of_disjoint {χ : C^∞⟮I, X; ℝ⟯}
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W} {O : Set X}
    (hT : ∀ s : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V),
        closure {x | s x ≠ 0} ⊆ O → T s = 0)
    {s : BundleTest J F V}
    (hs : Disjoint (closure {y | s y ≠ 0}) (f '' (_root_.tsupport χ \ O))) :
    cutoffPushforwardCLM χ hχ f T s = 0 :=
  (isCutoffPullback_cutoffCompCLM f).map_eq_zero_of_disjoint hχ hT hs

/-- Multiplying `T` by a smooth function `ψ` before pushing it forward with the cutoff `χ` is
pushing `T` forward with the cutoff `ψ χ`. -/
theorem cutoffPushforwardCLM_smulLeftDualCLM (ψ : C^∞⟮I, X; ℝ⟯) (χ : C^∞⟮I, X; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) :
    cutoffPushforwardCLM χ hχ f (smulLeftDualCLM ψ T) =
      cutoffPushforwardCLM (ψ * χ) hχ.mul_left f T := by
  ext s
  rw [cutoffPushforwardCLM_apply, cutoffPushforwardCLM_apply, smulLeftDualCLM_apply,
    smulLeftCLM_cutoffCompCLM]

/-- **The projection formula**: multiplying the pushforward `f_* (χ T)` by a smooth function `g`
on `Y` is pushing `T` forward with the cutoff `χ · (g ∘ f)`. -/
theorem smulLeftDualCLM_cutoffPushforwardCLM (g : C^∞⟮J, Y; ℝ⟯) (χ : C^∞⟮I, X; ℝ⟯)
    (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) :
    smulLeftDualCLM g (cutoffPushforwardCLM χ hχ f T) =
      cutoffPushforwardCLM (χ * g.comp f) hχ.mul_right f T := by
  ext s
  rw [smulLeftDualCLM_apply, cutoffPushforwardCLM_apply, cutoffPushforwardCLM_apply,
    cutoffCompCLM_smulLeftCLM]

/-- The pushforward of a point mass is a point mass at the image point:
`f_* (χ δ_x ℓ) = χ(x) δ_(f x) ℓ`, for a continuous linear map `ℓ` on the fibre
`(f*V)_x = V (f x)`. -/
@[simp]
theorem cutoffPushforwardCLM_delta (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (x : X) (ℓ : V (f x) →L[ℝ] W) :
    dsimp% only [ContinuousMap.coe_ofClass]
      (cutoffPushforwardCLM χ hχ f (delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x
          ℓ) =
        χ x • delta (I := J) (F := F) (V := V) (f x) ℓ) := by
  -- Work with the statement before `ContinuousMap.coe_mk` normalizes the pullback-bundle type.
  change cutoffPushforwardCLM χ hχ f (delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V)
      x ℓ) =
    χ x • delta (I := J) (F := F) (V := V) (f x) ℓ
  ext s
  rw [cutoffPushforwardCLM_apply]
  -- The fibre of `f*V` at `x` is `V (f x)`, on which `ℓ` acts.
  refine (delta_apply (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x ℓ _).trans ?_
  refine ((congrArg ℓ (cutoffCompCLM_apply χ hχ f s x)).trans (ℓ.map_smul (χ x) (s (f x)))).trans ?_
  rw [_root_.smul_apply, delta_apply]

end Dual

/-! ### Tests of pullbacks along the identity and along composites -/

section PullbackTests

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [LocallyCompactSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F V')] [FiberBundle F V'] [VectorBundle ℝ F V']
  [ContMDiffVectorBundle ∞ F V' K]

omit [∀ y, Module ℝ (V y)] [VectorBundle ℝ F V] [LocallyCompactSpace E'] [IsManifold J ∞ Y]
  [ContMDiffVectorBundle ∞ F V J] in
/-- The map of total spaces from `V` to its pullback `id*V` along the identity, the identity on
every fibre `V y = (id*V) y`, is smooth. -/
private theorem contMDiff_mk_idPullback :
    ContMDiff (J.prod 𝓘(ℝ, F)) (J.prod 𝓘(ℝ, F)) ∞ fun p : TotalSpace F V ↦
      TotalSpace.mk' F (E := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
        p.proj p.snd :=
  (Bundle.Pullback.contMDiff_iff (E := V)
    (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) contMDiff_id).2
    ⟨contMDiff_proj V, contMDiff_id⟩

/-- The linear map underlying `TauCeti.BundleTest.Pullback.idTestCLM`. -/
private def idTestLinearMap :
    BundleTest J F V →ₗ[ℝ]
      BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) :=
  (ofCompactlySupported J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
    ).toLinearMap ∘ₗ
  ContMDiffSection.mapCompactlySupported (V := V)
    (W := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
    (fun _ ↦ LinearMap.id) contMDiff_mk_idPullback ∘ₗ (ofCompactlySupported J F V).symm.toLinearMap

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [ContMDiffVectorBundle ∞ F V J] in
private theorem idTestLinearMap_apply (s : BundleTest J F V) (y : Y) :
    idTestLinearMap s y = s y := by
  simp only [idTestLinearMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  -- The fibre maps are identities between fibres which are equal by definition, so the goal is
  -- not type-correct at the transparency `rw` uses; the equations are composed as terms instead.
  exact (DFunLike.congr_fun (ContMDiffSection.coe_mapCompactlySupported _ _ _) _).trans
    (ContMDiffSection.mapLinearMap_apply _ _ _ _)

/-- The **tests of `V` as tests of its pullback `id*V` along the identity**: the fibre `(id*V) y`
is `V y`, and a test `s` of `V` is the test `y ↦ s y` of `id*V`. -/
def idTestCLM :
    BundleTest J F V →L[ℝ]
      BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) where
  toLinearMap := idTestLinearMap
  cont := continuous_of_apply_eq_pullback (V := V)
    (V' := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
    ContMDiffMap.id (fun _ v ↦ v) contMDiff_id _ idTestLinearMap_apply fun K ↦
      ⟨K, fun s hs ↦ by
        refine (closure_mono fun y hy ↦ ?_).trans hs
        exact mt (fun h ↦ (idTestLinearMap_apply s y).trans h) hy⟩

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass id *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- The test `idTestCLM s` of `id*V` has the values of the test `s` of `V`. -/
theorem idTestCLM_apply (s : BundleTest J F V) (y : Y) : idTestCLM s y = s y :=
  idTestLinearMap_apply s y

omit [LocallyCompactSpace E] [IsManifold I ∞ X] [LocallyCompactSpace E'] [IsManifold J ∞ Y]
  [LocallyCompactSpace E''] [IsManifold K ∞ Z] [∀ z, Module ℝ (V' z)]
  [VectorBundle ℝ F V'] [ContMDiffVectorBundle ∞ F V' K] in
/-- The map of total spaces from the pullback `(g ∘ f)*V'` along a composite to the iterated
pullback `f*(g*V')`, the identity on every fibre `V' (g (f x))`, is smooth. -/
private theorem contMDiff_mk_compPullback (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      fun p : TotalSpace F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') ↦
        TotalSpace.mk' F (E := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
          p.proj p.snd := by
  refine (Bundle.Pullback.contMDiff_iff (E := (ContinuousMap.ofClass g) *ᵖ V')
    (ContinuousMap.ofClass f) f.contMDiff).2 ⟨contMDiff_proj _, ?_⟩
  -- Read in `g*V'`, the map is `p ↦ (f p.proj, p.snd)`, and read in `V'` it is the canonical map
  -- of `(g ∘ f)*V'` to `V'`.
  exact (Bundle.Pullback.contMDiff_iff (E := V') (ContinuousMap.ofClass g) g.contMDiff).2
    ⟨f.contMDiff.comp (contMDiff_proj _), Bundle.Pullback.contMDiff_lift (E := V')
      (ContinuousMap.ofClass (g.comp f)) (g.comp f).contMDiff⟩

/-- The linear map underlying `TauCeti.BundleTest.Pullback.compTestCLM`. -/
private def compTestLinearMap (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') →ₗ[ℝ]
      BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) :=
  (ofCompactlySupported I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
    ).toLinearMap ∘ₗ
  ContMDiffSection.mapCompactlySupported (V := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
    (W := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
    (fun _ ↦ LinearMap.id) (contMDiff_mk_compPullback g f) ∘ₗ
  (ofCompactlySupported I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')).symm.toLinearMap

omit [LocallyCompactSpace E] [IsManifold I ∞ X] [LocallyCompactSpace E'] [IsManifold J ∞ Y]
  [LocallyCompactSpace E''] [IsManifold K ∞ Z] [ContMDiffVectorBundle ∞ F V' K] in
private theorem compTestLinearMap_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) (x : X) :
    compTestLinearMap g f s x = s x := by
  simp only [compTestLinearMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.symm_apply_apply]
  -- The fibre maps are identities between fibres which are equal by definition, so the goal is
  -- not type-correct at the transparency `rw` uses; the equations are composed as terms instead.
  exact (DFunLike.congr_fun (ContMDiffSection.coe_mapCompactlySupported _ _ _) _).trans
    (ContMDiffSection.mapLinearMap_apply _ _ _ _)

/-- The **tests of `(g ∘ f)*V'` as tests of the iterated pullback `f*(g*V')`**, for smooth maps
`f : X → Y` and `g : Y → Z`: both fibres over `x` are `V' (g (f x))`, and a test `s` of
`(g ∘ f)*V'` is the test `x ↦ s x` of `f*(g*V')`. -/
def compTestCLM (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') →L[ℝ]
      BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) where
  toLinearMap := compTestLinearMap g f
  cont := continuous_of_apply_eq_pullback (V := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
    (V' := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
    ContMDiffMap.id (fun _ v ↦ v)
    ((contMDiff_mk_compPullback g f).comp (Bundle.Pullback.contMDiff_lift
      (E := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
      (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮I, X; I, X⟯)) contMDiff_id))
    _ (compTestLinearMap_apply g f) fun K ↦
      ⟨K, fun s hs ↦ by
        refine (closure_mono fun x hx ↦ ?_).trans hs
        exact mt (fun h ↦ (compTestLinearMap_apply g f s x).trans h) hx⟩

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLM_apply`.
/-- The test `compTestCLM g f s` of `f*(g*V')` has the values of the test `s` of `(g ∘ f)*V'`. -/
theorem compTestCLM_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) (x : X) :
    compTestCLM g f s x = s x :=
  compTestLinearMap_apply g f s x

/-- Along the identity, the cutoff pullback of a test is its product with the cutoff, read in
`id*V`. -/
theorem cutoffCompCLM_id (χ : C^∞⟮J, Y; ℝ⟯) (hχ : HasCompactSupport χ) (s : BundleTest J F V) :
    cutoffCompCLM χ hχ ContMDiffMap.id s = idTestCLM (smulLeftCLM χ s) := by
  ext y
  rw [cutoffCompCLM_apply, idTestCLM_apply, smulLeftCLM_apply]
  -- The two sides are `χ y • s y`, in the fibres `(id*V) y` and `V y`, equal by definition.
  rfl

/-- **Cutoff pullbacks compose**: pulling a test back along `g` with the cutoff `χ'` and then along
`f` with the cutoff `χ` is pulling it back along `g ∘ f` with the cutoff `χ · (χ' ∘ f)`, read in the
iterated pullback `f*(g*V')`. -/
theorem cutoffCompCLM_cutoffCompCLM (χ' : C^∞⟮J, Y; ℝ⟯) (hχ' : HasCompactSupport χ')
    (g : C^∞⟮J, Y; K, Z⟯) (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest K F V') :
    cutoffCompCLM χ hχ f (cutoffCompCLM χ' hχ' g s) =
      compTestCLM g f (cutoffCompCLM (χ * χ'.comp f) hχ.mul_right (g.comp f) s) := by
  ext x
  rw [cutoffCompCLM_apply, cutoffCompCLM_apply, compTestCLM_apply, cutoffCompCLM_apply]
  exact smul_smul (χ x) (χ' (f x)) (s (g (f x)))

end PullbackTests

variable [FiniteDimensional ℝ E]

/-! ### The pushforward -/

section Pushforward

variable [T2Space X] {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
  {f : C^∞⟮I, X; J, Y⟯} {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}

variable (T) in
/-- The **pushforward** `f_* T` of a continuous linear functional `T` on the tests of the pullback
bundle `f*V` over `X`, along a smooth map `f : X → Y` proper on the support of `T`: the functional
on the tests of `V` over `Y` pairing a test `s` with `T` through `T (χ f^*s)`, where `χ` is a smooth
compactly supported function on `X` equal to one near `supp T ∩ f⁻¹(supp s)`. Its value does not
depend on `χ` (`TauCeti.BundleTest.Pullback.pushforward_apply_of_eventuallyEq`). It is the
pushforward through the family of cutoff pullbacks `TauCeti.BundleTest.Pullback.cutoffCompCLM`
(`TauCeti.BundleTest.IsCutoffPullback.pushforward`). For `V = B*` the dual of a vector bundle
`B → Y`, the functionals on the tests of `f*V` are the distribution densities with values in
`f*B`, and `f_* T` is their pushforward, a distribution density with values in `B`. -/
def pushforward (hT : IsProperOnSupport ⇑T f) : BundleTest J F V →L_c[ℝ] W :=
  (isCutoffPullback_cutoffCompCLM f).pushforward T hT

/-- **Values of the pushforward with a cutoff.** `(f_* T) s = T (χ f^*s)` for every smooth
compactly supported `χ` equal to one near `supp T ∩ f⁻¹(supp s)`. -/
theorem pushforward_apply_eq_cutoffCompCLM (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {χ : C^∞⟮I, X; ℝ⟯} (hχc : HasCompactSupport χ)
    (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑T ∩ f ⁻¹' closure {y | s y ≠ 0}), χ x = 1) :
    pushforward T hT s = T (cutoffCompCLM χ hχc f s) :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_apply_eq hT s hχc hχ

/-- **Values of the pushforward.** `(f_* T) s = T t` for every test `t` of `f*V` which agrees with
`f^*s` near each point of the support of `T`. -/
theorem pushforward_apply_of_eventuallyEq (hT : IsProperOnSupport ⇑T f) (s : BundleTest J F V)
    {t : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V)}
    (ht : ∀ x ∈ dsupport ⇑T, ∀ᶠ z in 𝓝 x, t z = s (f z)) : pushforward T hT s = T t :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_apply_of_eventuallyEq hT s fun _ hχc hχ x hx ↦
    ((cutoffCompCLM_eventuallyEq hχc f s hχ hx).and (ht x hx)).mono fun _ h ↦ h.1.trans h.2.symm

/-- **The pushforward of a compactly supported functional** is its pushforward cut off by any
smooth compactly supported function equal to one near its support. -/
theorem pushforward_eq_cutoffPushforwardCLM (hT : IsProperOnSupport ⇑T f) {χ : C^∞⟮I, X; ℝ⟯}
    (hχc : HasCompactSupport χ) (hχ : ∀ᶠ x in 𝓝ˢ (dsupport ⇑T), χ x = 1) :
    pushforward T hT = cutoffPushforwardCLM χ hχc f T := by
  ext s
  exact pushforward_apply_eq_cutoffCompCLM hT s hχc (hχ.filter_mono (nhdsSet_mono
    inter_subset_left))

/-! ### The support of the pushforward -/

omit [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W] in
/-- **The support of a pushforward with a cutoff** lies in the image of the part of the support of
`T` in the support of the cutoff: `supp f_* (χ T) ⊆ f (supp χ ∩ supp T)`. -/
theorem dsupport_cutoffPushforwardCLM_subset [T2Space Y] [ContinuousConstSMul ℝ W]
    {χ : C^∞⟮I, X; ℝ⟯} (hχ : HasCompactSupport χ) :
    dsupport ⇑(cutoffPushforwardCLM χ hχ f T) ⊆ f '' (_root_.tsupport χ ∩ dsupport ⇑T) :=
  (isCutoffPullback_cutoffCompCLM f).dsupport_comp_subset f.contMDiff.continuous hχ

/-- **The support of the pushforward** lies in the image of the support:
`supp (f_* T) ⊆ f (supp T)`. -/
theorem dsupport_pushforward_subset [T2Space Y] (hT : IsProperOnSupport ⇑T f) :
    dsupport ⇑(pushforward T hT) ⊆ f '' dsupport ⇑T :=
  (isCutoffPullback_cutoffCompCLM f).dsupport_pushforward_subset f.contMDiff.continuous hT

/-- If `f` is proper on the support of `T` and `g ∘ f` is too, then `g` is proper on the support of
the pushforward `f_* T`. -/
theorem isProperOnSupport_pushforward [T2Space Y] {Z : Type*} [TopologicalSpace Z] {g : Y → Z}
    (hT : IsProperOnSupport ⇑T f) (hgfT : IsProperOnSupport ⇑T (g ∘ f)) :
    IsProperOnSupport ⇑(pushforward T hT) g :=
  (isCutoffPullback_cutoffCompCLM f).isProperOnSupport_pushforward f.contMDiff.continuous hT hgfT

/-! ### Linearity -/

/-- The pushforward of the zero functional is zero. -/
@[simp]
theorem pushforward_zero
    (h0 : IsProperOnSupport ⇑(0 : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W) f) :
    pushforward 0 h0 = 0 :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_zero h0

/-- The pushforward is additive. -/
theorem pushforward_add {S : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ V) →L_c[ℝ] W}
    (hS : IsProperOnSupport ⇑S f) (hT : IsProperOnSupport ⇑T f)
    (hST : IsProperOnSupport ⇑(S + T) f := hS.add hT) :
    pushforward (S + T) hST = pushforward S hS + pushforward T hT :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_add hS hT hST

/-- The pushforward commutes with scalar multiplication. -/
theorem pushforward_smul {R : Type*} [Monoid R] [DistribMulAction R W] [SMulCommClass ℝ R W]
    [ContinuousConstSMul R W] (hT : IsProperOnSupport ⇑T f) (c : R)
    (hcT : IsProperOnSupport ⇑(c • T) f := hT.smul c) :
    pushforward (c • T) hcT = c • pushforward T hT :=
  (isCutoffPullback_cutoffCompCLM f).pushforward_smul hT c hcT

/-! ### Point masses -/

/-- **The pushforward of a point mass** is the point mass at the image point:
`f_* δ_x ℓ = δ_(f x) ℓ`, for a continuous linear map `ℓ` on the fibre `(f*V)_x = V (f x)`. -/
@[simp]
theorem pushforward_delta (x : X) (ℓ : V (f x) →L[ℝ] W)
    (h : IsProperOnSupport ⇑(delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x ℓ) f) :
    pushforward (delta (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x ℓ) h =
      delta (I := J) (F := F) (V := V) (f x) ℓ := by
  obtain ⟨χ, hχc, hχ⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiffMap_one_nhds_hasCompactSupport I
  rw [pushforward_eq_cutoffPushforwardCLM h hχc (hχ.filter_mono (nhdsSet_mono
    (dsupport_delta_subset (I := I) (F := F) (V := (ContinuousMap.ofClass f) *ᵖ V) x ℓ)))]
  refine (cutoffPushforwardCLM_delta χ hχc f x ℓ).trans ?_
  rw [hχ.self_of_nhdsSet x (mem_singleton x), one_smul]

end Pushforward

/-! ### Functoriality -/

section Functoriality

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [LocallyCompactSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F V')] [FiberBundle F V'] [VectorBundle ℝ F V']
  [ContMDiffVectorBundle ∞ F V' K]

variable [T2Space X] {W : Type*} [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]

/-! #### The pushforward along the identity and along composites -/

omit [FiniteDimensional ℝ E] [T2Space X] [LocallyConvexSpace ℝ W] [LocallyCompactSpace E']
  [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
/-- The identification `TauCeti.BundleTest.Pullback.compTestCLM` of the tests of `(g ∘ f)*V'` and
of `f*(g*V')` keeps supports, so reading a functional on the tests of `f*(g*V')` on those of
`(g ∘ f)*V'` does not enlarge its support. -/
theorem dsupport_precompCompactConvergenceCLM_compTestCLM_subset (g : C^∞⟮J, Y; K, Z⟯)
    (f : C^∞⟮I, X; J, Y⟯)
    (T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) →L_c[ℝ]
      W) :
    dsupport ⇑((compTestCLM g f).precompCompactConvergenceCLM W T) ⊆ dsupport ⇑T := by
  have h : ⇑((compTestCLM g f).precompCompactConvergenceCLM W T) = ⇑T ∘ ⇑(compTestCLM g f) :=
    funext fun s ↦ ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ T s
  rw [h]
  refine dsupport_comp_subset_dsupport ⇑T fun s ↦ closure_mono fun x hx ↦ ?_
  exact mt (fun h ↦ (compTestCLM_apply g f s x).trans h) hx


omit [FiniteDimensional ℝ E] [T2Space X] in
/-- **The pushforward along the identity.** Pushing a functional `T` on the tests of `id*V` forward
along the identity of `Y` gives `T` itself, read on the tests of `V` through the identification
`TauCeti.BundleTest.Pullback.idTestCLM` of the fibres `(id*V) y = V y`. -/
theorem pushforward_id [FiniteDimensional ℝ E'] [T2Space Y]
    {T : BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) →L_c[ℝ]
      W}
    (hT : IsProperOnSupport ⇑T (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) :
    pushforward T hT = idTestCLM.precompCompactConvergenceCLM W T := by
  ext s
  rw [ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  exact pushforward_apply_of_eventuallyEq hT s fun _ _ ↦
    Eventually.of_forall fun z ↦ idTestCLM_apply s z

/-- **Functoriality of the pushforward.** For smooth maps `f : X → Y` and `g : Y → Z` and a
functional `T` on the tests of the iterated pullback `f*(g*V')`, with `f` and `g ∘ f` proper on the
support of `T`, pushing `T` forward along `f` and then along `g` is pushing it forward along
`g ∘ f`, `T` being read on the tests of `(g ∘ f)*V'` through the identification
`TauCeti.BundleTest.Pullback.compTestCLM` of the fibres `(f*(g*V')) x = ((g ∘ f)*V') x`. -/
theorem pushforward_pushforward [FiniteDimensional ℝ E'] [T2Space Y] {g : C^∞⟮J, Y; K, Z⟯}
    {f : C^∞⟮I, X; J, Y⟯}
    {T : BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) →L_c[ℝ] W}
    (hT : IsProperOnSupport ⇑T f) (hgfT : IsProperOnSupport ⇑T (g.comp f))
    (hgT : IsProperOnSupport ⇑(pushforward T hT) g := isProperOnSupport_pushforward hT hgfT)
    (hgfT' : IsProperOnSupport ⇑((compTestCLM g f).precompCompactConvergenceCLM W T) (g.comp f) :=
      hgfT.mono (dsupport_precompCompactConvergenceCLM_compTestCLM_subset g f T)) :
    pushforward (pushforward T hT) hgT =
      pushforward ((compTestCLM g f).precompCompactConvergenceCLM W T) hgfT' := by
  ext s
  -- The part `L` of the support of `T` over `supp s` is compact, and so is its image in `Y`.
  set L := dsupport ⇑T ∩ (g.comp f) ⁻¹' closure {z | s z ≠ 0}
  have hL : IsCompact L := hgfT.isCompact s.isCompact_tsupport
  obtain ⟨χ, hχc, hχ⟩ := hL.exists_contMDiffMap_one_nhds_hasCompactSupport I
  obtain ⟨χ', hχc', hχ'⟩ :=
    (hL.image f.contMDiff.continuous).exists_contMDiffMap_one_nhds_hasCompactSupport J
  -- `f (supp T) ∩ g⁻¹(supp s)` is the image of `L`.
  have hfL : f '' dsupport ⇑T ∩ g ⁻¹' closure {z | s z ≠ 0} = f '' L := by
    rw [← image_inter_preimage, preimage_preimage]
    simp_rw [L, ← ContMDiffMap.comp_apply g f]
  -- Pull `s` back to `Y` with the cutoff `χ'`, which is one near the image of `L`.
  have h₁ : pushforward (pushforward T hT) hgT s = pushforward T hT (cutoffCompCLM χ' hχc' g s) :=
    pushforward_apply_of_eventuallyEq hgT s fun _ hy ↦ cutoffCompCLM_eventuallyEq hχc' g s
      (by rwa [hfL]) (dsupport_pushforward_subset hT hy)
  -- Pull `s` back to `X` with the cutoff `χ`, which is one near `L`.
  have h₂ := pushforward_apply_eq_cutoffCompCLM hgfT' s hχc (hχ.filter_mono (nhdsSet_mono
    (inter_subset_inter_left _ (dsupport_precompCompactConvergenceCLM_compTestCLM_subset g f T))))
  rw [h₁, h₂, ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply]
  refine pushforward_apply_of_eventuallyEq hT _ fun x hx ↦ ?_
  filter_upwards [cutoffCompCLM_eventuallyEq hχc (g.comp f) s hχ hx,
    (f.contMDiff.continuous.tendsto x).eventually (cutoffCompCLM_eventuallyEq hχc' g s
      (S := f '' dsupport ⇑T) (by rwa [hfL]) ⟨x, hx, rfl⟩)] with z h h'
  -- Both sides are `s (g (f z))` near `x`.
  exact ((compTestCLM_apply g f _ z).trans h).trans h'.symm

end Functoriality

end TauCeti.BundleTest.Pullback
