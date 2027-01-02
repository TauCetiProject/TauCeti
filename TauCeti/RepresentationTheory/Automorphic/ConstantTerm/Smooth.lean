/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.Basic
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.RepresentationTheory.GFinite
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Constant terms of smooth functions of finite level

Let `G` be a real Lie group, the archimedean component of an adelic group, let `D` be a topological
group, the group of finite adelic points, and let `Γ` and `N` be subgroups of `G × D` with `Γ ∩ N`
discrete and cocompact in `N`. The constant term along `N` of a left `Γ`-invariant smooth function
of finite level is again smooth, of the same level, and the resulting linear map
`adelicSmoothFunctions.constantTerm` commutes with right translation by `G × D` and with the
differentiated action of the complexified Lie algebra, hence of its enveloping algebra. It therefore
preserves the finiteness conditions defining automorphic forms: finiteness under a compact subgroup
and finiteness under the centre of the enveloping algebra. Growth is treated for general functions
in `TauCeti.HasModerateGrowth.constantTerm`.

Smoothness is differentiation under the integral sign. The constant term is an integral over a
compact subset `C` of `N`. For fixed `t : D` the archimedean slice through which `n * (x, t)` moves
is a locally constant function of `n`, so it takes finitely many values on `C`, and on each of the
corresponding pieces the integrand depends on `n` only through its archimedean component. No
smoothness of `N` is used.

## Main results

* `TauCeti.adelicSmoothFunctions.constantTerm_mem_level`: the constant term has the level of `f`.
* `TauCeti.adelicSmoothFunctions.constantTerm`: the constant term as a complex-linear map.
* `TauCeti.adelicSmoothFunctions.constantTermIntertwiningMap`,
  `TauCeti.adelicSmoothFunctions.constantTermFiniteIntertwiningMap` and
  `TauCeti.adelicSmoothFunctions.constantTermLieModuleHom`: it intertwines the right translations by
  `G × D`, those by `D`, and the actions of the complexified Lie algebra.
* `TauCeti.adelicSmoothFunctions.representation_constantTerm`: it commutes with the enveloping
  algebra.
* `TauCeti.adelicSmoothFunctions.isGFinite_constantTerm` and
  `TauCeti.adelicSmoothFunctions.isCenterFinite_constantTerm`: it preserves finiteness under a
  subgroup and under the centre of the enveloping algebra.
* `TauCeti.adelicSmoothFunctions.constantTerm_mem_leftInvariant`: it is left invariant under `N` and
  under the elements of `Γ` normalising `N`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§4.1–4.4, pp. 194–196.
* J. Getz, *An introduction to automorphic representations*,
  [course notes](https://sites.math.duke.edu/~jgetz/aut_reps.pdf), Definitions 6.12 and 6.13.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {Γ N : Subgroup (G × D)} [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)]

omit [LocallyCompactSpace N] [SecondCountableTopology N]
  [DiscreteTopology (Γ.subgroupOf N)] [CompactSpace (N ⧸ Γ.subgroupOf N)] in
/-- The integral over left translates of a smooth function of finite level by a compact set is
smooth in the archimedean variable. -/
private theorem contMDiff_integral_mul_left [MeasurableSpace N] [BorelSpace N]
    {C : Set N} {ρ : Measure N} [IsFiniteMeasure ρ] (hC : IsCompact C) (hρC : ∀ᵐ n ∂ρ, n ∈ C)
    (f : adelicSmoothFunctions I G D) (t : D) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ ∫ n : N, f.val ((n : G × D) * (x, t)) ∂ρ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- `φ n` is the slice of `f` through which `n * (x, t)` passes; it is locally constant in `n`,
  -- so it takes finitely many values on `C`.
  let φ (n : N) : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := slice I G ((n : G × D).2 * t) f
  have hφ : IsLocallyConstant φ :=
    (isLocallyConstant_slice f).comp_continuous (f := fun n : N ↦ (n : G × D).2 * t) (by fun_prop)
  have hfin : (φ '' C).Finite := hφ.finite_image_of_isCompact hC
  let P (a : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) : Set N := C ∩ φ ⁻¹' {a}
  have hP (a) : IsCompact (P a) := hC.inter_right (hφ.isClosed_fiber a)
  have hC_eq : ⋃ a ∈ hfin.toFinset, P a = C := by
    ext n
    simp only [Finite.mem_toFinset, mem_iUnion, exists_prop, P]
    exact ⟨fun ⟨_, _, hn, _⟩ ↦ hn, fun hn ↦ ⟨φ n, mem_image_of_mem φ hn, hn, rfl⟩⟩
  -- split the integral over `C` according to the value of `φ`
  have hsum (x : G) : ∫ n : N, f.val ((n : G × D) * (x, t)) ∂ρ =
      ∑ a ∈ hfin.toFinset, ∫ n in P a, a ((n : G × D).1 * x) ∂ρ := by
    have hcont : Continuous fun n : N ↦ f.val ((n : G × D) * (x, t)) := by
      have := adelicSmoothFunctions.continuous f
      fun_prop
    calc
      _ = ∫ n in ⋃ a ∈ hfin.toFinset, P a, f.val ((n : G × D) * (x, t)) ∂ρ := by
        rw [hC_eq, Measure.restrict_eq_self_of_ae_mem hρC]
      _ = ∑ a ∈ hfin.toFinset, ∫ n in P a, f.val ((n : G × D) * (x, t)) ∂ρ :=
        integral_biUnion_finset _ (fun a _ ↦ (hP a).measurableSet)
          (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun n ha hb ↦ hab (ha.2.symm.trans hb.2))
          fun a _ ↦ hcont.continuousOn.integrableOn_compact (hP a)
      _ = _ := Finset.sum_congr rfl fun a _ ↦
        setIntegral_congr_fun (hP a).measurableSet fun n hn ↦ by
          rw [← show φ n = a from hn.2, slice_apply, Prod.mul_def]
  simp only [hsum]
  refine contMDiff_finsetSum fun a _ x₀ ↦ ?_
  exact (hP a).contMDiffAt_parametric_setIntegral_comp (J := I) (measure_ne_top ρ _)
    (Φ := fun x y ↦ a (y * x)) (q := fun n : N ↦ (n : G × D).1) (by fun_prop)
    fun n _ ↦ (a.contMDiff.comp (contMDiff_snd.mul contMDiff_fst)).contMDiffAt

/-- The constant term of a left `Γ ∩ N`-invariant smooth function of finite level is smooth of the
same level. -/
theorem constantTerm_mem_level {J : Subgroup D} {f : adelicSmoothFunctions I G D}
    (hf : f ∈ leftInvariant I (Γ ⊓ N)) (hJ : f.val ∈ level I G J) :
    Γ.constantTerm N f.val ∈ level I G J := by
  borelize ↥N
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  refine mem_level_iff.mpr ⟨fun t ↦ ?_, fun x u hu ↦ mem_rightTranslationStabilizer.mpr fun t ↦ ?_⟩
  · exact (contMDiff_integral_mul_left hC hρC f t).congr fun x ↦
      hρ (adelicSmoothFunctions.continuous f).borel_measurable
        (mem_leftInvariant_iff.mp hf) (x, t)
  · -- right translation by `(1, u)` fixes `f`, hence its constant term
    have h : (fun p : G × D ↦ f.val (p * (1, u))) = f.val := funext fun p ↦ by
      simpa [Prod.mul_def] using
        mem_rightTranslationStabilizer.mp ((mem_level_iff.mp hJ).2 p.1 hu) p.2
    simpa [h] using (congrFun (Γ.constantTerm_comp_mul_right N f.val (1, u)) (x, t)).symm

variable (I Γ N) in
/-- The **constant term** along `N` of smooth functions of finite level on `Γ \ (G × D)`, as a
complex-linear map into the smooth functions of finite level. -/
def constantTerm : leftInvariant I Γ →ₗ[ℂ] adelicSmoothFunctions I G D where
  toFun f := ⟨Γ.constantTerm N f.val.val, by
    obtain ⟨J, hJ⟩ := mem_iff.mp f.val.property
    exact level_le J (constantTerm_mem_level (mem_leftInvariant_iff.mpr fun γ hγ ↦
      mem_leftInvariant_iff.mp f.property γ hγ.1) hJ)⟩
  map_add' f f' := Subtype.ext <|
    Γ.constantTerm_add N (adelicSmoothFunctions.continuous f.val)
      (fun γ hγ ↦ mem_leftInvariant_iff.mp f.property γ hγ.1)
      (adelicSmoothFunctions.continuous f'.val)
      fun γ hγ ↦ mem_leftInvariant_iff.mp f'.property γ hγ.1
  map_smul' c f := Subtype.ext <| Γ.constantTerm_smul N c f.val.val

@[simp]
theorem coe_constantTerm (f : leftInvariant I Γ) :
    (constantTerm I Γ N f : G × D → ℂ) = Γ.constantTerm N f.val.val := by rfl

/-! ### Compatibility with the two actions -/

/-- The constant term commutes with right translation. -/
theorem rightTranslate_constantTerm (y : G × D) (f : leftInvariant I Γ) :
    rightTranslate I G D y (constantTerm I Γ N f) =
      constantTerm I Γ N
        ⟨rightTranslate I G D y f, rightTranslate_mem_leftInvariant f.property y⟩ := by
  refine Subtype.ext (funext fun p ↦ ?_)
  have h : (rightTranslate I G D y f.val).val = fun x ↦ f.val.val (x * y) :=
    funext fun x ↦ rightTranslate_apply y f.val x
  rw [rightTranslate_apply, coe_constantTerm, coe_constantTerm, h, Γ.constantTerm_comp_mul_right,
    ← Prod.mul_def]

variable (I Γ N) in
/-- The constant term as an intertwining map for right translation. -/
def constantTermIntertwiningMap :
    Representation.IntertwiningMap (leftInvariantSubrepresentation I Γ).toRepresentation
      (rightTranslate I G D) where
  toLinearMap := (constantTerm I Γ N).comp
    (Submodule.inclusion (leftInvariantSubrepresentation_toSubmodule Γ).le)
  isIntertwining' y := LinearMap.ext fun f ↦ by
    simp only [LinearMap.comp_apply]
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) (rightTranslate_constantTerm y
      (Submodule.inclusion (leftInvariantSubrepresentation_toSubmodule Γ).le f)).symm
    simp

@[simp]
theorem constantTermIntertwiningMap_apply
    (f : (leftInvariantSubrepresentation I Γ).toSubmodule) :
    constantTermIntertwiningMap I Γ N f =
      constantTerm I Γ N ⟨f, mem_leftInvariantSubrepresentation.mp f.property⟩ := by rfl

/-- The constant term commutes with right translation by `D`. -/
theorem finiteRightTranslate_constantTerm (t : D) (f : leftInvariant I Γ) :
    finiteRightTranslate I G D t (constantTerm I Γ N f) =
      constantTerm I Γ N ⟨finiteRightTranslate I G D t f,
        finiteRightTranslate_mem_leftInvariant f.property t⟩ := by
  simpa only [rightTranslate_one_mk] using rightTranslate_constantTerm (N := N) (1, t) f

variable (I Γ N) in
/-- The constant term as an intertwining map for right translation by `D`. -/
def constantTermFiniteIntertwiningMap :
    Representation.IntertwiningMap (leftInvariantFiniteSubrepresentation I Γ).toRepresentation
      (finiteRightTranslate I G D) where
  toLinearMap := (constantTerm I Γ N).comp
    (Submodule.inclusion (leftInvariantFiniteSubrepresentation_toSubmodule Γ).le)
  isIntertwining' t := LinearMap.ext fun f ↦ by
    simp only [LinearMap.comp_apply]
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) (finiteRightTranslate_constantTerm t _).symm
    simp

@[simp]
theorem constantTermFiniteIntertwiningMap_apply
    (f : (leftInvariantFiniteSubrepresentation I Γ).toSubmodule) :
    constantTermFiniteIntertwiningMap I Γ N f =
      constantTerm I Γ N ⟨f, mem_leftInvariantFiniteSubrepresentation.mp f.property⟩ := by rfl

/-- Let `p : K → G × D` be a homomorphism, for instance the inclusion of a maximal compact subgroup.
The constant term of a `K`-finite function is `K`-finite. -/
theorem isGFinite_constantTerm {K : Type*} [Monoid K] (p : K →* G × D) {f : leftInvariant I Γ}
    (hf : Representation.IsGFinite ((rightTranslate I G D).comp p) f.val) :
    Representation.IsGFinite ((rightTranslate I G D).comp p) (constantTerm I Γ N f) := by
  -- restrict the action of `K` to the left invariant functions, where the constant term lives
  let S : Subrepresentation ((rightTranslate I G D).comp p) :=
    { toSubmodule := leftInvariant I Γ
      apply_mem_toSubmodule k _ hv := rightTranslate_mem_leftInvariant hv (p k) }
  -- instance search for the additive group of `S` times out, so it is named here
  let _ : AddCommGroup S.toSubmodule := S.toSubmodule.addCommGroup
  let T : Representation.IntertwiningMap S.toRepresentation ((rightTranslate I G D).comp p) :=
    { toLinearMap := constantTerm I Γ N
      isIntertwining' k := LinearMap.ext fun v ↦ (rightTranslate_constantTerm (p k) v).symm }
  have hT (v : leftInvariant I Γ) : T v = constantTerm I Γ N v := rfl -- by definition of `T`
  simpa only [hT] using ((S.isGFinite_toRepresentation_iff f).mpr hf).map T

/-- The constant term along `N` is left invariant under `N` and under the elements of `Γ`
normalising `N`. -/
theorem constantTerm_mem_leftInvariant (f : leftInvariant I Γ) :
    constantTerm I Γ N f ∈ leftInvariant I (N ⊔ Γ ⊓ Subgroup.normalizer (N : Set (G × D))) :=
  mem_leftInvariant_iff.mpr fun γ hγ ↦ by
    simpa only [coe_constantTerm] using Γ.constantTerm_mul_left_of_mem_sup N
      (inf_le_inf_right _ Subgroup.le_normalizer) hγ
      (adelicSmoothFunctions.continuous f.val).borel_measurable
      (fun δ hδ ↦ mem_leftInvariant_iff.mp f.property δ hδ.1)
      fun δ hδ ↦ mem_leftInvariant_iff.mp f.property δ hδ.1

section Derived

variable [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The constant term commutes with differentiation in a real direction, by differentiation under
the integral sign along `s ↦ x exp(s X)`. -/
private theorem constantTerm_derivedAction_one_tmul (X : GroupLieAlgebra I G)
    (f : leftInvariant I Γ) :
    derivedAction I G D (1 ⊗ₜ[ℝ] X) (constantTerm I Γ N f) =
      constantTerm I Γ N ⟨derivedAction I G D (1 ⊗ₜ[ℝ] X) f,
        derivedAction_mem_leftInvariant f.property _⟩ := by
  borelize ↥N
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨C, ρ, hC, _, hρC, hρ⟩ := Γ.exists_isProbabilityMeasure_constantTerm_eq_integral N
  set f' := derivedAction I G D (1 ⊗ₜ[ℝ] X) f.val
  have hcf := adelicSmoothFunctions.continuous f.val
  have hcf' := adelicSmoothFunctions.continuous f'
  have hinv := mem_leftInvariant_iff.mp f.property
  have hinv' := mem_leftInvariant_iff.mp (derivedAction_mem_leftInvariant f.property (1 ⊗ₜ[ℝ] X))
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  -- the curve through `n * (x, t)` in the direction `X`
  let c (s : ℝ) (n : N) : G × D :=
    ((n : G × D).1 * x * mulInvariantExp (I := I) (G := G) (s • X), (n : G × D).2 * t)
  have hc (s : ℝ) (n : N) :
      (n : G × D) * (x * mulInvariantExp (I := I) (G := G) (s • X), t) = c s n := by
    simp [c, Prod.mul_def, mul_assoc]
  have hcc : Continuous fun p : ℝ × N ↦ c p.1 p.2 := by
    have hexp := GroupLieAlgebra.continuous_mulInvariantExp_smul X
    have hN : Continuous fun p : ℝ × N ↦ (p.2 : G × D) := by fun_prop
    exact ((hN.fst.mul continuous_const).mul (hexp.comp continuous_fst)).prodMk
      (hN.snd.mul continuous_const)
  -- the derivative of the integrand is bounded for `s ∈ [-1, 1]` and `n ∈ C`
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hC).exists_bound_of_continuousOn
    (hcf'.comp hcc).continuousOn
  have hint : HasDerivAt (fun s ↦ ∫ n, f.val.val (c s n) ∂ρ) (∫ n, f'.val (c 0 n) ∂ρ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
      (F' := fun s n ↦ f'.val (c s n)) (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by simp) (by simp))
      (.of_forall fun s ↦ ?_) ?_ ?_ ?_ (integrable_const B) ?_).2
    · exact (hcf.comp (hcc.comp (.prodMk_right s))).aestronglyMeasurable
    · rw [← Measure.restrict_eq_self_of_ae_mem hρC]
      exact (hcf.comp (hcc.comp (.prodMk_right 0))).continuousOn.integrableOn_compact hC
    · exact (hcf'.comp (hcc.comp (.prodMk_right 0))).aestronglyMeasurable
    · filter_upwards [hρC] with n hn s hs using hB (s, n) ⟨hs, hn⟩
    · exact .of_forall fun n s _ ↦ hasDerivAt_apply_mul_mulInvariantExp_smul X f.val _ _ s
  have h := hasDerivAt_apply_mul_mulInvariantExp_smul_zero X (constantTerm I Γ N f) x t
  have hCT (p : G × D) : Γ.constantTerm N f.val.val p = ∫ n, f.val.val (n * p) ∂ρ :=
    hρ hcf.borel_measurable (fun γ hγ ↦ hinv γ hγ.1) p
  simp only [coe_constantTerm, hCT, hc] at h
  rw [h.unique hint, coe_constantTerm]
  refine Eq.trans ?_ (hρ hcf'.borel_measurable (fun γ hγ ↦ hinv' γ hγ.1) (x, t)).symm
  simp [c, Prod.mul_def]

/-- The constant term commutes with the differentiated right action of the complexified Lie
algebra. -/
theorem derivedAction_constantTerm (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : leftInvariant I Γ) :
    derivedAction I G D X (constantTerm I Γ N f) =
      constantTerm I Γ N
        ⟨derivedAction I G D X f, derivedAction_mem_leftInvariant f.property X⟩ := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    have h : (⟨derivedAction I G D (z ⊗ₜ[ℝ] X) f, derivedAction_mem_leftInvariant f.property _⟩ :
        leftInvariant I Γ) = z • ⟨derivedAction I G D (1 ⊗ₜ[ℝ] X) f,
          derivedAction_mem_leftInvariant f.property _⟩ := Subtype.ext <| by
      simp [TensorProduct.tmul_eq_smul_one_tmul z X]
    rw [h, map_smul, ← constantTerm_derivedAction_one_tmul, TensorProduct.tmul_eq_smul_one_tmul,
      map_smul, LinearMap.smul_apply]
  | add X Y hX hY =>
    have h : (⟨derivedAction I G D (X + Y) f, derivedAction_mem_leftInvariant f.property _⟩ :
        leftInvariant I Γ) =
          ⟨derivedAction I G D X f, derivedAction_mem_leftInvariant f.property _⟩ +
          ⟨derivedAction I G D Y f, derivedAction_mem_leftInvariant f.property _⟩ :=
      Subtype.ext (by simp)
    rw [h, map_add (constantTerm I Γ N), map_add, LinearMap.add_apply, hX, hY]

variable (I Γ N) in
/-- The constant term as a homomorphism of modules for the complexified Lie algebra. -/
def constantTermLieModuleHom :
    leftInvariantLieSubmodule I Γ →ₗ⁅ℂ, ℂ ⊗[ℝ] GroupLieAlgebra I G⁆
      adelicSmoothFunctions I G D where
  toLinearMap := (constantTerm I Γ N).comp
    (Submodule.inclusion (leftInvariantLieSubmodule_toSubmodule Γ).le)
  map_lie' {X f} := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.comp_apply,
      lie_eq_derivedAction]
    exact Eq.trans (congrArg _ (Subtype.ext ((LieSubmodule.coe_bracket _ X f).trans
        (lie_eq_derivedAction X f.val))))
      (derivedAction_constantTerm X
        (Submodule.inclusion (leftInvariantLieSubmodule_toSubmodule Γ).le f)).symm

@[simp]
theorem constantTermLieModuleHom_apply (f : leftInvariantLieSubmodule I Γ) :
    constantTermLieModuleHom I Γ N f =
      constantTerm I Γ N ⟨f, mem_leftInvariantLieSubmodule.mp f.property⟩ := by rfl

open TauCeti.UniversalEnvelopingAlgebra

/-- The constant term commutes with the action of the enveloping algebra. -/
theorem representation_constantTerm
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) (f : leftInvariant I Γ) :
    representation ℂ _ (adelicSmoothFunctions I G D) u (constantTerm I Γ N f) =
      constantTerm I Γ N ⟨representation ℂ _ (adelicSmoothFunctions I G D) u f,
        representation_mem_leftInvariant f.property u⟩ := by
  let f₀ : leftInvariantLieSubmodule I Γ := ⟨f, mem_leftInvariantLieSubmodule.mpr f.property⟩
  have h := map_representation ℂ _ _ _ (constantTermLieModuleHom I Γ N) u f₀
  have h' := map_representation ℂ _ _ _ (leftInvariantLieSubmodule I Γ).incl u f₀
  rw [constantTermLieModuleHom_apply, constantTermLieModuleHom_apply] at h
  rw [LieSubmodule.incl_apply, LieSubmodule.incl_apply] at h'
  rw [← h]
  exact congrArg _ (Subtype.ext h')

/-- The constant term of a function finite under the centre of the enveloping algebra is finite
under the centre. -/
theorem isCenterFinite_constantTerm {f : leftInvariant I Γ}
    (hf : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f.val) :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (constantTerm I Γ N f) := by
  let f₀ : leftInvariantLieSubmodule I Γ := ⟨f, mem_leftInvariantLieSubmodule.mpr f.property⟩
  have hf₀ : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f₀ :=
    IsCenterFinite.of_injective (f := (leftInvariantLieSubmodule I Γ).incl)
      (by rwa [LieSubmodule.incl_apply]) (leftInvariantLieSubmodule I Γ).injective_incl
  simpa only [constantTermLieModuleHom_apply] using hf₀.map (constantTermLieModuleHom I Γ N)

end Derived

end TauCeti.adelicSmoothFunctions
