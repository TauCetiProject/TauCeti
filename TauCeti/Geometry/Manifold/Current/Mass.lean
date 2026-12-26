/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.TestForm
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Topology.VectorBundle.Riemannian.ContinuousAlternatingMap

/-!
# Mass of currents on a Riemannian manifold

The local mass of a current on a set is the supremum of its absolute evaluations on smooth test
forms supported there with pointwise comass at most one. The pointwise norm is the operator norm
of the alternating form on the Riemannian tangent fibre, read through `TestForm.formEquiv`.
Federer's comass agrees with this norm by
`ContinuousAlternatingMap.opNorm_le_iff_le_mul_norm_ιMulti`. The supremum can be infinite. The
`k`-vectors at a point, the continuous linear functionals on the alternating `k`-forms there, carry
the norm dual to the comass.

As in the Euclidean theory of `Distribution.localMass`, scaling test forms gives an order-zero
bound with the local mass as optimal constant. For a continuous metric every test has bounded
comass, so local mass detects vanishing on a set. Local finiteness means that the order-zero bounds
are finite on compact sets.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7.
-/

public noncomputable section

open Bundle Filter Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {k : ℕ}

/-- The norm of a `k`-vector at `x`, a continuous linear functional on the alternating `k`-forms of
`T_x M`: it is dual to the comass. -/
instance instNormedAddCommGroupDualForm (x : M) :
    NormedAddCommGroup (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  -- Instance search does not unify the topologies here, so the domain is given explicitly.
  ContinuousLinearMap.toNormedAddCommGroup (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)

/-- The `k`-vectors at a point form a normed space. -/
instance instNormedSpaceDualForm (x : M) :
    NormedSpace ℝ (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (F := ℝ)
    (σ₁₂ := RingHom.id ℝ)

/-- The norm of a real multiple of a `k`-vector is the product of the norms. -/
instance instNormSMulClassDualForm (x : M) :
    NormSMulClass ℝ (StrongDual ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) :=
  NormedSpace.toNormSMulClass

namespace TestForm

/-- The comass of a test form vanishes where the test vanishes. -/
theorem norm_formEquiv_eq_zero {s : TestForm I M k} {x : M} (hx : s x = 0) :
    ‖formEquiv s x‖ = 0 :=
  (congrArg norm (formEquiv_apply_eq_zero_iff.2 hx)).trans
    (norm_zero (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The form of a test form vanishes off the support of the test. -/
theorem formEquiv_eq_zero_of_notMem_tsupport {s : TestForm I M k} {x : M}
    (hx : x ∉ closure {x | s x ≠ 0}) : formEquiv s x = 0 :=
  formEquiv_apply_eq_zero_iff.2 (Bundle.apply_eq_zero_of_notMem_closure hx)

/-- The comass of a test form has compact support. -/
theorem hasCompactSupport_norm_formEquiv [R1Space M] (s : TestForm I M k) :
    HasCompactSupport fun x ↦ ‖formEquiv s x‖ :=
  .intro s.isCompact_tsupport fun _ hx ↦
    norm_formEquiv_eq_zero (Bundle.apply_eq_zero_of_notMem_closure hx)

/-- The comass of a test form is a continuous function when the Riemannian metric is
continuous. -/
theorem continuous_norm_formEquiv [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (s : TestForm I M k) : Continuous fun x ↦ ‖formEquiv s x‖ :=
  (formEquiv s).contMDiff.continuous.norm_continuousAlternatingMap

/-- The comass of a test form is uniformly bounded when the Riemannian metric is continuous. -/
theorem exists_bound_norm_formEquiv [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (s : TestForm I M k) : ∃ C : ℝ≥0, ∀ x, ‖formEquiv s x‖ ≤ C := by
  have hα : IsSmoothForm I 0 (fun x ↦ formEquiv s x) :=
    (isSmoothForm_def 0 _).2 ((formEquiv s).contMDiff.of_le bot_le)
  obtain ⟨C, hC⟩ := hα.exists_bound_norm_of_isCompact (formEquiv s).isCompact_tsupport
  refine ⟨C, fun x ↦ ?_⟩
  by_cases hx : formEquiv s x = 0
  · rw [norm_formEquiv_eq_zero (formEquiv_apply_eq_zero_iff.1 hx)]
    exact C.coe_nonneg
  · exact hC x (subset_closure hx)

/-- A test form of pointwise comass at most `c` is `c` times a test of comass at most one whose
support lies in its own. -/
theorem exists_eq_smul_of_forall_norm_formEquiv_le {s : TestForm I M k} {c : ℝ≥0}
    (hc : ∀ x, ‖formEquiv s x‖ ≤ c) : ∃ s' : TestForm I M k, (∀ x, ‖formEquiv s' x‖ ≤ 1) ∧
      closure {x | s' x ≠ 0} ⊆ closure {x | s x ≠ 0} ∧ s = (c : ℝ) • s' := by
  obtain rfl | hc₀ := eq_zero_or_pos c
  · have hz : s = 0 := by
      apply formEquiv.injective
      rw [formEquiv.map_zero]
      refine BundleTest.ext fun x ↦ ?_
      rw [BundleTest.zero_apply]
      exact (norm_le_zero_iff (a := formEquiv s x)).mp (hc x)
    subst hz
    refine ⟨0, fun x ↦ ?_, subset_rfl, (smul_zero _).symm⟩
    rw [formEquiv.map_zero, BundleTest.zero_apply]
    exact (norm_zero (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)).le.trans zero_le_one
  have hc' : 0 < (c : ℝ) := hc₀
  refine ⟨(c : ℝ)⁻¹ • s, fun x ↦ ?_, BundleTest.tsupport_smul_subset _ s,
    (smul_inv_smul₀ hc'.ne' s).symm⟩
  rw [formEquiv.map_smul, BundleTest.smul_apply,
    norm_smul_of_nonneg (inv_nonneg.2 hc'.le) (formEquiv s x), inv_mul_le_one₀ hc']
  exact hc x

/-- A linear functional on test forms bounded by `C` on the tests of comass at most one is
bounded by `C c` on the tests of comass at most `c`. -/
theorem abs_apply_le_mul_of_forall_norm_formEquiv_le {t : TestForm I M k →ₗ[ℝ] ℝ} {C : ℝ}
    (ht : ∀ s : TestForm I M k, (∀ x, ‖formEquiv s x‖ ≤ 1) → |t s| ≤ C) {s : TestForm I M k}
    {c : ℝ≥0} (hc : ∀ x, ‖formEquiv s x‖ ≤ c) : |t s| ≤ C * c := by
  obtain ⟨s', h₁, -, rfl⟩ := exists_eq_smul_of_forall_norm_formEquiv_le hc
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg c.coe_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right (ht s' h₁) c.coe_nonneg

/-- The comass of the test zero-form of a function `χ` at `x` is `|χ x|`. -/
@[simp]
theorem norm_formEquiv_ofFunction (χ : C^∞⟮I, M; ℝ⟯) (hχ : HasCompactSupport χ) (x : M) :
    ‖formEquiv (ofFunction χ hχ) x‖ = |χ x| := by
  rw [coe_formEquiv_ofFunction, RoughForm.ofFunction_apply_eq_constOfIsEmpty,
    ContinuousAlternatingMap.norm_constOfIsEmpty, Real.norm_eq_abs]

end TestForm

namespace Current

/-- The extended local mass on `U`, testing against forms of comass at most one whose closed
support lies in `U`. -/
def localMass (T : Current I M k) (U : Set M) : ℝ≥0∞ :=
  ⨆ (s : TestForm I M k) (_ : closure {x | s x ≠ 0} ⊆ U)
    (_ : ∀ x, ‖TestForm.formEquiv s x‖ ≤ 1), ‖T s‖ₑ

/-- The extended mass of a current, with tests allowed throughout the manifold. -/
def mass (T : Current I M k) : ℝ≥0∞ := localMass T univ

/-- Local mass is the supremum of evaluations in absolute value over unit-comass tests
whose closed support lies in the given set. -/
theorem localMass_def (T : Current I M k) (U : Set M) :
    localMass T U = ⨆ (s : TestForm I M k) (_ : closure {x | s x ≠ 0} ⊆ U)
      (_ : ∀ x, ‖TestForm.formEquiv s x‖ ≤ 1), ‖T s‖ₑ := (rfl)

/-- Total mass is the supremum of evaluations in absolute value over all unit-comass tests. -/
theorem mass_def (T : Current I M k) :
    mass T = ⨆ (s : TestForm I M k) (_ : ∀ x, ‖TestForm.formEquiv s x‖ ≤ 1), ‖T s‖ₑ := by
  simp only [mass, localMass_def, subset_univ, iSup_true]

variable {T S : Current I M k} {U V : Set M} {b : ℝ≥0∞}

/-- A local mass bound is exactly a bound on evaluations of the unit-comass tests in the set. -/
theorem localMass_le_iff : localMass T U ≤ b ↔ ∀ s : TestForm I M k,
    closure {x | s x ≠ 0} ⊆ U → (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → ‖T s‖ₑ ≤ b := by
  simp only [localMass_def, iSup_le_iff]

/-- A unit-comass test supported in the set gives a lower bound for local mass. -/
theorem eNorm_apply_le_localMass {s : TestForm I M k} (hs : closure {x | s x ≠ 0} ⊆ U)
    (h₁ : ∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) : ‖T s‖ₑ ≤ localMass T U :=
  localMass_le_iff.1 le_rfl s hs h₁

/-- Local mass on the whole manifold is the total mass. -/
@[simp]
theorem localMass_univ (T : Current I M k) : localMass T univ = mass T := (rfl)

/-- A mass bound is exactly a bound on evaluations of all unit-comass tests. -/
theorem mass_le_iff : mass T ≤ b ↔ ∀ s : TestForm I M k,
    (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → ‖T s‖ₑ ≤ b := by
  simp only [mass_def, iSup_le_iff]

/-- A current has mass at most `C` exactly when it is bounded by `C` on the tests of pointwise
comass at most one. -/
theorem mass_le_coe_iff {C : ℝ≥0} :
    mass T ≤ C ↔ ∀ s : TestForm I M k, (∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) → |T s| ≤ C := by
  refine mass_le_iff.trans <| forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
    ENNReal.coe_toReal]

/-- Evaluating a unit-comass test bounds the total mass from below. -/
theorem eNorm_apply_le_mass {s : TestForm I M k}
    (h₁ : ∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) : ‖T s‖ₑ ≤ mass T :=
  mass_le_iff.1 le_rfl s h₁

/-- Enlarging the set of allowed supports increases the local mass. -/
@[gcongr]
theorem localMass_mono (h : U ⊆ V) : localMass T U ≤ localMass T V :=
  localMass_le_iff.2 fun _ hs ↦ eNorm_apply_le_localMass (hs.trans h)

/-- The total mass bounds the local mass on every set. -/
theorem localMass_le_mass : localMass T U ≤ mass T :=
  localMass_mono (subset_univ U)

/-- Local mass can be recovered from masses on compact subsets, since each test has compact
support. -/
theorem localMass_eq_iSup_isCompact (T : Current I M k) (U : Set M) :
    localMass T U = ⨆ (K : Set M) (_ : IsCompact K) (_ : K ⊆ U), localMass T K := by
  refine le_antisymm (localMass_le_iff.2 fun s hs h₁ ↦ ?_)
    (iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦ localMass_mono hK)
  exact le_iSup_of_le _ <| le_iSup_of_le s.isCompact_tsupport <| le_iSup_of_le hs <|
    eNorm_apply_le_localMass Subset.rfl h₁

/-- The empty set supports only the zero test. -/
@[simp]
theorem localMass_empty (T : Current I M k) : localMass T ∅ = 0 := by
  refine le_antisymm (localMass_le_iff.2 fun s hs _ ↦ ?_) bot_le
  have hz : s = 0 := BundleTest.ext fun x ↦ by
    rw [BundleTest.zero_apply]
    exact Bundle.apply_eq_zero_of_notMem_closure fun hx ↦ hs hx
  rw [hz, map_zero, eNorm_zero]

/-- The zero current has zero local mass on every set. -/
@[simp]
theorem localMass_zero (U : Set M) : localMass (0 : Current I M k) U = 0 :=
  le_antisymm (localMass_le_iff.2 fun s _ _ ↦ by rw [zero_apply, eNorm_zero]) bot_le

/-- Local mass is subadditive on pairs of open sets in a Hausdorff manifold. -/
theorem localMass_union_le [T2Space M] (hU : IsOpen U) (hV : IsOpen V) :
    localMass T (U ∪ V) ≤ localMass T U + localMass T V := by
  refine localMass_le_iff.2 fun s hs h₁ ↦ ?_
  let K := closure {x | s x ≠ 0}
  have hK : IsCompact (K \ V) := s.isCompact_tsupport.diff hV
  have hKU : K \ V ⊆ U := fun x hx ↦ (hs hx.1).resolve_right hx.2
  obtain ⟨ρ, hρ, hone, -, hsupp, hρ₁⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset I hU hKU
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨ρ, hρ⟩
  -- Multiply on the form side so that the comass bounds use pointwise scalar multiplication.
  let α := TestForm.formEquiv s
  let piece (f : C^∞⟮I, M; ℝ⟯) := TestForm.formEquiv.symm (BundleTest.smulLeftCLM f α)
  have hform (f : C^∞⟮I, M; ℝ⟯) :
      TestForm.formEquiv (piece f) = BundleTest.smulLeftCLM f α :=
    TestForm.formEquiv.apply_symm_apply _
  have hαK : closure {x | α x ≠ 0} = K := TestForm.closure_support_formEquiv s
  have hsupport (f : C^∞⟮I, M; ℝ⟯) : closure {x | piece f x ≠ 0} ⊆ tsupport f ∩ K := by
    rw [← TestForm.closure_support_formEquiv (piece f), hform, ← hαK]
    exact BundleTest.tsupport_smulLeftCLM_subset f α
  have hcompl_apply (x : M) : (1 - χ) x = 1 - χ x := by
    rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_one, Pi.one_apply]
  have hpieceV : closure {x | piece (1 - χ) x ≠ 0} ⊆ V := by
    intro x hx
    by_contra hxV
    have hnear := eventually_nhdsSet_iff_forall.1 hone x ⟨(hsupport _ hx).2, hxV⟩
    have hzero : ⇑(1 - χ) =ᶠ[𝓝 x] 0 := hnear.mono fun y hy ↦
      (hcompl_apply y).trans (by simp only [χ, ContMDiffMap.coeFn_mk, hy, sub_self, Pi.zero_apply])
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) (hsupport _ hx).1
  have hbound (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : M) :
      ‖TestForm.formEquiv (piece f) x‖ ≤ 1 := by
    rw [hform, BundleTest.smulLeftCLM_apply, norm_smul_of_nonneg (hf x).1 (α x)]
    exact (mul_le_of_le_one_left (norm_nonneg (α x)) (hf x).2).trans (h₁ x)
  have hχ (x : M) : χ x ∈ Icc (0 : ℝ) 1 := by
    simpa only [χ, ContMDiffMap.coeFn_mk] using hρ₁ x
  have hcompl (x : M) : (1 - χ) x ∈ Icc (0 : ℝ) 1 := by
    rw [hcompl_apply]
    exact ⟨sub_nonneg.mpr (hχ x).2, sub_le_self 1 (hχ x).1⟩
  have hsum : piece χ + piece (1 - χ) = s := by
    apply TestForm.formEquiv.injective
    rw [TestForm.formEquiv.map_add, hform, hform, ← add_apply,
      ← BundleTest.smulLeftCLM_add, add_sub_cancel, BundleTest.smulLeftCLM_one,
      ContinuousLinearMap.id_apply]
  rw [← hsum, map_add]
  exact (eNorm_add_le _ _).trans (add_le_add
    (eNorm_apply_le_localMass ((hsupport χ).trans (inter_subset_left.trans hsupp)) (hbound χ hχ))
    (eNorm_apply_le_localMass hpieceV (hbound _ hcompl)))

private theorem exists_unitTest_apply_eq_abs (T : Current I M k) (s : TestForm I M k)
    (hs : closure {x | s x ≠ 0} ⊆ U) (hs₁ : ∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) :
    ∃ t : TestForm I M k,
      closure {x | t x ≠ 0} ⊆ U ∧ (∀ x, ‖TestForm.formEquiv t x‖ ≤ 1) ∧ T t = |T s| := by
  rcases le_or_gt 0 (T s) with h | h
  · exact ⟨s, hs, hs₁, (abs_of_nonneg h).symm⟩
  refine ⟨-s, ?_, fun x ↦ ?_, ?_⟩
  · simpa only [BundleTest.neg_apply, neg_ne_zero] using hs
  · rw [TestForm.formEquiv.map_neg, BundleTest.neg_apply, norm_neg (TestForm.formEquiv s x)]
    exact hs₁ x
  · rw [map_neg, abs_of_neg h]

private theorem eNorm_apply_add_le_localMass_union_of_disjoint (h : Disjoint U V)
    {s t : TestForm I M k} (hs : closure {x | s x ≠ 0} ⊆ U) (ht : closure {x | t x ≠ 0} ⊆ V)
    (hs₁ : ∀ x, ‖TestForm.formEquiv s x‖ ≤ 1) (ht₁ : ∀ x, ‖TestForm.formEquiv t x‖ ≤ 1) :
    ‖T s‖ₑ + ‖T t‖ₑ ≤ localMass T (U ∪ V) := by
  -- As in `Distribution.localMass_add_localMass_le`, choose signs to avoid cancellation.
  obtain ⟨s', hs', hs'₁, hTs'⟩ := exists_unitTest_apply_eq_abs T s hs hs₁
  obtain ⟨t', ht', ht'₁, hTt'⟩ := exists_unitTest_apply_eq_abs T t ht ht₁
  have hsupport : closure {x | (s' + t') x ≠ 0} ⊆ U ∪ V :=
    (BundleTest.tsupport_add_subset s' t').trans (union_subset_union hs' ht')
  have hnorm (x : M) : ‖TestForm.formEquiv (s' + t') x‖ ≤ 1 := by
    rw [TestForm.formEquiv.map_add, BundleTest.add_apply]
    by_cases hx : x ∈ U
    · have hz : t' x = 0 := by
        by_contra hn
        exact disjoint_left.1 h hx (ht' (subset_closure hn))
      rw [(TestForm.formEquiv_apply_eq_zero_iff (s := t') (x := x)).2 hz, add_zero]
      exact hs'₁ x
    · have hz : s' x = 0 := by
        by_contra hn
        exact hx (hs' (subset_closure hn))
      rw [(TestForm.formEquiv_apply_eq_zero_iff (s := s') (x := x)).2 hz, zero_add]
      exact ht'₁ x
  calc
    ‖T s‖ₑ + ‖T t‖ₑ = ‖T (s' + t')‖ₑ := by
      rw [map_add T s' t', hTs', hTt',
        Real.eNorm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), Real.eNorm_eq_ofReal_abs (T s),
        Real.eNorm_eq_ofReal_abs (T t)]
    _ ≤ localMass T (U ∪ V) := eNorm_apply_le_localMass (T := T) (s := s' + t') hsupport hnorm

/-- On disjoint sets, the sum of the local masses is bounded by the local mass on their union. -/
theorem localMass_add_localMass_le (h : Disjoint U V) :
    localMass T U + localMass T V ≤ localMass T (U ∪ V) := by
  simp only [localMass_def T U, localMass_def T V, iSup_and']
  have hzero (W : Set M) : ∃ s : TestForm I M k,
      closure {x | s x ≠ 0} ⊆ W ∧ ∀ x, ‖TestForm.formEquiv s x‖ ≤ 1 := by
    refine ⟨0, ?_, fun x ↦ ?_⟩
    · simp only [BundleTest.zero_apply, ne_self_iff_false, ofPred_false, closure_empty,
        empty_subset]
    · rw [TestForm.formEquiv.map_zero, BundleTest.zero_apply,
        norm_zero (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)]
      exact zero_le_one
  exact ENNReal.biSup_add_biSup_le' (hzero U) (hzero V) fun s hs t ht ↦
    eNorm_apply_add_le_localMass_union_of_disjoint (T := T) (s := s) (t := t)
      h hs.1 ht.1 hs.2 ht.2

/-- Local mass is additive on disjoint open sets in a Hausdorff manifold. -/
theorem localMass_union_of_disjoint [T2Space M] (hU : IsOpen U) (hV : IsOpen V)
    (h : Disjoint U V) : localMass T (U ∪ V) = localMass T U + localMass T V :=
  le_antisymm (localMass_union_le hU hV) (localMass_add_localMass_le h)

/-- The zero current has zero mass. -/
@[simp]
theorem mass_zero : mass (0 : Current I M k) = 0 := localMass_zero univ

/-- A `k`-current has mass zero when `k` exceeds the dimension. -/
theorem mass_eq_zero_of_finrank_lt (h : Module.finrank ℝ E < k) (T : Current I M k) :
    mass T = 0 := by
  rw [eq_zero_of_finrank_lt h T, mass_zero]

/-- Local mass is subadditive, including for currents of infinite mass. -/
theorem localMass_add_le : localMass (T + S) U ≤ localMass T U + localMass S U :=
  localMass_le_iff.2 fun s hs h₁ ↦ (eNorm_add_le (T s) (S s)).trans <| add_le_add
    (eNorm_apply_le_localMass hs h₁) (eNorm_apply_le_localMass hs h₁)

/-- The mass of a sum is bounded by the sum of the masses. -/
theorem mass_add_le : mass (T + S) ≤ mass T + mass S := localMass_add_le

/-- The local mass of a finite sum of currents is at most the sum of the local masses. -/
theorem localMass_sum_le {ι : Type*} (s : Finset ι) (T : ι → Current I M k) :
    localMass (∑ i ∈ s, T i) U ≤ ∑ i ∈ s, localMass (T i) U :=
  Finset.le_sum_of_subadditive (localMass · U) (localMass_zero U).le
    (fun _ _ ↦ localMass_add_le) s T

/-- The mass of a finite sum of currents is at most the sum of the masses. -/
theorem mass_sum_le {ι : Type*} (s : Finset ι) (T : ι → Current I M k) :
    mass (∑ i ∈ s, T i) ≤ ∑ i ∈ s, mass (T i) :=
  localMass_sum_le s T

/-- The sum of two currents of finite mass has finite mass. -/
theorem mass_add_ne_top (hT : mass T ≠ ⊤) (hS : mass S ≠ ⊤) : mass (T + S) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hT, hS⟩) mass_add_le

/-- Local mass is homogeneous under arbitrary real scalars. -/
@[simp]
theorem localMass_smul (a : ℝ) : localMass (a • T) U = ‖a‖ₑ * localMass T U := by
  simp only [localMass, smul_apply, eNorm_smul, ENNReal.mul_iSup]

/-- Mass is homogeneous under real scalar multiplication. -/
@[simp]
theorem mass_smul (a : ℝ) : mass (a • T) = ‖a‖ₑ * mass T := localMass_smul a

/-- A real multiple of a current of finite mass has finite mass. -/
theorem mass_smul_ne_top (hT : mass T ≠ ⊤) (a : ℝ) : mass (a • T) ≠ ⊤ := by
  rw [mass_smul]
  exact ENNReal.mul_ne_top eNorm_ne_top hT

/-- An integer multiplicity scales local mass by its absolute value. -/
@[simp]
theorem localMass_zsmul (m : ℤ) : localMass (m • T) U = m.natAbs * localMass T U := by
  rw [← Int.cast_smul_eq_zsmul ℝ, localMass_smul, Real.eNorm_eq_ofReal_abs, ← Int.cast_abs,
    ← Nat.cast_natAbs, ENNReal.ofReal_natCast]

/-- An integer multiplicity scales the total mass by its absolute value. -/
@[simp]
theorem mass_zsmul (m : ℤ) : mass (m • T) = m.natAbs * mass T := localMass_zsmul m

/-- Changing the sign of a current preserves its local mass. -/
@[simp]
theorem localMass_neg : localMass (-T) U = localMass T U := by
  simpa using localMass_smul (T := T) (U := U) (-1)

/-- Changing the sign of a current preserves its total mass. -/
@[simp]
theorem mass_neg : mass (-T) = mass T := localMass_neg

/-- The local mass of a difference is bounded by the sum of the local masses. -/
theorem localMass_sub_le : localMass (T - S) U ≤ localMass T U + localMass S U := by
  simpa only [sub_eq_add_neg, localMass_neg] using localMass_add_le (T := T) (S := -S) (U := U)

/-- The mass of a difference is bounded by the sum of the masses. -/
theorem mass_sub_le : mass (T - S) ≤ mass T + mass S := by
  simpa only [localMass_univ] using localMass_sub_le (T := T) (S := S) (U := univ)

/-- If a test supported in `U` has pointwise comass at most `c`, its evaluation is bounded by
`c` times the local mass, including when the local mass is infinite. -/
theorem eNorm_apply_le_localMass_mul {s : TestForm I M k} (hs : closure {x | s x ≠ 0} ⊆ U)
    {c : ℝ≥0} (hc : ∀ x, ‖TestForm.formEquiv s x‖ ≤ c) : ‖T s‖ₑ ≤ localMass T U * c := by
  obtain ⟨s', h₁, hs', rfl⟩ := TestForm.exists_eq_smul_of_forall_norm_formEquiv_le hc
  calc
    ‖T ((c : ℝ) • s')‖ₑ = ‖T s'‖ₑ * c := by
      rw [map_smul, eNorm_smul, mul_comm]
      simp
    _ ≤ localMass T U * c := by
      gcongr
      exact eNorm_apply_le_localMass (hs'.trans hs) h₁

/-- **Order-zero operators and local mass.** If `S s = T (L s)` for a map `L` of test forms that
does not enlarge supports and satisfies `‖L s‖ ≤ g ‖s‖` pointwise with `g ≤ c` on `U`, then the
local mass of `S` on `U` is at most `c` times that of `T`. -/
theorem localMass_le_mul_of_apply_eq {j : ℕ} {S : Current I M j}
    {L : TestForm I M j → TestForm I M k} (hS : ∀ s, S s = T (L s))
    (hLs : ∀ s, closure {x | L s x ≠ 0} ⊆ closure {x | s x ≠ 0}) {g : M → ℝ}
    (hL : ∀ s x, ‖TestForm.formEquiv (L s) x‖ ≤ g x * ‖TestForm.formEquiv s x‖) {c : ℝ≥0}
    (hgc : ∀ x ∈ U, g x ≤ c) : localMass S U ≤ localMass T U * c := by
  refine localMass_le_iff.2 fun s hs h₁ ↦ ?_
  rw [hS]
  refine eNorm_apply_le_localMass_mul ((hLs s).trans hs) fun x ↦ (hL s x).trans ?_
  by_cases hx : x ∈ U
  · simpa using mul_le_mul (hgc x hx) (h₁ x) (by positivity) c.coe_nonneg
  · rw [TestForm.norm_formEquiv_eq_zero (not_not.1 fun h ↦ hx (hs (subset_closure h))), mul_zero]
    exact c.coe_nonneg

/-- A uniform comass bound times the total mass bounds the evaluation of a test form. -/
theorem eNorm_apply_le_mass_mul {s : TestForm I M k} {c : ℝ≥0}
    (hc : ∀ x, ‖TestForm.formEquiv s x‖ ≤ c) : ‖T s‖ₑ ≤ mass T * c := by
  simpa only [localMass_univ] using eNorm_apply_le_localMass_mul (T := T) (subset_univ _) hc

/-- A current has locally finite mass if each compact set admits a uniform order-zero estimate
on tests supported in it. The bound `r` applies to the Riemannian comass in every fibre. -/
def HasLocallyFiniteMass (T : Current I M k) : Prop :=
  ∀ K : Set M, IsCompact K → ∃ C : ℝ≥0, ∀ s : TestForm I M k, closure {x | s x ≠ 0} ⊆ K →
    ∀ r : ℝ≥0, (∀ x, ‖TestForm.formEquiv s x‖ ≤ r) → ‖T s‖₊ ≤ C * r

/-- Unfold local finite mass into its compact-set order-zero estimates. -/
theorem hasLocallyFiniteMass_def : HasLocallyFiniteMass T ↔
    ∀ K : Set M, IsCompact K → ∃ C : ℝ≥0, ∀ s : TestForm I M k, closure {x | s x ≠ 0} ⊆ K →
      ∀ r : ℝ≥0, (∀ x, ‖TestForm.formEquiv s x‖ ≤ r) → ‖T s‖₊ ≤ C * r := Iff.rfl

/-- The compact-set order-zero estimates are equivalent to finiteness of the variational local
mass on every compact set. -/
theorem hasLocallyFiniteMass_iff_localMass_ne_top :
    HasLocallyFiniteMass T ↔ ∀ K : Set M, IsCompact K → localMass T K ≠ ⊤ := by
  constructor
  · intro h K hK
    obtain ⟨C, hC⟩ := h K hK
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := C)) <| localMass_le_iff.2 fun s hs h₁ ↦ ?_
    exact_mod_cast (by simpa using hC s hs 1 h₁ : ‖T s‖₊ ≤ C)
  · intro h K hK
    refine ⟨(localMass T K).toNNReal, fun s hs r hr ↦ ?_⟩
    have hbound := eNorm_apply_le_localMass_mul (T := T) hs hr
    apply ENNReal.coe_le_coe.mp
    simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal (h K hK), eNorm_eq_nnNorm] using hbound

/-- A compact set inside an open set in a Hausdorff manifold has a relatively compact open
neighbourhood of finite local mass, with closure still inside the given open set. -/
theorem HasLocallyFiniteMass.exists_open_localMass_ne_top [T2Space M]
    (hT : HasLocallyFiniteMass T) {K : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U ∧ IsCompact (closure V) ∧ localMass T V ≠ ⊤ := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  exact ⟨V, hV, hKV, hVU, hVc, ne_top_of_le_ne_top
    (hasLocallyFiniteMass_iff_localMass_ne_top.1 hT _ hVc) (localMass_mono subset_closure)⟩

/-- Globally finite mass implies locally finite mass. -/
theorem hasLocallyFiniteMass_of_mass_ne_top (h : mass T ≠ ⊤) : HasLocallyFiniteMass T :=
  hasLocallyFiniteMass_iff_localMass_ne_top.2 fun _ _ ↦ ne_top_of_le_ne_top h localMass_le_mass

/-- The zero current has locally finite mass. -/
@[simp]
theorem hasLocallyFiniteMass_zero : HasLocallyFiniteMass (0 : Current I M k) :=
  hasLocallyFiniteMass_of_mass_ne_top (by simp)

/-- The sum of two currents of locally finite mass has locally finite mass. -/
theorem HasLocallyFiniteMass.add (hT : HasLocallyFiniteMass T) (hS : HasLocallyFiniteMass S) :
    HasLocallyFiniteMass (T + S) := by
  refine hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦ ?_
  have hTK := hasLocallyFiniteMass_iff_localMass_ne_top.1 hT K hK
  have hSK := hasLocallyFiniteMass_iff_localMass_ne_top.1 hS K hK
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hTK, hSK⟩) localMass_add_le

/-- Changing the sign of a current preserves local finiteness of mass. -/
@[simp]
theorem hasLocallyFiniteMass_neg_iff : HasLocallyFiniteMass (-T) ↔ HasLocallyFiniteMass T := by
  simp only [hasLocallyFiniteMass_iff_localMass_ne_top, localMass_neg]

/-- The negative of a current of locally finite mass has locally finite mass. -/
theorem HasLocallyFiniteMass.neg (hT : HasLocallyFiniteMass T) : HasLocallyFiniteMass (-T) :=
  hasLocallyFiniteMass_neg_iff.2 hT

/-- The difference of two currents of locally finite mass has locally finite mass. -/
theorem HasLocallyFiniteMass.sub (hT : HasLocallyFiniteMass T) (hS : HasLocallyFiniteMass S) :
    HasLocallyFiniteMass (T - S) := by
  simpa only [sub_eq_add_neg] using hT.add hS.neg

/-- A real multiple of a current of locally finite mass has locally finite mass. -/
theorem HasLocallyFiniteMass.smul (hT : HasLocallyFiniteMass T) (a : ℝ) :
    HasLocallyFiniteMass (a • T) := by
  refine hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦ ?_
  rw [localMass_smul]
  exact ENNReal.mul_ne_top eNorm_ne_top (hasLocallyFiniteMass_iff_localMass_ne_top.1 hT K hK)

/-- An integer multiple of a current of locally finite mass has locally finite mass. -/
theorem HasLocallyFiniteMass.zsmul (hT : HasLocallyFiniteMass T) (m : ℤ) :
    HasLocallyFiniteMass (m • T) := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  exact hT.smul (m : ℝ)

/-- A current vanishing on every test supported in the set has zero local mass there. -/
theorem localMass_eq_zero_of_isVanishingOn (h : BundleTest.IsVanishingOn T U) :
    localMass T U = 0 := by
  refine le_antisymm (localMass_le_iff.2 fun s hs _ ↦ ?_) bot_le
  rw [BundleTest.isVanishingOn_iff.1 h s hs, eNorm_zero]

/-- Local mass zero detects vanishing on every test supported in the set. -/
theorem localMass_eq_zero_iff_isVanishingOn
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    localMass T U = 0 ↔ BundleTest.IsVanishingOn T U := by
  constructor
  · intro h
    apply BundleTest.isVanishingOn_iff.2
    intro s hs
    obtain ⟨c, hc⟩ := TestForm.exists_bound_norm_formEquiv s
    simpa [h] using eNorm_apply_le_localMass_mul (T := T) hs hc
  · exact localMass_eq_zero_of_isVanishingOn

/-- A current has zero mass precisely when it is zero. -/
@[simp]
theorem mass_eq_zero_iff [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    mass T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ DFunLike.ext _ _ fun s ↦ BundleTest.isVanishingOn_iff.1
    (localMass_eq_zero_iff_isVanishingOn.1 h) s (subset_univ _), ?_⟩
  rintro rfl
  exact mass_zero

/-- Weak convergence on tests supported in `U` makes the local mass lower semicontinuous. -/
theorem localMass_le_liminf {ι : Type*} {l : Filter ι} {A : ι → Current I M k}
    (h : ∀ s : TestForm I M k, closure {x | s x ≠ 0} ⊆ U →
      Tendsto (fun i ↦ A i s) l (𝓝 (T s))) :
    localMass T U ≤ liminf (fun i ↦ localMass (A i) U) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  refine localMass_le_iff.2 fun s hs h₁ ↦ ?_
  exact (h s hs).eNorm.liminf_eq.ge.trans <| liminf_le_liminf <|
    .of_forall fun i ↦ eNorm_apply_le_localMass (T := A i) hs h₁

/-- Mass is lower semicontinuous for convergence against every fixed test form. -/
theorem mass_le_liminf {ι : Type*} {l : Filter ι} {A : ι → Current I M k}
    (h : ∀ s : TestForm I M k, Tendsto (fun i ↦ A i s) l (𝓝 (T s))) :
    mass T ≤ liminf (fun i ↦ mass (A i)) l :=
  localMass_le_liminf fun s _ ↦ h s

section Localization

variable [T2Space M]

/-- Every neighbourhood of the support of a current sees its full mass, even when that mass
is infinite. -/
theorem localMass_eq_mass_of_dsupport_subset_interior (hU : BundleTest.dsupport T ⊆ interior U) :
    localMass T U = mass T := by
  refine le_antisymm localMass_le_mass (mass_le_iff.2 fun s h₁ ↦ ?_)
  let K := closure {x | s x ≠ 0}
  have hc : IsCompact (K ∩ BundleTest.dsupport T) :=
    s.isCompact_tsupport.inter_right (BundleTest.isClosed_dsupport _)
  obtain ⟨ρ, hρ, hone, -, hsupp, hρ₁⟩ :=
    hc.exists_contMDiff_one_nhds_tsupport_subset I isOpen_interior (inter_subset_right.trans hU)
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨ρ, hρ⟩
  let t := BundleTest.smulLeftCLM χ s
  have hts : T s = T t := by
    apply BundleTest.map_eq_map_of_eventuallyEq T
    refine eventually_nhdsSet_iff_forall.2 fun x hx ↦ ?_
    by_cases hxs : x ∈ K
    · filter_upwards [eventually_nhdsSet_iff_forall.1 hone x ⟨hxs, hx⟩] with y hy
      rw [BundleTest.smulLeftCLM_apply]
      simp only [χ, ContMDiffMap.coeFn_mk, hy, one_smul]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxs] with y hy
      rw [BundleTest.smulLeftCLM_apply, Bundle.apply_eq_zero_of_notMem_closure hy, smul_zero]
  rw [hts]
  refine eNorm_apply_le_localMass (s := t)
    ((BundleTest.tsupport_smulLeftCLM_subset χ s).trans
      (inter_subset_left.trans (hsupp.trans interior_subset))) fun x ↦ ?_
  have hx : TestForm.formEquiv t x = ρ x • TestForm.formEquiv s x := by
    -- Injectivity of the fibrewise equivalence needs the topology on the double dual.
    let := ContinuousLinearMap.topologicalSpace (σ := RingHom.id ℝ)
      (E := (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] DensityBundle I M x)
      (F := DensityBundle I M x)
    apply (I.formDensityDoubleDualEquiv k x).injective
    rw [TestForm.formDensityDoubleDualEquiv_formEquiv_apply, map_smul,
      TestForm.formDensityDoubleDualEquiv_formEquiv_apply, BundleTest.smulLeftCLM_apply]
    simp only [χ, ContMDiffMap.coeFn_mk]
  rw [hx, norm_smul_of_nonneg (hρ₁ x).1 (TestForm.formEquiv s x)]
  exact (mul_le_of_le_one_left (norm_nonneg (TestForm.formEquiv s x)) (hρ₁ x).2).trans (h₁ x)

/-- A compactly supported current has finite mass if and only if it has locally finite mass. -/
theorem hasLocallyFiniteMass_iff_mass_ne_top_of_isCompact_dsupport
    (hc : IsCompact (BundleTest.dsupport T)) : HasLocallyFiniteMass T ↔ mass T ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, hasLocallyFiniteMass_of_mass_ne_top⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKint, -⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  rw [← localMass_eq_mass_of_dsupport_subset_interior hKint]
  exact hasLocallyFiniteMass_iff_localMass_ne_top.1 h K hK

end Localization

end Current

end TauCeti
