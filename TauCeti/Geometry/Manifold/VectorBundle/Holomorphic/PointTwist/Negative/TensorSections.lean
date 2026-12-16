/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Divisor
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.Sections
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.Section.Vanishing
import Mathlib.Algebra.Order.Group.Multiset
import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Basic

/-!
# Holomorphic sections of a negative divisor twist

Let `D` be an effective divisor on a complex curve, with points listed with multiplicity.
For every nonempty presentation of `nD`, `negDivisorTwistVanishingEquiv` identifies the
holomorphic sections of `E ⊗ 𝒪(-nD)` with the subspace of sections of `E` vanishing to order
at least `n * D.count z` at every `z`. We compare the tensor product with the successive
point twists in preferred charts. Each additional point contributes the same scalar to
the two transition functions.

If the original section space is finite-dimensional and `D` meets every component, all
sufficiently high negative tensor twists have zero holomorphic section space. This applies
to every finite-rank holomorphic bundle on a compact Hausdorff curve by the instance in
`TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.FiniteDimensional`. In particular one
can take the original bundle to be the canonical bundle tensored with the dual bundle
in the Serre duality argument.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public noncomputable section

open Bundle Filter
open scoped ContDiff Manifold TensorProduct Topology

namespace TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [TopologicalSpace (TotalSpace F E)] [∀ z, TopologicalSpace (E z)]
  [FiberBundle F E] [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)] [VectorBundle ℂ F E]

local notation "Line" => fun l : List X ↦ divisorCore (l.map fun y ↦ (y, false))
local notation "Tw" => iteratedNegPointTwistCore F E
local notation "PF" => ProjectiveTensor ℂ F ℂ

open Classical in
private theorem negPointTwistCore_chart {ι : Type*} (Z : VectorBundleCore ℂ X F ι)
    {a z : X} (hz : z ∈ (trivializationAt F Z.Fiber a).baseSet) (y : X) (v : F) :
    (trivializationAt F (signedPointTwistCore F Z.Fiber y false).Fiber a ⟨z, v⟩).2 =
      signedPointTwistFactor y false (decide (z = y)) (decide (a = y)) z •
        (trivializationAt F Z.Fiber a ⟨z, v⟩).2 := by
  -- In a core the preferred chart at its own centre reads the fibre coordinate unchanged.
  simpa only [one_smul, mul_one, VectorBundleCore.trivializationAt,
    VectorBundleCore.localTrivAt_apply_mk] using
    signedPointTwistCore_trivializationAt_smul (x := y) (s := false) hz v 1

-- Keep the two cores explicit while recursing on the ordered presentation of the divisor.
variable (F E) in
private def TwistChartsAgree (W : VectorBundleCore ℂ X F (X × Bool))
    (L : VectorBundleCore ℂ X ℂ (X × Bool)) : Prop :=
  ∀ {a z : X}, z ∈ (trivializationAt F E a).baseSet →
    z ∈ (trivializationAt ℂ L.Fiber a).baseSet →
    z ∈ (trivializationAt F W.Fiber a).baseSet ∧ ∀ (v : E z) (c : ℂ),
    (trivializationAt F W.Fiber a ⟨z, c • (trivializationAt F E z ⟨z, v⟩).2⟩).2 =
      (trivializationAt ℂ L.Fiber a ⟨z, c⟩).2 • (trivializationAt F E a ⟨z, v⟩).2

private theorem negDivisorTwist_chart (x : X) (l : List X) :
    TwistChartsAgree F E (Tw x l) (Line (l ++ [x])) := by
  classical
  induction l with
  | nil =>
    simp only [List.nil_append, List.map_cons, List.map_nil, divisorCore_cons,
      iteratedNegPointTwistCore_nil, negPointTwistCore]
    intro a z hzE hzL
    simp only [mem_signedPointTwistCore_trivializationAt_baseSet, mem_signedPointTwistCore_baseSet,
      signedPointTwistCore_indexAt] at hzL ⊢
    refine ⟨⟨hzE, hzL.2⟩, fun v c ↦ ?_⟩
    rw [signedPointTwistCore_trivializationAt_smul hzE, negPointTwistCore_chart _ hzL.1,
      divisorCore_nil_trivializationAt_snd, smul_eq_mul]
  | cons y l ih =>
    simp only [List.cons_append, List.map_cons, divisorCore_cons, iteratedNegPointTwistCore_cons,
      negPointTwistCore]
    intro a z hzE hzL
    simp only [mem_signedPointTwistCore_trivializationAt_baseSet, mem_signedPointTwistCore_baseSet,
      signedPointTwistCore_indexAt] at hzL ⊢
    obtain ⟨hzT, h⟩ := ih hzE hzL.1
    refine ⟨⟨hzT, hzL.2⟩, fun v c ↦ ?_⟩
    rw [negPointTwistCore_chart _ hzT, negPointTwistCore_chart _ hzL.1, h]
    exact smul_smul _ _ _

variable (F E) in
-- The fibre models stay ℂ and F at every step. It is the transition functions that depend on l.
private def negDivisorTwistTensorEquiv (x : X) (l : List X) (z : X) :
    (E z ⊗[ℂ] (Line (l ++ [x])).Fiber z) ≃ₗ[ℂ] (Tw x l).Fiber z :=
  signedPointTwistTensorEquiv F E x false z

variable (F E) in
/-- The section range of an effective divisor consists of sections vanishing to at least
the multiplicity at every point, independently of any choice of presentation. -/
theorem negDivisorTwistSectionRange_eq_vanishingSubmodule [DecidableEq X] (D : Multiset X) :
    negDivisorTwistSectionRange F E D = ContMDiffSection.vanishingSubmodule F E D.count := by
  ext s
  rw [mem_negDivisorTwistSectionRange, ContMDiffSection.mem_vanishingSubmodule]

variable (F E) in
/-- The image of the iterated twist consists of sections vanishing to at least the multiplicity
of every point in the list, including points that occur several times. -/
theorem range_iteratedNegPointTwistInclusion_eq_vanishingSubmodule [DecidableEq X]
    (x : X) (l : List X) :
    LinearMap.range (iteratedNegPointTwistInclusion (n := ω) F E x l) =
      ContMDiffSection.vanishingSubmodule F E (↑(l ++ [x]) : Multiset X).count := by
  have hp : (↑(x :: l) : Multiset X) = ↑(l ++ [x]) :=
    Multiset.coe_eq_coe.mpr (List.perm_append_comm (l₁ := [x]) (l₂ := l))
  rw [← negDivisorTwistSectionRange_coe_cons, hp,
    negDivisorTwistSectionRange_eq_vanishingSubmodule]

local notation "Tens" => fun l : List X ↦ (fun z : X ↦ E z ⊗[ℂ] VectorBundleCore.Fiber (Line l) z)
variable [FiniteDimensional ℂ F] {x : X} {l : List X}
  [∀ z, TopologicalSpace (E z ⊗[ℂ] (divisorCore ((l ++ [x]).map fun y ↦ (y, false))).Fiber z)]
  [∀ z, IsModuleTopology ℂ (E z ⊗[ℂ] (divisorCore ((l ++ [x]).map fun y ↦ (y, false))).Fiber z)]

private theorem negDivisorTwistTensorEquiv_coordinates {a z : X}
    (hz : z ∈ (trivializationAt PF (Tens (l ++ [x])) a).baseSet) (w : Tens (l ++ [x]) z) :
    (trivializationAt F (Tw x l).Fiber a ⟨z, negDivisorTwistTensorEquiv F E x l z w⟩).2 =
      ProjectiveTensor.rid ℂ F (trivializationAt PF (Tens (l ++ [x])) a ⟨z, w⟩).2 := by
  refine trivializationAt_tensorProduct_eq_rid_of_tmul hz
    (fun t ↦ (trivializationAt F (Tw x l).Fiber a
      ⟨z, negDivisorTwistTensorEquiv F E x l z t⟩).2) ?_ w
  intro v c
  rw [tensorProduct_trivializationAt_baseSet] at hz
  exact (congrArg (fun w : F ↦ (trivializationAt F (Tw x l).Fiber a ⟨z, w⟩).2)
    (signedPointTwistTensorEquiv_tmul (F := F) (E := E) x false z v c)).trans
      ((negDivisorTwist_chart (F := F) (E := E) x l hz.1 hz.2).2 v c)

variable (F E x l) in
/-- Tensoring with the negative divisor line gives the same sections as successive point
twists, in every differentiability class. -/
def negDivisorTwistSectionEquiv {n : ℕ∞ω} :
    Cₛ^n⟮𝓘(ℂ); PF, Tens (l ++ [x])⟯ ≃ₗ[ℂ] Cₛ^n⟮𝓘(ℂ); F, (Tw x l).Fiber⟯ := by
  refine ContMDiffSection.mapEquiv (fun z ↦ negDivisorTwistTensorEquiv F E x l z) ?_ ?_
  · exact contMDiff_bundleMap_of_constant_coordinates
      (fun z ↦ negDivisorTwistTensorEquiv F E x l z)
      (ProjectiveTensor.rid ℂ F).toLinearIsometry.toContinuousLinearMap
      fun _ _ hz w ↦ negDivisorTwistTensorEquiv_coordinates hz.1 w
  · refine contMDiff_bundleMap_of_constant_coordinates
      (fun z ↦ (negDivisorTwistTensorEquiv F E x l z).symm)
      (ProjectiveTensor.rid ℂ F).symm.toLinearIsometry.toContinuousLinearMap ?_
    intro a z hz v
    rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.eq_symm_apply]
    simpa only [LinearEquiv.apply_symm_apply] using
      (negDivisorTwistTensorEquiv_coordinates hz.2
        ((negDivisorTwistTensorEquiv F E x l z).symm v)).symm

/-- The section comparison applies the fibrewise tensor identification at each point. -/
@[simp] theorem negDivisorTwistSectionEquiv_apply {n : ℕ∞ω}
    (s : Cₛ^n⟮𝓘(ℂ); PF, Tens (l ++ [x])⟯) (z : X) :
    negDivisorTwistSectionEquiv F E x l s z = signedPointTwistTensorEquiv F E x false z (s z) := by
  rw [negDivisorTwistSectionEquiv, ContMDiffSection.mapEquiv_apply]
  -- The iterated cores retain the point-twist fibre models, so the fibre map is unchanged.
  rfl

/-- The inverse section comparison applies the inverse fibre identification at each point. -/
@[simp] theorem negDivisorTwistSectionEquiv_symm_apply {n : ℕ∞ω}
    (s : Cₛ^n⟮𝓘(ℂ); F, (Tw x l).Fiber⟯) (z : X) :
    (negDivisorTwistSectionEquiv F E x l).symm s z =
      (signedPointTwistTensorEquiv F E x false z).symm (s z) := by
  rw [negDivisorTwistSectionEquiv, ContMDiffSection.mapEquiv_symm, ContMDiffSection.mapEquiv_apply]
  -- The inverse of the iterated comparison is the inverse point-twist map on the same fibres.
  rfl

variable (F E x l) in
/-- Holomorphic sections of `E ⊗ 𝒪(-D)` correspond to sections of `E` vanishing to the orders
prescribed by `D`. Here `l ++ [x]` is any nonempty list presenting the effective divisor. -/
def negDivisorTwistVanishingEquiv [DecidableEq X] :
    Cₛ^ω⟮𝓘(ℂ); PF, Tens (l ++ [x])⟯ ≃ₗ[ℂ]
      ContMDiffSection.vanishingSubmodule F E (↑(l ++ [x]) : Multiset X).count :=
  (negDivisorTwistSectionEquiv F E x l).trans <|
    (LinearEquiv.ofInjective _ (iteratedNegPointTwistInclusion_injective F E x l)).trans
      (LinearEquiv.ofEq _ _ (range_iteratedNegPointTwistInclusion_eq_vanishingSubmodule F E x l))

/-- Forgetting the vanishing condition gives the inclusion of the iterated twist. -/
@[simp] theorem coe_negDivisorTwistVanishingEquiv_apply [DecidableEq X]
    (s : Cₛ^ω⟮𝓘(ℂ); PF, Tens (l ++ [x])⟯) :
    (negDivisorTwistVanishingEquiv F E x l s : Cₛ^ω⟮𝓘(ℂ); F, E⟯) =
      iteratedNegPointTwistInclusion F E x l (negDivisorTwistSectionEquiv F E x l s) := by
  simp only [negDivisorTwistVanishingEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

variable (F E) in
/-- If the holomorphic section space of the original bundle is finite-dimensional and the
effective divisor meets every component, every sufficiently high negative tensor twist has
only the zero holomorphic section. The bound is uniform over all orderings of the points. -/
theorem eventually_subsingleton_negDivisorTwist [FiniteDimensional ℂ Cₛ^ω⟮𝓘(ℂ); F, E⟯]
    {D : Multiset X} (hD : ∀ x, ∃ z ∈ connectedComponent x, z ∈ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : List X), (↑d : Multiset X) = n • D →
      ∀ [∀ z, TopologicalSpace (Tens d z)] [∀ z, IsModuleTopology ℂ (Tens d z)],
      Subsingleton Cₛ^ω⟮𝓘(ℂ); PF, Tens d⟯ := by
  classical
  have hd : ∀ x, ∃ z ∈ connectedComponent x, D.count z ≠ 0 := by simpa using hD
  filter_upwards [ContMDiffSection.eventually_vanishingSubmodule_eq_bot F E hd,
    eventually_gt_atTop 0] with n hn hn₀ d
  cases d using List.reverseRecOn with
  | nil =>
    intro h _ _
    refine ⟨fun s t ↦ ContMDiffSection.ext fun a ↦ ?_⟩
    obtain ⟨z, -, hz⟩ := hD a
    have hmem : z ∈ n • D := Multiset.mem_nsmul.mpr ⟨hn₀.ne', hz⟩
    rw [← h] at hmem
    simp at hmem
  | append_singleton l x =>
    intro hl _ _
    have he := negDivisorTwistVanishingEquiv F E x l
    have hcount : (n • D).count = n • D.count := by
      funext z
      simp [Multiset.count_nsmul]
    have : Subsingleton (ContMDiffSection.vanishingSubmodule F E
        (↑(l ++ [x]) : Multiset X).count) := by
      rw [hl, hcount, hn]
      infer_instance
    exact he.injective.subsingleton

end TauCeti
