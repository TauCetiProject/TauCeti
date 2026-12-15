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
  have h := (trivializationAt F Z.Fiber z).symm_apply_apply_mk
    (mem_baseSet_trivializationAt F Z.Fiber z) v
  rw [VectorBundleCore.trivializationAt, VectorBundleCore.localTrivAt_apply_mk] at h
  simp only [signedPointTwistCore_trivializationAt,
    signedPointTwistCore_localTriv_apply, Trivialization.coordChangeL_apply _ _
      ⟨mem_baseSet_trivializationAt F Z.Fiber z, hz⟩]
  change (trivializationAt F Z.Fiber z).symm z v = v at h
  rw [h]

-- Keep the two cores explicit while recursing on the ordered presentation of the divisor.
variable (F E) in
private def TwistChartsAgree (W : VectorBundleCore ℂ X F (X × Bool))
    (L : VectorBundleCore ℂ X ℂ (X × Bool)) : Prop :=
  ∀ {a z : X}, z ∈ (trivializationAt F E a).baseSet →
    z ∈ (trivializationAt ℂ L.Fiber a).baseSet →
    z ∈ (trivializationAt F W.Fiber a).baseSet → ∀ (v : E z) (c : ℂ),
    (trivializationAt F W.Fiber a ⟨z, c • (trivializationAt F E z ⟨z, v⟩).2⟩).2 =
      (trivializationAt ℂ L.Fiber a ⟨z, c⟩).2 • (trivializationAt F E a ⟨z, v⟩).2

private theorem negDivisorTwist_chart (x : X) (l : List X) :
    TwistChartsAgree F E (Tw x l) (Line (l ++ [x])) := by
  classical
  induction l with
  | nil =>
    simp only [List.nil_append, List.map_cons, List.map_nil, divisorCore_cons,
      iteratedNegPointTwistCore_nil, negPointTwistCore]
    intro a z hzE hzL _ v c
    rw [mem_signedPointTwistCore_trivializationAt_baseSet, mem_signedPointTwistCore_baseSet,
      signedPointTwistCore_indexAt] at hzL
    rw [negPointTwistCore_chart _ hzL.1, divisorCore_nil_trivializationAt_snd]
    have hz := mem_baseSet_trivializationAt F E z
    simp only [signedPointTwistCore_trivializationAt, signedPointTwistCore_localTriv_apply,
      map_smul]
    simp only [Trivialization.coordChangeL_apply _ _ ⟨hz, hzE⟩,
      Trivialization.symm_apply_apply_mk _ hz]
    exact smul_smul _ _ _
  | cons y l ih =>
    simp only [List.cons_append, List.map_cons, divisorCore_cons, iteratedNegPointTwistCore_cons,
      negPointTwistCore]
    intro a z hzE hzL hzT v c
    rw [mem_signedPointTwistCore_trivializationAt_baseSet, mem_signedPointTwistCore_baseSet,
      signedPointTwistCore_indexAt] at hzL hzT
    rw [negPointTwistCore_chart _ hzT.1, negPointTwistCore_chart _ hzL.1, ih hzE hzL.1 hzT.1,
      smul_smul]
    rfl

variable (F E) in
-- The fibre models stay ℂ and F at every step. It is the transition functions that depend on l.
private def negDivisorTwistTensorEquiv (x : X) (l : List X) (z : X) :
    (E z ⊗[ℂ] (Line (l ++ [x])).Fiber z) ≃ₗ[ℂ] (Tw x l).Fiber z :=
  signedPointTwistTensorEquiv F E x false z

variable (F E) in
/-- The image of the iterated twist consists of sections vanishing to at least the multiplicity
of every point in the list, including points that occur several times. -/
theorem range_iteratedNegPointTwistInclusion_eq_vanishingSubmodule [DecidableEq X]
    (x : X) (l : List X) :
    LinearMap.range (iteratedNegPointTwistInclusion (n := ω) F E x l) =
      ContMDiffSection.vanishingSubmodule F E (↑(l ++ [x]) : Multiset X).count := by
  have hp : (↑(x :: l) : Multiset X) = ↑(l ++ [x]) :=
    Multiset.coe_eq_coe.mpr (List.perm_append_comm (l₁ := [x]) (l₂ := l))
  rw [← negDivisorTwistSectionRange_coe_cons, hp]
  ext s
  rw [mem_negDivisorTwistSectionRange, ContMDiffSection.mem_vanishingSubmodule]

local notation "Tens" => fun l : List X ↦ (fun z : X ↦ E z ⊗[ℂ] VectorBundleCore.Fiber (Line l) z)
variable [FiniteDimensional ℂ F] {x : X} {l : List X}
  [∀ z, TopologicalSpace (E z ⊗[ℂ] (divisorCore ((l ++ [x]).map fun y ↦ (y, false))).Fiber z)]
  [∀ z, IsModuleTopology ℂ (E z ⊗[ℂ] (divisorCore ((l ++ [x]).map fun y ↦ (y, false))).Fiber z)]

private theorem negDivisorTwistTensorEquiv_coordinates {a z : X}
    (hz : z ∈ (trivializationAt PF (Tens (l ++ [x])) a).baseSet ∩
      (trivializationAt F (Tw x l).Fiber a).baseSet) (w : Tens (l ++ [x]) z) :
    (trivializationAt F (Tw x l).Fiber a ⟨z, negDivisorTwistTensorEquiv F E x l z w⟩).2 =
      ProjectiveTensor.rid ℂ F (trivializationAt PF (Tens (l ++ [x])) a ⟨z, w⟩).2 := by
  obtain ⟨hzP, hzT⟩ := hz
  rw [tensorProduct_trivializationAt_baseSet] at hzP
  let e := (trivializationAt F (Tw x l).Fiber a).linearEquivAt ℂ z hzT
  have h : e.toLinearMap.comp (negDivisorTwistTensorEquiv F E x l z).toLinearMap =
      (ProjectiveTensor.rid ℂ F).toLinearEquiv.toLinearMap.comp
        (TensorProduct.inCoordinates F E ℂ (Line (l ++ [x])).Fiber a z a z) := by
    apply TensorProduct.ext'
    intro v c
    simp only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Trivialization.linearEquivAt_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      TensorProduct.inCoordinates_tmul_of_mem hzP.1 hzP.2, ProjectiveTensor.rid_tmul]
    exact (congrArg (fun w : F ↦ (trivializationAt F (Tw x l).Fiber a ⟨z, w⟩).2)
      (signedPointTwistTensorEquiv_tmul (F := F) (E := E) x false z v c)).trans
        (negDivisorTwist_chart (F := F) (E := E) x l hzP.1 hzP.2 hzT v c)
  rw [tensorProduct_trivializationAt_apply]
  exact LinearMap.congr_fun h w

variable (F E x l) in
/-- Tensoring with the negative divisor line gives the same sections as successive point
twists, in every differentiability class. -/
def negDivisorTwistSectionEquiv {n : ℕ∞ω} :
    Cₛ^n⟮𝓘(ℂ); PF, Tens (l ++ [x])⟯ ≃ₗ[ℂ] Cₛ^n⟮𝓘(ℂ); F, (Tw x l).Fiber⟯ where
  toFun s := ⟨fun z ↦ negDivisorTwistTensorEquiv F E x l z (s z), by
    exact (contMDiff_bundleMap_of_constant_coordinates (IB := 𝓘(ℂ))
      (fun z ↦ negDivisorTwistTensorEquiv F E x l z)
      (ProjectiveTensor.rid ℂ F).toLinearIsometry.toContinuousLinearMap
      fun _ _ hz w ↦ negDivisorTwistTensorEquiv_coordinates hz w).comp s.contMDiff⟩
  invFun t := ⟨fun z ↦ (negDivisorTwistTensorEquiv F E x l z).symm (t z), by
    refine (contMDiff_bundleMap_of_constant_coordinates (IB := 𝓘(ℂ))
      (fun z ↦ (negDivisorTwistTensorEquiv F E x l z).symm)
      (ProjectiveTensor.rid ℂ F).symm.toLinearIsometry.toContinuousLinearMap ?_).comp t.contMDiff
    intro a z hz v
    rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.eq_symm_apply]
    simpa only [LinearEquiv.apply_symm_apply] using
      (negDivisorTwistTensorEquiv_coordinates ⟨hz.2, hz.1⟩
        ((negDivisorTwistTensorEquiv F E x l z).symm v)).symm⟩
  left_inv s := ContMDiffSection.ext fun z ↦
    (negDivisorTwistTensorEquiv F E x l z).symm_apply_apply (s z)
  right_inv t := ContMDiffSection.ext fun z ↦
    (negDivisorTwistTensorEquiv F E x l z).apply_symm_apply (t z)
  map_add' s t := ContMDiffSection.ext fun z ↦
    map_add (negDivisorTwistTensorEquiv F E x l z) (s z) (t z)
  map_smul' r s := ContMDiffSection.ext fun z ↦
    map_smul (negDivisorTwistTensorEquiv F E x l z) r (s z)

variable (F E x l) in
/-- Holomorphic sections of `E ⊗ 𝒪(-D)` correspond to sections of `E` vanishing to the orders
prescribed by `D`. Here `l ++ [x]` is any nonempty list presenting the effective divisor. -/
def negDivisorTwistVanishingEquiv [DecidableEq X] :
    Cₛ^ω⟮𝓘(ℂ); PF, Tens (l ++ [x])⟯ ≃ₗ[ℂ]
      ContMDiffSection.vanishingSubmodule F E (↑(l ++ [x]) : Multiset X).count :=
  (negDivisorTwistSectionEquiv F E x l).trans <|
    (LinearEquiv.ofInjective _ (iteratedNegPointTwistInclusion_injective F E x l)).trans
      (LinearEquiv.ofEq _ _ (range_iteratedNegPointTwistInclusion_eq_vanishingSubmodule F E x l))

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
