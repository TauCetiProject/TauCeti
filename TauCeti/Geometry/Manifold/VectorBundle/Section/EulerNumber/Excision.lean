/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# Excision for signed zeros of sections

The linearization at a zero commutes with a continuous family of fibrewise linear maps. The
variation of the fibre map contributes no term because the section vanishes there.

For sections on oriented manifolds which correspond on diffeomorphic open pieces, the local
signs at corresponding transverse zeros agree if the base and fibre identifications preserve
orientation. When the pieces contain every zero, the sign comparison gives equality of the
Euler evaluations of the compact bases.
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

section Linearization

variable {X Y Z M N P F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace M] [ChartedSpace X M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace N] [ChartedSpace Y N]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace P] [ChartedSpace Z P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]

/-- At a zero, the linearization of a section transformed by a continuous family of
fibrewise linear maps is the original linearization followed by the fibre map at that
point. The two bundles can be over different bases. Continuity refers to the actual map
on the pullback total space. -/
theorem sectionLinearization_fiberMap_of_eq_zero (b : C(P, M)) (c : C(P, N))
    (A : ∀ x, E (b x) →L[ℝ] W (c x))
    (hA : ContMDiff (𝓘(ℝ, Z).prod 𝓘(ℝ, F)) (𝓘(ℝ, Y).prod 𝓘(ℝ, G)) 0
      (fun p : TotalSpace F (b *ᵖ E) ↦ TotalSpace.mk' G (c p.proj) (A p.proj p.snd)))
    {s : ∀ x, E (b x)} {t : ∀ x, W (c x)} (h : ∀ x, A x (s x) = t x) {z : P}
    (hs : MDifferentiableAt 𝓘(ℝ, Z) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F (b x) (s x)) z)
    (hz : s z = 0) :
    sectionLinearization (F := G) 𝓘(ℝ, Z) c t z =
      (A z).comp (sectionLinearization (F := F) 𝓘(ℝ, Z) b s z) := by
  let e := trivializationAt F E (b z)
  let e' := trivializationAt G W (c z)
  let u : P → F := fun x ↦ (e ⟨b x, s x⟩).2
  let v : P → G := fun x ↦ (e' ⟨c x, t x⟩).2
  let L : P → F →L[ℝ] G := fun x ↦
    ContinuousLinearMap.inCoordinates F E G W (b z) (b x) (c z) (c x) (A x)
  have he : b z ∈ e.baseSet := mem_baseSet_trivializationAt F E (b z)
  have he' : c z ∈ e'.baseSet := mem_baseSet_trivializationAt G W (c z)
  let : ∀ y, IsTopologicalAddGroup (W y) := VectorBundle.isTopologicalAddGroup ℝ G W
  let : ∀ y, ContinuousSMul ℝ (W y) := VectorBundle.continuousSMul ℝ G W
  have hL : ContinuousAt L z := by
    have hc : ContMDiff 𝓘(ℝ, Z) 𝓘(ℝ, Y) 0 c := contMDiff_zero_iff.mpr c.continuous
    exact (Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt b c (hc z) A
      (fun _ ↦ hA _)).continuousAt
  have hu : MDifferentiableAt 𝓘(ℝ, Z) 𝓘(ℝ, F) u z :=
    ((mdifferentiableAt_totalSpace 𝓘(ℝ, X) (fun x ↦ TotalSpace.mk' F (b x) (s x))).1 hs).2
  have hzero : u z = 0 := by
    change (e ⟨b z, s z⟩).2 = 0
    rw [hz]
    exact congrArg Prod.snd (e.zeroSection ℝ he)
  have hcoords : (fun x ↦ L x (u x)) =ᶠ[𝓝 z] v := by
    filter_upwards [b.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he),
      c.continuous.continuousAt.preimage_mem_nhds (e'.open_baseSet.mem_nhds he')] with x hx hx'
    simp only [L, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    change e'.continuousLinearMapAt ℝ (c x) (A x (e.symmL ℝ (b x) (e ⟨b x, s x⟩).2)) = v x
    rw [e.symmL_apply hx, e.symm_apply_apply_mk hx, h x,
      e'.continuousLinearMapAt_apply_of_mem ℝ hx']
  rw [sectionLinearization_def, sectionLinearization_def,
    show (mvfderiv 𝓘(ℝ, Z) v z) = (L z).comp (mvfderiv 𝓘(ℝ, Z) u z) from
      mvfderiv_eq_comp_of_eventuallyEq_clm_apply hcoords hL hu hzero]
  ext d
  simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.inCoordinates]
  exact e'.symmL_continuousLinearMapAt he' _

end Linearization


section Zeros

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  {W : N → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  {U : Opens M} {V : Opens N} {s : ∀ x, E x} {t : ∀ x, W x}

private theorem sectionZero_iff_of_fiberEquiv (e : U ≃ V)
    (A : ∀ x : U, E x.val ≃L[ℝ] W (e x).val) (h : ∀ x : U, A x (s x.val) = t (e x).val)
    (x : U) : t (e x).val = 0 ↔ s x.val = 0 := by
  rw [← h x, ← (A x).map_zero]
  exact (A x).injective.eq_iff

/-- Identified open pieces that contain all zeros of two intertwined sections give an
equivalence of their actual zero sets. -/
def sectionZeroEquivOfOpenEquiv (e : U ≃ V)
    (A : ∀ x : U, E x.val ≃L[ℝ] W (e x).val) (h : ∀ x : U, A x (s x.val) = t (e x).val)
    (hU : ∀ x, s x = 0 → x ∈ U) (hV : ∀ x, t x = 0 → x ∈ V) :
    {x | s x = 0} ≃ {x | t x = 0} where
  toFun x := ⟨e ⟨x.val, hU x.val x.property⟩,
    (sectionZero_iff_of_fiberEquiv e A h _).2 x.property⟩
  invFun y := by
    let v : V := ⟨y.val, hV y.val y.property⟩
    refine ⟨e.symm v, (sectionZero_iff_of_fiberEquiv e A h _).1 ?_⟩
    rw [e.apply_symm_apply]
    exact y.property
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : U ↦ z.val) (e.symm_apply_apply ⟨x.val, hU x.val x.property⟩)
  right_inv y := by
    apply Subtype.ext
    exact congrArg (fun z : V ↦ z.val) (e.apply_symm_apply ⟨y.val, hV y.val y.property⟩)

end Zeros

namespace VectorBundleOrientation

open TauCeti.Manifold

variable {X Y M N F G : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [IsManifold 𝓘(ℝ, X) 1 M]
  [TopologicalSpace N] [ChartedSpace Y N] [T2Space N] [IsManifold 𝓘(ℝ, Y) 1 N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {W : N → Type}
  [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  {n : ℕ} (hX : finrank ℝ X = n + 1) (hY : finrank ℝ Y = n + 1)
  (hF : finrank ℝ F = n + 1) (hG : finrank ℝ G = n + 1)
  (oM : Manifold.Orientation 𝓘(ℝ, X) M (Fin (n + 1)))
  (oN : Manifold.Orientation 𝓘(ℝ, Y) N (Fin (n + 1)))
  (oE : VectorBundleOrientation F E (Fin (n + 1)))
  (oW : VectorBundleOrientation G W (Fin (n + 1)))
  (s : ContMDiffSection 𝓘(ℝ, X) F 1 E) (t : ContMDiffSection 𝓘(ℝ, Y) G 1 W)
  {U : Opens M} {V : Opens N} (φ : U ≃ₘ^1⟮𝓘(ℝ, X), 𝓘(ℝ, Y)⟯ V)
  (A : ∀ x : U, E x.val ≃L[ℝ] W (φ x).val)
  (h : ∀ x : U, A x (s x.val) = t (φ x).val)
  (hA : Continuous fun p : TotalSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ E) ↦
    TotalSpace.mk' G (φ p.proj).val (A p.proj p.snd))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [T2Space M] [T2Space N]
  [IsManifold 𝓘(ℝ, X) 1 M] [IsManifold 𝓘(ℝ, Y) 1 N] in
include hF h hA in
private theorem sectionLinearization_comp_openDiffeomorph {x : U} (hx : s x.val = 0) :
    (sectionLinearization (F := G) 𝓘(ℝ, Y) id t (φ x).val).comp
      (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Y) (fun y : U ↦ (φ y).val) x) =
      (A x : E x.val →L[ℝ] W (φ x).val).comp
        ((sectionLinearization (F := F) 𝓘(ℝ, X) id s x.val).comp
          (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) Subtype.val x)) := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let b : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  let c : C(U, N) := ⟨fun y ↦ (φ y).val, continuous_subtypeVal.comp φ.continuous⟩
  have hb : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, X) b x :=
    (contMDiff_subtypeVal (n := 1) x).mdifferentiableAt one_ne_zero
  have hc : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, Y) c x :=
    ((contMDiff_subtypeVal (n := 1)).comp φ.contMDiff).mdifferentiableAt one_ne_zero
  have hsc := (mdifferentiableAt_totalSpace 𝓘(ℝ, X) _ |>.1
    ((s.contMDiff (b x)).mdifferentiableAt one_ne_zero)).2
  have htc := (mdifferentiableAt_totalSpace 𝓘(ℝ, Y) _ |>.1
    ((t.contMDiff (c x)).mdifferentiableAt one_ne_zero)).2
  have hs := (s.contMDiff.comp (contMDiff_subtypeVal (n := 1))) x
  have hA₀ : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, F)) (𝓘(ℝ, Y).prod 𝓘(ℝ, G)) 0
      (fun p : TotalSpace F (b *ᵖ E) ↦ TotalSpace.mk' G (c p.proj) (A p.proj p.snd)) :=
    contMDiff_zero_iff.mpr hA
  have hlin := sectionLinearization_fiberMap_of_eq_zero b c
    (fun y ↦ (A y : E y.val →L[ℝ] W (φ y).val)) hA₀ h (hs.mdifferentiableAt one_ne_zero) hx
  change sectionLinearization (F := G) 𝓘(ℝ, X) (id ∘ c) (fun y ↦ t (c y)) x =
    (A x : E x.val →L[ℝ] W (φ x).val).comp
      (sectionLinearization (F := F) 𝓘(ℝ, X) (id ∘ b) (fun y ↦ s (b y)) x) at hlin
  rw [sectionLinearization_comp hc htc, sectionLinearization_comp hb hsc] at hlin
  exact hlin

private theorem sectionIndex_eq_of_preserving_linearization {x : M} {y : N}
    (D : TangentSpace 𝓘(ℝ, X) x ≃L[ℝ] TangentSpace 𝓘(ℝ, Y) y)
    (B : E x ≃L[ℝ] W y)
    (hD : (oM.orientationAt x).map _ D.toLinearEquiv = oN.orientationAt y)
    (hB : (oE x).map _ B.toLinearEquiv = oW y)
    (hlin : (sectionLinearization (F := G) 𝓘(ℝ, Y) id t y).comp
      (D : TangentSpace 𝓘(ℝ, X) x →L[ℝ] TangentSpace 𝓘(ℝ, Y) y) =
      (B : E x →L[ℝ] W y).comp (sectionLinearization (F := F) 𝓘(ℝ, X) id s x))
    (hx : s x = 0) (hy : t y = 0)
    (hreg : Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x)) :
    oE.sectionIndex hF (oM.toHomologicalOrientation hX) s.contMDiff.continuous x =
      oW.sectionIndex hG (oN.toHomologicalOrientation hY) t.contMDiff.continuous y := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let : FiniteDimensional ℝ (E x) := VectorBundle.finiteDimensional ℝ F E x
  obtain ⟨L, hL⟩ : ∃ L : TangentSpace 𝓘(ℝ, X) x ≃L[ℝ] E x,
      (L : TangentSpace 𝓘(ℝ, X) x →L[ℝ] E x) =
        sectionLinearization (F := F) 𝓘(ℝ, X) id s x :=
    exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective (hX.trans hF.symm) hreg
  let L' := D.symm.trans (L.trans B)
  have hL' : (L' : TangentSpace 𝓘(ℝ, Y) y →L[ℝ] W y) =
      sectionLinearization (F := G) 𝓘(ℝ, Y) id t y := by
    ext v
    have hv := congrArg (fun f : TangentSpace 𝓘(ℝ, X) x →L[ℝ] W y ↦ f (D.symm v)) hlin
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, L', ContinuousLinearEquiv.trans_apply, ← hL]
      using hv.symm
  have ho : (oN.orientationAt y).map _ L'.toLinearEquiv =
      ((oM.orientationAt x).map _ L.toLinearEquiv).map _ B.toLinearEquiv := by
    simp only [L', ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans,
      ContinuousLinearEquiv.toLinearEquiv_symm]
    rw [← hD, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
  have hs := (s.contMDiff x).mdifferentiableAt one_ne_zero
  have ht := (t.contMDiff y).mdifferentiableAt one_ne_zero
  rcases _root_.Orientation.eq_or_eq_neg ((oM.orientationAt x).map _ L.toLinearEquiv) (oE x)
    (by rw [Nat.card_fin, VectorBundle.finrank_eq ℝ F E x, hF]) with hoL | hoL
  · rw [sectionIndex_toHomologicalOrientation_eq_one hX oE hF oM _ hx hs L hL hoL,
      sectionIndex_toHomologicalOrientation_eq_one hY oW hG oN _ hy ht L' hL'
        (ho.trans (by rw [hoL, hB]))]
  · rw [sectionIndex_toHomologicalOrientation_eq_neg_one hX oE hF oM _ hx hs L hL hoL,
      sectionIndex_toHomologicalOrientation_eq_neg_one hY oW hG oN _ hy ht L' hL'
        (ho.trans (by rw [hoL]; simpa using congrArg Neg.neg hB))]

include h hA in
/-- Transverse zeros that correspond under an orientation-preserving diffeomorphism of
open pieces and a continuous orientation-preserving bundle equivalence have the same local
sign. Transversality at the second zero follows from the linearization comparison. -/
theorem sectionIndex_eq_of_openDiffeomorph {x : U}
    (hφ : Manifold.Orientation.IsOrientationPreservingAt (oM.restrict U) (oN.restrict V) φ x)
    (hAo : (oE x.val).map _ (A x).toLinearEquiv = oW (φ x).val)
    (hx : s x.val = 0)
    (hreg : Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x.val)) :
    oE.sectionIndex hF (oM.toHomologicalOrientation hX) s.contMDiff.continuous x.val =
      oW.sectionIndex hG (oN.toHomologicalOrientation hY) t.contMDiff.continuous (φ x).val := by
  obtain ⟨e, he, hoe⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff ..).mp
    (oM.isOrientationPreservingAt_restrict U x)
  obtain ⟨f, hf, hof⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff ..).mp
    ((oN.isOrientationPreservingAt_restrict V (φ x)).comp hφ)
  have hcomp := sectionLinearization_comp_openDiffeomorph hF s t φ A h hA hx
  change (sectionLinearization (F := G) 𝓘(ℝ, Y) id t (φ x).val).comp
      (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Y) (Subtype.val ∘ φ) x) = _ at hcomp
  rw [← he, ← hf] at hcomp
  let D : TangentSpace 𝓘(ℝ, X) x.val ≃L[ℝ] TangentSpace 𝓘(ℝ, Y) (φ x).val := e.symm.trans f
  have hD : (oM.orientationAt x.val).map _ D.toLinearEquiv = oN.orientationAt (φ x).val := by
    simp only [D, ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans,
      ContinuousLinearEquiv.toLinearEquiv_symm]
    rw [← hoe, ← _root_.Orientation.map_symm, Equiv.symm_apply_apply, hof]
    rfl
  have hlin : (sectionLinearization (F := G) 𝓘(ℝ, Y) id t (φ x).val).comp
      (D : TangentSpace 𝓘(ℝ, X) x.val →L[ℝ] TangentSpace 𝓘(ℝ, Y) (φ x).val) =
      (A x : E x.val →L[ℝ] W (φ x).val).comp
        (sectionLinearization (F := F) 𝓘(ℝ, X) id s x.val) := by
    ext v
    have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, X) x →L[ℝ] W (φ x).val ↦ L (e.symm v)) hcomp
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, D, ContinuousLinearEquiv.trans_apply] using hv
  exact sectionIndex_eq_of_preserving_linearization hX hY hF hG oM oN oE oW s t D (A x)
    hD hAo hlin hx ((sectionZero_iff_of_fiberEquiv φ.toEquiv A h x).2 hx) hreg

include h hA in
/-- The sums of signed transverse zeros agree when orientation-preserving open-piece
identifications intertwine the sections and those pieces contain all the zeros. -/
theorem sum_sectionIndex_eq_of_openDiffeomorph
    (hφ : ∀ x : U, s x.val = 0 →
      Manifold.Orientation.IsOrientationPreservingAt (oM.restrict U) (oN.restrict V) φ x)
    (hAo : ∀ x : U, s x.val = 0 → (oE x.val).map _ (A x).toLinearEquiv = oW (φ x).val)
    (hU : ∀ x, s x = 0 → x ∈ U) (hV : ∀ x, t x = 0 → x ∈ V)
    (hreg : ∀ x, s x = 0 → Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x))
    (hZ : {x | s x = 0}.Finite) (hZ' : {x | t x = 0}.Finite) :
    ∑ z ∈ hZ.toFinset,
        oE.sectionIndex hF (oM.toHomologicalOrientation hX) s.contMDiff.continuous z =
      ∑ z ∈ hZ'.toFinset,
        oW.sectionIndex hG (oN.toHomologicalOrientation hY) t.contMDiff.continuous z := by
  let : Fintype {x | s x = 0} := hZ.fintype
  let : Fintype {x | t x = 0} := hZ'.fintype
  rw [Finset.sum_subtype _ (fun _ ↦ hZ.mem_toFinset),
    Finset.sum_subtype _ (fun _ ↦ hZ'.mem_toFinset)]
  apply Fintype.sum_equiv (sectionZeroEquivOfOpenEquiv (s := s) (t := t) φ.toEquiv A h hU hV)
  intro z
  let x : U := ⟨z.val, hU z.val z.property⟩
  exact sectionIndex_eq_of_openDiffeomorph hX hY hF hG oM oN oE oW s t φ A h hA
    (hφ x z.property) (hAo x z.property) z.property (hreg z.val z.property)

include h hA in
/-- **Euler evaluation is unchanged by replacing the complement of the zero set.**
If open pieces of compact oriented manifolds identify by an orientation-preserving
diffeomorphism and an orientation-preserving bundle equivalence intertwines the sections there,
then their Euler evaluations agree provided the identified pieces contain all zeros and the
first section has finitely many transverse zeros. -/
theorem evalFundamentalClass_eulerClass_eq_of_openDiffeomorph [CompactSpace M] [CompactSpace N]
    (hφ : ∀ x : U, s x.val = 0 →
      Manifold.Orientation.IsOrientationPreservingAt (oM.restrict U) (oN.restrict V) φ x)
    (hAo : ∀ x : U, s x.val = 0 → (oE x.val).map _ (A x).toLinearEquiv = oW (φ x).val)
    (hU : ∀ x, s x = 0 → x ∈ U) (hV : ∀ x, t x = 0 → x ∈ V)
    (hreg : ∀ x, s x = 0 → Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x))
    (hZ : {x | s x = 0}.Finite) :
    ((oM.toHomologicalOrientation hX).evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id M) (oE.eulerClass hF)).down =
      ((oN.toHomologicalOrientation hY).evalFundamentalClass hY (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id N) (oW.eulerClass hG)).down := by
  let e := sectionZeroEquivOfOpenEquiv (s := s) (t := t) φ.toEquiv A h hU hV
  let : Finite {x | s x = 0} := hZ
  let : Finite {x | t x = 0} := Finite.of_equiv _ e
  have hZ' : {x | t x = 0}.Finite := Set.toFinite _
  rw [evalFundamentalClass_eulerClass_eq_sum_sectionIndex oE hF _ s.contMDiff.continuous hX hZ,
    evalFundamentalClass_eulerClass_eq_sum_sectionIndex oW hG _ t.contMDiff.continuous hY hZ']
  exact sum_sectionIndex_eq_of_openDiffeomorph hX hY hF hG oM oN oE oW s t φ A h hA
    hφ hAo hU hV hreg hZ hZ'

end VectorBundleOrientation

end TauCeti
