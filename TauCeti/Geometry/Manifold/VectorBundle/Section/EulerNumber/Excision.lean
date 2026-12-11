/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.FiberMap
public import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Excision for signed zeros of sections

For sections corresponding on diffeomorphic open pieces of oriented manifolds, the local signs
at transverse zeros agree when the base and fibre identifications preserve orientation there.
When the pieces contain every zero, the sign comparison gives equality of the Euler evaluations
on compact bases.
-/

public noncomputable section

open Bundle CategoryTheory Function Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.VectorBundleOrientation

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
  (s : ∀ x, E x) (t : ∀ x, W x)
  (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
  (ht : Continuous fun y ↦ TotalSpace.mk' G y (t y))
  {U : Opens M} {V : Opens N} (φ : U ≃ₘ^1⟮𝓘(ℝ, X), 𝓘(ℝ, Y)⟯ V)
  (A : ∀ x : U, E x.val ≃L[ℝ] W (φ x).val)
  (h : ∀ x : U, A x (s x.val) = t (φ x).val)
  (hA : Continuous fun p : TotalSpace F ((⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ E) ↦
    TotalSpace.mk' G (φ p.proj).val (A p.proj p.snd))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [T2Space M] [T2Space N]
  [IsManifold 𝓘(ℝ, X) 1 M] [IsManifold 𝓘(ℝ, Y) 1 N] in
include hF h hA in
private theorem sectionLinearization_comp_openDiffeomorph {x : U} (hx : s x.val = 0)
    (hsd : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (s y)) x.val)
    (htd : MDifferentiableAt 𝓘(ℝ, Y) (𝓘(ℝ, Y).prod 𝓘(ℝ, G))
      (fun y ↦ TotalSpace.mk' G y (t y)) (φ x).val) :
    (sectionLinearization (F := G) 𝓘(ℝ, Y) id t (φ x).val).comp
      (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Y) (Subtype.val ∘ φ) x) =
      (A x : E x.val →L[ℝ] W (φ x).val).comp
        ((sectionLinearization (F := F) 𝓘(ℝ, X) id s x.val).comp
          (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) Subtype.val x)) := by
  let : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let b : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  let c : C(U, N) := ⟨Subtype.val ∘ φ, continuous_subtypeVal.comp φ.continuous⟩
  have hb : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, X) b x :=
    (contMDiff_subtypeVal (n := 1) x).mdifferentiableAt one_ne_zero
  have hc : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, Y) c x :=
    ((contMDiff_subtypeVal (n := 1)).comp φ.contMDiff).mdifferentiableAt one_ne_zero
  have hsc := (mdifferentiableAt_totalSpace_iff 𝓘(ℝ, X) _ |>.1 hsd).2
  have htc := (mdifferentiableAt_totalSpace_iff 𝓘(ℝ, Y) _ |>.1 htd).2
  have hsb : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (b y) (s (b y))) x :=
    hsd.comp x hb
  have hA₀ : ContMDiff (𝓘(ℝ, X).prod 𝓘(ℝ, F)) (𝓘(ℝ, Y).prod 𝓘(ℝ, G)) 0
      (fun p : TotalSpace F (b *ᵖ E) ↦ TotalSpace.mk' G (c p.proj) (A p.proj p.snd)) :=
    contMDiff_zero_iff.mpr hA
  have hlin := sectionLinearization_fiberMap_of_eq_zero b c
    (fun y ↦ (A y : E y.val →L[ℝ] W (φ y).val)) (fun _ ↦ hA₀ _) h hsb hx
  -- Unfolding the continuous base maps and the identity gives the dependent section types
  -- expected by the composition rule.
  change sectionLinearization (F := G) 𝓘(ℝ, X) (id ∘ c) (fun y ↦ t (c y)) x =
    (A x : E x.val →L[ℝ] W (φ x).val).comp
      (sectionLinearization (F := F) 𝓘(ℝ, X) (id ∘ b) (fun y ↦ s (b y)) x) at hlin
  rw [sectionLinearization_comp hc htc, sectionLinearization_comp hb hsc] at hlin
  exact hlin

include h hA in
/-- Transverse zeros that correspond under an orientation-preserving diffeomorphism of
open pieces and a continuous orientation-preserving bundle equivalence have the same local
sign. Transversality at the second zero follows from the linearization comparison. -/
theorem sectionIndex_eq_of_openDiffeomorph {x : U}
    (hφ : Manifold.Orientation.IsOrientationPreservingAt (oM.restrict U) (oN.restrict V) φ x)
    (hAo : (oE x.val).map _ (A x).toLinearEquiv = oW (φ x).val)
    (hx : s x.val = 0)
    (hsd : MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F y (s y)) x.val)
    (htd : MDifferentiableAt 𝓘(ℝ, Y) (𝓘(ℝ, Y).prod 𝓘(ℝ, G))
      (fun y ↦ TotalSpace.mk' G y (t y)) (φ x).val)
    (hreg : Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id s x.val)) :
    oE.sectionIndex hF (oM.toHomologicalOrientation hX) hs x.val =
      oW.sectionIndex hG (oN.toHomologicalOrientation hY) ht (φ x).val := by
  let e := tangentSpaceOpenEquiv (I := 𝓘(ℝ, X)) x
  have he : (e : TangentSpace 𝓘(ℝ, X) x →L[ℝ] TangentSpace 𝓘(ℝ, X) x.val) =
      mfderiv 𝓘(ℝ, X) 𝓘(ℝ, X) Subtype.val x := (mfderiv_subtype_val x).symm
  have hoe := oM.map_orientationAt_restrict U x
  obtain ⟨f, hf, hof⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff ..).mp
    ((oN.isOrientationPreservingAt_restrict V (φ x)).comp hφ)
  have hcomp := sectionLinearization_comp_openDiffeomorph hF s t φ A h hA hx hsd htd
  rw [← he, ← hf] at hcomp
  let D : TangentSpace 𝓘(ℝ, X) x.val ≃L[ℝ] TangentSpace 𝓘(ℝ, Y) (φ x).val := e.symm.trans f
  have hD : (oM.orientationAt x.val).map _ D.toLinearEquiv = oN.orientationAt (φ x).val := by
    simp only [D, ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans,
      ContinuousLinearEquiv.toLinearEquiv_symm]
    rw [← hoe, _root_.Orientation.map_symm_map]
    simpa only [Function.comp_apply] using hof
  have hlin := congrArg (fun L : TangentSpace 𝓘(ℝ, X) x →L[ℝ] W (φ x).val ↦
    L.comp (e.symm : TangentSpace 𝓘(ℝ, X) x.val →L[ℝ] TangentSpace 𝓘(ℝ, X) x)) hcomp
  simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm,
    ContinuousLinearMap.comp_id] at hlin
  rw [ContinuousLinearEquiv.comp_coe] at hlin
  have hy : t (φ x).val = 0 := by rw [← h x, hx, map_zero]
  exact sectionIndex_eq_of_linearization_comp_eq hX hY hF hG oM oN oE oW s t hs ht
    D (A x) hD hAo hlin hx hy hsd htd hreg

variable (hsd : ∀ x, s x = 0 → MDifferentiableAt 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F))
    (fun y ↦ TotalSpace.mk' F y (s y)) x)
  (htd : ∀ y, t y = 0 → MDifferentiableAt 𝓘(ℝ, Y) (𝓘(ℝ, Y).prod 𝓘(ℝ, G))
    (fun x ↦ TotalSpace.mk' G x (t x)) y)

include h hA hsd htd in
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
        oE.sectionIndex hF (oM.toHomologicalOrientation hX) hs z =
      ∑ z ∈ hZ'.toFinset,
        oW.sectionIndex hG (oN.toHomologicalOrientation hY) ht z := by
  let : Fintype {x | s x = 0} := hZ.fintype
  let : Fintype {x | t x = 0} := hZ'.fintype
  rw [Finset.sum_subtype _ (fun _ ↦ hZ.mem_toFinset),
    Finset.sum_subtype _ (fun _ ↦ hZ'.mem_toFinset)]
  apply Fintype.sum_equiv (sectionZeroEquivOfEquiv φ.toEquiv
      (sectionZero_iff_of_fiberEquiv φ.toEquiv (fun x ↦ (A x).toLinearEquiv) h) hU hV)
  intro z
  let x : U := ⟨z.val, hU z.val z.property⟩
  have hy : t (φ x).val = 0 := by rw [← h x, z.property, map_zero]
  have hidx := sectionIndex_eq_of_openDiffeomorph hX hY hF hG oM oN oE oW s t hs ht φ A h hA
    (hφ x z.property) (hAo x z.property) z.property (hsd z.val z.property) (htd _ hy)
    (hreg z.val z.property)
  simpa only [sectionZeroEquivOfEquiv_apply_coe, x, Diffeomorph.coe_toEquiv] using hidx

include h hA hs ht hsd htd in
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
  let e := sectionZeroEquivOfEquiv φ.toEquiv
    (sectionZero_iff_of_fiberEquiv φ.toEquiv (fun x ↦ (A x).toLinearEquiv) h) hU hV
  have : Finite {x | s x = 0} := hZ.to_subtype
  let : Finite {x | t x = 0} := Finite.of_equiv _ e
  have hZ' : {x | t x = 0}.Finite := Set.toFinite _
  rw [evalFundamentalClass_eulerClass_eq_sum_sectionIndex oE hF _ hs hX hZ,
    evalFundamentalClass_eulerClass_eq_sum_sectionIndex oW hG _ ht hY hZ']
  exact sum_sectionIndex_eq_of_openDiffeomorph hX hY hF hG oM oN oE oW s t hs ht φ A h hA
    hsd htd hφ hAo hU hV hreg hZ hZ'

end TauCeti.VectorBundleOrientation
