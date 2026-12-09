/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Submodule
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.TotallyGeodesic

/-!
# Totally geodesic surfaces in punctured Euclidean three-space

A connected surface with vanishing second fundamental form and a global unit normal lies in
an affine plane. If its image is relatively closed in punctured Euclidean space, it fills
the plane away from the puncture.

Adapted from Riccardo Brasca's flat-leaf argument in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/tree/ee03acc80c133c04557e005c9b7eaf11997056e5),
using Tau Ceti's native second fundamental form.

## References

* O. Chodosh, *Introduction to Minimal Surfaces*, §32.
-/

public section

open Bundle CovariantDerivative Function Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "J" => 𝓘(ℝ, ℝ³)
local notation "∇₀" => leviCivitaConnection J ℝ³

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ² H} [IsManifold I 2 M] {f ν : M → ℝ³}

/-- A boundaryless immersed surface contained in an affine plane and avoiding the origin
fills that plane away from the origin if its image is closed in punctured Euclidean
three-space. -/
theorem range_eq_punctured_affinePlane_of_sub_mem [I.Boundaryless]
    (hf : ContMDiff I J 2 f) (hinjF : ∀ x, Injective (mfderiv I J f x))
    {n : ℝ³} (hn : n ≠ 0) (p : M) (hK : ∀ x, f x - f p ∈ (ℝ ∙ n)ᗮ)
    (hpuncture : ∀ x, f x ∈ ({0}ᶜ : Set ℝ³))
    (hclosed : IsClosed (range (Set.codRestrict f _ hpuncture))) :
    range f = {y : ℝ³ | y ≠ 0 ∧ y - f p ∈ (ℝ ∙ n)ᗮ} := by
  let K : Submodule ℝ ℝ³ := (ℝ ∙ n)ᗮ
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
  let g : M → K := fun x ↦ K.orthogonalProjectionOnto (f x - f p)
  have hcoe (x : M) : (g x : ℝ³) = f x - f p :=
    congrArg Subtype.val
      (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f x - f p, hK x⟩)
  have hg : ContMDiff I 𝓘(ℝ, K) 2 g :=
    K.orthogonalProjectionOnto.contMDiff.comp (hf.sub contMDiff_const)
  have hdim : finrank ℝ ℝ² = finrank ℝ K := by
    rw [finrank_euclideanSpace_fin]
    exact (Submodule.finrank_orthogonal_span_singleton hn : finrank ℝ K = 2).symm
  have hopen := hg.isOpen_range_submodule_of_injective_mfderiv hcoe hinjF hdim (by norm_num)
  let U : Set K := {v | f p + (v : ℝ³) ≠ 0}
  let toAmbient : U → ({0}ᶜ : Set ℝ³) := fun v ↦ ⟨f p + (v.val : ℝ³), v.property⟩
  have hcont : Continuous toAmbient :=
    (continuous_const.add (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have heq : toAmbient ⁻¹' range (Set.codRestrict f _ hpuncture) = Subtype.val ⁻¹' range g := by
    ext v
    simp only [toAmbient, mem_preimage, mem_range, Subtype.ext_iff, val_codRestrict_apply, hcoe,
      sub_eq_iff_eq_add, add_comm]
  have hrank : 1 < Module.rank ℝ K := by
    rw [← Module.finrank_eq_rank, ← hdim, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.mp (K.isPreconnected_setOf_add_coe_ne_zero hrank (f p))
  have hclopen : IsClopen (Subtype.val ⁻¹' range g : Set U) :=
    ⟨heq ▸ hclosed.preimage hcont, hopen.preimage continuous_subtypeVal⟩
  have hnonempty : (Subtype.val ⁻¹' range g : Set U).Nonempty := by
    have hp : g p ∈ U := by
      simp only [U, mem_ofPred_eq]
      rw [hcoe, add_sub_cancel]
      exact hpuncture p
    exact ⟨⟨g p, hp⟩, mem_range_self p⟩
  have hall := (isClopen_iff.mp hclopen).resolve_left hnonempty.ne_empty
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨hpuncture x, hK x⟩
  · rintro ⟨hy, hyK⟩
    let v : K := ⟨y - f p, hyK⟩
    have hv : v ∈ U := by
      simp only [U, mem_ofPred_eq, v]
      rwa [add_sub_cancel]
    obtain ⟨x, hx⟩ : (⟨v, hv⟩ : U) ∈ (Subtype.val ⁻¹' range g : Set U) :=
      hall ▸ mem_univ _
    refine ⟨x, ?_⟩
    have hh := congrArg Subtype.val hx
    rw [hcoe] at hh
    exact sub_left_inj.mp hh

/-- A connected boundaryless surface with vanishing second fundamental form, a global unit
normal, and closed image in punctured Euclidean three-space fills its affine tangent plane
away from the puncture. -/
theorem range_eq_punctured_affinePlane_of_secondFundamentalFormAt_eq_zero
    [I.Boundaryless] [PreconnectedSpace M]
    (hf : ContMDiff I J 2 f) (hinj : ∀ x, Injective (mfderiv I J f x))
    (hν : MDifferentiable I J ν) (hu : ∀ x, ‖ν x‖ = 1)
    (hn : ∀ x, (ν x : TangentSpace J (f x)) ∈ orthogonalNormalSpace I J f x)
    (hflat : ∀ x (v w : TangentSpace I x),
      immersionSecondFundamentalFormAt (I := I) ∇₀ f x v w = 0) (p : M)
    (hpuncture : ∀ x, f x ∈ ({0}ᶜ : Set ℝ³))
    (hclosed : IsClosed (range (Set.codRestrict f _ hpuncture))) :
    range f = {y : ℝ³ | y ≠ 0 ∧ y - f p ∈ (ℝ ∙ ν p)ᗮ} := by
  have hn₀ : ν p ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  exact range_eq_punctured_affinePlane_of_sub_mem hf hinj hn₀ p
    (sub_mem_orthogonal_of_secondFundamentalFormAt_eq_zero hf hinj hν hu hn hflat p)
    hpuncture hclosed

end TauCeti
