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
# Totally geodesic hypersurfaces in punctured Euclidean space

A connected hypersurface with vanishing second fundamental form and a global unit normal lies in
an affine hyperplane. If it has dimension greater than one and its image is relatively closed in
the punctured ambient space, it fills the hyperplane away from the puncture. The case used for
minimal surfaces is that of surfaces in Euclidean three-space. The filling step,
`TauCeti.range_eq_punctured_affineSubspace_of_sub_mem`, holds for any boundaryless `C¹`
immersion into an affine subspace of matching finite dimension greater than one in a real
normed space.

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

section General

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ F H} [IsManifold I 1 M] {f : M → E}

/-- A boundaryless `C¹` immersion contained in an affine subspace of the same dimension,
greater than one, and avoiding the origin fills that affine subspace away from the origin if
its image is closed in the punctured ambient space. -/
theorem range_eq_punctured_affineSubspace_of_sub_mem [I.Boundaryless]
    (hf : ContMDiff I 𝓘(ℝ, E) 1 f) (hinjF : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) f x))
    {K : Submodule ℝ E} (hdim : finrank ℝ F = finrank ℝ K) (hK₁ : 1 < finrank ℝ K)
    (p : M) (hK : ∀ x, f x - f p ∈ K) (hpuncture : ∀ x, f x ∈ ({0}ᶜ : Set E))
    (hclosed : IsClosed (range (Set.codRestrict f _ hpuncture))) :
    range f = {y : E | y ≠ 0 ∧ y - f p ∈ K} := by
  have : FiniteDimensional ℝ K := .of_finrank_pos (zero_lt_one.trans hK₁)
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
  let g : M → K := fun x ↦ P (f x - f p)
  have hcoe (x : M) : (g x : E) = f x - f p := congrArg Subtype.val (hP ⟨f x - f p, hK x⟩)
  have hg : ContMDiff I 𝓘(ℝ, K) 1 g := P.contMDiff.comp (hf.sub contMDiff_const)
  have hopen := hg.isOpen_range_submodule_of_injective_mfderiv hcoe hinjF hdim le_rfl
  let U : Set K := {v | f p + (v : E) ≠ 0}
  let toAmbient : U → ({0}ᶜ : Set E) := fun v ↦ ⟨f p + (v.val : E), v.property⟩
  have hcont : Continuous toAmbient :=
    (continuous_const.add (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have heq : toAmbient ⁻¹' range (Set.codRestrict f _ hpuncture) = Subtype.val ⁻¹' range g := by
    ext v
    simp only [toAmbient, mem_preimage, mem_range, Subtype.ext_iff, val_codRestrict_apply, hcoe,
      sub_eq_iff_eq_add, add_comm]
  have hrank : 1 < Module.rank ℝ K := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hK₁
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

end General

section Hypersurface

variable {E F H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ F H} [IsManifold I 2 M] {f ν : M → E}

local notation "J" => 𝓘(ℝ, E)
local notation "∇₀" => leviCivitaConnection J E

/-- A connected boundaryless hypersurface of dimension greater than one with vanishing second
fundamental form, a global unit normal, and closed image in the punctured ambient space fills its
affine tangent hyperplane away from the puncture. -/
theorem range_eq_punctured_affineHyperplane_of_secondFundamentalFormAt_eq_zero
    [I.Boundaryless] [PreconnectedSpace M]
    (hdim : finrank ℝ E = finrank ℝ F + 1) (hF : 1 < finrank ℝ F)
    (hf : ContMDiff I J 2 f) (hinj : ∀ x, Injective (mfderiv I J f x))
    (hν : MDifferentiable I J ν) (hu : ∀ x, ‖ν x‖ = 1)
    (hn : ∀ x, (ν x : TangentSpace J (f x)) ∈ orthogonalNormalSpace I J f x)
    (hflat : ∀ x (v w : TangentSpace I x),
      immersionSecondFundamentalFormAt (I := I) ∇₀ f x v w = 0) (p : M)
    (hpuncture : ∀ x, f x ∈ ({0}ᶜ : Set E))
    (hclosed : IsClosed (range (Set.codRestrict f _ hpuncture))) :
    range f = {y : E | y ≠ 0 ∧ y - f p ∈ (ℝ ∙ ν p)ᗮ} := by
  have hn₀ : ν p ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have : Fact (finrank ℝ E = finrank ℝ F + 1) := ⟨hdim⟩
  have hK : finrank ℝ (ℝ ∙ ν p)ᗮ = finrank ℝ F := Submodule.finrank_orthogonal_span_singleton hn₀
  exact range_eq_punctured_affineSubspace_of_sub_mem (hf.of_le (by norm_num)) hinj hK.symm
    (hK.symm ▸ hF) p
    (sub_mem_orthogonal_of_secondFundamentalFormAt_eq_zero hdim hf hinj hν hu hn hflat p)
    hpuncture hclosed

end Hypersurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "J" => 𝓘(ℝ, ℝ³)
local notation "∇₀" => leviCivitaConnection J ℝ³

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ² H} [IsManifold I 2 M] {f ν : M → ℝ³}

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
    range f = {y : ℝ³ | y ≠ 0 ∧ y - f p ∈ (ℝ ∙ ν p)ᗮ} :=
  range_eq_punctured_affineHyperplane_of_secondFundamentalFormAt_eq_zero (by simp) (by simp)
    hf hinj hν hu hn hflat p hpuncture hclosed

end TauCeti
