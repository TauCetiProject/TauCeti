/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.ContMDiff.FaceJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Pi
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Geometry.Manifold.ContMDiff.PartialDeriv
import TauCeti.Geometry.Manifold.VectorBundle.LocallyFiniteCoordinates
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Basic

/-!
# Tangent endomorphisms with prescribed jets along coordinate faces

Let `b : Y → M` be a smooth map from a σ-compact Hausdorff manifold `Y` without boundary to a
σ-compact Hausdorff manifold `M`, and let `ι` be a finite type. This file solves the problem of
prescribing normal derivatives of all orders along coordinate faces `{(t, y) | t i = c}` for smooth
families, parametrized by `t : ι → ℝ`, of sections of the tangent endomorphism bundle `End(TM)`
along `b`. For functions with values in a fixed vector space this is
`TauCeti.FaceJetsCompatible.exists_contMDiff_hasFaceJets_eqOn`.

For fixed `y` the endomorphisms act on the single space `T_{b y} M`, so normal derivatives make
sense without a connection. Since `TangentSpace I x` is by definition the model space `E`, they are
the iterated derivatives of a function with values in `E →L[ℝ] E`. In a varying point `y`, however,
such a function is not smooth when the section is: smoothness is that of the section of the bundle.
Accordingly the prescribed derivatives at each face are required to be those of some smooth family
of sections, rather than to be smooth functions into `E →L[ℝ] E`.

## Main results

* `TauCeti.FaceJetsCompatible.exists_contMDiff_tangentEndomorphism_hasFaceJets_eqOn`: normal
  derivatives which are realized at each face separately, and are compatible where two faces meet,
  are the normal derivatives of one smooth family; this family can also be prescribed over a closed
  subset of `Y`.

## Implementation notes

The problem is linear. In the locally finite coordinates
`Bundle.exists_locallyFinite_contMDiff_coordinates` of `End(TM)` it becomes a family of problems for
functions with values in `E →L[ℝ] E`, which are solved separately and reassembled.
-/

public section

open Bundle Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Coordinates

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- Locally finite global coordinates on `End(TM)`, with every fibre written as `E →L[ℝ] E`, which
it is by definition. -/
private theorem exists_endomorphism_coordinates :
    ∃ (L R : M → M → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)),
      (∀ i, ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] E)) 𝓘(ℝ, E →L[ℝ] E) ∞
        fun p : TotalSpace (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) ↦
          L i p.proj p.snd) ∧
      (∀ i, ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] E)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        fun p : M × (E →L[ℝ] E) ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.1 (R i p.1 p.2)) ∧
      LocallyFinite (fun i ↦ {x | L i x ≠ 0}) ∧ LocallyFinite (fun i ↦ {x | R i x ≠ 0}) ∧
      ∀ x (v : E →L[ℝ] E), ∑ᶠ i, R i x (L i x v) = v :=
  exists_locallyFinite_contMDiff_coordinates I (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)

end Coordinates

variable {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]

variable [IY.Boundaryless] [IsManifold IY ∞ Y] [FiniteDimensional ℝ EY] [T2Space Y]
  [SigmaCompactSpace Y] {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set (ι × ℝ)}
  {A U : Set Y}

/-- **Solution for one coordinate.** Let `a` be compatible face jets, given at each face `φ` by a
function `K φ`. If the linear images `L y (K φ (t, y))` and `L y (g (t, y))` are smooth, there is a
smooth function with face jets `L y (a φ m (t, y))`, equal to `L y (g (t, y))` over `A`. The
functions `K φ` and `g` themselves are only assumed to be smooth in `t`. -/
private theorem FaceJetsCompatible.exists_contMDiff_hasFaceJets_clm_apply {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {a : ι × ℝ → ℕ → (ι → ℝ) × Y → F} (hS : S.Finite)
    (h : FaceJetsCompatible S a) (L : Y → F →L[ℝ] G) {K : ι × ℝ → (ι → ℝ) × Y → F}
    (hKt : ∀ φ ∈ S, ∀ y, ContDiff ℝ ∞ fun t ↦ K φ (t, y))
    (hLK : ∀ φ ∈ S, ContMDiff (𝓘(ℝ, ι → ℝ).prod IY) 𝓘(ℝ, G) ∞ fun p ↦ L p.2 (K φ p))
    (hKa : ∀ φ ∈ S, HasFaceJets {φ} a (K φ))
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) {g : (ι → ℝ) × Y → F}
    (hgt : ∀ y, ContDiff ℝ ∞ fun t ↦ g (t, y))
    (hLg : ContMDiff (𝓘(ℝ, ι → ℝ).prod IY) 𝓘(ℝ, G) ∞ fun p ↦ L p.2 (g p))
    (hga : ∀ φ ∈ S, ∀ (m : ℕ) (t : ι → ℝ), ∀ y ∈ U, t φ.1 = φ.2 →
      iteratedDeriv m (fun s ↦ g (update t φ.1 s, y)) φ.2 = a φ m (t, y)) :
    ∃ f : (ι → ℝ) × Y → G, ContMDiff (𝓘(ℝ, ι → ℝ).prod IY) 𝓘(ℝ, G) ∞ f ∧
      HasFaceJets S (fun φ m p ↦ L p.2 (a φ m p)) f ∧
      ∀ t, ∀ y ∈ A, f (t, y) = L y (g (t, y)) := by
  -- The jets of `L (K φ)` are smooth, and at the face `φ` they are the images of the data.
  let c (φ : ι × ℝ) (m : ℕ) (p : (ι → ℝ) × Y) : G :=
    iteratedDeriv m (fun s ↦ L p.2 (K φ (update p.1 φ.1 s, p.2))) φ.2
  have hcK (φ) (hφ : φ ∈ S) (m p) :
      c φ m p = L p.2 (iteratedDeriv m (fun s ↦ K φ (update p.1 φ.1 s, p.2)) φ.2) :=
    (L p.2).iteratedDeriv_comp_left ((hKt φ hφ p.2).contDiffAt_comp_update φ.1 p.1
      (by exact_mod_cast le_top) φ.2) le_rfl
  have hca (φ) (hφ : φ ∈ S) (m t y) (ht : t φ.1 = φ.2) : c φ m (t, y) = L y (a φ m (t, y)) := by
    rw [hcK φ hφ, hasFaceJets_iff.1 (hKa φ hφ) φ rfl m t y ht]
  have hcomp : FaceJetsCompatible S c := by
    have h' : FaceJetsCompatible S fun φ m p ↦
        iteratedDeriv m (fun s ↦ K φ (update p.1 φ.1 s, p.2)) φ.2 :=
      h.congr fun φ hφ m t y ht ↦ (hasFaceJets_iff.1 (hKa φ hφ) φ rfl m t y ht).symm
    refine (h'.clm_apply (fun φ hφ m y ↦ ?_) L).congr fun φ hφ m t y _ ↦ (hcK φ hφ m (t, y)).symm
    -- At fixed `y`, the normal derivatives are smooth in the parameters.
    have := contMDiff_iteratedDeriv_update (𝕜 := ℝ) (n := ∞) m (I := 𝓘(ℝ))
      (f := fun p : (ι → ℝ) × ℝ ↦ K φ (p.1, y))
      ((hKt φ hφ y).contMDiff.comp contMDiff_fst) φ.1 φ.2
    exact (this.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))).contDiff
  obtain ⟨f, hf, hfc, hfg⟩ := hcomp.exists_contMDiff_hasFaceJets_eqOn hS
    (fun φ hφ m ↦ contMDiff_iteratedDeriv_update m ((hLK φ hφ).of_le (by simp)) φ.1 φ.2)
    hA hU hAU hLg fun φ hφ m t y hy ht ↦ by
      rw [hca φ hφ m t y ht, ← hga φ hφ m t y hy ht]
      exact (L y).iteratedDeriv_comp_left ((hgt y).contDiffAt_comp_update φ.1 t
        (by exact_mod_cast le_top) φ.2) le_rfl
  exact ⟨f, hf, hfc.congr hca, hfg⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  {a : ι × ℝ → ℕ → (ι → ℝ) × Y → E →L[ℝ] E} {b : Y → M}

/-- **Tangent endomorphisms with prescribed corner jets.** Let `a φ m` be prescribed as normal
derivatives of order `m` at finitely many coordinate faces `φ` of `(ι → ℝ) × Y`, for families of
endomorphisms of the tangent spaces `T_{b y} M` along a smooth map `b : Y → M`. Suppose that they
are compatible to all orders where two faces meet, and that at each face `φ` separately they are the
normal derivatives of a smooth family `K φ`. Let `g` be a smooth family which already has the
prescribed derivatives over a neighbourhood `U` of a closed set `A ⊆ Y`. Then there is a smooth
family with all the prescribed derivatives which is equal to `g` over `A`. -/
theorem FaceJetsCompatible.exists_contMDiff_tangentEndomorphism_hasFaceJets_eqOn (hS : S.Finite)
    (h : FaceJetsCompatible S a) (hb : ContMDiff IY I ∞ b)
    {K : ι × ℝ → (ι → ℝ) × Y → E →L[ℝ] E}
    (hK : ∀ φ ∈ S, ContMDiff (𝓘(ℝ, ι → ℝ).prod IY) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun p ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b p.2) (K φ p))
    (hKa : ∀ φ ∈ S, HasFaceJets {φ} a (K φ))
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) {g : (ι → ℝ) × Y → E →L[ℝ] E}
    (hg : ContMDiff (𝓘(ℝ, ι → ℝ).prod IY) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun p ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (b p.2) (g p))
    (hga : ∀ φ ∈ S, ∀ (m : ℕ) (t : ι → ℝ), ∀ y ∈ U, t φ.1 = φ.2 →
      iteratedDeriv m (fun s ↦ g (update t φ.1 s, y)) φ.2 = a φ m (t, y)) :
    ∃ f : (ι → ℝ) × Y → E →L[ℝ] E,
      (ContMDiff (𝓘(ℝ, ι → ℝ).prod IY) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun p ↦
        TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          (b p.2) (f p)) ∧
      HasFaceJets S a f ∧ ∀ t, ∀ y ∈ A, f (t, y) = g (t, y) := by
  obtain ⟨L, R, hL, hR, -, hloc, hRL⟩ := exists_endomorphism_coordinates (I := I) (M := M)
  -- For fixed `y`, the families are smooth in the parameters as maps into `End(E)`.
  have hslice (y : Y) : ContMDiff 𝓘(ℝ, ι → ℝ) (𝓘(ℝ, ι → ℝ).prod IY) ∞
      fun t : ι → ℝ ↦ (t, y) := contMDiff_id.prodMk contMDiff_const
  have hfix {x : M} {f : (ι → ℝ) → E →L[ℝ] E}
      (hf : ContMDiff 𝓘(ℝ, ι → ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun t ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (f t)) : ContDiff ℝ ∞ f :=
    contMDiff_iff_contDiff.1 fun t ↦ Manifold.contMDiffAt_endomorphism_const_iff.1 (hf t)
  -- Solve for each coordinate.
  choose f hf hfa hfg using fun i ↦ h.exists_contMDiff_hasFaceJets_clm_apply (IY := IY) hS
    (fun y ↦ L i (b y))
    (fun φ hφ y ↦ hfix ((hK φ hφ).comp (hslice y)))
    (fun φ hφ ↦ (hL i).comp (hK φ hφ)) hKa hA hU hAU
    (fun y ↦ hfix (hg.comp (hslice y))) ((hL i).comp hg) hga
  -- Reassemble the solution from its coordinates; the sum is locally finite.
  have hsum {B : Finset M} {x : M} (hx : {i | R i x ≠ 0} ⊆ B) (w : M → E →L[ℝ] E) :
      ∑ᶠ i, R i x (w i) = ∑ i ∈ B, R i x (w i) :=
    finsum_eq_sum_of_support_subset _ fun i hi ↦ hx fun h0 ↦ hi (by simp [h0])
  refine ⟨fun p ↦ ∑ᶠ i, R i (b p.2) (f i p), fun p ↦ ?_, hasFaceJets_iff.2 fun φ hφ m t y ht ↦ ?_,
    fun t y hy ↦ by simp only [hfg _ t y hy, hRL]⟩
  · obtain ⟨N, hN, hfin⟩ := hloc (b p.2)
    have hbp : ContMDiff (𝓘(ℝ, ι → ℝ).prod IY) I ∞ fun p : (ι → ℝ) × Y ↦ b p.2 :=
      hb.comp contMDiff_snd
    refine (ContMDiffAt.sum_sectionAlong (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      hfin.toFinset (fun i p ↦ R i (b p.2) (f i p)) hbp.contMDiffAt
      fun i _ ↦ ((hR i).comp (hbp.prodMk (hf i))) p).congr_of_eventuallyEq ?_
    filter_upwards [hbp.continuous.continuousAt hN] with q hq
    exact congrArg (TotalSpace.mk' (E →L[ℝ] E) (b q.2)) (hsum (fun i hi ↦ by
      simpa using ⟨b q.2, hi, hq⟩) fun i ↦ f i q)
  · have hfin := hloc.point_finite (b y)
    have hx : {i | R i (b y) ≠ 0} ⊆ hfin.toFinset := by simp
    have hft (i) := ((hf i).comp (hslice y)).contDiff.contDiffAt_comp_update φ.1 t
      (m := m) (by exact_mod_cast le_top) φ.2
    simp only [hsum hx]
    refine (iteratedDeriv_fun_sum (f := fun i s ↦ R i (b y) (f i (update t φ.1 s, y)))
      fun i _ ↦ (R i (b y)).contDiff.contDiffAt.comp _ (hft i)).trans ?_
    refine (Finset.sum_congr rfl fun i _ ↦ ((R i (b y)).iteratedDeriv_comp_left (hft i)
      le_rfl).trans (congrArg (R i (b y)) (hasFaceJets_iff.1 (hfa i) φ hφ m t y ht))).trans ?_
    rw [← hsum hx, hRL]

end TauCeti
