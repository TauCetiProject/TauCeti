/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Circle

/-!
# Conjugate connections on circle bundles

Let `P` be a smooth principal `G`-bundle over `B`, and let `Q` and `Q'` be circle bundles receiving
maps of fibres `f : P → Q` and `f' : P → Q'` equivariant along characters `φ, φ' : G → U(1)` with
opposite differentials, `dφ' = -dφ`. For instance, `φ' = conj ∘ φ`, or `φ` is the determinant of
`Spinᶜ(n)` and `φ'` its composite with charge conjugation. A connection form `A'` on `Q'` is
*conjugate* to a connection form `A` on `Q` when

`f'^* A' = -f^* A`.

This is conjugation of connections on a Hermitian line bundle, written on the bundle `P` which maps
to both circle bundles, so that no identification of `Q'` with the conjugate of `Q` is needed.

Each `A` has exactly one conjugate. A connection form `A₀` on `P` has pushforwards `f_* A₀` and
`f'_* A₀`, which are conjugate, and `A = f_* A₀ + π^* a` for a `u(1)`-valued one-form `a` on `B`;
the conjugate of `A` is `f'_* A₀ - π^* a`. Its curvature is `F_{A'} = -F_A`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.eq_of_mpullback_fiberwiseMap_eq`: a connection form is
  determined by its pullback along a map of fibres.
* `TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_isConnectionForm_mpullback_eq_neg`:
  existence and uniqueness of the conjugate connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_add_mpullback_proj_neg_eq_neg`: conjugation
  reverses translations by forms on the base.
* `TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature_eq_neg_of_mpullback_eq_neg`:
  conjugation negates the curvature.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Volume I, Interscience, 1963,
  Chapter II, §6 (pushforward of connections along homomorphisms of bundles).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §6.8.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj proj_fiberwiseMap)

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)]
  {Q' : B → Type*} [TopologicalSpace (TotalSpace Circle Q')] [∀ b, TopologicalSpace (Q' b)]
  [FiberBundle Circle Q'] [∀ b, MulAction Circleᵐᵒᵖ (Q' b)] [PrincipalBundle Circle Q']
  [ContMDiffFiberBundle ∞ Circle Q' IB (𝓡 1)]
  {f : ∀ b, P b → Q b} {f' : ∀ b, P b → Q' b}
  {hf : ContMDiff (IB.prod IG) (IB.prod (𝓡 1)) ∞ (fiberwiseMap (F := G) (F' := Circle) f)}
  {hf' : ContMDiff (IB.prod IG) (IB.prod (𝓡 1)) ∞ (fiberwiseMap (F := G) (F' := Circle) f')}
  {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q) (EuclideanSpace ℝ (Fin 1)) 1}
  {A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q') (EuclideanSpace ℝ (Fin 1)) 1}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A connection form is determined by its pullback along a map of fibres.** -/
theorem eq_of_mpullback_fiberwiseMap_eq {H : Type*}
    {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
    [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
    {R : B → Type*} [TopologicalSpace (TotalSpace H R)] [∀ b, TopologicalSpace (R b)]
    [FiberBundle H R] [∀ b, MulAction Hᵐᵒᵖ (R b)] [PrincipalBundle H R]
    [ContMDiffFiberBundle ∞ H R IB IH] {g : ∀ b, P b → R b}
    {η η' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H R) EH 1}
    (hη : IsConnectionForm η) (hη' : IsConnectionForm η')
    (hg : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) g))
    (h : SmoothForm.mpullback _ hg η = SmoothForm.mpullback _ hg η') : η = η' := by
  refine sub_eq_zero.1 ((hη.isAdTensorialForm_sub hη').eq_of_mpullback_fiberwiseMap_eq .zero hg ?_)
  rw [map_sub, h, sub_self, map_zero]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Circleᵐᵒᵖ (Q b)]
  [PrincipalBundle Circle Q] in
/-- The pullback to `P` of `π^* a`, for a form `a` on the base, along a map of fibres `f`. -/
private theorem mpullback_fiberwiseMap_mpullback_proj {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (a : SmoothForm IB B F k) :
    SmoothForm.mpullback _ hf
        (SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle Q IB (𝓡 1)) a) =
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a := by
  rw [SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext fun x ↦ proj_fiberwiseMap f x) _

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Circleᵐᵒᵖ (Q b)]
  [PrincipalBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q' b)] [PrincipalBundle Circle Q'] in
/-- **Conjugation reverses translations.** If `A'` is conjugate to `A`, `f'^* A' = -f^* A`, then
`A' - π^* a` is conjugate to `A + π^* a`, for a `u(1)`-valued one-form `a` on the base. -/
theorem mpullback_add_mpullback_proj_neg_eq_neg
    (h : SmoothForm.mpullback _ hf' A' = -SmoothForm.mpullback _ hf A)
    (a : SmoothForm IB B (EuclideanSpace ℝ (Fin 1)) 1) :
    SmoothForm.mpullback _ hf' (A' +
        SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle Q' IB (𝓡 1)) (-a)) =
      -SmoothForm.mpullback _ hf (A +
        SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle Q IB (𝓡 1)) a) := by
  rw [map_add, map_add, h, mpullback_fiberwiseMap_mpullback_proj,
    mpullback_fiberwiseMap_mpullback_proj, map_neg, neg_add]

/-- **Existence and uniqueness of the conjugate connection.** Let `f : P → Q` and `f' : P → Q'` be
maps of fibres from a principal `G`-bundle to circle bundles, equivariant along characters `φ` and
`φ'` with `dφ' = -dφ`. For a connection form `A` on `Q` there is exactly one connection form `A'` on
`Q'` with `f'^* A' = -f^* A`. -/
theorem existsUnique_isConnectionForm_mpullback_eq_neg [IB.Boundaryless] [FiniteDimensional ℝ EB]
    [T2Space B] [SigmaCompactSpace B] (hA : IsConnectionForm A) {φ φ' : G →* Circle}
    (hφ : ContMDiff IG (𝓡 1) ∞ φ) (hφ' : ContMDiff IG (𝓡 1) ∞ φ')
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hfφ' : ∀ b (p : P b) (g : G), f' b (op g • p) = op (φ' g) • f' b p)
    (hφφ' : φ'.groupLieAlgebraMap IG (𝓡 1) = -φ.groupLieAlgebraMap IG (𝓡 1)) :
    ∃! A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle Q') (EuclideanSpace ℝ (Fin 1)) 1,
      IsConnectionForm A' ∧ SmoothForm.mpullback _ hf' A' = -SmoothForm.mpullback _ hf A := by
  obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := IB) (IG := IG) (G := G) (P := P)
  have h₀ := hA₀.mpullback_pushforwardForm (hf := hf) hφ hfφ
  have h₀' := hA₀.mpullback_pushforwardForm (hf := hf') hφ' hfφ'
  obtain ⟨a, ha, -⟩ := (hA₀.pushforwardForm (hf := hf) hφ hfφ).existsUnique_eq_add_mpullback_proj hA
  -- The pushforwards of `A₀` are conjugate, and `A = f_* A₀ + π^* a`, so `f'_* A₀ - π^* a` is
  -- conjugate to `A`.
  have hA₀' := (hA₀.pushforwardForm (hf := hf') hφ' hfφ').add_mpullback_proj (-a)
  have hpull := mpullback_add_mpullback_proj_neg_eq_neg (hf := hf) (hf' := hf') (h₀'.trans <| by
    rw [h₀, hφφ']
    exact LinearMap.congr_fun (SmoothForm.mapCoeff_neg_left (F := EG)
      (G := EuclideanSpace ℝ (Fin 1)) (φ.groupLieAlgebraMap IG (𝓡 1))) A₀) a
  rw [← ha] at hpull
  exact ⟨_, ⟨hA₀', hpull⟩, fun A'' ⟨hA'', h''⟩ ↦
    hA''.eq_of_mpullback_fiberwiseMap_eq hA₀' hf' (h''.trans hpull.symm)⟩

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **Conjugation negates the curvature.** If `f'^* A' = -f^* A` for maps of fibres from one bundle
`P` to the circle bundles of `A` and `A'`, then `F_{A'} = -F_A`, as real two-forms on the base. -/
theorem circleCurvature_eq_neg_of_mpullback_eq_neg [IB.Boundaryless]
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (h : SmoothForm.mpullback _ hf' A' = -SmoothForm.mpullback _ hf A) :
    hA'.circleCurvature = -hA.circleCurvature := by
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG
  refine SmoothForm.mpullback_injective_of_surjective hsub.contMDiff
    (ManifoldTotalSpace.proj_surjective G P) (hsub.surjective_mfderiv (by simp)) ?_
  rw [map_neg, ← mpullback_fiberwiseMap_mpullback_proj (hf := hf) hA.circleCurvature,
    ← mpullback_fiberwiseMap_mpullback_proj (hf := hf') hA'.circleCurvature,
    circleCurvature_def, circleCurvature_def,
    mpullback_proj_curvaturePairing_eq_mextDerivₗ, mpullback_proj_curvaturePairing_eq_mextDerivₗ,
    ← SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mpullback_mapCoeff, SmoothForm.mpullback_mapCoeff, h, map_neg, map_neg]

end TauCeti.PrincipalBundle.IsConnectionForm
