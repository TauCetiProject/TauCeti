/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WittenLaplacian.Quadratic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm.Coordinates
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Analysis.Calculus.Morse.QuadraticDescent
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.HarmonicOscillator
import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Isometry

/-!
# Local ground states of the Witten Laplacian at a critical point

Let `f` be a smooth function on an oriented Riemannian manifold `M` and `φ : U → M` an isometric
Morse chart, as in `TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Quasimode`, or more
generally an orientation-preserving local Riemannian isometry from an open subset of a Euclidean
space `V`, in which `f` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2`. Let `k` be
its Morse index, the number of negative `aᵢ`. On `V`, the Witten Laplacian of the model annihilates
the Gaussian `e^{-t q} e^{s₀}`, where `q y = ∑ᵢ |aᵢ| ⟨eᵢ, y - p⟩² / 2` and `e^{s₀}` is the constant
wedge of the coframe over `s₀ = {i | aᵢ < 0}`
(`OrthonormalBasis.wittenLaplacian_expSMulEquiv_neg_const_eq_zero`).

This file transplants the Gaussian to `M`, uniformly in `t`: there are one smooth function `g` and
one smooth `k`-form `β` on the whole of `M`, independent of `t`, such that near `φ p` the Witten
Laplacian `Δ_t` annihilates `e^{-t g} β` for every `t ≥ 0`
(`exists_mem_nhds_wittenLaplacian_expSMulEquiv_neg_apply_eq_zero` in the namespace
`TauCeti.IsLocalRiemannianIsometry`). Here `g` vanishes at `φ p` and is positive at the other nearby
points. The form `β` does not vanish on descending directions: if `u` is a map from a
`k`-dimensional space to `M`, differentiable at `0`, with `u 0 = φ p`, along which `f` decreases at
least quadratically near `0`, then the pullback of `β` along `u` is nonzero at `0`. For instance `u`
may be the parametrization of the unstable manifold of the critical point `φ p`, for any
pseudo-gradient of `f`, so the integrals of cut-offs of `e^{-t g} β` over the unstable manifold can
be bounded from below.

## Main results

* `OrthonormalBasis.wittenLaplacian_expSMulEquiv_neg_const_eq_zero`: the Gaussian ground state of
  the quadratic model on a Euclidean space.
* `exists_mem_nhds_wittenLaplacian_expSMulEquiv_neg_apply_eq_zero`, in the namespace
  `TauCeti.IsLocalRiemannianIsometry`: the local ground states at the centre of an isometric Morse
  chart.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle Filter Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k l : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace OrthonormalBasis

open TauCeti

variable (b : OrthonormalBasis ι ℝ V)

/-- **The Gaussian ground state on a Euclidean space.** Let `f` be the quadratic model
`f₀ + ∑ᵢ aᵢ ⟨eᵢ, x - p⟩² / 2`, `g` the function `∑ᵢ |aᵢ| ⟨eᵢ, x - p⟩² / 2`, and `η` the wedge of the
coframe over `{i | aᵢ < 0}`. For `t ≥ 0` the Witten Laplacian of `f` annihilates `e^{-t g} η`. -/
theorem wittenLaplacian_expSMulEquiv_neg_const_eq_zero [Fact (finrank ℝ V = n)]
    (o : _root_.Orientation ℝ V (Fin n)) {a : ι → ℝ} {p : V} {f₀ : ℝ}
    {f g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯}
    (hf : ∀ x, f x = f₀ + diagonalQuadratic a (b.toBasis.equivFunL (x - p)))
    (hg : ∀ x, g x = diagonalQuadratic (fun i ↦ |a i|) (b.toBasis.equivFunL (x - p)))
    {η : V [⋀^Fin k]→L[ℝ] ℝ}
    (hη : b.alternatingFormCoeffs k η = Pi.single (Finset.univ.filter fun i ↦ a i < 0) 1)
    {t : ℝ} (ht : 0 ≤ t) (hkl : k + l = n) :
    wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl
        (expSMulEquiv k g (-t) (SmoothForm.const η)) = 0 := by
  set e := b.toBasis.equivFunL
  set K : ℝ := √(√Real.pi) ^ Fintype.card ι
  have hK : K ≠ 0 := pow_ne_zero _ (by positivity)
  -- It is enough to treat the normalized form, whose coordinate form is the ground state.
  rw [← smul_eq_zero_iff_right (inv_ne_zero hK), ← map_smul]
  refine Subtype.ext (funext fun x ↦ b.alternatingFormCoeffs_injective k ?_)
  have h := b.euclideanWittenLaplacian_alternatingFormCoeffs_model o f t hkl
    (K⁻¹ • expSMulEquiv k g (-t) (SmoothForm.const η)) (e x)
  have hconst (y : V) : (SmoothForm.const η).val y = η := by
    ext v
    rw [SmoothForm.const_apply]
    simp only [NormedSpace.fromTangentSpace_apply]
    -- The two sides differ only by the identification of `TangentSpace 𝓘(ℝ, V) y` with `V`.
    rfl
  have hcoef : (fun z ↦ b.alternatingFormCoeffs k
      ((K⁻¹ • expSMulEquiv k g (-t) (SmoothForm.const η)).val (e.symm z))) =
        fun z ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (z - e p) := by
    funext z
    have hsum : -t * g (e.symm z) = -(t * ∑ i, |a i| * (z - e p) i ^ 2) / 2 := by
      rw [hg, map_sub, ContinuousLinearEquiv.apply_symm_apply, diagonalQuadratic_apply,
        ← Finset.sum_div]
      ring
    have hval : (K⁻¹ • expSMulEquiv k g (-t) (SmoothForm.const η)).val (e.symm z) =
        K⁻¹ • Real.exp (-t * g (e.symm z)) • η := by
      simp only [Submodule.coe_smul, Pi.smul_apply, coe_expSMulEquiv, hconst]
      -- The scalars act on forms on `TangentSpace 𝓘(ℝ, V) (e.symm z)`, which is `V`.
      rfl
    refine (congrArg (b.alternatingFormCoeffs k) hval).trans ?_
    rw [diagonalQuadraticWittenEigenform_zero_apply a ht, ← hsum, ← hη, div_eq_inv_mul, mul_smul,
      ← map_smul, ← map_smul]
  have hfe : (fun z ↦ f (e.symm z)) = fun z ↦ f₀ + diagonalQuadratic a (z - e p) := by
    funext z
    rw [hf, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcoef, hfe, euclideanWittenLaplacian_diagonalQuadraticWittenEigenform_zero_filter_neg_comp_sub
    a (e p) f₀ ht, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm.trans (map_zero _).symm

end OrthonormalBasis

namespace TauCeti

omit [FiniteDimensional ℝ V] in
/-- The pullback of a constant form on a vector space along a map of vector spaces is the constant
form evaluated on the derivative of the map. -/
private theorem mpullback_const_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : W → V) (η : V [⋀^Fin k]→L[ℝ] ℝ) (x : W) (w : Fin k → W) :
    mpullback 𝓘(ℝ, W) 𝓘(ℝ, V) G (SmoothForm.const η).val x w = η fun j ↦ fderiv ℝ G x (w j) := by
  have hd (j : Fin k) : NormedSpace.fromTangentSpace (G x)
      (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, V) G x (w j)) = fderiv ℝ G x (w j) := by
    rw [NormedSpace.fromTangentSpace_apply, mfderiv_eq_fderiv]
    -- `mfderiv_eq_fderiv` identifies the tangent spaces of `W` and `V` with `W` and `V`.
    rfl
  refine (mpullback_apply G (SmoothForm.const η).val x w).trans ?_
  rw [SmoothForm.const_apply]
  simp only [hd]

namespace IsLocalRiemannianIsometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A local isometry from an open subset of a vector space has, near each point, an inverse which
extends to a smooth function on the whole manifold. -/
private theorem exists_contMDiffMap_comp_eq_val [T2Space M] {U : Opens V} {φ : U → M}
    (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ) (p : U) :
    ∃ (G : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (O : Set U), IsOpen O ∧ p ∈ O ∧ ∀ y ∈ O, G (φ y) = y := by
  have hloc := hφ.isLocalDiffeomorph (n := ∞) (by simp) le_rfl p
  obtain ⟨G, hG⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq
    (contMDiff_subtypeVal.comp_contMDiffOn hloc.contMDiffOn_localInverse)
    (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
  have hev : ∀ᶠ y in 𝓝 p, G (φ y) = y := by
    filter_upwards [hφ.contMDiff.continuous.continuousAt.eventually hG,
      hloc.localInverse_eventuallyEq_left] with y hy hy'
    exact hy.trans (congrArg Subtype.val hy')
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hev
  exact ⟨G, O, hOo, hpO, hO⟩

/-- Let `f ∘ φ = F` on `U`, let `G` be an inverse of the isometric chart `φ` on an open set `O`, and
suppose that the Witten Laplacian of `F` on `V` annihilates `e^{-t q} κ`. Then that of `f` on `M`
annihilates `e^{-t (q ∘ G)} G^* κ` on the image of `O`. -/
private theorem wittenLaplacian_expSMulEquiv_neg_mpullback_apply_eq_zero [Fact (finrank ℝ V = n)]
    {U : Opens V} {φ : U → M} (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ)
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (ho : ∀ x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U)
        |>.IsOrientationPreservingAt o φ x)
    {f : C^∞⟮I, M; ℝ⟯} {F q : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} (hf : ∀ y : U, f (φ y) = F y)
    {G : C^∞⟮I, M; 𝓘(ℝ, V), V⟯} {O : Set U} (hO : IsOpen O) (hGO : ∀ y ∈ O, G (φ y) = y)
    {κ : SmoothForm 𝓘(ℝ, V) V ℝ k} {t : ℝ} {hkl : k + l = n}
    (hκ : wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) F t hkl
        (expSMulEquiv k q (-t) κ) = 0) {y : U} (hy : y ∈ O) :
    (wittenLaplacian o f t hkl (expSMulEquiv k (q.comp G) (-t)
      (SmoothForm.mpullback G G.contMDiff κ))).val (φ y) = 0 := by
  set oU := (Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
    ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U
  have hι := IsLocalRiemannianIsometry.subtype_val (I := 𝓘(ℝ, V)) U
  have hιo := (Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
    ((Fintype.card_fin n).trans
      (Fact.out : finrank ℝ V = n).symm)).isOrientationPreservingAt_restrict U
  have hfF : f.comp ⟨φ, hφ.contMDiff⟩ = F.comp ⟨Subtype.val, hι.contMDiff⟩ := by
    ext y
    exact hf y
  rw [show expSMulEquiv k (q.comp G) (-t) (SmoothForm.mpullback G G.contMDiff κ) =
    SmoothForm.mpullback G G.contMDiff (expSMulEquiv k q (-t) κ) from
      expSMulEquiv_mpullback G.contMDiff q (-t) κ]
  set κ' := expSMulEquiv k q (-t) κ
  have hA := hφ.wittenLaplacian_mpullback ho f t hkl (SmoothForm.mpullback G G.contMDiff κ')
  have hB := hι.wittenLaplacian_mpullback hιo F t hkl κ'
  rw [hκ, map_zero, ← hfF] at hB
  set A := SmoothForm.mpullback φ hφ.contMDiff (SmoothForm.mpullback G G.contMDiff κ')
  set B := SmoothForm.mpullback Subtype.val hι.contMDiff κ'
  -- The pullbacks to `U` of the two forms agree on `O`, and the Witten Laplacian is local.
  have hAB : ∀ᶠ z in 𝓝 y, A.val z = B.val z := by
    filter_upwards [hO.mem_nhds hy] with z hz
    simp only [A, B, SmoothForm.mpullback_mpullback, SmoothForm.coe_mpullback]
    exact Filter.EventuallyEq.mpullback_eq (by
      filter_upwards [hO.mem_nhds hz] with z' hz' using hGO z' hz') κ'.val
  have hyAB := wittenLaplacian_apply_eq_of_eventually_eq oU (f.comp ⟨φ, hφ.contMDiff⟩) t hkl hAB
  rw [hA, hB, SmoothForm.coe_mpullback] at hyAB
  exact (mpullback_apply_eq_mpullback_apply_iff (η := 0) (hφ.mfderiv_surjective y)).1
    (hyAB.trans (mpullback_apply_eq_zero rfl).symm)

/-- **Local ground states of the Witten Laplacian.** Let `φ : U → M` be an orientation-preserving
local Riemannian isometry from an open subset `U` of a Euclidean space `V`, in which `f ∘ φ` is the
quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` with every `aᵢ ≠ 0`, and let `k = #{i | aᵢ < 0}` be
the Morse index of `f` at `φ p`. There are a smooth function `g` and a smooth `k`-form `β` on `M`
and a neighbourhood `N` of `φ p` such that

* `g` vanishes at `φ p` and is positive on the rest of `N`;
* for every `t ≥ 0`, the form `Δ_t (e^{-t g} β)` vanishes on `N`;
* the pullback of `β` to a `k`-dimensional space `W`, along any map `u` differentiable at `0` with
  `u 0 = φ p` and `f (u w) ≤ f (φ p) - c ‖w‖²` for small `w` and some `c > 0`, is nonzero at `0`. -/
theorem exists_mem_nhds_wittenLaplacian_expSMulEquiv_neg_apply_eq_zero [T2Space M]
    [Fact (finrank ℝ V = n)]
    {U : Opens V} {φ : U → M} (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ)
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (ho : ∀ x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U)
        |>.IsOrientationPreservingAt o φ x)
    (b : OrthonormalBasis ι ℝ V) {f : C^∞⟮I, M; ℝ⟯} {a : ι → ℝ} {p : V} {f₀ : ℝ} (hpU : p ∈ U)
    (hf : ∀ y : U, f (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - p)))
    (ha : ∀ i, a i ≠ 0) (hk : (Finset.univ.filter fun i ↦ a i < 0).card = k) (hkl : k + l = n)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ (g : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ k), ∃ N ∈ 𝓝 (φ ⟨p, hpU⟩),
      g (φ ⟨p, hpU⟩) = 0 ∧ (∀ x ∈ N, x ≠ φ ⟨p, hpU⟩ → 0 < g x) ∧
      (∀ t, 0 ≤ t → ∀ x ∈ N, (wittenLaplacian o f t hkl (expSMulEquiv k g (-t) β)).val x = 0) ∧
      ∀ (u : W → M) (w : Basis (Fin k) ℝ W) (c : ℝ), MDifferentiableAt 𝓘(ℝ, W) I u 0 →
        u 0 = φ ⟨p, hpU⟩ → 0 < c →
        (∀ᶠ y in 𝓝 0, f (u y) ≤ f (φ ⟨p, hpU⟩) - c * ‖y‖ ^ 2) →
        mpullback 𝓘(ℝ, W) I u β.val 0 w ≠ 0 := by
  set e := b.toBasis.equivFunL
  obtain ⟨G, O, hO, hpO, hGO⟩ := hφ.exists_contMDiffMap_comp_eq_val ⟨p, hpU⟩
  obtain ⟨η, hη⟩ := b.exists_alternatingFormCoeffs_eq_single hk
  -- The model functions on `V`.
  let F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ := ⟨fun y ↦ f₀ + diagonalQuadratic a (e (y - p)),
    (contDiff_const.add ((contDiff_diagonalQuadratic a).comp
      (e.contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff⟩
  let q : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ := ⟨fun y ↦ diagonalQuadratic (fun i ↦ |a i|) (e (y - p)),
    ((contDiff_diagonalQuadratic _).comp
      (e.contDiff.comp (contDiff_id.sub contDiff_const))).contMDiff⟩
  have hqdef (y : V) : q y = diagonalQuadratic (fun i ↦ |a i|) (e (y - p)) := rfl
  have hN : φ '' O ∈ 𝓝 (φ ⟨p, hpU⟩) :=
    (hφ.isLocalHomeomorph.isOpenMap O hO).mem_nhds (mem_image_of_mem φ hpO)
  refine ⟨q.comp G, SmoothForm.mpullback G G.contMDiff (SmoothForm.const η), φ '' O, hN, ?_, ?_, ?_,
    ?_⟩
  · rw [ContMDiffMap.comp_apply, hGO _ hpO, hqdef]
    simp [diagonalQuadratic_apply]
  · rintro _ ⟨y, hy, rfl⟩ hne
    rw [ContMDiffMap.comp_apply, hGO _ hy, hqdef]
    have hyp : e ((y : V) - p) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ e.injective, sub_eq_zero]
      exact fun h ↦ hne (congrArg φ (Subtype.ext h))
    exact diagonalQuadratic_pos (fun i ↦ abs_pos.2 (ha i)) hyp
  · rintro t ht _ ⟨y, hy, rfl⟩
    exact hφ.wittenLaplacian_expSMulEquiv_neg_mpullback_apply_eq_zero o oV ho (F := F) (q := q)
      hf hO hGO (b.wittenLaplacian_expSMulEquiv_neg_const_eq_zero oV (fun _ ↦ rfl) hqdef hη ht hkl)
      hy
  · intro u w c hu hu0 hc hdec
    have hGu : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, V) (G ∘ u) 0 :=
      (G.contMDiff.mdifferentiable (by simp) _).comp 0 hu
    have hGp : (G ∘ u) 0 = p := by
      rw [Function.comp_apply, hu0]
      exact hGO _ hpO
    rw [SmoothForm.coe_mpullback, ← mpullback_comp_at hu (G.contMDiff.mdifferentiable (by simp) _)]
    refine fun h0 ↦ b.apply_fderiv_ne_zero_of_diagonalQuadratic_le hk hη hGu.differentiableAt hc
      ?_ w ?_
    · have huN : ∀ᶠ y in 𝓝 0, u y ∈ φ '' O := hu.continuousAt (by rwa [hu0])
      filter_upwards [hdec, huN] with y hy ⟨z, hz, hzy⟩
      rw [← hzy, hf, hf] at hy
      have hGy : (G ∘ u) y = z := by
        rw [Function.comp_apply, ← hzy, hGO _ hz]
      rw [hGp, hGy]
      have h00 : diagonalQuadratic a (0 : ι → ℝ) = 0 := by simp [diagonalQuadratic_apply]
      simp only [sub_self, map_zero, h00] at hy
      linarith
    · rwa [mpullback_const_apply] at h0

end IsLocalRiemannianIsometry

end TauCeti
