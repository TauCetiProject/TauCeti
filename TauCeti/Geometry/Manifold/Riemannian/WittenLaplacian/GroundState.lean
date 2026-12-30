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
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.HarmonicOscillator
import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Isometry

/-!
# Local ground states of the Witten Laplacian at a critical point

Let `f` be a smooth function on an oriented Riemannian manifold `M` and `φ : U → M` an isometric
Morse chart, as in `TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Quasimode`: an
orientation-preserving local Riemannian isometry and open embedding from an open subset of a
Euclidean space `V`, in which `f` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2`. Let `k` be
its Morse index, the number of negative `aᵢ`. On `V`, the Witten Laplacian of the model annihilates
the Gaussian `e^{-t q} e^{s₀}`, where `q y = ∑ᵢ |aᵢ| ⟨eᵢ, y - p⟩² / 2` and `e^{s₀}` is the constant
wedge of the coframe over `s₀ = {i | aᵢ < 0}`
(`OrthonormalBasis.wittenLaplacian_expSMulEquiv_neg_const_eq_zero`).

This file transplants the Gaussian to `M`, uniformly in `t`: there are one smooth function `g` and
one smooth `k`-form `β` on the whole of `M`, independent of `t`, such that near `φ p` the Witten
Laplacian `Δ_t` annihilates `e^{-t g} β` for every `t ≥ 0`
(`exists_wittenLaplacian_expSMulEquiv_neg_eq_zero` in the namespace
`TauCeti.IsLocalRiemannianIsometry`). Here `g` vanishes at `φ p` and is positive at the other nearby
points. The form `β` does not vanish on descending directions: if `u` is a map from a
`k`-dimensional space to `M` with `u 0 = φ p`, along which `f` decreases at least quadratically,
then the pullback of `β` along `u` is nonzero at `0`. For instance `u` may be the parametrization of
the unstable manifold of the critical point `φ p`, for any pseudo-gradient of `f`, so the integrals
of cut-offs of `e^{-t g} β` over the unstable manifold can be bounded from below.

## Main results

* `OrthonormalBasis.wittenLaplacian_expSMulEquiv_neg_const_eq_zero`: the Gaussian ground state of
  the quadratic model on a Euclidean space.
* `TauCeti.IsLocalRiemannianIsometry.exists_wittenLaplacian_expSMulEquiv_neg_eq_zero`: the local
  ground states at the centre of an isometric Morse chart.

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
    exact (SmoothForm.const_apply η y v).trans rfl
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
      change K⁻¹ • (expSMulEquiv k g (-t) (SmoothForm.const η)).val (e.symm z) = _
      rw [coe_expSMulEquiv]
      dsimp only
      rw [hconst]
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

/-- The wedge of the coframe over `s` does not vanish on vectors no nontrivial combination of which
has vanishing coordinates in `s`. -/
private theorem apply_ne_zero_of_alternatingFormCoeffs_eq_single {s : Finset ι} (hs : s.card = k)
    {η : V [⋀^Fin k]→L[ℝ] ℝ} (hη : b.alternatingFormCoeffs k η = Pi.single s 1) {v : Fin k → V}
    (hv : ∀ c : Fin k → ℝ, (∀ i ∈ s, b.toBasis.equivFunL (∑ j, c j • v j) i = 0) → c = 0) :
    η v ≠ 0 := by
  let P : V →L[ℝ] (s → ℝ) := (ContinuousLinearMap.pi fun i : s ↦ ContinuousLinearMap.proj i.val) ∘L
    (b.toBasis.equivFunL : V →L[ℝ] ι → ℝ)
  have hP (x : V) (i : s) : P x i = b.toBasis.equivFunL x i := rfl
  have hli : LinearIndependent ℝ fun j ↦ P (v j) := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun (hv c fun i hi ↦ ?_)
    rw [← hP _ ⟨i, hi⟩]
    simpa using congrFun hc ⟨i, hi⟩
  let B : Basis (Fin k) ℝ (s → ℝ) := Basis.mk hli
    (hli.span_eq_top_of_card_eq_finrank' (by simp [hs])).ge
  -- The determinant form of the coordinates in `s` is a multiple of `η`.
  have h : B.continuousDet.compContinuousLinearMap P =
      B.continuousDet.compContinuousLinearMap P
        (b ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨s, hs⟩) • η := by
    refine b.alternatingFormCoeffs_injective k (funext fun s' ↦ ?_)
    rw [map_smul, hη, Pi.smul_apply]
    by_cases hs' : s'.card = k
    · have hval := b.alternatingFormCoeffs_apply (B.continuousDet.compContinuousLinearMap P)
        ⟨s', hs'⟩
      by_cases hss : s' = s
      · subst hss
        rw [Pi.single_eq_same, smul_eq_mul, mul_one]
        exact hval
      · rw [Pi.single_eq_of_ne hss, smul_zero]
        refine hval.trans ?_
        -- Some element of `s'` is not in `s`; the corresponding vector has zero coordinates in `s`.
        obtain ⟨i, his', his⟩ : ∃ i ∈ s', i ∉ s := by
          by_contra! hsub
          exact hss (Finset.eq_of_subset_of_card_le hsub (hs.trans hs'.symm).le)
        obtain ⟨j, hj⟩ : i ∈ range (Set.powersetCard.ofFinEmbEquiv.symm ⟨s', hs'⟩) := by
          rwa [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        refine ContinuousAlternatingMap.map_coord_zero _ j ?_
        change P (b (Set.powersetCard.ofFinEmbEquiv.symm ⟨s', hs'⟩ j)) = 0
        funext i'
        rw [hP, hj]
        have : i ≠ i' := fun h ↦ his (h ▸ i'.property)
        simp [this.symm]
    · rw [b.alternatingFormCoeffs_apply_of_card_ne _ hs', Pi.single_eq_of_ne (by
        rintro rfl; exact hs' hs), smul_zero]
  intro h0
  have h1 := congrArg (fun A : V [⋀^Fin k]→L[ℝ] ℝ ↦ A v) h
  have hB : (fun j ↦ P (v j)) = B := by simp [B]
  have h2 : B.continuousDet.compContinuousLinearMap P v = 1 := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact (congrArg _ hB).trans B.continuousDet_self
  simp only [h2, smul_apply, h0, smul_zero] at h1
  exact one_ne_zero h1

omit [FiniteDimensional ℝ V] [LinearOrder ι] in
/-- If the quadratic model with weights `a` decreases at least quadratically along a differentiable
curve of parameters `G`, the derivative of `G` at `0` has no nonzero value with vanishing
coordinates in the directions of negative weight. -/
private theorem eq_zero_of_diagonalQuadratic_le {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {a : ι → ℝ} {G : W → V} (hG : DifferentiableAt ℝ G 0) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ w in 𝓝 0, diagonalQuadratic a (b.toBasis.equivFunL (G w - G 0)) ≤ -(c * ‖w‖ ^ 2))
    {w : W} (hw : ∀ i, a i < 0 → b.toBasis.equivFunL (fderiv ℝ G 0 w) i = 0) : w = 0 := by
  set e := b.toBasis.equivFunL
  have hd : HasDerivAt (fun s : ℝ ↦ G (s • w)) (fderiv ℝ G 0 w) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h2 : HasFDerivAt G (fderiv ℝ G 0) ((0 : ℝ) • w) := by
      rw [zero_smul]; exact hG.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hlim := (((contDiff_diagonalQuadratic a (n := 0)).continuous.comp e.continuous).tendsto
    _).comp hd.tendsto_slope_zero
  have hle : diagonalQuadratic a (e (fderiv ℝ G 0 w)) ≤ -(c * ‖w‖ ^ 2) := by
    refine le_of_tendsto hlim ?_
    have ht : Tendsto (fun s : ℝ ↦ s • w) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ s • w) (𝓝 0) (𝓝 ((0 : ℝ) • w)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with s hs hs0
    have hs0' : s ≠ 0 := hs0
    have hq : diagonalQuadratic a (s⁻¹ • e (G (s • w) - G 0)) =
        s⁻¹ ^ 2 * diagonalQuadratic a (e (G (s • w) - G 0)) := by
      simp only [diagonalQuadratic_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Function.comp_apply, zero_add, zero_smul, map_smul, hq]
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have hge : 0 ≤ diagonalQuadratic a (e (fderiv ℝ G 0 w)) := by
    rw [diagonalQuadratic_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases lt_or_ge (a i) 0 with hi | hi
    · simp [hw i hi]
    · positivity
  by_contra hw0
  have : 0 < c * ‖w‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.2 hw0) 2)
  linarith

/-- The wedge of the coframe in the directions of negative weight does not vanish on the derivative
at `0` of a map along which the quadratic model decreases at least quadratically. -/
private theorem apply_fderiv_ne_zero_of_diagonalQuadratic_le {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {a : ι → ℝ} (hk : (Finset.univ.filter fun i ↦ a i < 0).card = k)
    {η : V [⋀^Fin k]→L[ℝ] ℝ}
    (hη : b.alternatingFormCoeffs k η = Pi.single (Finset.univ.filter fun i ↦ a i < 0) 1)
    {G : W → V} (hG : DifferentiableAt ℝ G 0) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ w in 𝓝 0, diagonalQuadratic a (b.toBasis.equivFunL (G w - G 0)) ≤ -(c * ‖w‖ ^ 2))
    (w : Basis (Fin k) ℝ W) : η (fun j ↦ fderiv ℝ G 0 (w j)) ≠ 0 := by
  refine b.apply_ne_zero_of_alternatingFormCoeffs_eq_single hk hη fun d hd ↦ ?_
  -- A combination of the vectors is the derivative of `G` along the combination of `w`.
  have hsum : ∑ j, d j • w j = 0 := by
    refine b.eq_zero_of_diagonalQuadratic_le hG hc h fun i hi ↦ ?_
    rw [map_sum]
    simp only [map_smul]
    exact hd i (by simpa using hi)
  exact funext (Fintype.linearIndependent_iff.1 w.linearIndependent d hsum)

end OrthonormalBasis

namespace TauCeti

/-- The quadratic model with the absolute values of nonzero weights is positive definite. -/
private theorem diagonalQuadratic_abs_pos {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, a i ≠ 0)
    {y : ι → ℝ} (hy : y ≠ 0) : 0 < diagonalQuadratic (fun i ↦ |a i|) y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  rw [diagonalQuadratic_apply]
  refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i, Finset.mem_univ i, ?_⟩
  have h1 : 0 < |a i| := abs_pos.2 (ha i)
  have h2 : 0 < y i ^ 2 := by
    have : y i ≠ 0 := hi
    positivity
  positivity

namespace IsLocalRiemannianIsometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A chart from an open subset of a vector space has, near each point, an inverse which extends to
a smooth function on the whole manifold. -/
private theorem exists_contMDiffMap_comp_eq_val [T2Space M] {U : Opens V} {φ : U → M}
    (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ) (hφ' : Topology.IsOpenEmbedding φ) (p : U) :
    ∃ (G : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (O : Set U), IsOpen O ∧ p ∈ O ∧ ∀ y ∈ O, G (φ y) = y := by
  have hloc := hφ.isLocalDiffeomorph (n := ∞) (by simp) le_rfl p
  obtain ⟨G, hG⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq
    (contMDiff_subtypeVal.comp_contMDiffOn hloc.contMDiffOn_localInverse)
    (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
  have hev : ∀ᶠ y in 𝓝 p, G (φ y) = y := by
    filter_upwards [hφ'.continuous.continuousAt.eventually hG,
      hloc.localInverse_eventuallyEq_left] with y hy hy'
    exact hy.trans (congrArg Subtype.val hy')
  obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 hev
  exact ⟨G, O, hOo, hpO, hO⟩

/-- Let `f ∘ φ = F` on `U`, let `G` be an inverse of the isometric chart `φ` on an open set `O`, and
suppose that the Witten Laplacian of `F` on `V` annihilates `e^{-t q} κ`. Then that of `f` on `M`
annihilates `e^{-t (q ∘ G)} G^* κ` on the image of `O`. -/
private theorem wittenLaplacian_expSMulEquiv_neg_mpullback_eq_zero [Fact (finrank ℝ V = n)]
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
local Riemannian isometry which is an open embedding, from an open subset `U` of a Euclidean space
`V`, in which `f ∘ φ` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` with every `aᵢ ≠ 0`, and
let `k = #{i | aᵢ < 0}` be the Morse index of `f` at `φ p`. There are a smooth function `g` and a
smooth `k`-form `β` on `M` and a neighbourhood `N` of `φ p` such that

* `g` vanishes at `φ p` and is positive on the rest of `N`;
* for every `t ≥ 0`, the form `Δ_t (e^{-t g} β)` vanishes on `N`;
* the pullback of `β` to a `k`-dimensional space `W`, along any map `u` differentiable at `0` with
  `u 0 = φ p` and `f (u w) ≤ f (φ p) - c ‖w‖²` for small `w` and some `c > 0`, is nonzero at `0`. -/
theorem exists_wittenLaplacian_expSMulEquiv_neg_eq_zero [T2Space M] [Fact (finrank ℝ V = n)]
    {U : Opens V} {φ : U → M} (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ)
    (hφ' : Topology.IsOpenEmbedding φ) (o : Manifold.Orientation I M (Fin n))
    (oV : Orientation ℝ V (Fin n))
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
  obtain ⟨G, O, hO, hpO, hGO⟩ := hφ.exists_contMDiffMap_comp_eq_val hφ' ⟨p, hpU⟩
  obtain ⟨η, hη⟩ := b.exists_alternatingFormCoeffs_eq_single hk
  -- The model functions on `V`.
  let F : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ := ⟨fun y ↦ f₀ + diagonalQuadratic a (e (y - p)),
    (contDiff_const.add ((contDiff_diagonalQuadratic a).comp
      (e.contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff⟩
  let q : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ := ⟨fun y ↦ diagonalQuadratic (fun i ↦ |a i|) (e (y - p)),
    ((contDiff_diagonalQuadratic _).comp
      (e.contDiff.comp (contDiff_id.sub contDiff_const))).contMDiff⟩
  have hqdef (y : V) : q y = diagonalQuadratic (fun i ↦ |a i|) (e (y - p)) := rfl
  have hN : φ '' O ∈ 𝓝 (φ ⟨p, hpU⟩) := (hφ'.isOpenMap O hO).mem_nhds (mem_image_of_mem φ hpO)
  refine ⟨q.comp G, SmoothForm.mpullback G G.contMDiff (SmoothForm.const η), φ '' O, hN, ?_, ?_, ?_,
    ?_⟩
  · rw [ContMDiffMap.comp_apply, hGO _ hpO, hqdef]
    simp [diagonalQuadratic_apply]
  · rintro _ ⟨y, hy, rfl⟩ hne
    rw [ContMDiffMap.comp_apply, hGO _ hy, hqdef]
    have hyp : e ((y : V) - p) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ e.injective, sub_eq_zero]
      exact fun h ↦ hne (congrArg φ (Subtype.ext h))
    exact diagonalQuadratic_abs_pos ha hyp
  · rintro t ht _ ⟨y, hy, rfl⟩
    exact hφ.wittenLaplacian_expSMulEquiv_neg_mpullback_eq_zero o oV ho (F := F) (q := q)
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
    · have h1 := (mpullback_apply (G ∘ u) (SmoothForm.const η).val 0 w).symm.trans h0
      rw [SmoothForm.const_apply, mfderiv_eq_fderiv] at h1
      exact h1

end IsLocalRiemannianIsometry

end TauCeti
