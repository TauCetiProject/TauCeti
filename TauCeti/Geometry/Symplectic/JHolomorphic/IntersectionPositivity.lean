/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.AdaptedChart
public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
import TauCeti.Analysis.Complex.CauchyRiemann.NearlyHolomorphic
import TauCeti.Geometry.Symplectic.Complex.Module.Conjugacy
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Positivity of intersections with an immersed pseudoholomorphic disc

Let `J : V → (V →L[ℝ] V)` be an almost complex structure on a real normed space `V` of
dimension four, written in coordinates, and let `u₀ : ℂ → V` be a `J`-holomorphic disc,
`∂ₛu₀ + J(u₀) ∂ₜu₀ = 0`, immersed at a point `a₀`. The structure `J` need not be integrable. This
file proves that `J`-holomorphic discs meet `u₀` near `u₀ a₀` positively: for a `C¹`
`J`-holomorphic disc with values in the target of a chart `e` adapted to `u₀`, write
`u₀ {a | (a, 0) ∈ e.source}` for the piece of `u₀` flattened by `e`. If the preimage of this piece
under the disc is compact, the zero charge (`ContinuousMap.zeroCharge`) of the disc, counting its
intersections with this piece with their topological multiplicities, is positive as soon as the
disc meets this piece.

* **Adapted coordinates with a complex normal coordinate.** In dimension four the normal space of
  `u₀` is a complex line, so the coordinates adapted to `u₀` of
  `TauCeti.exists_holomorphicAdaptedChart_norm_pullbackEnd_sub_le` can be taken with values in
  `ℂ × ℂ`, and shrunk so that the structure read in them differs from `i` by at most a constant
  times the normal coordinate on their whole source
  (`TauCeti.exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le`). In such a chart `e`,
  the disc `u₀` is the zero section: a point `x` of the target of `e` lies on the piece
  `u₀ {a | (a, 0) ∈ e.source}` of `u₀` flattened by `e` exactly when its normal coordinate
  `(e.symm x).2` vanishes (`OpenPartialHomeomorph.isImage_of_coe_eq_normalExtension`). Other parts
  of `u₀` passing through the target of `e` need not have vanishing normal coordinate.
* **Positivity.** For a `C¹` `J`-holomorphic disc `u` in the target of such a chart, the normal
  coordinate `b = (e.symm ∘ u).2` satisfies the Cauchy–Riemann inequality
  `‖∂ₛb + i ∂ₜb‖ ≤ C ‖∂ₜ(e.symm ∘ u)‖ ‖b‖` (`TauCeti.norm_fderiv_snd_add_I_smul_le`). By the
  similarity principle `b` is, near each of its zeros, a nonvanishing continuous function times a
  holomorphic function, so each zero of `b` that is isolated has positive local index, and the
  zeros of `b` are isolated when they form a compact set. So the zero charge of such a disc for
  the normal coordinate is positive when the normal coordinate vanishes somewhere
  (`TauCeti.zeroCharge_pos_of_cauchyRiemann`, from
  `ContinuousMap.zeroCharge_pos_of_norm_le`).
* **Local intersection numbers in any oriented normal coordinate.** Intersections are usually
  counted through a normal coordinate that is not the one of an adapted chart, such as the
  coordinate of a tube around `u₀` in a frame of its normal bundle. Let `ν : V → ℂ` vanish on `u₀`
  near `a₀` and be strictly differentiable at `u₀ a₀` with derivative `L` orienting the normal
  directions like `J`: `Im (conj (L n) L (J n)) > 0` for some `n` (necessarily off the tangent line
  of `u₀`). In an adapted chart `e`, `ν ∘ e` vanishes on the zero section, so
  `ν ∘ u = L W b + o(‖b‖)` for the normal frame `W` of the chart
  (`HasStrictFDerivAt.isLittleO_sub_apply_inr`), and `L W` is a real-linear map of `ℂ` of
  positive determinant (`TauCeti.det_comp_pos_of_im_conj_mul_pos`, from the oriented-area identity
  `LinearMap.im_conj_apply_mul_apply_I_mul`). So `ν ∘ u` has, at an intersection point, the local
  index of `b`
  (`TauCeti.HomologicalOrientation.localIndex_eq_sign_det_mul_of_isLittleO`), which is positive
  unless `ν ∘ u` vanishes identically there
  (`TauCeti.HomologicalOrientation.localIndex_pos_of_isLittleO_of_norm_le`,
  `TauCeti.localIndex_pos_of_cauchyRiemann`). In particular the intersection point is isolated.
* **Transversality.** The disc `u` may be tangent to `u₀` or singular at an intersection: such
  intersections are not excluded, but they count more than once. The local index is the order to
  which `ν ∘ u` vanishes, so it is `1` exactly when `L ∘ du ≠ 0` at the intersection. As `L`
  vanishes exactly on the tangent line of `u₀`, and the range of `du` is zero or a complex line,
  this says that `u` is immersed and transverse to `u₀` there
  (`TauCeti.localIndex_eq_one_iff_of_cauchyRiemann`).

The second disc is only required to be of class `C¹`.

## Main results

* `TauCeti.exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le`: in dimension four,
  coordinates adapted to an immersed `J`-holomorphic disc with a complex normal coordinate and the
  normal control on their whole source.
* `TauCeti.exists_norm_fderiv_snd_symm_comp_add_I_smul_le`: in such a chart, the normal coordinate
  of a `J`-holomorphic map satisfies a Cauchy–Riemann inequality.
* `TauCeti.zeroCharge_pos_of_cauchyRiemann`: positivity of the zero charge, for the normal
  coordinate of such a chart, of a `J`-holomorphic disc meeting the zero section.
* `TauCeti.localIndex_pos_of_cauchyRiemann`: the local intersection number of two
  `J`-holomorphic discs, measured by any oriented normal coordinate of the first, is positive
  unless `ν ∘ u` vanishes identically near the intersection point.
* `TauCeti.localIndex_eq_one_iff_of_cauchyRiemann`: it is `1` if and only if the discs are
  transverse at the intersection point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.4 (adapted coordinates and the similarity
  principle) and Appendix E.2 (positivity of intersections).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6 (charges of discs).
-/

public noncomputable section

open Set Filter Complex Metric Module TopologicalSpace Topology
open scoped Topology ContDiff Complex.UnitDisc ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V → V →L[ℝ] V}

/-! ### Adapted coordinates with a complex normal coordinate -/

/-- **Adapted coordinates in dimension four** (McDuff–Salamon, Lemma 2.4.2). Let `V` have real
dimension four, let `u₀` be a `J`-holomorphic disc of class `C^ℓ`, `2 ≤ ℓ`, on an open `U ∋ a₀`,
immersed at `a₀`, and let `J` be an almost complex structure of class `C^ℓ` on an open
`Ω ⊇ u₀ (U)`. Then there are coordinates `e : ℂ × ℂ → V` adapted to `u₀`, the adapted extension
`(a, w) ↦ u₀ a + Θ_a w` of some real-linear map `W : ℂ →L[ℝ] V`, complex-linear at `a₀` and
spanning with `du₀(a₀)` all of `V`, defined near `(a₀, 0)`, of class `C^ℓ` with `C^ℓ` inverse, in
which the structure read in the chart differs from multiplication by `i` by at most a constant times
the normal coordinate on the whole source. -/
theorem exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le (hV : finrank ℝ V = 4)
    {U : Set ℂ} {Ω : Set V} {u₀ : ℂ → V} {a₀ : ℂ} {ℓ : ℕ∞ω}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hℓ : 2 ≤ ℓ) (hu₀ : ContDiffOn ℝ ℓ u₀ U)
    (hJ : ContDiffOn ℝ ℓ J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) :
    ∃ (W : ℂ →L[ℝ] V) (e : OpenPartialHomeomorph (ℂ × ℂ) V),
      (∀ w, J (u₀ a₀) (W w) = W (I • w)) ∧ Function.Bijective ((fderiv ℝ u₀ a₀).coprod W) ∧
      ⇑e = holomorphicNormalExtension J u₀ W ∧ (a₀, 0) ∈ e.source ∧ e.source ⊆ U ×ˢ univ ∧
      e.target ⊆ Ω ∧ ContDiffOn ℝ ℓ e e.source ∧ ContDiffOn ℝ ℓ e.symm e.target ∧
      ∃ C : ℝ, ∀ p ∈ e.source,
        ‖e.pullbackEnd J p - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ C * ‖p.2‖ := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have := FiniteDimensional.completeSpace ℝ V
  -- A complex normal frame `ℂⁿ → V`; in dimension four, `n = 1`.
  obtain ⟨n, W, hW, hbij⟩ := exists_euclideanSpace_bijective_coprod
    (ContinuousLinearMap.ext fun v ↦ by simpa using hsq a₀ ha₀ v) (hCR a₀ ha₀) hdu₀
  have hn : n = 1 := by
    have h := (LinearEquiv.ofBijective
      ((fderiv ℝ u₀ a₀).coprod W : ℂ × EuclideanSpace ℂ (Fin n) →ₗ[ℝ] V) hbij).finrank_eq
    rw [finrank_prod, Complex.finrank_real_complex, finrank_real_of_complex,
      finrank_euclideanSpace_fin, hV] at h
    omega
  subst hn
  -- Read the frame on `ℂ` through the unitary identification of `ℂ` with `ℂ¹`.
  set T := (OrthonormalBasis.singleton (Fin 1) ℂ).repr.toContinuousLinearEquiv
  set W' : ℂ →L[ℝ] V := W.comp ((T : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1)).restrictScalars ℝ)
  have hW' (w : ℂ) : J (u₀ a₀) (W' w) = W' (I • w) := by
    simp only [W', ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', hW]
    exact congrArg W (map_smul (T : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 1)) I w).symm
  have hbij' : Function.Bijective ((fderiv ℝ u₀ a₀).coprod W') :=
    hbij.comp (Function.bijective_id.prodMap T.bijective)
  obtain ⟨e, he, h₀, hsU, htΩ, hc, hcs, -, C, hC⟩ :=
    exists_holomorphicAdaptedChart_norm_pullbackEnd_sub_le hU hΩ ha₀ hℓ hu₀ hJ hu₀Ω hsq hCR hW'
      hbij'
  -- Shrink the chart to an open set on which the normal control holds.
  obtain ⟨t, htC, ht, h₀t⟩ := _root_.eventually_nhds_iff.1 hC
  have hst : (e.restrOpen t ht).source = e.source ∩ t := e.restrOpen_source t ht
  have htt : (e.restrOpen t ht).target ⊆ e.target := by
    rw [e.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
    exact inter_subset_left
  refine ⟨W', e.restrOpen t ht, hW', hbij', by rw [e.coe_restrOpen ht, he], hst ▸ ⟨h₀, h₀t⟩,
    hst ▸ inter_subset_left.trans hsU, htt.trans htΩ, ?_, ?_, C, fun p hp ↦ ?_⟩
  · rw [e.coe_restrOpen ht, hst]
    exact hc.mono inter_subset_left
  · rw [e.coe_restrOpen_symm ht]
    exact hcs.mono htt
  · rw [hst] at hp
    rw [OpenPartialHomeomorph.pullbackEnd_def, e.coe_restrOpen ht, e.coe_restrOpen_symm ht,
      ← OpenPartialHomeomorph.pullbackEnd_def]
    exact htC p hp.2

/-! ### The normal coordinate of a pseudoholomorphic map -/

/-- **The normal coordinate of a pseudoholomorphic map satisfies a Cauchy–Riemann inequality.** Let
`e` be a chart `ℂ × ℂ → V`, of class `C¹` with `C¹` inverse, in which the structure `J` read in the
chart differs from multiplication by `i` by at most `C` times the normal coordinate, such as the
adapted coordinates of `TauCeti.exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le`. For
a `J`-holomorphic map `u` of class `C¹` on an open set `Ω`, with values in the target of `e`, the
normal coordinate `b = (e.symm ∘ u).2` satisfies `‖∂ₛb + i ∂ₜb‖ ≤ M ‖b‖` on `Ω` for a function `M`
bounded above near every point of `Ω`. -/
theorem exists_norm_fderiv_snd_symm_comp_add_I_smul_le {e : OpenPartialHomeomorph (ℂ × ℂ) V}
    {C : ℝ} (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    (hC : ∀ p ∈ e.source,
      ‖e.pullbackEnd J p - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ C * ‖p.2‖)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → V} (hu : ContDiffOn ℝ 1 u Ω) (hut : MapsTo u Ω e.target)
    (hCR : ∀ z ∈ Ω, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
    ∃ M : ℂ → ℝ, (∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K) ∧
      ∀ z ∈ Ω, ‖fderiv ℝ (fun w ↦ (e.symm (u w)).2) z 1 +
        I • fderiv ℝ (fun w ↦ (e.symm (u w)).2) z I‖ ≤ M z * ‖(e.symm (u z)).2‖ := by
  -- The map read in the chart, and the Cauchy–Riemann equation it solves there.
  set v : ℂ → ℂ × ℂ := fun w ↦ e.symm (u w)
  have hvC : ContDiffOn ℝ 1 v Ω := hes.comp hu hut
  have hCRv (w) (hw : w ∈ Ω) : fderiv ℝ v w 1 + e.pullbackEnd J (v w) (fderiv ℝ v w I) = 0 :=
    e.fderiv_symm_comp_add_pullbackEnd_eq_zero (hut hw)
      ((hu.differentiableOn one_ne_zero w hw).differentiableAt (hΩ.mem_nhds hw))
      ((he.differentiableOn one_ne_zero).differentiableAt
        (e.open_source.mem_nhds (e.map_target (hut hw))))
      ((hes.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds (hut hw)))
      (hCR w hw)
  -- Its normal component satisfies a Cauchy–Riemann inequality, with a continuous coefficient.
  obtain ⟨hM, hle⟩ := norm_fderiv_snd_add_I_smul_le_of_contDiffOn hΩ
    (A := fun w ↦ e.pullbackEnd J (v w)) hvC hCRv fun w hw ↦ hC _ (e.map_target (hut hw))
  exact ⟨_, hM, hle⟩

/-! ### Positivity of the zero charge -/

/-- **Positivity of intersections with an immersed pseudoholomorphic disc.** Let `e` be a chart
`ℂ × ℂ → V`, of class `C¹` with `C¹` inverse, in which the structure `J` read in the chart differs
from multiplication by `i` by at most `C` times the normal coordinate, such as the adapted
coordinates of `TauCeti.exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le`. Let `u` be
a `J`-holomorphic map of class `C¹` on the unit disc with values in the target of `e`, and let `σ`
be a continuous disc in a space `Y` and `f : Y → ℂ` continuous with `f ∘ σ` the normal coordinate
`(e.symm ∘ u).2` of `u`. If `σ⁻¹(f⁻¹(0))` is compact and nonempty, the zero charge of `σ` is
positive. When `e` is adapted to a disc `u₀`, the zeros of `f ∘ σ` are the intersections of `u`
with the piece `u₀ {a | (a, 0) ∈ e.source}` of `u₀` flattened by `e`, and the charge counts them
with multiplicity. -/
theorem zeroCharge_pos_of_cauchyRiemann {e : OpenPartialHomeomorph (ℂ × ℂ) V} {C : ℝ}
    (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    (hC : ∀ p ∈ e.source,
      ‖e.pullbackEnd J p - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ C * ‖p.2‖)
    {u : ℂ → V} (hu : ContDiffOn ℝ 1 u (ball 0 1)) (hut : MapsTo u (ball 0 1) e.target)
    (hCR : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    {Y : Type*} [TopologicalSpace Y] {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (hf : ∀ z : 𝔻, f (σ z) = (e.symm (u z)).2) (h : IsCompact (σ ⁻¹' (f ⁻¹' {0})))
    (hZ : ∃ z, f (σ z) = 0) : 0 < f.zeroCharge σ := by
  obtain ⟨M, hM, hle⟩ :=
    exists_norm_fderiv_snd_symm_comp_add_I_smul_le he hes hC isOpen_ball hu hut hCR
  exact ContinuousMap.zeroCharge_pos_of_norm_le h (b := fun w ↦ (e.symm (u w)).2)
    (fun z ↦ (hf z).symm) (hes.comp hu hut).snd hM hle hZ

/-! ### Positivity of local intersection numbers -/

/-- **A normal coordinate of a complex line detects transversality to it.** Let `j` be a complex
structure on a real four-dimensional space, let `A ≠ 0` and `B` be linear maps from `ℂ` solving
`A 1 + j (A i) = 0` and `B 1 + j (B i) = 0`, and let `L` be a linear map to `ℂ` which vanishes on
the range of `A` and carries `n` and `j n` to a positive basis of `ℂ`, for some `n`. Then
`L ∘ B ≠ 0` if and only if the ranges of `A` and `B` are complementary. -/
private theorem comp_ne_zero_iff_isCompl_range (hV : finrank ℝ V = 4) {j : V →L[ℝ] V}
    (hj : ∀ v, j (j v) = -v) {A B : ℂ →L[ℝ] V} (hA : A 1 + j (A I) = 0) (hB : B 1 + j (B I) = 0)
    (hA0 : A ≠ 0) {L : V →L[ℝ] ℂ} (hLA : L.comp A = 0) {n : V}
    (hLn : 0 < (conj (L n) * L (j n)).im) : L.comp B ≠ 0 ↔ IsCompl A.range B.range := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  let J₀ : AlmostComplexStructure V :=
    { toLinearMap := j, square_neg := LinearMap.ext fun v ↦ by simpa using hj v }
  -- The ranges of `A` and `B` are complex subspaces of dimension at most two.
  have hinv {T : ℂ →L[ℝ] V} (hT : T 1 + j (T I) = 0) : ∀ v ∈ T.range, J₀ v ∈ T.range := by
    have hI : j (T 1) = T I := by rw [eq_neg_of_add_eq_zero_left hT, map_neg, hj, neg_neg]
    rintro - ⟨c, rfl⟩
    refine ⟨I * c, ?_⟩
    have hc : T c = c.re • T 1 + c.im • T I := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    have hIc : T (I * c) = c.re • T I - c.im • T 1 := by
      rw [← map_smul, ← map_smul, ← map_sub]
      congr 1
      apply Complex.ext <;> simp
    have hjI : j (T I) = -T 1 := eq_neg_of_add_eq_zero_right hT
    calc T (I * c) = j (c.re • T 1 + c.im • T I) := by
          rw [hIc, map_add, map_smul, map_smul, hI, hjI, smul_neg, sub_eq_add_neg]
      _ = J₀ (T c) := by rw [hc]; rfl
  have hle (T : ℂ →L[ℝ] V) : finrank ℝ T.range ≤ 2 :=
    (LinearMap.finrank_range_le (T : ℂ →ₗ[ℝ] V)).trans_eq Complex.finrank_real_complex
  have hA2 : finrank ℝ A.range = 2 := by
    obtain ⟨k, hk⟩ := J₀.even_finrank_of_forall_mem (hinv hA)
    have h0 : finrank ℝ A.range ≠ 0 := fun h ↦ hA0 (ContinuousLinearMap.coe_injective
      (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h)))
    have := hle A
    omega
  -- `L` is onto, so its kernel is the range of `A`.
  have hker : A.range = LinearMap.ker (L : V →ₗ[ℝ] ℂ) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro - ⟨c, rfl⟩
      exact DFunLike.congr_fun hLA c
    · have hli := linearIndependent_pair_iff_im_conj_mul_ne_zero.2 hLn.ne'
      have hrange : LinearMap.range (L : V →ₗ[ℝ] ℂ) = ⊤ := by
        rw [eq_top_iff, ← hli.span_eq_top_of_card_eq_finrank (by simp), Submodule.span_le]
        rintro - ⟨i, rfl⟩
        fin_cases i
        exacts [⟨n, rfl⟩, ⟨j n, rfl⟩]
      have h := (L : V →ₗ[ℝ] ℂ).finrank_range_add_finrank_ker
      rw [hrange, finrank_top, Complex.finrank_real_complex, hV] at h
      omega
  rw [← not_iff_not, J₀.not_isCompl_iff_le_of_finrank_eq_four hV (hinv hA) (hinv hB) hA2 (hle B),
    hker, not_not]
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun c ↦ h ⟨c, rfl⟩⟩
  rintro - ⟨c, rfl⟩
  exact DFunLike.congr_fun h c

/-- The comparison behind the two theorems on local intersection numbers below. In their setting,
let `b` be the normal coordinate of `u` in a chart adapted to `u₀`. On a disc about `z₀` it
satisfies a Cauchy–Riemann inequality, it vanishes at `z₀`, and `ν ∘ u` agrees with `A ∘ b` up to
`o(‖b‖)` for a real-linear map `A` of positive determinant. -/
private theorem exists_isLittleO_sub_apply_of_cauchyRiemann (hV : finrank ℝ V = 4)
    {U : Set ℂ} {Ω : Set V} {u₀ : ℂ → V} {a₀ : ℂ} {ℓ : ℕ∞ω}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hℓ : 2 ≤ ℓ) (hu₀ : ContDiffOn ℝ ℓ u₀ U)
    (hJ : ContDiffOn ℝ ℓ J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) {D : Set ℂ} {u : ℂ → V} {z₀ : ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D)
    (hu : ContDiffOn ℝ 1 u D) (hCR : ∀ z ∈ D, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (huz₀ : u z₀ = u₀ a₀) {ν : V → ℂ} {L : V →L[ℝ] ℂ} (hν : HasStrictFDerivAt ν L (u₀ a₀))
    (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0) {n : V}
    (hLn : 0 < (conj (L n) * L (J (u₀ a₀) n)).im) {f : ℂ → ℂ}
    (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) :
    ∃ (r : ℝ) (b : ℂ → ℂ) (M : ℂ → ℝ) (A : ℂ →L[ℝ] ℂ), 0 < r ∧ ContDiffOn ℝ 1 b (ball z₀ r) ∧
      (∀ z ∈ ball z₀ r, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K) ∧
      (∀ z ∈ ball z₀ r, ‖fderiv ℝ b z 1 + I • fderiv ℝ b z I‖ ≤ M z * ‖b z‖) ∧ b z₀ = 0 ∧
      0 < A.det ∧ (fun z ↦ f z - A (b z)) =o[𝓝 z₀] b := by
  obtain ⟨W, e, hWJ, hbij, he, h₀, -, -, hc, hcs, C, hC⟩ :=
    exists_holomorphicAdaptedChart_complex_norm_pullbackEnd_sub_le hV hU hΩ ha₀ hℓ hu₀ hJ hu₀Ω hsq
      hCR₀ hdu₀
  have hℓ₁ : (1 : ℕ∞ω) ≤ ℓ := le_trans (by norm_num) hℓ
  have hℓ₀ : ℓ ≠ 0 := by rintro rfl; simp at hℓ₁
  have hΘ := holomorphicNormalFrame_eq_self (hsq a₀ ha₀) hWJ
  have he₀ : e (a₀, 0) = u₀ a₀ := by rw [he, holomorphicNormalExtension_zero]
  -- The chart has strict derivative `Du.coprod W` at `(a₀, 0)`, with `Du = du₀(a₀)`.
  have hDu : HasFDerivAt u₀ (fderiv ℝ u₀ a₀) a₀ :=
    ((hu₀.differentiableOn hℓ₀ a₀ ha₀).differentiableAt
      (hU.mem_nhds ha₀)).hasFDerivAt
  have heS : HasStrictFDerivAt e ((fderiv ℝ u₀ a₀).coprod W) (a₀, 0) := by
    have hd := hasFDerivAt_holomorphicNormalExtension_zero hDu
      (hJ.continuousOn.continuousAt (hΩ.mem_nhds (hu₀Ω ha₀))) W
    rw [hΘ, ← he] at hd
    exact (hc.contDiffAt (e.open_source.mem_nhds h₀)).hasStrictFDerivAt hd hℓ₀
  -- Read in the chart, `ν` vanishes on the zero section, so `ν ∘ u = L W b + o(b)` for the normal
  -- coordinate `b = (e.symm ∘ u).2` of `u`.
  have hg₀ : ∀ᶠ a in 𝓝 a₀, (ν ∘ e) (a, 0) = 0 := hν₀.mono fun a ha ↦ by
    rwa [Function.comp_apply, he, holomorphicNormalExtension_zero]
  have hut : u z₀ ∈ e.target := huz₀ ▸ he₀ ▸ e.map_source h₀
  have hucont : ContinuousAt u z₀ := hu.continuousOn.continuousAt (hD.mem_nhds hz₀)
  have hev : ∀ᶠ z in 𝓝 z₀, u z ∈ e.target := hucont.preimage_mem_nhds (e.open_target.mem_nhds hut)
  have hb₀ : e.symm (u z₀) = (a₀, 0) := by rw [huz₀, ← he₀, e.left_inv h₀]
  have hfo : (fun z ↦ f z - (L.comp W) (e.symm (u z)).2) =o[𝓝 z₀] fun z ↦ (e.symm (u z)).2 := by
    refine ((((he₀ ▸ hν).comp (a₀, 0) heS).isLittleO_sub_apply_inr hg₀).comp_tendsto
      (hb₀ ▸ (e.continuousAt_symm hut).tendsto.comp hucont)).congr' ?_ EventuallyEq.rfl
    filter_upwards [hf, hev] with z hfz hz
    simp [hfz, e.right_inv hz]
  -- The normal coordinate solves a Cauchy–Riemann inequality on a disc about `z₀`.
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.1 (inter_mem (hD.mem_nhds hz₀) hev)
  have hmaps : MapsTo u (ball z₀ r) e.target := fun z hz ↦ (hrD hz).2
  have hur : ContDiffOn ℝ 1 u (ball z₀ r) := hu.mono fun z hz ↦ (hrD hz).1
  obtain ⟨M, hM, hle⟩ := exists_norm_fderiv_snd_symm_comp_add_I_smul_le (hc.of_le hℓ₁)
    (hcs.of_le hℓ₁) hC isOpen_ball hur hmaps fun z hz ↦ hCR z (hrD hz).1
  -- `L ∘ W` preserves orientation: `L` vanishes on the tangent line of `u₀`.
  have hL : L.comp (fderiv ℝ u₀ a₀) = 0 :=
    (hν.hasFDerivAt.comp a₀ hDu).unique
      ((hasFDerivAt_const (0 : ℂ) a₀).congr_of_eventuallyEq
        (hν₀.mono fun a ha ↦ by rwa [Function.comp_apply]))
  have hJW := coprod_holomorphicNormalFrame_apply_I_smul (W := W) (hsq a₀ ha₀) (hCR₀ a₀ ha₀)
  have hA : 0 < (L.comp W).det := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp]
    exact det_comp_pos_of_im_conj_mul_pos (Du := (fderiv ℝ u₀ a₀ : ℂ →ₗ[ℝ] V))
      (fun v ↦ by simpa using hbij.2 v) (fun p ↦ by simpa [hΘ] using hJW p)
      (by simpa using congr_arg ContinuousLinearMap.toLinearMap hL) hLn
  exact ⟨r, fun z ↦ (e.symm (u z)).2, M, L.comp W, hr, ((hcs.of_le hℓ₁).comp hur hmaps).snd, hM,
    hle, by simp [hb₀], hA, hfo⟩

/-- **Positivity of the local intersection number of two pseudoholomorphic discs.** Let `V` have
real dimension four, let `u₀` be a `J`-holomorphic disc of class `C^ℓ`, `2 ≤ ℓ`, on an open
`U ∋ a₀`, immersed at `a₀`, with `J` of class `C^ℓ` on an open `Ω ⊇ u₀ (U)`, and let `u` be a
`J`-holomorphic map of class `C¹` on an open `D ∋ z₀` with `u z₀ = u₀ a₀`. Let `ν : V → ℂ` be an
oriented normal coordinate of `u₀` at `u₀ a₀`: it vanishes on `u₀` near `a₀`, it is strictly
differentiable at `u₀ a₀` with derivative `L`, and `L` carries `n` and `J n` to a positive basis of
`ℂ`, `Im (conj (L n) L (J n)) > 0`, for some vector `n` (necessarily not tangent to `u₀` at `a₀`,
since `L` vanishes on that tangent line). If `f` agrees with `ν ∘ u` near `z₀` and does not vanish
identically near `z₀`, the local index of `f` at `z₀` is positive, for the same orientation `o` of
`ℂ` on source and target. In particular `z₀` is an isolated zero of `f`. -/
theorem localIndex_pos_of_cauchyRiemann (hV : finrank ℝ V = 4)
    (o : HomologicalOrientation ℂ ℂ 2) {U : Set ℂ} {Ω : Set V} {u₀ : ℂ → V} {a₀ : ℂ} {ℓ : ℕ∞ω}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hℓ : 2 ≤ ℓ) (hu₀ : ContDiffOn ℝ ℓ u₀ U)
    (hJ : ContDiffOn ℝ ℓ J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) {D : Set ℂ} {u : ℂ → V} {z₀ : ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D)
    (hu : ContDiffOn ℝ 1 u D) (hCR : ∀ z ∈ D, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (huz₀ : u z₀ = u₀ a₀) {ν : V → ℂ} {L : V →L[ℝ] ℂ} (hν : HasStrictFDerivAt ν L (u₀ a₀))
    (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0) {n : V}
    (hLn : 0 < (conj (L n) * L (J (u₀ a₀) n)).im) {f : C(ℂ, ℂ)}
    (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) (hne : ∃ᶠ z in 𝓝 z₀, f z ≠ 0) :
    0 < o.localIndex o f z₀ := by
  obtain ⟨r, b, M, A, hr, hb, hM, hle, hb₀, hA, hfo⟩ :=
    exists_isLittleO_sub_apply_of_cauchyRiemann hV hU hΩ ha₀ hℓ hu₀ hJ hu₀Ω hsq hCR₀ hdu₀
      hD hz₀ hu hCR huz₀ hν hν₀ hLn hf
  exact o.localIndex_pos_of_isLittleO_of_norm_le isOpen_ball hb hM hle (mem_ball_self hr) hb₀ hA hfo
    hne

/-- **The local intersection number of two pseudoholomorphic discs is `1` exactly when they are
transverse.** In the setting of `TauCeti.localIndex_pos_of_cauchyRiemann`, except that `f = ν ∘ u`
may vanish identically near `z₀`, the local index of `f` at `z₀` is `1` if and only if the tangent
plane of `u₀` at `a₀` and the range of `du (z₀)` are complementary. So the local intersection number
at an isolated intersection is at least `2` if the discs are tangent there, or if `z₀` is a critical
point of `u`. -/
theorem localIndex_eq_one_iff_of_cauchyRiemann (hV : finrank ℝ V = 4)
    (o : HomologicalOrientation ℂ ℂ 2) {U : Set ℂ} {Ω : Set V} {u₀ : ℂ → V} {a₀ : ℂ} {ℓ : ℕ∞ω}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hℓ : 2 ≤ ℓ) (hu₀ : ContDiffOn ℝ ℓ u₀ U)
    (hJ : ContDiffOn ℝ ℓ J Ω) (hu₀Ω : MapsTo u₀ U Ω)
    (hsq : ∀ a ∈ U, ∀ v, J (u₀ a) (J (u₀ a) v) = -v)
    (hCR₀ : ∀ a ∈ U, fderiv ℝ u₀ a 1 + J (u₀ a) (fderiv ℝ u₀ a I) = 0)
    (hdu₀ : fderiv ℝ u₀ a₀ ≠ 0) {D : Set ℂ} {u : ℂ → V} {z₀ : ℂ} (hD : IsOpen D) (hz₀ : z₀ ∈ D)
    (hu : ContDiffOn ℝ 1 u D) (hCR : ∀ z ∈ D, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0)
    (huz₀ : u z₀ = u₀ a₀) {ν : V → ℂ} {L : V →L[ℝ] ℂ} (hν : HasStrictFDerivAt ν L (u₀ a₀))
    (hν₀ : ∀ᶠ a in 𝓝 a₀, ν (u₀ a) = 0) {n : V}
    (hLn : 0 < (conj (L n) * L (J (u₀ a₀) n)).im) {f : C(ℂ, ℂ)}
    (hf : ∀ᶠ z in 𝓝 z₀, f z = ν (u z)) :
    o.localIndex o f z₀ = 1 ↔ IsCompl (fderiv ℝ u₀ a₀).range (fderiv ℝ u z₀).range := by
  obtain ⟨r, b, M, A, hr, hb, hM, hle, hb₀, hA, hfo⟩ :=
    exists_isLittleO_sub_apply_of_cauchyRiemann hV hU hΩ ha₀ hℓ hu₀ hJ hu₀Ω hsq hCR₀ hdu₀
      hD hz₀ hu hCR huz₀ hν hν₀ hLn hf
  -- `f` agrees with `ν ∘ u` near `z₀`, so its derivative there is `L ∘ du (z₀)`.
  have hfd := ((huz₀ ▸ hν.hasFDerivAt).comp z₀ ((hu.differentiableOn one_ne_zero z₀
    hz₀).differentiableAt (hD.mem_nhds hz₀)).hasFDerivAt).congr_of_eventuallyEq hf
  have hℓ₀ : ℓ ≠ 0 := by rintro rfl; simp at hℓ
  have hL : L.comp (fderiv ℝ u₀ a₀) = 0 :=
    (hν.hasFDerivAt.comp a₀ ((hu₀.differentiableOn hℓ₀ a₀ ha₀).differentiableAt
      (hU.mem_nhds ha₀)).hasFDerivAt).unique
        ((hasFDerivAt_const (0 : ℂ) a₀).congr_of_eventuallyEq
          (hν₀.mono fun a ha ↦ by rwa [Function.comp_apply]))
  rw [o.localIndex_eq_one_iff_of_isLittleO_of_norm_le isOpen_ball hb hM hle (mem_ball_self hr) hb₀
    hA hfo hfd]
  exact comp_ne_zero_iff_isCompl_range hV (hsq a₀ ha₀) (hCR₀ a₀ ha₀) (huz₀ ▸ hCR z₀ hz₀) hdu₀ hL hLn

end TauCeti
