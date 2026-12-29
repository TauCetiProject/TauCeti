/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted from: `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Basic.lean`
  (strong countable-additivity tail argument modeled on `norm_sq_partialSum_sub` and
  `tendsto_sum_proj_of_pairwise_disjoint`).
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5, qwen3.8-27b-dbirks-hyperqwen-huge
-/
/-
Adapted from: Spectra (https://github.com/adambornemann-glitch/Spectra),
  `Spectra/ProjValMeasure/Basic.lean` at commit
  `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`.
Copyright (c) 2026 Spectra Formalization Project.
Authors: Adam Bornemann
Released under the Apache 2.0 license.
-/
module

public import TauCeti.Analysis.CStarAlgebra.Stinespring.Basic
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.CompletelyPositive
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
import TauCeti.Analysis.CStarAlgebra.Stinespring.Uniqueness
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Naimark's dilation theorem

Every positive operator-valued measure (POVM) `E` on a measurable space `X`, acting on a complex
Hilbert space `H`, is the compression of a projection-valued measure (PVM) `Q` on a larger
Hilbert space `K` by an isometry `V : H →L[ℂ] K`: `E(B) = (Q(B)).compression V` (that is,
`V† ∘L Q(B) ∘L V`) for every measurable set `B ⊆ X`. Moreover, `K` can be chosen minimal, in the
sense that the linear span of `{Q(B) (V ξ) | B measurable, ξ ∈ H}` is dense in `K`, and any two
minimal dilations are intertwined by a unique unitary preserving the isometric embedding and every
spectral projection.

The proof applies Stinespring's dilation theorem (`CompletelyPositiveMap.stinespring` and
`CompletelyPositiveMap.existsUnique_unitary_of_minimal`) to the completely positive integral map
`E.integralCP` from `TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.CompletelyPositive`. The
resulting `⋆`-representation restricts on indicators to a finitely additive orthogonal-projection
family; strong countable additivity on the minimal dilation space follows from countable additivity
of the diagonal measures `E.diag ξ` on the dense span of `{Q(S) (V ξ)}` together with the uniform
norm bound on projection tails.

## Main declarations

* `PosOpValMeasure.naimark`: existential statement of minimal Naimark dilation.
* `PosOpValMeasure.Naimark`, `naimarkOp`, `naimarkPVM`: a chosen minimal Naimark dilation of `E`.
* `PosOpValMeasure.isometry_naimarkOp`, `naimark_effect`, `integral_eq_of_naimark_effect`,
  `naimark_integral`, `topologicalClosure_span_naimark`: isometry, compression identities (on sets
  and bounded Borel symbols), and minimality.
* `PosOpValMeasure.isometry_of_naimark_effect`: any dilation identity forces `V` to be an isometry.
* `PosOpValMeasure.existsUnique_unitary_of_minimal`, `naimarkEquiv`, `naimarkEquiv_unique`,
  `existsUnique_naimarkEquiv`: unitary uniqueness of minimal Naimark dilations.
* `PosOpValMeasure.subsingleton_naimark`: zero dilation when `H` is trivial.
* `ProjValMeasure.toPosOpValMeasure_dilation_eq`,
  `ProjValMeasure.toPosOpValMeasure_dilation_minimal`, and
  `ProjValMeasure.existsUnique_unitary_of_minimal_toPosOpValMeasure`: a PVM is its own minimal
  Naimark dilation.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Theorem 4.6.
* M. A. Naimark, *On a representation of additive operator set functions*, C. R. (Doklady) Acad.
  Sci. URSS 41 (1943), 359–361.
* W. F. Stinespring, *Positive functions on C⋆-algebras*, Proc. Amer. Math. Soc. 6 (1955),
  211–216, Theorems 1, 3, and 4.
-/

public section

universe u v w w'

open MeasureTheory Filter Topology Function
open scoped ComplexOrder CStarAlgebra InnerProductSpace ENNReal

namespace TauCeti

section Helpers

variable {X : Type*} [MeasurableSpace X]
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma proj_congr_of_eq (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    {B₁ B₂ : Set X} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (h : B₁ = B₂) :
    q B₁ hB₁ = q B₂ hB₂ := by
  subst h; rfl

private lemma pairwise_starOrtho_of_disjoint
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (hempty : q ∅ MeasurableSet.empty = 0)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) :
    Pairwise (fun i j => IsStarOrtho (q (f i) (hf i)) (q (f j) (hf j))) := by
  intro i j hij
  refine (hstar (f i) (hf i)).isSelfAdjoint.isStarOrtho_iff.2 ⟨?_, ?_⟩
  · rw [hinter, proj_congr_of_eq q _ MeasurableSet.empty (hdisj hij).inter_eq, hempty]
  · rw [hinter, proj_congr_of_eq q _ MeasurableSet.empty (hdisj hij.symm).inter_eq, hempty]

private lemma norm_sq_proj_apply_of_inter
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K)
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (heff : ∀ B hB, (q B hB).compression V = E.effect B hB)
    {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C) (ξ : H) :
    ‖q C hC (q B hB (V ξ))‖ ^ 2 = ((E.diag ξ).restrict B C).toReal := by
  have hinner : ((‖q C hC (q B hB (V ξ))‖ ^ 2 : ℝ) : ℂ) =
      (((E.diag ξ).restrict B C).toReal : ℂ) := by
    rw [← mul_apply_eq_comp, hinter C B hC hB]
    have hproj : ((‖q (C ∩ B) (hC.inter hB) (V ξ)‖ ^ 2 : ℝ) : ℂ) =
        ⟪V ξ, q (C ∩ B) (hC.inter hB) (V ξ)⟫_ℂ := by
      simpa using ((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp
        (hstar (C ∩ B) (hC.inter hB))).inner_self_apply_eq_norm_sq (V ξ)).symm
    rw [hproj, ← ContinuousLinearMap.inner_compression_apply, heff, E.inner_effect,
      Measure.restrict_apply hC]
  exact_mod_cast hinner

private lemma tendsto_norm_tail_on_gen
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K)
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (hempty : q ∅ MeasurableSet.empty = 0)
    (heff : ∀ B hB, (q B hB).compression V = E.effect B hB)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f))
    (B : Set X) (hB : MeasurableSet B) (ξ : H) :
    Tendsto
      (fun N => ‖(q (⋃ n, f n) (MeasurableSet.iUnion hf) -
        ∑ k ∈ Finset.range N, q (f k) (hf k)) (q B hB (V ξ))‖)
      atTop (𝓝 0) := by
  have hPo := pairwise_starOrtho_of_disjoint q hstar hinter hempty hf hdisj
  have hPQ (k : ℕ) : q (f k) (hf k) * q (⋃ n, f n) (MeasurableSet.iUnion hf) = q (f k) (hf k) := by
    rw [hinter]
    exact proj_congr_of_eq q _ _ (Set.inter_eq_left.mpr (Set.subset_iUnion f k))
  refine tendsto_zero_of_sq_eq_measure_iUnion_sub_sum_range (μ := (E.diag ξ).restrict B)
    (fun k => (hf k).nullMeasurableSet) hdisj.aedisjoint (measure_ne_top _ _)
    (fun _ => norm_nonneg _) fun N => ?_
  rw [ContinuousLinearMap.norm_sub_sum_sq_of_isStarProjection
      (fun k _ => hstar _ _) (hPo.set_pairwise _) (fun k _ => hPQ k),
    norm_sq_proj_apply_of_inter E V q hstar hinter heff hB (MeasurableSet.iUnion hf)]
  simp_rw [norm_sq_proj_apply_of_inter E V q hstar hinter heff hB (hf _)]

private lemma tendsto_norm_tail_of_dense
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K)
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (hempty : q ∅ MeasurableSet.empty = 0)
    (heff : ∀ B hB, (q B hB).compression V = E.effect B hB)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = q B hB (V ξ)}).topologicalClosure = ⊤)
    {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (x : K) :
    Tendsto
      (fun N => (∑ k ∈ Finset.range N, q (f k) (hf k)) x)
      atTop (𝓝 (q (⋃ n, f n) (MeasurableSet.iUnion hf) x)) := by
  let R (N : ℕ) := q (⋃ n, f n) (MeasurableSet.iUnion hf) - ∑ k ∈ Finset.range N, q (f k) (hf k)
  have hPo := pairwise_starOrtho_of_disjoint q hstar hinter hempty hf hdisj
  have hPQ (k : ℕ) : q (f k) (hf k) * q (⋃ n, f n) (MeasurableSet.iUnion hf) = q (f k) (hf k) := by
    rw [hinter]
    exact proj_congr_of_eq q _ _ (Set.inter_eq_left.mpr (Set.subset_iUnion f k))
  have hR_star (N : ℕ) : IsStarProjection (R N) :=
    ContinuousLinearMap.isStarProjection_sub_sum_of_isStarProjection
      (hstar _ _) (fun k _ => hstar _ _) (hPo.set_pairwise _) (fun k _ => hPQ k)
  let S := Submodule.span ℂ
    {y : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H), y = q B hB (V ξ)}
  have hspan (y : K) (hy : y ∈ (S : Set K)) : Tendsto (fun N => R N y) atTop (𝓝 0) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨B, hB, ξ, rfl⟩
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_norm_tail_on_gen E V q hstar hinter hempty heff hf hdisj B hB ξ)
    · simp
    · intro u v _ _ hu hv; simpa only [map_add, add_zero] using hu.add hv
    · intro c u _ hu; simpa only [map_smul, smul_zero] using hu.const_smul c
  have hR0 : Tendsto (fun N => R N x) atTop (𝓝 0) :=
    ContinuousLinearMap.tendsto_apply_of_dense
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr hmin) (f := R) (g := 0) (C := 1)
      (Eventually.of_forall fun N => (hR_star N).norm_le) (by simpa using hspan) x
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    (tendsto_zero_iff_norm_tendsto_zero.mp hR0).congr fun N => by
      simp [R, norm_sub_rev]

private lemma tsum_eNorm_sq_proj
    (E : PosOpValMeasure X H) (V : H →L[ℂ] K)
    (q : ∀ B : Set X, MeasurableSet B → (K →L[ℂ] K))
    (hstar : ∀ B hB, IsStarProjection (q B hB))
    (hinter : ∀ B₁ B₂ hB₁ hB₂, q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂))
    (hempty : q ∅ MeasurableSet.empty = 0)
    (heff : ∀ B hB, (q B hB).compression V = E.effect B hB)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = q B hB (V ξ)}).topologicalClosure = ⊤)
    (x : K) {f : ℕ → Set X} (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) :
    ‖q (⋃ n, f n) (MeasurableSet.iUnion hf) x‖ₑ ^ 2 = ∑' n, ‖q (f n) (hf n) x‖ₑ ^ 2 := by
  have hPo := pairwise_starOrtho_of_disjoint q hstar hinter hempty hf hdisj
  have htend := tendsto_norm_tail_of_dense E V q hstar hinter hempty heff hmin hf hdisj x
  have hsum_v : HasSum (fun n => q (f n) (hf n) x)
      (q (⋃ n, f n) (MeasurableSet.iUnion hf) x) :=
    (ContinuousLinearMap.summable_apply_of_isStarProjection
      (fun n => hstar _ _) hPo x).hasSum_iff_tendsto_nat.mpr <| by
        simpa only [sum_apply] using htend
  have hsum_sq : HasSum (fun n => ‖q (f n) (hf n) x‖ ^ 2)
      (‖q (⋃ n, f n) (MeasurableSet.iUnion hf) x‖ ^ 2) :=
    hasSum_norm_sq_of_pairwise_inner_eq_zero
      (fun _ _ hij => (hPo hij).inner_apply_apply_eq_zero x x) hsum_v
  have hconv (v : K) : ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]
  rw [← hconv, ← hsum_sq.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum_sq.summable]
  simp_rw [hconv]

private noncomputable def pvmOfStarAlgHom
    (E : PosOpValMeasure X H) (π : BoundedBorelFunction X →⋆ₐ[ℂ] (K →L[ℂ] K))
    (V : H →L[ℂ] K)
    (hdil : ∀ f, E.integral f = (π f).compression V)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (f : BoundedBorelFunction X) (ξ : H), x = π f (V ξ)}).topologicalClosure = ⊤) :
    { Q : ProjValMeasure X K //
      (∀ B hB, Q.proj B hB = π (BoundedBorelFunction.indicator B hB 1)) ∧
      (Submodule.span ℂ
        {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
          x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤ } := by
  let q (B : Set X) (hB : MeasurableSet B) : K →L[ℂ] K :=
    π (BoundedBorelFunction.indicator B hB 1)
  have huniv : q Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ K := by
    simp [q, BoundedBorelFunction.indicator_univ, ContinuousLinearMap.one_def]
  have hempty : q ∅ MeasurableSet.empty = 0 := by
    simp [q, BoundedBorelFunction.indicator_empty]
  have hinter (B₁ B₂ : Set X) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
      q B₁ hB₁ * q B₂ hB₂ = q (B₁ ∩ B₂) (hB₁.inter hB₂) := by
    dsimp only [q]; rw [← map_mul, BoundedBorelFunction.indicator_mul_indicator, mul_one]
  have hstar (B : Set X) (hB : MeasurableSet B) : IsStarProjection (q B hB) :=
    (isStarProjection_iff' (p := q B hB)).mpr
      ⟨(hinter B B hB hB).trans (proj_congr_of_eq q _ _ (Set.inter_self B)),
       by dsimp only [q]; rw [← map_star, BoundedBorelFunction.star_indicator_one]⟩
  have heff (B : Set X) (hB : MeasurableSet B) : (q B hB).compression V = E.effect B hB := by
    simpa [q, E.integral_indicator hB] using (hdil (BoundedBorelFunction.indicator B hB 1)).symm
  have hmin_q : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = q B hB (V ξ)}).topologicalClosure = ⊤ := by
    have hmin' : (Submodule.span ℂ
        {x : K | ∃ (ξ : H) (f : BoundedBorelFunction X),
          x = ((ContinuousLinearMap.apply ℂ K (V ξ)).toLinearMap.comp
            π.toLinearMap) f}).topologicalClosure = ⊤ := by
      convert hmin using 3
      ext x
      exact exists_comm
    have h := BoundedBorelFunction.topologicalClosure_span_indicator_apply_eq_top
      (fun ξ : H => (ContinuousLinearMap.apply ℂ K (V ξ)).toLinearMap.comp π.toLinearMap)
      (fun ξ => (ContinuousLinearMap.apply ℂ K (V ξ)).continuous.comp (map_continuous π))
      hmin'
    convert h using 3
    ext x
    exact ⟨fun ⟨B, hB, ξ, hx⟩ => ⟨ξ, B, hB, hx⟩, fun ⟨ξ, B, hB, hx⟩ => ⟨B, hB, ξ, hx⟩⟩
  refine ⟨{
    proj := q
    diag := fun x => Measure.ofMeasurable (fun B hB => ‖q B hB x‖ₑ ^ 2) (by simp [hempty])
      (fun _ hf hdisj => tsum_eNorm_sq_proj E V q hstar hinter hempty heff hmin_q x hf hdisj)
    diag_finite := fun x => ⟨by
      rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ, huniv,
        ContinuousLinearMap.id_apply]
      exact ENNReal.pow_lt_top eNorm_lt_top⟩
    inner_proj := fun B hB x => by
      rw [Measure.ofMeasurable_apply B hB, ENNReal.toReal_pow, toReal_eNorm]
      simpa using (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp
        (hstar B hB)).inner_self_apply_eq_norm_sq x
    proj_univ := huniv
    proj_inter := hinter }, fun _ _ => rfl, hmin_q⟩

private theorem stinespring_minimal_of_naimark_minimal
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤) :
    (Submodule.span ℂ
      {x : K | ∃ (f : BoundedBorelFunction X) (ξ : H),
        x = Q.integral f (V ξ)}).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← hmin]
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨B, hB, ξ, rfl⟩
  exact ⟨BoundedBorelFunction.indicator B hB 1, ξ, by simp [Q.integral_indicator hB]⟩

end Helpers

namespace PosOpValMeasure

variable {X : Type u} [MeasurableSpace X]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Existence and canonical dilation -/

/-- For any Naimark dilation `(K, V, Q)` of `E`, the bounded Borel integral satisfies the
compression identity `E.integral f = (Q.integral f).compression V`. -/
theorem integral_eq_of_naimark_effect (E : PosOpValMeasure X H)
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
    (hE : ∀ (B : Set X) (hB : MeasurableSet B),
      E.effect B hB = (Q.proj B hB).compression V)
    (f : BoundedBorelFunction X) :
    E.integral f = (Q.integral f).compression V := by
  have hcont : Continuous fun g : BoundedBorelFunction X => (Q.integral g).compression V := by
    simp_rw [ContinuousLinearMap.compression_def]
    exact ((ContinuousLinearMap.compL ℂ H K H V.adjoint).continuous).comp
      (((ContinuousLinearMap.compL ℂ H K K).flip V).continuous.comp Q.continuous_integral)
  refine (congrFun (E.eq_integral_of_continuous hcont fun s => ?_) f).symm
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    rw [SimpleFunc.const_zero, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
      map_smul, map_smul, Q.integral_indicator hB, E.integral_indicator hB, hE B hB,
      ContinuousLinearMap.compression_smul]
  | add _ hs₁ hs₂ =>
    rw [map_add, map_add, map_add, ContinuousLinearMap.compression_add, ← hs₁, ← hs₂]

private theorem existsUnique_stinespring_intertwiner
    {K₁ : Type w} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type w'} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (E : PosOpValMeasure X H) (V₁ : H →L[ℂ] K₁) (Q₁ : ProjValMeasure X K₁)
    (V₂ : H →L[ℂ] K₂) (Q₂ : ProjValMeasure X K₂)
    (hE₁ : ∀ B hB, E.effect B hB = (Q₁.proj B hB).compression V₁)
    (hmin₁ : (Submodule.span ℂ
      {x : K₁ | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₁.proj B hB (V₁ ξ)}).topologicalClosure = ⊤)
    (hE₂ : ∀ B hB, E.effect B hB = (Q₂.proj B hB).compression V₂)
    (hmin₂ : (Submodule.span ℂ
      {x : K₂ | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₂.proj B hB (V₂ ξ)}).topologicalClosure = ⊤) :
    ∃! U : K₁ ≃ₗᵢ[ℂ] K₂,
      (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧
      ∀ (f : BoundedBorelFunction X) (x : K₁), U (Q₁.integral f x) = Q₂.integral f (U x) := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  exact E.integralCP.existsUnique_unitary_of_minimal
    Q₁.integral.toNonUnitalStarAlgHom V₁ Q₂.integral.toNonUnitalStarAlgHom V₂
    (fun f => (E.integralCP_apply f).trans
      ((E.integral_eq_of_naimark_effect V₁ Q₁ hE₁ f).trans
        (ContinuousLinearMap.compression_def _ _)))
    (stinespring_minimal_of_naimark_minimal V₁ Q₁ hmin₁)
    (fun f => (E.integralCP_apply f).trans
      ((E.integral_eq_of_naimark_effect V₂ Q₂ hE₂ f).trans
        (ContinuousLinearMap.compression_def _ _)))
    (stinespring_minimal_of_naimark_minimal V₂ Q₂ hmin₂)

/-- The canonical minimal Naimark dilation Hilbert space of `E`, realized as the Stinespring
dilation space of `E.integralCP`. -/
abbrev Naimark (E : PosOpValMeasure X H) : Type (max u v) :=
  letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  E.integralCP.Stinespring

noncomputable instance instNormedAddCommGroupNaimark (E : PosOpValMeasure X H) :
    NormedAddCommGroup E.Naimark :=
  letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  inferInstance

noncomputable instance instInnerProductSpaceNaimark (E : PosOpValMeasure X H) :
    InnerProductSpace ℂ E.Naimark :=
  letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  inferInstance

instance instCompleteSpaceNaimark (E : PosOpValMeasure X H) :
    CompleteSpace E.Naimark :=
  letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  inferInstance

/-- The isometric embedding `H →L[ℂ] E.Naimark` of the canonical minimal Naimark dilation. -/
noncomputable def naimarkOp (E : PosOpValMeasure X H) : H →L[ℂ] E.Naimark :=
  letI : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  E.integralCP.stinespringOp

private noncomputable def naimarkPVMSubtype (E : PosOpValMeasure X H) :
    { Q : ProjValMeasure X E.Naimark //
      (∀ B hB, (Q.proj B hB).compression E.naimarkOp = E.effect B hB) ∧
      (Submodule.span ℂ
        {x : E.Naimark | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
          x = Q.proj B hB (E.naimarkOp ξ)}).topologicalClosure = ⊤ } := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  have hdil (f : BoundedBorelFunction X) :
      E.integral f = (E.integralCP.stinespringStarAlgHom f).compression E.naimarkOp := by
    rw [ContinuousLinearMap.compression_def, ← E.integralCP_apply f, naimarkOp]
    simpa only [CompletelyPositiveMap.coe_stinespringStarAlgHom] using
      (E.integralCP.stinespring_eq f).symm
  obtain ⟨Q, hQ, hminQ⟩ := pvmOfStarAlgHom E E.integralCP.stinespringStarAlgHom E.naimarkOp
    hdil (by
      simpa only [naimarkOp, CompletelyPositiveMap.coe_stinespringStarAlgHom] using
        E.integralCP.topologicalClosure_span_stinespring)
  exact ⟨Q, fun B hB => by
    simpa [hQ B hB, E.integral_indicator hB] using
      (hdil (BoundedBorelFunction.indicator B hB 1)).symm, hminQ⟩

/-- The projection-valued measure on `E.Naimark` of the canonical minimal Naimark dilation. -/
noncomputable def naimarkPVM (E : PosOpValMeasure X H) : ProjValMeasure X E.Naimark :=
  (E.naimarkPVMSubtype).val

/-- The canonical dilation operator `E.naimarkOp` is an isometry. -/
theorem isometry_naimarkOp (E : PosOpValMeasure X H) : Isometry E.naimarkOp := by
  let _ : PartialOrder (BoundedBorelFunction X) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (BoundedBorelFunction X) := CStarAlgebra.spectralOrderedRing _
  exact E.integralCP.isometry_stinespringOp_iff.mpr ((E.integralCP_apply 1).trans E.integral_one)

/-- The compression identity `(Q(B)).compression V = E(B)` for the canonical minimal Naimark
dilation. -/
@[simp]
theorem naimark_effect (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    (E.naimarkPVM.proj B hB).compression E.naimarkOp = E.effect B hB :=
  (E.naimarkPVMSubtype).property.1 B hB

/-- The integral compression identity `(Q.integral f).compression V = E.integral f` for the
canonical minimal Naimark dilation. -/
@[simp]
theorem naimark_integral (E : PosOpValMeasure X H) (f : BoundedBorelFunction X) :
    (E.naimarkPVM.integral f).compression E.naimarkOp = E.integral f :=
  (E.integral_eq_of_naimark_effect E.naimarkOp E.naimarkPVM
    (fun B hB => (E.naimark_effect B hB).symm) f).symm

/-- Minimality of the canonical Naimark dilation: the span of `{Q(B) (V ξ)}` is dense in
`E.Naimark`. -/
theorem topologicalClosure_span_naimark (E : PosOpValMeasure X H) :
    (Submodule.span ℂ
      {x : E.Naimark | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = E.naimarkPVM.proj B hB (E.naimarkOp ξ)}).topologicalClosure = ⊤ :=
  (E.naimarkPVMSubtype).property.2

/-- **Naimark's dilation theorem** on an arbitrary measurable space: every POVM `E` on `X` acting
on `H` is the compression of a PVM `Q` on a Hilbert space `K` by an isometry `V : H →L[ℂ] K`,
with `K` spanned densely by `{Q(B) (V ξ) | B measurable, ξ ∈ H}`. -/
theorem naimark (E : PosOpValMeasure X H) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : H →L[ℂ] K) (Q : ProjValMeasure X K),
      Isometry V ∧
      (∀ (B : Set X) (hB : MeasurableSet B),
        E.effect B hB = (Q.proj B hB).compression V) ∧
      (Submodule.span ℂ
        {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
          x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤ :=
  ⟨E.Naimark, inferInstance, inferInstance, inferInstance, E.naimarkOp, E.naimarkPVM,
    E.isometry_naimarkOp, fun B hB => (E.naimark_effect B hB).symm,
    E.topologicalClosure_span_naimark⟩

/-! ## Unitary uniqueness of minimal dilations -/

/-- Any dilation identity `E(B) = (Q(B)).compression V` automatically forces `V` to be an isometry
(by evaluating at `Set.univ`). -/
theorem isometry_of_naimark_effect {E : PosOpValMeasure X H}
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
    (hE : ∀ (B : Set X) (hB : MeasurableSet B),
      E.effect B hB = (Q.proj B hB).compression V) :
    Isometry V := by
  have huniv : V.adjoint.comp V = 1 := by
    rw [ContinuousLinearMap.one_def]
    simpa [ContinuousLinearMap.compression_def, Q.proj_univ, E.effect_univ] using
      (hE Set.univ MeasurableSet.univ).symm
  exact V.isometry_iff_adjoint_comp_self.mpr huniv

/-- Any two minimal Naimark dilations of `E` are intertwined by a unique unitary preserving the
isometric embedding and every spectral projection. -/
theorem existsUnique_unitary_of_minimal (E : PosOpValMeasure X H)
    {K₁ : Type w} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type w'} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (V₁ : H →L[ℂ] K₁) (Q₁ : ProjValMeasure X K₁)
    (V₂ : H →L[ℂ] K₂) (Q₂ : ProjValMeasure X K₂)
    (hE₁ : ∀ (B : Set X) (hB : MeasurableSet B),
      E.effect B hB = (Q₁.proj B hB).compression V₁)
    (hmin₁ : (Submodule.span ℂ
      {x : K₁ | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₁.proj B hB (V₁ ξ)}).topologicalClosure = ⊤)
    (hE₂ : ∀ (B : Set X) (hB : MeasurableSet B),
      E.effect B hB = (Q₂.proj B hB).compression V₂)
    (hmin₂ : (Submodule.span ℂ
      {x : K₂ | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q₂.proj B hB (V₂ ξ)}).topologicalClosure = ⊤) :
    ∃! U : K₁ ≃ₗᵢ[ℂ] K₂,
      (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : K₁), U (Q₁.proj B hB x) = Q₂.proj B hB (U x) := by
  obtain ⟨U, ⟨hUV, hUπ⟩, hUuniq⟩ :=
    existsUnique_stinespring_intertwiner E V₁ Q₁ V₂ Q₂ hE₁ hmin₁ hE₂ hmin₂
  refine ⟨U, ⟨hUV, fun B hB x => by
      simpa [Q₁.integral_indicator hB, Q₂.integral_indicator hB] using
        hUπ (BoundedBorelFunction.indicator B hB 1) x⟩,
    fun W ⟨hWV, hWQ⟩ => hUuniq W ⟨hWV, fun f x => ?_⟩⟩
  have hcl : IsClosed {g : BoundedBorelFunction X | W (Q₁.integral g x) = Q₂.integral g (W x)} :=
    isClosed_eq
      (W.continuous.comp
        ((ContinuousLinearMap.apply ℂ K₁ x).continuous.comp Q₁.continuous_integral))
      ((ContinuousLinearMap.apply ℂ K₂ (W x)).continuous.comp Q₂.continuous_integral)
  refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f hcl fun s => ?_
  rw [Q₁.integral_ofSimpleFunc, Q₂.integral_ofSimpleFunc, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [smul_apply, map_smul]
  exact congrArg (c • ·) (hWQ (s ⁻¹' {c}) (s.measurableSet_fiber c) x)

section Minimal

variable (E : PosOpValMeasure X H)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
  (hE : ∀ (B : Set X) (hB : MeasurableSet B),
    E.effect B hB = (Q.proj B hB).compression V)
  (hmin : (Submodule.span ℂ
    {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
      x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤)

include hE hmin in
/-- Existence and uniqueness of the unitary intertwiner from `E.Naimark` to any minimal Naimark
dilation `(K, V, Q)` of `E`. -/
theorem existsUnique_naimarkEquiv :
    ∃! U : E.Naimark ≃ₗᵢ[ℂ] K,
      (∀ ξ, U (E.naimarkOp ξ) = V ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : E.Naimark),
        U (E.naimarkPVM.proj B hB x) = Q.proj B hB (U x) :=
  E.existsUnique_unitary_of_minimal E.naimarkOp E.naimarkPVM V Q
    (fun B hB => (E.naimark_effect B hB).symm) E.topologicalClosure_span_naimark hE hmin

/-- The unique unitary equivalence from `E.Naimark` to any minimal Naimark dilation `(K, V, Q)`
of `E`. -/
noncomputable def naimarkEquiv : E.Naimark ≃ₗᵢ[ℂ] K :=
  (E.existsUnique_naimarkEquiv V Q hE hmin).choose

/-- `E.naimarkEquiv` sends the canonical embedding `E.naimarkOp` to `V`. -/
@[simp]
theorem naimarkEquiv_naimarkOp (ξ : H) :
    E.naimarkEquiv V Q hE hmin (E.naimarkOp ξ) = V ξ :=
  (E.existsUnique_naimarkEquiv V Q hE hmin).choose_spec.1.1 ξ

/-- `E.naimarkEquiv` intertwines the canonical PVM with `Q`. -/
@[simp]
theorem naimarkEquiv_intertwines (B : Set X) (hB : MeasurableSet B) (x : E.Naimark) :
    E.naimarkEquiv V Q hE hmin (E.naimarkPVM.proj B hB x) =
      Q.proj B hB (E.naimarkEquiv V Q hE hmin x) :=
  (E.existsUnique_naimarkEquiv V Q hE hmin).choose_spec.1.2 B hB x

/-- Any unitary `U : E.Naimark ≃ₗᵢ[ℂ] K` intertwining the embedding and every spectral projection
equals `E.naimarkEquiv`. -/
theorem naimarkEquiv_unique (U : E.Naimark ≃ₗᵢ[ℂ] K)
    (hV : ∀ ξ, U (E.naimarkOp ξ) = V ξ)
    (hQ : ∀ (B : Set X) (hB : MeasurableSet B) (x : E.Naimark),
      U (E.naimarkPVM.proj B hB x) = Q.proj B hB (U x)) :
    U = E.naimarkEquiv V Q hE hmin :=
  (E.existsUnique_naimarkEquiv V Q hE hmin).choose_spec.2 U ⟨hV, hQ⟩

end Minimal

/-- On a trivial Hilbert space, the canonical minimal Naimark dilation space is trivial. -/
instance subsingleton_naimark [Subsingleton H] (E : PosOpValMeasure X H) :
    Subsingleton E.Naimark := by
  have hbot : Submodule.span ℂ
      {x : E.Naimark | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = E.naimarkPVM.proj B hB (E.naimarkOp ξ)} = ⊥ := by
    refine le_bot_iff.mp (Submodule.span_le.mpr ?_)
    rintro _ ⟨B, hB, ξ, rfl⟩
    simp [Subsingleton.elim ξ 0]
  have htop : (⊥ : Submodule ℂ E.Naimark) = ⊤ := by
    rw [← E.topologicalClosure_span_naimark, hbot]
    exact le_antisymm bot_le
      (Submodule.topologicalClosure_minimal ⊥ le_rfl (isClosed_singleton (x := (0 : E.Naimark))))
  exact (subsingleton_iff_forall_eq 0).mpr fun x =>
    (Submodule.mem_bot ℂ).mp (htop.symm ▸ Submodule.mem_top (x := x))

end PosOpValMeasure

namespace ProjValMeasure

variable {X : Type u} [MeasurableSpace X]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A projection-valued measure `P` satisfies the Naimark compression identity for itself with
`V = id`. -/
theorem toPosOpValMeasure_dilation_eq (P : ProjValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    P.toPosOpValMeasure.effect B hB = (P.proj B hB).compression (ContinuousLinearMap.id ℂ H) := by
  rw [toPosOpValMeasure_effect, ContinuousLinearMap.compression_id]

/-- A projection-valued measure `P` is minimal as a Naimark dilation of itself with `V = id`. -/
theorem toPosOpValMeasure_dilation_minimal (P : ProjValMeasure X H) :
    (Submodule.span ℂ
      {x : H | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = P.proj B hB (ContinuousLinearMap.id ℂ H ξ)}).topologicalClosure = ⊤ :=
  eq_top_iff.mpr fun x _ => Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨Set.univ, MeasurableSet.univ, x, by simp [P.proj_univ]⟩)

/-- Any minimal Naimark dilation of a PVM `P` is uniquely unitarily equivalent to `(H, id, P)`. -/
theorem existsUnique_unitary_of_minimal_toPosOpValMeasure (P : ProjValMeasure X H)
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →L[ℂ] K) (Q : ProjValMeasure X K)
    (hE : ∀ (B : Set X) (hB : MeasurableSet B),
      P.toPosOpValMeasure.effect B hB = (Q.proj B hB).compression V)
    (hmin : (Submodule.span ℂ
      {x : K | ∃ (B : Set X) (hB : MeasurableSet B) (ξ : H),
        x = Q.proj B hB (V ξ)}).topologicalClosure = ⊤) :
    ∃! U : H ≃ₗᵢ[ℂ] K,
      (∀ ξ, U ξ = V ξ) ∧
      ∀ (B : Set X) (hB : MeasurableSet B) (x : H), U (P.proj B hB x) = Q.proj B hB (U x) :=
  P.toPosOpValMeasure.existsUnique_unitary_of_minimal
    (ContinuousLinearMap.id ℂ H) P V Q
    P.toPosOpValMeasure_dilation_eq P.toPosOpValMeasure_dilation_minimal hE hmin

end ProjValMeasure

end TauCeti
