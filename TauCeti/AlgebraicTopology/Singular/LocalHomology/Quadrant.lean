/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Model
public import TauCeti.Topology.Homotopy.QuadrantComplement

/-!
# Local homology of compact sets in manifolds with corners

Let `V` be a real normed space and `ι` a finite type. The quadrant

`Q = {(v, t) ∈ V × ℝ^ι | t_i ≥ 0 for all i}`

is the local model of a topological manifold with corners of dimension `n = dim V + |ι|`, whose
corner coordinates are the `t_i`. This file proves that the local homology `Hₖ(Q, Q ∖ A)` of every
compact `A ⊆ Q` vanishes for `k > n` (`TauCeti.isZero_localHomology_quadrant_of_isCompact`), with
coefficients in a module, and transports this along charts: for a space locally homeomorphic to
open subsets of `Q`, local homology along compact sets vanishes above `n`
(`TauCeti.isZero_localHomology_of_isCompact_quadrant`). This is Hatcher's Lemma 3.27(b) for
manifolds with corners; the boundaryless case is `TauCeti.isZero_localHomology_of_isCompact`, and
the half-space case is `TauCeti.isZero_localHomology_of_isCompact_halfSpace`.

The proof runs Hatcher's Mayer–Vietoris argument over *boxes*
`C × ∏_i [a_i, b_i]`, intersected with `Q`, for compact convex `C ⊆ V`. They are closed under
intersections, and for the sup norm of `V × ℝ^ι` every closed ball of `Q` is one, so every
neighbourhood of a compact `A` contains a finite union of boxes covering `A`. There are two kinds
of boxes.

* **Interior boxes.** If every `a_i` is positive, the box lies in the open subset `t > 0` of `Q`,
  which is open in `V × ℝ^ι`, and its local homology is that of `V × ℝ^ι`, where it vanishes above
  the dimension (`TauCeti.isZero_localHomology_subtype_of_isOpen`).
* **Boundary boxes.** If `a_j ≤ 0` for some `j`, pushing points of `Q` in the direction of the
  corner coordinate `t_j` never enters the box from outside, and moves every point to the convex
  region `t_j ≥ b_j + 1` of `Q`, which misses the box. So `Q ∖ box` is contractible
  (`TauCeti.contractibleSpace_quadrant_diff`), and the local homology of `Q` along the box
  vanishes in every degree.

## Main results

* `TauCeti.isZero_localHomology_quadrant_prod_pi`: local homology of `Q` along a box vanishes
  above the dimension.
* `TauCeti.isZero_localHomology_quadrant_of_isCompact`: local homology of `Q` along compact sets
  vanishes above the dimension.
* `TauCeti.isZero_localHomology_of_homeomorph_quadrant`: the same along compact subsets of an
  open set homeomorphic to an open subset of `Q`.
* `TauCeti.isZero_localHomology_of_homeomorph_prod_nnreal_quadrant`: the same for an open subset
  of `(V × ℝ≥0) × W × ℝ^ι` with `t ≥ 0`, whose half-line factor is one more corner coordinate.
* `TauCeti.isZero_localHomology_of_isCompact_quadrant`: the same along compact subsets of a space
  charted on `Q`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, Lemma 3.27.
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Section 4.2, where deformation
  spaces are topological manifolds with corners, and Appendix A.6.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module NNReal Set Topology

universe w

namespace TauCeti

/-! ### Boxes in the quadrant -/

section Boxes

variable {𝒞 : Type*} [Category 𝒞] [HasCoproducts.{w} 𝒞] [Abelian 𝒞] (R : 𝒞)
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type w} [Fintype ι] {n : ℕ}

/-- **Local homology of the quadrant along a box vanishes above the dimension.** Let `V` be a real
normed space and `ι` a finite type with `dim V + |ι| = n`, and let `C ⊆ V` be compact and convex.
For the box `K` of points `(v, t)` of the quadrant `Q = {t ≥ 0}` with `v ∈ C` and
`a_i ≤ t_i ≤ b_i`, `Hₖ(Q, Q ∖ K)` vanishes for `k > n`. If some `a_j ≤ 0`, it vanishes in every
degree, since `Q ∖ K` is contractible (`TauCeti.contractibleSpace_quadrant_diff`); otherwise `K`
lies in the open subset `t > 0` of `Q`, where local homology is that of `V × ℝ^ι`. -/
theorem isZero_localHomology_quadrant_prod_pi (hn : finrank ℝ V + Fintype.card ι = n)
    {C : Set V} (hCv : Convex ℝ C) (hCc : IsCompact C) (a b : ι → ℝ) {k : ℕ} (hk : n < k) :
    IsZero (localHomology R (Subtype.val ⁻¹' (C ×ˢ univ.pi fun i ↦ Icc (a i) (b i)) :
      Set ↥{m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}) k) := by
  set Q := {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}
  set P := C ×ˢ univ.pi fun i ↦ Icc (a i) (b i)
  -- The quadrant is the preimage of the cone `{t ≥ 0}` of `ℝ^ι` under the projection.
  have hQc : IsClosed Q := isClosed_Ici.preimage (continuous_snd (X := V) (Y := ι → ℝ))
  have hQv : Convex ℝ Q := (convex_Ici (0 : ι → ℝ)).linear_preimage (LinearMap.snd ℝ V (ι → ℝ))
  have hPc : IsCompact P := hCc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hKc : IsCompact (Subtype.val ⁻¹' P : Set Q) :=
    hQc.isClosedEmbedding_subtypeVal.isCompact_preimage hPc
  have hK : Subtype.val '' (Subtype.val ⁻¹' P : Set Q) = Q ∩ P := Subtype.image_preimage_coe Q P
  by_cases h : ∀ i, 0 < a i
  · -- An interior box lies in the subset `t > 0`, which is open in `V × ℝ^ι`.
    have hO : IsOpen {m : V × (ι → ℝ) | ∀ i, 0 < m.2 i} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
    refine isZero_localHomology_subtype_of_isOpen R (S := Q) (by rwa [finrank_prod,
      finrank_fintype_fun_eq_card]) hO (fun _ hm i ↦ (hm i).le) ?_ hKc
      (fun x hx i ↦ (h i).trans_le (hx.2 i (mem_univ i)).1) hk
    rw [hK]
    exact hQv.inter (hCv.prod (convex_pi fun _ _ ↦ convex_Icc _ _))
  · -- A boundary box, with `a_j ≤ 0`, has contractible complement.
    obtain ⟨j, hj⟩ := not_forall.1 h
    classical
    have : ContractibleSpace Q := hQv.contractibleSpace ⟨0, fun _ ↦ le_rfl⟩
    refine isZero_localHomology_of_contractibleSpace R (((IsEmbedding.subtypeVal.homeomorphImage
      _).trans (.setCongr image_val_compl)).contractibleSpace_iff.2 ?_) k
    rw [hK]
    refine contractibleSpace_quadrant_diff j (b j) (fun y hy ↦ (hy.2.2 j (mem_univ j)).2)
      fun y hy s hs hsy ↦ ⟨fun i ↦ ?_, ?_, fun i _ ↦ ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · simpa using hsy
      · simpa [Pi.single_eq_of_ne hij] using hy.1 i
    · simpa using hy.2.1
    · have hyi := hy.2.2 i (mem_univ i)
      rcases eq_or_ne i j with rfl | hij
      · simp only [Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one]
        exact ⟨by linarith [not_lt.1 hj], by linarith [hyi.2]⟩
      · simpa [Pi.single_eq_of_ne hij] using hyi

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- For the sup norm of `V × ℝ^ι`, a closed ball of the quadrant is a box. -/
private lemma closedBall_quadrant_eq (x : ↥{m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}) {r : ℝ}
    (hr : 0 ≤ r) : closedBall x r = Subtype.val ⁻¹'
      (closedBall (x : V × (ι → ℝ)).1 r ×ˢ
        univ.pi fun i ↦ Icc ((x : V × (ι → ℝ)).2 i - r) ((x : V × (ι → ℝ)).2 i + r)) := by
  have hpi : closedBall (x : V × (ι → ℝ)).2 r =
      univ.pi fun i ↦ Icc ((x : V × (ι → ℝ)).2 i - r) ((x : V × (ι → ℝ)).2 i + r) := by
    rw [closedBall_pi _ hr]
    simp only [Real.closedBall_eq_Icc]
  rw [← hpi, closedBall_prod_same]
  ext y
  simp [Subtype.dist_eq]

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- **Local homology of the quadrant along compact sets vanishes above the dimension.** Let `V` be
a real normed space and `ι` a finite type with `dim V + |ι| = n`. For every compact subset `A` of
the quadrant `Q = {(v, t) ∈ V × ℝ^ι | t ≥ 0}`, `Hₖ(Q, Q ∖ A)` vanishes for `k > n`. Every
neighbourhood of `A` contains a finite union of closed balls of `Q` covering `A`; these are boxes
(`TauCeti.isZero_localHomology_quadrant_prod_pi`), and so are their intersections, so the
Mayer–Vietoris sequence applies. -/
theorem isZero_localHomology_quadrant_of_isCompact (hn : finrank ℝ V + Fintype.card ι = n)
    {A : Set ↥{m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}} (hA : IsCompact A) {k : ℕ} (hk : n < k) :
    IsZero (localHomology N A k) := by
  set Q := {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}
  refine isZero_localHomology_of_forall_mem_nhdsSet N fun U hU ↦ ?_
  obtain ⟨t, r, ht, hAt⟩ :=
    (OpenPartialHomeomorph.refl Q).exists_finset_closedBall_cover hA (subset_univ _) hU
  simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, id_eq,
    image_id'] at ht hAt
  -- The boxes of the quadrant.
  let 𝒢 : Set (Set Q) := {G | ∃ (C : Set V) (a b : ι → ℝ), Convex ℝ C ∧ IsCompact C ∧
    G = Subtype.val ⁻¹' (C ×ˢ univ.pi fun i ↦ Icc (a i) (b i))}
  have hc : ∀ G ∈ 𝒢, IsClosed G := by
    rintro _ ⟨C, a, b, -, hC, rfl⟩
    exact (hC.isClosed.prod (isClosed_set_pi fun _ _ ↦ isClosed_Icc)).preimage
      continuous_subtypeVal
  have hi : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∩ G' ∈ 𝒢 := by
    rintro _ ⟨C, a, b, hCv, hC, rfl⟩ _ ⟨C', a', b', hCv', hC', rfl⟩
    refine ⟨C ∩ C', fun i ↦ a i ⊔ a' i, fun i ↦ b i ⊓ b' i, hCv.inter hCv',
      hC.inter_right hC'.isClosed, ?_⟩
    simp only [← preimage_inter, prod_inter_prod, ← pi_inter_distrib, Icc_inter_Icc]
  have hz : ∀ G ∈ 𝒢, ∀ k, n < k → IsZero (localHomology N G k) := by
    rintro _ ⟨C, a, b, hCv, hC, rfl⟩ k hk
    exact isZero_localHomology_quadrant_prod_pi N hn hCv hC a b hk
  refine ⟨⋃ x ∈ t, closedBall x (r x), hAt, iUnion₂_subset fun x hx ↦ (ht x hx).2.2.2,
    isZero_localHomology_biUnion hc hi hz t (fun x hx ↦ ?_) hk⟩
  exact ⟨_, _, _, convex_closedBall _ _, isCompact_closedBall _ _,
    closedBall_quadrant_eq x (ht x hx).2.1.le⟩

variable {M : Type w} [TopologicalSpace M] [T2Space M]

/-- **Local homology along compact subsets of a quadrant chart vanishes above the dimension.** Let
`U` be an open subset of a Hausdorff space `M`, homeomorphic to `O ∩ Q` for an open subset `O` of
`V × ℝ^ι` and the quadrant `Q = {t ≥ 0}`, with `dim V + |ι| = n`. For every compact `B ⊆ U`,
`Hₖ(M, M ∖ B)` vanishes for `k > n`: excision along `U` and along the open subset `O ∩ Q` of `Q`
computes it in `Q` (`TauCeti.isZero_localHomology_quadrant_of_isCompact`). -/
theorem isZero_localHomology_of_homeomorph_quadrant (hn : finrank ℝ V + Fintype.card ι = n)
    {U : Set M} (hU : IsOpen U) {O : Set (V × (ι → ℝ))} (hO : IsOpen O)
    (φ : U ≃ₜ ↥(O ∩ {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i})) {B : Set M} (hB : IsCompact B)
    (hBU : B ⊆ U) {k : ℕ} (hk : n < k) : IsZero (localHomology N B k) := by
  set Q := {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}
  -- The inclusion of `U` into `M`, and `U` as an open subset of `Q` through `φ`.
  let j : C(U, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal
  let e : C(U, Q) := ⟨inclusion inter_subset_right ∘ φ, by fun_prop⟩
  have he : IsOpenEmbedding e := by
    refine (IsOpenEmbedding.inclusion inter_subset_right ?_).comp φ.isOpenEmbedding
    have : (Subtype.val : Q → V × (ι → ℝ)) ⁻¹' (O ∩ Q) = Subtype.val ⁻¹' O := by
      ext x
      simp
    exact this ▸ hO.preimage continuous_subtypeVal
  have hB' : IsCompact (j ⁻¹' B) := (hj.isInducing.isCompact_preimage_iff fun x hx ↦
    ⟨⟨x, hBU hx⟩, rfl⟩).2 hB
  refine (isZero_localHomology_iff_of_isOpenEmbedding N j hj rfl hB.isClosed
    (fun x hx ↦ ⟨⟨x, hBU hx⟩, rfl⟩) k).1 ?_
  exact (isZero_localHomology_iff_of_isOpenEmbedding N e he (he.injective.preimage_image _)
    (hB'.image e.continuous).isClosed (image_subset_range _ _) k).2
    (isZero_localHomology_quadrant_of_isCompact N hn (hB'.image e.continuous) hk)

/-- **Local homology of a compact subset of a manifold with corners vanishes above the
dimension** (Hatcher, Lemma 3.27(b), for manifolds with corners). Let `M` be a Hausdorff space
charted on the quadrant `{(v, t) ∈ V × ℝ^ι | t ≥ 0}`, with `dim V + |ι| = n`. For every compact
`A ⊆ M`, `Hₖ(M, M ∖ A)` vanishes for `k > n`. -/
theorem isZero_localHomology_of_isCompact_quadrant
    [ChartedSpace ↥{m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i} M] (hn : finrank ℝ V + Fintype.card ι = n)
    {A : Set M} (hA : IsCompact A) {k : ℕ} (hk : n < k) : IsZero (localHomology N A k) := by
  set Q := {m : V × (ι → ℝ) | ∀ i, 0 ≤ m.2 i}
  refine isZero_localHomology_of_isCompact_of_forall_mem_nhds N (fun x ↦ ?_) hA hk
  -- The chart at `x`, as a homeomorphism from its source onto an open subset of `Q`.
  let φ := chartAt Q x
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 φ.open_target
  let ψ : φ.source ≃ₜ ↥(O ∩ Q) := φ.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr hOt.symm).trans (IsEmbedding.subtypeVal.homeomorphImage _)) |>.trans
      (.setCongr (by rw [Subtype.image_preimage_coe, inter_comm]))
  exact ⟨φ.source, chart_source_mem_nhds Q x, fun B hB hBc k hk ↦
    isZero_localHomology_of_homeomorph_quadrant N hn φ.open_source hO ψ hBc hB hk⟩

end Boxes

/-! ### Corner charts with a half-line factor -/

section HalfLine

universe v

variable {Λ : Type (max v w)} [Ring Λ] (N : ModuleCat.{max v w} Λ)
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : Type (max v w)} [Fintype ι] {M : Type (max v w)} [TopologicalSpace M] [T2Space M] {n : ℕ}

/-- **Local homology along compact subsets of a corner chart with a half-line factor vanishes
above the dimension.** Let `U` be an open subset of a Hausdorff space `M`, homeomorphic to `O ∩ Q`
for an open subset `O` of `(V × ℝ≥0) × W × ℝ^ι` and the quadrant `Q = {t ≥ 0}` of its last factor,
with `dim V + 1 + dim W + |ι| = n`. For every compact `B ⊆ U`, `Hₖ(M, M ∖ B)` vanishes for `k > n`:
the half-line `ℝ≥0` is one more corner coordinate, so `Q` is the quadrant of
`(V × W) × ℝ^(Option ι)` (`TauCeti.isZero_localHomology_of_homeomorph_quadrant`). Such charts are
the corner charts of manifolds with corners whose first factor is a half-space
`EuclideanHalfSpace (m + 1) ≃ₜ ℝ^m × ℝ≥0`. -/
theorem isZero_localHomology_of_homeomorph_prod_nnreal_quadrant
    (hn : finrank ℝ V + 1 + finrank ℝ W + Fintype.card ι = n) {U : Set M} (hU : IsOpen U)
    {O : Set ((V × ℝ≥0) × W × (ι → ℝ))} (hO : IsOpen O)
    (φ : U ≃ₜ ↥(O ∩ {m : (V × ℝ≥0) × W × (ι → ℝ) | ∀ i, 0 ≤ m.2.2 i})) {B : Set M}
    (hB : IsCompact B) (hBU : B ⊆ U) {k : ℕ} (hk : n < k) : IsZero (localHomology N B k) := by
  -- The half-line coordinate becomes the corner coordinate at `none`.
  let f : (V × ℝ≥0) × W × (ι → ℝ) → (V × W) × (Option ι → ℝ) :=
    fun m ↦ ((m.1.1, m.2.1), fun o ↦ o.elim (m.1.2 : ℝ) m.2.2)
  let g : (V × W) × (Option ι → ℝ) → (V × ℝ≥0) × W × (ι → ℝ) :=
    fun m ↦ ((m.1.1, (m.2 none).toNNReal), m.1.2, fun i ↦ m.2 (some i))
  have hf : Continuous f := by
    refine (continuous_fst.fst.prodMk continuous_snd.fst).prodMk (continuous_pi fun o ↦ ?_)
    cases o with
    | none => exact NNReal.continuous_coe.comp continuous_fst.snd
    | some i => exact (continuous_apply i).comp continuous_snd.snd
  have hg : Continuous g :=
    (continuous_fst.fst.prodMk (continuous_real_toNNReal.comp ((continuous_apply none).comp
      continuous_snd))).prodMk (continuous_fst.snd.prodMk (continuous_pi fun i ↦
        (continuous_apply (some i)).comp continuous_snd))
  have hgf : ∀ m, g (f m) = m := fun m ↦ by simp [f, g]
  have hfg : ∀ m : (V × W) × (Option ι → ℝ), 0 ≤ m.2 none → f (g m) = m := fun m hm ↦ by
    refine Prod.ext rfl (funext fun o ↦ ?_)
    cases o with
    | none => exact Real.coe_toNNReal _ hm
    | some i => rfl
  let ψ : ↥(O ∩ {m : (V × ℝ≥0) × W × (ι → ℝ) | ∀ i, 0 ≤ m.2.2 i}) ≃ₜ
      ↥(g ⁻¹' O ∩ {m : (V × W) × (Option ι → ℝ) | ∀ i, 0 ≤ m.2 i}) :=
    { toFun m := ⟨f m.val, by rw [mem_preimage, hgf]; exact m.property.1, fun o ↦ by
        cases o with
        | none => exact NNReal.coe_nonneg _
        | some i => exact m.property.2 i⟩
      invFun m := ⟨g m.val, m.property.1, fun i ↦ m.property.2 (some i)⟩
      left_inv m := Subtype.ext (hgf m.val)
      right_inv m := Subtype.ext (hfg m.val (m.property.2 none))
      continuous_toFun := (hf.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hg.comp continuous_subtypeVal).subtype_mk _ }
  refine isZero_localHomology_of_homeomorph_quadrant N ?_ hU (hO.preimage hg) (φ.trans ψ) hB hBU hk
  rw [finrank_prod, Fintype.card_option]
  lia

end HalfLine

end TauCeti
