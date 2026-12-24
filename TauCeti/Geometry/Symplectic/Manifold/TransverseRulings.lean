/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.TransverseRulings
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Symplectic.ComplexPlanes
import TauCeti.Geometry.Symplectic.Manifold.Prod.RelativeMoser
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Symplectic forms and the diffeomorphism built from two transverse rulings

Let `X` be a manifold with two transverse rulings by surfaces, the fibres of `q : X → A` and
`p : X → B`, and let `F : S × T → X` be the diffeomorphism built by intersecting their leaves
(`TauCeti.IsTransverseRulingPair.intersectionDiffeomorph`) from a parametrized fibre `u : S → X` of
`p` and a parametrized fibre `v : T → X` of `q`. Let `Ω` be a two-form on `X`. This file shows that
`F^* Ω` is positive on both coordinate planes `T_z S × 0` and `0 × T_w T` at *every* point, and
deduces that `(X, Ω)` is a product when `F^* Ω` has the de Rham class of a product form.

**Positivity.** The slice `F(·, w)` parametrizes the leaf of `p` through `v w`, so it carries
`T_z S` onto the tangent plane `ker dp` of that leaf. If `Ω` is nondegenerate on these planes, then
for vectors `ξ, ξ'` spanning `T_z S` the number `Ω(dF(ξ, 0), dF(ξ', 0))` is a continuous function of
`w ∈ T` without zeros, hence of constant sign when `T` is connected. At the point `w₀` where the
seed `v` meets the seed `u` the slice is `u` itself, so the sign is that of `u^* Ω`
(`TauCeti.IsTransverseRulingPair.eval₂_mpullback_intersectionDiffeomorph_left_pos`). When `Ω` tames
an almost complex structure `J` for which the leaves are complex curves, `Ω` is nondegenerate on the
leaves, and `u^* Ω` is positive for a pseudoholomorphic seed
(`TauCeti.IsTransverseRulingPair.eval₂_mpullback_intersectionDiffeomorph_left_pos_of_tames`). That
`F` is a diffeomorphism, or has degree one, would not be enough: the sign on each coordinate plane
is a separate condition, and here it is propagated from the seeds.

**The square.** Two transverse complex planes of a tame `J` carry `Ω² > 0`
(`ContinuousAlternatingMap.wedgePow_two_apply_pos_of_mem_span_pair`), so `(F^* Ω)²` is positive for
the product orientation
(`TauCeti.IsTransverseRulingPair.wedgePow_two_apply_mpullback_intersectionDiffeomorph_pos`).

**Moser's argument.** These are the hypotheses of the mixed-wedge lemma, by which every form on the
segment from a product form `pr₁^* σ + pr₂^* τ` to `F^* Ω` is symplectic
(`TauCeti.SmoothTwoForm.isSymplectic_prod_add_smul_sub`). If the two forms are cohomologous and the
surfaces are compact, Moser's theorem corrects `F` to a diffeomorphism `S × T → X` which pulls `Ω`
back to the product form
(`TauCeti.IsTransverseRulingPair.exists_mpullback_trans_intersectionDiffeomorph_eq_prod`).

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.HasComplexFibers`: the fibres of a map are complex for an
  almost complex structure, as for a ruling by pseudoholomorphic curves
  (`TauCeti.SmoothAlmostComplexStructure.hasComplexFibers_of_forall_exists`).

## Main results

* `TauCeti.SmoothTwoForm.Tames.eval₂_mfderiv_pos`: a pseudoholomorphic immersion of a surface
  pulls a taming form back to a positive form.
* `TauCeti.IsTransverseRulingPair.eval₂_mpullback_intersectionDiffeomorph_left_pos`,
  `TauCeti.IsTransverseRulingPair.eval₂_mpullback_intersectionDiffeomorph_right_pos`: `F^* Ω` is
  positive on the coordinate planes when `Ω` is nondegenerate on the leaves and positive on the
  seeds.
* `TauCeti.IsTransverseRulingPair.eval₂_mpullback_intersectionDiffeomorph_left_pos_of_tames`,
  `TauCeti.IsTransverseRulingPair.eval₂_mpullback_intersectionDiffeomorph_right_pos_of_tames`: the
  same for rulings by complex curves of a tame almost complex structure.
* `TauCeti.IsTransverseRulingPair.wedgePow_two_apply_mpullback_intersectionDiffeomorph_pos`:
  `(F^* Ω)²` is positive for the product orientation.
* `TauCeti.IsTransverseRulingPair.exists_mpullback_trans_intersectionDiffeomorph_eq_prod`: the
  correction of `F` to a symplectomorphism from a product.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
-/

public section

noncomputable section

open Bundle Function Module Set Submodule
open scoped Manifold ContDiff

namespace TauCeti

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {KS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold KS ∞ S]

namespace SmoothTwoForm

/-- **Pseudoholomorphic immersions of surfaces are positive.** Let `σ` tame `j` on a surface `S`
and `Ω` tame `J` on `X`, and let `u : S → X` be pseudoholomorphic with injective differential at
`z`. Then `u^* Ω` is positive on every pair of tangent vectors at `z` on which `σ` is positive. -/
theorem Tames.eval₂_mfderiv_pos {σ : SmoothTwoForm KS S} {j : SmoothAlmostComplexStructure KS S}
    {Ω : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} (hΩ : Ω.Tames J)
    (hσ : σ.Tames j) (hS : finrank ℝ ES = 2) {u : S → X} {z : S}
    (hu : IsPseudoholomorphicAt j J u z) (hinj : Injective (mfderiv KS I u z))
    {ξ ξ' : TangentSpace KS z} (hξ : 0 < σ.eval₂ z ξ ξ') :
    0 < Ω.eval₂ (u z) (mfderiv KS I u z ξ) (mfderiv KS I u z ξ') := by
  have hσ' := tames_iff.1 hσ z
  have hΩ' := tames_iff.1 hΩ (u z)
  have hΩ₀ := hΩ.eval₂_nonneg (u z)
  simp only [SmoothBundleForm.eval₂_apply] at hσ' hΩ' hΩ₀ hξ ⊢
  -- `u^* Ω` is a nonnegative multiple of `σ` at `z`, and it is not zero.
  obtain ⟨c, hc, hcσ⟩ := (σ.val z).exists_nonneg_apply_map_eq_mul hS (Ω.val (u z)) hσ' hΩ₀
    (mfderiv KS I u z) hu.mfderiv_apply_commute
  refine (mul_pos (hc.lt_of_ne' fun h0 ↦ ?_) hξ).trans_eq (hcσ ξ ξ').symm
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    exact hξ.ne' ((σ.val z).map_coord_zero 0 rfl)
  have h := hΩ' (mfderiv KS I u z ξ) ((map_ne_zero_iff _ hinj).2 hξ0)
  exact h.ne' <| (congrArg (fun ζ ↦ Ω.val (u z) ![mfderiv KS I u z ξ, ζ])
    (hu.mfderiv_apply_commute ξ).symm).trans ((hcσ ξ _).trans (by rw [h0, zero_mul]))

end SmoothTwoForm

/-- On a surface, two tangent vectors on which a two-form does not vanish span the tangent plane. -/
theorem SmoothTwoForm.exists_smul_add_smul_eq {σ : SmoothTwoForm KS S} (hS : finrank ℝ ES = 2)
    {z : S} {ξ ξ' : TangentSpace KS z} (hξ : σ.eval₂ z ξ ξ' ≠ 0) (η : TangentSpace KS z) :
    ∃ s t : ℝ, s • ξ + t • ξ' = η := by
  -- The tangent space is the model space by definition.
  have hS' : finrank ℝ (TangentSpace KS z) = 2 := hS
  have : FiniteDimensional ℝ (TangentSpace KS z) := Module.finite_of_finrank_eq_succ hS'
  have hli : LinearIndependent ℝ ![ξ, ξ'] := by
    by_contra hli
    exact hξ ((SmoothBundleForm.eval₂_apply σ z ξ ξ').trans
      ((σ.val z).toAlternatingMap.map_linearDependent _ hli))
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [hS', Fintype.card_fin])
  rw [Matrix.range_cons_cons_empty] at hspan
  exact mem_span_pair.1 (hspan ▸ mem_top)

section ComplexFibers

variable {FB HB B : Type*} [NormedAddCommGroup FB] [NormedSpace ℝ FB] [TopologicalSpace HB]
  {JB : ModelWithCorners ℝ FB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {J : SmoothAlmostComplexStructure I X} {p : X → B}

variable (JB) in
/-- The fibres of `p : X → B` are *`J`-complex* when the kernels `ker dp`, the tangent spaces of
the fibres of a submersion, are invariant under the almost complex structure `J`. -/
def SmoothAlmostComplexStructure.HasComplexFibers (J : SmoothAlmostComplexStructure I X)
    (p : X → B) : Prop :=
  ∀ (x : X) (ζ : TangentSpace I x), mfderiv I JB p x ζ = 0 → mfderiv I JB p x (J x ζ) = 0

/-- The fibres of `p` are `J`-complex exactly when `J` preserves the kernels of `dp`. -/
theorem SmoothAlmostComplexStructure.hasComplexFibers_iff :
    J.HasComplexFibers JB p ↔ ∀ (x : X) (ζ : TangentSpace I x),
      mfderiv I JB p x ζ = 0 → mfderiv I JB p x (J x ζ) = 0 :=
  Iff.rfl

/-- **Rulings by pseudoholomorphic curves have complex fibres.** If through every point of `X`
passes a fibre of `p` with a pseudoholomorphic parametrization, then the fibres of `p` are
`J`-complex. The structure on the parametrizing manifold `S` may depend on the fibre. -/
theorem SmoothAlmostComplexStructure.hasComplexFibers_of_forall_exists {n : WithTop ℕ∞}
    (H : ∀ x, ∃ (jS : SmoothAlmostComplexStructure KS S) (u : S → X) (b : B) (z : S),
      u z = x ∧ IsLeafParametrization I JB KS n p b u ∧ IsPseudoholomorphicAt jS J u z) :
    J.HasComplexFibers JB p := by
  intro x ζ hζ
  obtain ⟨jS, u, b, z, rfl, hu, huJ⟩ := H x
  obtain ⟨ξ, rfl⟩ := hu.exists_mfderiv_eq hζ
  rw [← huJ.mfderiv_apply_commute]
  exact hu.mfderiv_mfderiv_apply z _

end ComplexFibers

namespace IsTransverseRulingPair

variable
  {FA HA A : Type*} [NormedAddCommGroup FA] [NormedSpace ℝ FA] [TopologicalSpace HA]
  {JA : ModelWithCorners ℝ FA HA} [TopologicalSpace A] [ChartedSpace HA A]
  {FB HB B : Type*} [NormedAddCommGroup FB] [NormedSpace ℝ FB] [TopologicalSpace HB]
  {JB : ModelWithCorners ℝ FB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {ET HT T : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {KT : ModelWithCorners ℝ ET HT} [TopologicalSpace T] [ChartedSpace HT T] [IsManifold KT ∞ T]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ FA] [FiniteDimensional ℝ FB]
  [IsManifold JA ∞ A] [IsManifold JB ∞ B] [BoundarylessManifold I X]
  [BoundarylessManifold KS S] [BoundarylessManifold KT T]
  {q : X → A} {p : X → B} {a : A} {b : B} {u : S → X} {v : T → X}
  {Ω : SmoothTwoForm I X} {σ : SmoothTwoForm KS S} {τ : SmoothTwoForm KT T}
  (h : IsTransverseRulingPair I JA JB ∞ q p) (hu : IsLeafParametrization I JB KS ∞ p b u)
  (hv : IsLeafParametrization I JA KT ∞ q a v)

/-- The value of `F^* Ω` on two horizontal vectors `(ξ, 0)` and `(ξ', 0)` is the value of `Ω` on
the images of `ξ` and `ξ'` under the differential of the slice `z ↦ F (z, w)`. -/
theorem eval₂_mpullback_intersectionDiffeomorph_left (y : S × T) (ξ ξ' : TangentSpace KS y.1) :
    (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
        (h.intersectionDiffeomorph hu hv).contMDiff Ω).eval₂ y (ξ, 0) (ξ', 0) =
      Ω.eval₂ ((h.intersectionDiffeomorph hu hv) y)
        (mfderiv KS I (fun z ↦ (h.intersectionDiffeomorph hu hv) (z, y.2)) y.1 ξ)
        (mfderiv KS I (fun z ↦ (h.intersectionDiffeomorph hu hv) (z, y.2)) y.1 ξ') := by
  have hd (ζ : TangentSpace KS y.1) := (mfderiv_prod_eq_add_apply (v := ((ζ, 0) : ES × ET))
    ((h.intersectionDiffeomorph hu hv).contMDiff.mdifferentiable (by simp) y)).trans
      ((congrArg (_ + ·) (map_zero _)).trans (add_zero _))
  exact (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans (congrArg₂ _ (hd ξ) (hd ξ'))

/-- The value of `F^* Ω` on two vertical vectors `(0, η)` and `(0, η')` is the value of `Ω` on the
images of `η` and `η'` under the differential of the slice `w ↦ F (z, w)`. -/
theorem eval₂_mpullback_intersectionDiffeomorph_right (y : S × T) (η η' : TangentSpace KT y.2) :
    (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
        (h.intersectionDiffeomorph hu hv).contMDiff Ω).eval₂ y (0, η) (0, η') =
      Ω.eval₂ ((h.intersectionDiffeomorph hu hv) y)
        (mfderiv KT I (fun w ↦ (h.intersectionDiffeomorph hu hv) (y.1, w)) y.2 η)
        (mfderiv KT I (fun w ↦ (h.intersectionDiffeomorph hu hv) (y.1, w)) y.2 η') := by
  have hd (ζ : TangentSpace KT y.2) := (mfderiv_prod_eq_add_apply (v := ((0, ζ) : ES × ET))
    ((h.intersectionDiffeomorph hu hv).contMDiff.mdifferentiable (by simp) y)).trans
      ((congrArg (· + _) (map_zero _)).trans (zero_add _))
  exact (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans (congrArg₂ _ (hd η) (hd η'))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I X] [BoundarylessManifold KS S]
  [BoundarylessManifold KT T] in
/-- The value of `Ω` on the images of two fixed vectors `ξ, ξ' ∈ T_z S` under the differentials of
the slices `F (·, w)` is continuous in `w`. -/
private theorem continuous_eval₂_mfderiv_slice {F : S × T → X} (hF : ContMDiff (KS.prod KT) I ∞ F)
    (z : S) (ξ ξ' : TangentSpace KS z) :
    Continuous fun w ↦ Ω.eval₂ (F (z, w)) (mfderiv KS I (fun z ↦ F (z, w)) z ξ)
      (mfderiv KS I (fun z ↦ F (z, w)) z ξ') := by
  have hfam : ContMDiff (KT.prod KS) I ∞ (uncurry fun w z ↦ F (z, w)) :=
    hF.comp (contMDiff_snd.prodMk contMDiff_fst)
  have ht (ζ : TangentSpace KS z) : ContMDiff KT I.tangent 0 fun w ↦
      TotalSpace.mk' E (F (z, w)) (mfderiv KS I (fun z ↦ F (z, w)) z ζ) :=
    (hfam.contMDiff_tangentMap_family (n := 0) (by simp)).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (⟨z, ζ⟩ : TangentBundle KS S))))
  exact continuous_iff_continuousAt.2 fun w ↦
    (Bundle.Trivial.contMDiffAt_mk_iff.1
      (SmoothBundleForm.contMDiffAt_eval₂ Ω (ht ξ w) (ht ξ' w))).2.continuousAt

include h hu hv in
/-- **Positivity propagates along the leaves.** Suppose that `Ω` restricts to a nondegenerate form
on the tangent planes `ker dp` of the leaves of the second ruling. If `Ω` is positive on the images
of `ξ, ξ'` under `du`, then it is positive on their images under the differential of every slice
`F (·, w)`. Here `σ` is any two-form with `σ(ξ, ξ') > 0`. -/
theorem eval₂_mfderiv_intersectionDiffeomorph_pos [PreconnectedSpace T] (hS : finrank ℝ ES = 2)
    (hΩ : ∀ (x : X) (ζ : TangentSpace I x), mfderiv I JB p x ζ = 0 →
      (∀ ζ' : TangentSpace I x, mfderiv I JB p x ζ' = 0 → Ω.eval₂ x ζ ζ' = 0) → ζ = 0)
    {z : S} {ξ ξ' : TangentSpace KS z}
    (hσ : 0 < σ.eval₂ z ξ ξ')
    (hpos : 0 < Ω.eval₂ (u z) (mfderiv KS I u z ξ) (mfderiv KS I u z ξ')) (w : T) :
    0 < Ω.eval₂ ((h.intersectionDiffeomorph hu hv) (z, w))
      (mfderiv KS I (fun z ↦ (h.intersectionDiffeomorph hu hv) (z, w)) z ξ)
      (mfderiv KS I (fun z ↦ (h.intersectionDiffeomorph hu hv) (z, w)) z ξ') := by
  let F := h.intersectionDiffeomorph hu hv
  let g (w : T) : ℝ := Ω.eval₂ (F (z, w)) (mfderiv KS I (fun z ↦ F (z, w)) z ξ)
    (mfderiv KS I (fun z ↦ F (z, w)) z ξ')
  have hg : Continuous g := continuous_eval₂_mfderiv_slice F.contMDiff z ξ ξ'
  -- `g` has no zero, since `ξ, ξ'` span `T_z S` and `Ω` is nondegenerate on the leaf.
  have hne (w : T) : g w ≠ 0 := fun h0 ↦ by
    have hslice := h.isLeafParametrization_left hu hv (by simp) w
    have hker := hslice.mfderiv_mfderiv_apply z ξ
    have h1 := hΩ (F (z, w)) _ hker fun ζ' hζ' ↦ by
      obtain ⟨η, rfl⟩ := hslice.exists_mfderiv_eq hζ'
      obtain ⟨s, t, rfl⟩ := SmoothTwoForm.exists_smul_add_smul_eq hS hσ.ne' η
      rw [map_add, map_smul, map_smul, SmoothBundleForm.eval₂_add_right,
        SmoothBundleForm.eval₂_smul_right, SmoothBundleForm.eval₂_smul_right,
        SmoothBundleForm.eval₂_self]
      exact (congrArg (s • (0 : ℝ) + t • ·) h0).trans (by simp)
    have h2 := (injective_iff_map_eq_zero _).1 (hslice.injective_mfderiv z) ξ h1
    rw [h2, SmoothBundleForm.eval₂_zero_left] at hσ
    exact hσ.false
  -- The seeds meet at a point `u z₀ = v w₀`, and at `w₀` the slice is the seed `u`.
  obtain ⟨z₀, w₀, h₀⟩ := h.exists_apply_eq_apply hu hv
  have hw₀ : 0 < g w₀ := by
    have hseed : (fun z ↦ F (z, w₀)) = u :=
      funext (h.intersectionDiffeomorph_eq_left hu hv (by simp) h₀)
    simp only [g]
    rw [hseed]
    exact hpos.trans_eq (by rw [← congrFun hseed z])
  by_contra hw
  obtain ⟨w', hw'⟩ := mem_range_of_exists_le_of_exists_ge hg ⟨w, not_lt.1 hw⟩ ⟨w₀, hw₀.le⟩
  exact hne w' hw'

/-- **The pullback is positive on the horizontal planes.** Suppose that `Ω` restricts to a
nondegenerate form on the tangent planes `ker dp` of the leaves of the second ruling, and that the
seed `u` pulls `Ω` back to a form positive wherever `σ` is. Then `F^* Ω` is
positive on the pairs `(ξ, 0), (ξ', 0)` with `σ(ξ, ξ') > 0`, at every point of `S × T`. -/
theorem eval₂_mpullback_intersectionDiffeomorph_left_pos [PreconnectedSpace T]
    (hS : finrank ℝ ES = 2)
    (hΩ : ∀ (x : X) (ζ : TangentSpace I x), mfderiv I JB p x ζ = 0 →
      (∀ ζ' : TangentSpace I x, mfderiv I JB p x ζ' = 0 → Ω.eval₂ x ζ ζ' = 0) → ζ = 0)
    (hseed : ∀ (z : S) (ξ ξ' : TangentSpace KS z), 0 < σ.eval₂ z ξ ξ' →
      0 < Ω.eval₂ (u z) (mfderiv KS I u z ξ) (mfderiv KS I u z ξ'))
    (y : S × T) (ξ ξ' : TangentSpace KS y.1) (hσ : 0 < σ.eval₂ y.1 ξ ξ') :
    0 < (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
      (h.intersectionDiffeomorph hu hv).contMDiff Ω).eval₂ y (ξ, 0) (ξ', 0) :=
  (h.eval₂_mfderiv_intersectionDiffeomorph_pos hu hv hS hΩ hσ (hseed _ _ _ hσ) y.2).trans_eq
    (h.eval₂_mpullback_intersectionDiffeomorph_left hu hv y ξ ξ').symm

/-- **The pullback is positive on the vertical planes.** Suppose that `Ω` restricts to a
nondegenerate form on the tangent planes `ker dq` of the leaves of the first ruling, and that the
seed `v` pulls `Ω` back to a form positive wherever `τ` is. Then `F^* Ω` is
positive on the pairs `(0, η), (0, η')` with `τ(η, η') > 0`, at every point of `S × T`. -/
theorem eval₂_mpullback_intersectionDiffeomorph_right_pos [PreconnectedSpace S]
    (hT : finrank ℝ ET = 2)
    (hΩ : ∀ (x : X) (ζ : TangentSpace I x), mfderiv I JA q x ζ = 0 →
      (∀ ζ' : TangentSpace I x, mfderiv I JA q x ζ' = 0 → Ω.eval₂ x ζ ζ' = 0) → ζ = 0)
    (hseed : ∀ (w : T) (η η' : TangentSpace KT w), 0 < τ.eval₂ w η η' →
      0 < Ω.eval₂ (v w) (mfderiv KT I v w η) (mfderiv KT I v w η'))
    (y : S × T) (η η' : TangentSpace KT y.2) (hτ : 0 < τ.eval₂ y.2 η η') :
    0 < (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
      (h.intersectionDiffeomorph hu hv).contMDiff Ω).eval₂ y (0, η) (0, η') := by
  rw [h.eval₂_mpullback_intersectionDiffeomorph_right hu hv]
  -- The slices of `F` and of the diffeomorphism of the exchanged rulings agree.
  have hswap : (fun w ↦ h.swap.intersectionDiffeomorph hv hu (by simp) (w, y.1)) =
      fun w ↦ h.intersectionDiffeomorph hu hv (by simp) (y.1, w) :=
    funext fun w ↦ h.swap_intersectionDiffeomorph hu hv _ y.1 w
  have hcongr {f g : T → X} (hfg : f = g) (hf : 0 < Ω.eval₂ (f y.2) (mfderiv KT I f y.2 η)
      (mfderiv KT I f y.2 η')) :
      0 < Ω.eval₂ (g y.2) (mfderiv KT I g y.2 η) (mfderiv KT I g y.2 η') := hfg ▸ hf
  exact hcongr hswap
    (h.swap.eval₂_mfderiv_intersectionDiffeomorph_pos hv hu hT hΩ hτ (hseed _ _ _ hτ) y.1)

/-! ### Rulings by pseudoholomorphic curves -/

variable {J : SmoothAlmostComplexStructure I X}

omit [IsManifold KS ∞ S] [FiniteDimensional ℝ E] [FiniteDimensional ℝ FB] [IsManifold JB ∞ B]
  [BoundarylessManifold I X] [BoundarylessManifold KS S] in
/-- A taming form is nondegenerate on the tangent planes `ker dp` of the leaves when these are
`J`-invariant. -/
private theorem eq_zero_of_tames (hΩ : Ω.Tames J)
    (hJ : J.HasComplexFibers JB p)
    (x : X) (ζ : TangentSpace I x) (hζ : mfderiv I JB p x ζ = 0)
    (h0 : ∀ ζ' : TangentSpace I x, mfderiv I JB p x ζ' = 0 → Ω.eval₂ x ζ ζ' = 0) : ζ = 0 := by
  by_contra hne
  exact (SmoothTwoForm.tames_iff.1 hΩ x ζ hne).ne' (h0 _ (hJ x ζ hζ))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ FB] [IsManifold JB ∞ B]
  [BoundarylessManifold I X] [BoundarylessManifold KS S] in
/-- If the leaf parametrized by `u` is `J`-complex and `J` is tamed by `Ω`, then a pair of tangent
vectors of the leaf on which `Ω` is positive lies in one complex line. -/
private theorem mfderiv_mem_span_pair (hu : IsLeafParametrization I JB KS ∞ p b u)
    (hS : finrank ℝ ES = 2) (hΩ : Ω.Tames J)
    (hJ : J.HasComplexFibers JB p)
    {z : S} {ξ ξ' : TangentSpace KS z}
    (hpos : 0 < Ω.eval₂ (u z) (mfderiv KS I u z ξ) (mfderiv KS I u z ξ')) :
    mfderiv KS I u z ξ' ∈ span ℝ {mfderiv KS I u z ξ, J (u z) (mfderiv KS I u z ξ)} := by
  obtain ⟨η, hη⟩ := hu.exists_mfderiv_eq (hJ _ _ (hu.mfderiv_mfderiv_apply z ξ))
  obtain ⟨s, t, rfl⟩ := SmoothTwoForm.exists_smul_add_smul_eq
    (σ := SmoothForm.mpullback u hu.contMDiff Ω) hS
    (hpos.trans_eq (SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm).ne' η
  rw [map_add, map_smul, map_smul] at hη
  have hξ : mfderiv KS I u z ξ ≠ 0 := fun h0 ↦ by
    rw [h0, SmoothBundleForm.eval₂_zero_left] at hpos
    exact hpos.false
  have ht : t ≠ 0 := by
    rintro rfl
    have hpos' := SmoothTwoForm.tames_iff.1 hΩ (u z) _ hξ
    rw [← hη, zero_smul, add_zero, SmoothBundleForm.eval₂_smul_right,
      SmoothBundleForm.eval₂_self, smul_zero] at hpos'
    exact hpos'.false
  refine mem_span_pair.2 ⟨-(t⁻¹ * s), t⁻¹, ?_⟩
  rw [← hη, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul, ← add_assoc, ← add_smul,
    neg_add_cancel, zero_smul, zero_add]

/-- **The pullback has positive square.** Let `Ω` tame `J`, and let the leaves of both rulings be
`J`-complex surfaces. If `F^* Ω` is positive on `(ξ, 0), (ξ', 0)` and on
`(0, η), (0, η')`, then `(F^* Ω)²` is positive on `((ξ, 0), (ξ', 0), (0, η), (0, η'))`. -/
theorem wedgePow_two_apply_mpullback_intersectionDiffeomorph_pos (hS : finrank ℝ ES = 2)
    (hT : finrank ℝ ET = 2) (hΩ : Ω.Tames J)
    (hJp : J.HasComplexFibers JB p) (hJq : J.HasComplexFibers JA q)
    (y : S × T) {ξ ξ' : TangentSpace KS y.1} {η η' : TangentSpace KT y.2}
    (hξ : 0 < (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
      (h.intersectionDiffeomorph hu hv).contMDiff Ω).eval₂ y (ξ, 0) (ξ', 0))
    (hη : 0 < (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
      (h.intersectionDiffeomorph hu hv).contMDiff Ω).eval₂ y (0, η) (0, η')) :
    0 < ((SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
      (h.intersectionDiffeomorph hu hv).contMDiff Ω).val y).wedgePow 2
        (![(ξ, 0), (ξ', 0), (0, η), (0, η')] : Fin 4 → TangentSpace (KS.prod KT) y) := by
  let F := h.intersectionDiffeomorph hu hv
  let L := mfderiv (KS.prod KT) I F y
  have hu' := h.isLeafParametrization_left hu hv (by simp) y.2
  have hv' := h.isLeafParametrization_right hu hv (by simp) y.1
  rw [h.eval₂_mpullback_intersectionDiffeomorph_left hu hv] at hξ
  rw [h.eval₂_mpullback_intersectionDiffeomorph_right hu hv] at hη
  have hF : MDifferentiableAt (KS.prod KT) I F y := F.contMDiff.mdifferentiable (by simp) y
  have hl (ζ : TangentSpace KS y.1) : L ((ζ, 0) : ES × ET) =
      mfderiv KS I (fun z ↦ F (z, y.2)) y.1 ζ := (mfderiv_prod_eq_add_apply hF).trans
    ((congrArg (_ + ·) (map_zero _)).trans (add_zero _))
  have hr (ζ : TangentSpace KT y.2) : L ((0, ζ) : ES × ET) =
      mfderiv KT I (fun w ↦ F (y.1, w)) y.2 ζ := (mfderiv_prod_eq_add_apply hF).trans
    ((congrArg (· + _) (map_zero _)).trans (zero_add _))
  -- The two leaves through `F y` are transverse complex curves.
  have hpos : 0 < (Ω.val (F y)).wedgePow 2 ![L ((ξ, 0) : ES × ET), L ((ξ', 0) : ES × ET),
      L ((0, η) : ES × ET), L ((0, η') : ES × ET)] := by
    rw [hl, hl, hr, hr]
    refine ContinuousAlternatingMap.wedgePow_two_apply_pos_of_mem_span_pair
      (J := (J.toEndomorphism (F y)).toLinearMap) (fun ζ ↦ J.apply_apply (F y) ζ)
      (fun ζ hζ ↦ (SmoothTwoForm.tames_iff.1 hΩ _ ζ hζ).trans_eq (SmoothBundleForm.eval₂_apply ..))
      (mfderiv_mem_span_pair hu' hS hΩ hJp hξ) (mfderiv_mem_span_pair hv' hT hΩ hJq hη)
      (fun hmem ↦ ?_) (hξ.trans_eq (SmoothBundleForm.eval₂_apply ..))
      (hη.trans_eq (SmoothBundleForm.eval₂_apply ..))
    -- A vector tangent to both leaves vanishes.
    obtain ⟨s, t, hst⟩ := mem_span_pair.1 hmem
    have hp : mfderiv I JB p (F y) (mfderiv KT I (fun w ↦ F (y.1, w)) y.2 η) = 0 := by
      have h1 := hu'.mfderiv_mfderiv_apply y.1 ξ
      rw [← hst, map_add, map_smul, map_smul]
      exact (congrArg₂ (s • · + t • ·) h1 (hJp _ _ h1)).trans (by simp)
    have h0 := h.eq_zero_of_mfderiv_eq_zero _ _ (hv'.mfderiv_mfderiv_apply y.2 η) hp
    exact hη.ne' ((congrArg (Ω.eval₂ (F y) · _) h0).trans (SmoothBundleForm.eval₂_zero_left ..))
  have hval : (SmoothForm.mpullback F F.contMDiff Ω).val y =
      (Ω.val (F y)).compContinuousLinearMap L :=
    ContinuousAlternatingMap.ext fun ζ ↦ SmoothForm.mpullback_apply ..
  refine hpos.trans_eq (Eq.trans ?_ (congrArg
    (fun φ : TangentSpace (KS.prod KT) y [⋀^Fin 2]→L[ℝ] ℝ ↦ φ.wedgePow 2 _) hval).symm)
  rw [← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

variable {jS : SmoothAlmostComplexStructure KS S} {jT : SmoothAlmostComplexStructure KT T}

/-- **The pullback of a taming form is positive on the horizontal planes.** Let `Ω` tame `J`, let
the leaves of the second ruling be `J`-complex, and let the seed `u` be a pseudoholomorphic curve on
the surface `S`, whose structure is tamed by `σ`. Then `F^* Ω` is positive on the pairs
`(ξ, 0), (ξ', 0)` with `σ(ξ, ξ') > 0`. -/
theorem eval₂_mpullback_intersectionDiffeomorph_left_pos_of_tames [PreconnectedSpace T]
    (hS : finrank ℝ ES = 2) (hΩ : Ω.Tames J) (hσ : σ.Tames jS)
    (hJp : J.HasComplexFibers JB p)
    (huJ : IsPseudoholomorphic jS J u)
    (y : S × T) (ξ ξ' : TangentSpace KS y.1) (hξ : 0 < σ.eval₂ y.1 ξ ξ') :
    0 < (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
      (h.intersectionDiffeomorph hu hv).contMDiff Ω).eval₂ y (ξ, 0) (ξ', 0) :=
  h.eval₂_mpullback_intersectionDiffeomorph_left_pos hu hv hS (eq_zero_of_tames hΩ hJp)
    (fun z _ _ ↦ hΩ.eval₂_mfderiv_pos hσ hS (huJ.isPseudoholomorphicAt z) (hu.injective_mfderiv z))
    y ξ ξ' hξ

/-- **The pullback of a taming form is positive on the vertical planes.** Let `Ω` tame `J`, let the
leaves of the first ruling be `J`-complex, and let the seed `v` be a pseudoholomorphic curve on the
surface `T`, whose structure is tamed by `τ`. Then `F^* Ω` is positive on the pairs
`(0, η), (0, η')` with `τ(η, η') > 0`. -/
theorem eval₂_mpullback_intersectionDiffeomorph_right_pos_of_tames [PreconnectedSpace S]
    (hT : finrank ℝ ET = 2) (hΩ : Ω.Tames J) (hτ : τ.Tames jT)
    (hJq : J.HasComplexFibers JA q)
    (hvJ : IsPseudoholomorphic jT J v)
    (y : S × T) (η η' : TangentSpace KT y.2) (hη : 0 < τ.eval₂ y.2 η η') :
    0 < (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
      (h.intersectionDiffeomorph hu hv).contMDiff Ω).eval₂ y (0, η) (0, η') :=
  h.eval₂_mpullback_intersectionDiffeomorph_right_pos hu hv hT (eq_zero_of_tames hΩ hJq)
    (fun w _ _ ↦ hΩ.eval₂_mfderiv_pos hτ hT (hvJ.isPseudoholomorphicAt w) (hv.injective_mfderiv w))
    y η η' hη

/-- **A closed four-manifold with two transverse pseudoholomorphic rulings is a symplectic
product.** Let `Ω` be a closed form taming `J` on `X`, let the leaves of two transverse rulings be
`J`-complex, and let the seeds `u : S → X` and `v : T → X` be pseudoholomorphic curves on compact
connected surfaces. Let `σ` and `τ` be area forms on `S` and `T` taming their structures. If
`F^* Ω` and `pr₁^* σ + pr₂^* τ` differ by an exact form `dα`, then Moser's argument along the
segment between them corrects `F` to a diffeomorphism `F ∘ φ` pulling `Ω` back to
`pr₁^* σ + pr₂^* τ`. -/
theorem exists_mpullback_trans_intersectionDiffeomorph_eq_prod [KS.Boundaryless] [KT.Boundaryless]
    [T2Space S] [T2Space T] [CompactSpace S] [CompactSpace T] [PreconnectedSpace S]
    [PreconnectedSpace T] (hS : finrank ℝ ES = 2) (hT : finrank ℝ ET = 2) (hΩc : Ω.IsClosed)
    (hΩ : Ω.Tames J) (hσ : σ.Tames jS) (hτ : τ.Tames jT)
    (hJp : J.HasComplexFibers JB p) (hJq : J.HasComplexFibers JA q)
    (huJ : IsPseudoholomorphic jS J u) (hvJ : IsPseudoholomorphic jT J v)
    {α : SmoothForm (KS.prod KT) (S × T) ℝ 1}
    (hα : (SmoothForm.mpullback (h.intersectionDiffeomorph hu hv)
      (h.intersectionDiffeomorph hu hv).contMDiff Ω - σ.prod τ).val = mextDeriv α.val) :
    ∃ φ : (S × T) ≃ₘ⟮KS.prod KT, KS.prod KT⟯ (S × T),
      SmoothForm.mpullback (φ.trans (h.intersectionDiffeomorph hu hv))
        (φ.trans (h.intersectionDiffeomorph hu hv)).contMDiff Ω = σ.prod τ := by
  have : FiniteDimensional ℝ ES := Module.finite_of_finrank_eq_succ hS
  have : FiniteDimensional ℝ ET := Module.finite_of_finrank_eq_succ hT
  have hσs : σ.IsSymplectic := ⟨SmoothForm.isClosed_of_finrank_le hS.le σ, hσ.isNondegenerate⟩
  have hτs : τ.IsSymplectic := ⟨SmoothForm.isClosed_of_finrank_le hT.le τ, hτ.isNondegenerate⟩
  have hβ₁ := h.eval₂_mpullback_intersectionDiffeomorph_left_pos_of_tames hu hv hS hΩ hσ hJp huJ
  have hβ₂ := h.eval₂_mpullback_intersectionDiffeomorph_right_pos_of_tames hu hv hT hΩ hτ hJq hvJ
  obtain ⟨φ, -, hφ⟩ := SmoothTwoForm.exists_diffeomorph_mpullback_add_smul_eq _ _ α hα
    (fun s hs ↦ SmoothTwoForm.isSymplectic_prod_add_smul_sub hσs hτs
      (hΩc.mpullback _ _) hβ₁ hβ₂ (fun y ξ ξ' η η' hξ hη ↦
        h.wedgePow_two_apply_mpullback_intersectionDiffeomorph_pos hu hv hS hT hΩ hJp hJq y
          (hβ₁ y ξ ξ' hξ) (hβ₂ y η η' hη)) hs) (s := 1) ⟨zero_le_one, le_rfl⟩
  refine ⟨φ, ?_⟩
  rw [SmoothForm.mpullback_trans]
  simpa using hφ

end IsTransverseRulingPair

end TauCeti
