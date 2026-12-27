/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.IsometricAction
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.InvariantWeight
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Green
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.SmoothAction
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint.FormalAdjoint
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Invariant
import TauCeti.MeasureTheory.Function.LpSection.Action

/-!
# Equivariant order-reducing operators

Let a compact Lie group `G` act smoothly on a compact manifold `M`, and smoothly by fibrewise linear
isometries on a Hermitian bundle `E` over `M` with a smooth metric. This file constructs, for every
real `k`, an elliptic classical pseudodifferential operator `B : Γ(E) → Γ(E)` of order `k` that is
bijective on smooth sections, commutes with `G` and has a positive scalar principal symbol:

`σ_k(B)(x, ξ) = w(x, ξ) • 1`, `w(x, ξ) > 0`, at nonzero covectors.

Composition with `B` shifts the order of an equivariant operator by `k`, keeps its kernel and
cokernel up to equivariant isomorphism, and multiplies its principal symbol by a positive function.

## The argument

For `k = 0` take `B = 1`. For `k ≠ 0` there is an invariant positive homogeneous function `q` of
degree `k` on the cotangent bundle
(`TauCeti.exists_mem_homogeneousCotangentSymbols_invariant`), and the invariant symbol `q • 1` is
the principal symbol of an equivariant operator `T`
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_of_isContMDiff`). Let `T'` be its
formal adjoint for an invariant density. Then `A = (T + T') / 2` is equivariant, formally
self-adjoint and has principal symbol `q • 1`, so `Γ(E) = A Γ(E) ⊕ ker A`
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`). The projection `Π` onto `ker A` along
`A Γ(E)` commutes with `G` and has order `-∞`
(`TauCeti.IsSectionClassicalElliptic.projection_mem_sectionSmoothingPseudodifferentialOperators`),
and `B = A + Π` is bijective. No powers of operators are used, so the norm of the model fibre of
`E` need not come from an inner product. This matters for tensor products and direct sums, whose
model fibres carry other norms. For groups of order-reducing operators without a group action, see
`TauCeti.exists_monoidHom_isSectionClassicalElliptic`.

## Main results

* `TauCeti.exists_bijective_sectionClassicalPrincipalSymbol_eq_smul_id_and_apply_eq`: the
  equivariant operator `B` of order `k`, bijective on smooth sections, with a positive scalar
  principal symbol.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §5 (averaging over a compact group) and §6 (changing the order of an operator).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [Group G] [MulAction G M] {Φ : IsometricBundleAction ℂ V E G}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- If `A` commutes with an action moving smooth sections to smooth sections, and its range and
kernel are complementary, then so does `A + Π`, for the projection `Π` onto `ker A` along the range
of `A`. -/
private theorem add_projection_apply_eq
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hAG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, A v y = Φ g y (A u (g⁻¹ • y)))
    (h : IsCompl (LinearMap.range A) (LinearMap.ker A)) (g : G)
    (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) :
    (A + (LinearMap.ker A).projection (LinearMap.range A) h.symm) v y =
      Φ g y ((A + (LinearMap.ker A).projection (LinearMap.range A) h.symm) u (g⁻¹ • y)) := by
  -- Moving sections by `g` is a linear map `S`, which commutes with `A` and so with `Π`.
  choose σ hσ using hΦ g
  let S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    { toFun := σ
      map_add' := fun a b ↦ ContMDiffSection.ext fun y ↦ by simp [hσ]
      map_smul' := fun c a ↦ ContMDiffSection.ext fun y ↦ by simp [hσ] }
  have hS (a : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : M) : S a y = Φ g y (a (g⁻¹ • y)) := hσ a y
  have hAS : A ∘ₗ S = S ∘ₗ A := LinearMap.ext fun a ↦ ContMDiffSection.ext fun y ↦
    (hAG g a (S a) (hS a) y).trans (hS (A a) y).symm
  have hv : v = S u := ContMDiffSection.ext fun y ↦ (huv y).trans (hS u y).symm
  have hproj := LinearMap.congr_fun (LinearMap.projection_comp_of_comp_eq h h hAS) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hproj
  rw [LinearMap.add_apply, ContMDiffSection.coe_add, Pi.add_apply, hAG g u v huv y, hv, hproj, hS]
  simp

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [CompactSpace G]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]

/-- An equivariant classical operator of order `k ≠ 0` with a positive scalar principal symbol which
is formally self-adjoint for an invariant density, on a manifold of positive dimension. -/
private theorem exists_forall_integral_inner_eq_and_apply_eq [FiniteDimensional ℝ EG] [T2Space G]
    [NeZero n] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [ContinuousFiberNorm V E] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) {k : ℝ} (hk : k ≠ 0) :
    ∃ A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      A ∈ sectionClassicalPseudodifferentialOperators k ∧
      (∃ w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ,
        (∀ x ξ, ξ ≠ 0 → 0 < w x ξ) ∧
          ∀ x ξ, sectionClassicalPrincipalSymbol k A x ξ = (w x ξ : ℂ) • LinearMap.id) ∧
      (∀ u v, ∫ x, ⟪A u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, A v x⟫_ℂ ∂μ) ∧
      ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, A v y = Φ g y (A u (g⁻¹ • y)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  -- An equivariant quantization `T` of an invariant positive scalar symbol `q`.
  obtain ⟨q, hq, hqpos, hqG⟩ :=
    exists_mem_homogeneousCotangentSymbols_invariant (n := n) (M := M) IG G hk
  obtain ⟨T, hT, hTσ, hTG⟩ :=
    exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_of_isContMDiff hΦ hΦ
      (smul_id_mem_sectionHomogeneousCotangentSymbols (V := V) (E := E) hq) fun g x ξ u ↦ by
        simp only [hqG g x ξ, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  -- Its formal adjoint `T'` is equivariant and has the same principal symbol.
  obtain ⟨T', hT', hTT'⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq hμ hE hE hT
  have hT'G (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) : T' v y = Φ g y (T' u (g⁻¹ • y)) :=
    Φ.formalAdjoint_apply_eq Φ hμG hTT' hΦ.exists_contMDiffSection_apply_eq hTG huv y
  have hT'σ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
      sectionClassicalPrincipalSymbol k T' x ξ = (q x ξ : ℂ) • LinearMap.id := by
    have := VectorBundle.finiteDimensional ℂ V E x
    rw [sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq hμ hE hE
      hT hTT', sectionSymbolAdjoint_eq, hTσ, map_smulₛₗ, LinearMap.adjoint_id, Complex.conj_ofReal]
  refine ⟨(2⁻¹ : ℂ) • (T + T'), Submodule.smul_mem _ _ (add_mem hT hT'), ⟨q, hqpos, fun x ξ ↦ ?_⟩,
    fun u v ↦ ?_, fun g u v huv y ↦ ?_⟩
  · rw [sectionClassicalPrincipalSymbol_smul (add_mem hT hT'), sectionClassicalPrincipalSymbol_add
      hT hT', hTσ, hT'σ, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · -- `T + T'` is formally self-adjoint, and the real scalar `1 / 2` moves across.
    have h := ContMDiffSection.forall_integral_inner_add_eq hTT' hTT' u v
    rw [add_comm T'] at h
    have hs (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
        ((2⁻¹ : ℂ) • s) x = (2⁻¹ : ℂ) • s x :=
      rfl
    simp only [LinearMap.smul_apply, hs, inner_smul_left, inner_smul_right, integral_const_mul, h,
      map_inv₀, map_ofNat]
  · simp [hTG g u v huv y, hT'G g u v huv y]

/-- **Equivariant order-reducing operators.** Let a compact Lie group `G` act smoothly on a compact
manifold `M`, and smoothly by fibrewise linear isometries on a Hermitian bundle `E` over `M` with a
smooth metric. For every real `k` there is an elliptic classical pseudodifferential operator
`B : Γ(E) → Γ(E)` of order `k` that is bijective on smooth sections, commutes with the action of
`G`, and whose principal symbol at nonzero covectors is multiplication by a positive number
`w(x, ξ)`. -/
theorem exists_bijective_sectionClassicalPrincipalSymbol_eq_smul_id_and_apply_eq
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) (k : ℝ) :
    ∃ B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      B ∈ sectionClassicalPseudodifferentialOperators k ∧ IsSectionClassicalElliptic k B ∧
      Function.Bijective B ∧
      (∃ w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ,
        (∀ x ξ, ξ ≠ 0 → 0 < w x ξ) ∧ ∀ x ξ, ξ ≠ 0 →
          sectionClassicalPrincipalSymbol k B x ξ = (w x ξ : ℂ) • LinearMap.id) ∧
      ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, B v y = Φ g y (B u (g⁻¹ • y)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- In dimension `0` there are no nonzero covectors, and the identity has every order.
    have : Subsingleton (CoordinateSpace n) := by subst hn; infer_instance
    refine ⟨LinearMap.id, mem_sectionClassicalPseudodifferentialOperators_of_dim_eq_zero hn
      (.of_compactSpace _) k, isSectionClassicalElliptic_iff.2 fun x ↦
      isSectionClassicalEllipticAt_of_subsingleton x, Function.bijective_id,
      ⟨1, fun _ _ _ ↦ one_pos, fun x ξ hξ ↦ ?_⟩, fun _ _ _ huv ↦ huv⟩
    have : Subsingleton (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
      inferInstanceAs (Subsingleton (CoordinateSpace n))
    exact absurd (ContinuousLinearMap.ext fun v ↦ by simp [Subsingleton.elim v 0]) hξ
  have : NeZero n := ⟨hn.ne'⟩
  -- A compact Lie group is Hausdorff and modelled on a finite-dimensional space.
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have := FiniteDimensional.of_locallyCompact_manifold (𝕜 := ℝ) G IG
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨LinearMap.id, id_mem_sectionClassicalPseudodifferentialOperators,
      isSectionClassicalElliptic_id, Function.bijective_id, ⟨1, fun _ _ _ ↦ one_pos,
        fun x ξ hξ ↦ by simp [sectionClassicalPrincipalSymbol_id x hξ]⟩, fun _ _ _ huv ↦ huv⟩
  borelize M
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  have : ContinuousFiberNorm V E := by
    let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    have : IsContinuousRiemannianBundle V E :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
        (n := ∞)
    infer_instance
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  obtain ⟨μ, hμ, _, hμG⟩ :=
    exists_hasSmoothPositiveDensity_measurePreserving_smul (E := CoordinateSpace n) (M := M) IG G
  obtain ⟨A, hA, ⟨w, hw, hAσ⟩, hAA, hAG⟩ :=
    exists_forall_integral_inner_eq_and_apply_eq hμ hμG hΦ hE hk
  have hAe : IsSectionClassicalElliptic k A :=
    isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id hAσ
      fun x ξ hξ ↦ Complex.ofReal_ne_zero.2 (hw x ξ hξ).ne'
  -- `A + Π` is bijective, for the projection `Π` onto `ker A`, of order `-∞`.
  have h := hAe.isCompl_range_ker hμ hE hE hA hAA
  have hproj (r : ℝ) :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators r
      (hAe.projection_mem_sectionSmoothingPseudodifferentialOperators hμ hE hA hAA h)
  exact ⟨A + (LinearMap.ker A).projection (LinearMap.range A) h.symm, add_mem hA (hproj k),
    (isSectionClassicalElliptic_add_iff (hproj _)).2 hAe,
    ⟨LinearMap.injective_of_comp_eq_id _ _
      (LinearMap.groupInverse_add_projection_comp_add_projection h),
      LinearMap.surjective_of_comp_eq_id _ _
        (LinearMap.add_projection_comp_groupInverse_add_projection h)⟩,
    ⟨w, hw, fun x ξ _ ↦ by rw [sectionClassicalPrincipalSymbol_add_of_mem_sub_one (hproj _), hAσ]⟩,
    add_projection_apply_eq hΦ.exists_contMDiffSection_apply_eq hAG h⟩

end TauCeti
