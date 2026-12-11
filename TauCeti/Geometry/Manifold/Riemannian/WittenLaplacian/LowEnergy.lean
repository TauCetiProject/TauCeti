/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Gap
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# At most as many low-energy forms of the Witten Laplacian as Morse charts of index `k`

Let `f` be a smooth function on an oriented Riemannian manifold `M` of dimension `n`, and
`Δ_t = Δ + t K_f + t² |df|²` its Witten Laplacian (`TauCeti.wittenLaplacian`). Witten's analytic
proof of the Morse inequalities shows that, for large `t`, the number of low-lying eigenvalues of
`Δ_t` in degree `k` is at most the number of critical points of Morse index `k`. This file proves
the corresponding upper bound by the number of isometric Morse charts of index `k`, for the
quadratic form of `Δ_t` on compactly supported smooth forms, in the setting of
`TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Gap`: a partition by squares
`∑ₚ Jₚ² + ∑_q K_q² = 1` with bounded potential, each `Jₚ` supported in an isometric Morse chart
`φₚ : Uₚ → M` in which `f` is the quadratic model `f₀ₚ + ∑ᵢ aₚᵢ ⟨eₚᵢ, y - xₚ⟩² / 2` with
`0 < c ≤ |aₚᵢ|`, and each `K_q` compactly supported away from the critical points of `f`.

For all large `t`, every space `W` of compactly supported smooth `k`-forms on which
`∫_M ⟨Δ_t α, α⟩ vol ≤ t c ∫_M |α|² vol` has dimension at most the number `N` of charts of Morse
index `k` (`TauCeti.eventually_forall_rank_le_of_integralTopForm_inner_wittenLaplacian_le`). When
the charts are centred at pairwise distinct critical points `φₚ xₚ` of `f`, `N` is at most the
number of critical points of Morse index `k`. The `N` linear functionals `α ↦ ⟨φₚ^* (Jₚ α), Ψₚ⟩`
(`TauCeti.groundStatePairing`), the pairings on `Uₚ` of the localized pieces with the Gaussian
ground states `Ψₚ` of the charts of Morse index `k`, are injective on `W`. Indeed, on their common
kernel the linear-in-`t` gap above the ground states
(`eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal` in
the `TauCeti` namespace) gives
`(2 t c - C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol ≤ t c ∫_M |α|² vol`, which forces `α = 0` once
`t c > C`.

This is the manifold counterpart of the Euclidean upper bound
`TauCeti.exists_forall_rank_le_of_integral_sum_euclideanWittenLaplacian_mul_le`. For a self-adjoint
realization of `Δ_t` whose quadratic form is the closure of this one, the min-max principle turns
it into the statement that `Δ_t` has at most `N` eigenvalues below `t c` in degree `k`, counted
with multiplicity.

## Main results

* `TauCeti.eventually_forall_rank_le_of_integralTopForm_inner_wittenLaplacian_le`: for large `t`,
  a space of compactly supported `k`-forms with quadratic form at most `t c ∫_M |α|² vol` has
  dimension at most the number of charts of Morse index `k`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k l : ℕ} [Fact (finrank ℝ V = n)] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **At most as many low-energy forms as Morse charts of index `k`.** Let `f` be a smooth
function on an oriented, Hausdorff, σ-compact, boundaryless Riemannian manifold `M` of positive
dimension `n`, and let `Jₚ`, `K_q` be smooth functions indexed by finite types, forming a
partition by squares, `∑ₚ Jₚ² + ∑_q K_q² = 1`, with potential
`∑ₚ |grad Jₚ|² + ∑_q |grad K_q|² ≤ C`. Suppose that

* each `Jₚ` is supported in the image of an isometric Morse chart `φₚ : Uₚ → M`: an
  orientation-preserving local Riemannian isometry and open embedding from an open subset `Uₚ` of a
  Euclidean space `V`, in which `f ∘ φₚ` is the quadratic model
  `f₀ₚ + ∑ᵢ aₚᵢ ⟨eₚᵢ, y - xₚ⟩² / 2`, with `0 < c ≤ |aₚᵢ|`;
* each `K_q` is compactly supported away from the critical points of `f`.

Then for all large `t`, every space `W` of compactly supported smooth `k`-forms on which
`∫_M ⟨Δ_t α, α⟩ vol ≤ t c ∫_M |α|² vol` has dimension at most the number of charts of Morse index
`k`, the number of `p` with `#{i | aₚᵢ < 0} = k`. -/
theorem eventually_forall_rank_le_of_integralTopForm_inner_wittenLaplacian_le
    [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [NeZero n]
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = n) {P Q : Type*} [Fintype P] [Fintype Q]
    {J : P → C^∞⟮I, M; ℝ⟯} {K : Q → C^∞⟮I, M; ℝ⟯}
    (hJK : ∀ x, ∑ p, J p x ^ 2 + ∑ q, K q x ^ 2 = 1) {C : ℝ}
    (hC : ∀ x, ∑ p, ‖Manifold.mgradient I (J p) x‖ ^ 2 +
      ∑ q, ‖Manifold.mgradient I (K q) x‖ ^ 2 ≤ C)
    {U : P → Opens V} {φ : (p : P) → U p → M}
    (hφ : ∀ p, IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ p))
    (hφ' : ∀ p, Topology.IsOpenEmbedding (φ p))
    (ho : ∀ p x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict (U p))
        |>.IsOrientationPreservingAt o (φ p) x)
    (b : P → OrthonormalBasis ι ℝ V) {a : P → ι → ℝ} {x₀ : P → V} {f₀ : P → ℝ}
    (hf : ∀ p (y : U p),
      f (φ p y) = f₀ p + diagonalQuadratic (a p) ((b p).toBasis.equivFunL ((y : V) - x₀ p)))
    {c : ℝ} (hc₀ : 0 < c) (hc : ∀ p i, c ≤ |a p i|)
    (hJφ : ∀ p, _root_.tsupport (J p) ⊆ range (φ p))
    (hKc : ∀ q, IsCompact (_root_.tsupport (K q)))
    (hKf : ∀ q, ∀ x ∈ _root_.tsupport (K q), Manifold.mgradient I f x ≠ 0) :
    ∀ᶠ t in atTop, ∀ W : Submodule ℝ (SmoothForm I M ℝ k), W ≤ compactlySupportedForms I M k →
      (∀ α ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        t * c * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x)) →
      Module.rank ℝ W ≤
        (Finset.univ.filter fun p ↦ (Finset.univ.filter fun i ↦ a p i < 0).card = k).card := by
  borelize V
  filter_upwards [
    eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_of_orthogonal o
      oV f hkl hJK hC hφ hφ' ho b hf hc hJφ hKc hKf, eventually_gt_atTop (C / c)]
    with t hgap htC W hW hWE
  classical
  set Pk := Finset.univ.filter fun p ↦ (Finset.univ.filter fun i ↦ a p i < 0).card = k
  -- The pieces `Jₚ α` of the forms of `W` are compactly supported in the image of `φₚ`.
  have hpiece (α : W) (p : P) :=
    SmoothForm.funSMulₗ_mem_compactlySupportedForms (J p) (hW α.property)
  have hpieceφ (α : SmoothForm I M ℝ k) (p : P) :=
    (SmoothForm.tsupport_funSMulₗ_subset_left (J p) α).trans (hJφ p)
  -- The pairings of the pieces `Jₚ α` with the ground states of the charts of Morse index `k`.
  let G : W → Pk → ℝ := fun α p ↦
    groundStatePairing (φ p) (hφ p).contMDiff (b p) (a p) t (x₀ p)
      (SmoothForm.funSMulₗ (J p) (α : SmoothForm I M ℝ k))
  let L : W →ₗ[ℝ] Pk → ℝ :=
    { toFun := G
      map_add' := fun α β ↦ funext fun p ↦ by
        simp only [G, Submodule.coe_add, map_add, Pi.add_apply]
        exact groundStatePairing_add (hφ p).contMDiff (hφ' p) (b p) (a p) t (x₀ p) (hpiece α p)
          (hpieceφ α p) (hpiece β p) (hpieceφ β p)
      map_smul' := fun r α ↦ funext fun p ↦ by
        simp only [G, SetLike.val_smul, map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact groundStatePairing_smul (φ p) (hφ p).contMDiff (b p) (a p) t (x₀ p) r _ }
  -- A form of `W` orthogonal to the ground states is zero, by the gap above the ground states.
  have hL : Function.Injective L := by
    -- Instance search for the additive group of `W` times out without this hint.
    let : AddCommGroup W := W.addCommGroup
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun α hα0 ↦ Subtype.ext ?_)
    have hα := hW α.property
    have hg := hgap α hα fun p hp ↦ congrFun hα0 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩
    have hN : 0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((α : SmoothForm I M ℝ k).val x) ((α : SmoothForm I M ℝ k).val x) •
          riemannianVolumeForm o x) :=
      integralTopForm_smul_riemannianVolumeForm_nonneg o fun x ↦ alternatingFormInner_self_nonneg _
    have hE := hWE α α.property
    have htC' := (div_lt_iff₀ hc₀).1 htC
    refine (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl
      hα).1 (le_antisymm ?_ hN)
    nlinarith
  simpa [rank_fun'] using LinearMap.lift_rank_le_of_injective L hL

end TauCeti
