/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Siegel
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Displacement.Ray
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProperAction

/-!
# Parabolic and loxodromic elements of discrete subgroups of `PU(1, q)`

In a discrete subgroup `Δ` of `PU(1, q)`, over `ℝ` or `ℂ`, a parabolic and a loxodromic element have
no common fixed point on the unit sphere. Indeed let `p ∈ Δ` be parabolic with fixed point `b`, and
let `h ∈ Δ` translate a geodesic line ending at `b`, towards `b`. For a point `x` of this line, the
conjugate `h⁻ᵏ p hᵏ` moves `x` as far as `p` moves `hᵏ • x`, and this distance is positive and tends
to `0`. But only finitely many elements of `Δ` move `x` a distance at most `1`.

So every element of `Δ` that fixes `b` has translation length `0`. Over `ℂ` it lies, in the
coordinates of the Siegel domain with `b` at infinity, in the group `M ⬝ N` of rotations and
Heisenberg translations: its dilation factor is `1`.

## Main results

All declarations are in the namespace `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup`.

* `discreteTopology_of_finite_setOf_dist_smul_lt`: a criterion for discreteness.
* `IsParabolic.not_isLoxodromic_of_smul_eq`: a parabolic and a loxodromic element of a discrete
  subgroup have no common fixed point.
* `IsParabolic.exists_conj_eq_toProjective_mul`: the stabilizer in `Δ` of the fixed point of a
  parabolic element of `Δ` is conjugate into `M ⬝ N`.
* `IsParabolic.image_ballMap_horoball_eq`: it preserves every horoball at that point.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open Filter Metric MulAction Set Topology

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open indefiniteUnitaryGroup Matrix.GeneralLinearGroup

section Discrete

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]

/-- Only finitely many elements of a discrete subgroup of `PU(1, q)` move a point of the ball a
bounded distance. -/
theorem finite_setOf_dist_smul_le (Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜))
    [DiscreteTopology Δ] (x : HyperbolicBall 𝕜 q) (r : ℝ) :
    {γ | γ ∈ Δ ∧ dist (γ • x) x ≤ r}.Finite := by
  have hK : IsCompact (HyperbolicBall.homeomorphBall '' closedBall x r) :=
    (isCompact_closedBall x r).image HyperbolicBall.homeomorphBall.continuous
  refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Δ)
    (isCompact_singleton (x := x.toBall)) hK).image Subtype.val).subset ?_
  rintro γ ⟨hγ, hd⟩
  refine ⟨⟨γ, hγ⟩, Set.Nonempty.ne_empty ⟨γ • x.toBall, ⟨x.toBall, rfl, rfl⟩, γ • x, hd, ?_⟩, rfl⟩
  rw [HyperbolicBall.homeomorphBall_apply, HyperbolicBall.toBall_smul]

/-- **A criterion for discreteness**: a subgroup of `PU(1, q)` is discrete if only finitely many of
its elements move some point of the ball a distance less than some `r > 0`. The converse is
`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.finite_setOf_dist_smul_le`. -/
theorem discreteTopology_of_finite_setOf_dist_smul_lt
    {Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)} (x : HyperbolicBall 𝕜 q) {r : ℝ}
    (hr : 0 < r) (h : {γ | γ ∈ Δ ∧ dist (γ • x) x < r}.Finite) : DiscreteTopology Δ := by
  have hcont : Continuous fun γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ↦
      dist (γ • x) x := by
    have : Continuous fun γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ↦
        HyperbolicBall.homeomorphBall.symm (γ • x.toBall) := by fun_prop
    exact (this.congr fun γ ↦ HyperbolicBall.homeomorphBall.injective
      (by simp)).dist continuous_const
  -- Remove the finitely many nontrivial elements from the neighbourhood `{d(γ • x, x) < r}` of `1`.
  refine discreteTopology_iff_isOpen_singleton_one.2 ?_
  have hopen := ((isOpen_Iio.preimage hcont).sdiff
    (h.subset (sdiff_subset (t := {1}))).isClosed).preimage (continuous_subtype_val (p := (· ∈ Δ)))
  convert hopen using 1
  ext γ
  by_cases hγ : γ = 1 <;> simp [hγ, hr]

variable {Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)} [DiscreteTopology Δ]
  {p h : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} {b : sphere (0 : EuclideanSpace 𝕜 q) 1}

/-- No element of a discrete subgroup translates a geodesic line towards the fixed point of a
parabolic element of that subgroup. -/
private theorem IsParabolic.false_of_translates (hpar : IsParabolic p) (hp : p ∈ Δ) (hh : h ∈ Δ)
    (hpb : p • b = b) {σ : ℝ → HyperbolicBall 𝕜 q} (hσ : Isometry σ)
    (hlim : Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atTop (𝓝 b)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (htrans : ∀ s, h • σ s = σ (s + ℓ)) : False := by
  have hpow (k : ℕ) : h ^ k • σ 0 = σ (k * ℓ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, htrans]
      congr 1
      push_cast
      ring
  -- The displacement of the conjugate `h⁻ᵏ p hᵏ` at `σ 0` is that of `p` at `σ (k ℓ)`.
  let c (k : ℕ) := (h ^ k)⁻¹ * p * h ^ k
  have hdist (k : ℕ) : dist (c k • σ 0) (σ 0) = dist (p • σ (k * ℓ)) (σ (k * ℓ)) := by
    rw [← dist_smul (h ^ k) (c k • σ 0), ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
      one_mul, mul_smul, hpow]
  have hray : Tendsto (fun k : ℕ ↦ dist (c k • σ 0) (σ 0)) atTop (𝓝 0) := by
    have hray := hpar.tendsto_dist_smul_of_isometry hpb (hσ.comp isometry_subtype_coe)
      (hlim.comp (tendsto_comp_val_Ici_atTop.2 tendsto_id))
    have hk : Tendsto (fun k : ℕ ↦ (k : ℝ) * ℓ) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hℓ
    refine ((tendsto_comp_val_Ici_atTop (f := fun s ↦ dist (p • σ s) (σ s))).1 hray |>.comp
      hk).congr fun k ↦ (hdist k).symm
  -- So one of the finitely many elements of `Δ` moving `σ 0` at most `1` would fix it.
  have hfin := (finite_setOf_dist_smul_le Δ (σ 0) 1).image fun γ ↦ dist (γ • σ 0) (σ 0)
  have h0 : (0 : ℝ) ∈ (fun γ ↦ dist (γ • σ 0) (σ 0)) '' {γ | γ ∈ Δ ∧ dist (γ • σ 0) (σ 0) ≤ 1} := by
    refine hfin.isClosed.mem_of_tendsto hray ?_
    filter_upwards [hray.eventually_le_const zero_lt_one] with k hk
    exact ⟨c k, ⟨mul_mem (mul_mem (inv_mem (pow_mem hh k)) hp) (pow_mem hh k), hk⟩, rfl⟩
  obtain ⟨γ, -, hγ⟩ := h0
  have hev := hray.eventually_mem (hfin.subset sdiff_subset |>.isClosed.isOpen_compl.mem_nhds
    (s := ((fun γ ↦ dist (γ • σ 0) (σ 0)) '' {γ | γ ∈ Δ ∧ dist (γ • σ 0) (σ 0) ≤ 1} \ {0})ᶜ)
    (by simp))
  obtain ⟨k, hk, hk1⟩ := (hev.and (hray.eventually_le_const zero_lt_one)).exists
  have hne : dist (c k • σ 0) (σ 0) ≠ 0 := by
    rw [hdist]
    exact (hpar.translationLength_eq_zero ▸ hpar.translationLength_lt_dist_smul _).ne'
  exact hk ⟨⟨c k, ⟨mul_mem (mul_mem (inv_mem (pow_mem hh k)) hp) (pow_mem hh k), hk1⟩, rfl⟩, hne⟩

/-- **A parabolic and a loxodromic element of a discrete subgroup of `PU(1, q)` have no common fixed
point** on the unit sphere. -/
theorem IsParabolic.not_isLoxodromic_of_smul_eq (hpar : IsParabolic p) (hp : p ∈ Δ) (hh : h ∈ Δ)
    (hpb : p • b = b) (hhb : h • b = b) : ¬IsLoxodromic h := by
  intro hlox
  obtain ⟨b₁, b₂, σ, -, hfix, hσ, hbot, htop, htrans⟩ := hlox.exists_axis
  have hb : b ∈ ({b₁, b₂} : Set _) := hfix ▸ hhb
  rcases hb with rfl | rfl
  · -- The inverse of `h` translates the reversed axis towards `b`.
    refine hpar.false_of_translates (σ := fun s ↦ σ (-s)) hp (inv_mem hh) hpb
      (hσ.comp (IsometryEquiv.neg ℝ).isometry) (hbot.comp tendsto_neg_atTop_atBot)
      hlox.translationLength_pos fun s ↦ ?_
    rw [inv_smul_eq_iff, htrans]
    congr 1
    ring
  · exact hpar.false_of_translates hp hh hpb hσ htop hlox.translationLength_pos htrans

/-- An element of a discrete subgroup of `PU(1, q)` fixing the fixed point `b` of a parabolic
element of that subgroup preserves every horoball at `b`. -/
theorem IsParabolic.image_ballMap_horoball_eq {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}
    (hpar : IsParabolic p) (hp : p ∈ Δ) (hpb : p • b = b)
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ Δ)
    (hgb : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) • b = b) (c : ℝ) :
    ballMap (g : GL (Fin 1 ⊕ q) 𝕜) '' horoball 𝕜 (b : EuclideanSpace 𝕜 q) c =
      horoball 𝕜 (b : EuclideanSpace 𝕜 q) c := by
  have hb : ‖(b : EuclideanSpace 𝕜 q)‖ ≤ 1 := by simp
  have hgb' := mem_fixedBy_sphere_mk.1 hgb
  have h1 := not_not.1 ((isLoxodromic_mk_iff_norm_ballMapDenom_ne_one hb hgb').not.1
    (hpar.not_isLoxodromic_of_smul_eq hp hg hpb hgb))
  rw [image_ballMap_horoball g.property hb, hgb', h1, one_pow, one_mul]

end Discrete

section Siegel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] [DecidableEq q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))
  {Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} [DiscreteTopology Δ]
  {p δ σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ} {b : sphere (0 : EuclideanSpace ℂ q) 1}

/-- **The stabilizer in a discrete subgroup of the fixed point of a parabolic element lies in
`M ⬝ N` after conjugation**: let `σ` carry the fixed point `b` of a parabolic element of `Δ` to the
pole of the Siegel domain. For every `δ ∈ Δ` fixing `b`, the conjugate `σ * δ * σ⁻¹` is the product
of a Heisenberg translation and a rotation. -/
theorem IsParabolic.exists_conj_eq_toProjective_mul (hpar : IsParabolic p) (hp : p ∈ Δ)
    (hpb : p • b = b) (hσ : σ • b = siegelPole e) (hδ : δ ∈ Δ) (hδb : δ • b = b) :
    ∃ (n : SiegelHeisenberg E) (U : E ≃ₗᵢ[ℂ] E), σ * δ * σ⁻¹ =
      SiegelHeisenberg.toProjective e n * SiegelParabolic.toProjective e (.inr (U, 1)) := by
  have hpole : σ * δ * σ⁻¹ ∈
      stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (siegelPole e) := by
    rw [mem_stabilizer_iff, ← hσ, mul_smul, mul_smul, inv_smul_smul, hδb]
  obtain ⟨x, hx⟩ := (SiegelParabolic.range_toProjective e).ge hpole
  have hs : x.scale = 1 := by
    have h := isLoxodromic_conj_iff.not.2 (hpar.not_isLoxodromic_of_smul_eq hp hδ hpb hδb)
      (σ := σ)
    rwa [← hx, SiegelParabolic.isLoxodromic_toProjective_iff, not_not] at h
  have hr : x.right = (x.right.1, 1) :=
    Prod.ext rfl (Subtype.ext ((SiegelParabolic.scale_def x).symm.trans hs))
  refine ⟨x.left, x.right.1, ?_⟩
  rw [← hx, ← SiegelParabolic.toProjective_inl, ← map_mul, ← hr,
    SemidirectProduct.inl_left_mul_inr_right]

end Siegel

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
