/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Linear
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Theorem
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# The tube of a linear slice

Let a finite-dimensional real Lie group `G` act smoothly on a manifold `M`, let `K` be a closed
subgroup of `G` with a Lie group structure, and let `V` be a finite-dimensional representation of
`K`. A linear slice `ι : W → M` (`TauCeti.IsLinearSlice`), on a `K`-invariant open neighbourhood `W`
of `0` in `V`, is the fibre of a **tube**: the action map

`G ×_K W → M`, `[g, v] ↦ g • ι v`

is a `G`-equivariant diffeomorphism onto the open `G`-invariant neighbourhood `G • ι(W)` of the
orbit `G • ι 0` (`TauCeti.IsLinearSlice.exists_partialDiffeomorph_liftRightTranslation`). The proof
(Diez–Rudolph, §2.2) uses only the conditions (SL1)–(SL3) of a slice, not properness:

* the action map is injective on `G ×_K W`: if `g • ι v = g' • ι v'`, then `g'⁻¹ g` moves `ι v`
  into the slice, so it lies in `K` by (SL2), and `ι (g'⁻¹ g • v) = ι v'` by (SL1); as `ι` is
  injective on `W`, `[g, v] = [g', g'⁻¹ g • v] = [g', v']`;
* it is a local diffeomorphism at `[1, v]`: by (SL3), `Φ (m, w) = χ m • ι w` is a diffeomorphism of
  `O × W` onto an open set, and `(m, w) ↦ [χ m, w]` composed with `Φ⁻¹` is a smooth inverse of the
  action map near `[1, v]`. By equivariance it is then a local diffeomorphism at every `[g, v]`.

An injective local diffeomorphism is a diffeomorphism onto its open image
(`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_of_injOn`).

For a proper action, the slice theorem `TauCeti.exists_isLinearSlice_of_finiteDimensional`
provides the slice, so there is a tube around every orbit: if `σ : V → M` is smooth and
`K`-equivariant near `0`, for the stabilizer `K` of `σ 0`, with differential at `0` injective with
range a complement of the orbit tangent space `𝔤 · σ 0`, then `[g, v] ↦ g • σ v` is a
`G`-equivariant diffeomorphism from `G ×_K W` onto `G • σ(W)` for a `K`-invariant open
neighbourhood `W` of `0` (`TauCeti.BalancedProduct.exists_partialDiffeomorph_smul_of_eventually`).
Replacing `σ` by the constant `σ 0` off `W` keeps it `K`-equivariant, so that the action map
descends to `G ×_K V`.

## Main results

* `TauCeti.IsLinearSlice.exists_partialDiffeomorph_liftRightTranslation`: a linear slice is the
  fibre of the tube `G ×_K W ≅ G • ι(W)`.
* `TauCeti.BalancedProduct.exists_partialDiffeomorph_smul_of_eventually`: the tube around an orbit
  of a proper action, for a slice given near the base point.

## References

* T. Diez and G. Rudolph, *Slice theorem and orbit type stratification in infinite dimensions*,
  Differential Geometry and its Applications **65** (2019), Section 2.2 (a slice is the fibre of a
  tube).
* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Theorem 1.25.
-/

public section

open Filter Function Set Manifold MulAction Topology
open scoped ContDiff Manifold

namespace TauCeti

open BalancedProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {G : Type*} [Group G] {K : Subgroup G}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [LieGroup I ∞ G] [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction G M] [ContMDiffSMul I IM ∞ G M]

namespace IsLinearSlice

variable {ι : V →ₑ[((↑) : K → G)] M} {W : Set V}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [IsClosed (K : Set G)]
  [FiniteDimensional ℝ V] [ContMDiffSMul I IM ∞ G M] in
/-- The action map `[g, v] ↦ g • ι v` of a linear slice `ι` on `W` is injective on `G ×_K W`. -/
private theorem injOn_liftRightTranslation (h : IsLinearSlice I IM K ι W) :
    InjOn (liftRightTranslation ι)
      {y | ∃ g, ∃ v ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) v} := by
  rintro _ ⟨g, v, hv, rfl⟩ _ ⟨g', v', hv', rfl⟩ heq
  rw [liftRightTranslation_mk, liftRightTranslation_mk] at heq
  -- `g'⁻¹ g` moves `ι v` into the slice, so it lies in `K`.
  have hk : g'⁻¹ * g ∈ K := h.mem_of_smul_eq _ v hv v' hv' (by rw [mul_smul, heq, inv_smul_smul])
  have hkv : (⟨_, hk⟩ : K) • v = v' := h.injOn (h.smul_mem _ v hv) hv' (by
    rw [h.map_smul _ v hv, Subgroup.coe_mk, mul_smul, heq, inv_smul_smul])
  rw [← hkv, ← mk_toRightTranslation_mul, Subgroup.coe_mk, mul_inv_cancel_left]

/-- The action map `[g, v] ↦ g • ι v` of a linear slice `ι` on `W` is smooth on `G ×_K W`, as
`(g, v) ↦ g • ι v` is smooth on `G × W` and `G × V → G ×_K V` is a submersion. -/
private theorem contMDiffOn_liftRightTranslation (h : IsLinearSlice I IM K ι W) :
    letI := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    ContMDiffOn 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) IM ∞ (liftRightTranslation ι)
      {y | ∃ g, ∃ v ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) v} := by
  let _ := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
  have hq := isSubmersion_quotientMk_rightTranslation (K := K) (Z := V) (I := I) (IZ := 𝓘(ℝ, V))
    (F := F)
  rintro _ ⟨g, v, hv, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt
    (((hq.isSubmersionAt (K.toRightTranslation g, v)).contMDiffAt_comp_iff le_rfl).1 ?_)
  rw [liftRightTranslation_comp_quotientMk]
  exact ((Subgroup.RightTranslation.contMDiff_toRightTranslation_symm (I := I) ∞).comp
    (contMDiff_fst (J := 𝓘(ℝ, V)) (N := V))).contMDiffAt.smul
    ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hv)).comp _ contMDiffAt_snd)

/-- The action map of a linear slice `ι` on `W` is a local diffeomorphism at `[1, v]` for `v ∈ W`:
in the coordinates `ψ (m, w) = [χ m, w]` of `G ×_K W` given by the local section `χ` of (SL3), it is
the diffeomorphism `Φ (m, w) = χ m • ι w`, so `ψ ∘ Φ⁻¹` is a smooth local inverse. -/
private theorem isLocalDiffeomorphAt_liftRightTranslation (h : IsLinearSlice I IM K ι W) {v : V}
    (hv : v ∈ W) :
    letI := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    IsLocalDiffeomorphAt 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) IM ∞
      (liftRightTranslation ι) (BalancedProduct.mk K (K.toRightTranslation 1) v) := by
  let _ := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) (G := K) (M := V) ∞
  obtain ⟨𝔪, χ, O, Φ, -, h0O, hχ0, hχ, hsrc, hΦ⟩ := h.exists_partialDiffeomorph
  have hT := h.contMDiffOn_liftRightTranslation (F := F)
  let ψ (p : 𝔪 × V) : BalancedProduct K K.RightTranslation V :=
    BalancedProduct.mk K (K.toRightTranslation (χ p.1)) p.2
  have hψ : ContMDiffOn (𝓘(ℝ, 𝔪).prod 𝓘(ℝ, V)) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) ∞ ψ
      (O ×ˢ W) :=
    (isSubmersion_quotientMk_rightTranslation (K := K) (Z := V) (I := I) (IZ := 𝓘(ℝ, V))
      (F := F)).contMDiff.comp_contMDiffOn
      (((Subgroup.RightTranslation.contMDiff_toRightTranslation (K := K) (I := I)
        ∞).comp_contMDiffOn (hχ.comp contMDiffOn_fst fun p (hp : p ∈ O ×ˢ W) ↦ hp.1)).prodMk
        contMDiffOn_snd)
  have hψW (p : 𝔪 × V) (hp : p ∈ O ×ˢ W) :
      ψ p ∈ {y | ∃ g, ∃ v ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) v} :=
    ⟨χ p.1, p.2, hp.2, rfl⟩
  have hS (x : M) (hx : x ∈ Φ.target) : Φ.invFun x ∈ O ×ˢ W := hsrc ▸ Φ.map_target' hx
  have hTψ (x : M) (hx : x ∈ Φ.target) : liftRightTranslation ι (ψ (Φ.invFun x)) = x := by
    rw [liftRightTranslation_mk, ← hΦ _ (hS x hx)]
    exact Φ.right_inv' hx
  -- The action map on the points of `G ×_K W` sent into the target of `Φ`, inverse `ψ ∘ Φ⁻¹`.
  let Ψ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) IM
      (BalancedProduct K K.RightTranslation V) M ∞ :=
    { toFun := liftRightTranslation ι
      invFun := ψ ∘ Φ.invFun
      source := {y | ∃ g, ∃ v ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) v} ∩
        liftRightTranslation ι ⁻¹' Φ.target
      target := Φ.target
      map_source' := fun _ hy ↦ hy.2
      map_target' := fun x hx ↦ ⟨hψW _ (hS x hx), by
        change liftRightTranslation ι (ψ (Φ.invFun x)) ∈ Φ.target
        rw [hTψ x hx]
        exact hx⟩
      left_inv' := fun y hy ↦ h.injOn_liftRightTranslation (hψW _ (hS _ hy.2)) hy.1 (hTψ _ hy.2)
      right_inv' := hTψ
      open_source := hT.continuousOn.isOpen_inter_preimage
        (isOpen_setOf_exists_mk_toRightTranslation h.isOpen) Φ.open_target
      open_target := Φ.open_target
      contMDiffOn_toFun := hT.mono inter_subset_left
      contMDiffOn_invFun := hψ.comp Φ.contMDiffOn_invFun hS }
  refine isLocalDiffeomorphAt_of_eqOn (Φ := Ψ) ⟨⟨1, v, hv, rfl⟩, ?_⟩ fun _ _ ↦ rfl
  -- `[1, v]` is sent to `ι v = Φ (0, v)`.
  have h0v : ((0 : 𝔪), v) ∈ O ×ˢ W := ⟨h0O, hv⟩
  change liftRightTranslation ι (BalancedProduct.mk K (K.toRightTranslation 1) v) ∈ Φ.target
  rw [liftRightTranslation_mk, one_smul, ← show Φ (0, v) = ι v by rw [hΦ _ h0v]; simp [hχ0]]
  exact Φ.map_source' (hsrc ▸ h0v)

/-- **A linear slice is the fibre of a tube** (Diez–Rudolph, §2.2). Let `ι : V → M` be
`K`-equivariant, and let it restrict to a linear slice on `W`. Then there is a partial
diffeomorphism `Φ` of `G ×_K V` into `M` such that

* `Φ` is the action map `[g, v] ↦ g • ι v`;
* its source is the open subset `G ×_K W` of the classes `[g, v]` with `v ∈ W`;
* its target is the open `G`-invariant neighbourhood `G • ι(W)` of the orbit `G • ι 0`;
* its inverse is `G`-equivariant.

The action map is injective on `G ×_K W` by (SL1) and (SL2), and a local diffeomorphism by (SL3);
no properness of the action is needed. -/
theorem exists_partialDiffeomorph_liftRightTranslation (h : IsLinearSlice I IM K ι W) :
    letI := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) IM
        (BalancedProduct K K.RightTranslation V) M ∞,
      ⇑Φ = liftRightTranslation ι ∧
      Φ.source = {y | ∃ g, ∃ v ∈ W, y = BalancedProduct.mk K (K.toRightTranslation g) v} ∧
      Φ.target = {x | ∃ g : G, ∃ v ∈ W, x = g • ι v} ∧
      ∀ g : G, ∀ x ∈ Φ.target, Φ.symm (g • x) = g • Φ.symm x := by
  let _ := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
  have : Nonempty (BalancedProduct K K.RightTranslation V) :=
    ⟨BalancedProduct.mk K (K.toRightTranslation 1) 0⟩
  refine exists_partialDiffeomorph_liftRightTranslation_of_injOn h.isOpen
    h.injOn_liftRightTranslation ?_
  rintro ⟨_, g, v, hv, rfl⟩
  exact isLocalDiffeomorphAt_liftRightTranslation_of_isLocalDiffeomorphAt_one
    (h.isLocalDiffeomorphAt_liftRightTranslation hv) g

end IsLinearSlice

namespace BalancedProduct

/-- **The tube around an orbit of a proper action.** Let `G` act properly on a boundaryless
manifold `M`, let `K` be the stabilizer of `σ 0`, with a Lie group structure, and let `V` be a
finite-dimensional representation of `K`. Let `σ : V → M` be smooth and `K`-equivariant near `0`,
with differential at `0` injective with range a complement of the orbit tangent space `𝔤 · σ 0`.
Then there are a `K`-invariant open neighbourhood `W` of `0` and a partial diffeomorphism `Φ` of
`G ×_K V` into `M` such that

* its source is the open subset `G ×_K W` of the classes `[g, v]` with `v ∈ W`;
* `Φ [g, v] = g • σ v` there;
* its target is the open `G`-invariant neighbourhood `G • σ(W)` of the orbit `G • σ 0`;
* its inverse is `G`-equivariant.

The slice theorem `TauCeti.exists_isLinearSlice_of_finiteDimensional` makes `σ` a linear slice on
`W`, which is the fibre of the tube by
`TauCeti.IsLinearSlice.exists_partialDiffeomorph_liftRightTranslation`. This covers the
restriction of a local addition, or of the Riemannian exponential map at `σ 0`, to a linear
slice. -/
theorem exists_partialDiffeomorph_smul_of_eventually [IsManifold IM ∞ M] [CompleteSpace EM]
    [ProperSMul G M] [BoundarylessManifold IM M] {σ : V → M}
    (hσ : ∀ᶠ v in 𝓝 0, ContMDiffAt 𝓘(ℝ, V) IM ∞ σ v)
    (hσK : ∀ᶠ v in 𝓝 0, ∀ k : K, σ (k • v) = (k : G) • σ v)
    (hK : (K : Set G) = MulAction.stabilizer G (σ 0)) (hinj : Injective (mfderiv 𝓘(ℝ, V) IM σ 0))
    (hcompl : IsCompl ((InfinitesimalAction.fundamental I G IM M).orbitTangent (σ 0))
      (LinearMap.range (mfderiv 𝓘(ℝ, V) IM σ 0).toLinearMap)) :
    letI := rightTranslationChartedSpace K V I 𝓘(ℝ, V) F
    ∃ (W : Set V) (Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × V)) IM
        (BalancedProduct K K.RightTranslation V) M ∞),
      IsOpen W ∧ (0 : V) ∈ W ∧ (∀ k : K, ∀ v ∈ W, k • v ∈ W) ∧
      Φ.source = {y | ∃ g, ∃ v ∈ W, y = mk K (K.toRightTranslation g) v} ∧
      (∀ g : G, ∀ v ∈ W, Φ (mk K (K.toRightTranslation g) v) = g • σ v) ∧
      Φ.target = {y | ∃ g : G, ∃ v ∈ W, y = g • σ v} ∧
      ∀ g : G, ∀ y ∈ Φ.target, Φ.symm (g • y) = g • Φ.symm y := by
  have := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) (G := K) (M := V) ∞
  obtain ⟨W, hW⟩ := exists_isLinearSlice_of_finiteDimensional hσ hσK hK hinj hcompl
  -- Off `W`, replace `σ` by the constant `σ 0`, which `K` fixes, to make it equivariant everywhere.
  have hσ0 (k : K) : (k : G) • σ 0 = σ 0 := by rw [← hW.map_smul k 0 hW.zero_mem, smul_zero]
  have hWK (k : K) (v : V) : k • v ∈ W ↔ v ∈ W :=
    ⟨fun hv ↦ inv_smul_smul k v ▸ hW.smul_mem k⁻¹ _ hv, hW.smul_mem k v⟩
  classical
  let ι : V →ₑ[((↑) : K → G)] M :=
    { toFun := W.piecewise σ fun _ ↦ σ 0
      map_smul' := fun k v ↦ by
        by_cases hv : v ∈ W
        · rw [piecewise_eq_of_mem _ _ _ ((hWK k v).2 hv), piecewise_eq_of_mem _ _ _ hv]
          exact hW.map_smul k v hv
        · rw [piecewise_eq_of_notMem _ _ _ (mt (hWK k v).1 hv), piecewise_eq_of_notMem _ _ _ hv]
          exact (hσ0 k).symm }
  have hι : EqOn σ ι W := fun v hv ↦ (piecewise_eq_of_mem W σ (fun _ ↦ σ 0) hv).symm
  obtain ⟨Φ, hΦ, hsource, htarget, hsymm⟩ :=
    (hW.congr hι).exists_partialDiffeomorph_liftRightTranslation (F := F)
  refine ⟨W, Φ, hW.isOpen, hW.zero_mem, hW.smul_mem, hsource, fun g v hv ↦ ?_, ?_, hsymm⟩
  · rw [hΦ, liftRightTranslation_mk, ← hι hv]
  · rw [htarget]
    ext y
    exact exists_congr fun g ↦ exists_congr fun v ↦ and_congr_right fun hv ↦ by rw [← hι hv]

end BalancedProduct

end TauCeti
