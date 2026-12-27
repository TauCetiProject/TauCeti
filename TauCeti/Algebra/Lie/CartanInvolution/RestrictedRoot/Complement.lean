/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive
public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Iwasawa
import TauCeti.Algebra.Lie.CenterProjection
import TauCeti.Analysis.InnerProductSpace.Trace.Commutator
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The `𝔞`-stable complements of `𝔨 + 𝔞`

Let `θ` be a reductive Cartan involution of a real Lie algebra `𝔤₀` with Cartan decomposition
`𝔤₀ = 𝔨 ⊕ 𝔭`, and `𝔞` a maximal abelian subspace of `𝔭`. For a regular element `H₀` of `𝔞` the sum
`𝔫₊` of the restricted root spaces positive at `H₀` is a Lie subalgebra normalized by `𝔞` with
`𝔤₀ = (𝔨 + 𝔞) ⊕ 𝔫₊`. This file proves the converse: every Lie subalgebra `𝔫` normalized by `𝔞`
with `𝔤₀ = (𝔨 + 𝔞) ⊕ 𝔫` is the `𝔫₊` of some regular element
(`LieEquiv.IsReductiveCartanInvolution.exists_eq_positiveRestrictedRootSubalgebra`).

## Proof

Fix an inner product `Q` on `𝔤₀` for which the adjoint of `ad x` is `-ad (θ x)`, and let `H₀ ∈ 𝔞`
represent the functional `H ↦ tr (ad H | 𝔫)` for `Q`. For a nonzero `x ∈ 𝔫 ∩ 𝔤_μ` put
`h = [x, -θ x]`, so that `h ∈ 𝔞`, `Q(h, H) = μ(H) Q(θ x, θ x)` for `H ∈ 𝔞`, and `ad h = [T, T*]` for
`T = ad x`. The trace of `[T, T*]` on the `T`-invariant subspace `𝔫` is positive, unless `𝔫` is
invariant under `T* = -ad (θ x)`, which would put `h` in `𝔞 ∩ 𝔫 = 0`. So
`μ(H₀) Q(θ x, θ x) = Q(h, H₀) = tr (ad h | 𝔫) > 0`. Hence `𝔫` lies in the sum of the restricted root
spaces positive at `H₀`. Both are complements of `𝔨 + 𝔞`, so they are equal; and a restricted root
vanishing at `H₀` would give elements of `𝔤₀` outside `𝔨 + 𝔞 + 𝔫`.

No nilpotence or root-system argument is used: that the roots of `𝔫` form a positive system is part
of the conclusion.

## Main results

* `Submodule.iSup_inf_restrictedRootSpace_of_iSup_eq_top`: a subspace normalized by `𝔞` is the sum
  of its intersections with the restricted root spaces.
* `LieEquiv.IsReductiveCartanInvolution.exists_posDef_isAdjointPair`: the inner product `Q`.
* `LieEquiv.IsReductiveCartanInvolution.exists_eq_positiveRestrictedRootSubalgebra`: every
  `𝔞`-stable Lie subalgebra complementing `𝔨 + 𝔞` is the sum of the restricted root spaces positive
  at a regular element.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open Module LieAlgebra

/-- **Decomposition of an `ad 𝔞`-stable subspace**: if the restricted root spaces of `𝔞` span the
Lie algebra, a subspace stable under `ad 𝔞` is the sum of its intersections with them. -/
theorem Submodule.iSup_inf_restrictedRootSpace_of_iSup_eq_top {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {𝔞 : Submodule K L} (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
    (p : Submodule K L) (hp : ∀ H ∈ 𝔞, ∀ x ∈ p, ⁅H, x⁆ ∈ p) :
    ⨆ μ : Dual K 𝔞, p ⊓ 𝔞.restrictedRootSpace μ = p := by
  simp only [restrictedRootSpace_eq_iInf] at hspan ⊢
  have h := inf_iSup_iInf_eigenspace (f := fun H : 𝔞 ↦ ad K L H) p
    (fun H x hx ↦ hp H H.property x hx) (fun (μ : Dual K 𝔞) H ↦ μ H)
  rw [← h, hspan, inf_top_eq]

namespace LieEquiv.IsReductiveCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}

/-- **An inner product adapted to a reductive Cartan involution**: there is a positive definite
symmetric bilinear form for which the adjoint of `ad x` is `-ad (θ x)`. It is the sum of the twisted
Killing form, which is degenerate exactly along the centre, and any inner product of the central
components. -/
theorem exists_posDef_isAdjointPair (hθ : θ.IsReductiveCartanInvolution) :
    ∃ Q : LinearMap.BilinForm ℝ L, Q.IsSymm ∧ Q.toQuadraticMap.PosDef ∧
      ∀ x y z, Q ⁅x, y⁆ z = Q y ⁅-θ x, z⁆ := by
  have hc := hθ.isCompl_center_derivedSeries
  let e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let f : L →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L)) := e ∘ₗ centerProjection hc
  let q : LinearMap.BilinForm ℝ L := (innerₗ (EuclideanSpace ℝ (Fin (finrank ℝ L)))).compl₁₂ f f
  have hq (x y : L) : q x y = inner ℝ (f x) (f y) := rfl
  refine ⟨θ.twistedKillingForm + q, ?_, fun x hx ↦ ?_, fun x y z ↦ ?_⟩
  · refine ⟨fun x y ↦ ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hq, hq,
      real_inner_comm, (θ.isSymm_twistedKillingForm hθ.involutive).eq]
  · rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.add_apply, LinearMap.add_apply, hq,
      real_inner_self_eq_norm_sq, twistedKillingForm_apply]
    -- only the component of `x` in `[L, L]` contributes to the Killing form
    set z := centerProjection hc x
    have hz : z ∈ center ℝ L := centerProjection_apply_mem_center hc x
    have hd : x - z ∈ derivedSeries ℝ L 1 :=
      (centerProjection_apply_eq_zero_iff hc).1 (by simp [z])
    let d : derivedSeries ℝ L 1 := ⟨x - z, hd⟩
    have hzy (y : L) : killingForm ℝ L z y = 0 := by
      have h0 : ad ℝ L z = 0 := by
        ext y
        rw [ad_apply, ← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ _ _ _).1 hz y, neg_zero,
          LinearMap.zero_apply]
      rw [killingForm_apply_apply, h0, LinearMap.zero_comp, map_zero]
    have hκ : killingForm ℝ L x (θ x) =
        killingForm ℝ (derivedSeries ℝ L 1) d (θ.derivedSeriesCongr 1 d) := by
      have h1 : killingForm ℝ L (x - z) (θ z) = 0 := by
        rw [LieModule.traceForm_comm, ← killingForm_of_equiv_apply θ, hθ.involutive, hzy]
      -- a restricted bilinear form is evaluated in `L`, by definition
      have h2 (y : derivedSeries ℝ L 1) : killingForm ℝ (derivedSeries ℝ L 1) d y =
          killingForm ℝ L (x - z) y := by
        rw [LieIdeal.killingForm_eq]
        rfl
      rw [h2, coe_derivedSeriesCongr]
      calc killingForm ℝ L x (θ x)
        _ = killingForm ℝ L (x - z) (θ x) := by
          rw [map_sub, LinearMap.sub_apply, hzy, sub_zero]
        _ = killingForm ℝ L (x - z) (θ (x - z)) := by
          rw [map_sub θ, map_sub (killingForm ℝ L (x - z)), h1, sub_zero]
    rcases eq_or_ne d 0 with h0 | h0
    · have hxz : x = z := sub_eq_zero.1 (congrArg Subtype.val h0)
      have : f x ≠ 0 := by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ne_eq, e.map_eq_zero_iff]
        exact fun h ↦ hx (hxz.trans h)
      rw [hκ, h0, map_zero, LinearMap.zero_apply, neg_zero, zero_add]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 this)
    · rw [hκ]
      exact add_pos_of_pos_of_nonneg
        (neg_pos.2 (hθ.isCartanInvolution_derivedSeries.killingForm_apply_apply_neg h0))
        (sq_nonneg _)
  · have h0 (x y : L) : f ⁅x, y⁆ = 0 := by simp [f]
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hq, hq,
      h0, h0, inner_zero_left, inner_zero_right, twistedKillingForm_eq_twistedForm,
      twistedForm_lie_apply hθ.involutive (LieModule.traceForm_lieInvariant ℝ L L)]

variable {𝔞 : Submodule ℝ L} {𝔫 : LieSubalgebra ℝ L}

/-- There is `H₀ ∈ 𝔞` such that `𝔫` lies in the sum of the restricted root spaces positive at
`H₀`. -/
private theorem exists_le_positiveRestrictedRootSpace (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h𝔫 : ∀ H ∈ 𝔞, ∀ x ∈ 𝔫, ⁅H, x⁆ ∈ 𝔫)
    (hd : Disjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞) 𝔫.toSubmodule) :
    ∃ H₀ : 𝔞, 𝔫.toSubmodule ≤ 𝔞.positiveRestrictedRootSpace H₀ := by
  obtain ⟨Q, hQ, hpos, hadj⟩ := hθ.exists_posDef_isAdjointPair
  -- `χ H` is the trace of `ad H` on `𝔫`
  let r : 𝔞 →ₗ[ℝ] End ℝ 𝔫.toSubmodule :=
    { toFun H := (ad ℝ L (H : L)).restrict (p := 𝔫.toSubmodule) (q := 𝔫.toSubmodule)
        (h𝔫 H H.property)
      map_add' H H' := LinearMap.ext fun x ↦ Subtype.ext (add_lie (H : L) (H' : L) (x : L))
      map_smul' c H := LinearMap.ext fun x ↦ Subtype.ext (smul_lie c (H : L) (x : L)) }
  let χ : Dual ℝ 𝔞 := LinearMap.trace ℝ _ ∘ₗ r
  have hnd : (Q.restrict 𝔞).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_of_anisotropic _ fun H hH ↦
      Subtype.ext (hpos.anisotropic (H : L) hH)
  let H₀ : 𝔞 := (Q.restrict 𝔞).toDual hnd |>.symm χ
  have hH₀ (H : 𝔞) : Q H₀ H = χ H :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) χ H
  refine ⟨H₀, ?_⟩
  rw [← Submodule.iSup_inf_restrictedRootSpace_of_iSup_eq_top (hθ.iSup_restrictedRootSpace_eq_top
    h𝔞.le_cartanP fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) 𝔫.toSubmodule h𝔫]
  refine iSup_le fun μ x ⟨hx𝔫, hx⟩ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  refine Submodule.restrictedRootSpace_le_positiveRestrictedRootSpace ?_ hx
  have hθx : θ x ∈ 𝔞.restrictedRootSpace (-μ) := apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hx
  -- `h = [x, -θ x]` lies in `𝔤_0 ∩ 𝔭 = 𝔞`
  have hh : ⁅x, -θ x⁆ ∈ 𝔞 := by
    rw [← h𝔞.restrictedRootSpace_zero_inf_cartanP]
    refine ⟨by simpa using Submodule.lie_mem_restrictedRootSpace hx (neg_mem hθx), ?_⟩
    rw [SetLike.mem_coe, mem_cartanP, LieEquiv.map_lie, map_neg, hθ.involutive, lie_neg, lie_neg,
      neg_neg, lie_skew]
  let h : 𝔞 := ⟨_, hh⟩
  have hQh (H : 𝔞) : Q (h : L) H = μ H * Q (θ x) (θ x) := by
    have h1 := Submodule.mem_restrictedRootSpace.1 hθx H
    rw [hadj, ← lie_skew, lie_neg, neg_neg, h1]
    simp
  have hθx0 : 0 < Q (θ x) (θ x) := hpos _ fun h0 ↦ hx0 (θ.injective (h0.trans (map_zero θ).symm))
  -- `ad h` is the commutator of `ad x` with its adjoint
  have had : ad ℝ L (h : L) = ad ℝ L x ∘ₗ ad ℝ L (-θ x) - ad ℝ L (-θ x) ∘ₗ ad ℝ L x := by
    ext y
    simp only [h, ad_apply, LinearMap.sub_apply, LinearMap.comp_apply, lie_lie]
  have hχ : 0 < χ h := by
    have key := LinearMap.BilinForm.trace_restrict_commutator_pos hQ hpos
      (T := ad ℝ L x) (S := ad ℝ L (-θ x)) (hadj x) (W := 𝔫.toSubmodule)
      (fun y hy ↦ 𝔫.lie_mem hx𝔫 hy) (fun y hy ↦ had ▸ h𝔫 h hh y hy) fun hS ↦ ?_
    · refine key.trans_eq (congrArg (LinearMap.trace ℝ _) (LinearMap.ext fun y ↦ Subtype.ext ?_))
      exact (LinearMap.congr_fun had y).symm
    · -- otherwise `h ∈ 𝔞 ∩ 𝔫 = 0`, so `μ = 0` and `x ∈ 𝔤_0 ∩ 𝔫 = 0`
      have hh𝔫 : ⁅x, -θ x⁆ ∈ 𝔫 := by
        rw [← lie_skew]
        exact neg_mem (hS x hx𝔫)
      have h0 : ⁅x, -θ x⁆ = 0 :=
        Submodule.disjoint_def.1 (hd.mono_left le_sup_right) _ hh hh𝔫
      have hμ : μ = 0 := LinearMap.ext fun H ↦ by
        have := hQh H
        rw [show (h : L) = 0 from h0, map_zero, LinearMap.zero_apply] at this
        exact (mul_eq_zero.1 this.symm).resolve_right hθx0.ne'
      exact hx0 (Submodule.disjoint_def.1 (h𝔞.disjoint_restrictedRootSpace_zero_of_disjoint
        two_ne_zero.isUnit hθ.involutive hd) x (hμ ▸ hx) hx𝔫)
  rw [← hH₀, hQ.eq, hQh] at hχ
  exact pos_of_mul_pos_left hχ hθx0.le

omit [FiniteDimensional ℝ L] in
/-- An element of `𝔫₊` commuting with `H₀` vanishes. -/
private theorem eq_zero_of_mem_positiveRestrictedRootSpace_of_lie_eq_zero {H₀ : 𝔞} {n : L}
    (hspan : ⨆ μ : Dual ℝ 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
    (hn : n ∈ 𝔞.positiveRestrictedRootSpace H₀) (h : ⁅(H₀ : L), n⁆ = 0) : n = 0 := by
  have hker : n ∈ LinearMap.ker (ad ℝ L (H₀ : L)) := h
  rw [Submodule.ker_ad_eq_iSup_restrictedRootSpace hspan] at hker
  rw [Submodule.positiveRestrictedRootSpace_eq_iSup] at hn
  have hd := (Submodule.iSupIndep_restrictedRootSpace (𝔞 := 𝔞)).disjoint_biSup_biSup
    (s := {ν | ν H₀ = 0}) (t := {ν | 0 < ν H₀}) (Set.disjoint_left.2 fun ν h h' ↦ by
      rw [Set.mem_ofPred_eq] at h h'
      exact h'.ne' h)
  simp only [Set.mem_ofPred_eq] at hd
  exact Submodule.disjoint_def.1 hd n hker hn

/-- **`𝔤₀ = 𝔨 + 𝔞 + 𝔫₊` only for regular elements**: if the sum `𝔫₊` of the restricted root spaces
positive at `H₀ ∈ 𝔞` spans the Lie algebra together with `𝔨 + 𝔞`, no restricted root vanishes at
`H₀`. The converse is `isCompl_fixedSubalgebra_sup_positiveRestrictedRootSubalgebra`. -/
theorem apply_ne_zero_of_codisjoint_positiveRestrictedRootSpace
    (hθ : θ.IsReductiveCartanInvolution) (h𝔞 : θ.IsMaximalAbelianInP 𝔞) {H₀ : 𝔞}
    (hc : Codisjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞)
      (𝔞.positiveRestrictedRootSpace H₀)) {μ : Dual ℝ 𝔞} (hμ : μ ∈ 𝔞.restrictedRoots) :
    μ H₀ ≠ 0 := by
  intro h0
  have hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0 := fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy
  obtain ⟨hμ0, hbot⟩ := Submodule.mem_restrictedRoots.1 hμ
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hbot
  have hθx := apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hx
  rw [Submodule.mem_restrictedRootSpace] at hx hθx
  -- write `x = k + a + n`, so that `x - θ x = 2 a + n - θ n`
  obtain ⟨_, hka, n, hn, hsum⟩ := Submodule.mem_sup.1 (hc.eq_top ▸ Submodule.mem_top (x := x))
  obtain ⟨k, hk, a, ha, rfl⟩ := Submodule.mem_sup.1 hka
  have hθk : θ k = k := LieHom.mem_fixedSubalgebra.1 hk
  have hsub : x - θ x = (2 : ℝ) • a + (n - θ n) := by
    rw [← hsum, map_add, map_add, hθk,
      mem_cartanP.1 (h𝔞.le_cartanP ha), two_smul]
    abel
  have hθn : θ n ∈ 𝔞.positiveRestrictedRootSpace (-H₀) := by
    rw [← map_positiveRestrictedRootSpace h𝔞.le_cartanP]
    exact Submodule.mem_map_of_mem hn
  -- `ad H₀` kills `x - θ x` and `a`, hence `n` and `θ n`, so `n = 0`
  have hbr : ⁅(H₀ : L), n⁆ = ⁅(H₀ : L), θ n⁆ := by
    have h1 := congrArg (⁅(H₀ : L), ·⁆) hsub
    simp only [lie_sub, lie_add, lie_smul, hx H₀, hθx H₀, h0, LinearMap.neg_apply, neg_zero,
      zero_smul, sub_zero, hab _ H₀.property a ha, smul_zero, zero_add] at h1
    exact sub_eq_zero.1 h1.symm
  have hbr0 : ⁅(H₀ : L), n⁆ = 0 := Submodule.disjoint_def.1
    (Submodule.disjoint_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace.mono_left
      le_sup_right) _ (Submodule.lie_mem_positiveRestrictedRootSpace_of_mem H₀.property hn)
    (hbr ▸ Submodule.lie_mem_positiveRestrictedRootSpace_of_mem (H₀ := -H₀) H₀.property hθn)
  have hn0 : n = 0 := eq_zero_of_mem_positiveRestrictedRootSpace_of_lie_eq_zero
    (hθ.iSup_restrictedRootSpace_eq_top h𝔞.le_cartanP hab) hn hbr0
  rw [hn0, map_zero, sub_zero, add_zero] at hsub
  -- now `x - θ x = 2 a`, and `ad H` maps it to `μ H • (x + θ x)`
  obtain ⟨H, hH⟩ := not_forall.1 fun h ↦ hμ0 (LinearMap.ext h)
  have hadd : x + θ x = 0 := by
    have h1 := congrArg (⁅(H : L), ·⁆) hsub
    simp only [lie_sub, lie_smul, hx H, hθx H, LinearMap.neg_apply, neg_smul, sub_neg_eq_add,
      hab _ H.property a ha, smul_zero, ← smul_add] at h1
    exact (smul_eq_zero.1 h1).resolve_left hH
  have hxa : x = a := by
    rw [← neg_eq_of_add_eq_zero_right hadd, sub_neg_eq_add, ← two_smul ℝ x] at hsub
    exact smul_right_injective L two_ne_zero hsub
  have h1 := hx H
  rw [hxa, hab _ H.property a ha, ← hxa] at h1
  exact hx0 ((smul_eq_zero.1 h1.symm).resolve_left hH)

/-- **Every `𝔞`-stable complement of `𝔨 + 𝔞` is a sum of positive restricted root spaces.** Let `θ`
be a reductive Cartan involution with fixed subalgebra `𝔨`, let `𝔞` be a maximal abelian subspace of
its `-1`-eigenspace, and let `𝔫` be a Lie subalgebra with `[𝔞, 𝔫] ⊆ 𝔫` and `𝔤₀ = (𝔨 + 𝔞) ⊕ 𝔫`.
Then `𝔫` is the sum of the restricted root spaces of the restricted roots positive at some regular
element of `𝔞`. -/
theorem exists_eq_positiveRestrictedRootSubalgebra (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h𝔫 : ∀ H ∈ 𝔞, ∀ x ∈ 𝔫, ⁅H, x⁆ ∈ 𝔫)
    (hc : IsCompl (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞) 𝔫.toSubmodule) :
    ∃ H₀ : 𝔞, (∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) ∧ 𝔫 = 𝔞.positiveRestrictedRootSubalgebra H₀ := by
  have hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0 := fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy
  obtain ⟨H₀, hle⟩ := hθ.exists_le_positiveRestrictedRootSpace h𝔞 h𝔫 hc.disjoint
  have hd : Disjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞)
      (𝔞.positiveRestrictedRootSpace H₀) :=
    (Submodule.disjoint_positiveRestrictedRootSpace hab).disjoint_sup_left_of_disjoint_sup_right
      (disjoint_fixedSubalgebra_sup_positiveRestrictedRootSpace h𝔞.le_cartanP hab H₀)
  have heq : 𝔫.toSubmodule = 𝔞.positiveRestrictedRootSpace H₀ :=
    eq_of_le_of_inf_le_of_sup_le hle (hd.symm.eq_bot.trans_le bot_le)
      (le_top.trans hc.symm.sup_eq_top.ge)
  refine ⟨H₀, fun μ ↦ hθ.apply_ne_zero_of_codisjoint_positiveRestrictedRootSpace h𝔞
    (heq ▸ hc.codisjoint), ?_⟩
  rw [← LieSubalgebra.toSubmodule_inj, Submodule.toSubmodule_positiveRestrictedRootSubalgebra, heq]

end LieEquiv.IsReductiveCartanInvolution
