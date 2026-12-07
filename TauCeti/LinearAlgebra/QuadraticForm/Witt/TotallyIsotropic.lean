/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Totally isotropic subspaces and the Witt index

A subspace `W` of a quadratic space `(V, Q)` is *totally isotropic*
(`QuadraticMap.IsTotallyIsotropic`) when `Q` vanishes on every vector of `W`. Over a field in
which `2` is invertible, every maximal totally isotropic subspace of a regular finite-dimensional
quadratic space has dimension equal to the Witt index of `Q` (Lam I.4.4). The Witt index,
defined by `TauCeti.RegularFormClass.wittIndex` as the number of hyperbolic planes in the Witt
decomposition `Q ≅ m × ℍ ⊥ Q_a`, is therefore intrinsic to the quadratic space: it is the common
dimension of its maximal totally isotropic subspaces, and the largest dimension of a totally
isotropic subspace.

## Main results

* `QuadraticForm.finrank_eq_wittIndex_of_maximal`: **Lam I.4.4**, a maximal totally isotropic
  subspace of a regular space has dimension the Witt index.
* `QuadraticMap.IsTotallyIsotropic.finrank_le_wittIndex`: every totally isotropic subspace of a
  regular space has dimension at most the Witt index.
* `QuadraticMap.IsTotallyIsotropic.exists_le_finrank_eq_wittIndex`: every totally isotropic
  subspace of a regular space lies in one whose dimension is the Witt index.
* `QuadraticMap.Nondegenerate.exists_isTotallyIsotropic_finrank_eq_iff_le_wittIndex`: a regular
  space has a totally isotropic subspace of dimension `k` exactly when `k` is at most the Witt
  index.
* `QuadraticMap.IsTotallyIsotropic.formClass_eq_nsmul_hyperbolicClass`: a regular space with a
  totally isotropic subspace of half its dimension is a sum of hyperbolic planes.
* `QuadraticForm.maximal_isTotallyIsotropic_iff`: a totally isotropic subspace of a regular space
  is maximal exactly when its dimension is the Witt index.
* `TauCeti.zero_isRepresentedBy_of_hyperbolicPlane_prod` and
  `TauCeti.zero_baseChange_isRepresentedBy_of_hyperbolicPlane_prod`: cancelling a hyperbolic plane
  from a totally isotropic embedding (before and after scalar extension).

## Implementation notes

The comparison goes by induction on the dimension. A nonzero vector `w` of a maximal totally
isotropic subspace `W` has an isotropic partner `f` with `polar Q w f = 1`. The span of `w` and
`f` is a hyperbolic plane, its orthogonal complement `U` has Witt index one less, and `W ∩ U` is a
maximal totally isotropic subspace of `U` of dimension one less.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter I, §4.
-/

public section

open Module

namespace TauCeti

open _root_.QuadraticMap

universe u v

variable {K : Type u} [Field K]

/-! ### Splitting a hyperbolic pair off a totally isotropic subspace

Throughout, `w ∈ W` lies in a totally isotropic subspace `W` and `f` satisfies `polar Q w f = 1`.
Write `U` for the orthogonal complement of the span of `w` and `f`. Then `W` is the direct sum of
the line through `w` and `W ∩ U`, and `W ∩ U` is maximal in `U` when `W` is maximal in `V`. -/

section HyperbolicPair

variable {V : Type v} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
  {W : Submodule K V} {w f : V}

/-- Subtracting `polar Q f v • w` moves `v ∈ W` into `U`. -/
private theorem sub_polar_smul_mem_orthogonal_span_pair (hTI : Q.IsTotallyIsotropic W)
    (hwW : w ∈ W) (hwf : polar Q w f = 1) {v : V} (hv : v ∈ W) :
    v - polar Q f v • w ∈
      LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {w, f}) := by
  simp [LinearMap.BilinForm.orthogonal, polar_sub_right, polar_smul_right, polar_self,
    hTI.apply_eq_zero hwW, hTI.polar_eq_zero hwW hv, polar_comm Q f w, hwf]

/-- The vectors of `W` orthogonal to `w` and `f` form, inside `U`, a subspace of dimension one
less than `W`. -/
private theorem finrank_comap_orthogonal_span_pair_add_one [FiniteDimensional K V]
    (hTI : Q.IsTotallyIsotropic W) (hwW : w ∈ W) (hwf : polar Q w f = 1) :
    finrank K (W.comap
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {w, f})).subtype) + 1 =
      finrank K W := by
  set U := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {w, f})
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hwf
  have hsup : (K ∙ w) ⊔ (U ⊓ W) = W := by
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem w W).mpr hwW) inf_le_right)
      fun v hv ↦ ?_
    rw [← add_sub_cancel (polar Q f v • w) v]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
      ⟨sub_polar_smul_mem_orthogonal_span_pair hTI hwW hwf hv, W.sub_mem hv (W.smul_mem _ hwW)⟩
  have hinf : (K ∙ w) ⊓ (U ⊓ W) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hy, hyU, -⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hc : c = 0 := by
      obtain ⟨-, hfc⟩ : polar Q w (c • w) = 0 ∧ polar Q f (c • w) = 0 := by
        simpa [U, LinearMap.BilinForm.orthogonal] using hyU
      simpa [polar_smul_right, polar_comm Q f w, hwf] using hfc
    rw [hc, zero_smul]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ w) (U ⊓ W)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hw0,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq] at h
  rw [h, add_comm]

/-- If `W` is maximal totally isotropic in `V`, then the vectors of `W` orthogonal to `w` and `f`
form a maximal totally isotropic subspace of `U`. -/
private theorem maximal_comap_orthogonal_span_pair (hW : Maximal Q.IsTotallyIsotropic W)
    (hwW : w ∈ W) (hwf : polar Q w f = 1) :
    Maximal (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {w, f}))).IsTotallyIsotropic
      (W.comap
        (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {w, f})).subtype) := by
  set U := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {w, f})
  have hTI := hW.prop
  refine ⟨hTI.restrict U, fun T hT hle t ht ↦ ?_⟩
  -- Adjoining the line through `w` to a totally isotropic `T ⊆ U` keeps it totally isotropic.
  have hT' : Q.IsTotallyIsotropic ((K ∙ w) ⊔ T.map U.subtype) := by
    refine isTotallyIsotropic_iff.mpr fun v hv ↦ ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨hws, -⟩ : polar Q w s = 0 ∧ polar Q f s = 0 := by
      simpa [U, LinearMap.BilinForm.orthogonal] using s.property
    rw [QuadraticMap.map_add Q, Q.map_smul, hTI.apply_eq_zero hwW,
      (isTotallyIsotropic_restrict_iff.mp hT).apply_eq_zero (Submodule.mem_map_of_mem hs),
      polar_smul_left, Submodule.subtype_apply, hws]
    simp
  have hWle : W ≤ (K ∙ w) ⊔ T.map U.subtype := by
    intro v hv
    rw [← add_sub_cancel (polar Q f v • w) v]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
      ⟨⟨_, sub_polar_smul_mem_orthogonal_span_pair hTI hwW hwf hv⟩, hle ?_, rfl⟩
    exact W.sub_mem hv (W.smul_mem _ hwW)
  exact hW.2 hT' hWle (Submodule.mem_sup_right ⟨t, ht, rfl⟩)

end HyperbolicPair

/-- **Lam I.4.4**, by induction on the dimension `n` of the space. -/
private theorem finrank_eq_wittIndex_of_maximal_aux [Invertible (2 : K)] (n : ℕ) :
    ∀ {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (Q : QuadraticForm K V) (hQ : Q.Nondegenerate), finrank K V = n →
      ∀ {W : Submodule K V}, Maximal Q.IsTotallyIsotropic W →
        finrank K W = RegularFormClass.wittIndex (formClass Q hQ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ Q hQ hn W hW
  by_cases hbot : W = ⊥
  · subst hbot
    rw [finrank_bot, eq_comm, RegularFormClass.wittIndex_eq_zero_iff,
      QuadraticForm.anisotropic_formClass]
    exact maximal_isTotallyIsotropic_bot_iff.mp hW
  -- Split off the hyperbolic plane spanned by a nonzero `w ∈ W` and an isotropic partner `f`;
  -- both the dimension of `W` and the Witt index drop by one on the orthogonal complement `U`.
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hwQ : Q w = 0 := hW.prop.apply_eq_zero hwW
  obtain ⟨f, hfQ, hwf⟩ :=
    exists_isotropic_polar_eq_one_of_radical_eq_bot hQ.radical_eq_bot hw0 hwQ
  set U := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {w, f})
  have hU := hQ.nondegenerate_restrict_orthogonal_span_pair hwQ hfQ hwf
  have hindex := (Q.wittIndex_formClass_restrict_orthogonal_span_pair_add_one hQ hwQ hfQ hwf).symm
  have hdim : finrank K V = finrank K U + 2 :=
    (Q.finrank_orthogonal_span_pair_add_two hwQ hfQ hwf).symm
  rw [← finrank_comap_orthogonal_span_pair_add_one hW.prop hwW hwf, hindex,
    ih (finrank K U) (by omega) (Q.restrict U) hU rfl
      (maximal_comap_orthogonal_span_pair hW hwW hwf)]

end TauCeti

namespace QuadraticForm

open TauCeti

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)] {V : Type v} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- **Lam I.4.4.** Every maximal totally isotropic subspace of a regular finite-dimensional
quadratic space has dimension the Witt index of the form. -/
theorem finrank_eq_wittIndex_of_maximal (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    {W : Submodule K V} (hW : Maximal Q.IsTotallyIsotropic W) :
    finrank K W = RegularFormClass.wittIndex (formClass Q hQ) :=
  finrank_eq_wittIndex_of_maximal_aux _ Q hQ rfl hW

end QuadraticForm

namespace QuadraticMap

open TauCeti

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)] {V : Type v} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V} {W : Submodule K V}

/-- Every totally isotropic subspace of a regular finite-dimensional quadratic space lies in a
totally isotropic subspace whose dimension is the Witt index. -/
theorem IsTotallyIsotropic.exists_le_finrank_eq_wittIndex (hQ : Q.Nondegenerate)
    (hW : Q.IsTotallyIsotropic W) :
    ∃ W' : Submodule K V, W ≤ W' ∧ Q.IsTotallyIsotropic W' ∧
      finrank K W' = RegularFormClass.wittIndex (formClass Q hQ) := by
  obtain ⟨W', hle, hW'⟩ := exists_maximal_ge_of_wellFoundedGT _ W hW
  exact ⟨W', hle, hW'.prop, QuadraticForm.finrank_eq_wittIndex_of_maximal Q hQ hW'⟩

/-- Every totally isotropic subspace of a regular finite-dimensional quadratic space has
dimension at most the Witt index. -/
theorem IsTotallyIsotropic.finrank_le_wittIndex (hQ : Q.Nondegenerate)
    (hW : Q.IsTotallyIsotropic W) :
    finrank K W ≤ RegularFormClass.wittIndex (formClass Q hQ) := by
  obtain ⟨W', hle, -, hW'⟩ := hW.exists_le_finrank_eq_wittIndex hQ
  exact hW' ▸ Submodule.finrank_mono hle

/-- A regular finite-dimensional quadratic space has a totally isotropic subspace of dimension `k`
exactly when `k` is at most the Witt index. -/
theorem Nondegenerate.exists_isTotallyIsotropic_finrank_eq_iff_le_wittIndex
    (hQ : Q.Nondegenerate) (k : ℕ) :
    (∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ finrank K U = k) ↔
      k ≤ RegularFormClass.wittIndex (formClass Q hQ) := by
  refine ⟨fun ⟨U, hU, hUk⟩ ↦ hUk ▸ hU.finrank_le_wittIndex hQ, fun hk ↦ ?_⟩
  obtain ⟨W, -, hW, hWrank⟩ := isTotallyIsotropic_bot.exists_le_finrank_eq_wittIndex hQ
  -- A subspace of dimension `k` of the totally isotropic `W` is totally isotropic.
  obtain ⟨U, hUW, hU⟩ := Submodule.exists_le_rank_eq (M := W) (k := k)
    (by rw [← finrank_eq_rank, hWrank]; exact_mod_cast hk)
  exact ⟨U, hW.mono hUW, finrank_eq_of_rank_eq hU⟩

/-- A regular finite-dimensional quadratic space containing a totally isotropic subspace of half
its dimension is hyperbolic: its class is `finrank K W` hyperbolic planes. -/
theorem IsTotallyIsotropic.formClass_eq_nsmul_hyperbolicClass (hQ : Q.Nondegenerate)
    (hW : Q.IsTotallyIsotropic W) (h : 2 * finrank K W = finrank K V) :
    formClass Q hQ = finrank K W • hyperbolicClass K := by
  have hle := hW.finrank_le_wittIndex hQ
  have hrank := RegularFormClass.rank_eq_two_mul_wittIndex_add (formClass Q hQ)
  rw [rank_formClass] at hrank
  have hm : RegularFormClass.wittIndex (formClass Q hQ) = finrank K W := by omega
  have ha : RegularFormClass.anisotropicPart (formClass Q hQ) = 0 :=
    RegularFormClass.rank_eq_zero_iff.mp (by omega)
  rw [RegularFormClass.wittDecomposition (formClass Q hQ), hm, ha, add_zero]

end QuadraticMap

namespace QuadraticForm

open TauCeti

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)] {V : Type v} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A totally isotropic subspace of a regular finite-dimensional quadratic space is maximal
exactly when its dimension is the Witt index: the maximal totally isotropic subspaces are those
of largest dimension. -/
theorem maximal_isTotallyIsotropic_iff (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    {W : Submodule K V} :
    Maximal Q.IsTotallyIsotropic W ↔
      Q.IsTotallyIsotropic W ∧ finrank K W = RegularFormClass.wittIndex (formClass Q hQ) := by
  refine ⟨fun hW ↦ ⟨hW.prop, finrank_eq_wittIndex_of_maximal Q hQ hW⟩,
    fun ⟨hW, hfin⟩ ↦ ⟨hW, fun U hU hle ↦ ?_⟩⟩
  rw [Submodule.eq_of_le_of_finrank_le hle (hfin ▸ hU.finrank_le_wittIndex hQ)]

end QuadraticForm

namespace TauCeti

open _root_.QuadraticMap Module

universe u

section HyperbolicCancellation

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- If the pointwise product of two linear functionals vanishes on a submodule `W`, then at least
one of them vanishes identically on `W`. -/
private theorem le_ker_or_le_ker_of_mul_eq_zero {R U : Type*} [CommRing R] [NoZeroDivisors R]
    [AddCommGroup U] [Module R U] {W : Submodule R U} {φ ψ : U →ₗ[R] R}
    (h : ∀ x ∈ W, φ x * ψ x = 0) :
    W ≤ LinearMap.ker φ ∨ W ≤ LinearMap.ker ψ := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨u, huW, huφ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
  obtain ⟨v, hvW, hvψ⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
  rw [LinearMap.mem_ker] at huφ hvψ
  have huψ : ψ u = 0 := (mul_eq_zero.mp (h u huW)).resolve_left huφ
  have hvφ : φ v = 0 := (mul_eq_zero.mp (h v hvW)).resolve_right hvψ
  have huv : φ (u + v) * ψ (u + v) = 0 := h (u + v) (W.add_mem huW hvW)
  rw [map_add, map_add, hvφ, add_zero, huψ, zero_add] at huv
  exact mul_ne_zero huφ hvψ huv

/-- For an injective linear map `f : U →ₗ[K] (Fin 2 → K) × M` that is totally isotropic for
`H ⊥ Q`, there is a linear functional `φ : U →ₗ[K] K` whose kernel meets `ker f₂` trivially and
on whose kernel `Q ∘ f₂` vanishes. -/
private theorem exists_ker_disjoint_of_isotropic_hyperbolicPlane_prod
    {U M : Type*} [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M]
    {Q : QuadraticForm K M} (f : U →ₗ[K] (Fin 2 → K) × M) (hf : Function.Injective f)
    (hfQ : ∀ u, ((hyperbolicPlane K).prod Q) (f u) = 0) :
    ∃ φ : U →ₗ[K] K,
      LinearMap.ker φ ⊓ LinearMap.ker ((LinearMap.snd K (Fin 2 → K) M).comp f) = ⊥ ∧
        ∀ u ∈ LinearMap.ker φ, Q (((LinearMap.snd K (Fin 2 → K) M).comp f) u) = 0 := by
  set f₁ : U →ₗ[K] K × K :=
    (hyperbolicPlaneProdEquiv K).toLinearMap.comp ((LinearMap.fst K (Fin 2 → K) M).comp f)
  set f₂ : U →ₗ[K] M := (LinearMap.snd K (Fin 2 → K) M).comp f
  set phiPos : U →ₗ[K] K := (LinearMap.fst K K K).comp f₁
  set phiNeg : U →ₗ[K] K := (LinearMap.snd K K K).comp f₁
  have hQ_eq (x : U) : phiPos x * phiNeg x + Q (f₂ x) = 0 := by
    have h0 := hfQ x
    rw [QuadraticMap.prod_apply, ← hyperbolicPlaneProdEquiv_fst_mul_snd] at h0
    simpa only [phiPos, phiNeg, f₁, f₂, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearEquiv.coe_toLinearMap] using h0
  have hcommon : LinearMap.ker phiPos ⊓ LinearMap.ker phiNeg ⊓ LinearMap.ker f₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hxPos, hxNeg⟩, hx2⟩
    have hfst : (f x).1 = 0 := by
      apply (hyperbolicPlaneProdEquiv K).injective
      refine Prod.ext ?_ ?_
      · simpa only [phiPos, f₁, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearEquiv.coe_toLinearMap, Prod.fst_zero, map_zero] using
          LinearMap.mem_ker.mp hxPos
      · simpa only [phiNeg, f₁, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearEquiv.coe_toLinearMap, Prod.snd_zero, map_zero] using
          LinearMap.mem_ker.mp hxNeg
    have hsnd : (f x).2 = 0 := by
      simpa only [f₂, LinearMap.comp_apply, LinearMap.snd_apply] using
        LinearMap.mem_ker.mp hx2
    rw [Submodule.mem_bot]
    exact hf ((Prod.ext hfst hsnd).trans (map_zero f).symm)
  have hmul : ∀ x ∈ LinearMap.ker f₂, phiPos x * phiNeg x = 0 := by
    intro x hx
    have h0 := hQ_eq x
    rwa [LinearMap.mem_ker.mp hx, Q.map_zero, add_zero] at h0
  rcases le_ker_or_le_ker_of_mul_eq_zero hmul with hle | hle
  · refine ⟨phiNeg, ?_, fun u hu ↦ ?_⟩
    · rw [eq_bot_iff]
      intro x ⟨hxNeg, hx2⟩
      exact hcommon.le ⟨⟨hle hx2, hxNeg⟩, hx2⟩
    · have h0 := hQ_eq u
      rwa [LinearMap.mem_ker.mp hu, mul_zero, zero_add] at h0
  · refine ⟨phiPos, ?_, fun u hu ↦ ?_⟩
    · rw [eq_bot_iff]
      intro x ⟨hxPos, hx2⟩
      exact hcommon.le ⟨⟨hxPos, hle hx2⟩, hx2⟩
    · have h0 := hQ_eq u
      rwa [LinearMap.mem_ker.mp hu, zero_mul, zero_add] at h0

omit [Invertible (2 : K)] in
/-- A codimension-at-most-one kernel `ker φ` on which `f₂` is injective and `Q ∘ f₂` vanishes
embeds any zero form of dimension at most `dim U - 1` into `Q`. -/
private theorem zero_isRepresentedBy_of_ker_disjoint
    {U' U M : Type*} [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup M] [Module K M]
    {Q : QuadraticForm K M} (f₂ : U →ₗ[K] M) (φ : U →ₗ[K] K)
    (hdisj : LinearMap.ker φ ⊓ LinearMap.ker f₂ = ⊥)
    (hvanish : ∀ u ∈ LinearMap.ker φ, Q (f₂ u) = 0)
    (hk : finrank K U' + 1 ≤ finrank K U) :
    (0 : QuadraticForm K U').IsRepresentedBy Q := by
  have hker_dim : finrank K U' ≤ finrank K (LinearMap.ker φ) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : finrank K (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    omega
  have hker_Q : (0 : QuadraticForm K (LinearMap.ker φ)).IsRepresentedBy Q :=
    (isRepresentedBy_iff _ _).mpr
      ⟨f₂.domRestrict (LinearMap.ker φ),
        LinearMap.injective_domRestrict_iff.mpr (disjoint_iff_inf_le.mpr hdisj.le),
        fun x ↦ by
          rw [LinearMap.domRestrict_apply, zero_apply]
          exact hvanish x.val x.property⟩
  exact (zero_isRepresentedBy_zero_of_finrank_le hker_dim).trans hker_Q

/-- Cancelling a hyperbolic plane from an embedding of a zero form into `H ⊥ Q` reduces the
dimension of the represented zero space by at least one. No nondegeneracy or finiteness hypothesis
is needed on `Q`. -/
theorem zero_isRepresentedBy_of_hyperbolicPlane_prod
    {U' U M : Type*} [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup M] [Module K M]
    {Q : QuadraticForm K M}
    (h : (0 : QuadraticForm K U).IsRepresentedBy ((hyperbolicPlane K).prod Q))
    (hk : finrank K U' + 1 ≤ finrank K U) :
    (0 : QuadraticForm K U').IsRepresentedBy Q := by
  obtain ⟨f, hf, hfQ⟩ := (isRepresentedBy_iff _ _).mp h
  obtain ⟨φ, hdisj, hvanish⟩ :=
    exists_ker_disjoint_of_isotropic_hyperbolicPlane_prod f hf (by simpa using hfQ)
  exact zero_isRepresentedBy_of_ker_disjoint
    ((LinearMap.snd K (Fin 2 → K) M).comp f) φ hdisj hvanish hk

/-- After scalar extension to a field `A`, cancelling a hyperbolic plane from an embedding of a
zero form into `H ⊥ Q` reduces the dimension of the represented zero space by at least one. Neither
nondegeneracy nor finiteness is needed on `Q`. -/
theorem zero_baseChange_isRepresentedBy_of_hyperbolicPlane_prod
    {A : Type*} [Field A] [Algebra K A]
    {U' U M : Type*} [AddCommGroup U'] [Module K U'] [FiniteDimensional K U']
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup M] [Module K M]
    {Q : QuadraticForm K M}
    (h : ((0 : QuadraticForm K U).baseChange A).IsRepresentedBy
      (QuadraticForm.baseChange A ((hyperbolicPlane K).prod Q)))
    (hk : finrank K U' + 1 ≤ finrank K U) :
    ((0 : QuadraticForm K U').baseChange A).IsRepresentedBy (Q.baseChange A) := by
  let _ : Invertible (2 : A) :=
    (Invertible.map (algebraMap K A) 2).copy 2 (map_ofNat _ _).symm
  have hH : (QuadraticForm.baseChange A ((hyperbolicPlane K).prod Q)).Equivalent
      ((hyperbolicPlane A).prod (Q.baseChange A)) :=
    Equivalent.trans ⟨QuadraticForm.baseChangeProd (A := A) (hyperbolicPlane K) Q⟩
      (baseChange_hyperbolicPlane_equivalent.prod (.refl _))
  have h' : ((0 : QuadraticForm K U).baseChange A).IsRepresentedBy
      ((hyperbolicPlane A).prod (Q.baseChange A)) :=
    h.trans hH.isRepresentedBy
  simp only [QuadraticForm.baseChange_zero] at h' ⊢
  exact zero_isRepresentedBy_of_hyperbolicPlane_prod h'
    (by simpa [Module.finrank_baseChange] using hk)

end HyperbolicCancellation

end TauCeti
