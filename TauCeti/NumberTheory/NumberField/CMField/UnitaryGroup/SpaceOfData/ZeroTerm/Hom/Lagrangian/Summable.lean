/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.SplitWeil
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.WittOrbit
import TauCeti.NumberTheory.NumberField.CMField.HermitianCount
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.FrameAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.NormalForm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Complete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.NumberTheory.NumberField.Global.Adeles.DyadicCount
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Uniform summability of the zero terms along Lagrangians

Let `E` be a CM field with Weil data `W`, containing a primitive fourth and a primitive seventh root
of unity, let `V` be a framed hermitian space over `E` with a complete splitting `P` into `p`
hyperbolic planes, and let `T` be a framed hermitian space of rank `m`. For a form `θ` on
`𝒮(Hom(V, T))` invariant under the rational vectors of `Hom(V, T)`, the zero term `ev_L` along a
Lagrangian `L` of `V` (`Matrix.IsLagrangian.zeroTerm`) is the value at `0` in the Schrödinger model
of a complete splitting whose Lagrangian is `L`, and `A_x = 2 ^ (-f m ∑ x i) ω(a_x, 1)`, for
`x ∈ ℕ ^ p`, is the normalised torus of `P` (`Matrix.CompleteSplitting.normalizedTorus`), `f` being
the number of infinite places of `E`.

If `m > 2 p`, there is a summable function `c ≥ 0` on the Lagrangians of `V` with
`‖ev_L ∘ A_x‖ ≤ c(L)` for every Lagrangian `L` and every `x ∈ ℕ ^ p`. At `x = 0` this is the
absolute convergence of the sum over the Lagrangians in the Siegel–Weil formula.

The proof runs as follows.

* Every Lagrangian is `γ L`, for a rational isometry `γ`, by Witt's theorem
  (`Matrix.CompleteSplitting.exists_lagrangian_smul_eq`). The parabolic normal form at `g = 1`
  (`TauCeti.IsotropicSplitting.exists_isCompact_parabolic_normal_form`) replaces `γ` by a rational
  `δ` with `L = δ L_P` and `δ⁻¹ = a_{-t} n(-b) κ`, where `t ∈ ℕ ^ p`, `b` is a rational matrix and
  `κ` lies in a compact set `K` independent of `L`. The exponents are bounded below because the
  columns of the rational frame `δ k` are nonzero.
* By the scaling of the zero term under the parabolic subgroup
  (`TauCeti.IsotropicSplitting.norm_zeroTerm_homSource_pairWeilRep_mul_of_isEmpty`) and the
  uniform torus bound for complete splittings
  (`TauCeti.IsotropicSplitting.exists_norm_zeroTerm_homSource_pairWeilRep_dyadic_le`), the
  operator norm of `ev_L ∘ A_x` is at most `R · 2 ^ (-f m ∑ t i)`, uniformly in `x`.
* The Lagrangians with given exponents `t` inject into the pairs of a rational hermitian matrix
  `b + bᴴ`, which lies in the dilate of a compact set by `2 ^ (t i + t j)`, and a rational point
  of the compact set `K⁻¹ K`. So there are `O(2 ^ (2 f p ∑ t i))` of them
  (`TauCeti.NumberField.IsCMField.exists_encard_setOf_isHermitian_twoInf_zpow_mul_mem_le`), and
  the sum over `t` is a geometric series of ratio `2 ^ (f (2 p - m)) < 1`.

## Main results

* `Matrix.CompleteSplitting.exists_summable_norm_zeroTerm_comp_normalizedTorus_le`: for `m > 2 p`
  there is a summable `c ≥ 0` on the Lagrangians with `‖ev_L ∘ A_x‖ ≤ c(L)` for all `L` and `x`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/WeilRange.lean`, declarations
`New.SiegelWeil.exists_summable_zeroTerm_bound`, `New.SiegelWeil.tsum_div_two_pow_lt_top` and
`New.SiegelWeil.exists_mul_k_apply_ne_zero`. There the Lagrangians are bundled with their hermitian
space and the adele ring is a single ring; here the Lagrangians are the subspaces satisfying
`Matrix.IsLagrangian`, the adelic matrices are written by their archimedean and finite components,
and the bound on the exponents is read off the rational frame `δ k` directly.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87, n° 52.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace
  TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing NNReal ENNReal Pointwise

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j)

/-- `a_{-t} n(-ν) (n(ν) a_t g) = g`. -/
private theorem adelicLevi_neg_mul_adelicUnipotent_neg_mul (t : p → ℤ)
    (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    D.adelicLevi (dyadicDiagonal E (-t), 1) * D.adelicUnipotent hj 0 (-ν) *
      (D.adelicUnipotent hj 0 ν * D.adelicLevi (dyadicDiagonal E t, 1) * g) = g := by
  have h₁ : D.adelicLevi (dyadicDiagonal E (-t), 1) =
      (D.adelicLevi (dyadicDiagonal E t, 1))⁻¹ := by
    rw [dyadicDiagonal_neg, ← map_inv]
    simp only [Prod.inv_mk, inv_one]
  have h₂ : D.adelicUnipotent hj 0 (-ν) = (D.adelicUnipotent hj 0 ν)⁻¹ := by
    rw [adelicUnipotent_inv, neg_zero]
  rw [h₁, h₂]
  group

/-- `a_d n(ν)` acts on the frame vectors `k v` through `δ_d`. -/
private theorem adelicLevi_mul_adelicUnipotent_smul_kVec (d : p → ℤ)
    (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (v : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    (D.adelicLevi (dyadicDiagonal E d, 1) * D.adelicUnipotent hj 0 ν) • D.kVec v =
      D.kVec (Prod.adelicMulVec (((dyadicDiagonal E d).1 : Matrix p p (InfiniteAdeleRing E)),
        ((dyadicDiagonal E d).2 : Matrix p p 𝔸ᶠ[E])) v) := by
  rw [mul_smul, adelicUnipotent_smul_kVec, adelicLevi_smul_kVec]

/-- In the normal form `κ = a_e n(ν)⁻¹ δ⁻¹`, the rational frame `δ k` is read off from `κ`. -/
private theorem map_mul_k_eq_of_eq (δ : unitaryGroupOf V.gram) (e : p → ℤ)
    (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (κ : adelicUnitaryGroup E s)
    (hκ : κ = D.adelicLevi (dyadicDiagonal E e, 1) * (D.adelicUnipotent hj 0 ν)⁻¹ *
      V.rationalEmbedding δ⁻¹) :
    (((δ : GL n E) : Matrix n n E) * D.k).map (algebraMap E (InfiniteAdeleRing E)) =
        (V.frame.1 : Matrix n n _) * (((κ⁻¹ : adelicUnitaryGroup E s) :
          GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) * D.infiniteSplitting.k *
          ((dyadicDiagonal E e).1 : Matrix p p _) ∧
      (((δ : GL n E) : Matrix n n E) * D.k).map (algebraMap E 𝔸ᶠ[E]) =
        (V.frame.2 : Matrix n n _) * (((κ⁻¹ : adelicUnitaryGroup E s) :
          GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) * D.finiteSplitting.k := by
  have hre : V.rationalEmbedding δ = κ⁻¹ *
      (D.adelicLevi (dyadicDiagonal E e, 1) * (D.adelicUnipotent hj 0 ν)⁻¹) := by
    rw [hκ, map_inv]
    group
  obtain ⟨hk₁, hk₂⟩ := D.mul_k_of_smul_kVec (g := D.adelicLevi (dyadicDiagonal E e, 1) *
    (D.adelicUnipotent hj 0 ν)⁻¹) (a := dyadicDiagonal E e) fun v ↦ by
      rw [mul_smul, adelicUnipotent_inv, adelicUnipotent_smul_kVec, adelicLevi_smul_kVec]
  simp only [adelicUnitaryGroup.coe_infinitePart, adelicUnitaryGroup.coe_finitePart,
    MulEquiv.subgroupCongr_apply, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul,
    Units.val_mul, dyadicDiagonal_snd, Units.val_one, Matrix.mul_one] at hk₁ hk₂
  have h₁ := congrArg (fun g : adelicUnitaryGroup E s ↦ (V.frame.1 : Matrix n n _) *
    (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
      D.infiniteSplitting.k)) hre
  have h₂ := congrArg (fun g : adelicUnitaryGroup E s ↦ (V.frame.2 : Matrix n n _) *
    (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) *
      D.finiteSplitting.k)) hre
  simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul, Matrix.mul_assoc, hk₁,
    hk₂, FramedHermitianSpace.coe_rationalEmbedding] at h₁ h₂
  constructor
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h₁, infiniteSplitting_k]
    simp [← Matrix.mul_assoc, Matrix.map_mul]
  · rw [Matrix.mul_assoc, ← h₂, finiteSplitting_k]
    simp [← Matrix.mul_assoc, Matrix.map_mul]

/-- **Lower bound for the torus exponents of rational frames.** For a compact `K ⊆ G(s)` there is
`d : p → ℤ` with `d ≤ e` whenever `a_e n(ν)⁻¹ δ⁻¹ ∈ K` for a rational isometry `δ`. -/
private theorem exists_le_of_mem {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K) :
    ∃ d : p → ℤ, ∀ (δ : unitaryGroupOf V.gram) (e : p → ℤ)
      (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
      D.adelicLevi (dyadicDiagonal E e, 1) * (D.adelicUnipotent hj 0 ν)⁻¹ *
        V.rationalEmbedding δ⁻¹ ∈ K → d ≤ e := by
  let f (i : n) (l : p) (κ : adelicUnitaryGroup E s) : 𝔸[E] :=
    (((V.frame.1 : Matrix n n (InfiniteAdeleRing E)) * (((κ⁻¹ : adelicUnitaryGroup E s) :
        GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
          D.infiniteSplitting.k : Matrix n p (InfiniteAdeleRing E)) i l,
      ((V.frame.2 : Matrix n n 𝔸ᶠ[E]) * (((κ⁻¹ : adelicUnitaryGroup E s) :
        GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) *
          D.finiteSplitting.k : Matrix n p 𝔸ᶠ[E]) i l)
  have hf (i : n) (l : p) : Continuous (f i l) := by
    fun_prop
  choose d hd using fun l : p ↦ GlobalNumberFields.exists_forall_lt_eq_zero_of_twoInf_zpow_mul_mem
    (isCompact_iUnion fun i ↦ hK.image (hf i l))
  refine ⟨d, fun δ e ν hκ l ↦ not_lt.1 fun hlt ↦ ?_⟩
  -- Some entry of the column `l` of the rational frame `δ k` is nonzero.
  obtain ⟨i, hi⟩ : ∃ i, (((δ : GL n E) : Matrix n n E) * D.k) i l ≠ 0 := by
    by_contra! h
    have hcol : (((δ : GL n E) : Matrix n n E) * D.k) *ᵥ Pi.single l 1 = 0 :=
      funext fun i ↦ by simp [h]
    have h1 := congrArg (fun v ↦ D.kCoord *ᵥ (((δ : GL n E)⁻¹ : GL n E) : Matrix n n E) *ᵥ v) hcol
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, kCoord_mul_k,
      mulVec_zero] at h1
    simpa using congrFun h1 l
  obtain ⟨h₁, h₂⟩ := D.map_mul_k_eq_of_eq hj δ e ν _ rfl
  refine hi (hd l (e l) hlt _ (Set.mem_iUnion.2 ⟨i, _, hκ, ?_⟩))
  refine Prod.ext ?_ ?_
  · have h := congrFun₂ h₁ i l
    simp only [Matrix.map_apply, coe_dyadicDiagonal_fst, mul_diagonal] at h
    rw [GlobalNumberFields.coe_twoInf_zpow]
    change _ = algebraMap E (InfiniteAdeleRing E) (2 ^ (-e l)) *
      algebraMap E (InfiniteAdeleRing E) ((((δ : GL n E) : Matrix n n E) * D.k) i l)
    rw [h, mul_left_comm, ← map_mul, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, map_one,
      mul_one]
  · have h := congrFun₂ h₂ i l
    simp only [Matrix.map_apply] at h
    rw [GlobalNumberFields.coe_twoInf_zpow]
    change _ = 1 * algebraMap E 𝔸ᶠ[E] ((((δ : GL n E) : Matrix n n E) * D.k) i l)
    rw [h, one_mul]

end TauCeti.IsotropicSplitting

namespace TauCeti

/-- `√‖det δ_{-t}‖ ^ m = 2 ^ (-f m ∑ i, t i)` for `t ∈ ℕ ^ p`, with `f` the number of infinite
places of `E`. -/
private theorem sqrt_ideleNorm_det_dyadicDiagonal_neg_pow_card {E : Type} [Field E]
    [NumberField E] [IsTotallyComplex E] {p : Type*} [Fintype p] [DecidableEq p] (t : p → ℕ)
    (m : ℕ) :
    √((GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
      (GeneralLinearGroup.det (dyadicDiagonal E (-fun i ↦ (t i : ℤ))).1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det (dyadicDiagonal E (-fun i ↦ (t i : ℤ))).2)) : NNReal) : ℝ) ^ m =
      ((2 : ℝ) ^ (Fintype.card (InfinitePlace E) * m * ∑ i, t i))⁻¹ := by
  rw [ofInfiniteIdele_det_mul_ofFiniteIdele_det_dyadicDiagonal,
    GlobalNumberFields.coe_ideleNorm_twoInf_zpow,
    IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace]
  have hS : ∑ i, (-fun i ↦ (t i : ℤ)) i = -((∑ i, t i : ℕ) : ℤ) := by
    simp [Finset.sum_neg_distrib]
  have hsq : ((2 : ℝ) ^ (2 * Fintype.card (InfinitePlace E))) ^ (-((∑ i, t i : ℕ) : ℤ)) =
      (((2 : ℝ) ^ (Fintype.card (InfinitePlace E) * ∑ i, t i))⁻¹) ^ 2 := by
    rw [_root_.zpow_neg, zpow_natCast, ← pow_mul, inv_pow, ← pow_mul]
    ring_nf
  rw [hS, hsq, Real.sqrt_sq (by positivity), inv_pow, ← pow_mul]
  ring_nf

end TauCeti

namespace Matrix.CompleteSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include hθ in
/-- **The bound along one Lagrangian.** For a compact `K ⊆ G(s)` there is `R` such that, whenever
`n(ν) a_t δ⁻¹ ∈ K` for a rational isometry `δ`, `t ∈ ℕ ^ p` and an adelic `ν`, the zero term along
the Lagrangian of `δ • P` satisfies `|ev_L (A_x f)| ≤ R 2 ^ (-f m ∑ t i) ‖f‖` for all `x` and
`f`. -/
private theorem exists_norm_zeroTerm_normalizedTorus_le {j : Eˣ} (hj : star (j : E) = -j)
    {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ (δ : unitaryGroupOf V.gram) (t : p → ℕ)
      (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]),
      (P.copy rfl gram_standard).adelicUnipotent hj 0 ν *
          (P.copy rfl gram_standard).adelicLevi (dyadicDiagonal E fun i ↦ (t i : ℤ), 1) *
        V.rationalEmbedding δ⁻¹ ∈ K →
      ∀ {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L), (δ • P).lagrangian = L →
      ∀ (x : p → ℕ) (f : W.spaceOfData (pairSigns s' s)),
        ‖hL.zeroTerm T W θ (P.normalizedTorus W s' h₄ h₇ x f)‖ ≤
          R * ((2 : ℝ) ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, t i))⁻¹ *
            ‖f‖ := by
  set D := P.copy rfl gram_standard
  let μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((standard E Empty).hom T).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := ⟨Measure.addHaarMeasure_self⟩
  have h_eval : (evalCLM 0 : W.spaceOfData (pairSigns s' (1 : Empty → ℤˣ)) →L[ℂ] ℂ) ≠ 0 :=
    (isThetaFunctional_evalCLM_zero ν₀).ne_zero
  set a := normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)
  obtain ⟨R, hR⟩ := D.exists_norm_zeroTerm_homSource_pairWeilRep_dyadic_le T W hθ h₄ h₇ D μ h_eval
    a 1 D.infiniteSplitting.kCoord D.infiniteSplitting.kCoord_mul_k hK
  refine ⟨‖(evalCLM 0 : W.spaceOfData (pairSigns s' (1 : Empty → ℤˣ)) →L[ℂ] ℂ)‖ * R, ?_⟩
  intro δ t ν hk L hL hδL x f
  set k := D.adelicUnipotent hj 0 ν * D.adelicLevi (dyadicDiagonal E fun i ↦ (t i : ℤ), 1) *
    V.rationalEmbedding δ⁻¹
  have hδ := (D.adelicLevi_neg_mul_adelicUnipotent_neg_mul hj (fun i ↦ (t i : ℤ)) ν
    (V.rationalEmbedding δ⁻¹)).symm
  have h1 := (δ • P).mixedValue_zero_smul_pairWeilRep T W h₄ h₇ hθ δ⁻¹ a 1 μ
    (W.pairWeilRep s s' a 1 h₄ h₇ (P.dyadicLevi fun i ↦ (x i : ℤ), 1) f)
  rw [inv_smul_smul] at h1
  rw [hL.zeroTerm_eq_mixedValue_zero T W hθ (δ • P) hδL μ, normalizedTorus_apply, map_smul,
    splitWeilRep_def, ← h1]
  have hmul : W.pairWeilRep s s' a 1 h₄ h₇ (V.rationalEmbedding δ⁻¹, 1)
      (W.pairWeilRep s s' a 1 h₄ h₇ (P.dyadicLevi fun i ↦ (x i : ℤ), 1) f) =
      W.pairWeilRep s s' a 1 h₄ h₇
        (D.adelicLevi (dyadicDiagonal E (-fun i ↦ (t i : ℤ)), 1) *
          D.adelicUnipotent hj 0 (-ν) *
          (k * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1)), 1) f := by
    simp only [dyadicLevi_def, leviElement_apply]
    rw [← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, hδ, mul_assoc _ k]
  rw [hmul, mixedValue_def, ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_zero,
    norm_smul]
  have h2 := D.norm_zeroTerm_homSource_pairWeilRep_mul_of_isEmpty T W μ hθ h₄ h₇ h_eval a 1
    (D.adelicLevi_mul_adelicUnipotent_smul_kVec hj (-fun i ↦ (t i : ℤ)) (-ν))
    (k * D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1)) f
  have h3 := hR k hk x x rfl f
  calc _ ≤ ‖((2 : ℂ) ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, x i))⁻¹‖ *
        (‖(evalCLM 0 : W.spaceOfData (pairSigns s' (1 : Empty → ℤˣ)) →L[ℂ] ℂ)‖ *
          ((2 ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, t i))⁻¹ *
            (R * ‖f‖ * ((2 ^ Fintype.card (InfinitePlace E)) ^ ∑ i, x i) ^
              Fintype.card n'))) := by
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [h2, sqrt_ideleNorm_det_dyadicDiagonal_neg_pow_card]
        gcongr
    _ = _ := by
        rw [norm_inv, norm_pow, RCLike.norm_ofNat, ← pow_mul, ← pow_mul]
        field_simp
        ring_nf

end Matrix.CompleteSplitting

namespace TauCeti

/-- **Summing over the torus exponents.** If at most `C 2 ^ (f ∑ i, ∑ l, (x i + x l)) F` indices
`a` have exponents `t a = x`, for every `x ∈ ℕ ^ p`, and `2 |p| < m`, then
`a ↦ A 2 ^ (-f m ∑ i, t a i)` is summable. -/
private theorem summable_mul_inv_two_pow_of_encard_le {ι p : Type*} [Fintype p] (t : ι → p → ℕ)
    {f m C F : ℕ} (hf : f ≠ 0) (hm : 2 * Fintype.card p < m)
    (h : ∀ x : p → ℕ, (t ⁻¹' {x}).encard ≤
      ((C * 2 ^ (f * ∑ i, ∑ l, ((x i : ℤ) + x l).toNat) : ℕ) : ℕ∞) * F) (A : ℝ≥0) :
    Summable fun a ↦ A * ((2 : ℝ≥0) ^ (f * m * ∑ i, t a i))⁻¹ := by
  rw [← ENNReal.tsum_coe_ne_top_iff_summable]
  set r : ℝ≥0 := ((2 : ℝ≥0) ^ (f * (m - 2 * Fintype.card p)))⁻¹ with hr_def
  have hr : r < 1 := by
    refine inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two ?_)
    exact Nat.mul_ne_zero hf (by omega)
  have key (x : p → ℕ) : A * ((2 : ℝ≥0) ^ (f * m * ∑ i, x i))⁻¹ *
      ((C * 2 ^ (f * ∑ i, ∑ l, ((x i : ℤ) + x l).toNat) : ℕ) * F) =
      A * C * F * ∏ i, r ^ x i := by
    have hsum : ∑ i, ∑ l, ((x i : ℤ) + x l).toNat = 2 * Fintype.card p * ∑ i, x i := by
      simp only [← Nat.cast_add, Int.toNat_natCast, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
      ring
    have hm' : f * m * ∑ i, x i = f * (2 * Fintype.card p) * ∑ i, x i +
        f * (m - 2 * Fintype.card p) * ∑ i, x i := by
      rw [← add_mul, ← mul_add, Nat.add_sub_cancel' hm.le]
    rw [Finset.prod_pow_eq_pow_sum, hsum, hm', pow_add, mul_inv, hr_def, inv_pow, ← pow_mul]
    push_cast
    rw [show f * (2 * Fintype.card p) * ∑ i, x i = f * (2 * Fintype.card p * ∑ i, x i) by ring]
    field_simp
  have hle : ∑' a, ((A * ((2 : ℝ≥0) ^ (f * m * ∑ i, t a i))⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      ((A * C * F : ℝ≥0) : ℝ≥0∞) * ∏ _i : p, ∑' k : ℕ, (r : ℝ≥0∞) ^ k := calc
    _ ≤ ∑' x : p → ℕ, ((A * ((2 : ℝ≥0) ^ (f * m * ∑ i, x i))⁻¹ : ℝ≥0) : ℝ≥0∞) *
          ((C * 2 ^ (f * ∑ i, ∑ l, ((x i : ℤ) + x l).toNat) : ℕ) * F : ℝ≥0∞) :=
        ENNReal.tsum_le_tsum_mul_of_map_encard_le t (fun _ ↦ le_rfl) fun x ↦ by
          simpa using ENat.toENNReal_le.2 (h x)
    _ = ∑' x : p → ℕ, ((A * C * F : ℝ≥0) : ℝ≥0∞) * ∏ i, (r : ℝ≥0∞) ^ x i := by
        refine tsum_congr fun x ↦ ?_
        exact_mod_cast congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (key x)
    _ = ((A * C * F : ℝ≥0) : ℝ≥0∞) * ∏ _i : p, ∑' k : ℕ, (r : ℝ≥0∞) ^ k := by
        rw [ENNReal.tsum_mul_left, ENNReal.prod_tsum]
  refine ne_top_of_le_ne_top ?_ hle
  simp only [ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ?_)
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by exact_mod_cast hr)).ne'

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {p : Type*} [Fintype p]
  [DecidableEq p]

/-- **The hermitian part of a rational shift in dyadic coordinates.** Let `δ_t` be the dyadic
diagonal, `ν` an adelic matrix, `q` a rational matrix and `u = δ_t ν δ_tᴴ + q`, with finite
component `ν + q`. Then `δ_{-t} (u + uᴴ) δ_{-t}ᴴ - (ν + νᴴ)` is the matrix of the entries
`2_∞ ^ (-(t i + t l)) (q + qᴴ) i l`. -/
private theorem of_dyadicDiagonal_mul_mul_sub_eq (t : p → ℤ)
    (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (q : Matrix p p E) :
    Matrix.of (fun i l ↦
      ((((dyadicDiagonal E (-t)).1 : Matrix p p (InfiniteAdeleRing E)) *
          ((((dyadicDiagonal E t).1 : Matrix p p _) * ν.1 * ((dyadicDiagonal E t).1 : Matrix p p _)ᴴ
            + q.map (algebraMap E _)) +
          (((dyadicDiagonal E t).1 : Matrix p p _) * ν.1 * ((dyadicDiagonal E t).1 : Matrix p p _)ᴴ
            + q.map (algebraMap E _))ᴴ) *
          ((dyadicDiagonal E (-t)).1 : Matrix p p (InfiniteAdeleRing E))ᴴ - (ν.1 + ν.1ᴴ) :
            Matrix p p (InfiniteAdeleRing E)) i l,
        ((ν.2 + q.map (algebraMap E _)) + (ν.2 + q.map (algebraMap E _))ᴴ - (ν.2 + ν.2ᴴ) :
          Matrix p p 𝔸ᶠ[E]) i l)) =
      Matrix.of fun i l ↦ ((GlobalNumberFields.twoInf E ^ (-(t i + t l)) : 𝔸[E]ˣ) : 𝔸[E]) *
        algebraMap E 𝔸[E] ((q + qᴴ) i l) := by
  set a := ((dyadicDiagonal E (-t)).1 : Matrix p p (InfiniteAdeleRing E))
  set b := ((dyadicDiagonal E t).1 : Matrix p p (InfiniteAdeleRing E))
  have hab : a * b = 1 := by
    simp only [a, b, dyadicDiagonal_neg, Prod.fst_inv]
    exact Units.inv_mul _
  have hab' : bᴴ * aᴴ = 1 := by rw [← conjTranspose_mul, hab, conjTranspose_one]
  have e (M : Matrix p p (InfiniteAdeleRing E)) : a * (b * M * bᴴ) * aᴴ = M := by
    rw [show a * (b * M * bᴴ) * aᴴ = (a * b) * M * (bᴴ * aᴴ) by
      simp only [Matrix.mul_assoc], hab, hab', Matrix.one_mul, Matrix.mul_one]
  have hb : (b * ν.1 * bᴴ)ᴴ = b * ν.1ᴴ * bᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have key : a * ((b * ν.1 * bᴴ + q.map (algebraMap E _)) +
      (b * ν.1 * bᴴ + q.map (algebraMap E _))ᴴ) * aᴴ - (ν.1 + ν.1ᴴ) =
      a * (q.map (algebraMap E _) + (q.map (algebraMap E _))ᴴ) * aᴴ := by
    rw [conjTranspose_add, hb]
    simp only [Matrix.mul_add, Matrix.add_mul, e]
    abel
  have hmap {A : Type} [Ring A] [StarRing A] [Algebra E A] [StarModule E A] :
      q.map (algebraMap E A) + (q.map (algebraMap E A))ᴴ = (q + qᴴ).map (algebraMap E A) := by
    rw [Matrix.map_add _ (map_add (algebraMap E A)),
      ← conjTranspose_map _ fun a ↦ algebraMap_star_comm a]
  refine Matrix.ext fun i l ↦ Prod.ext ?_ ?_
  · simp only [Matrix.of_apply]
    rw [key, hmap, GlobalNumberFields.coe_twoInf_zpow]
    change _ = algebraMap E (InfiniteAdeleRing E) (2 ^ (-(t i + t l))) *
      algebraMap E (InfiniteAdeleRing E) ((q + qᴴ) i l)
    simp only [a, coe_dyadicDiagonal_fst, diagonal_conjTranspose, diagonal_mul, mul_diagonal,
      Pi.star_apply, map_apply, Pi.neg_apply,
      ← algebraMap_star_comm, star_zpow₀, star_ofNat, ← map_mul]
    congr 1
    rw [neg_add, zpow_add₀ two_ne_zero]
    ring
  · simp only [Matrix.of_apply]
    rw [show ν.2 + q.map (algebraMap E _) + (ν.2 + q.map (algebraMap E _))ᴴ - (ν.2 + ν.2ᴴ) =
      q.map (algebraMap E 𝔸ᶠ[E]) + (q.map (algebraMap E _))ᴴ by rw [conjTranspose_add]; abel,
      hmap, GlobalNumberFields.coe_twoInf_zpow]
    change _ = 1 * algebraMap E 𝔸ᶠ[E] ((q + qᴴ) i l)
    rw [one_mul, map_apply]

end TauCeti

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j)

/-- **Counting the Lagrangians with given exponents.** Let `δ a` be injective rational isometries
with `n(q a) a_{t a} (δ a)⁻¹ ∈ K` for rational matrices `q a`, `t a ∈ ℕ ^ p` and a compact `K`,
and let the matrices of the entries `2_∞ ^ (-(t a i + t a l)) (q a + (q a)ᴴ) i l` lie in a compact
`B`. Then for some `C` and `F` at most `C 2 ^ (f ∑ i, ∑ l, (x i + x l)) F` indices have
exponents `x`: the index `a` is determined by `q a + (q a)ᴴ` and a rational point of `K⁻¹ K`. -/
private theorem exists_encard_preimage_le {ι : Type*} {K : Set (adelicUnitaryGroup E s)}
    (hK : IsCompact K) {B : Set (Matrix p p 𝔸[E])} (hB : IsCompact B)
    (δ : ι → unitaryGroupOf V.gram) (hδ : Function.Injective δ) (t : ι → p → ℕ)
    (q : ι → Matrix p p E)
    (hqK : ∀ a, D.adelicUnipotent hj 0 ((q a).map (algebraMap E _), (q a).map (algebraMap E _)) *
      D.adelicLevi (dyadicDiagonal E fun i ↦ (t a i : ℤ), 1) * V.rationalEmbedding (δ a)⁻¹ ∈ K)
    (hqB : ∀ a, (Matrix.of fun i l ↦
      ((GlobalNumberFields.twoInf E ^ (-((t a i : ℤ) + t a l)) : 𝔸[E]ˣ) : 𝔸[E]) *
        algebraMap E 𝔸[E] ((q a + (q a)ᴴ) i l)) ∈ B) :
    ∃ C F : ℕ, ∀ x : p → ℕ, (t ⁻¹' {x}).encard ≤
      ((C * 2 ^ (Fintype.card (InfinitePlace E) *
        ∑ i, ∑ l, ((x i : ℤ) + x l).toNat) : ℕ) : ℕ∞) * F := by
  obtain ⟨C, hC⟩ := NumberField.IsCMField.exists_encard_setOf_isHermitian_twoInf_zpow_mul_mem_le hB
  -- The rational points of `K⁻¹ K` form a finite set.
  have hF : (V.rationalEmbedding ⁻¹' (K⁻¹ * K)).Finite := by
    refine ((V.rationalPoints.finite_preimage_coe_of_isCompact (hK.inv.mul hK)).preimage
      (f := fun δ ↦ (⟨V.rationalEmbedding δ, V.rationalEmbedding_mem_rationalPoints δ⟩ :
        V.rationalPoints)) ?_)
    exact fun a _ b _ hab ↦ V.rationalEmbedding_injective (congrArg Subtype.val hab)
  obtain ⟨F, hFn⟩ := hF.exists_encard_eq_coe
  refine ⟨C, F, fun x ↦ ?_⟩
  -- `InK H ρ`: some rational `b` with `b + bᴴ = H` has `n(b) a_x ρ⁻¹ ∈ K`.
  let InK (H : Matrix p p E) (ρ : unitaryGroupOf V.gram) : Prop :=
    ∃ b : Matrix p p E, b + bᴴ = H ∧
      D.adelicUnipotent hj 0 (b.map (algebraMap E _), b.map (algebraMap E _)) *
        D.adelicLevi (dyadicDiagonal E fun i ↦ (x i : ℤ), 1) * V.rationalEmbedding ρ⁻¹ ∈ K
  have hmapH {A : Type} [Ring A] [StarRing A] [Algebra E A] [StarModule E A]
      (b : Matrix p p E) :
      b.map (algebraMap E A) + (b.map (algebraMap E A))ᴴ = (b + bᴴ).map (algebraMap E A) := by
    rw [Matrix.map_add _ (map_add (algebraMap E A)),
      ← conjTranspose_map _ fun a ↦ algebraMap_star_comm a]
  refine (Set.encard_le_encard_of_injOn
    (f := fun a ↦ (q a + (q a)ᴴ, Classical.epsilon (InK (q a + (q a)ᴴ)) * (δ a)⁻¹))
    (t := {T : Matrix p p E | T.IsHermitian ∧ (Matrix.of fun i l ↦
      ((GlobalNumberFields.twoInf E ^ (-((x i : ℤ) + x l)) : 𝔸[E]ˣ) : 𝔸[E]) *
        algebraMap E 𝔸[E] (T i l)) ∈ B} ×ˢ (V.rationalEmbedding ⁻¹' (K⁻¹ * K))) ?_ ?_).trans ?_
  · intro a ha
    obtain rfl : t a = x := ha
    obtain ⟨b', hb', hmem'⟩ :=
      Classical.epsilon_spec (p := InK (q a + (q a)ᴴ)) ⟨δ a, q a, rfl, hqK a⟩
    refine ⟨⟨isHermitian_add_transpose_self _, hqB a⟩, ?_⟩
    have hn : D.adelicUnipotent hj 0 (b'.map (algebraMap E _), b'.map (algebraMap E _)) =
        D.adelicUnipotent hj 0 ((q a).map (algebraMap E _), (q a).map (algebraMap E _)) :=
      (adelicUnipotent_eq_adelicUnipotent_iff D hj).2
        ⟨rfl, by dsimp only; rw [hmapH, hmapH, hb'], by dsimp only; rw [hmapH, hmapH, hb']⟩
    rw [hn] at hmem'
    refine ⟨_, Set.inv_mem_inv.2 hmem', _, hqK a, ?_⟩
    simp only [map_mul, map_inv]
    group
  · intro a _ b _ hab
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
    dsimp only at h₁ h₂
    rw [h₁, _root_.mul_right_inj, _root_.inv_inj] at h₂
    exact hδ h₂
  · rw [Set.encard_prod, hFn]
    gcongr
    exact hC _

/-- **Moving the normal form to the unipotent radical.** With `t = -d + e`,
`n(b) a_t g = n(δ_t ν δ_tᴴ + b) a_{-d} (a_e n(ν)⁻¹ g)`. -/
private theorem adelicUnipotent_mul_adelicLevi_mul_eq {t d e : p → ℤ} (ht : t = -d + e)
    (ν b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    D.adelicUnipotent hj 0 b * D.adelicLevi (dyadicDiagonal E t, 1) * g =
      D.adelicUnipotent hj 0 (((dyadicDiagonal E t).1 : Matrix p p (InfiniteAdeleRing E)) *
          ν.1 * ((dyadicDiagonal E t).1 : Matrix p p (InfiniteAdeleRing E))ᴴ + b.1, ν.2 + b.2) *
        D.adelicLevi (dyadicDiagonal E (-d), 1) *
          (D.adelicLevi (dyadicDiagonal E e, 1) * (D.adelicUnipotent hj 0 ν)⁻¹ * g) := by
  have hconj := D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi hj (dyadicDiagonal E t, 1) 0 ν
  simp only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, Matrix.zero_mul, Prod.mk_zero_zero,
    dyadicDiagonal_snd, Units.val_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at hconj
  have hsum : D.adelicUnipotent hj 0 b * D.adelicUnipotent hj 0
      (((dyadicDiagonal E t).1 : Matrix p p (InfiniteAdeleRing E)) * ν.1 *
        ((dyadicDiagonal E t).1 : Matrix p p (InfiniteAdeleRing E))ᴴ, ν.2) =
      D.adelicUnipotent hj 0 (((dyadicDiagonal E t).1 : Matrix p p (InfiniteAdeleRing E)) *
          ν.1 * ((dyadicDiagonal E t).1 : Matrix p p (InfiniteAdeleRing E))ᴴ + b.1, ν.2 + b.2) := by
    rw [adelicUnipotent_mul_adelicUnipotent, adelicUnipotentCocycle_zero_left, add_zero, add_zero,
      Prod.mk_add_mk, add_comm b.1, add_comm b.2]
  have hlevi : D.adelicLevi (dyadicDiagonal E (-d), 1) =
      D.adelicLevi (dyadicDiagonal E t, 1) * (D.adelicLevi (dyadicDiagonal E e, 1))⁻¹ := by
    rw [ht, dyadicDiagonal_add, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, inv_one,
      mul_one, mul_inv_cancel_right]
  rw [← hsum, ← hconj, hlevi]
  group

end TauCeti.IsotropicSplitting

namespace Matrix.CompleteSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇ in
/-- **Normal form of the Lagrangians.** There are compact sets `K ⊆ G(s)` and `B` of adelic
matrices such that every Lagrangian `L` is the Lagrangian of `δ • P` for a rational isometry `δ`
with `n(q) a_t δ⁻¹ ∈ K` for some `t ∈ ℕ ^ p` and rational `q`, and the matrix of the entries
`2_∞ ^ (-(t i + t l)) (q + qᴴ) i l` lies in `B`. -/
private theorem exists_isCompact_lagrangian_data {j : Eˣ} (hj : star (j : E) = -j) :
    ∃ K : Set (adelicUnitaryGroup E s), IsCompact K ∧ ∃ B : Set (Matrix p p 𝔸[E]), IsCompact B ∧
      ∀ L : {L : Submodule E (n → E) // V.gram.IsLagrangian L},
        ∃ (δ : unitaryGroupOf V.gram) (t : p → ℕ) (q : Matrix p p E),
          (δ • P).lagrangian = L.val ∧
          (P.copy rfl gram_standard).adelicUnipotent hj 0
              (q.map (algebraMap E _), q.map (algebraMap E _)) *
            (P.copy rfl gram_standard).adelicLevi (dyadicDiagonal E fun i ↦ (t i : ℤ), 1) *
              V.rationalEmbedding δ⁻¹ ∈ K ∧
          (Matrix.of fun i l ↦
            ((GlobalNumberFields.twoInf E ^ (-((t i : ℤ) + t l)) : 𝔸[E]ˣ) : 𝔸[E]) *
              algebraMap E 𝔸[E] ((q + qᴴ) i l)) ∈ B := by
  set D := P.copy rfl gram_standard
  obtain ⟨Ω, hΩ, normal⟩ := D.exists_isCompact_parabolic_normal_form h₄ h₇ hj
  obtain ⟨N, hN, hN_cover⟩ := GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem E p p
  obtain ⟨d, hd⟩ := D.exists_le_of_mem hj (hΩ.image continuous_snd)
  -- `K` is `n(N) a_{-d} Ω`.
  refine ⟨(fun r : (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ×
        ((Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) × adelicUnitaryGroup E s) ↦
      D.adelicUnipotent hj 0 r.1 * D.adelicLevi (dyadicDiagonal E (-d), 1) * r.2.2) '' (N ×ˢ Ω),
    (hN.prod hΩ).image (by fun_prop), ?_⟩
  -- `B` is the set of `a (u + uᴴ) aᴴ - (ν + νᴴ)`, with `a` diagonal with entries at most `1`.
  let A : Set (Matrix p p (InfiniteAdeleRing E)) :=
    (Set.univ.pi fun w : InfinitePlace E ↦ Metric.closedBall (0 : w.Completion) 1).matrix
  have hA : IsCompact A := (isCompact_univ_pi_closedBall E 1).matrix
  let Ψ (r : Matrix p p (InfiniteAdeleRing E) × (Matrix p p (InfiniteAdeleRing E) ×
      Matrix p p 𝔸ᶠ[E]) × ((Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ×
        adelicUnitaryGroup E s)) : Matrix p p 𝔸[E] :=
    Matrix.of fun i l ↦
      ((r.1 * (r.2.1.1 + r.2.1.1ᴴ) * r.1ᴴ - (r.2.2.1.1 + r.2.2.1.1ᴴ) :
          Matrix p p (InfiniteAdeleRing E)) i l,
        (r.2.1.2 + r.2.1.2ᴴ - (r.2.2.1.2 + r.2.2.1.2ᴴ) : Matrix p p 𝔸ᶠ[E]) i l)
  have hΨ : Continuous Ψ := by fun_prop
  refine ⟨Ψ '' (A ×ˢ (N ×ˢ Ω)), (hA.prod (hN.prod hΩ)).image hΨ, fun L ↦ ?_⟩
  -- `L` is `γ • P` for a rational isometry `γ`; put `γ` in normal form at `1`.
  obtain ⟨γ, hγ⟩ :=
    exists_lagrangian_smul_eq (TauCeti.NumberField.IsCMField.exists_star_ne_self E) P L.property
  obtain ⟨δ, e, y, ν, hΩmem, hy⟩ := normal 1 γ
  rw [mul_one] at hΩmem
  have hde : d ≤ e := hd δ e ν ⟨_, hΩmem, rfl⟩
  set t : p → ℕ := fun i ↦ (e i - d i).toNat with ht_def
  have ht : (fun i ↦ (t i : ℤ)) = -d + e :=
    funext fun i ↦ by simpa [ht_def, neg_add_eq_sub] using sub_nonneg.2 (hde i)
  obtain ⟨q, hq⟩ := hN_cover
    (((dyadicDiagonal E fun i ↦ (t i : ℤ)).1 : Matrix p p (InfiniteAdeleRing E)) * ν.1 *
      ((dyadicDiagonal E fun i ↦ (t i : ℤ)).1 : Matrix p p (InfiniteAdeleRing E))ᴴ, ν.2)
  refine ⟨δ, t, q, ?_, ⟨(_, ν, _), ⟨hq, hΩmem⟩, (D.adelicUnipotent_mul_adelicLevi_mul_eq hj ht ν
    (q.map (algebraMap E _), q.map (algebraMap E _)) (V.rationalEmbedding δ⁻¹)).symm⟩, ?_⟩
  · -- `δ⁻¹ γ` lies in the parabolic subgroup, the stabiliser of the Lagrangian of `P`.
    have hs : (δ⁻¹ * γ) • P.lagrangian = P.lagrangian := by
      have h := (D.stabilizer_range_mulVecLin_k).symm ▸ (D.mem_parabolic_iff.2 ⟨y, hy⟩)
      rw [MulAction.mem_stabilizer_iff] at h
      simpa only [D, IsotropicSplitting.copy_k, ← lagrangian_def] using h
    rw [← hγ, lagrangian_smul, lagrangian_smul]
    conv_lhs => rw [← hs]
    rw [smul_smul, mul_inv_cancel_left]
  · refine ⟨((dyadicDiagonal E (-fun i ↦ (t i : ℤ))).1, _, ν, _),
      ⟨fun i l w _ ↦ ?_, hq, hΩmem⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      refine (norm_coe_dyadicDiagonal_fst_apply_le _ i l w).trans ?_
      exact zpow_le_one_of_nonpos₀ (one_le_two (α := ℝ)) (by simp)
    · exact of_dyadicDiagonal_mul_mul_sub_eq (fun i ↦ (t i : ℤ)) ν q

include hθ in
/-- **Uniform summability of the zero terms.** Let `P` be a complete splitting of `V` into `p`
hyperbolic planes and let `T` have rank greater than `2 |p|`. For a form `θ` invariant under the
rational vectors of `Hom(V, T)` there is a summable function `c` on the Lagrangians of `V` such
that, for every Lagrangian `L` and every `x ∈ ℕ ^ p`, the operator norm of the zero term along `L`
composed with the normalised torus `A_x` is at most `c L`. -/
theorem exists_summable_norm_zeroTerm_comp_normalizedTorus_le
    (hm : 2 * Fintype.card p < Fintype.card n') :
    ∃ c : {L : Submodule E (n → E) // V.gram.IsLagrangian L} → ℝ≥0, Summable c ∧
      ∀ (L : {L : Submodule E (n → E) // V.gram.IsLagrangian L}) (x : p → ℕ),
        ‖L.property.zeroTerm T W θ ∘L P.normalizedTorus W s' h₄ h₇ x‖ ≤ c L := by
  obtain ⟨j, hj⟩ := exists_unit_star_eq_neg (TauCeti.NumberField.IsCMField.exists_star_ne_self E)
  obtain ⟨K, hK, B, hB, data⟩ := P.exists_isCompact_lagrangian_data h₄ h₇ hj
  choose δ t q hlag hqK hqB using data
  have hδ : Function.Injective δ := fun L M h ↦ Subtype.ext ((hlag L).symm.trans (h ▸ hlag M))
  obtain ⟨C, F, hCF⟩ := (P.copy rfl gram_standard).exists_encard_preimage_le hj hK hB δ hδ t q
    hqK hqB
  obtain ⟨R, hR⟩ := P.exists_norm_zeroTerm_normalizedTorus_le T W hθ h₄ h₇ hj hK
  refine ⟨fun L ↦ R.toNNReal *
      ((2 : ℝ≥0) ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, t L i))⁻¹,
    summable_mul_inv_two_pow_of_encard_le t Fintype.card_ne_zero hm hCF _, fun L x ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (hR (δ L) (t L) _ (hqK L) L.property (hlag L) x f).trans ?_
  push_cast
  gcongr
  exact Real.le_coe_toNNReal R

end Matrix.CompleteSplitting

