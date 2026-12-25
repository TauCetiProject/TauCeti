/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Besov
public import TauCeti.Analysis.Pseudodifferential.BesovSpace
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Postcomp
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Pseudodifferential.TemperedDistribution.Continuity

/-!
# Seminorm control of pseudodifferential operators on Besov spaces

A scalar symbol `a` of order `m` with compact spatial support quantizes to a bounded operator
`Op(a) : B^s_{p,q} → B^{s-m}_{p,q}` for every real `s` and all `1 ≤ p, q ≤ ∞`
(`TauCeti.Symbol.quantizeBesov`). This file proves that its norm is controlled by the symbol
estimates of `a`: for a compact set `K` of positions there is a continuous seminorm `ρ` on the
symbols of order `m` such that

`‖Op(a) u‖_{B^{s-m}_{p,q}} ≤ ρ(a) ‖u‖_{B^s_{p,q}}`

for all symbols `a` vanishing at positions outside `K`. In terms of the best constants `p_{L,α,β}`
of the symbol estimates, `ρ(a)` is at most a constant times finitely many of the `p_{L,α,β}(a)`.
Consequently a continuous family of symbols supported over one compact set quantizes to a family of
operators that is continuous in the operator norm. For `p = q = ∞` these are the estimates of
`Op(a) : 𝒞^s → 𝒞^{s-m}` on the Hölder–Zygmund scale. The same follows on the little Besov spaces,
which for `p = ∞` are the little Hölder–Zygmund spaces. For matrix-valued symbols the estimate is
proved for the elements of `B^s_{p,q}` that lie in some Sobolev space `H^t`; no bounded operator
`B^s_{p,q} → B^{s-m}_{p,q}` is constructed for them here.

The bound is obtained from the mapping property of the individual operators, by the closed graph
and Banach–Steinhaus theorems on the Fréchet space of symbols
(`TauCeti.Symbol.continuous_of_comp_eq_quantizeTempered_smulLeft`).

## Main results

* `TauCeti.Symbol.exists_norm_quantizeBesov_le_seminorm`: the norm of
  `Op(a) : B^s_{p,q} → B^{s-m}_{p,q}` is at most a continuous seminorm of `a`, for the symbols `a`
  vanishing outside a fixed compact set.
* `TauCeti.Symbol.exists_norm_quantizeBesov_le_sum_seminorm`: the same with finitely many of the
  seminorms `p_{L,α,β}`.
* `TauCeti.Symbol.continuous_quantizeBesov`: `Op(a t)` is continuous in the operator norm.
* `TauCeti.Symbol.exists_norm_quantizeLittleBesov_le_seminorm`,
  `TauCeti.Symbol.continuous_quantizeLittleBesov`: the same on the little Besov spaces.
* `TauCeti.Symbol.quantizeLittleBesov_add`, `TauCeti.Symbol.quantizeLittleBesov_smul`: `Op(a)` on
  the little Besov spaces is linear in the symbol.
* `TauCeti.Symbol.exists_norm_le_seminorm_of_toDistr_eq_quantizeSobolev`: the estimate for
  matrix-valued symbols, on the elements of `B^s_{p,q}` that lie in some `H^t`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §3,
  (3.32)–(3.34).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

open TopologicalSpace (Compacts)
open scoped SchwartzMap ENNReal BesselPotentialSpace

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {φ : ContDiffBump (0 : CoordinateSpace n)} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-! ### Besov spaces -/

section Besov

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable (φ p q F) in
/-- **The norm of `Op(a)` on Besov spaces is controlled by the symbol seminorms.** For a compact set
`K` and `s' = s - m` there is a continuous seminorm `ρ` on the symbols of order `m` such that every
symbol `a` vanishing at positions outside `K` satisfies `‖Op(a)‖_{B^s_{p,q} → B^{s'}_{p,q}} ≤ ρ(a)`.
For `p = q = ∞` this is the estimate on the Hölder–Zygmund scale. -/
theorem exists_norm_quantizeBesov_le_seminorm (K : Compacts (CoordinateSpace n)) {s s' : ℝ}
    (hs : s' = s - m) :
    ∃ ρ : Seminorm ℂ (Symbol n ℂ ℂ m), Continuous ρ ∧
      ∀ (a : Symbol n ℂ ℂ m) (ha : a.IsUniform),
        (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ‖quantizeBesov F φ p q a ha hs‖ ≤ ρ a := by
  obtain ⟨ψ, hψ, hψc, h⟩ := exists_smulLeft_eq_self (V := ℂ) (W := ℂ) K.isCompact
  have hu (a : Symbol n ℂ ℂ m) := (hasCompactSpatialSupport_smulLeft hψ hψc a).isUniform
  -- The operators `Op(ψ a)`, which depend continuously on `a` in the operator norm.
  let B : Symbol n ℂ ℂ m →ₗ[ℂ] BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s' p q :=
    { toFun a := quantizeBesov F φ p q (smulLeft hψ a) (hu a) hs
      map_add' a b := by
        rw [← quantizeBesov_add (hu a) (hu b)]
        exact quantizeBesov_congr _ _ (by rw [smulLeft_add]) hs
      map_smul' c a := by
        rw [RingHom.id_apply, ← quantizeBesov_smul (hu a)]
        exact quantizeBesov_congr _ _ (by rw [smulLeft_smul]) hs }
  have hB : Continuous B := continuous_of_comp_eq_quantizeTempered_smulLeft hψ hψc
    BesovSpace.toDistr (BesovSpace.toDistrCLM F φ s' p q) BesovSpace.toDistrCLM_injective B
    fun a u ↦ (BesovSpace.toDistrCLM_apply _).trans (toDistr_quantizeBesov _ (hu a) hs u)
  refine ⟨(normSeminorm ℂ _).comp B, continuous_norm.comp hB, fun a ha haK ↦ ?_⟩
  exact (congrArg norm (quantizeBesov_congr ha (hu a) (by rw [h a haK]) hs)).le

variable (φ p q F) in
/-- **The norm of `Op(a)` on Besov spaces is controlled by finitely many symbol seminorms.** For a
compact set `K` and `s' = s - m` there are finitely many triples `(L, α, β)` and a constant `C` with
`‖Op(a)‖_{B^s_{p,q} → B^{s'}_{p,q}} ≤ C ∑ p_{L,α,β}(a)` for every symbol `a` of order `m` vanishing
at positions outside `K`. -/
theorem exists_norm_quantizeBesov_le_sum_seminorm (K : Compacts (CoordinateSpace n)) {s s' : ℝ}
    (hs : s' = s - m) :
    ∃ (I : Finset (Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n ℂ ℂ m) (ha : a.IsUniform),
        (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) →
          ‖quantizeBesov F φ p q a ha hs‖ ≤ C * ∑ i ∈ I, Symbol.seminorm i.1 i.2.1 i.2.2 a := by
  obtain ⟨ρ, hρ, hle⟩ := exists_norm_quantizeBesov_le_seminorm φ p q F (m := m) K hs
  obtain ⟨I, C, -, hC⟩ := Seminorm.bound_of_continuous withSeminorms ρ hρ
  refine ⟨I, C, C.coe_nonneg, fun a ha haK ↦ (hle a ha haK).trans ((hC a).trans ?_)⟩
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  gcongr
  refine (Seminorm.finset_sup_le_sum (seminormFamily n ℂ ℂ m) I a).trans_eq ?_
  rw [sum_apply]
  exact Finset.sum_congr rfl fun ⟨L, α, β⟩ _ ↦ by rw [seminormFamily_apply]

/-- **Continuity in the symbol on Besov spaces.** If `t ↦ a t` is a continuous family of symbols of
order `m`, all vanishing at positions outside a fixed compact set `K`, then `t ↦ Op(a t)` is
continuous into the bounded operators `B^s_{p,q} → B^{s'}_{p,q}`, `s' = s - m`, with the operator
norm. -/
theorem continuous_quantizeBesov {X : Type*} [TopologicalSpace X] {a : X → Symbol n ℂ ℂ m}
    (hcont : Continuous a) {K : Compacts (CoordinateSpace n)}
    (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).coefficient (x, ξ) = 0) {s s' : ℝ} (hs : s' = s - m) :
    Continuous fun t ↦ quantizeBesov F φ p q (a t)
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK t⟩).isUniform hs := by
  obtain ⟨ρ, hρ, hle⟩ := exists_norm_quantizeBesov_le_seminorm φ p q F (m := m) K hs
  refine continuous_of_norm_sub_le_seminorm hcont hρ fun t t₀ ↦ ?_
  rw [← quantizeBesov_sub]
  exact hle _ _ fun x hx ξ ↦ by simp [haK t x hx ξ, haK t₀ x hx ξ]

end Besov

/-! ### Little Besov spaces -/

section LittleBesov

variable {a : Symbol n ℂ ℂ m}

/-- The operator `Op(a) : b^s_{p,∞} → b^{s-m}_{p,∞}` between the little Besov spaces is the
restriction of `Op(a) : B^s_{p,∞} → B^{s-m}_{p,∞}`. -/
theorem coe_quantizeLittleBesov (ha : a.HasCompactSpatialSupport) (s : ℝ)
    (u : BesovSpace.littleBesov ℂ φ s p) :
    (a.quantizeLittleBesov ha φ s p u : BesovSpace ℂ φ (s - m) p ∞) =
      quantizeBesov ℂ φ p ∞ a ha.isUniform rfl u := by
  refine congr($(BesovSpace.littleBesov_continuousLinearMap_ext
    (T := (BesovSpace.littleBesov ℂ φ (s - m) p).subtypeL ∘L a.quantizeLittleBesov ha φ s p)
    (T' := quantizeBesov ℂ φ p ∞ a ha.isUniform rfl ∘L
      (BesovSpace.littleBesov ℂ φ s p).subtypeL) fun f ↦ BesovSpace.ext ?_) u)
  simp [toDistr_quantizeBesov]

/-- The operator `Op(a) : b^s_{p,∞} → b^{s-m}_{p,∞}` only depends on the coefficient of `a`. -/
theorem quantizeLittleBesov_congr {b : Symbol n ℂ ℂ m} (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) (h : a.coefficient = b.coefficient) (s : ℝ) :
    a.quantizeLittleBesov ha φ s p = b.quantizeLittleBesov hb φ s p :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    simp [coe_quantizeLittleBesov, quantizeBesov_congr ha.isUniform hb.isUniform h]

/-- The operator `Op(a) : b^s_{p,∞} → b^{s-m}_{p,∞}` is additive in the symbol. -/
theorem quantizeLittleBesov_add {b : Symbol n ℂ ℂ m} (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    (a + b).quantizeLittleBesov (ha.add hb) φ s p =
      a.quantizeLittleBesov ha φ s p + b.quantizeLittleBesov hb φ s p :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    simp [coe_quantizeLittleBesov, quantizeBesov_add ha.isUniform hb.isUniform]

/-- The operator `Op(a) : b^s_{p,∞} → b^{s-m}_{p,∞}` is homogeneous in the symbol. -/
theorem quantizeLittleBesov_smul (ha : a.HasCompactSpatialSupport) (c : ℂ) (s : ℝ) :
    (c • a).quantizeLittleBesov (ha.smul c) φ s p = c • a.quantizeLittleBesov ha φ s p :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    simp [coe_quantizeLittleBesov, quantizeBesov_smul ha.isUniform]

/-- The operator `Op(a) : b^s_{p,∞} → b^{s-m}_{p,∞}` takes differences of symbols to differences of
operators. -/
theorem quantizeLittleBesov_sub {b : Symbol n ℂ ℂ m} (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    (a - b).quantizeLittleBesov (ha.sub hb) φ s p =
      a.quantizeLittleBesov ha φ s p - b.quantizeLittleBesov hb φ s p :=
  ContinuousLinearMap.ext fun u ↦ Subtype.ext <| by
    simp [coe_quantizeLittleBesov, quantizeBesov_sub ha.isUniform hb.isUniform]

/-- The norm of `Op(a)` between little Besov spaces is at most its norm between Besov spaces. -/
theorem norm_quantizeLittleBesov_le (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    ‖a.quantizeLittleBesov ha φ s p‖ ≤
      ‖quantizeBesov ℂ φ p ∞ a ha.isUniform (s := s) (s' := s - m) rfl‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
    rw [← Submodule.norm_coe, coe_quantizeLittleBesov]
    exact ContinuousLinearMap.le_opNorm _ _

variable (φ p) in
/-- **The norm of `Op(a)` on little Besov spaces is controlled by the symbol seminorms.** For a
compact set `K` and a real `s` there is a continuous seminorm `ρ` on the symbols of order `m` such
that every symbol `a` vanishing at positions outside `K` satisfies
`‖Op(a)‖_{b^s_{p,∞} → b^{s-m}_{p,∞}} ≤ ρ(a)`. -/
theorem exists_norm_quantizeLittleBesov_le_seminorm (K : Compacts (CoordinateSpace n)) (s : ℝ) :
    ∃ ρ : Seminorm ℂ (Symbol n ℂ ℂ m), Continuous ρ ∧
      ∀ (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ‖a.quantizeLittleBesov ha φ s p‖ ≤ ρ a := by
  obtain ⟨ρ, hρ, hle⟩ := exists_norm_quantizeBesov_le_seminorm φ p ∞ ℂ (m := m) K (s := s) rfl
  exact ⟨ρ, hρ, fun a ha haK ↦ (norm_quantizeLittleBesov_le ha s).trans (hle a _ haK)⟩

/-- **Continuity in the symbol on little Besov spaces.** If `t ↦ a t` is a continuous family of
symbols of order `m`, all vanishing at positions outside a fixed compact set `K`, then `t ↦ Op(a t)`
is continuous into the bounded operators `b^s_{p,∞} → b^{s-m}_{p,∞}` with the operator norm. -/
theorem continuous_quantizeLittleBesov {X : Type*} [TopologicalSpace X] {a : X → Symbol n ℂ ℂ m}
    (hcont : Continuous a) {K : Compacts (CoordinateSpace n)}
    (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).coefficient (x, ξ) = 0) (s : ℝ) :
    Continuous fun t ↦ (a t).quantizeLittleBesov
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK t⟩) φ s p := by
  obtain ⟨ρ, hρ, hle⟩ := exists_norm_quantizeLittleBesov_le_seminorm φ p (m := m) K s
  refine continuous_of_norm_sub_le_seminorm
    (E := BesovSpace.littleBesov ℂ φ s p →L[ℂ] BesovSpace.littleBesov ℂ φ (s - m) p)
    hcont hρ fun t t₀ ↦ ?_
  rw [← quantizeLittleBesov_sub]
  exact hle _ _ fun x hx ξ ↦ by simp [haK t x hx ξ, haK t₀ x hx ξ]

end LittleBesov

/-! ### Matrix-valued symbols -/

section Matrix

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W]

/-- The norm of `Op(a) u` in `B^{s'}_{p,q}` is bounded by the norms of the scalar operators given
by the entries of `a` in bases `b` of `V` and `c` of `W`. -/
private theorem norm_le_sum_of_toDistr_eq_quantizeSobolev {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W) {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {s s' t : ℝ} (hs : s' = s - m)
    {u : H^{t}(CoordinateSpace n, V)} {v : BesovSpace V φ s p q} {w : BesovSpace W φ s' p q}
    (hv : v.toDistr = u.toDistr) (hw : w.toDistr = (a.quantizeSobolev ha t u).toDistr) :
    ‖w‖ ≤ ∑ k, ∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (c k)‖ *
      (‖quantizeBesov ℂ φ p q (a.map (entryMap (c.coord k).toContinuousLinearMap (b j)))
        (ha.map _).isUniform hs‖ * (‖(b.coord j).toContinuousLinearMap‖ * ‖v‖)) := by
  -- The components of `Op(a) u` are sums of scalar operators applied to the components of `u`.
  have hcomp (k) : BesovSpace.postcomp φ s' p q (c.coord k).toContinuousLinearMap w =
      ∑ j, quantizeBesov ℂ φ p q (a.map (entryMap (c.coord k).toContinuousLinearMap (b j)))
        (ha.map _).isUniform hs
        (BesovSpace.postcomp φ s p q (b.coord j).toContinuousLinearMap v) := by
    refine BesovSpace.ext ?_
    rw [BesovSpace.toDistr_postcomp, hw, postcomp_toDistr_quantizeSobolev ha b,
      ← BesovSpace.toDistrCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [BesovSpace.toDistrCLM_apply, toDistr_quantizeBesov, BesovSpace.toDistr_postcomp, hv]
  rw [← BesovSpace.sum_postcomp_toSpanSingleton_coord c w]
  refine norm_sum_le_of_le _ fun k _ ↦ (BesovSpace.norm_postcomp_apply_le _ _).trans ?_
  rw [hcomp, ← Finset.mul_sum]
  gcongr
  exact norm_sum_le_of_le _ fun j _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans <| by
    gcongr
    exact BesovSpace.norm_postcomp_apply_le _ _

variable (V W φ p q) in
/-- **Seminorm control for matrix-valued symbols on Besov spaces.** Let `V` and `W` be
finite-dimensional complex inner product spaces. For a compact set `K` and `s' = s - m` there is a
continuous seminorm `ρ` on the symbols of order `m` with values in `V →L[ℂ] W` such that every
symbol `a` vanishing at positions outside `K` satisfies

`‖Op(a) u‖_{B^{s'}_{p,q}} ≤ ρ(a) ‖u‖_{B^s_{p,q}}`

for the functions `u ∈ B^s_{p,q}` of some Sobolev order `t`, for which `Op(a) u ∈ B^{s'}_{p,q}` by
`TauCeti.Symbol.memBesov_toDistr_quantizeSobolev`. In the statement `v` and `w` are the elements of
the Besov spaces given by `u` and `Op(a) u`. -/
theorem exists_norm_le_seminorm_of_toDistr_eq_quantizeSobolev (K : Compacts (CoordinateSpace n))
    {s s' : ℝ} (hs : s' = s - m) :
    ∃ ρ : Seminorm ℂ (Symbol n V W m), Continuous ρ ∧
      ∀ (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) →
          ∀ {t : ℝ} (u : H^{t}(CoordinateSpace n, V)) (v : BesovSpace V φ s p q)
            (w : BesovSpace W φ s' p q), v.toDistr = u.toDistr →
              w.toDistr = (a.quantizeSobolev ha t u).toDistr → ‖w‖ ≤ ρ a * ‖v‖ := by
  obtain ⟨ρ, hρ, hle⟩ := exists_norm_quantizeBesov_le_seminorm φ p q ℂ (m := m) K hs
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  -- The scalar entries of the symbol in these bases.
  let M (k j) : Symbol n V W m →ₗ[ℂ] Symbol n ℂ ℂ m :=
    { toFun a := a.map (entryMap (c.coord k).toContinuousLinearMap (b j))
      map_add' a₁ a₂ := by ext; simp
      map_smul' r a := by ext; simp }
  let C (k j) : NNReal := ‖ContinuousLinearMap.toSpanSingleton ℂ (c k)‖₊ *
    ‖(b.coord j).toContinuousLinearMap‖₊
  refine ⟨∑ k, ∑ j, C k j • ρ.comp (M k j), ?_, fun a ha haK t u v w hv hw ↦ ?_⟩
  · exact Seminorm.continuous_finsetSum fun k _ ↦ Seminorm.continuous_finsetSum fun j _ ↦
      (hρ.comp (continuous_map _)).const_smul (C k j)
  refine (norm_le_sum_of_toDistr_eq_quantizeSobolev b c ha hs hv hw).trans ?_
  simp only [sum_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc _ ≤ ‖ContinuousLinearMap.toSpanSingleton ℂ (c k)‖ *
        (ρ (M k j a) * (‖(b.coord j).toContinuousLinearMap‖ * ‖v‖)) := by
        gcongr
        exact hle _ _ fun x hx ξ ↦ coefficient_map_eq_zero_of_coefficient_eq_zero _ (haK x hx ξ)
    _ = _ := by
        simp only [C, smul_apply, Seminorm.comp_apply, NNReal.smul_def, NNReal.coe_mul, coe_nnNorm,
          smul_eq_mul]
        ring

end Matrix

end Symbol

end TauCeti
