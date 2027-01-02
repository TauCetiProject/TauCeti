/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.LocalField.RankinSelberg.EqualRank
public import TauCeti.NumberTheory.LocalField.RankinSelberg.UnequalRank
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.LastColumn
import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.Haar.AbsDet
import TauCeti.NumberTheory.LocalField.Haar.UpperUnitriangularQuotient
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Whittaker.Kirillov
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Group.Quotient.Periodic
import TauCeti.Topology.Algebra.GroupAction.CommutingAction
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Stable
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.Topology.Instances.Matrix

/-!
# Nonvanishing of the local Rankin–Selberg integrals

Let `F` be a nonarchimedean local field, `ψ ≠ 1` a unitary additive character of `F`, and `ρ` and
`ρ'` smooth representations of `GLₙ(F)` and `GLₘ(F)`, for `1 ≤ m ≤ n`, with nonzero Whittaker
functionals for `ψ` and `ψ⁻¹`. This file finds vectors whose local Rankin–Selberg integral is
constant and equal to `1`:

* for `m < n` and every `0 ≤ j ≤ n - m - 1` there are Whittaker functions `W` and `W'` with
  `Ψ_j(s, W, W') = 1` for every `s`
  (`TauCeti.RankinSelberg.exists_forall_unequalRankIntegral_eq_one`);
* for `m = n` there are Whittaker functions `W` and `W'` and a locally constant compactly supported
  `Φ` with `Ψ(s, W, W', Φ) = 1` for every `s`
  (`TauCeti.RankinSelberg.exists_forall_equalRankIntegral_eq_one`).

So at every `s₀` some choice of the data gives a nonzero integral. When the integrals span a
fractional ideal of `ℂ[q ^ s, q ^ (-s)]`, which is how the local factor `L(s, ρ × ρ')` is defined,
the ideal contains `1`, so it has a generator `P(q ^ (-s))⁻¹` for a polynomial `P` with `P(0) = 1`.
No irreducibility or admissibility is assumed here, and the integrals converge absolutely for every
`s`, since the integrands have compact support modulo `N`.

## The argument

Let `W'` be a Whittaker function of `ρ'` with `W'(1) = 1`. Restricted to `N GLₘ(𝒪)` and extended by
zero, `1 / W'` is compactly induced from the character of `N` attached to `ψ`. As the Kirillov model
of `ρ` contains the compact induction (`Representation.exists_whittakerMap_stabilizeGL_eq`), some
Whittaker function `W` of `ρ` satisfies `W(diag(g, I)) W'(g) = 1_T(g)` for a set `T ⊆ N GLₘ(𝒪)`
containing `1`. On `T` one has `|det g| = 1`, so the integral of `1_T` does not depend on `s`. It is
positive since `T` is open.

* For `m < n` and `j > 0`, the vector of `W` is changed so that `W([[g, 0, 0], [x, I_j, 0],
  [0, 0, I]])` vanishes for `x` outside a compact open neighbourhood `D` of `0` and does not depend
  on `x ∈ D`. This is done for one row of `x` at a time, by cutting off along the last row in
  `GL_{m+1}`, …, `GL_{m+j}`
  (`TauCeti.RankinSelberg.exists_whittakerMap_blockEmbedding_eq_indicator_mul`).
* For `m = n`, the argument is applied to the restriction of `W'` to `GLₙ₋₁(F)`, and `Φ` is a
  multiple of the indicator of a small neighbourhood of `(0, …, 0, 1)`. If the last row of `g` lies
  in it, then `g = [[a, y], [0, 1]] k` with `k` in a small subgroup fixing both vectors.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6.
* H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J.
  Math. 105 (1983), 367–464, §2.
-/

public section

open HeckeRing.GLn Matrix GeneralLinearGroup MeasureTheory Measure Module Representation Set
  TauCeti.UpperUnitriangularGroup ValuativeRel
open scoped Topology Pointwise

namespace TauCeti.RankinSelberg

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] {m n j : ℕ}

/-! ### Integrals of indicators -/

/-- The integral over `N \ GLₙ₊₁(F)` of a locally constant function that is the indicator of a set
containing `1` and contained in `N L`, for a compact set `L`, is positive. -/
private theorem exists_pos_integral_out_eq [MeasurableSpace (GL (Fin (n + 1)) F)]
    [BorelSpace (GL (Fin (n + 1)) F)]
    (ν : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F)) [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ν]
    (hν : ν ≠ 0) {f : GL (Fin (n + 1)) F → ℂ} {T L : Set (GL (Fin (n + 1)) F)}
    (hf : IsLocallyConstant f) (hfT : ∀ g, f g = T.indicator 1 g) (h1 : 1 ∈ T) (hL : IsCompact L)
    (hTL : T ⊆ upperUnitriangularGroup (Fin (n + 1)) F * L)
    (hinv : ∀ (u : upperUnitriangularGroup (Fin (n + 1)) F) (g : GL (Fin (n + 1)) F),
      f (u * g) = f g) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun q : UpperUnitriangularQuotient (Fin (n + 1)) F ↦ f q.out) ν ∧
      ∫ q, f q.out ∂ν = c := by
  let π : GL (Fin (n + 1)) F → UpperUnitriangularQuotient (Fin (n + 1)) F := Quotient.mk _
  have hπ : Continuous π := continuous_quotient_mk'
  have hπo : IsOpenMap π := isOpenMap_quotient_mk'_mul
  have hout (g : GL (Fin (n + 1)) F) : f (π g).out = f g :=
    QuotientGroup.apply_out_mk_rightRel (fun u hu ↦ hinv ⟨u, hu⟩) g
  have hT : T = {g | f g = 1} := by
    ext g
    by_cases hg : g ∈ T <;> simp [hfT, hg]
  have hS : IsOpen (π '' T) := hπo _ (hT ▸ hf.isOpen_fiber 1)
  have hfS : (fun q ↦ f q.out) = (π '' T).indicator 1 := by
    ext q
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
    have hgT : π g ∈ π '' T ↔ g ∈ T := by
      refine ⟨fun ⟨g', hg', h⟩ ↦ ?_, fun h ↦ ⟨g, h, rfl⟩⟩
      rw [hT, mem_ofPred_eq] at hg' ⊢
      rw [← hout g, ← h, hout, hg']
    -- restate the goal for `π g`, which is `Quotient.mk _ g` by definition
    change f (π g).out = (π '' T).indicator 1 (π g)
    rw [hout, hfT]
    by_cases hg : g ∈ T
    · rw [indicator_of_mem hg, indicator_of_mem (hgT.2 hg), Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem hg, indicator_of_notMem (mt hgT.1 hg)]
  have hfin : ν (π '' T) < ⊤ := by
    refine (measure_mono ?_).trans_lt (hL.image hπ).measure_lt_top
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu, l, hl, rfl⟩ := hTL hg
    exact ⟨l, hl, (UpperUnitriangularQuotient.mk_eq_mk_iff.2 ⟨u, hu, rfl⟩).symm⟩
  have : MulAction.IsPretransitive (GL (Fin (n + 1)) F)ᵐᵒᵖ
      (UpperUnitriangularQuotient (Fin (n + 1)) F) :=
    ⟨Quotient.ind₂ fun a b ↦ ⟨.op (a⁻¹ * b), congrArg π (mul_inv_cancel_left a b)⟩⟩
  have hpos : 0 < ν (π '' T) :=
    measure_isOpen_pos_of_smulInvariant_of_ne_zero (GL (Fin (n + 1)) F)ᵐᵒᵖ hν hS ⟨_, 1, h1, rfl⟩
  refine ⟨ν.real (π '' T), ENNReal.toReal_pos hpos.ne' hfin.ne, ?_, ?_⟩
  · rw [hfS]
    exact (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hfin.ne)
  · rw [hfS]
    exact (integral_indicator_const (1 : ℂ) hS.measurableSet).trans (by simp)

/-! ### Test vectors -/

section Truncation

variable {k : Type*} [Field k] [Module k V] {ψ : AddChar F kˣ}
  {ρ : Representation k (GL (Fin (n + 1)) F) V}

/-- Truncation in the last row of `x`: some `v'` has `W_{v'}(g, x) = 1_d(y) W_u(g, x₀)`, where `y`
is the last row of `x` and `x₀` consists of the other rows, for a compact open neighbourhood `d` of
`0`. -/
private theorem exists_whittakerMap_blockEmbedding_succ_eq [IsSmooth ρ]
    (h : m + 1 + (j + 1) < n + 1) (hψ : ψ ≠ 1) (u : V) :
    ∃ (v' : V) (d : Set (Fin (m + 1) → F)), IsCompact d ∧ IsClopen d ∧ 0 ∈ d ∧
      ∀ (ℓ : ρ.whittakerFunctionals ψ) (g : GL (Fin (m + 1)) F)
        (x : Matrix (Fin (j + 1)) (Fin (m + 1)) F),
        (whittakerMap ℓ v').val (blockEmbedding h.le g x) = d.indicator 1 (x.row (Fin.last j)) *
          (whittakerMap ℓ u).val (blockEmbedding (Nat.le_of_succ_le h.le) g
            (x.submatrix Fin.castSucc id)) := by
  -- a compact open set `d` of rows `y` whose unipotent matrices fix `u`
  let E (y : Fin (m + 1) → F) : Matrix (Fin (j + 1)) (Fin (m + 1)) F := updateRow 0 (Fin.last j) y
  have hE : Continuous E := continuous_const.matrix_updateRow _ continuous_id
  have hU : {y | ρ (blockEmbedding h.le 1 (E y)) u = u} ∈ 𝓝 (0 : Fin (m + 1) → F) :=
    ((IsSmooth.isOpen_stabilizer (ρ := ρ) u).preimage ((continuous_blockEmbedding h.le).comp
      (continuous_const.prodMk hE))).mem_nhds (by
        simp [E, show updateRow (0 : Matrix _ _ F) (Fin.last j) (0 : Fin (m + 1) → F) = 0 from
          updateRow_eq_self 0 (Fin.last j)])
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : Fin (m + 1) → F)
  obtain ⟨d, hd, hd0, hdU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1 (Filter.inter_mem hU hK0)
  have hr : Continuous fun (z : Fin (m + 1 + j + 1) → F) (b : Fin (m + 1)) ↦
      z (Fin.castLE (by omega) b) := by fun_prop
  obtain ⟨v', hv'⟩ := exists_whittakerMap_stabilizeGL_eq_indicator_mul (ρ := ρ) (m := m + 1 + j)
    h hψ u (hd.preimage hr)
  refine ⟨v', d, hK.of_isClosed_subset hd.isClosed (hdU.trans inter_subset_right), hd, hd0,
    fun ℓ g x ↦ ?_⟩
  have hp := hv' ℓ (blockEmbedding (m := m + 1) (j := j + 1) (n := m + 1 + j + 1) le_rfl g x)
  have hmem : (blockEmbedding (m := m + 1) (j := j + 1) (n := m + 1 + j + 1) le_rfl g x).val.row
      (Fin.last (m + 1 + j)) ∈ (fun (z : Fin (m + 1 + j + 1) → F) (b : Fin (m + 1)) ↦
        z (Fin.castLE (by omega) b)) ⁻¹' d ↔ x.row (Fin.last j) ∈ d :=
    iff_of_eq (congrArg (· ∈ d) (funext (coe_blockEmbedding_last_castLE g x)))
  rw [stabilizeGL_blockEmbedding] at hp
  rw [hp]
  by_cases hx : x.row (Fin.last j) ∈ d
  swap
  · rw [indicator_of_notMem (mt hmem.1 hx), indicator_of_notMem hx, zero_mul, zero_mul]
  have hsplit : x = x.updateRow (Fin.last j) 0 + E (x.row (Fin.last j)) := by
    ext a b
    by_cases ha : a = Fin.last j
    · simp [ha, E]
    · simp [E, updateRow_ne ha]
  have hinit : (x.updateRow (Fin.last j) 0).submatrix Fin.castSucc id =
      x.submatrix Fin.castSucc id := by
    ext a b
    simp
  have hW : blockEmbedding h.le g x = blockEmbedding (Nat.le_of_succ_le h.le) g
      (x.submatrix Fin.castSucc id) * blockEmbedding h.le 1 (E (x.row (Fin.last j))) := by
    rw [← hinit, ← blockEmbedding_of_last_eq_zero h.le _ updateRow_self,
      blockEmbedding_mul_blockEmbedding_one, ← hsplit]
  rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx, hW, whittakerMap_apply_mul_right,
    (hdU hx).1, Pi.one_apply, Pi.one_apply]

/-- **Truncation in the lower unipotent variable.** For every vector `v` of a smooth representation
there are a vector `v'` and a compact open neighbourhood `D` of `0` in the `j × (m + 1)` matrices
with `W_{v'}([[g, 0, 0], [x, I_j, 0], [0, 0, I]]) = 1_D(x) W_v(diag(g, I))` for all `g` and `x`.
Neither depends on the Whittaker functional. -/
theorem exists_whittakerMap_blockEmbedding_eq_indicator_mul [IsSmooth ρ]
    (h : m + 1 + j < n + 1) (hψ : ψ ≠ 1) (v : V) :
    ∃ (v' : V) (D : Set (Matrix (Fin j) (Fin (m + 1)) F)), IsCompact D ∧ IsOpen D ∧ 0 ∈ D ∧
      ∀ (ℓ : ρ.whittakerFunctionals ψ) (g : GL (Fin (m + 1)) F)
        (x : Matrix (Fin j) (Fin (m + 1)) F),
        (whittakerMap ℓ v').val (blockEmbedding h.le g x) = D.indicator 1 x *
          (whittakerMap ℓ v).val (stabilizeGL F ((Nat.le_add_right _ j).trans h.le) g) := by
  induction j with
  | zero =>
    refine ⟨v, univ, (Set.toFinite _).isCompact, isOpen_univ, mem_univ _, fun ℓ g x ↦ ?_⟩
    rw [Subsingleton.elim x 0, blockEmbedding_zero]
    simp
  | succ j ih =>
    obtain ⟨u, D, hDc, hDo, hD0, hu⟩ := ih (Nat.lt_of_succ_lt h)
    obtain ⟨v', d, hdc, hd, hd0, hv'⟩ := exists_whittakerMap_blockEmbedding_succ_eq (ρ := ρ) h hψ u
    have hinit : Continuous fun x : Matrix (Fin (j + 1)) (Fin (m + 1)) F ↦
        x.submatrix Fin.castSucc id := continuous_id.matrix_submatrix _ _
    have hlast : Continuous fun x : Matrix (Fin (j + 1)) (Fin (m + 1)) F ↦ x.row (Fin.last j) :=
      continuous_apply (Fin.last j)
    have hsnoc : Continuous fun p : (Fin (m + 1) → F) × Matrix (Fin j) (Fin (m + 1)) F ↦
        (Fin.snoc (α := fun _ ↦ Fin (m + 1) → F) p.2 p.1 :
          Matrix (Fin (j + 1)) (Fin (m + 1)) F) :=
      Continuous.finSnoc (A := fun _ ↦ Fin (m + 1) → F) continuous_snd continuous_fst
    refine ⟨v', (fun x ↦ x.row (Fin.last j)) ⁻¹' d ∩ (fun x ↦ x.submatrix Fin.castSucc id) ⁻¹' D,
      ((hdc.prod hDc).image hsnoc).of_isClosed_subset
        ((hd.isClosed.preimage hlast).inter (hDc.isClosed.preimage hinit))
          fun (x : Matrix (Fin (j + 1)) (Fin (m + 1)) F) hx ↦
            ⟨(x.row (Fin.last j), x.submatrix Fin.castSucc id), hx, Fin.snoc_init_self x⟩,
      (hd.isOpen.preimage hlast).inter (hDo.preimage hinit), ⟨hd0, hD0⟩, fun ℓ g x ↦ ?_⟩
    classical
    rw [hv', hu, ← mul_assoc, inter_indicator_one]
    simp only [Pi.mul_apply, indicator_apply, mem_preimage, Pi.one_apply]

end Truncation

variable [Module ℂ V] {ψ : AddChar F ℂˣ} {ρ : Representation ℂ (GL (Fin (n + 1)) F) V}
  [IsSmooth ρ] {ℓ : ρ.whittakerFunctionals ψ}

omit [IsSmooth ρ] in
/-- The restriction of a locally constant Whittaker function to `N K`, for a compact open set `K`,
extended by zero, is compactly induced. -/
private theorem exists_mem_compactInduction_eq_indicator {W : GL (Fin (n + 1)) F → ℂ}
    (hW : IsWhittakerFunction ((Units.coeHom ℂ).compAddChar ψ) W) (hWl : IsLocallyConstant W)
    {K : Set (GL (Fin (n + 1)) F)} (hKc : IsCompact K) (hKo : IsOpen K) :
    ∃ f ∈ (ofLinearCharacter (adjacentChar ψ 1)).compactInduction
        (H := upperUnitriangularGroup (Fin (n + 1)) F),
      f.val = (upperUnitriangularGroup (Fin (n + 1)) F * K : Set (GL (Fin (n + 1)) F)).indicator
        W := by
  let S : Set (GL (Fin (n + 1)) F) := upperUnitriangularGroup (Fin (n + 1)) F * K
  have hS : IsClopen S :=
    ⟨(isClosed_upperUnitriangularGroup _ F).mul_right_of_isCompact hKc, hKo.mul_left⟩
  have hmul (u : upperUnitriangularGroup (Fin (n + 1)) F) {g : GL (Fin (n + 1)) F} (hg : g ∈ S) :
      (u : GL (Fin (n + 1)) F) * g ∈ S := by
    obtain ⟨x, hx, k, hk, rfl⟩ := hg
    exact ⟨u * x, mul_mem u.property hx, k, hk, mul_assoc _ _ _⟩
  let f : (ofLinearCharacter (adjacentChar ψ 1)).coindV
      (upperUnitriangularGroup (Fin (n + 1)) F).subtype :=
    ⟨S.indicator W, isWhittakerFunction_iff_mem_coindV.1 <| isWhittakerFunction_iff.2 fun u g ↦ by
      by_cases hg : g ∈ S
      · rw [indicator_of_mem hg, indicator_of_mem (hmul u hg), isWhittakerFunction_iff.1 hW]
      · rw [indicator_of_notMem hg, mul_zero,
          indicator_of_notMem fun h ↦ hg (by simpa using hmul u⁻¹ h)]⟩
  have hfl : IsLocallyConstant f.val :=
    ((⟨W, hWl⟩ : LocallyConstant _ ℂ).indicator hS).isLocallyConstant
  refine ⟨f, mem_compactInduction_iff_isLocallyConstant.2 ⟨hfl, ?_⟩, rfl⟩
  -- the support of `f` modulo `N` is the image of its support in the compact set `K`
  have hsupp : coindSupport f = (fun g : GL (Fin (n + 1)) F ↦
      ((g⁻¹ : GL (Fin (n + 1)) F) : GL (Fin (n + 1)) F ⧸ upperUnitriangularGroup _ F)) ''
        (K ∩ {g | f.val g ≠ 0}) := by
    refine (coindSupport_def f ▸ image_subset_iff.2 fun g hg ↦ ?_).antisymm
      (coindSupport_def f ▸ image_mono inter_subset_right)
    obtain ⟨x, hx, k, hk, rfl⟩ := mem_of_indicator_ne_zero hg
    have hk' : ((k⁻¹ : GL (Fin (n + 1)) F) : GL (Fin (n + 1)) F ⧸ upperUnitriangularGroup _ F) =
        ((x * k)⁻¹ : GL (Fin (n + 1)) F) := QuotientGroup.eq.2 (by simpa using inv_mem hx)
    exact ⟨k, ⟨hk, coindSupport_mk_inv_mem_iff.1 (hk' ▸ coindSupport_mk_inv_mem_iff.2 hg)⟩, hk'⟩
  rw [hsupp]
  exact (hKc.inter_right (hfl.isClopen_fiber 0).compl.isClosed).image
    (QuotientGroup.continuous_mk.comp continuous_inv)

/-- For a locally constant Whittaker function `W'` of `GLₘ₊₁(F)` with `W' 1 ≠ 0` there is a vector
`v` whose Whittaker function `W` has `W(diag(g, I)) W'(g) = 1_T(g)`, for a set `T` containing `1`
and contained in `N GLₘ₊₁(𝒪)`. -/
private theorem exists_whittakerMap_stabilizeGL_mul_eq_indicator (h : m + 1 < n + 1)
    (hψ : ψ ≠ 1) (hℓ : ℓ ≠ 0) {W' : GL (Fin (m + 1)) F → ℂ}
    (hW' : IsWhittakerFunction ((Units.coeHom ℂ).compAddChar ψ)⁻¹ W')
    (hW'l : IsLocallyConstant W') (h1 : W' 1 ≠ 0) :
    ∃ (v : V) (T : Set (GL (Fin (m + 1)) F)), 1 ∈ T ∧
      T ⊆ upperUnitriangularGroup (Fin (m + 1)) F * integralGL 𝒪[F] F (Fin (m + 1)) ∧
      ∀ g, (whittakerMap ℓ v).val (stabilizeGL F h.le g) * W' g = T.indicator 1 g := by
  have hinv : IsWhittakerFunction ((Units.coeHom ℂ).compAddChar ψ) fun g ↦ (W' g)⁻¹ :=
    isWhittakerFunction_iff.2 fun u g ↦ by
      rw [isWhittakerFunction_iff.1 hW', mul_inv, eq_inv_of_mul_eq_one_left
        (adjacentChar_mul_adjacentChar_inv ((Units.coeHom ℂ).compAddChar ψ) 1 u)]
  obtain ⟨f, hf, hfW⟩ := exists_mem_compactInduction_eq_indicator hinv (hW'l.comp (·⁻¹))
    (isCompact_integralGL_integer F _) (isOpen_integralGL_integer F _)
  obtain ⟨v, hv⟩ := exists_whittakerMap_stabilizeGL_eq h hψ hℓ hf
  refine ⟨v, (upperUnitriangularGroup (Fin (m + 1)) F * integralGL 𝒪[F] F (Fin (m + 1))) ∩
    {g | W' g ≠ 0}, ⟨⟨1, one_mem _, 1, one_mem _, one_mul 1⟩, h1⟩, inter_subset_left, fun g ↦ ?_⟩
  rw [hv, hfW, ← indicator_indicator, ← indicator_mul_left]
  refine congrFun (congrArg _ (funext fun g ↦ ?_)) g
  by_cases hg : W' g = 0
  · simp [hg]
  · rw [inv_mul_cancel₀ hg, indicator_of_mem (show g ∈ {g | W' g ≠ 0} from hg), Pi.one_apply]

/-- For a locally constant Whittaker function `W'` of `GLₙ₊₁(F)` with `W' 1 ≠ 0` there is a vector
`v` whose Whittaker function `W` has `W(p) W'(p) = 1_T(a)` for the corner matrices
`p = [[a, y], [0, 1]]`, for a set `T` containing `1` and contained in `N GLₙ(𝒪)`. -/
private theorem exists_whittakerMap_leftCornerGL_mul_eq_indicator
    (hψ : ψ ≠ 1) (hℓ : ℓ ≠ 0) {W' : GL (Fin (n + 1)) F → ℂ}
    (hW' : IsWhittakerFunction ((Units.coeHom ℂ).compAddChar ψ)⁻¹ W')
    (hW'l : IsLocallyConstant W') (h1 : W' 1 ≠ 0) :
    ∃ (v : V) (T : Set (GL (Fin n) F)), 1 ∈ T ∧
      T ⊆ upperUnitriangularGroup (Fin n) F * integralGL 𝒪[F] F (Fin n) ∧
      ∀ a y, (whittakerMap ℓ v).val (leftCornerGL a y) * W' (leftCornerGL a y) =
        T.indicator 1 a := by
  cases n with
  | zero =>
    obtain ⟨v, hv⟩ : ∃ v, (ℓ : Dual ℂ V) v = (W' 1)⁻¹ :=
      LinearMap.surjective (fun h0 ↦ hℓ (Subtype.ext h0)) _
    refine ⟨v, univ, mem_univ _, fun a _ ↦ ⟨1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩,
      fun a y ↦ ?_⟩
    rw [Subsingleton.elim a 1, Subsingleton.elim y 0, leftCornerGL_one_zero]
    simpa [hv] using inv_mul_cancel₀ h1
  | succ m =>
    obtain ⟨v, T, hT1, hT, hv⟩ := exists_whittakerMap_stabilizeGL_mul_eq_indicator
      (Nat.lt_succ_self (m + 1)) hψ hℓ (hW'.comp_stabilizeGL (Nat.le_succ (m + 1)))
      (hW'l.comp_continuous (continuous_stabilizeGL _)) (by simpa using h1)
    refine ⟨v, T, hT1, hT, fun a y ↦ ?_⟩
    have hay : leftCornerGL a y = (lastColumnEquiv (1, y) : GL (Fin (m + 2)) F) *
        stabilizeGL F (Nat.le_succ (m + 1)) a := by simp [← leftCornerGL_zero]
    have h := (isWhittakerFunction_whittakerMap ℓ v).mul_apply_mul hW' le_rfl
      (lastColumnEquiv (1, y)) (stabilizeGL F (Nat.le_succ (m + 1)) a)
      (stabilizeGL F (Nat.le_succ (m + 1)) a)
    rw [stabilizeGL_refl, MonoidHom.id_apply] at h
    rw [hay, h, hv]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If `a` lies in `N GLₙ(𝒪)`, then `[[a, y], [0, 1]] k` lies in `N GLₙ₊₁(𝒪)` for
`k ∈ GLₙ₊₁(𝒪)`. -/
private theorem leftCornerGL_mul_mem_mul {a : GL (Fin n) F}
    (ha : a ∈ (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) *
      integralGL 𝒪[F] F (Fin n)) (y : Fin n → F) {k : GL (Fin (n + 1)) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin (n + 1))) :
    leftCornerGL a y * k ∈ (upperUnitriangularGroup (Fin (n + 1)) F : Set (GL (Fin (n + 1)) F)) *
      integralGL 𝒪[F] F (Fin (n + 1)) := by
  obtain ⟨u, hu, _, ⟨κ, rfl⟩, rfl⟩ := ha
  refine ⟨leftCornerGL u y, leftCornerGL_mem_upperUnitriangularGroup_iff.2 hu, _,
    mul_mem ⟨stabilizeGL _ (Nat.le_succ n) κ, (stabilizeGL_map _ _ κ).symm⟩ hk, ?_⟩
  simp only [← leftCornerGL_zero, ← mul_assoc, leftCornerGL_mul_leftCornerGL, mulVec_zero,
    zero_add, map_eq_unitsMap, RingHom.toMonoidHom_eq_coe]

/-- `|det g| = 1` on `N GLₙ(𝒪)`. -/
private theorem absDet_eq_one_of_mem_mul {g : GL (Fin n) F}
    (hg : g ∈ (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F)) *
      integralGL 𝒪[F] F (Fin n)) : absDet g = 1 := by
  obtain ⟨u, hu, k, hk, rfl⟩ := hg
  rw [map_mul, absDet_eq_one_of_mem_integralGL hk, mul_one]
  exact absDet_coe_upperUnitriangularGroup ⟨u, hu⟩

/-- A power of `|det g|` can be dropped from a product with a number that vanishes outside a subset
`T` of `N GLₙ(𝒪)`. -/
private theorem absDet_cpow_mul_eq {T : Set (GL (Fin n) F)}
    (hT : T ⊆ upperUnitriangularGroup (Fin n) F * integralGL 𝒪[F] F (Fin n)) {g : GL (Fin n) F}
    {z : ℂ} (hz : g ∉ T → z = 0) (s : ℂ) : ((absDet g : ℝ) : ℂ) ^ s * z = z := by
  by_cases hg : g ∈ T
  · rw [absDet_eq_one_of_mem_mul (hT hg), NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow,
      one_mul]
  · rw [hz hg, mul_zero]

/-! ### Nonvanishing -/

section Nonvanishing

variable {ψ : AddChar F Circle} {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} [IsSmooth ρ]
  {ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)}

/-- **The local Rankin–Selberg integrals for `m < n` represent `1`.** Let `ρ` and `ρ'` be smooth
representations of `GLₙ(F)` and `GLₘ(F)` with nonzero Whittaker functionals for the unitary
characters `ψ ≠ 1` and `ψ⁻¹`. For every `j` there are vectors whose Whittaker functions have an
absolutely convergent integral `Ψ_j(s, W, W') = 1` for every complex `s`. -/
theorem exists_forall_unequalRankIntegral_eq_one [Module ℂ V']
    {ρ' : Representation ℂ (GL (Fin (m + 1)) F) V'} [IsSmooth ρ']
    {ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹)}
    [MeasurableSpace (GL (Fin (m + 1)) F)] [BorelSpace (GL (Fin (m + 1)) F)]
    [MeasurableSpace (Matrix (Fin j) (Fin (m + 1)) F)] [BorelSpace (Matrix (Fin j) (Fin (m + 1)) F)]
    (h : m + 1 + j < n + 1) (hψ : ψ ≠ 1) (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0)
    {ν : Measure (UpperUnitriangularQuotient (Fin (m + 1)) F)} [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (m + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (m + 1)) F) ν]
    (hν : ν ≠ 0) (μ : Measure (Matrix (Fin j) (Fin (m + 1)) F)) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] :
    ∃ (v : V) (v' : V'), ∀ s : ℂ,
      Integrable (fun p : UpperUnitriangularQuotient (Fin (m + 1)) F ×
        Matrix (Fin j) (Fin (m + 1)) F ↦ unequalRankIntegrand h (whittakerMap ℓ v).val
          (whittakerMap ℓ' v').val s p.1.out p.2) (ν.prod μ) ∧
      unequalRankIntegral h ν μ (whittakerMap ℓ v).val (whittakerMap ℓ' v').val s = 1 := by
  have hm : m + 1 < n + 1 := (Nat.le_add_right _ j).trans_lt h
  have hψ' : Circle.toUnits.compAddChar ψ ≠ 1 :=
    mt AddChar.circleToUnits_compAddChar_eq_one_iff.1 hψ
  obtain ⟨v', hv'⟩ : ∃ v', (ℓ' : Dual ℂ V') v' = 1 :=
    LinearMap.surjective (fun h0 ↦ hℓ' (Subtype.ext h0)) _
  have hW' := isWhittakerFunction_inv_whittakerMap ℓ' v'
  have hW'l := isLocallyConstant_whittakerMap ℓ' v'
  obtain ⟨w, T, hT1, hT, hw⟩ :=
    exists_whittakerMap_stabilizeGL_mul_eq_indicator hm hψ' hℓ hW' hW'l (by simp [hv'])
  have hWw := (isWhittakerFunction_whittakerMap ℓ w).comp_stabilizeGL hm.le
  obtain ⟨c, hc, hci, hcν⟩ := exists_pos_integral_out_eq ν hν
    (((isLocallyConstant_whittakerMap ℓ w).comp_continuous
      (continuous_stabilizeGL hm.le)).mul hW'l) hw hT1 (isCompact_integralGL_integer F _) hT
    fun u g ↦ by simpa using hWw.mul_apply_mul hW' le_rfl u g g
  obtain ⟨u, D, hDc, hDo, hD0, hu⟩ :=
    exists_whittakerMap_blockEmbedding_eq_indicator_mul (ρ := ρ) h hψ' w
  have hμD : 0 < μ.real D := ENNReal.toReal_pos (hDo.measure_pos μ ⟨0, hD0⟩).ne'
    hDc.measure_lt_top.ne
  have hcD : ((c * μ.real D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_pos hc hμD).ne'
  -- the integrand is a product of the indicators of `T` and `D`
  have hint (s : ℂ) (g : GL (Fin (m + 1)) F) (x : Matrix (Fin j) (Fin (m + 1)) F) :
      unequalRankIntegrand h (whittakerMap ℓ (((c * μ.real D : ℝ) : ℂ)⁻¹ • u)).val
        (whittakerMap ℓ' v').val s g x = ((c * μ.real D : ℝ) : ℂ)⁻¹ *
          ((whittakerMap ℓ w).val (stabilizeGL F hm.le g) * (whittakerMap ℓ' v').val g *
            D.indicator 1 x) := by
    rw [unequalRankIntegrand_def, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hu]
    linear_combination ((c * μ.real D : ℝ) : ℂ)⁻¹ * D.indicator 1 x * absDet_cpow_mul_eq hT
      (fun hg ↦ (hw g).trans (indicator_of_notMem hg _)) (s - (((n + 1 : ℕ) : ℂ) - (m + 1 : ℕ)) / 2)
  refine ⟨((c * μ.real D : ℝ) : ℂ)⁻¹ • u, v', fun s ↦ ⟨?_, ?_⟩⟩
  · simp only [hint]
    exact (hci.mul_prod ((integrable_indicator_iff hDo.measurableSet).2
      (integrableOn_const hDc.measure_lt_top.ne))).const_mul _
  · have hD : ∫ x, D.indicator (1 : Matrix (Fin j) (Fin (m + 1)) F → ℂ) x ∂μ = μ.real D :=
      (integral_indicator_const (1 : ℂ) hDo.measurableSet).trans (by simp)
    simp only [unequalRankIntegral_def, hint, integral_const_mul, integral_mul_const, hD]
    exact (congrArg (fun z ↦ _ * (z * _)) hcν).trans (by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hcD])

/-- Vectors `v` and `v'` and a compact open set `C` of rows such that `W(g) W'(g) 1_C(eₙ g)` is the
indicator of a set containing `1` and contained in `N GLₙ₊₁(𝒪)`. -/
private theorem exists_mul_mul_indicator_row_eq [Module ℂ V']
    {ρ' : Representation ℂ (GL (Fin (n + 1)) F) V'} [IsSmooth ρ']
    {ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹)}
    (hψ : ψ ≠ 1) (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0) :
    ∃ (v : V) (v' : V') (C : Set (Fin (n + 1) → F)) (T : Set (GL (Fin (n + 1)) F)),
      IsClopen C ∧ IsCompact C ∧ 1 ∈ T ∧
      T ⊆ upperUnitriangularGroup (Fin (n + 1)) F * integralGL 𝒪[F] F (Fin (n + 1)) ∧
      ∀ g, (whittakerMap ℓ v).val g * (whittakerMap ℓ' v').val g *
        C.indicator 1 (g.val.row (Fin.last n)) = T.indicator 1 g := by
  obtain ⟨v', hv'⟩ : ∃ v', (ℓ' : Dual ℂ V') v' = 1 :=
    LinearMap.surjective (fun h0 ↦ hℓ' (Subtype.ext h0)) _
  obtain ⟨v, T, hT1, hT, hv⟩ := exists_whittakerMap_leftCornerGL_mul_eq_indicator
    (mt AddChar.circleToUnits_compAddChar_eq_one_iff.1 hψ) hℓ
    (isWhittakerFunction_inv_whittakerMap ℓ' v') (isLocallyConstant_whittakerMap ℓ' v')
    (by simp [hv'])
  -- `C` is a neighbourhood of the last row of `1`, consisting of last rows of elements of the
  -- compact open subgroup `K` that fixes `v` and `v'`
  let K : Subgroup (GL (Fin (n + 1)) F) :=
    integralGL 𝒪[F] F (Fin (n + 1)) ⊓ ρ.stabilizer v ⊓ ρ'.stabilizer v'
  have hKo : IsOpen (K : Set (GL (Fin (n + 1)) F)) :=
    ((isOpen_integralGL_integer F _).inter (IsSmooth.isOpen_stabilizer v)).inter
      (IsSmooth.isOpen_stabilizer v')
  have hKc : IsCompact (K : Set (GL (Fin (n + 1)) F)) :=
    (isCompact_integralGL_integer F _).of_isClosed_subset (K.isClosed_of_isOpen hKo)
      fun g hg ↦ hg.1.1
  obtain ⟨C, hC, hC1, hCK⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1
    ((isOpenMap_row (Fin.last n) _ hKo).mem_nhds ⟨1, one_mem K, rfl⟩)
  have key {g : GL (Fin (n + 1)) F} (hg : g.val.row (Fin.last n) ∈ C) : ∃ a y, ∃ k ∈ K,
      g = leftCornerGL a y * k ∧
        (whittakerMap ℓ v).val g * (whittakerMap ℓ' v').val g = T.indicator 1 a := by
    obtain ⟨k, hk, hkg⟩ := hCK hg
    obtain ⟨⟨a, y⟩, hp⟩ := mul_inv_mem_range_uncurry_leftCornerGL_iff.2 (congrFun hkg)
    obtain rfl : g = leftCornerGL a y * k := eq_mul_of_mul_inv_eq hp.symm
    exact ⟨a, y, k, hk, rfl, by rw [whittakerMap_apply_mul_right, whittakerMap_apply_mul_right,
      hk.1.2, hk.2, hv]⟩
  let S : Set (GL (Fin (n + 1)) F) := {g | g.val.row (Fin.last n) ∈ C ∧
    (whittakerMap ℓ v).val g * (whittakerMap ℓ' v').val g ≠ 0}
  refine ⟨v, v', C, S, hC,
      (hKc.image (continuous_pi fun i ↦ Units.continuous_val.matrix_elem _ i)).of_isClosed_subset
        hC.isClosed hCK, ⟨hC1, ?_⟩, ?_, fun g ↦ ?_⟩
  · have h1 := hv 1 0
    rw [leftCornerGL_one_zero, indicator_of_mem hT1] at h1
    rw [h1]
    exact one_ne_zero
  · rintro g ⟨hg, hne⟩
    obtain ⟨a, y, k, hk, rfl, hga⟩ := key hg
    rw [hga, indicator_apply_ne_zero] at hne
    exact leftCornerGL_mul_mem_mul (hT hne.1) y hk.1.1
  · by_cases hg : g.val.row (Fin.last n) ∈ C
    · obtain ⟨a, y, k, -, -, hga⟩ := key hg
      rw [indicator_of_mem hg, hga]
      by_cases ha : a ∈ T
      · have hgS : g ∈ S := ⟨hg, by rw [hga, indicator_of_mem ha]; exact one_ne_zero⟩
        rw [indicator_of_mem ha, indicator_of_mem hgS, Pi.one_apply, Pi.one_apply, one_mul,
          Pi.one_apply]
      · have hgS : g ∉ S := fun h ↦ h.2 (by rw [hga, indicator_of_notMem ha])
        rw [indicator_of_notMem ha, indicator_of_notMem hgS, zero_mul]
    · rw [indicator_of_notMem hg, mul_zero, indicator_of_notMem fun h : g ∈ S ↦ hg h.1]

/-- **The local Rankin–Selberg integrals for `m = n` represent `1`.** Let `ρ` and `ρ'` be smooth
representations of `GLₙ(F)` with nonzero Whittaker functionals for the unitary characters `ψ ≠ 1`
and `ψ⁻¹`. There are vectors and a locally constant compactly supported `Φ` for which the integral
`Ψ(s, W, W', Φ)` converges absolutely and equals `1` for every complex `s`. -/
theorem exists_forall_equalRankIntegral_eq_one [Module ℂ V']
    {ρ' : Representation ℂ (GL (Fin (n + 1)) F) V'} [IsSmooth ρ']
    {ℓ' : ρ'.whittakerFunctionals (Circle.toUnits.compAddChar ψ⁻¹)}
    [MeasurableSpace (GL (Fin (n + 1)) F)] [BorelSpace (GL (Fin (n + 1)) F)]
    (hψ : ψ ≠ 1) (hℓ : ℓ ≠ 0) (hℓ' : ℓ' ≠ 0)
    {ν : Measure (UpperUnitriangularQuotient (Fin (n + 1)) F)} [IsFiniteMeasureOnCompacts ν]
    [SMulInvariantMeasure (GL (Fin (n + 1)) F)ᵐᵒᵖ (UpperUnitriangularQuotient (Fin (n + 1)) F) ν]
    (hν : ν ≠ 0) :
    ∃ (v : V) (v' : V') (Φ : (Fin (n + 1) → F) → ℂ), IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      ∀ s : ℂ, Integrable (fun q : UpperUnitriangularQuotient (Fin (n + 1)) F ↦
          equalRankIntegrand (whittakerMap ℓ v).val (whittakerMap ℓ' v').val Φ s q.out) ν ∧
        equalRankIntegral ν (whittakerMap ℓ v).val (whittakerMap ℓ' v').val Φ s = 1 := by
  obtain ⟨v, v', C, T, hC, hCc, hT1, hT, hf⟩ := exists_mul_mul_indicator_row_eq hψ hℓ hℓ'
  let f (g : GL (Fin (n + 1)) F) : ℂ := (whittakerMap ℓ v).val g * (whittakerMap ℓ' v').val g *
    C.indicator 1 (g.val.row (Fin.last n))
  have hCl : IsLocallyConstant (C.indicator (1 : (Fin (n + 1) → F) → ℂ)) :=
    ((1 : LocallyConstant (Fin (n + 1) → F) ℂ).indicator hC).isLocallyConstant
  have hfl : IsLocallyConstant f :=
    ((isLocallyConstant_whittakerMap ℓ v).mul (isLocallyConstant_whittakerMap ℓ' v')).mul
      (hCl.comp_continuous (continuous_pi fun i ↦ Units.continuous_val.matrix_elem _ i))
  obtain ⟨c, hc, hci, hcν⟩ := exists_pos_integral_out_eq ν hν hfl hf hT1
    (isCompact_integralGL_integer F _) hT fun u g ↦ by
      have h := (isWhittakerFunction_whittakerMap ℓ v).mul_apply_mul
        (isWhittakerFunction_inv_whittakerMap ℓ' v') le_rfl u g g
      rw [stabilizeGL_refl, MonoidHom.id_apply] at h
      simp only [f, h, Units.val_mul, row_coe_mul_of_isTop u _ Fin.le_last]
  have hint (s : ℂ) (g : GL (Fin (n + 1)) F) :
      equalRankIntegrand (whittakerMap ℓ v).val (whittakerMap ℓ' v').val
        (C.indicator fun _ ↦ (c : ℂ)⁻¹) s g = (c : ℂ)⁻¹ * f g := by
    have hCg : C.indicator (fun _ ↦ (c : ℂ)⁻¹) (g.val.row (Fin.last n)) =
        (c : ℂ)⁻¹ * C.indicator 1 (g.val.row (Fin.last n)) := by
      rw [← indicator_const_mul]
      simp
    rw [equalRankIntegrand_def, hCg]
    linear_combination (c : ℂ)⁻¹ * absDet_cpow_mul_eq hT
      (fun hg ↦ (hf g).trans (indicator_of_notMem hg _)) s
  refine ⟨v, v', C.indicator fun _ ↦ (c : ℂ)⁻¹,
    ((LocallyConstant.const _ (c : ℂ)⁻¹).indicator hC).isLocallyConstant,
    .of_support_subset_isCompact hCc support_indicator_subset, fun s ↦ ⟨?_, ?_⟩⟩
  · simp only [hint]
    exact hci.const_mul _
  · rw [equalRankIntegral_def]
    simp only [hint, integral_const_mul]
    rw [hcν, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne')]

end Nonvanishing

end TauCeti.RankinSelberg
