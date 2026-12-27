/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Transvection.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# The negative index of a bilinear form

The negative index is the supremum, in `ℕ∞`, of the dimensions of finite-dimensional subspaces
on which the diagonal of a bilinear form over a linearly ordered field is strictly negative
away from zero. This definition also applies to infinite-dimensional spaces. Restricting the
admissible vectors to a submodule gives `LinearMap.BilinForm.negativeIndexOn`. In finite dimension
the index agrees with the negative index of inertia of the associated quadratic form.

The index is monotone in the admissible submodule and commutes with directed unions. These
facts give the algebraic part of defining the Morse index by compactly supported variations and
computing it along an exhaustion.

The index is unchanged by positive scaling of the form and by linear isomorphisms, and pulling
the form back along a linear map computes the index on the image; so it is monotone under
inclusion of test spaces. If `C` is orthogonal to `A` on both sides and the form is
nonnegative on `C`, the index on `A ⊔ C` is the index on `A`
(`LinearMap.BilinForm.negativeIndexOn_sup_eq_left`). This is the algebraic step of the finite
reduction in the proof of the Morse index theorem: the index form on fields along a geodesic
vanishing at its ends splits into broken Jacobi fields, a finite-dimensional space, and fields
vanishing at the break points, on which the form is positive. The companion statement for
nullity is `LinearMap.BilinForm.finrank_ker_restrict_sup`.

## Main definitions and results

* `LinearMap.BilinForm.negativeIndexOn` and `LinearMap.BilinForm.negativeIndex`: the negative
  index on an admissible submodule and on the whole space.
* `LinearMap.BilinForm.negativeIndex_eq_sigNeg` and
  `LinearMap.BilinForm.negativeIndexOn_eq_sigNeg_restrict`: in finite dimension the index is the
  negative index of inertia.
* `LinearMap.BilinForm.negativeIndexOn_comp`,
  `LinearMap.BilinForm.negativeIndex_congr`, `LinearMap.BilinForm.negativeIndex_restrict` and
  `LinearMap.BilinForm.negativeIndexOn_smul_of_pos`: transport along linear maps and
  isomorphisms, restriction and positive scaling.
* `LinearMap.BilinForm.negativeIndexOn_sup_eq_left`: the index on an orthogonal sum with a
  nonnegative summand.
* `LinearMap.BilinForm.exists_ne_negDef_finrank_eq`: if a form is negative definite on a subspace
  that is neither `0` nor the whole space, it is negative definite on another subspace of the same
  dimension.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press (1963),
  §15.
-/

public noncomputable section

open Module

namespace LinearMap.BilinForm

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜]
  [AddCommGroup V] [Module 𝕜 V]

/-- The negative index of a bilinear form on an admissible submodule, allowing infinity. -/
def negativeIndexOn (B : LinearMap.BilinForm 𝕜 V) (S : Submodule 𝕜 V) : ℕ∞ :=
  ⨆ (W : Submodule 𝕜 V) (_ : Module.Finite 𝕜 W) (_ : W ≤ S)
    (_ : ∀ w ∈ W, w ≠ 0 → B w w < 0), (finrank 𝕜 W : ℕ∞)

/-- The negative index of a bilinear form over a linearly ordered field, allowing infinity. -/
def negativeIndex (B : LinearMap.BilinForm 𝕜 V) : ℕ∞ :=
  B.negativeIndexOn ⊤

variable (B : LinearMap.BilinForm 𝕜 V) {S T : Submodule 𝕜 V}

/-- The negative index is the supremum of the dimensions of its finite negative subspaces. -/
theorem negativeIndexOn_def :
    B.negativeIndexOn S =
      ⨆ (W : Submodule 𝕜 V) (_ : Module.Finite 𝕜 W) (_ : W ≤ S)
        (_ : ∀ w ∈ W, w ≠ 0 → B w w < 0), (finrank 𝕜 W : ℕ∞) :=
  (rfl)

/-- The negative index allows every vector as an admissible variation. -/
theorem negativeIndex_def : B.negativeIndex = B.negativeIndexOn ⊤ :=
  (rfl)

/-- An upper bound for the index is exactly an upper bound for every finite negative subspace. -/
theorem negativeIndexOn_le_iff {n : ℕ∞} :
    B.negativeIndexOn S ≤ n ↔
      ∀ (W : Submodule 𝕜 V) [Module.Finite 𝕜 W], W ≤ S →
        (∀ w ∈ W, w ≠ 0 → B w w < 0) → (finrank 𝕜 W : ℕ∞) ≤ n := by
  simp only [negativeIndexOn, iSup_le_iff]

/-- Every finite-dimensional negative subspace supplies a lower bound for the index. -/
theorem finrank_le_negativeIndexOn (W : Submodule 𝕜 V) [Module.Finite 𝕜 W]
    (hWS : W ≤ S) (hW : ∀ w ∈ W, w ≠ 0 → B w w < 0) :
    (finrank 𝕜 W : ℕ∞) ≤ B.negativeIndexOn S :=
  le_iSup_of_le W <| le_iSup_of_le ‹Module.Finite 𝕜 W› <|
    le_iSup_of_le hWS <| le_iSup_of_le hW le_rfl

/-- A linear map from a finite-dimensional space into the admissible submodule, on whose nonzero
vectors the form is negative, bounds the index from below by the dimension of its source. Such a
map is automatically injective. -/
theorem finrank_le_negativeIndexOn_of_linearMap {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    [Module.Finite 𝕜 W] (φ : W →ₗ[𝕜] V) (hS : ∀ w, φ w ∈ S)
    (hneg : ∀ w, w ≠ 0 → B (φ w) (φ w) < 0) :
    (finrank 𝕜 W : ℕ∞) ≤ B.negativeIndexOn S := by
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    by_contra hw0
    have hw' := hneg w hw0
    rw [LinearMap.mem_ker.mp hw, map_zero] at hw'
    exact hw'.false
  rw [← LinearMap.finrank_range_of_inj hinj]
  refine B.finrank_le_negativeIndexOn _ ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact hS w
  · rintro _ ⟨w, rfl⟩ hw0
    exact hneg w fun h0 ↦ hw0 (by rw [h0, map_zero])

/-- A finite lower bound for the index is realized by a negative subspace of that dimension. -/
theorem le_negativeIndexOn_iff {n : ℕ} :
    (n : ℕ∞) ≤ B.negativeIndexOn S ↔
      ∃ W : Submodule 𝕜 V, Module.Finite 𝕜 W ∧ W ≤ S ∧
        (∀ w ∈ W, w ≠ 0 → B w w < 0) ∧ finrank 𝕜 W = n := by
  constructor
  · intro h
    cases n with
    | zero =>
      exact ⟨⊥, inferInstance, bot_le, by simp, by simp⟩
    | succ n =>
      have hlt : (n : ℕ∞) < B.negativeIndexOn S := by
        simpa only [Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff] using h
      simp only [negativeIndexOn_def, lt_iSup_iff] at hlt
      obtain ⟨W, hfin, hWS, hneg, hdim⟩ := hlt
      let := hfin
      obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
        (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hdim))
      have hmap := hv.map' W.subtype (LinearMap.ker_eq_bot.mpr W.subtype_injective)
      let U := Submodule.span 𝕜 (Set.range (W.subtype ∘ v))
      have hUW : U ≤ W := Submodule.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        exact (v i).property)
      exact ⟨U, Module.Finite.span_of_finite 𝕜 (Set.finite_range _), hUW.trans hWS,
        fun w hw ↦ hneg w (hUW hw),
        by simpa [U] using finrank_span_eq_card hmap⟩
  · rintro ⟨W, hfin, hWS, hneg, rfl⟩
    exact B.finrank_le_negativeIndexOn W hWS hneg

/-- The negative index is infinite precisely when negative subspaces have every finite dimension. -/
theorem negativeIndexOn_eq_top_iff :
    B.negativeIndexOn S = ⊤ ↔
      ∀ n : ℕ, ∃ W : Submodule 𝕜 V, Module.Finite 𝕜 W ∧ W ≤ S ∧
        (∀ w ∈ W, w ≠ 0 → B w w < 0) ∧ finrank 𝕜 W = n := by
  simp only [ENat.eq_top_iff_forall_ge, le_negativeIndexOn_iff]

/-- Enlarging the admissible submodule cannot decrease the negative index. -/
theorem negativeIndexOn_mono (hST : S ≤ T) :
    B.negativeIndexOn S ≤ B.negativeIndexOn T := by
  rw [negativeIndexOn_le_iff]
  intro W _ hWS hW
  exact B.finrank_le_negativeIndexOn W (hWS.trans hST) hW

/-- On a finite-dimensional admissible submodule the negative index is at most its dimension. -/
theorem negativeIndexOn_le_finrank [Module.Finite 𝕜 S] :
    B.negativeIndexOn S ≤ finrank 𝕜 S := by
  rw [negativeIndexOn_le_iff]
  intro W _ hWS _
  exact ENat.natCast_le_natCast.mpr (Submodule.finrank_mono hWS)

/-! ### Transport along linear maps -/

section Comp

variable {V' : Type*} [AddCommGroup V'] [Module 𝕜 V']

/-- Pulling a form back along a linear map computes the negative index on the image of the
admissible submodule. -/
theorem negativeIndexOn_comp (f : V' →ₗ[𝕜] V) (S : Submodule 𝕜 V') :
    (B.comp f f).negativeIndexOn S = B.negativeIndexOn (S.map f) := by
  apply le_antisymm
  · rw [negativeIndexOn_le_iff]
    intro W _ hWS hW
    exact B.finrank_le_negativeIndexOn_of_linearMap (f ∘ₗ W.subtype)
      (fun w ↦ ⟨w, hWS w.property, rfl⟩) fun w hw0 ↦ hW w w.property (by simpa using hw0)
  · rw [negativeIndexOn_le_iff]
    intro W _ hWS hW
    -- Lift `W` through the surjection `S → S.map f`.
    obtain ⟨h, hh⟩ := Module.projective_lifting_property (f.submoduleMap S)
      (Submodule.inclusion hWS) (f.submoduleMap_surjective S)
    have hfh (w : W) : f (h w) = w := congr(($hh w : V))
    refine (B.comp f f).finrank_le_negativeIndexOn_of_linearMap (S.subtype ∘ₗ h)
      (fun w ↦ (h w).property) fun w hw0 ↦ ?_
    simpa [hfh] using hW w w.property (by simpa using hw0)

/-- The negative index of a pullback along a linear map is the negative index on its range. -/
theorem negativeIndex_comp (f : V' →ₗ[𝕜] V) :
    (B.comp f f).negativeIndex = B.negativeIndexOn (LinearMap.range f) := by
  rw [negativeIndex, negativeIndexOn_comp, LinearMap.range_eq_map]

/-- Pulling a form back along a linear map cannot increase the negative index. -/
theorem negativeIndex_comp_le (f : V' →ₗ[𝕜] V) :
    (B.comp f f).negativeIndex ≤ B.negativeIndex := by
  rw [negativeIndex_comp]
  exact B.negativeIndexOn_mono le_top

/-- The negative index is invariant under linear isomorphisms. -/
@[simp]
theorem negativeIndex_congr (e : V ≃ₗ[𝕜] V') :
    (LinearMap.BilinForm.congr e B).negativeIndex = B.negativeIndex := by
  have h : LinearMap.BilinForm.congr e B = B.comp e.symm e.symm := by
    ext
    simp [LinearMap.BilinForm.congr_apply]
  rw [h, negativeIndex_comp, LinearEquiv.range, negativeIndex]

end Comp

/-- The negative index of the restriction of a form to a submodule is its negative index on that
submodule. -/
@[simp]
theorem negativeIndex_restrict : (B.restrict S).negativeIndex = B.negativeIndexOn S := by
  have h : B.restrict S = B.comp S.subtype S.subtype := by
    ext
    simp
  rw [h, negativeIndex_comp, Submodule.range_subtype]

variable [IsStrictOrderedRing 𝕜]

/-- Scaling a form by a positive constant does not change its negative index. -/
@[simp]
theorem negativeIndexOn_smul_of_pos {a : 𝕜} (ha : 0 < a) :
    (a • B).negativeIndexOn S = B.negativeIndexOn S := by
  have key (w : V) : (a • B) w w < 0 ↔ B w w < 0 := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact ⟨fun h ↦ neg_of_mul_neg_right h ha.le, mul_neg_of_pos_of_neg ha⟩
  simp only [negativeIndexOn_def, key]

/-- Scaling a form by a positive constant does not change its negative index. -/
@[simp]
theorem negativeIndex_smul_of_pos {a : 𝕜} (ha : 0 < a) :
    (a • B).negativeIndex = B.negativeIndex :=
  negativeIndexOn_smul_of_pos B ha

/-- The negative index vanishes precisely when the diagonal is nonnegative. -/
theorem negativeIndexOn_eq_zero_iff :
    B.negativeIndexOn S = 0 ↔ ∀ v ∈ S, 0 ≤ B v v := by
  constructor
  · intro h v hv
    by_contra hn
    have hneg : B v v < 0 := lt_of_not_ge hn
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hneg
    have hspan : ∀ w ∈ (𝕜 ∙ v), w ≠ 0 → B w w < 0 := by
      intro w hw hw0
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have ha : a ≠ 0 := by
        rintro rfl
        simp at hw0
      rw [smul_left, smul_right, ← mul_assoc]
      exact mul_neg_of_pos_of_neg (mul_self_pos.mpr ha) hneg
    have hle := B.finrank_le_negativeIndexOn (𝕜 ∙ v)
      ((Submodule.span_singleton_le_iff_mem v S).mpr hv) hspan
    rw [finrank_span_singleton hv0, h] at hle
    simp at hle
  · intro h
    apply le_antisymm _ bot_le
    rw [negativeIndexOn_le_iff]
    intro W _ hWS hW
    have hbot : W = ⊥ := by
      apply (Submodule.eq_bot_iff W).mpr
      intro w hw
      by_contra hw0
      exact (not_lt_of_ge (h w (hWS hw))) (hW w hw hw0)
    simp [hbot]

/-- The negative index vanishes precisely when the form is nonnegative on every vector. -/
theorem negativeIndex_eq_zero_iff :
    B.negativeIndex = 0 ↔ ∀ v, 0 ≤ B v v := by
  simp [negativeIndex, negativeIndexOn_eq_zero_iff]

/-- The negative index commutes with directed unions of admissible submodules. -/
theorem negativeIndexOn_iSup_of_directed {ι : Sort*} (S : ι → Submodule 𝕜 V)
    (hS : Directed (· ≤ ·) S) :
    B.negativeIndexOn (⨆ i, S i) = ⨆ i, B.negativeIndexOn (S i) := by
  cases isEmpty_or_nonempty ι
  · simp [negativeIndexOn_eq_zero_iff]
  apply le_antisymm
  · rw [negativeIndexOn_le_iff]
    intro W _ hW hneg
    have hcompact := (Submodule.fg_iff_compact W).mp
      (Module.Finite.iff_fg.mp ‹Module.Finite 𝕜 W›)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hcompact _ _ (Set.range_nonempty S) hS.directedOn_range
      isLUB_iSup hW
    exact le_iSup_of_le n (B.finrank_le_negativeIndexOn W hn hneg)
  · exact iSup_le fun n ↦ B.negativeIndexOn_mono (le_iSup S n)

/-- Negativity on a submodule is positive definiteness of the restricted negative quadratic form. -/
theorem posDef_restrict_neg_toQuadraticMap_iff (W : Submodule 𝕜 V) :
    ((-B.toQuadraticMap).restrict W).PosDef ↔ ∀ w ∈ W, w ≠ 0 → B w w < 0 := by
  simp only [QuadraticMap.PosDef, QuadraticMap.restrict_apply, _root_.neg_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, neg_pos, Subtype.forall,
    ne_eq, Submodule.mk_eq_zero]

/-- In finite dimension the extended negative index is the usual negative index of inertia. -/
theorem negativeIndex_eq_sigNeg [Module.Finite 𝕜 V] :
    B.negativeIndex = (sigNeg B.toQuadraticMap : ℕ∞) := by
  apply le_antisymm
  · rw [negativeIndex, negativeIndexOn_le_iff]
    intro W _ _ hW
    exact ENat.natCast_le_natCast.mpr
      (le_sigNeg_of_negDef B.toQuadraticMap ((B.posDef_restrict_neg_toQuadraticMap_iff W).mpr hW))
  · obtain ⟨W, hW, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef B.toQuadraticMap
    rw [← hW]
    exact B.finrank_le_negativeIndexOn W le_top
      ((B.posDef_restrict_neg_toQuadraticMap_iff W).mp hneg)

/-- On a finite-dimensional admissible submodule the negative index is the negative index of
inertia of the restricted form; in particular it is finite. -/
theorem negativeIndexOn_eq_sigNeg_restrict [Module.Finite 𝕜 S] :
    B.negativeIndexOn S = (sigNeg (B.restrict S).toQuadraticMap : ℕ∞) := by
  rw [← negativeIndex_restrict, negativeIndex_eq_sigNeg]

/-! ### Orthogonal splittings with a nonnegative summand -/

section Splitting

variable {A C : Submodule 𝕜 V}

/-- **Index reduction.** If `C` is orthogonal to `A` on both sides and the form is nonnegative on
`C`, then the negative index on `A ⊔ C` is the negative index on `A`. -/
theorem negativeIndexOn_sup_eq_left (hAC : ∀ a ∈ A, ∀ c ∈ C, B a c = 0)
    (hCA : ∀ c ∈ C, ∀ a ∈ A, B c a = 0) (hC : ∀ c ∈ C, 0 ≤ B c c) :
    B.negativeIndexOn (A ⊔ C) = B.negativeIndexOn A := by
  refine le_antisymm ?_ (B.negativeIndexOn_mono le_sup_left)
  rw [negativeIndexOn_le_iff]
  intro W _ hW hneg
  -- Split every vector of `W` linearly as `a + c`, lifting `W` through `A × C → A ⊔ C`.
  let p : (A × C) →ₗ[𝕜] V := A.subtype.coprod C.subtype
  have hp : LinearMap.range p = A ⊔ C := by
    simp [p, LinearMap.range_coprod]
  obtain ⟨h, hh⟩ := Module.projective_lifting_property p.rangeRestrict
    (Submodule.inclusion (hW.trans hp.ge)) p.surjective_rangeRestrict
  have hsplit (w : W) : ((h w).fst : V) + (h w).snd = w := by
    simpa [p] using congr(($hh w : V))
  let φ : W →ₗ[𝕜] V := A.subtype ∘ₗ LinearMap.fst 𝕜 A C ∘ₗ h
  have hφ (w : W) : φ w = (h w).fst := rfl
  -- The `A`-component of `w` is at least as negative as `w`.
  have hle (w : W) : B (φ w) (φ w) ≤ B w w := by
    rw [← hsplit w, hφ]
    simp only [map_add, LinearMap.add_apply, hAC _ (h w).fst.property _ (h w).snd.property,
      hCA _ (h w).snd.property _ (h w).fst.property, add_zero, zero_add]
    exact le_add_of_nonneg_right (hC _ (h w).snd.property)
  exact B.finrank_le_negativeIndexOn_of_linearMap φ (fun w ↦ (h w).fst.property)
    fun w hw0 ↦ (hle w).trans_lt (hneg w w.property (by simpa using hw0))

end Splitting

section Isolated

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] {q : LinearMap.BilinForm K M}

/-- **Shearing a negative definite subspace.** Let `q` be symmetric and negative definite on `N`,
let `n ∈ N` be nonzero, and let `p ∉ N` be `q`-orthogonal to `N`. For small `t > 0`, the image of
`N` under `x ↦ x + t q (n, x) p` is a subspace of the same dimension, other than `N`, on which `q`
is negative definite. -/
private theorem exists_ne_negDef_finrank_eq_of_isSymm (hq : q.IsSymm) {N : Submodule K M}
    (hN : ∀ v ∈ N, v ≠ 0 → q v v < 0) {n p : M} (hn : n ∈ N) (hn0 : n ≠ 0) (hp : p ∉ N)
    (hxp : ∀ x ∈ N, q x p = 0) :
    ∃ W : Submodule K M, W ≠ N ∧ (∀ v ∈ W, v ≠ 0 → q v v < 0) ∧ finrank K W = finrank K N := by
  have hnn : q n n < 0 := hN n hn hn0
  -- Cauchy–Schwarz for the positive semidefinite form `-q` on `N`.
  have hcs {x : M} (hx : x ∈ N) : q n x ^ 2 ≤ q n n * q x x := by
    have hs (y : N) : 0 ≤ (-q).restrict N y y := by
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      · simpa using (hN y y.property (by simpa using hy)).le
    simpa using apply_sq_le_of_symm _ hs (isSymm_iff.mp (hq.neg.restrict N)) ⟨n, hn⟩ ⟨x, hx⟩
  set c := |q p p|
  have hc : 0 ≤ c * -q n n := mul_nonneg (abs_nonneg _) (by linarith)
  set t := (1 + c * -q n n)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  have ht' : t * (1 + c * -q n n) = 1 := inv_mul_cancel₀ (by linarith)
  -- The shear is the transvection of the functional `t q (n, ·)`, which vanishes at `p`.
  have h0 : (t • q n) p = 0 := by simp [hxp n hn]
  let T : M ≃ₗ[K] M := LinearEquiv.transvection h0
  have hT (x : M) : T x = x + (t * q n x) • p := LinearEquiv.transvection.apply h0 x
  refine ⟨N.map T.toLinearMap, fun h ↦ hp ?_, ?_, T.finrank_map_eq N⟩
  · -- `T n - n` is a nonzero multiple of `p`, so `T n` is not in `N`.
    have hTn : T n ∈ N := h ▸ Submodule.mem_map_of_mem hn
    have hmem : (t * q n n) • p ∈ N := by simpa [hT] using N.sub_mem hTn hn
    exact (N.smul_mem_iff (mul_ne_zero ht.ne' hnn.ne)).mp hmem
  · rintro _ ⟨x, hx, rfl⟩ hTx
    rw [LinearEquiv.coe_toLinearMap] at hTx ⊢
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hTx
    have hxx : q x x < 0 := hN x hx hx0
    have hpx : q p x = 0 := by rw [hq.eq p x]; exact hxp x hx
    have hexp : q (T x) (T x) = q x x + (t * q n x) ^ 2 * q p p := by
      simp only [hT, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hxp x hx, hpx]
      ring
    rw [hexp]
    -- `(t q (n, x))² q (p, p) ≤ t² |q (p, p)| (-q (n, n)) (-q (x, x)) < -q (x, x)`.
    have h₁ : (t * q n x) ^ 2 * q p p ≤ t ^ 2 * (c * -q n n) * -q x x := by
      have := mul_le_mul_of_nonneg_left (hcs hx) (mul_nonneg (sq_nonneg t) (abs_nonneg (q p p)))
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (q p p)) (sq_nonneg (t * q n x))]
    have h₂ : t ^ 2 * (c * -q n n) < 1 := by nlinarith
    nlinarith

/-- **Negative definite subspaces are not unique in their dimension.** If a bilinear form `q` is
negative definite on a subspace `N` which is neither `0` nor the whole space, then `q` is negative
definite on another subspace of the same dimension. The dimension is `finrank`, so for `N` of
infinite dimension the statement only says that the other subspace has `finrank` equal to `0`,
which the subspace `0` satisfies. -/
theorem exists_ne_negDef_finrank_eq {N : Submodule K M} (hN : ∀ v ∈ N, v ≠ 0 → q v v < 0)
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    ∃ W : Submodule K M, W ≠ N ∧ (∀ v ∈ W, v ≠ 0 → q v v < 0) ∧ finrank K W = finrank K N := by
  by_cases hfin : FiniteDimensional K N
  swap
  · exact ⟨⊥, hbot.symm, by simp +contextual,
      by rw [finrank_bot, finrank_of_infinite_dimensional hfin]⟩
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨p, hp⟩ : ∃ p, p ∉ N := by simpa [Submodule.eq_top_iff'] using htop
  -- The quadratic form `Q x = q x x` is anisotropic on `N`, hence nondegenerate there.
  set Q := q.toQuadraticMap
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hani : (Q.restrict N).Anisotropic := fun x hx ↦ by
    by_contra hx0
    exact (hN x x.property (by simpa using hx0)).ne hx
  have hQ (v : M) : Q.polarBilin v v = 2 * q v v := by
    simp [Q, LinearMap.BilinMap.polarBilin_toQuadraticMap, two_mul]
  -- So `N` has a polar-orthogonal complement; the component of `p` in it is not in `N`.
  obtain ⟨m, p, hm, hp', rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    hani.nondegenerate.isCompl_orthogonal.codisjoint p
  obtain ⟨W, hW, hWneg, hWr⟩ := exists_ne_negDef_finrank_eq_of_isSymm Q.isSymm_polarBilin
    (fun v hv hv0 ↦ by linarith [hQ v, hN v hv hv0]) hn hn0 (fun h ↦ hp (N.add_mem hm h)) hp'
  exact ⟨W, hW, fun v hv hv0 ↦ by linarith [hQ v, hWneg v hv hv0], hWr⟩

end Isolated

end LinearMap.BilinForm
