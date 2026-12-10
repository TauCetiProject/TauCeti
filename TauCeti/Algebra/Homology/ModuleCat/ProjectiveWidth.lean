/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Truncation
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.StablyFree.Prod

/-!
# Finitely generated projective models of bounded width

Let `K` be a bounded chain complex of finitely generated projective modules over a ring `R`, and
let `k` and `l` be integers. Then `K` is homotopy equivalent to a complex
`0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of finitely generated projective modules if and only if `K` is exact in
degrees `< k` and the dual complex `Hom(K, R)` is exact in degrees `> l`. The ring need not be
commutative, and `k ≤ l` is not needed: for `l < k` both conditions say that `K` is contractible.
One-sidedly, `K` is exact in degrees `< k` if and only if it is homotopy equivalent to a bounded
complex of finitely generated projective modules which vanishes in degrees `< k`.

The lower end of `K` is cut off by `ChainComplex.exists_homotopyEquiv_of_exactAt_lt`. For the
upper end, exactness of `Hom(K, R)` in degree `j` says that every linear form on `Kⱼ` killed by the
differential from `Kⱼ₊₁` factors through the differential to `Kⱼ₋₁`. So if the cokernel `Qⱼ` of
`Kⱼ₊₁ ⟶ Kⱼ` is finitely generated projective, every linear form on `Qⱼ` extends along the induced
map `Qⱼ ⟶ Kⱼ₋₁`, which therefore has a left inverse
(`LinearMap.exists_leftInverse_of_surjective_comp`). Hence `K` is exact in degree `j`, and `Qⱼ₋₁`
is a direct summand of `Kⱼ₋₁`. By descending induction from the top of `K`, the complex `K` is
exact in degrees `> l` and `Qₗ` is finitely generated projective
(`ChainComplex.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj`), so
`ChainComplex.exists_homotopyEquiv_of_exactAt_gt` cuts off the upper end.

If the terms of `K` are finitely generated and stably free, for instance finitely generated free,
then the same criteria give models with finitely generated stably free terms. The truncations keep
the terms of `K` away from the cuts and put the cycles `Zₖ` and the opcycles `Qₗ` at the cuts, and
these are stably free since they are built from the terms of `K` by split short exact sequences.
The terms of the model cannot be made free in general.

## Main results

* `ChainComplex.exists_homotopyEquiv_finite_projective_iff_exactAt_lt`: a bounded complex of
  finitely generated projective modules is exact in degrees `< k` if and only if it is homotopy
  equivalent to such a complex which vanishes in degrees `< k`.
* `ChainComplex.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj`: a complex
  bounded above, with finitely generated projective terms in degrees `≥ l`, whose dual is exact in
  degrees `> l` is exact in degrees `> l`, and its opcycles in degree `l` are finitely generated
  projective.
* `ChainComplex.exists_homotopyEquiv_finite_projective_iff`: it is homotopy equivalent to such a
  complex concentrated in degrees `[k, l]` if and only if it is exact in degrees `< k` and its dual
  is exact in degrees `> l`.
* `ChainComplex.finite_isStablyFree_cycles_of_exactAt_lt` and
  `ChainComplex.isStablyFree_opcycles_of_exactAt_linearYonedaObj`: the cycles below an exact end,
  and the opcycles of a complex whose dual is exact above `l`, are stably free when the terms are
  finitely generated and stably free.
* `ChainComplex.exists_homotopyEquiv_finite_isStablyFree_iff_exactAt_lt` and
  `ChainComplex.exists_homotopyEquiv_finite_isStablyFree_iff`: the one-sided and the bounded width
  criteria for complexes of finitely generated stably free modules, with stably free models.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of rings*,
  arXiv:2009.07225v4, Lemma 1.1.6 and Remarks 1.1.7–1.1.8.
* @sqrt-of-2, [Tau Ceti PR #44576](https://github.com/TauCetiProject/TauCeti/pull/44576): the
  one-sided statement is adapted from it.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace ChainComplex

variable {R : Type u} [Ring R]

/-- If the opcycles `Qⱼ` of `K` are finitely generated projective and `Hom(K, R)` is exact in
degree `j`, then the map `Qⱼ ⟶ Kⱼ₋₁` induced by the differential is a split monomorphism. -/
private lemma isSplitMono_fromOpcycles (K : ChainComplex (ModuleCat.{u} R) ℤ) (j : ℤ)
    [Module.Finite R (K.opcycles j)] [Module.Projective R (K.opcycles j)]
    (hK : (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt j) :
    IsSplitMono (K.fromOpcycles j (j - 1)) := by
  rw [K.exactAt_linearYonedaObj_iff ℤ _ (sub_add_cancel j 1) rfl] at hK
  -- Every linear form on `Qⱼ` extends along `Qⱼ ⟶ Kⱼ₋₁`: it is a form on `Kⱼ` killed by the
  -- differential from `Kⱼ₊₁`, so it factors through the differential to `Kⱼ₋₁`.
  obtain ⟨g, hg⟩ := (K.fromOpcycles j (j - 1)).hom.exists_leftInverse_of_surjective_comp
    fun φ ↦ by
      let φ' : K.opcycles j ⟶ ModuleCat.of R R := ModuleCat.ofHom φ
      obtain ⟨ψ, hψ⟩ := hK (K.pOpcycles j ≫ φ') (by simp)
      rw [← K.p_fromOpcycles j (j - 1), Category.assoc, cancel_epi] at hψ
      -- `(f ≫ g).hom` is `g.hom ∘ₗ f.hom` and `φ'.hom` is `φ` by definition
      -- (`ModuleCat.hom_comp`, `ModuleCat.hom_ofHom`).
      exact ⟨ψ.hom, congrArg ModuleCat.Hom.hom hψ⟩
  exact ⟨⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩⟩

/-- One step of the descending induction: if the opcycles `Qⱼ` of `K` and the term `Kⱼ₋₁` are
finitely generated projective and `Hom(K, R)` is exact in degree `j`, then `K` is exact in degree
`j` and `Qⱼ₋₁` is finitely generated projective. -/
private lemma exactAt_and_finite_projective_opcycles_sub_one
    (K : ChainComplex (ModuleCat.{u} R) ℤ) (j : ℤ) [Module.Finite R (K.opcycles j)]
    [Module.Projective R (K.opcycles j)] [Module.Finite R (K.X (j - 1))]
    [Module.Projective R (K.X (j - 1))]
    (hK : (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt j) :
    K.ExactAt j ∧ Module.Finite R (K.opcycles (j - 1)) ∧
      Module.Projective R (K.opcycles (j - 1)) := by
  have := K.isSplitMono_fromOpcycles j hK
  have hj : K.ExactAt j := by
    rw [exactAt_iff_isZero_homology]
    exact IsZero.of_mono_eq_zero (K.homologyι j)
      ((cancel_mono (K.fromOpcycles j (j - 1))).1 (by simp))
  have hS := K.shortExact_mk_fromOpcycles_pOpcycles j (j - 1) (by simp) hj
  -- The sequence `0 ⟶ Qⱼ ⟶ Kⱼ₋₁ ⟶ Qⱼ₋₁ ⟶ 0` splits, so `Qⱼ₋₁` is a retract of `Kⱼ₋₁`.
  let σ := ShortComplex.Splitting.ofExactOfRetraction _ hS.exact (retraction _)
    (IsSplitMono.id _) hS.epi_g
  let r : Retract (K.opcycles (j - 1)) (K.X (j - 1)) := ⟨σ.s, _, σ.s_g⟩
  exact ⟨hj, r.moduleFinite, r.moduleProjective⟩

/-- **The upper end from the dual.** Let `K` be a complex of modules which vanishes above `b` and
whose terms in degrees `≥ l` are finitely generated projective. If the dual complex `Hom(K, R)` is
exact in degrees `> l`, then `K` is exact in degrees `> l` and its opcycles `K.opcycles l`, the
cokernel of the differential into degree `l`, are finitely generated projective. -/
theorem exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj
    (K : ChainComplex (ModuleCat.{u} R) ℤ) {b : ℤ} (hb : ∀ i, b < i → IsZero (K.X i)) (l : ℤ)
    (hP : ∀ i, l ≤ i → Module.Finite R (K.X i) ∧ Module.Projective R (K.X i))
    (hK : ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i) :
    (∀ i, l < i → K.ExactAt i) ∧ Module.Finite R (K.opcycles l) ∧
      Module.Projective R (K.opcycles l) := by
  -- Descending induction on `j ≥ l`, starting from `max b l`, above which `K` vanishes.
  suffices ∀ j ≤ max b l, l ≤ j → (∀ i, j < i → K.ExactAt i) ∧
      Module.Finite R (K.opcycles j) ∧ Module.Projective R (K.opcycles j) from
    this l (le_max_right _ _) le_rfl
  intro j hj
  induction j, hj using Int.leInductionDown with
  | base =>
    intro _
    obtain ⟨_, _⟩ := hP (max b l) (le_max_right _ _)
    have := K.isIso_pOpcycles (max b l + 1) (max b l) (by simp)
      ((hb _ (by lia)).eq_of_src _ _)
    let r : Retract (K.opcycles (max b l)) (K.X (max b l)) := .ofIso (asIso (K.pOpcycles _)).symm
    exact ⟨fun i hi ↦ .of_isZero (hb i (by lia)), r.moduleFinite, r.moduleProjective⟩
  | pred j _ ih =>
    intro hl
    obtain ⟨hex, _, _⟩ := ih (by lia)
    obtain ⟨_, _⟩ := hP (j - 1) hl
    obtain ⟨hj', h⟩ := K.exactAt_and_finite_projective_opcycles_sub_one j (hK j (by lia))
    refine ⟨fun i hi ↦ ?_, h⟩
    obtain rfl | hi := (show j ≤ i by lia).eq_or_lt
    · exact hj'
    · exact hex i hi

/-- **Finitely generated projective models vanishing below `k`.** A bounded complex `K` of finitely
generated projective modules is exact in degrees `< k` if and only if it is homotopy equivalent to
a complex of finitely generated projective modules which vanishes in degrees `< k` and above the
upper bound `b` of `K`. -/
theorem exists_homotopyEquiv_finite_projective_iff_exactAt_lt
    (K : ChainComplex (ModuleCat.{v} R) ℤ) [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) (k : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{v} R) ℤ, (∀ i, i < k ∨ b < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔ ∀ i < k, K.ExactAt i := by
  refine ⟨fun ⟨L, hL, _, ⟨e⟩⟩ i hi ↦ (exactAt_iff_of_quasiIsoAt e.hom i).1
    (.of_isZero (hL i (.inl hi))), fun hk ↦ ?_⟩
  obtain ⟨L, hL, hLK, -, -, ⟨e⟩⟩ :=
    K.exists_homotopyEquiv_of_exactAt_lt k ha hk fun i _ ↦ inferInstance
  exact ⟨L, fun i hi ↦ hi.elim (hL i) fun hi ↦ (hb i hi).of_mono (hLK i).some.i,
    fun i ↦ ⟨(hLK i).some.moduleFinite, (hLK i).some.moduleProjective⟩, ⟨e⟩⟩

/-- **Finitely generated projective models of bounded width.** A bounded complex `K` of finitely
generated projective modules is homotopy equivalent to a complex `0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of finitely
generated projective modules if and only if `K` is exact in degrees `< k` and the dual complex
`Hom(K, R)` is exact in degrees `> l`. -/
theorem exists_homotopyEquiv_finite_projective_iff (K : ChainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] {a b : ℤ}
    (ha : ∀ i < a, IsZero (K.X i)) (hb : ∀ i, b < i → IsZero (K.X i)) (k l : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧
        ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i := by
  constructor
  · rintro ⟨L, hL, -, ⟨e⟩⟩
    refine ⟨fun i hi ↦ (exactAt_iff_of_quasiIsoAt e.hom i).1 (.of_isZero (hL i (.inl hi))),
      fun i hi ↦ ?_⟩
    -- `Hom(-, R)` takes `e` to a homotopy equivalence of the duals, and the dual of `L` vanishes
    -- in degree `i` since `L` does.
    have h := exactAt_iff_of_quasiIsoAt (e.linearYonedaFunctorMap ℤ (ModuleCat.of R R)).hom i
    simp only [TauCeti.ChainComplex.linearYonedaFunctor_obj] at h
    refine h.2 (.of_isZero ?_)
    rw [linearYonedaObj_X]
    exact Functor.map_isZero _ (hL i (.inr hi)).op
  · rintro ⟨hk, hl⟩
    obtain ⟨hex, -, _⟩ := K.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj
      hb l (fun i _ ↦ ⟨inferInstance, inferInstance⟩) hl
    obtain ⟨P, hP, hPK, -, -, ⟨eP⟩⟩ :=
      K.exists_homotopyEquiv_of_exactAt_gt l hex fun i _ ↦ inferInstance
    have (i : ℤ) : Module.Finite R (P.X i) := (hPK i).some.moduleFinite
    have (i : ℤ) : Module.Projective R (P.X i) := (hPK i).some.moduleProjective
    obtain ⟨L, hL, hLP, -, -, ⟨eL⟩⟩ := P.exists_homotopyEquiv_of_exactAt_lt k
      (fun i hi ↦ (ha i hi).of_mono (hPK i).some.i)
      (fun i hi ↦ (exactAt_iff_of_quasiIsoAt eP.hom i).2 (hk i hi)) fun i _ ↦ inferInstance
    exact ⟨L, fun i hi ↦ hi.elim (hL i) fun hi ↦ (hP i hi).of_mono (hLP i).some.i,
      fun i ↦ ⟨(hLP i).some.moduleFinite, (hLP i).some.moduleProjective⟩, ⟨eL.trans eP⟩⟩

/-! ### Stably free models

If the terms of `K` are finitely generated and stably free, for instance finitely generated free,
then the models above can be chosen with finitely generated stably free terms. Cutting off an exact
end keeps the terms away from the cut, and puts in degree `k` the cycles `Zₖ` of `K`, respectively
in degree `l` the opcycles `Qₗ`. Along the split short exact sequences `0 ⟶ Zⱼ₊₁ ⟶ Kⱼ₊₁ ⟶ Zⱼ ⟶ 0`
and `0 ⟶ Qⱼ ⟶ Kⱼ₋₁ ⟶ Qⱼ₋₁ ⟶ 0` these stay stably free (`Module.IsStablyFree.of_exact_left` and
`Module.IsStablyFree.of_exact_right`). In general they cannot be made free: if `P × Rⁿ ≃ Rᵐ`, the
projection `Rᵐ ⟶ Rⁿ` placed in degrees `1` and `0` is a complex of finitely generated free modules
which is exact in degree `0`, and every model concentrated in degree `1` has its homology `P` there.
-/

section StablyFree

open Module

/-- A module isomorphic to a finitely generated stably free module is finitely generated and stably
free. -/
private lemma finite_isStablyFree_of_iso {M N : ModuleCat.{v} R} (e : M ≅ N)
    (h : Module.Finite R N ∧ IsStablyFree R N) : Module.Finite R M ∧ IsStablyFree R M :=
  have := h.1
  have := h.2
  ⟨.equiv e.symm.toLinearEquiv, .equiv e.symm.toLinearEquiv⟩

/-- A zero module is finitely generated and stably free. -/
private lemma finite_isStablyFree_of_isZero {M : ModuleCat.{v} R} (h : IsZero M) :
    Module.Finite R M ∧ IsStablyFree R M :=
  have := ModuleCat.subsingleton_of_isZero h
  ⟨inferInstance, inferInstance⟩

/-- **Stably free cycles above an exact lower end.** If `K` vanishes below `a`, is exact in degrees
`< k` and has finitely generated stably free terms in degrees `≤ k`, then its cycles in degree `k`
are finitely generated and stably free. -/
theorem finite_isStablyFree_cycles_of_exactAt_lt (K : ChainComplex (ModuleCat.{v} R) ℤ) {a : ℤ}
    (ha : ∀ i < a, IsZero (K.X i)) (k : ℤ) (hK : ∀ i < k, K.ExactAt i)
    (hP : ∀ i ≤ k, Module.Finite R (K.X i) ∧ IsStablyFree R (K.X i)) :
    Module.Finite R (K.cycles k) ∧ IsStablyFree R (K.cycles k) := by
  -- Ascending induction on `j ≤ k`, starting from `min (a - 1) k`, below which `K` vanishes.
  suffices ∀ j, min (a - 1) k ≤ j → j ≤ k →
      Module.Finite R (K.cycles j) ∧ IsStablyFree R (K.cycles j) from
    this k (min_le_right _ _) le_rfl
  intro j hj
  induction j, hj using Int.leInduction with
  | base => exact fun _ ↦ finite_isStablyFree_of_isZero ((ha _ (by lia)).of_mono (K.iCycles _))
  | succ j _ ih =>
    intro hjk
    obtain ⟨_, _⟩ := ih (by lia)
    obtain ⟨_, _⟩ := hP (j + 1) hjk
    -- The sequence `0 ⟶ Zⱼ₊₁ ⟶ Kⱼ₊₁ ⟶ Zⱼ ⟶ 0` is exact, and it splits since `Zⱼ` is projective.
    have hS := K.shortExact_mk_iCycles_toCycles (j + 1) j (by simp) (hK j (by lia))
    let r : Retract (K.cycles (j + 1)) (K.X (j + 1)) :=
      ⟨K.iCycles _, hS.splittingOfProjective.r, hS.splittingOfProjective.f_r⟩
    exact ⟨r.moduleFinite, .of_exact_left hS.moduleCat_injective_f hS.moduleCat_surjective_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)⟩

/-- **Stably free opcycles from the dual.** Let `K` be a complex of modules which vanishes above `b`
and whose terms in degrees `≥ l` are finitely generated and stably free. If the dual complex
`Hom(K, R)` is exact in degrees `> l`, then the opcycles `K.opcycles l`, the cokernel of the
differential into degree `l`, are stably free. They are finitely generated by
`ChainComplex.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj`. -/
theorem isStablyFree_opcycles_of_exactAt_linearYonedaObj
    (K : ChainComplex (ModuleCat.{u} R) ℤ) {b : ℤ} (hb : ∀ i, b < i → IsZero (K.X i)) (l : ℤ)
    (hP : ∀ i, l ≤ i → Module.Finite R (K.X i) ∧ IsStablyFree R (K.X i))
    (hK : ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i) :
    IsStablyFree R (K.opcycles l) := by
  -- For every `j ≥ l`, `K` is exact above `j` and `Qⱼ` is finitely generated projective.
  have hQ (j : ℤ) (hj : l ≤ j) :=
    K.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj hb j
      (fun i hi ↦ have := (hP i (by lia)).2; ⟨(hP i (by lia)).1, inferInstance⟩)
      fun i hi ↦ hK i (by lia)
  -- Descending induction on `j ≥ l`, starting from `max b l`, above which `K` vanishes.
  suffices ∀ j ≤ max b l, l ≤ j → IsStablyFree R (K.opcycles j) from
    this l (le_max_right _ _) le_rfl
  intro j hj
  induction j, hj using Int.leInductionDown with
  | base =>
    intro _
    have := (hP (max b l) (le_max_right _ _)).2
    have := K.isIso_pOpcycles (max b l + 1) (max b l) (by simp)
      ((hb _ (by lia)).eq_of_src _ _)
    exact .equiv (asIso (K.pOpcycles _)).toLinearEquiv
  | pred j _ ih =>
    intro hl
    have := ih (by lia)
    have := (hQ j (by lia)).2.1
    obtain ⟨-, _, _⟩ := hQ (j - 1) hl
    have := (hP (j - 1) hl).2
    -- The sequence `0 ⟶ Qⱼ ⟶ Kⱼ₋₁ ⟶ Qⱼ₋₁ ⟶ 0` is exact, and `Qⱼ₋₁` is projective.
    have hS := K.shortExact_mk_fromOpcycles_pOpcycles j (j - 1) (by simp)
      ((hQ (j - 1) hl).1 j (by lia))
    exact .of_exact_right hS.moduleCat_injective_f hS.moduleCat_surjective_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)

/-- **Finitely generated stably free models vanishing below `k`.** A bounded complex `K` of finitely
generated stably free modules is exact in degrees `< k` if and only if it is homotopy equivalent to
a complex of finitely generated stably free modules which vanishes in degrees `< k` and above the
upper bound `b` of `K`. -/
theorem exists_homotopyEquiv_finite_isStablyFree_iff_exactAt_lt
    (K : ChainComplex (ModuleCat.{v} R) ℤ) [∀ i, Module.Finite R (K.X i)]
    [∀ i, IsStablyFree R (K.X i)] {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) (k : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{v} R) ℤ, (∀ i, i < k ∨ b < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ IsStablyFree R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔ ∀ i < k, K.ExactAt i := by
  refine ⟨fun ⟨L, hL, hLK, e⟩ ↦ (K.exists_homotopyEquiv_finite_projective_iff_exactAt_lt ha hb k).1
    ⟨L, hL, fun i ↦ have := (hLK i).2; ⟨(hLK i).1, inferInstance⟩, e⟩, fun hk ↦ ?_⟩
  obtain ⟨L, hL, hLK, hLK', ⟨eZ⟩, ⟨e⟩⟩ :=
    K.exists_homotopyEquiv_of_exactAt_lt k ha hk fun i _ ↦ inferInstance
  refine ⟨L, fun i hi ↦ hi.elim (hL i) fun hi ↦ (hb i hi).of_mono (hLK i).some.i,
    fun i ↦ ?_, ⟨e⟩⟩
  obtain hi | rfl | hi := lt_trichotomy i k
  · exact finite_isStablyFree_of_isZero (hL i hi)
  · exact finite_isStablyFree_of_iso eZ
      (K.finite_isStablyFree_cycles_of_exactAt_lt ha i hk fun _ _ ↦ ⟨inferInstance, inferInstance⟩)
  · exact finite_isStablyFree_of_iso (hLK' i hi).some ⟨inferInstance, inferInstance⟩

/-- **Finitely generated stably free models of bounded width.** A bounded complex `K` of finitely
generated stably free modules, for instance of finitely generated free modules, is homotopy
equivalent to a complex `0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of finitely generated stably free modules if and
only if `K` is exact in degrees `< k` and the dual complex `Hom(K, R)` is exact in degrees `> l`. -/
theorem exists_homotopyEquiv_finite_isStablyFree_iff (K : ChainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Module.Finite R (K.X i)] [∀ i, IsStablyFree R (K.X i)] {a b : ℤ}
    (ha : ∀ i < a, IsZero (K.X i)) (hb : ∀ i, b < i → IsZero (K.X i)) (k l : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ IsStablyFree R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧
        ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i := by
  refine ⟨fun ⟨L, hL, hLK, e⟩ ↦ (K.exists_homotopyEquiv_finite_projective_iff ha hb k l).1
    ⟨L, hL, fun i ↦ have := (hLK i).2; ⟨(hLK i).1, inferInstance⟩, e⟩, fun ⟨hk, hl⟩ ↦ ?_⟩
  have hK (i : ℤ) : Module.Finite R (K.X i) ∧ IsStablyFree R (K.X i) :=
    ⟨inferInstance, inferInstance⟩
  -- Cut off the upper end: `P` has the terms of `K` below `l` and `Qₗ` in degree `l`.
  obtain ⟨hex, _, _⟩ := K.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj
    hb l (fun i _ ↦ ⟨inferInstance, inferInstance⟩) hl
  obtain ⟨P, hP, hPK, hPK', ⟨eQ⟩, ⟨eP⟩⟩ :=
    K.exists_homotopyEquiv_of_exactAt_gt l hex fun i _ ↦ inferInstance
  have hPfs (i : ℤ) : Module.Finite R (P.X i) ∧ IsStablyFree R (P.X i) := by
    obtain hi | rfl | hi := lt_trichotomy i l
    · exact finite_isStablyFree_of_iso (hPK' i hi).some (hK i)
    · exact finite_isStablyFree_of_iso eQ
        ⟨inferInstance, K.isStablyFree_opcycles_of_exactAt_linearYonedaObj hb i (fun j _ ↦ hK j) hl⟩
    · exact finite_isStablyFree_of_isZero (hP i hi)
  have (i : ℤ) : Module.Finite R (P.X i) := (hPfs i).1
  have (i : ℤ) : IsStablyFree R (P.X i) := (hPfs i).2
  -- Cut off the lower end: `L` has the terms of `P` above `k` and `Zₖ(P)` in degree `k`.
  have haP (i : ℤ) (hi : i < a) : IsZero (P.X i) := (ha i hi).of_mono (hPK i).some.i
  have hkP (i : ℤ) (hi : i < k) : P.ExactAt i := (exactAt_iff_of_quasiIsoAt eP.hom i).2 (hk i hi)
  obtain ⟨L, hL, hLP, hLP', ⟨eZ⟩, ⟨eL⟩⟩ :=
    P.exists_homotopyEquiv_of_exactAt_lt k haP hkP fun i _ ↦ inferInstance
  refine ⟨L, fun i hi ↦ hi.elim (hL i) fun hi ↦ (hP i hi).of_mono (hLP i).some.i,
    fun i ↦ ?_, ⟨eL.trans eP⟩⟩
  obtain hi | rfl | hi := lt_trichotomy i k
  · exact finite_isStablyFree_of_isZero (hL i hi)
  · exact finite_isStablyFree_of_iso eZ
      (P.finite_isStablyFree_cycles_of_exactAt_lt haP i hkP fun j _ ↦ hPfs j)
  · exact finite_isStablyFree_of_iso (hLP' i hi).some (hPfs i)

end StablyFree

end ChainComplex
