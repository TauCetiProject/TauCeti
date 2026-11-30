/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.Data.List.Pairwise
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.Cycle.Enumeration
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Conj
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Plane
import TauCeti.LinearAlgebra.RootSystem.Coxeter.FixedPoints
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Inversions

/-!
# Orbits of a Coxeter element on the roots and `|Φ| = r · h`

1. **Word-length root-count bound (`TauCeti`)**: combining the general fixed-point-free orbit bound
   from `TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Inversions` with the inversion-count bound
   `ncard_inversions_wordProd_le_length` gives `|Φ| ≤ orderOf c * l.length` when
   `b.cartanMatrix.det ≠ 0` (`TauCeti.natCard_le_orderOf_wordProd_mul_length`).

2. **Steinberg's free Coxeter orbits and `|Φ| = r · h` (`RootPairing.Base`)**: for a finite,
   reduced, crystallographic root pairing `P` with base `b` of rank `r` whose Cartan matrix is of
   finite type with preconnected diagram (or `[P.IsIrreducible]`) and any Coxeter element `c`
   (`b.IsCoxeterElement c`) of order `h = orderOf c` (without assuming root spanning):
   - **Free cyclic orbits** (`weylGroupToPerm_pow_apply_eq_self_iff`,
     `minimalPeriod_weylGroupToPerm`, `ncard_setOf_sameCycle_weylGroupToPerm`).
   - **Unique inversion per orbit & `|Φ| = r · h`**
     (`card_quotient_sameCycle_weylGroupToPerm`,
     `existsUnique_sameCycle_mem_inversions`, `existsUnique_pow_mem_inversions`,
     `natCard_eq_card_support_mul_orderOf`,
     `orderOf_eq_natCard_div_card_support` (when `[Nonempty ι]`),
     `two_mul_ncard_posRoots_eq_card_support_mul_orderOf`,
     `ncard_posRoots_eq_card_support_mul_orderOf_div_two`), plus `_of_isFiniteType` forms and
     `TauCeti.HasCartanType` versions (`natCard_eq_card_support_mul_orderOf_wordProd`,
     `orderOf_wordProd_eq_natCard_div_card_support`,
     `two_mul_ncard_posRoots_eq_card_support_mul_orderOf_wordProd`).

## References
* R. Steinberg, *Finite reflection groups*, Trans. Amer. Math. Soc. **91** (1959), 493–504.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. V, §6, no. 2; Ch. VI, §1, no. 11.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, §§ 3.16–3.18.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
  [Finite ι] [P.IsCrystallographic] [P.IsReduced]

/-- **A root pairing has at most `r * orderOf c` roots, for a Coxeter element `c`.** For a base of
a finite reduced crystallographic root pairing with `b.cartanMatrix.det ≠ 0`, a word using every
simple reflection exactly once spells an element `c` such that the number of roots is at most
`orderOf c` times the length of the word. -/
theorem natCard_le_orderOf_wordProd_mul_length [DecidableEq b.support]
    (hdet : b.cartanMatrix.det ≠ 0) {l : List b.support} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    Nat.card ι ≤ orderOf (wordProd P b l) * l.length :=
  letI := P.finite_weylGroup_of_base b
  (natCard_le_orderOf_mul_ncard_inversions b (isOfFinOrder_of_finite _) fun _ hy hfix ↦
    b.eq_zero_of_mem_span_root_of_wordProd_smul_eq_self hdet hl hl' hy hfix).trans
    (Nat.mul_le_mul_left _ (ncard_inversions_wordProd_le_length P b l))

end TauCeti

namespace RootPairing.Base

section Orbits

open Matrix RootPairing TauCeti

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]

section FiniteType

variable (b : P.Base) (hft : IsFiniteType b.cartanMatrix)
  (hconn : (diagramGraph b.cartanMatrix).Preconnected)
include hft hconn

omit hconn in
private theorem surjective_quotientMk_inversions {c : P.weylGroup} (hc : b.IsCoxeterElement c) :
    Function.Surjective fun k : inversions P b c ↦
      Quotient.mk (Equiv.Perm.SameCycle.setoid (P.weylGroupToPerm c)) k.val :=
  letI := P.finite_weylGroup_of_base b; letI := Classical.decEq b.support
  Quotient.ind fun j ↦
    let ⟨k, _, hinv⟩ := exists_lt_orderOf_weylGroupToPerm_pow_mem_inversions_of_isOfFinOrder b
      (isOfFinOrder_of_finite c)
      (fun _ hy hfix ↦ b.eq_zero_of_mem_span_root_of_smul_eq_self hft.det_ne_zero hc hy hfix) j
    ⟨⟨P.weylGroupToPerm (c ^ k) j, hinv⟩,
      Quotient.sound (Equiv.Perm.SameCycle.symm
        ⟨(k : ℤ), by dsimp only; rw [zpow_natCast, map_pow]⟩)⟩

private theorem subsingleton_fin_pow_mem_inversions_bipartite_of_isFiniteType
    [Nontrivial b.support] (col : (coxeterMatrixOfBase P b).graph.Coloring Bool) (j : ι)
    {m₁ m₂ : Fin (orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement col))}
    (hm₁ : P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement col ^ (m₁ : ℕ)) j ∈
      inversions P b ((weylCoxeterSystem P b).bipartiteCoxeterElement col))
    (hm₂ : P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement col ^ (m₂ : ℕ)) j ∈
      inversions P b ((weylCoxeterSystem P b).bipartiteCoxeterElement col)) :
    m₁ = m₂ := by
  have := P.finite_weylGroup_of_base b; classical
  let c₀ := (weylCoxeterSystem P b).bipartiteCoxeterElement col; let h := orderOf c₀
  obtain ⟨e₁, e₂, -, -, -, hWinv_pow, hsector⟩ :=
    b.exists_coxeterPlane_bipartiteCoxeterElement_of_isFiniteType hft hconn col
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (orderOf_pos c₀); set φ₀ : ℝ := Real.pi / (2 * h)
  have hy₀ := hsector φ₀ (by positivity)
    ((div_lt_div_iff₀ (by positivity) hh_pos).mpr (by nlinarith [Real.pi_pos]))
  set z : ℂ := ⟨b.corootEval ℝ j e₁, b.corootEval ℝ j e₂⟩
  have hcos_formula (φ : ℝ) :
      b.corootEval ℝ j (Real.cos φ • e₁ + Real.sin φ • e₂) = ‖z‖ * Real.cos (φ - z.arg) := by
    rw [Real.cos_sub, mul_add, mul_left_comm ‖z‖, Complex.norm_mul_cos_arg,
      mul_left_comm ‖z‖, Complex.norm_mul_sin_arg]; simp [z]
  have hisPos_iff (k : ℕ) : b.IsPos (P.weylGroupToPerm (c₀ ^ k) j) ↔
      0 < Real.cos (φ₀ - z.arg + 2 * Real.pi * k / h) := by
    have heq := b.corootEval_weylGroupToPerm_inv ((b.actsBy_bipartiteCoxeterElement_inv col).pow k)
      ℝ j (Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂)
    rw [inv_pow, inv_inv, Matrix.map_pow, hWinv_pow k φ₀, hcos_formula, add_sub_right_comm] at heq
    rw [← mem_posRoots, ← b.corootEval_pos_iff_mem_posRoots hy₀, heq]
    exact mul_pos_iff_of_pos_left ((norm_nonneg z).lt_of_ne' fun h0 ↦
      b.corootEval_ne_zero_of_forall_pos hy₀ j (by rw [hcos_formula φ₀, h0, zero_mul]))
  have hstep (m : Fin h) (hm : P.weylGroupToPerm (c₀ ^ (m : ℕ)) j ∈ inversions P b c₀) :
      0 < Real.cos (φ₀ - z.arg + 2 * Real.pi * (m : ℝ) / h) ∧
        Real.cos (φ₀ - z.arg + 2 * Real.pi * ((m : ℝ) + 1) / h) ≤ 0 := by
    obtain ⟨hp, hn⟩ := (mem_inversions P b c₀ _).mp hm
    rw [← Equiv.Perm.mul_apply, ← map_mul, ← pow_succ', hisPos_iff] at hn
    exact ⟨(hisPos_iff m).mp hp, by push_cast at hn; exact not_lt.mp hn⟩
  exact Real.eq_of_cos_pos_of_cos_add_one_nonpos
    (hstep m₁ hm₁).1 (hstep m₁ hm₁).2 (hstep m₂ hm₂).1 (hstep m₂ hm₂).2

private theorem card_quotient_sameCycle_bipartite_of_isFiniteType
    [Nontrivial b.support] (col : (coxeterMatrixOfBase P b).graph.Coloring Bool) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (P.weylGroupToPerm ((weylCoxeterSystem P b).bipartiteCoxeterElement col)))) =
      b.support.card := by
  have := P.finite_weylGroup_of_base b; classical
  set c₀ := (weylCoxeterSystem P b).bipartiteCoxeterElement col
  rw [← Nat.card_eq_of_bijective (fun k : inversions P b c₀ ↦
      Quotient.mk (Equiv.Perm.SameCycle.setoid (P.weylGroupToPerm c₀)) k.val)
    ⟨fun k₁ k₂ hk ↦ Subtype.ext <| by
      obtain ⟨i, hi⟩ := (Quotient.exact hk).exists_fin_pow_eq
      let m : Fin (orderOf c₀) :=
        ⟨i, i.isLt.trans_le (Nat.le_of_dvd (orderOf_pos c₀) (orderOf_map_dvd _ c₀))⟩
      have hm : P.weylGroupToPerm (c₀ ^ (m : ℕ)) k₁.val = k₂.val := by
        simpa [m, map_pow] using hi
      have hm0 : m = ⟨0, orderOf_pos c₀⟩ :=
        (b.subsingleton_fin_pow_mem_inversions_bipartite_of_isFiniteType hft hconn col k₁.val
          (m₁ := ⟨0, orderOf_pos c₀⟩) (m₂ := m) (by simp) (hm ▸ k₂.property)).symm
      rwa [hm0, Fin.val_mk, pow_zero, map_one, Equiv.Perm.one_apply] at hm,
      b.surjective_quotientMk_inversions hft (b.isCoxeterElement_bipartiteCoxeterElement col)⟩,
    Nat.card_coe_set_eq, ncard_inversions_bipartiteCoxeterElement]

variable {c : P.weylGroup} (hc : b.IsCoxeterElement c)
include hc

/-- **Steinberg's freeness of Coxeter orbits on roots** (Cartan-matrix form): when `b.cartanMatrix`
is of finite type with preconnected Dynkin diagram, for any Coxeter element `c`
(`b.IsCoxeterElement c`) and root index `j : ι`, the power `c ^ k` fixes `j` if and only if
`orderOf c ∣ k`. -/
theorem weylGroupToPerm_pow_apply_eq_self_iff_of_isFiniteType (j : ι) (k : ℕ) :
    P.weylGroupToPerm (c ^ k) j = j ↔ orderOf c ∣ k := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ by rw [orderOf_dvd_iff_pow_eq_one.mp h, map_one]; rfl⟩
  classical
  have : Nonempty ι := ⟨j⟩; obtain ⟨W, hW⟩ := b.exists_actsBy c
  obtain ⟨z, -, hz_eig, hz_prim, hz_reg, -⟩ :=
    b.exists_eigenvector_exp_two_pi_I_div_orderOf_of_isFiniteType hft hconn hc hW
  have heval := b.corootEval_weylGroupToPerm_inv (hW.pow k) ℂ j z
  rw [map_inv, Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm, Matrix.map_pow,
    Matrix.pow_mulVec_eq_pow_smul hz_eig k, map_smul, smul_eq_mul] at heval
  exact hz_prim.dvd_of_pow_eq_one k (mul_right_cancel₀ (hz_reg j) (by linear_combination -heval))

/-- Every root index `j : ι` has minimal period `orderOf c` under a Coxeter element `c` when
`b.cartanMatrix` is of finite type with preconnected Dynkin diagram. -/
theorem minimalPeriod_weylGroupToPerm_of_isFiniteType (j : ι) :
    Function.minimalPeriod (P.weylGroupToPerm c) j = orderOf c := by
  have := P.finite_weylGroup_of_base b; set σ := P.weylGroupToPerm c
  refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd <| by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, ← map_pow,
      pow_orderOf_eq_one, map_one]; rfl) ?_
  rw [← b.weylGroupToPerm_pow_apply_eq_self_iff_of_isFiniteType hft hconn hc j]
  simpa only [σ, Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, ← map_pow] using
    Function.isPeriodicPt_minimalPeriod σ j

/-- Every `⟨c⟩`-orbit on the root indices has cardinality `orderOf c` when `b.cartanMatrix` is of
finite type with preconnected Dynkin diagram. -/
theorem ncard_setOf_sameCycle_weylGroupToPerm_of_isFiniteType (j : ι) :
    {k : ι | Equiv.Perm.SameCycle (P.weylGroupToPerm c) j k}.ncard = orderOf c :=
  (Equiv.Perm.ncard_setOf_sameCycle _ _).trans
    (b.minimalPeriod_weylGroupToPerm_of_isFiniteType hft hconn hc j)

private theorem natCard_eq_card_quotient_mul_orderOf :
    Nat.card ι = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (P.weylGroupToPerm c))) *
      orderOf c :=
  Equiv.Perm.natCard_eq_natCard_quotient_sameCycle_mul (P.weylGroupToPerm c)
    (b.minimalPeriod_weylGroupToPerm_of_isFiniteType hft hconn hc)

private theorem natCard_eq_card_support_mul_orderOf_subsingleton [Subsingleton b.support] :
    Nat.card ι = b.support.card * orderOf c := by
  obtain ⟨l, hnd, hall, hlc⟩ := (b.isCoxeterElement_iff c).mp hc
  let := Fintype.ofFinite ι; by_cases hne : Nonempty b.support
  · obtain ⟨i₀⟩ := hne
    have hword_pow (lw : List b.support) : wordProd P b lw = c ^ lw.length :=
      lw.rec (by simp) fun a lw ih ↦ by
        rw [wordProd_cons, ih, Subsingleton.elim a i₀, List.length_cons, pow_succ', ← hlc,
          hnd.eq_singleton_of_mem (hall i₀), wordProd_cons, wordProd_nil, mul_one]
    have hncard := b.ncard_setOf_sameCycle_weylGroupToPerm_of_isFiniteType hft hconn hc (i₀ : ι)
    have hsame_univ : {k : ι | Equiv.Perm.SameCycle (P.weylGroupToPerm c) (i₀ : ι) k} =
        Set.univ :=
      Set.eq_univ_of_forall fun j ↦ by
        obtain ⟨i, hi, w, rfl⟩ := exists_mem_support_weylGroupToPerm_eq b j
        obtain ⟨lw, -, hw⟩ := (weylCoxeterSystem P b).exists_isReduced w
        exact ⟨lw.length, by rw [zpow_natCast, ← map_pow, ← hword_pow lw,
          ← weylCoxeterSystem_wordProd, hw, Subtype.ext_iff.mp (Subsingleton.elim i₀ ⟨i, hi⟩)]⟩
    rw [hsame_univ, Set.ncard_univ] at hncard
    rw [← Fintype.card_coe, Fintype.card_eq_one_iff.mpr ⟨i₀, (Subsingleton.elim · i₀)⟩,
      one_mul, hncard]
  · have : IsEmpty ι := ⟨fun j ↦ let ⟨i, hi, _, _⟩ := exists_mem_support_weylGroupToPerm_eq b j
      hne ⟨⟨i, hi⟩⟩⟩
    simp [Nat.card_eq_fintype_card, ← Fintype.card_coe]

/-- **Bourbaki's root-count formula `|Φ| = r · h`** (Cartan-matrix form): when `b.cartanMatrix` is
of finite type with preconnected Dynkin diagram, the number of roots equals `b.support.card` times
the order of any Coxeter element `c` (requiring neither spanning nor irreducibility over `R`). -/
theorem natCard_eq_card_support_mul_orderOf_of_isFiniteType :
    Nat.card ι = b.support.card * orderOf c := by
  classical
  exact (subsingleton_or_nontrivial b.support).elim
    (fun _ ↦ b.natCard_eq_card_support_mul_orderOf_subsingleton hft hconn hc)
    fun _ ↦ by
      obtain ⟨col⟩ := nonempty_coloring_graph_coxeterMatrixOfBase_of_isFiniteType P b hft
      have hconj := P.isConj_bipartiteCoxeterElement_of_isAcyclic b
        (isAcyclic_graph_coxeterMatrixOfBase_of_isFiniteType P b hft) col hc
      rw [b.natCard_eq_card_quotient_mul_orderOf hft hconn
          (b.isCoxeterElement_bipartiteCoxeterElement col),
        b.card_quotient_sameCycle_bipartite_of_isFiniteType hft hconn col,
        hconj.choose_spec.orderOf_eq]

/-- **Coxeter number as `h = |Φ| / r`** (Cartan-matrix form): for a nonempty root pairing whose
`b.cartanMatrix` is of finite type with preconnected Dynkin diagram, the order of any Coxeter
element `c` equals `Nat.card ι / b.support.card`. -/
theorem orderOf_eq_natCard_div_card_support_of_isFiniteType [Nonempty ι] :
    orderOf c = Nat.card ι / b.support.card := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨i, hi, _, _⟩ := exists_mem_support_weylGroupToPerm_eq b j₀
  exact Nat.eq_div_of_mul_eq_right (Finset.card_pos.mpr ⟨i, hi⟩).ne'
    (b.natCard_eq_card_support_mul_orderOf_of_isFiniteType hft hconn hc).symm

/-- **Positive-root count formula `2 |Φ⁺| = r · h`** (Cartan-matrix form): when `b.cartanMatrix`
is of finite type with preconnected Dynkin diagram, twice the number of positive roots equals
`b.support.card * orderOf c`. -/
theorem two_mul_ncard_posRoots_eq_card_support_mul_orderOf_of_isFiniteType :
    2 * (posRoots P b).ncard = b.support.card * orderOf c :=
  (two_mul_ncard_posRoots P b).trans
    (b.natCard_eq_card_support_mul_orderOf_of_isFiniteType hft hconn hc)

/-- **Positive-root count formula `|Φ⁺| = r · h / 2`** (Cartan-matrix form). -/
theorem ncard_posRoots_eq_card_support_mul_orderOf_div_two_of_isFiniteType :
    (posRoots P b).ncard = b.support.card * orderOf c / 2 := by
  rw [ncard_posRoots_eq_natCard_div_two,
    b.natCard_eq_card_support_mul_orderOf_of_isFiniteType hft hconn hc]

/-- **Number of Coxeter orbits on roots** (Cartan-matrix form): when `b.cartanMatrix` is of finite
type with preconnected Dynkin diagram, every Coxeter element `c` partitions `ι` into
`b.support.card` cyclic orbits. -/
theorem card_quotient_sameCycle_weylGroupToPerm_of_isFiniteType :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (P.weylGroupToPerm c))) = b.support.card :=
  have := P.finite_weylGroup_of_base b
  Nat.mul_right_cancel (orderOf_pos c) <|
    (b.natCard_eq_card_quotient_mul_orderOf hft hconn hc).symm.trans
      (b.natCard_eq_card_support_mul_orderOf_of_isFiniteType hft hconn hc)

/-- **Steinberg's unique inversion per Coxeter orbit** (Cartan-matrix form): when `b.cartanMatrix`
is of finite type with preconnected Dynkin diagram, for any Coxeter element `c`
(`b.IsCoxeterElement c`) and any root index `j : ι`, the `⟨c⟩`-orbit of `j` contains a unique root
index in `inversions P b c`. -/
theorem existsUnique_sameCycle_mem_inversions_of_isFiniteType (j : ι) :
    ∃! k : ι, Equiv.Perm.SameCycle (P.weylGroupToPerm c) j k ∧ k ∈ inversions P b c := by
  have hncard : (inversions P b c).ncard = b.support.card :=
    ncard_inversions_eq_card_support_of_isCoxeterElement P b hc
  have hbij : Function.Bijective (fun k : inversions P b c ↦
      Quotient.mk (Equiv.Perm.SameCycle.setoid (P.weylGroupToPerm c)) k.val) :=
    (Nat.bijective_iff_surjective_and_card _).mpr ⟨b.surjective_quotientMk_inversions hft hc, by
      rw [Nat.card_coe_set_eq, hncard,
        b.card_quotient_sameCycle_weylGroupToPerm_of_isFiniteType hft hconn hc]⟩
  obtain ⟨⟨k, hk_inv⟩, hk_eq⟩ := hbij.surjective ⟦j⟧
  exact ⟨k, ⟨(Quotient.exact hk_eq).symm, hk_inv⟩, fun y ⟨hy_sc, hy_inv⟩ ↦ congrArg Subtype.val <|
    hbij.injective (a₁ := ⟨y, hy_inv⟩) (a₂ := ⟨k, hk_inv⟩)
      ((Quotient.sound hy_sc.symm).trans hk_eq.symm)⟩

/-- For any Coxeter element `c` (`b.IsCoxeterElement c`, with `b.cartanMatrix` of finite type and
preconnected Dynkin diagram) and any root index `j : ι`, a unique `m : Fin (orderOf c)` sends `j`
under `P.weylGroupToPerm (c ^ (m : ℕ))` into `inversions P b c`. -/
theorem existsUnique_pow_mem_inversions_of_isFiniteType (j : ι) :
    ∃! m : Fin (orderOf c), P.weylGroupToPerm (c ^ (m : ℕ)) j ∈ inversions P b c := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨k, ⟨hk_sc, hk_inv⟩, hk_uniq⟩ :=
    b.existsUnique_sameCycle_mem_inversions_of_isFiniteType hft hconn hc j
  obtain ⟨i, hi⟩ := hk_sc.exists_fin_pow_eq
  let m₀ : Fin (orderOf c) :=
    ⟨i, i.isLt.trans_le (Nat.le_of_dvd (orderOf_pos c) (orderOf_map_dvd _ c))⟩
  have hm₀ : P.weylGroupToPerm (c ^ (m₀ : ℕ)) j = k := by simpa [m₀, map_pow] using hi
  have hper := (b.minimalPeriod_weylGroupToPerm_of_isFiniteType hft hconn hc j).symm
  refine ⟨m₀, by rwa [← hm₀] at hk_inv, fun m hm ↦ Fin.ext <|
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (lt_of_lt_of_eq m.isLt hper)
      (lt_of_lt_of_eq m₀.isLt hper)).mp (by simpa only [← Equiv.Perm.coe_pow, ← map_pow] using
        (hk_uniq _ ⟨⟨(m : ℤ), by rw [zpow_natCast, map_pow]⟩, hm⟩).trans hm₀.symm)⟩

end FiniteType

section Irreducible

variable [P.IsIrreducible] (b : P.Base) {c : P.weylGroup} (hc : b.IsCoxeterElement c)
include hc

/-- **Steinberg's freeness of Coxeter orbits on roots.** For any Coxeter element `c`
(`b.IsCoxeterElement c`) of an irreducible finite crystallographic reduced root pairing and any root
index `j : ι`, the power `c ^ k` fixes `j` if and only if `orderOf c ∣ k`. -/
theorem weylGroupToPerm_pow_apply_eq_self_iff (j : ι) (k : ℕ) :
    P.weylGroupToPerm (c ^ k) j = j ↔ orderOf c ∣ k :=
  have : Nonempty ι := ⟨j⟩; have : NeZero (2 : R) := ⟨by norm_num⟩
  b.weylGroupToPerm_pow_apply_eq_self_iff_of_isFiniteType
    (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc j k

/-- Every root index `j : ι` has minimal period `orderOf c` under a Coxeter element `c`. -/
theorem minimalPeriod_weylGroupToPerm (j : ι) :
    Function.minimalPeriod (P.weylGroupToPerm c) j = orderOf c :=
  have : Nonempty ι := ⟨j⟩; have : NeZero (2 : R) := ⟨by norm_num⟩
  b.minimalPeriod_weylGroupToPerm_of_isFiniteType
    (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc j

/-- Every `⟨c⟩`-orbit of a root index has cardinality `orderOf c`. -/
theorem ncard_setOf_sameCycle_weylGroupToPerm (j : ι) :
    {k : ι | Equiv.Perm.SameCycle (P.weylGroupToPerm c) j k}.ncard = orderOf c :=
  (Equiv.Perm.ncard_setOf_sameCycle _ _).trans (b.minimalPeriod_weylGroupToPerm hc j)

/-- **Bourbaki's root-count formula `|Φ| = r · h`**: for any irreducible finite crystallographic
reduced root pairing and any Coxeter element `c` (`b.IsCoxeterElement c`), the number of roots
equals `b.support.card * orderOf c`. -/
theorem natCard_eq_card_support_mul_orderOf :
    Nat.card ι = b.support.card * orderOf c := by
  by_cases hne : Nonempty ι
  · have : NeZero (2 : R) := ⟨by norm_num⟩
    exact b.natCard_eq_card_support_mul_orderOf_of_isFiniteType
      (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ IsEmpty.false x]

/-- **Coxeter number as `h = |Φ| / r`**: for any nonempty irreducible finite crystallographic
reduced root pairing and any Coxeter element `c` (`b.IsCoxeterElement c`), the order of `c` equals
`Nat.card ι / b.support.card`. -/
theorem orderOf_eq_natCard_div_card_support [Nonempty ι] :
    orderOf c = Nat.card ι / b.support.card :=
  have : NeZero (2 : R) := ⟨by norm_num⟩
  b.orderOf_eq_natCard_div_card_support_of_isFiniteType
    (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc

/-- **Positive-root count formula `2 |Φ⁺| = r · h`** for an irreducible finite crystallographic
reduced root pairing. -/
theorem two_mul_ncard_posRoots_eq_card_support_mul_orderOf :
    2 * (posRoots P b).ncard = b.support.card * orderOf c :=
  (two_mul_ncard_posRoots P b).trans (b.natCard_eq_card_support_mul_orderOf hc)

/-- **Positive-root count formula `|Φ⁺| = r · h / 2`.** -/
theorem ncard_posRoots_eq_card_support_mul_orderOf_div_two :
    (posRoots P b).ncard = b.support.card * orderOf c / 2 := by
  rw [ncard_posRoots_eq_natCard_div_two, b.natCard_eq_card_support_mul_orderOf hc]

/-- **Number of Coxeter orbits on roots.** Every Coxeter element `c` (`b.IsCoxeterElement c`)
partitions the root indices `ι` into `b.support.card` cyclic orbits. -/
theorem card_quotient_sameCycle_weylGroupToPerm :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (P.weylGroupToPerm c))) = b.support.card := by
  by_cases hne : Nonempty ι
  · have : NeZero (2 : R) := ⟨by norm_num⟩
    exact b.card_quotient_sameCycle_weylGroupToPerm_of_isFiniteType
      (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid (P.weylGroupToPerm c))) :=
      ⟨Quotient.ind IsEmpty.false⟩
    simp [Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ IsEmpty.false x]

/-- **Steinberg's unique inversion per Coxeter orbit.** For any Coxeter element `c`
(`b.IsCoxeterElement c`) and any root index `j : ι`, the `⟨c⟩`-orbit of `j` contains a unique root
index in `inversions P b c`. -/
theorem existsUnique_sameCycle_mem_inversions (j : ι) :
    ∃! k : ι, Equiv.Perm.SameCycle (P.weylGroupToPerm c) j k ∧ k ∈ inversions P b c :=
  have : Nonempty ι := ⟨j⟩; have : NeZero (2 : R) := ⟨by norm_num⟩
  b.existsUnique_sameCycle_mem_inversions_of_isFiniteType
    (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc j

/-- For any Coxeter element `c` (`b.IsCoxeterElement c`) and any root index `j : ι`, a unique
`m : Fin (orderOf c)` sends `j` under `P.weylGroupToPerm (c ^ (m : ℕ))` into `inversions P b c`. -/
theorem existsUnique_pow_mem_inversions (j : ι) :
    ∃! m : Fin (orderOf c), P.weylGroupToPerm (c ^ (m : ℕ)) j ∈ inversions P b c :=
  have : Nonempty ι := ⟨j⟩; have : NeZero (2 : R) := ⟨by norm_num⟩
  b.existsUnique_pow_mem_inversions_of_isFiniteType
    (isFiniteType_cartanMatrix b) (preconnected_diagramGraph_cartanMatrix b) hc j

end Irreducible

end Orbits

end RootPairing.Base

section HasCartanType

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

/-- **Root-count formula `|Φ| = r * h`** for a base of valid Cartan type `t`. -/
theorem HasCartanType.natCard_eq_card_support_mul_orderOf_wordProd [Finite ι] [CharZero R]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    Nat.card ι = b.support.card * orderOf (wordProd P b l) := by
  have ⟨i₀, _⟩ := Finset.card_pos.mp (h.card_support ▸ DynkinType.rank_pos ht)
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨e, he⟩ := (hasCartanType_iff b t).mp h
  have hmat : b.cartanMatrix = t.cartanMatrix.submatrix e e := Matrix.ext he
  exact b.natCard_eq_card_support_mul_orderOf_of_isFiniteType
    (hmat ▸ t.isFiniteType_cartanMatrix.submatrix e.injective)
    (h.connected_diagramGraph_cartanMatrix ht).preconnected
    (b.isCoxeterElement_wordProd hnd hall)

/-- **The order of any Coxeter element of a base of valid Cartan type `t` equals `|Φ| / r`.** -/
theorem HasCartanType.orderOf_wordProd_eq_natCard_div_card_support [Finite ι] [CharZero R]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = Nat.card ι / b.support.card := by
  have ⟨i₀, _⟩ := Finset.card_pos.mp (h.card_support ▸ DynkinType.rank_pos ht)
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨e, he⟩ := (hasCartanType_iff b t).mp h
  have hmat : b.cartanMatrix = t.cartanMatrix.submatrix e e := Matrix.ext he
  exact b.orderOf_eq_natCard_div_card_support_of_isFiniteType
    (hmat ▸ t.isFiniteType_cartanMatrix.submatrix e.injective)
    (h.connected_diagramGraph_cartanMatrix ht).preconnected
    (b.isCoxeterElement_wordProd hnd hall)

/-- **Positive-root count `2 * |Φ⁺| = r * h`** for a base of valid Cartan type `t`. -/
theorem HasCartanType.two_mul_ncard_posRoots_eq_card_support_mul_orderOf_wordProd [Finite ι]
    [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    2 * (posRoots P b).ncard = b.support.card * orderOf (wordProd P b l) :=
  (two_mul_ncard_posRoots P b).trans (h.natCard_eq_card_support_mul_orderOf_wordProd ht hnd hall)

end TauCeti

end HasCartanType

end
