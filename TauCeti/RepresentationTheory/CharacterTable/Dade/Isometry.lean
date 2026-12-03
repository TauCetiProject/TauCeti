/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Dade.Basic
import TauCeti.GroupTheory.DoubleCoset.Finite

/-!
# The Dade map and its isometry

Let `(L, A, H)` be Dade data in a group `G` (`TauCeti.DadeDatum`). The **Dade map**
`τ : CF(L, A) → CF(G)` sends a class function `f` of `L` vanishing off `A` to the class function of
`G` taking the value `f a` at every conjugate of `a * u`, for `a ∈ A` and `u ∈ H a`, and vanishing
off the Dade support. The base point `a` of such a product is determined up to `L`-conjugacy
(Peterfalvi (2.4)(b), `TauCeti.DadeDatum.conj_mul_eq_mul_iff` and the fusion clause), so the value
is well defined. For a finite group, `τ` preserves the normalized Hermitian pairing
`⟨φ, ψ⟩ = |G|⁻¹ ∑ φ(g) ψ(g)*`. This is the Dade isometry of the character theory of the odd order
theorem, which is used to move virtual characters of a local subgroup `L` to virtual characters
of `G` without changing their norms.

The isometry rests on a count. An element of `G` conjugates `b * v` (with `b ∈ A`, `v ∈ H b`)
into the union of the cosets `a • H a` exactly when it conjugates `b` into `A`, and these elements
make up `L * C_G(b)`, a set of `|L| * |H b|` elements because `|C_G(b)| = |H b| * |C_L(b)|`.
Weighting each point of the Dade support by the inverse of this count and exchanging the sums
turns a sum over `G` into `|G|` times a sum over the cosets, where the `|H b|` equal terms of the
coset `b • H b` cancel the weight. So a class function of `G` vanishing off the Dade support and
constant on each coset `a • H a` has total `|G| / |L|` times its total over `A`.
Applied to `g ↦ (τ f)(g) ψ(g)*`, this gives Dade reciprocity and the isometry.

## Main definitions

* `TauCeti.dadeMap k L A H`: the Dade map `CF(L, A) → CF(G)`, a `k`-linear map defined for any
  `L`, `A` and `H`; it has the properties below under Dade data.

## Main results

* `TauCeti.DadeDatum.conj_eq_of_conj_mem`: `H (g * b * g⁻¹) = g (H b) g⁻¹` for every `g ∈ G` with
  `g * b * g⁻¹ ∈ A`, not only for `g ∈ L` (a strengthening of Peterfalvi (2.4)(a)).
* `TauCeti.DadeDatum.natCard_centralizer`: `|C_G(a)| = |H a| * |C_L(a)|`.
* `TauCeti.DadeDatum.natCard_conj_mem`: exactly `|L| * |H b|` elements conjugate `b` into `A`.
* `TauCeti.DadeDatum.dadeMap_apply_of_isConj`, `TauCeti.dadeMap_apply_of_notMem`: the values of
  the Dade map on and off the Dade support.
* `TauCeti.DadeDatum.sum_dadeMap_mul_star`: Dade reciprocity `⟨τ f, φ⟩_G = ⟨f, φ|_L⟩_L` for a class
  function `φ` of `G` constant on each coset `a • H a` (Peterfalvi (2.7)), with the bilinear form
  `TauCeti.DadeDatum.sum_dadeMap_mul` over any field of characteristic zero.
* `TauCeti.DadeDatum.sum_dadeMap_mul_star_dadeMap`: the Dade map is an isometry,
  `⟨τ f, τ h⟩_G = ⟨f, h⟩_L` (Peterfalvi (2.6)(a)).
* `TauCeti.DadeDatum.eq_dadeMap`: over `ℝ` or `ℂ`, a class function of `G` with the values of
  `τ f` at the points `a * u` and the norm of `f` is `τ f`; so these two properties determine the
  Dade map.

That `τ` carries virtual characters of `L` to virtual characters of `G` (Peterfalvi (2.6)(b)) is
not proved here.

## Implementation notes

The value of `TauCeti.dadeMap` at `x` is `f` at a chosen base point `a` with `x` conjugate to some
`a * u`. The choice is made on the conjugacy class of `x`, so the result is a class function for
any `L`, `A` and `H`; the Dade data make it independent of the choice.

## References

* T. Peterfalvi, *Character Theory for the Odd Order Theorem*, LMS Lecture Note Series 272,
  Cambridge University Press (2000), Part I, §2.
* W. Feit and J. G. Thompson, *Solvability of groups of odd order*, Pacific J. Math. 13 (1963),
  Chapter III, §9.
* E. C. Dade, *Lifting group characters*, Ann. of Math. 79 (1964), 590–596.
-/

public section

namespace TauCeti

open scoped Pointwise
open Subgroup

variable {G : Type*} [Group G]

namespace DadeDatum

variable {L : Subgroup G} {A : Set G} {H : G → Subgroup G} {a b g : G}

/-- An element of `C_G(b)` conjugates `H b` into itself. -/
theorem conj_mem_of_mem_centralizer (hD : DadeDatum L A H) (hb : b ∈ A) {c u : G}
    (hc : c ∈ centralizer {b}) (hu : u ∈ H b) : c * u * c⁻¹ ∈ H b :=
  (normal_subgroupOf_iff (hD.le_centralizer b hb)).1 (hD.normal b hb) u c hu hc

/-- **The elements conjugating `b` into `A`** are those of `L * C_G(b)`: by the fusion clause, a
conjugate of `b` lying in `A` is already an `L`-conjugate. -/
theorem conj_mem_iff (hD : DadeDatum L A H) (hb : b ∈ A) :
    g * b * g⁻¹ ∈ A ↔ g ∈ (L : Set G) * centralizer {b} := by
  constructor
  · intro hg
    obtain ⟨l, hl, hlb⟩ := hD.fusion b hb _ hg (isConj_iff.2 ⟨g, rfl⟩)
    refine Set.mem_mul.2
      ⟨l, hl, l⁻¹ * g, mem_centralizer_singleton_iff.2 ?_, mul_inv_cancel_left l g⟩
    calc l⁻¹ * g * b = l⁻¹ * (g * b * g⁻¹) * g := by group
      _ = b * (l⁻¹ * g) := by rw [← hlb]; group
  · rintro ⟨l, hl, c, hc, rfl⟩
    rw [show l * c * b * (l * c)⁻¹ = l * b * l⁻¹ by
      rw [mul_assoc l c b, (mem_centralizer_singleton_iff.1 hc).eq]; group]
    exact hD.conj_mem b hb l hl

/-- Conjugation by `g` takes `H b` into `H (g * b * g⁻¹)` whenever `g * b * g⁻¹` lies in `A`. -/
theorem conj_mem_of_conj_mem (hD : DadeDatum L A H) (hb : b ∈ A) (hg : g * b * g⁻¹ ∈ A) {u : G}
    (hu : u ∈ H b) : g * u * g⁻¹ ∈ H (g * b * g⁻¹) := by
  obtain ⟨l, hl, c, hc, rfl⟩ := (hD.conj_mem_iff hb).1 hg
  rw [show l * c * b * (l * c)⁻¹ = l * b * l⁻¹ by
    rw [mul_assoc l c b, (mem_centralizer_singleton_iff.1 hc).eq]; group, hD.conj_eq hb hl]
  refine (mem_smul_pointwise_iff_exists _ _ _).2
    ⟨_, hD.conj_mem_of_mem_centralizer hb hc hu, ?_⟩
  simp only [MulAut.smul_def, MulAut.conj_apply]
  group

/-- **Conjugation transports the complements** (a strengthening of Peterfalvi (2.4)(a)): for
`b ∈ A` and any `g ∈ G` with `g * b * g⁻¹ ∈ A`, `H (g * b * g⁻¹) = g (H b) g⁻¹`. -/
theorem conj_eq_of_conj_mem (hD : DadeDatum L A H) (hb : b ∈ A) (hg : g * b * g⁻¹ ∈ A) :
    H (g * b * g⁻¹) = MulAut.conj g • H b := by
  refine le_antisymm (fun w hw => ?_) fun w hw => ?_
  · have hb' : g⁻¹ * (g * b * g⁻¹) * g⁻¹⁻¹ = b := by group
    have h := hD.conj_mem_of_conj_mem hg (hb'.symm ▸ hb) hw
    rw [hb'] at h
    exact (mem_smul_pointwise_iff_exists _ _ _).2 ⟨_, h, by simp [mul_assoc]⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hw
    exact hD.conj_mem_of_conj_mem hb hg hu

/-- **The order of `C_G(a)`**: `|C_G(a)| = |H a| * |C_L(a)|`, since `C_G(a) = H a ⋊ C_L(a)`. -/
theorem natCard_centralizer (hD : DadeDatum L A H) (ha : a ∈ A) :
    Nat.card (centralizer {a}) = Nat.card (H a) * Nat.card (L ⊓ centralizer {a} : Subgroup G) := by
  have h := card_doubleCoset_mul_card_inf_conj_smul 1 (L ⊓ centralizer {a}) (H a)
  rw [map_one, one_smul, hD.inf_eq_bot a ha, card_bot, mul_one, DoubleCoset.doubleCoset,
    Set.singleton_one, mul_one, hD.mul_eq_centralizer a ha] at h
  exact h

/-- **The number of elements conjugating `b` into `A`** is `|L| * |H b|`. -/
theorem natCard_conj_mem (hD : DadeDatum L A H) (hb : b ∈ A) :
    Nat.card {g : G // g * b * g⁻¹ ∈ A} = Nat.card L * Nat.card (H b) := by
  rcases finite_or_infinite L with hL | hL
  · have h := card_doubleCoset_mul_card_inf_conj_smul 1 (centralizer {b}) L
    rw [map_one, one_smul, DoubleCoset.doubleCoset, Set.singleton_one, mul_one,
      hD.natCard_centralizer hb, ← mul_assoc] at h
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g => hD.conj_mem_iff hb)]
    have : Finite (L ⊓ centralizer {b} : Subgroup G) :=
      Finite.of_injective _ (inclusion_injective (inf_le_left : L ⊓ centralizer {b} ≤ L))
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h
  · -- Every element of `L` conjugates `b` into `A`, so both sides vanish.
    have : Infinite {g : G // g * b * g⁻¹ ∈ A} :=
      Infinite.of_injective (fun l : L => ⟨l, hD.conj_mem b hb l l.property⟩)
        fun x y h => Subtype.ext (Subtype.mk.inj h)
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite (α := L), zero_mul]

end DadeDatum

/-! ### The Dade map -/

section Map

variable (k : Type*) [Semiring k] (L : Subgroup G) (A : Set G) (H : G → Subgroup G)

open Classical in
/-- **The Dade map** `CF(L, A) → CF(G)` (Peterfalvi, Definition (2.5)): the class function of `G`
taking the value `f a` at every conjugate of `a * u` with `a ∈ A` and `u ∈ H a`, and vanishing off
the Dade support. Under Dade data the base point `a` is determined up to `L`-conjugacy, so the value
is well defined (`TauCeti.DadeDatum.dadeMap_apply_of_isConj`). -/
noncomputable def dadeMap : supportedClassFunctions k L A →ₗ[k] ClassFunction k G where
  toFun f := ClassFunction.ofConjClasses fun c =>
    if h : ∃ a : L, (a : G) ∈ A ∧ ∃ u ∈ H a, ConjClasses.mk ((a : G) * u) = c then
      f.val.val h.choose else 0
  map_add' f g := by
    ext x
    simp only [ClassFunction.ofConjClasses_apply, Submodule.coe_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' r f := by
    ext x
    simp only [ClassFunction.ofConjClasses_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> simp

variable {k L A H}

open Classical in
private theorem dadeMap_apply (f : supportedClassFunctions k L A) (x : G) :
    (dadeMap k L A H f).val x =
      if h : ∃ a : L, (a : G) ∈ A ∧ ∃ u ∈ H a, ConjClasses.mk ((a : G) * u) = ConjClasses.mk x then
        f.val.val h.choose else 0 := by
  simp only [dadeMap, LinearMap.coe_mk, AddHom.coe_mk, ClassFunction.ofConjClasses_apply]

/-- **The Dade map vanishes off the Dade support.** -/
theorem dadeMap_apply_of_notMem (f : supportedClassFunctions k L A) {x : G}
    (hx : x ∉ dadeSupport A H) : (dadeMap k L A H f).val x = 0 := by
  rw [dadeMap_apply, dite_eq_right]
  rintro ⟨a, ha, u, hu, hau⟩
  exact hx (mem_dadeSupport_iff.2 ⟨a, ha, u, hu, ConjClasses.mk_eq_mk_iff_isConj.1 hau⟩)

/-- **The values of the Dade map** (Peterfalvi, Definition (2.5)): at a conjugate of `a * u`, with
`a ∈ A` and `u ∈ H a`, the Dade map of `f` takes the value `f a`. -/
theorem DadeDatum.dadeMap_apply_of_isConj (hD : DadeDatum L A H) (f : supportedClassFunctions k L A)
    {a : L} (ha : (a : G) ∈ A) {u x : G} (hu : u ∈ H a) (hx : IsConj ((a : G) * u) x) :
    (dadeMap k L A H f).val x = f.val.val a := by
  have hex : ∃ a : L, (a : G) ∈ A ∧ ∃ u ∈ H a, ConjClasses.mk ((a : G) * u) = ConjClasses.mk x :=
    ⟨a, ha, u, hu, ConjClasses.mk_eq_mk_iff_isConj.2 hx⟩
  rw [dadeMap_apply, dite_eq_left hex]
  obtain ⟨hb, v, hv, hbv⟩ := hex.choose_spec
  obtain ⟨g, hg⟩ := isConj_iff.1 ((ConjClasses.mk_eq_mk_iff_isConj.1 hbv).trans hx.symm)
  have hgb := ((hD.conj_mul_eq_mul_iff hb ha hv hu g).1 hg).1
  obtain ⟨l, hl, hlb⟩ := hD.fusion _ hb _ ha (isConj_iff.2 ⟨g, hgb⟩)
  exact ClassFunction.eq_of_isConj f.val (isConj_iff.2 ⟨⟨l, hl⟩, Subtype.ext hlb⟩)

/-- The Dade map of `f` takes the value `f a` at `a * u`, for `a ∈ A` and `u ∈ H a`. -/
theorem DadeDatum.dadeMap_apply_mul (hD : DadeDatum L A H) (f : supportedClassFunctions k L A)
    {a : L} (ha : (a : G) ∈ A) {u : G} (hu : u ∈ H a) :
    (dadeMap k L A H f).val (a * u) = f.val.val a :=
  hD.dadeMap_apply_of_isConj f ha hu (IsConj.refl _)

/-- **The Dade map extends `f` on `A`**: at `a ∈ A` the Dade map of `f` takes the value `f a`. -/
theorem DadeDatum.dadeMap_apply_of_mem (hD : DadeDatum L A H) (f : supportedClassFunctions k L A)
    {a : L} (ha : (a : G) ∈ A) : (dadeMap k L A H f).val a = f.val.val a :=
  hD.dadeMap_apply_of_isConj f ha (H a).one_mem (by rw [mul_one])

/-- **The Dade map is constant on each coset `a • H a`**, `a ∈ A`. -/
theorem DadeDatum.dadeMap_apply_mul_eq (hD : DadeDatum L A H) (f : supportedClassFunctions k L A)
    {a u : G} (ha : a ∈ A) (hu : u ∈ H a) :
    (dadeMap k L A H f).val (a * u) = (dadeMap k L A H f).val a :=
  (hD.dadeMap_apply_mul f (a := ⟨a, (hD.subset ha).1⟩) ha hu).trans
    (hD.dadeMap_apply_of_mem f (a := ⟨a, (hD.subset ha).1⟩) ha).symm

end Map

/-! ### Sums over the Dade support -/

namespace DadeDatum

variable {L : Subgroup G} {A : Set G} {H : G → Subgroup G}

/-- The union of the cosets `a • H a`, `a ∈ A`, whose conjugates make up the Dade support. -/
private def cosets (A : Set G) (H : G → Subgroup G) : Set G :=
  {y | ∃ a ∈ A, ∃ u ∈ H a, a * u = y}

/-- The number of elements conjugating `x` into one of the cosets `a • H a`. -/
private noncomputable def fiberCount (A : Set G) (H : G → Subgroup G) (x : G) : ℕ :=
  Nat.card {g : G // g * x * g⁻¹ ∈ cosets A H}

private theorem fiberCount_conj (A : Set G) (H : G → Subgroup G) (c x : G) :
    fiberCount A H (c * x * c⁻¹) = fiberCount A H x :=
  Nat.card_congr <| (Equiv.mulRight c).subtypeEquiv fun g => by
    simp only [Equiv.coe_mulRight]
    rw [show g * c * x * (g * c)⁻¹ = g * (c * x * c⁻¹) * g⁻¹ by group]

/-- A conjugate of `b * v` lies in one of the cosets exactly when the same conjugate of `b` lies
in `A`. -/
private theorem conj_mul_mem_cosets_iff (hD : DadeDatum L A H) {b v : G} (hb : b ∈ A)
    (hv : v ∈ H b) (g : G) : g * (b * v) * g⁻¹ ∈ cosets A H ↔ g * b * g⁻¹ ∈ A := by
  refine ⟨fun ⟨c, hc, w, hw, h⟩ => ?_, fun hg => ⟨_, hg, _, hD.conj_mem_of_conj_mem hb hg hv, ?_⟩⟩
  · rw [((hD.conj_mul_eq_mul_iff hb hc hv hw g).1 h.symm).1]
    exact hc
  · group

private theorem fiberCount_mul (hD : DadeDatum L A H) {b v : G} (hb : b ∈ A)
    (hv : v ∈ H b) : fiberCount A H (b * v) = Nat.card L * Nat.card (H b) := by
  rw [fiberCount, Nat.card_congr (Equiv.subtypeEquivRight (hD.conj_mul_mem_cosets_iff hb hv)),
    hD.natCard_conj_mem hb]

private theorem fiberCount_ne_zero (hD : DadeDatum L A H) [Finite G] {x : G}
    (hx : x ∈ dadeSupport A H) : fiberCount A H x ≠ 0 := by
  obtain ⟨a, ha, u, hu, hx⟩ := mem_dadeSupport_iff.1 hx
  obtain ⟨c, rfl⟩ := isConj_iff.1 hx
  rw [fiberCount_conj, hD.fiberCount_mul ha hu]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

open Classical in
/-- Summing over the cosets `a • H a` is summing over the pairs `(a, u)`. -/
private theorem sum_cosets (hD : DadeDatum L A H) [Fintype G] [Fintype L] {M : Type*}
    [AddCommMonoid M] (Q : G → M) :
    ∑ y, (if y ∈ cosets A H then Q y else 0) =
      ∑ l : L, if (l : G) ∈ A then ∑ v, (if v ∈ H l then Q (l * v) else 0) else 0 := by
  have hy (y : G) : (if y ∈ cosets A H then Q y else 0) =
      ∑ l : L, if (l : G) ∈ A ∧ (l : G)⁻¹ * y ∈ H l then Q y else 0 := by
    split_ifs with hyU
    · obtain ⟨a, ha, u, hu, rfl⟩ := hyU
      rw [Finset.sum_eq_single_of_mem ⟨a, (hD.subset ha).1⟩ (Finset.mem_univ _)]
      · simp [ha, hu]
      · rintro l - hla
        refine ite_eq_right fun ⟨hl, hlu⟩ => hla (Subtype.ext ?_)
        have h := (hD.conj_mul_eq_mul_iff hl ha hlu hu 1).1 (by group)
        simpa using h.1
    · refine (Finset.sum_eq_zero fun l _ => ite_eq_right fun ⟨hl, hlu⟩ => hyU ?_).symm
      exact ⟨l, hl, _, hlu, mul_inv_cancel_left _ _⟩
  simp_rw [hy]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [← Equiv.sum_comp (Equiv.mulLeft (l : G))]
    simp [hl]
  · simp [hl]

variable {k : Type*} [Field k] [CharZero k] [Fintype G]

open Classical in
/-- On the coset `l • H l` the weighted summand `P (l * v) / fiberCount (l * v)` is
`P l / (|L| * |H l|)`, and the coset has `|H l|` points. -/
private theorem natCard_mul_sum_coset (hD : DadeDatum L A H) (P : G → k)
    (hPH : ∀ a ∈ A, ∀ u ∈ H a, P (a * u) = P a) {l : L} (hl : (l : G) ∈ A) :
    (Nat.card L : k) * ∑ v, (if v ∈ H l then P (l * v) / fiberCount A H (l * v) else 0) =
      P l := by
  have hL : (Nat.card L : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hHl : (Nat.card (H l) : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hsum : ∑ v : G, (if v ∈ H l then P (l * v) / fiberCount A H (l * v) else 0) =
      ∑ v : G, (if v ∈ H (l : G) then (1 : k) else 0) *
        (P l / (Nat.card L * Nat.card (H l))) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · simp [hD.fiberCount_mul hl hv, hPH _ hl _ hv]
    · simp
  rw [hsum, ← Finset.sum_mul, Finset.sum_boole, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  field_simp

open Classical in
/-- **Integration over the Dade support**: a class function of `G` vanishing off the Dade support
and constant on each coset `a • H a` has total `|G| / |L|` times its total over `A`. -/
private theorem natCard_mul_sum_eq (hD : DadeDatum L A H) [Fintype L] (P : ClassFunction k G)
    (hP0 : ∀ x, x ∉ dadeSupport A H → P.val x = 0)
    (hPH : ∀ a ∈ A, ∀ u ∈ H a, P.val (a * u) = P.val a) :
    (Nat.card L : k) * ∑ x, P.val x =
      Nat.card G * ∑ l : L, if (l : G) ∈ A then P.val l else 0 := by
  classical
  set N : G → k := fun x => (fiberCount A H x : k)
  have hN (x : G) : ∑ g : G, (if g * x * g⁻¹ ∈ cosets A H then (1 : k) else 0) = N x := by
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    simp only [N, fiberCount]
  -- Each `x` in the Dade support is counted `N x` times by the elements conjugating it into the
  -- cosets, so `∑ x, P x = ∑ g, ∑ x, [g * x * g⁻¹ ∈ cosets] * P x / N x`.
  have hsplit : ∑ x, P.val x =
      ∑ g : G, ∑ x, (if g * x * g⁻¹ ∈ cosets A H then P.val x / N x else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ dadeSupport A H
    · have hNx : N x ≠ 0 := Nat.cast_ne_zero.2 (hD.fiberCount_ne_zero hx)
      calc P.val x = N x * (P.val x / N x) := (mul_div_cancel₀ _ hNx).symm
        _ = _ := by simp_rw [← hN, Finset.sum_mul, boole_mul]
    · simp [hP0 x hx]
  -- Conjugating by `g` permutes `G`, so each inner sum is the same sum over the cosets.
  have hconj (g : G) : ∑ x, (if g * x * g⁻¹ ∈ cosets A H then P.val x / N x else 0) =
      ∑ y, (if y ∈ cosets A H then P.val y / N y else 0) := by
    conv_rhs => rw [← Equiv.sum_comp (MulAut.conj g).toEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [N, fiberCount_conj]
  have hcoset (l : L) : (Nat.card L : k) * (if (l : G) ∈ A then
      ∑ v, (if v ∈ H l then P.val (l * v) / N (l * v) else 0) else 0) =
        if (l : G) ∈ A then P.val l else 0 := by
    split_ifs with hl
    · exact hD.natCard_mul_sum_coset P.val hPH hl
    · simp
  simp_rw [hsplit, hconj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hD.sum_cosets, mul_left_comm (Nat.card L : k), Finset.mul_sum,
    hcoset]

/-- **Dade reciprocity, bilinear form** (Peterfalvi (2.7)): for a class function `ψ` of `G`
constant on each coset `a • H a`, the normalized sum over `G` of the Dade map of `f` times `ψ` is
the normalized sum over `L` of `f` times the restriction of `ψ` to `L`. -/
theorem sum_dadeMap_mul (hD : DadeDatum L A H) [Fintype L] (f : supportedClassFunctions k L A)
    (ψ : ClassFunction k G) (hψ : ∀ a ∈ A, ∀ u ∈ H a, ψ.val (a * u) = ψ.val a) :
    (Nat.card G : k)⁻¹ * ∑ g, (dadeMap k L A H f).val g * ψ.val g =
      (Nat.card L : k)⁻¹ * ∑ l : L, f.val.val l * ψ.val l := by
  classical
  set T := dadeMap k L A H f
  have h := hD.natCard_mul_sum_eq
    ⟨fun x => T.val x * ψ.val x, ClassFunction.mem_iff.2 fun x c => by simp⟩
    (fun x hx => by simp [T, dadeMap_apply_of_notMem f hx])
    (fun a ha u hu => by simp only [T, hD.dadeMap_apply_mul_eq f ha hu, hψ a ha u hu])
  have hsum : ∑ l : L, (if (l : G) ∈ A then T.val l * ψ.val l else 0) =
      ∑ l : L, f.val.val l * ψ.val l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rw [hD.dadeMap_apply_of_mem f hl]
    · rw [mem_supportedClassFunctions.1 f.property l hl, zero_mul]
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hL : (Nat.card L : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  simp only at h
  rw [hsum] at h
  field_simp
  linear_combination h

variable [StarRing k]

/-- **Dade reciprocity** (Peterfalvi (2.7)): for a class function `φ` of `G` constant on each
coset `a • H a`, the normalized Hermitian pairing of the Dade map of `f` with `φ` is the pairing of
`f` with the restriction of `φ` to `L`. -/
theorem sum_dadeMap_mul_star (hD : DadeDatum L A H) [Fintype L] (f : supportedClassFunctions k L A)
    (φ : ClassFunction k G) (hφ : ∀ a ∈ A, ∀ u ∈ H a, φ.val (a * u) = φ.val a) :
    (Nat.card G : k)⁻¹ * ∑ g, (dadeMap k L A H f).val g * star (φ.val g) =
      (Nat.card L : k)⁻¹ * ∑ l : L, f.val.val l * star (φ.val l) := by
  have h := hD.sum_dadeMap_mul f (ClassFunction.map (starRingEnd k) φ) fun a ha u hu => by
    simp only [ClassFunction.map_apply, hφ a ha u hu]
  simpa only [ClassFunction.map_apply, starRingEnd_apply] using h

/-- **The Dade map is an isometry** (Peterfalvi (2.6)(a)): it preserves the normalized Hermitian
pairing, `⟨τ f, τ h⟩_G = ⟨f, h⟩_L`. -/
theorem sum_dadeMap_mul_star_dadeMap (hD : DadeDatum L A H) [Fintype L]
    (f h : supportedClassFunctions k L A) :
    (Nat.card G : k)⁻¹ * ∑ g, (dadeMap k L A H f).val g * star ((dadeMap k L A H h).val g) =
      (Nat.card L : k)⁻¹ * ∑ l : L, f.val.val l * star (h.val.val l) := by
  rw [hD.sum_dadeMap_mul_star f _ fun a ha u hu => ?_]
  · refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    by_cases hl : (l : G) ∈ A
    · rw [hD.dadeMap_apply_of_mem h hl]
    · rw [mem_supportedClassFunctions.1 f.property l hl, zero_mul, zero_mul]
  · exact hD.dadeMap_apply_mul_eq h ha hu

/-- **The Dade map is determined by its values and its norm**: a class function of `G` taking the
value `f a` at each `a * u`, `a ∈ A`, `u ∈ H a`, and having the same normalized norm as `f` is the
Dade map of `f`. Agreeing with the Dade map on the Dade support already accounts for the whole
norm, so it vanishes off the support. -/
theorem eq_dadeMap {K : Type*} [RCLike K] (hD : DadeDatum L A H) [Fintype L]
    {f : supportedClassFunctions K L A} {φ : ClassFunction K G}
    (hval : ∀ a : L, (a : G) ∈ A → ∀ u ∈ H a, φ.val (a * u) = f.val.val a)
    (hnorm : (Nat.card G : K)⁻¹ * ∑ g, φ.val g * star (φ.val g) =
      (Nat.card L : K)⁻¹ * ∑ l : L, f.val.val l * star (f.val.val l)) :
    φ = dadeMap K L A H f := by
  set T := dadeMap K L A H f
  set D : G → K := fun x => φ.val x - T.val x
  -- Off the Dade support `T` vanishes, and on it `D` does.
  have hsplit (x : G) : φ.val x * star (φ.val x) = T.val x * star (T.val x) + D x * star (D x) := by
    by_cases hx : x ∈ dadeSupport A H
    · obtain ⟨a, ha, u, hu, hx⟩ := mem_dadeSupport_iff.1 hx
      have hφT : φ.val x = T.val x := by
        rw [← ClassFunction.eq_of_isConj φ hx, hval ⟨a, (hD.subset ha).1⟩ ha u hu,
          hD.dadeMap_apply_of_isConj f (a := ⟨a, (hD.subset ha).1⟩) ha hu hx]
      simp [D, hφT]
    · simp [D, T, dadeMap_apply_of_notMem f hx]
  have hG : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hzero : ∑ x, D x * star (D x) = 0 := by
    have h := hnorm.trans (hD.sum_dadeMap_mul_star_dadeMap f f).symm
    rw [mul_right_inj' (inv_ne_zero hG), Finset.sum_congr rfl fun x _ => hsplit x,
      Finset.sum_add_distrib] at h
    linear_combination h
  have hnormsq : ∑ x, ‖D x‖ ^ 2 = 0 := by
    refine RCLike.ofReal_injective (K := K) ?_
    simpa [RCLike.ofReal_sum, ← starRingEnd_apply, RCLike.mul_conj] using hzero
  ext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 hnormsq x
    (Finset.mem_univ x)
  simpa [D, sub_eq_zero] using hx

end DadeDatum

end TauCeti
