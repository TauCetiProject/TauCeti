/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Geometry.Symplectic.Annulus.Block
public import TauCeti.Geometry.Symplectic.Annulus.Block.Face
public import TauCeti.Geometry.Symplectic.Annulus.PairDeformation

/-!
# The block of configurations is the closing block of broken orbits

Let `F_0, …, F_(n-1)` be maps of the strip `ℝ × [0, 1]` with first components `X_k`, commuting with
the deck translation `(x, y) ↦ (x + 1, y)` and injective in the momentum: `y ↦ X_k(x, y)` is
injective on `[0, 1]`, as for twist maps. The finite-action proof of the Poincaré–Birkhoff theorem
describes the same compact set of configurations in two coordinate systems.

* In **position coordinates** it is the block `TauCeti.quotientCyclicBlock W` of
  `TauCeti.Geometry.Symplectic.Annulus.Block`: the classes, modulo the diagonal integers, of the
  configurations `q : ℤ/n → ℝ` whose every edge `(q_k, q_(k+1))` lies in the band
  `W_k = {(x, X_k(x, y)) | y ∈ [0, 1]}` of `F_k`. The negative gradient flow of the cyclic action
  lives here.
* In **momentum coordinates** it is the closing block
  `TauCeti.cubeLevelSet (TauCeti.annulusClosingDefect F n P)` of
  `TauCeti.Geometry.Symplectic.Annulus.PairDeformation`: the starting points `x mod 1` and incoming
  momenta `y ∈ [0, 1]^n`, split into those `u` of the positive factors `k ∈ P` and those `v` of the
  negative ones, whose broken orbit `x_(k+1) = X_k(x_k, y_k)` closes up, `x_n = x_0`. Its
  deformation onto the circle of diagonal roots lives here.

This file identifies the two. The positions `x_0, …, x_(n-1)` of the broken orbit form the
configuration `TauCeti.stripBrokenOrbitConfig F n x y : ℤ/n → ℝ`, and the map

`(x mod 1, v, u) ↦ [x_0, …, x_(n-1)]`

is a homeomorphism from the closing block onto the block of configurations
(`TauCeti.annulusClosingBlockHomeomorph`). Its inverse reads off the starting point `q_0 mod 1`
and the momenta `y_k`, the unique `y_k ∈ [0, 1]` with `X_k(q_k, y_k) = q_(k+1)`
(`TauCeti.annulusClosingBlockHomeomorph_symm_apply_mk`).

The homeomorphism carries the exit set of the isolating block onto the faces of the cube of
negative momenta: a configuration has the momentum of some negative factor on a face, that is, its
edge `(q_k, q_(k+1))` lies on one of the two boundary curves `{(x, X_k(x, c))}`, `c ∈ {0, 1}`, of
the band, exactly when its point of the closing block lies over
`(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` (`TauCeti.annulusClosingBlockHomeomorph_apply_mem_iff`). When `S_k`
generates `F_k` in the convention `y = -∂₁ S_k(x, X)`, this momentum is `-∂₁ S_k(q_k, q_(k+1))`
(`TauCeti.IsStripGenerating.mem_image_stripTwistCoord_iff`), so the exit set is the one of
`TauCeti.exitTime_eq_zero_iff_exists_stripGeneratingSource_snd_mem`
(`TauCeti.exists_stripGeneratingSource_snd_mem_iff_annulusClosingBlockHomeomorph_symm_mem`).

Composing with the deformation of the closing block, the block of configurations is fibre homotopy
equivalent over `(ℝ / ℤ) × [0, 1]^(n ∖ P)` to its base
(`TauCeti.quotientCyclicBlockFiberHomotopyEquiv`), through the projection recording the starting
point and the negative momenta (`TauCeti.quotientCyclicBlockProj`), whose first component is the
circle coordinate `q_0 mod 1` of the diagonal quotient (`TauCeti.quotientCyclicBlockProj_fst`).
The exit set is the preimage of `(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` under that projection
(`TauCeti.quotientCyclicBlockProj_mem_iff`), so restricting over this subset of the base gives a
homotopy equivalence of pairs

`(K, L) ≃ ((ℝ / ℤ) × [0, 1]^(n ∖ P), (ℝ / ℤ) × ∂[0, 1]^(n ∖ P))`

commuting with the projections to the circle, where `K` is the block of configurations of the
negative gradient flow and `L` its exit set.

## Main definitions

* `TauCeti.stripBrokenOrbitConfig F n x y`: the positions of the broken orbit as a configuration.
* `TauCeti.annulusClosingBlockHomeomorph`: the homeomorphism from the closing block onto the block
  of configurations.
* `TauCeti.quotientCyclicBlockProj`: the projection of the block of configurations to the starting
  point and the negative momenta.
* `TauCeti.quotientCyclicBlockFiberHomotopyEquiv`: the fibre homotopy equivalence of the block of
  configurations with its base.

## Main results

* `TauCeti.stripBrokenOrbitConfig_mem_cyclicBlock`,
  `TauCeti.stripBrokenOrbitConfig_eq_of_forall_fst_apply_eq`: closing broken orbits are block
  configurations, and every block configuration arises this way.
* `TauCeti.coe_annulusClosingBlockHomeomorph_apply`,
  `TauCeti.annulusClosingBlockHomeomorph_symm_apply_mk`: the homeomorphism and its inverse.
* `TauCeti.annulusClosingBlockHomeomorph_apply_mem_iff`,
  `TauCeti.exists_stripGeneratingSource_snd_mem_iff_annulusClosingBlockHomeomorph_symm_mem`: it
  carries the exit set onto the faces of the cube of negative momenta.
* `TauCeti.quotientCyclicBlockProj_fst`, `TauCeti.quotientCyclicBlockProj_mem_iff`: the projection
  commutes with the projections to the circle, and the exit set is the preimage of the faces.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

open Set Function unitInterval

namespace TauCeti

variable {F : ℕ → ℝ × ℝ → ℝ × ℝ} {n : ℕ} [NeZero n]

/-! ### The positions of a broken orbit -/

variable (F n) in
/-- The positions `x_0, …, x_(n-1)` of the broken orbit of the chain `F 0, …, F (n - 1)` starting
at `x` with incoming momenta `y`, as a configuration indexed by `ℤ/n`: its value at `k` is the
position `x_k` after the first `k` steps. -/
def stripBrokenOrbitConfig (x : ℝ) (y : Fin n → ℝ) : ZMod n → ℝ :=
  fun k ↦ stripBrokenOrbitEnd F k.val x (Fin.take k.val (ZMod.val_lt k).le y)

omit [NeZero n] in
/-- Taking the first `m` momenta only depends on `m`. -/
private theorem stripBrokenOrbitEnd_take_congr {x : ℝ} {y : Fin n → ℝ} {m m' : ℕ} (h : m = m')
    (hm : m ≤ n) (hm' : m' ≤ n) :
    stripBrokenOrbitEnd F m x (Fin.take m hm y) = stripBrokenOrbitEnd F m' x (Fin.take m' hm' y) :=
  by subst h; rfl

omit [NeZero n] in
/-- One more step of a broken orbit. -/
private theorem stripBrokenOrbitEnd_take_succ {x : ℝ} {y : Fin n → ℝ} {k : ℕ} (hk : k < n) :
    stripBrokenOrbitEnd F (k + 1) x (Fin.take (k + 1) hk y) =
      (F k (stripBrokenOrbitEnd F k x (Fin.take k hk.le y), y ⟨k, hk⟩)).1 := by
  rw [stripBrokenOrbitEnd_succ]
  rfl

/-- The position `x_k`, `k < n`, of a broken orbit is the end of its first `k` steps. -/
theorem stripBrokenOrbitConfig_natCast {x : ℝ} {y : Fin n → ℝ} {k : ℕ} (hk : k < n) :
    stripBrokenOrbitConfig F n x y k = stripBrokenOrbitEnd F k x (Fin.take k hk.le y) :=
  stripBrokenOrbitEnd_take_congr (ZMod.val_cast_of_lt hk) _ _

/-- A broken orbit starts at its starting position. -/
@[simp]
theorem stripBrokenOrbitConfig_zero (x : ℝ) (y : Fin n → ℝ) :
    stripBrokenOrbitConfig F n x y 0 = x := by
  simpa using stripBrokenOrbitConfig_natCast (F := F) (x := x) (y := y) (k := 0) n.pos_of_neZero

/-- **The chain equations of a closing broken orbit.** If the broken orbit starting at `x` with
momenta `y` closes up, its positions satisfy `X_k(x_k, y_k) = x_(k+1)` for every `k ∈ ℤ/n`,
including the closing step `X_(n-1)(x_(n-1), y_(n-1)) = x_0`. -/
theorem fst_apply_stripBrokenOrbitConfig {x : ℝ} {y : Fin n → ℝ}
    (h₀ : stripClosingDefect F n x y = 0) (k : Fin n) :
    (F k (stripBrokenOrbitConfig F n x y k, y k)).1 = stripBrokenOrbitConfig F n x y (k + 1) := by
  rw [stripBrokenOrbitConfig_natCast k.isLt, ← stripBrokenOrbitEnd_take_succ k.isLt]
  rcases (Nat.succ_le_of_lt k.isLt).lt_or_eq with hlt | heq
  · rw [← Nat.cast_succ, stripBrokenOrbitConfig_natCast hlt]
  · rw [← Nat.cast_succ, heq, ZMod.natCast_self, stripBrokenOrbitConfig_zero,
      stripBrokenOrbitEnd_take_congr heq _ le_rfl, Fin.take_eq_self, ← sub_eq_zero]
    rwa [stripClosingDefect_def] at h₀

omit [NeZero n] in
/-- The positions of the broken orbit of the momenta of a configuration are its positions. -/
private theorem stripBrokenOrbitEnd_take_eq_of_forall_fst_apply_eq {q : ZMod n → ℝ}
    {y : ZMod n → ℝ} (hy : ∀ k : ZMod n, (F k.val (q k, y k)).1 = q (k + 1)) :
    ∀ k (hk : k ≤ n), stripBrokenOrbitEnd F k (q 0) (Fin.take k hk fun k ↦ y k) = q k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [stripBrokenOrbitEnd_take_succ hk,
      stripBrokenOrbitEnd_take_eq_of_forall_fst_apply_eq hy k (Nat.le_of_succ_le hk),
      Nat.cast_succ, ← hy, ZMod.val_cast_of_lt hk]

/-- **Block configurations are broken orbits.** If `y : ℤ/n → ℝ` are momenta of the configuration
`q`, `X_k(q_k, y_k) = q_(k+1)` for every `k`, then `q` is the configuration of the broken orbit
starting at `q_0` with these momenta. -/
theorem stripBrokenOrbitConfig_eq_of_forall_fst_apply_eq {q : ZMod n → ℝ} {y : ZMod n → ℝ}
    (hy : ∀ k : ZMod n, (F k.val (q k, y k)).1 = q (k + 1)) :
    stripBrokenOrbitConfig F n (q 0) (fun k ↦ y k) = q := by
  funext k
  rw [← ZMod.natCast_zmod_val k, stripBrokenOrbitConfig_natCast (ZMod.val_lt k),
    stripBrokenOrbitEnd_take_eq_of_forall_fst_apply_eq hy _ (ZMod.val_lt k).le]

omit [NeZero n] in
/-- The broken orbit of the momenta of a configuration closes up. -/
theorem stripClosingDefect_eq_zero_of_forall_fst_apply_eq {q : ZMod n → ℝ} {y : ZMod n → ℝ}
    (hy : ∀ k : ZMod n, (F k.val (q k, y k)).1 = q (k + 1)) :
    stripClosingDefect F n (q 0) (fun k ↦ y k) = 0 := by
  rw [stripClosingDefect_def, ← Fin.take_eq_self (fun k : Fin n ↦ y k),
    stripBrokenOrbitEnd_take_eq_of_forall_fst_apply_eq hy n le_rfl, ZMod.natCast_self, sub_self]

/-- **Deck translations of broken orbits.** If every factor commutes with the translation by `a`
in the position, at the heights in `J`, then translating the starting position of a broken orbit
with momenta in `J` translates all its positions. -/
theorem stripBrokenOrbitConfig_add {J : Set ℝ} {a : ℝ}
    (hF : ∀ k < n, ∀ x, ∀ t ∈ J, (F k (x + a, t)).1 = (F k (x, t)).1 + a) {x : ℝ}
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ J) (k : ZMod n) :
    stripBrokenOrbitConfig F n (x + a) y k = stripBrokenOrbitConfig F n x y k + a :=
  stripBrokenOrbitEnd_add (fun j hj ↦ hF j (hj.trans (ZMod.val_lt k))) fun _ ↦ hy _

/-- The positions of a broken orbit are jointly continuous in the starting position and the
momenta in `J`, when the first component of every factor is continuous on the strip `ℝ × J`. -/
theorem continuousOn_stripBrokenOrbitConfig {J : Set ℝ}
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ J)) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ stripBrokenOrbitConfig F n p.1 p.2)
      (univ ×ˢ univ.pi fun _ ↦ J) := by
  refine continuousOn_pi.2 fun k ↦ ?_
  have h := (contDiffOn_stripBrokenOrbitEnd (m := 0) (n := k.val) (J := J) (F := F)
    fun j hj ↦ contDiffOn_zero.2 (hc j (hj.trans (ZMod.val_lt k)))).continuousOn
  have ht : Continuous fun y : Fin n → ℝ ↦ Fin.take k.val (ZMod.val_lt k).le y :=
    continuous_pi fun i ↦ continuous_apply (Fin.castLE _ i)
  exact h.comp (continuous_fst.prodMk (ht.comp continuous_snd)).continuousOn
    fun p hp ↦ ⟨trivial, fun i _ ↦ hp.2 _ trivial⟩

/-! ### The block of configurations and the closing block -/

section Block

variable {P : Set ℕ} [DecidablePred (· ∈ P)]

omit [NeZero n] in
/-- The integer deck translations of the first components of the factors. -/
private theorem fst_apply_add_intCast
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1) (m : ℤ) :
    ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + m, t)).1 = (F k (x, t)).1 + m := by
  intro k hk x t ht
  have hper : Periodic (fun x ↦ (F k (x, t)).1 - x) 1 := fun x ↦ by
    simp only [hF k hk x t ht]
    ring
  have h := hper.int_mul m x
  simp only [mul_one] at h
  linarith

/-- **Closing broken orbits are block configurations.** The positions of a broken orbit with
momenta in `[0, 1]` which closes up form a configuration whose every edge `(x_k, x_(k+1))` lies in
the band `{(x, X_k(x, y)) | y ∈ [0, 1]}` of `F_k`. -/
theorem stripBrokenOrbitConfig_mem_cyclicBlock {x : ℝ} {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) (h₀ : stripClosingDefect F n x y = 0) :
    stripBrokenOrbitConfig F n x y ∈
      cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) := by
  refine mem_cyclicBlock.2 fun k ↦
    ⟨(stripBrokenOrbitConfig F n x y k, y ⟨k.val, ZMod.val_lt k⟩), hy _, ?_⟩
  have h := fst_apply_stripBrokenOrbitConfig h₀ ⟨k.val, ZMod.val_lt k⟩
  simp only [ZMod.natCast_zmod_val] at h
  simp [h]

omit [NeZero n] in
/-- **Block configurations have momenta.** Every configuration of the block of the bands of the
factors has momenta `y_k ∈ [0, 1]` with `X_k(q_k, y_k) = q_(k+1)` for every `k`. -/
theorem exists_forall_fst_apply_eq_of_mem_cyclicBlock {q : ZMod n → ℝ}
    (hq : q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    ∃ y : ZMod n → I, ∀ k, (F k.val (q k, y k)).1 = q (k + 1) := by
  choose p hp hpq using mem_cyclicBlock.1 hq
  refine ⟨fun k ↦ ⟨(p k).2, hp k⟩, fun k ↦ ?_⟩
  have h := hpq k
  simp only [stripTwistCoord_apply, Prod.mk.injEq] at h
  rw [← h.2, ← h.1]

/-- The momenta of a closing broken orbit are determined by its positions modulo an integer
translation: if `X_j(x_j + m, t) = x_(j+1) + m` for some `t ∈ [0, 1]`, then `t = y_j`. -/
private theorem eq_of_fst_apply_add_intCast_eq
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hinj : ∀ k < n, ∀ x, InjOn (fun t ↦ (F k (x, t)).1) (Icc 0 1)) {x : ℝ} {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) (h₀ : stripClosingDefect F n x y = 0) (j : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (m : ℤ)
    (h : (F j (stripBrokenOrbitConfig F n x y j + m, t)).1 =
      stripBrokenOrbitConfig F n x y (j + 1) + m) :
    t = y j := by
  rw [fst_apply_add_intCast hF m j j.isLt _ t ht, add_left_inj,
    ← fst_apply_stripBrokenOrbitConfig h₀ j] at h
  exact hinj j j.isLt _ ht (hy j) h

/-- The class of the configuration of a broken orbit only depends on the class of its starting
point modulo `1`. -/
private theorem mk_stripBrokenOrbitConfig_equivIco_coe
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1) (x : ℝ)
    {y : Fin n → ℝ} (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    (stripBrokenOrbitConfig F n (AddCircle.equivIco 1 0 (x : AddCircle (1 : ℝ))) y :
        (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) =
      stripBrokenOrbitConfig F n x y := by
  have hx : (AddCircle.equivIco 1 0 (x : AddCircle (1 : ℝ)) : ℝ) = x + (-⌊x⌋ : ℤ) := by
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.fract, Int.cast_neg, sub_eq_add_neg]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨⌊x⌋, funext fun k ↦ ?_⟩
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.one_apply]
  rw [hx, stripBrokenOrbitConfig_add (fst_apply_add_intCast hF _) hy]
  push_cast
  ring

variable (F n P) in
/-- The configuration, modulo the diagonal integers, of the broken orbit starting at `x mod 1`
with momenta `v` of the negative factors and `u` of the positive ones. -/
private noncomputable def closingBlockConfig
    (p : (AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I)) ×
      ({i : Fin n // (i : ℕ) ∈ P} → I)) :
    (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ) :=
  stripBrokenOrbitConfig F n (AddCircle.equivIco 1 0 p.1.1) (stripInputs P p.2 p.1.2)

private theorem closingBlockConfig_coe
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1) (x : ℝ)
    (v : {i : Fin n // (i : ℕ) ∉ P} → I) (u : {i : Fin n // (i : ℕ) ∈ P} → I) :
    closingBlockConfig F n P (((x : AddCircle (1 : ℝ)), v), u) =
      stripBrokenOrbitConfig F n x (stripInputs P u v) :=
  mk_stripBrokenOrbitConfig_equivIco_coe hF x (stripInputs_mem_Icc u v)

private theorem continuous_closingBlockConfig
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1) :
    Continuous (closingBlockConfig F n P) := by
  -- Read the map through the open quotient map `ℝ → ℝ / ℤ` in the first coordinate.
  have hq := (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
    (IsOpenQuotientMap.id (X := {i : Fin n // (i : ℕ) ∉ P} → I)) |>.prodMap
    (IsOpenQuotientMap.id (X := {i : Fin n // (i : ℕ) ∈ P} → I))
  rw [← hq.continuous_comp_iff]
  have hcomp :
      closingBlockConfig F n P ∘ Prod.map (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id) id =
      fun q ↦ (stripBrokenOrbitConfig F n q.1.1 (stripInputs P q.2 q.1.2) :
        (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) :=
    funext fun q ↦ closingBlockConfig_coe hF q.1.1 q.1.2 q.2
  rw [hcomp]
  exact QuotientAddGroup.continuous_mk.comp <|
    (continuousOn_stripBrokenOrbitConfig hc).comp_continuous (continuous_fst.fst.prodMk
      (continuous_stripInputs.comp (continuous_snd.prodMk continuous_fst.snd)))
    fun q ↦ ⟨mem_univ _, fun i _ ↦ stripInputs_mem_Icc _ _ i⟩

omit [NeZero n] in
/-- A point of the closing block is the starting point and the momenta of a closing broken
orbit. -/
private theorem stripClosingDefect_eq_zero_of_mem_cubeLevelSet
    {p : (AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I)) × ({i : Fin n // (i : ℕ) ∈ P} → I)}
    (hp : p ∈ cubeLevelSet (annulusClosingDefect F n P)) :
    stripClosingDefect F n (AddCircle.equivIco 1 0 p.1.1) (stripInputs P p.2 p.1.2) = 0 := by
  rw [← annulusClosingDefect_def]
  exact mem_cubeLevelSet.1 hp

/-- The point of the closing block given by the starting point `q_0 mod 1` and the momenta of a
configuration lies on the closing block and has configuration `q`. -/
private theorem annulusClosingDefect_eq_zero_and_closingBlockConfig_eq
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    {q : ZMod n → ℝ} {y : ZMod n → I} (hy : ∀ k, (F k.val (q k, y k)).1 = q (k + 1)) :
    annulusClosingDefect F n P (((q 0 : AddCircle (1 : ℝ)), fun i ↦ y (i : Fin n)))
        (fun i ↦ y (i : Fin n)) = 0 ∧
      closingBlockConfig F n P ((((q 0 : AddCircle (1 : ℝ)), fun i ↦ y (i : Fin n))),
        fun i ↦ y (i : Fin n)) = q := by
  have hin : stripInputs P (fun i ↦ y (i : Fin n)) (fun i ↦ y (i : Fin n)) =
      fun k : Fin n ↦ (y k : ℝ) := funext fun k ↦ by
    by_cases hk : (k : ℕ) ∈ P <;> simp [hk]
  refine ⟨?_, ?_⟩
  · rw [annulusClosingDefect_coe hF, hin]
    exact stripClosingDefect_eq_zero_of_forall_fst_apply_eq (y := fun k ↦ (y k : ℝ)) hy
  · rw [closingBlockConfig_coe hF, hin]
    exact congrArg _ (stripBrokenOrbitConfig_eq_of_forall_fst_apply_eq (y := fun k ↦ (y k : ℝ)) hy)

private theorem closingBlockConfig_mem (p : cubeLevelSet (annulusClosingDefect F n P)) :
    closingBlockConfig F n P p.val ∈
      quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) :=
  coe_mem_quotientCyclicBlock (stripBrokenOrbitConfig_mem_cyclicBlock (stripInputs_mem_Icc _ _)
    (stripClosingDefect_eq_zero_of_mem_cubeLevelSet p.property))

omit [NeZero n] in
/-- Two configurations with the same class modulo the diagonal integers differ by an integer
translation. -/
private theorem exists_forall_eq_add_intCast_of_mk_eq {q q' : ZMod n → ℝ}
    (h : (q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) = q') :
    ∃ m : ℤ, ∀ k, q' k = q k + m := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  refine ⟨m, fun k ↦ ?_⟩
  have := congrFun hm k
  simp only [Pi.smul_apply, Pi.one_apply, zsmul_eq_mul, mul_one, Pi.add_apply,
    Pi.neg_apply] at this
  linarith

private theorem injective_closingBlockConfig
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hinj : ∀ k < n, ∀ x, InjOn (fun t ↦ (F k (x, t)).1) (Icc 0 1)) :
    Injective fun p : cubeLevelSet (annulusClosingDefect F n P) ↦
      closingBlockConfig F n P p.val := by
  rintro ⟨⟨⟨θ, v⟩, u⟩, hp⟩ ⟨⟨⟨θ', v'⟩, u'⟩, hp'⟩ hpp'
  set x := (AddCircle.equivIco 1 0 θ : ℝ)
  set x' := (AddCircle.equivIco 1 0 θ' : ℝ)
  have h₀ : stripClosingDefect F n x (stripInputs P u v) = 0 :=
    stripClosingDefect_eq_zero_of_mem_cubeLevelSet hp
  have h₀' : stripClosingDefect F n x' (stripInputs P u' v') = 0 :=
    stripClosingDefect_eq_zero_of_mem_cubeLevelSet hp'
  -- Equal classes of configurations differ by an integer translation `m`.
  obtain ⟨m, hm⟩ := exists_forall_eq_add_intCast_of_mk_eq hpp'
  -- The starting points agree modulo `1`.
  have hθ : θ = θ' := by
    have h0 := hm 0
    rw [stripBrokenOrbitConfig_zero, stripBrokenOrbitConfig_zero] at h0
    calc θ = (x : AddCircle (1 : ℝ)) := AddCircle.coe_equivIco.symm
      _ = ((x + m : ℝ) : AddCircle (1 : ℝ)) :=
        QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, by simp⟩)
      _ = θ' := by rw [← h0]; exact AddCircle.coe_equivIco
  -- The momenta agree, by injectivity of the factors in the momentum.
  have hy (j : Fin n) : stripInputs P u' v' j = stripInputs P u v j := by
    refine eq_of_fst_apply_add_intCast_eq hF hinj (stripInputs_mem_Icc u v) h₀ j
      (stripInputs_mem_Icc u' v' j) m ?_
    rw [← hm, ← hm, fst_apply_stripBrokenOrbitConfig h₀' j]
  subst hθ
  have hu : u = u' := funext fun i ↦ Subtype.ext <| by
    have h := hy i
    rw [stripInputs_apply_of_mem _ _ i.property, stripInputs_apply_of_mem _ _ i.property] at h
    exact h.symm
  have hv : v = v' := funext fun i ↦ Subtype.ext <| by
    have h := hy i
    rw [stripInputs_apply_of_notMem _ _ i.property,
      stripInputs_apply_of_notMem _ _ i.property] at h
    exact h.symm
  subst hu hv
  rfl

private theorem bijective_closingBlockConfig
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hinj : ∀ k < n, ∀ x, InjOn (fun t ↦ (F k (x, t)).1) (Icc 0 1)) :
    Bijective fun p : cubeLevelSet (annulusClosingDefect F n P) ↦
      (⟨closingBlockConfig F n P p.val, closingBlockConfig_mem p⟩ :
        quotientCyclicBlock fun k : ZMod n ↦
          stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) := by
  refine ⟨fun p p' hpp' ↦ injective_closingBlockConfig hF hinj (congrArg Subtype.val hpp'),
    fun c ↦ ?_⟩
  obtain ⟨c, hc⟩ := c
  rw [quotientCyclicBlock_def] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  obtain ⟨y, hy⟩ := exists_forall_fst_apply_eq_of_mem_cyclicBlock hq
  obtain ⟨h₀, hq'⟩ := annulusClosingDefect_eq_zero_and_closingBlockConfig_eq (P := P) hF hy
  exact ⟨⟨_, mem_cubeLevelSet.2 h₀⟩, Subtype.ext hq'⟩

variable (P) in
/-- **The closing block is the block of configurations.** Let the first components `X_k` of the
factors `F_0, …, F_(n-1)` be continuous on the strip `ℝ × [0, 1]`, commute with the deck
translation and be injective in the momentum on `[0, 1]`. The map sending a point
`(x mod 1, v, u)` of the closing block to the class modulo the diagonal integers of the positions
`(x_0, …, x_(n-1))` of its broken orbit, with momenta `v` of the negative factors and `u` of the
positive ones, is a homeomorphism onto the block of configurations whose every edge lies in the
band `{(x, X_k(x, y)) | y ∈ [0, 1]}` of its factor. -/
noncomputable def annulusClosingBlockHomeomorph
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hinj : ∀ k < n, ∀ x, InjOn (fun t ↦ (F k (x, t)).1) (Icc 0 1)) :
    cubeLevelSet (annulusClosingDefect F n P) ≃ₜ
      quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) :=
  haveI : CompactSpace (cubeLevelSet (annulusClosingDefect F n P)) :=
    isCompact_iff_compactSpace.1 <| IsClosed.isCompact <| by
      have h : cubeLevelSet (annulusClosingDefect F n P) =
          uncurry (annulusClosingDefect F n P) ⁻¹' {0} := by
        ext ⟨a, b⟩
        simp
      rw [h]
      exact isClosed_singleton.preimage (continuous_uncurry_annulusClosingDefect hc hF)
  haveI : T2Space ((ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) :=
    (diagonalQuotientDiffeomorph (0 : ZMod n) 0).toHomeomorph.isEmbedding.t2Space
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_closingBlockConfig hF hinj)) <| by
      exact ((continuous_closingBlockConfig hc hF).comp continuous_subtypeVal).subtype_mk _

section Homeomorph

variable (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
  (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
  (hinj : ∀ k < n, ∀ x, InjOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))

/-- The homeomorphism sends a point `(x mod 1, v, u)` of the closing block, with `x ∈ [0, 1)`, to
the class of the configuration of its broken orbit. -/
theorem coe_annulusClosingBlockHomeomorph_apply (p : cubeLevelSet (annulusClosingDefect F n P)) :
    (annulusClosingBlockHomeomorph P hc hF hinj p : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples 1) =
      stripBrokenOrbitConfig F n (AddCircle.equivIco 1 0 p.val.1.1)
        (stripInputs P p.val.2 p.val.1.2) :=
  (rfl)

/-- The homeomorphism sends the point `(x mod 1, v, u)` of the closing block to the class of the
configuration of the broken orbit starting at `x`, for every real `x`. -/
@[simp]
theorem coe_annulusClosingBlockHomeomorph_apply_coe {x : ℝ} {v : {i : Fin n // (i : ℕ) ∉ P} → I}
    {u : {i : Fin n // (i : ℕ) ∈ P} → I}
    (h : (((x : AddCircle (1 : ℝ)), v), u) ∈ cubeLevelSet (annulusClosingDefect F n P)) :
    (annulusClosingBlockHomeomorph P hc hF hinj ⟨((x, v), u), h⟩ :
        (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples 1) =
      stripBrokenOrbitConfig F n x (stripInputs P u v) :=
  closingBlockConfig_coe hF x v u

/-- **The inverse of the homeomorphism.** If `y_k ∈ [0, 1]` are momenta of a block configuration
`q`, `X_k(q_k, y_k) = q_(k+1)`, the inverse homeomorphism sends the class of `q` to the starting
point `q_0 mod 1` and these momenta, split into those of the negative and the positive factors. -/
theorem annulusClosingBlockHomeomorph_symm_apply_mk {q : ZMod n → ℝ}
    (hq : q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1))
    {y : ZMod n → I} (hy : ∀ k, (F k.val (q k, y k)).1 = q (k + 1)) :
    ((annulusClosingBlockHomeomorph P hc hF hinj).symm ⟨q, coe_mem_quotientCyclicBlock hq⟩).val =
      ((((q 0 : AddCircle (1 : ℝ)), fun i ↦ y (i : Fin n)), fun i ↦ y (i : Fin n)) :
        (AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I)) ×
          ({i : Fin n // (i : ℕ) ∈ P} → I)) := by
  obtain ⟨h₀, hq'⟩ := annulusClosingDefect_eq_zero_and_closingBlockConfig_eq (P := P) hF hy
  rw [(Homeomorph.symm_apply_eq _).2 (Subtype.ext hq'.symm :
    (⟨q, coe_mem_quotientCyclicBlock hq⟩ : quotientCyclicBlock _) =
      annulusClosingBlockHomeomorph P hc hF hinj ⟨_, mem_cubeLevelSet.2 h₀⟩)]

/-- **The exit set in the two coordinate systems.** A point of the closing block lies over the faces
`(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` of the cube of negative momenta exactly when its configuration has the
momentum of some negative factor on a face: an edge `(q_k, q_(k+1))` with `k ∉ P` lying on one of
the two boundary curves `{(x, X_k(x, c))}`, `c ∈ {0, 1}`, of the band of `F_k`. -/
theorem annulusClosingBlockHomeomorph_apply_mem_iff
    (p : cubeLevelSet (annulusClosingDefect F n P)) :
    (annulusClosingBlockHomeomorph P hc hF hinj p : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples 1) ∈
        QuotientAddGroup.mk '' {q | ∃ k : ZMod n, k.val ∉ P ∧
          (q k, q (k + 1)) ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' {0, 1})} ↔
      p.val.1.2 ∈ Cube.boundary _ := by
  obtain ⟨⟨⟨θ, v⟩, u⟩, hp⟩ := p
  have h₀ := stripClosingDefect_eq_zero_of_mem_cubeLevelSet hp
  rw [coe_annulusClosingBlockHomeomorph_apply]
  set c := stripBrokenOrbitConfig F n (AddCircle.equivIco 1 0 θ) (stripInputs P u v)
  constructor
  · rintro ⟨q, ⟨k, hkP, ⟨a, t⟩, ht, hedge⟩, hqc⟩
    obtain ⟨m, hm⟩ := exists_forall_eq_add_intCast_of_mk_eq hqc
    have hc' (i : ZMod n) : q i = c i + -m := by rw [hm]; ring
    simp only [stripTwistCoord_apply, Prod.mk.injEq] at hedge
    obtain ⟨rfl, hedge⟩ := hedge
    have ht' : t = 0 ∨ t = 1 := by simpa using ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht' with rfl | rfl <;> norm_num
    have key := eq_of_fst_apply_add_intCast_eq hF hinj (stripInputs_mem_Icc u v) h₀
      ⟨k.val, ZMod.val_lt k⟩ htI (-m) (by simpa [hc'] using hedge)
    rw [stripInputs_apply_of_notMem u v hkP] at key
    refine ⟨⟨⟨k.val, ZMod.val_lt k⟩, hkP⟩, ?_⟩
    rcases ht' with ht | ht
    · exact .inl (Subtype.ext (key ▸ ht))
    · exact .inr (Subtype.ext (key ▸ ht))
  · rintro ⟨i, hi⟩
    refine mem_image_of_mem _ ⟨(i : Fin n), ?_, (c i, v i), ?_, ?_⟩
    · simpa [ZMod.val_cast_of_lt (i : Fin n).isLt] using i.property
    · simpa using hi
    · have h := fst_apply_stripBrokenOrbitConfig h₀ i
      rw [stripInputs_apply_of_notMem u v i.property] at h
      rw [stripTwistCoord_apply, ZMod.val_cast_of_lt (i : Fin n).isLt]
      exact Prod.ext rfl h

/-- **The exit set through generating functions.** If every `S_k` generates `F_k` on the strip
`ℝ × [0, 1]` over its band, in the convention `y = -∂₁ S_k(x, X)`, then for a block configuration
`q` representing the image of a point `p` of the closing block, the momentum
`-∂₁ S_k(q_k, q_(k+1))` of some negative factor lies on a face exactly when `p` lies over the faces
`(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` of the cube of negative momenta. This is the exit set of
`TauCeti.exitTime_eq_zero_iff_exists_stripGeneratingSource_snd_mem`. -/
theorem exists_stripGeneratingSource_snd_mem_iff_annulusClosingBlockHomeomorph_symm_mem
    {S : ZMod n → ℝ × ℝ → ℝ}
    (hgen : ∀ k : ZMod n, IsStripGenerating (S k) (F k.val) (Prod.snd ⁻¹' Icc 0 1)
      (stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)))
    {q : ZMod n → ℝ}
    (hq : q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    (∃ k : ZMod n, k.val ∉ P ∧
        (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ ({0, 1} : Set ℝ)) ↔
      ((annulusClosingBlockHomeomorph P hc hF hinj).symm
        ⟨q, coe_mem_quotientCyclicBlock hq⟩).val.1.2 ∈ Cube.boundary _ := by
  have h01 : ({0, 1} : Set ℝ) ⊆ Icc 0 1 := by rintro _ (rfl | rfl) <;> norm_num
  rw [← annulusClosingBlockHomeomorph_apply_mem_iff hc hF hinj, Homeomorph.apply_symm_apply]
  have hedge (k : ZMod n) :=
    (hgen k).mem_image_stripTwistCoord_iff (hinj k.val (ZMod.val_lt k)) (mem_cyclicBlock.1 hq k) h01
  constructor
  · rintro ⟨k, hkP, hk⟩
    exact mem_image_of_mem _ ⟨k, hkP, (hedge k).2 hk⟩
  · -- A representative `q'` with an edge on a boundary curve differs from `q` by an integer `m`.
    rintro ⟨q', ⟨k, hkP, ⟨a, t⟩, ht, hq'k⟩, hq'q⟩
    obtain ⟨m, hqq'⟩ := exists_forall_eq_add_intCast_of_mk_eq hq'q
    simp only [stripTwistCoord_apply, Prod.mk.injEq] at hq'k
    refine ⟨k, hkP, (hedge k).1 ⟨(a + m, t), ht, ?_⟩⟩
    rw [stripTwistCoord_apply, hqq', hqq', ← hq'k.1, ← hq'k.2,
      fst_apply_add_intCast hF m k.val (ZMod.val_lt k) a t (h01 ht)]

end Homeomorph

/-! ### The deformation of the block of configurations -/

section Deformation

variable (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
  (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
  (hinj : ∀ k < n, ∀ x, InjOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))

variable (P) in
/-- The projection of the block of configurations to `(ℝ / ℤ) × [0, 1]^(n ∖ P)`, recording the
starting point `q_0 mod 1` and the momenta of the negative factors. -/
noncomputable def quotientCyclicBlockProj :
    C(quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
      AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I)) :=
  (cubeLevelSetProj (annulusClosingDefect F n P)).comp
    ((annulusClosingBlockHomeomorph P hc hF hinj).symm : C(_, _))

/-- The projection reads the starting point and the negative momenta off the inverse
homeomorphism. -/
theorem quotientCyclicBlockProj_apply
    (c : quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    quotientCyclicBlockProj P hc hF hinj c =
      ((annulusClosingBlockHomeomorph P hc hF hinj).symm c).val.1 := by
  rw [quotientCyclicBlockProj, ContinuousMap.comp_apply, cubeLevelSetProj_apply]
  rfl

/-- The projection of the class of a block configuration with momenta `y` is its starting point
`q_0 mod 1` together with the momenta of the negative factors. -/
theorem quotientCyclicBlockProj_apply_coe {q : ZMod n → ℝ}
    (hq : q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1))
    {y : ZMod n → I} (hy : ∀ k, (F k.val (q k, y k)).1 = q (k + 1)) :
    quotientCyclicBlockProj P hc hF hinj ⟨q, coe_mem_quotientCyclicBlock hq⟩ =
      ((q 0 : AddCircle (1 : ℝ)), fun i : {i : Fin n // (i : ℕ) ∉ P} ↦ y (i : Fin n)) := by
  rw [quotientCyclicBlockProj_apply, annulusClosingBlockHomeomorph_symm_apply_mk hc hF hinj hq hy]

/-- **The projection commutes with the projections to the circle.** The first component of the
projection of a class is its circle coordinate `q_0 mod 1` in the diagonal quotient. -/
theorem quotientCyclicBlockProj_fst
    (c : quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    (quotientCyclicBlockProj P hc hF hinj c).1 = (diagonalQuotientAddEquiv 0 c.val).1 := by
  obtain ⟨c, hc'⟩ := c
  rw [quotientCyclicBlock_def] at hc'
  obtain ⟨q, hq, rfl⟩ := hc'
  obtain ⟨y, hy⟩ := exists_forall_fst_apply_eq_of_mem_cyclicBlock hq
  rw [quotientCyclicBlockProj_apply_coe hc hF hinj hq hy, diagonalQuotientAddEquiv_coe,
    diagonalCoordinates_apply]

/-- **The exit set is the preimage of the faces.** A class of the block lies over
`(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` under the projection exactly when it has a representative with the
momentum of some negative factor on a face. -/
theorem quotientCyclicBlockProj_mem_iff
    (c : quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    quotientCyclicBlockProj P hc hF hinj c ∈ univ ×ˢ Cube.boundary _ ↔
      c.val ∈ QuotientAddGroup.mk '' {q | ∃ k : ZMod n, k.val ∉ P ∧
        (q k, q (k + 1)) ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' {0, 1})} := by
  obtain ⟨p, rfl⟩ := (annulusClosingBlockHomeomorph P hc hF hinj).surjective c
  rw [annulusClosingBlockHomeomorph_apply_mem_iff, quotientCyclicBlockProj_apply,
    Homeomorph.symm_apply_apply, mem_prod, and_iff_right (mem_univ _)]

variable (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
  (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
  (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
  (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1)

/-- **The block of configurations deforms onto its circle of diagonal roots.** For a chain of
twist maps, strictly increasing in the position, increasing in the momentum for the positive
factors and decreasing for the negative ones, commuting with the deck translation and displacing
the lower boundary line to the left and the upper one to the right, the block of configurations is
fibre homotopy equivalent over `(ℝ / ℤ) × [0, 1]^(n ∖ P)` to its base, through the projection
recording the starting point and the negative momenta. Restricted over
`(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)`, whose preimage is the exit set
(`TauCeti.quotientCyclicBlockProj_mem_iff`), it is a homotopy equivalence of pairs commuting with
the projections to the circle. -/
noncomputable def quotientCyclicBlockFiberHomotopyEquiv :
    FiberHomotopyEquiv
      (quotientCyclicBlockProj P hc hF fun k hk x ↦
        (em (k ∈ P)).elim (fun h ↦ (hP k hk h x).injOn) fun h ↦ (hN k hk h x).injOn)
      (ContinuousMap.id (AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I))) :=
  (FiberHomotopyEquiv.ofHomeomorph (annulusClosingBlockHomeomorph P hc hF _).symm rfl).trans
    (annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁)

/-- The forward map of the fibre homotopy equivalence of the block is its projection. -/
@[simp]
theorem quotientCyclicBlockFiberHomotopyEquiv_toFun :
    (quotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁).toFun =
      quotientCyclicBlockProj P hc hF fun k hk x ↦
        (em (k ∈ P)).elim (fun h ↦ (hP k hk h x).injOn) fun h ↦ (hN k hk h x).injOn := by
  rw [quotientCyclicBlockFiberHomotopyEquiv, FiberHomotopyEquiv.trans_toFun,
    FiberHomotopyEquiv.ofHomeomorph_toFun, annulusClosingBlockFiberHomotopyEquiv_toFun]
  rfl

/-- The inverse map of the fibre homotopy equivalence of the block sends `(x mod 1, v)` to the
class of the configuration of the broken orbit through the diagonal root `t(x, v) · 1`. -/
theorem quotientCyclicBlockFiberHomotopyEquiv_invFun_apply
    (b : AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I)) :
    (quotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁).invFun b =
      annulusClosingBlockHomeomorph P hc hF
        (fun k hk x ↦ (em (k ∈ P)).elim (fun h ↦ (hP k hk h x).injOn) fun h ↦ (hN k hk h x).injOn)
        ((annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁).invFun b) := by
  rw [quotientCyclicBlockFiberHomotopyEquiv, FiberHomotopyEquiv.trans_invFun,
    FiberHomotopyEquiv.ofHomeomorph_invFun]
  rfl

end Deformation

end Block

end TauCeti
