/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Circle
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cube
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
configuration `TauCeti.stripBrokenOrbitConfig F n x y : ℤ/n → ℝ` of
`TauCeti.Geometry.Symplectic.Annulus.ClosingDefect`, and the map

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
(`TauCeti.annulusQuotientCyclicBlockFiberHomotopyEquiv`), through the projection recording the
starting point and the negative momenta (`TauCeti.annulusQuotientCyclicBlockProj`), whose first
component is the circle coordinate `q_0 mod 1` of the diagonal quotient
(`TauCeti.annulusQuotientCyclicBlockProj_fst`). The exit set is the preimage of
`(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` under that projection
(`TauCeti.annulusQuotientCyclicBlockProj_mem_iff`), so restricting over this subset of the base
gives a homotopy equivalence of pairs

`(K, L) ≃ ((ℝ / ℤ) × [0, 1]^(n ∖ P), (ℝ / ℤ) × ∂[0, 1]^(n ∖ P))`

commuting with the projections to the circle, where `K` is the block of configurations of the
negative gradient flow and `L` its exit set.

## Main definitions

* `TauCeti.annulusClosingBlockHomeomorph`: the homeomorphism from the closing block onto the block
  of configurations.
* `TauCeti.annulusQuotientCyclicBlockProj`: the projection of the block of configurations to the
  starting point and the negative momenta.
* `TauCeti.annulusQuotientCyclicBlockFiberHomotopyEquiv`: the fibre homotopy equivalence of the
  block of configurations with its base.

## Main results

* `TauCeti.stripBrokenOrbitConfig_mem_cyclicBlock`,
  `TauCeti.exists_forall_fst_apply_eq_of_mem_cyclicBlock`: closing broken orbits are block
  configurations, and every block configuration has momenta, so arises this way
  (`TauCeti.stripBrokenOrbitConfig_eq_of_forall_fst_apply_eq`).
* `TauCeti.coe_annulusClosingBlockHomeomorph_apply`,
  `TauCeti.annulusClosingBlockHomeomorph_symm_apply_mk`: the homeomorphism and its inverse.
* `TauCeti.annulusClosingBlockHomeomorph_apply_mem_iff`,
  `TauCeti.exists_stripGeneratingSource_snd_mem_iff_annulusClosingBlockHomeomorph_symm_mem`: it
  carries the exit set onto the faces of the cube of negative momenta.
* `TauCeti.annulusQuotientCyclicBlockProj_fst`, `TauCeti.annulusQuotientCyclicBlockProj_mem_iff`:
  the projection commutes with the projections to the circle, and the exit set is the preimage of
  the faces.
* `TauCeti.exists_bijective_relativeCohomologyCup_quotientCyclicBlock`,
  `TauCeti.angleClass_fst_comp_annulusQuotientCyclicBlockProj_ne_zero`: the shifted cup module of
  the block relative to its exit set, and the nonzero angle class of its circle coordinate.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

open Set Function unitInterval

namespace TauCeti

variable {F : ℕ → ℝ × ℝ → ℝ × ℝ} {n : ℕ} [NeZero n]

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
  refine mk_eq_mk_iff_exists_forall_eq_add_intCast.2 ⟨⌊x⌋, fun k ↦ ?_⟩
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
  obtain ⟨m, hm⟩ := mk_eq_mk_iff_exists_forall_eq_add_intCast.1 hpp'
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
    isCompact_iff_compactSpace.1 <|
      isCompact_cubeLevelSet (continuous_uncurry_annulusClosingDefect hc hF)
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
  -- Unfolds `Continuous.homeoOfEquivCompactToT2`, `Equiv.ofBijective` and `closingBlockConfig`.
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
  (coe_annulusClosingBlockHomeomorph_apply hc hF hinj _).trans <|
    mk_stripBrokenOrbitConfig_equivIco_coe hF x (stripInputs_mem_Icc u v)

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
    obtain ⟨m, hm⟩ := mk_eq_mk_iff_exists_forall_eq_add_intCast.1 hqc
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
    obtain ⟨m, hqq'⟩ := mk_eq_mk_iff_exists_forall_eq_add_intCast.1 hq'q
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
noncomputable def annulusQuotientCyclicBlockProj :
    C(quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
      AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I)) :=
  (cubeLevelSetProj (annulusClosingDefect F n P)).comp
    (annulusClosingBlockHomeomorph P hc hF hinj).symm.toContinuousMap

/-- The projection reads the starting point and the negative momenta off the inverse
homeomorphism. -/
theorem annulusQuotientCyclicBlockProj_apply
    (c : quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    annulusQuotientCyclicBlockProj P hc hF hinj c =
      ((annulusClosingBlockHomeomorph P hc hF hinj).symm c).val.1 := by
  rw [annulusQuotientCyclicBlockProj, ContinuousMap.comp_apply, cubeLevelSetProj_apply,
    Homeomorph.coe_toContinuousMap]

/-- The projection of the class of a block configuration with momenta `y` is its starting point
`q_0 mod 1` together with the momenta of the negative factors. -/
theorem annulusQuotientCyclicBlockProj_apply_coe {q : ZMod n → ℝ}
    (hq : q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1))
    {y : ZMod n → I} (hy : ∀ k, (F k.val (q k, y k)).1 = q (k + 1)) :
    annulusQuotientCyclicBlockProj P hc hF hinj ⟨q, coe_mem_quotientCyclicBlock hq⟩ =
      ((q 0 : AddCircle (1 : ℝ)), fun i : {i : Fin n // (i : ℕ) ∉ P} ↦ y (i : Fin n)) := by
  rw [annulusQuotientCyclicBlockProj_apply,
    annulusClosingBlockHomeomorph_symm_apply_mk hc hF hinj hq hy]

/-- **The projection commutes with the projections to the circle.** The first component of the
projection of a class is its circle coordinate `q_0 mod 1` in the diagonal quotient. -/
theorem annulusQuotientCyclicBlockProj_fst
    (c : quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    (annulusQuotientCyclicBlockProj P hc hF hinj c).1 = (diagonalQuotientAddEquiv 0 c.val).1 := by
  obtain ⟨c, hc'⟩ := c
  rw [quotientCyclicBlock_def] at hc'
  obtain ⟨q, hq, rfl⟩ := hc'
  obtain ⟨y, hy⟩ := exists_forall_fst_apply_eq_of_mem_cyclicBlock hq
  rw [annulusQuotientCyclicBlockProj_apply_coe hc hF hinj hq hy, diagonalQuotientAddEquiv_coe,
    diagonalCoordinates_apply]

/-- **The exit set is the preimage of the faces.** A class of the block lies over
`(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` under the projection exactly when it has a representative with the
momentum of some negative factor on a face. -/
theorem annulusQuotientCyclicBlockProj_mem_iff
    (c : quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    annulusQuotientCyclicBlockProj P hc hF hinj c ∈ univ ×ˢ Cube.boundary _ ↔
      c.val ∈ QuotientAddGroup.mk '' {q | ∃ k : ZMod n, k.val ∉ P ∧
        (q k, q (k + 1)) ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' {0, 1})} := by
  obtain ⟨p, rfl⟩ := (annulusClosingBlockHomeomorph P hc hF hinj).surjective c
  rw [annulusClosingBlockHomeomorph_apply_mem_iff, annulusQuotientCyclicBlockProj_apply,
    Homeomorph.symm_apply_apply, mem_prod, and_iff_right (mem_univ _)]

omit [NeZero n] [DecidablePred (· ∈ P)] in
/-- A family of factors, each strictly monotone or strictly antitone in the momentum on `J`
according to whether its index lies in `P`, is injective in the momentum on `J`. -/
theorem injOn_fst_of_strictMonoOn_of_strictAntiOn {J : Set ℝ}
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) J)
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) J) :
    ∀ k < n, ∀ x, InjOn (fun t ↦ (F k (x, t)).1) J := fun k hk x ↦
  (em (k ∈ P)).elim (fun h ↦ (hP k hk h x).injOn) fun h ↦ (hN k hk h x).injOn

include hF in
/-- The deck translation of the first components, for the factors indexed by `ZMod n` and read on
points of the strip. -/
private theorem fst_apply_add_one_zero (k : ZMod n) :
    ∀ q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1, (F k.val (q + (1, 0))).1 = (F k.val q).1 + 1 :=
  fun ⟨x, t⟩ ht ↦ by simpa only [Prod.mk_add_mk, add_zero] using hF k.val k.val_lt x t ht

include hF in
/-- **The bands are invariant under the diagonal translation.** Since the first components of the
factors commute with the deck translation, the band `{(x, X_k(x, y)) | y ∈ [0, 1]}` of each factor
is invariant under `(x, X) ↦ (x + 1, X + 1)`. -/
theorem add_mem_image_stripTwistCoord_Icc_iff (k : ZMod n) (z : ℝ × ℝ) :
    z + (1, 1) ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) ↔
      z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) :=
  add_mem_image_stripTwistCoord_iff (fst_apply_add_one_zero hF k) z

include hc hF in
/-- **The block of configurations is compact.** This is
`TauCeti.isCompact_quotientCyclicBlock_image_stripTwistCoord` for `J = [0, 1]`, whose hypotheses
the first components of the factors satisfy. -/
theorem isCompact_quotientCyclicBlock_image_stripTwistCoord_Icc :
    IsCompact (quotientCyclicBlock fun k : ZMod n ↦
      stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :=
  isCompact_quotientCyclicBlock_image_stripTwistCoord (F := fun k : ZMod n ↦ F k.val)
    isCompact_Icc (fun k ↦ by simpa only [univ_prod] using hc k.val k.val_lt)
    (fst_apply_add_one_zero hF)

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
(`TauCeti.annulusQuotientCyclicBlockProj_mem_iff`), it is a homotopy equivalence of pairs commuting
with the projections to the circle. -/
noncomputable def annulusQuotientCyclicBlockFiberHomotopyEquiv :
    FiberHomotopyEquiv
      (annulusQuotientCyclicBlockProj P hc hF (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN))
      (ContinuousMap.id (AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I))) :=
  (FiberHomotopyEquiv.ofHomeomorph (annulusClosingBlockHomeomorph P hc hF _).symm rfl).trans
    (annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁)

/-- The forward map of the fibre homotopy equivalence of the block is its projection. -/
@[simp]
theorem annulusQuotientCyclicBlockFiberHomotopyEquiv_toFun :
    (annulusQuotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁).toFun =
      annulusQuotientCyclicBlockProj P hc hF (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN) := by
  rw [annulusQuotientCyclicBlockFiberHomotopyEquiv, FiberHomotopyEquiv.trans_toFun,
    FiberHomotopyEquiv.ofHomeomorph_toFun, annulusClosingBlockFiberHomotopyEquiv_toFun]
  -- Both sides compose `cubeLevelSetProj` with the inverse homeomorphism, by definition of
  -- `annulusQuotientCyclicBlockProj`.
  rfl

/-- The inverse map of the fibre homotopy equivalence of the block sends `(x mod 1, v)` to the
class of the configuration of the broken orbit through the diagonal root `t(x, v) · 1`. -/
theorem annulusQuotientCyclicBlockFiberHomotopyEquiv_invFun_apply
    (b : AddCircle (1 : ℝ) × ({i : Fin n // (i : ℕ) ∉ P} → I)) :
    (annulusQuotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁).invFun b =
      annulusClosingBlockHomeomorph P hc hF
        (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN)
        ((annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁).invFun b) := by
  rw [annulusQuotientCyclicBlockFiberHomotopyEquiv, FiberHomotopyEquiv.trans_invFun,
    FiberHomotopyEquiv.ofHomeomorph_invFun, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, Homeomorph.symm_symm]

open AlexanderSpanier in
include hc hF hx hP hN h₀ h₁ in
/-- **The shifted cup module of the block of configurations.** Under the hypotheses of
`TauCeti.annulusQuotientCyclicBlockFiberHomotopyEquiv`, with `K = |n ∖ P|` negative factors, the
block of configurations `B` carries a class `u ∈ H^K(B, L; Λ)` relative to the exit set
`L = π⁻¹((ℝ / ℤ) × ∂[0, 1]^(n ∖ P))` such that, in every degree `j`, cup product with `u` is
bijective both from the pullbacks along the circle coordinate `q_0 mod 1` and from all of
`Hʲ(B; Λ)`. This is `TauCeti.exists_bijective_relativeCohomologyCup_annulusClosingBlock` for the
block of configurations. -/
theorem exists_bijective_relativeCohomologyCup_quotientCyclicBlock {R : Type*} [CommRing R]
    {Λ : Type*} [Ring Λ] [Algebra R Λ] :
    ∃ u : relativeCohomology R Λ (annulusQuotientCyclicBlockProj P hc hF
        (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN) ⁻¹' (univ ×ˢ Cube.boundary _))
        (Fintype.card {i : Fin n // (i : ℕ) ∉ P}),
      ∀ j, Function.Bijective (fun v : cohomology R (AddCircle (1 : ℝ)) Λ j ↦
          relativeCohomologyCup R Λ _ j (Fintype.card {i : Fin n // (i : ℕ) ∉ P})
            (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl ((cohomologyMap R Λ
              (ContinuousMap.fst.comp (annulusQuotientCyclicBlockProj P hc hF
                (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN))) j).hom v) u) ∧
        Function.Bijective fun w : cohomology R (quotientCyclicBlock fun k : ZMod n ↦
            stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) Λ j ↦
          relativeCohomologyCup R Λ _ j (Fintype.card {i : Fin n // (i : ℕ) ∉ P})
            (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl w u := by
  have := isCompact_iff_compactSpace.1
    (isCompact_quotientCyclicBlock_image_stripTwistCoord_Icc hc hF)
  exact exists_bijective_relativeCohomologyCup_preimage_cubeBoundary
    (annulusQuotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁)

open AlexanderSpanier in
include hc hF hx hP hN h₀ h₁ in
variable (R : Type*) [Ring R] [Module R ℝ] in
/-- **The circle coordinate of the block of configurations has nonzero angle class.** Under the
hypotheses of `TauCeti.annulusQuotientCyclicBlockFiberHomotopyEquiv`, the starting point
`q_0 mod 1` maps the block to the circle with a continuous section, through the diagonal roots at
the negative momenta `v = 0`, so its class in `H¹(B; ℝ)` is nonzero. This is
`TauCeti.angleClass_fst_comp_cubeLevelSetProj_annulusClosingDefect_ne_zero` for the block of
configurations. -/
theorem angleClass_fst_comp_annulusQuotientCyclicBlockProj_ne_zero :
    angleClass R (ContinuousMap.fst.comp (annulusQuotientCyclicBlockProj P hc hF
      (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN))) ≠ 0 := by
  set Φ := annulusQuotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁
  exact angleClass_ne_zero_of_comp_eq_id R (s := Φ.invFun.comp ⟨fun x ↦ (x, 0), by fun_prop⟩)
    (ContinuousMap.ext fun x ↦ congrArg Prod.fst (DFunLike.congr_fun Φ.comp_invFun (x, 0)))

end Deformation

end Block

end TauCeti
