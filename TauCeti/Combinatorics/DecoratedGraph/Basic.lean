/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecoratedGraph.LogLabel
import TauCeti.Algebra.CharP.Two
import TauCeti.Data.ZMod.Cast
import TauCeti.Data.ZMod.Two

/-!
# Decorated graphs and their isomorphisms

Following Koymans and Pagano, *Two-step nilpotent extensions are not anabelian*,
Definitions 2.1 and 3.1, we keep only the finite-level vertices in the vertex type.
The two distinguished vertices are represented by their outgoing labels. This
makes it possible to prescribe a new vertex by giving finite data, even when the
whole graph is infinite.

* `TauCeti.DecoratedGraph` stores the generators and directed labels.
* `TauCeti.DecoratedGraph.Iso` preserves this data and fixes both distinguished vertices.
  Equality of canonical representatives compares labels across dependent moduli.
  The cast lemmas and `TauCeti.DecoratedGraph.Iso.ofCast` express preservation in the
  residue rings at the source levels.
* `TauCeti.DecoratedGraph.IsReciprocity` is the reciprocity law modulo `2`
  (Definition 3.2); `TauCeti.DecoratedGraph.isReciprocity_iff` restates it at `ℓ = 2`:
  for distinct finite vertices `v` and `w`, `λ(v, w) + λ(w, v)` is odd exactly when
  `f(v) = f(w) = 1`.
* `TauCeti.DecoratedGraph.scale` scales the labels out of each finite vertex by a unit; it is a
  group action of `∏_v (ℤ/ℓ^{f(v)})ˣ`, and at `ℓ = 2` it preserves the reciprocity law
  (`TauCeti.DecoratedGraph.IsReciprocity.scale`).
-/

public section

namespace TauCeti

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable (ℓ) in
/-- A decorated graph on finite-level vertices `V` with two distinguished infinite
vertices. Labels into the infinite vertices are zero and the pair of infinite
vertices carries no label. Reciprocity is a separate condition. -/
@[ext]
structure DecoratedGraph (L : LogNormalization ℓ) (V : Type*) (level : V → ℕ) where
  /-- A generator at each finite-level vertex. -/
  gen (v : V) : (ZMod (ℓ ^ level v))ˣ
  /-- The directed label from `v` to `w`, reduced to the smaller level. -/
  label (v w : V) : ZMod (ℓ ^ min (level v) (level w))
  /-- Labels from the first infinite vertex. -/
  labelOne (w : V) : ZMod (ℓ ^ level w)
  /-- Labels from the second infinite vertex. -/
  labelTwo (w : V) : ZMod (ℓ ^ level w)
  level_pos (v : V) : 0 < level v
  label_self (v : V) : label v v = 0
  /-- Only at the prime two and level one is the first label free. -/
  labelOne_eq (w : V) (hw : padicUnitsDepth ℓ ≤ level w) :
    labelOne w = DecoratedGraph.logLabel L hw (gen w)
  /-- At the prime two, precisely the vertices of level one have odd second label. -/
  labelTwo_odd_iff : ℓ = 2 → ∀ w, (labelTwo w).val % 2 = 1 ↔ level w = 1

namespace DecoratedGraph

attribute [simp] label_self

variable {L : LogNormalization ℓ} {V W X : Type*}
  {level : V → ℕ} {level' : W → ℕ} {level'' : X → ℕ}
  {Φ : DecoratedGraph ℓ L V level} {Ψ : DecoratedGraph ℓ L W level'}
  {Ξ : DecoratedGraph ℓ L X level''}

/-- Any generators and any values of the free first labels extend to a decorated
graph. In particular both first labels occur at level one for the prime two. -/
theorem exists_gen_labelOne (L : LogNormalization ℓ) (h : ∀ v, 0 < level v)
    (g : ∀ v, (ZMod (ℓ ^ level v))ˣ) (a : ∀ v, ZMod (ℓ ^ level v)) :
    ∃ Φ : DecoratedGraph ℓ L V level, Φ.gen = g ∧
      ∀ v, level v < padicUnitsDepth ℓ → Φ.labelOne v = a v := by
  let Φ : DecoratedGraph ℓ L V level :=
    { gen := g
      label := fun _ _ => 0
      labelOne := fun v => if hv : padicUnitsDepth ℓ ≤ level v then logLabel L hv (g v)
        else a v
      labelTwo := fun v => if level v = 1 then 1 else 0
      level_pos := h
      label_self := fun _ => rfl
      labelOne_eq := fun _ hw => dite_eq_left hw
      labelTwo_odd_iff := by
        intro hℓ v
        by_cases hv : level v = 1 <;> simp [hv, hℓ, ZMod.val_one_eq_one_mod] }
  exact ⟨Φ, rfl, fun _ hv => dite_eq_right hv.not_ge⟩

/-- The order of vanishing of the first label, whenever it is prescribed. -/
theorem cast_labelOne_eq_zero_iff (Φ : DecoratedGraph ℓ L V level) (v : V)
    (hv : padicUnitsDepth ℓ ≤ level v) {k : ℕ} (hk : k ≤ level v) :
    (ZMod.cast (Φ.labelOne v) : ZMod (ℓ ^ k)) = 0 ↔ padicUnitsDepth ℓ + k ≤ level v := by
  rw [Φ.labelOne_eq v hv, cast_logLabel_eq_zero_iff _ _ _ hk]

/-- A prescribed first label is a unit exactly at the initial depth. -/
theorem isUnit_labelOne_iff (Φ : DecoratedGraph ℓ L V level) (v : V)
    (hv : padicUnitsDepth ℓ ≤ level v) :
    IsUnit (Φ.labelOne v) ↔ level v = padicUnitsDepth ℓ := by
  rw [Φ.labelOne_eq v hv, isUnit_logLabel_iff]

/-- A prescribed first label is never zero. -/
theorem labelOne_ne_zero (Φ : DecoratedGraph ℓ L V level) (v : V)
    (hv : padicUnitsDepth ℓ ≤ level v) : Φ.labelOne v ≠ 0 := by
  rw [Φ.labelOne_eq v hv]
  exact logLabel_ne_zero L hv _

/-- At the prime two the second label at level one is forced to be one. -/
theorem labelTwo_eq_one (Φ : DecoratedGraph ℓ L V level) (hℓ : ℓ = 2)
    (v : V) (hv : level v = 1) : Φ.labelTwo v = 1 := by
  have hm : ℓ ^ level v = 2 := by rw [hv, pow_one, hℓ]
  have hlt := (Φ.labelTwo v).val_lt.trans_le hm.le
  apply (ZMod.val_eq_one (by omega) _).mp
  simpa only [Nat.mod_eq_of_lt hlt] using (Φ.labelTwo_odd_iff hℓ v).mpr hv

/-- An isomorphism fixes the two distinguished vertices and preserves all finite
levels, generators and labels. -/
structure Iso (Φ : DecoratedGraph ℓ L V level) (Ψ : DecoratedGraph ℓ L W level') where
  /-- The underlying bijection of finite-level vertices. -/
  toEquiv : V ≃ W
  level_apply' (v : V) : level' (toEquiv v) = level v
  val_gen_apply' (v : V) :
    (Ψ.gen (toEquiv v) : ZMod (ℓ ^ level' (toEquiv v))).val =
      (Φ.gen v : ZMod (ℓ ^ level v)).val
  val_label_apply' (v w : V) : (Ψ.label (toEquiv v) (toEquiv w)).val = (Φ.label v w).val
  val_labelOne_apply' (v : V) : (Ψ.labelOne (toEquiv v)).val = (Φ.labelOne v).val
  val_labelTwo_apply' (v : V) : (Ψ.labelTwo (toEquiv v)).val = (Φ.labelTwo v).val

namespace Iso

instance : EquivLike (Iso Φ Ψ) V W where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e f h _ := by
    cases e
    cases f
    congr
    exact Equiv.ext (congrFun h)

@[ext]
theorem ext {e f : Iso Φ Ψ} (h : ∀ v, e v = f v) : e = f := DFunLike.ext e f h

@[simp]
theorem toEquiv_apply (e : Iso Φ Ψ) (v : V) : e.toEquiv v = e v := (rfl)

/-- An isomorphism preserves levels. Use explicitly since the level function is a variable. -/
theorem level_apply (e : Iso Φ Ψ) (v : V) : level' (e v) = level v := e.level_apply' v

@[simp]
theorem val_gen_apply (e : Iso Φ Ψ) (v : V) :
    (Ψ.gen (e v) : ZMod (ℓ ^ level' (e v))).val =
      (Φ.gen v : ZMod (ℓ ^ level v)).val :=
  e.val_gen_apply' v

@[simp]
theorem val_label_apply (e : Iso Φ Ψ) (v w : V) : (Ψ.label (e v) (e w)).val = (Φ.label v w).val :=
  e.val_label_apply' v w

@[simp]
theorem val_labelOne_apply (e : Iso Φ Ψ) (v : V) : (Ψ.labelOne (e v)).val = (Φ.labelOne v).val :=
  e.val_labelOne_apply' v

@[simp]
theorem val_labelTwo_apply (e : Iso Φ Ψ) (v : V) : (Ψ.labelTwo (e v)).val = (Φ.labelTwo v).val :=
  e.val_labelTwo_apply' v

@[simp]
theorem cast_gen_apply (e : Iso Φ Ψ) (v : V) :
    (ZMod.cast (Ψ.gen (e v) : ZMod (ℓ ^ level' (e v))) : ZMod (ℓ ^ level v)) = Φ.gen v := by
  rw [ZMod.cast_eq_val, e.val_gen_apply, ZMod.natCast_zmod_val]

@[simp]
theorem cast_label_apply (e : Iso Φ Ψ) (v w : V) :
    (ZMod.cast (Ψ.label (e v) (e w)) : ZMod (ℓ ^ min (level v) (level w))) = Φ.label v w := by
  rw [ZMod.cast_eq_val, e.val_label_apply, ZMod.natCast_zmod_val]

@[simp]
theorem cast_labelOne_apply (e : Iso Φ Ψ) (v : V) :
    (ZMod.cast (Ψ.labelOne (e v)) : ZMod (ℓ ^ level v)) = Φ.labelOne v := by
  rw [ZMod.cast_eq_val, e.val_labelOne_apply, ZMod.natCast_zmod_val]

@[simp]
theorem cast_labelTwo_apply (e : Iso Φ Ψ) (v : V) :
    (ZMod.cast (Ψ.labelTwo (e v)) : ZMod (ℓ ^ level v)) = Φ.labelTwo v := by
  rw [ZMod.cast_eq_val, e.val_labelTwo_apply, ZMod.natCast_zmod_val]

/-- Construct an isomorphism by comparing the generators and labels in the source rings. -/
def ofCast (e : V ≃ W) (hl : ∀ v, level' (e v) = level v)
    (hg : ∀ v, (ZMod.cast (Ψ.gen (e v) : ZMod (ℓ ^ level' (e v))) : ZMod (ℓ ^ level v)) =
      Φ.gen v)
    (ha : ∀ v w, (ZMod.cast (Ψ.label (e v) (e w)) : ZMod (ℓ ^ min (level v) (level w))) =
      Φ.label v w)
    (h₁ : ∀ v, (ZMod.cast (Ψ.labelOne (e v)) : ZMod (ℓ ^ level v)) = Φ.labelOne v)
    (h₂ : ∀ v, (ZMod.cast (Ψ.labelTwo (e v)) : ZMod (ℓ ^ level v)) = Φ.labelTwo v) :
    Iso Φ Ψ where
  toEquiv := e
  level_apply' := hl
  val_gen_apply' v := ZMod.val_eq_val_of_cast_eq (by rw [hl]) (hg v)
  val_label_apply' v w := ZMod.val_eq_val_of_cast_eq (by rw [hl, hl]) (ha v w)
  val_labelOne_apply' v := ZMod.val_eq_val_of_cast_eq (by rw [hl]) (h₁ v)
  val_labelTwo_apply' v := ZMod.val_eq_val_of_cast_eq (by rw [hl]) (h₂ v)

@[simp]
theorem ofCast_apply (e : V ≃ W) (hl : ∀ v, level' (e v) = level v)
    (hg : ∀ v, (ZMod.cast (Ψ.gen (e v) : ZMod (ℓ ^ level' (e v))) : ZMod (ℓ ^ level v)) =
      Φ.gen v)
    (ha : ∀ v w, (ZMod.cast (Ψ.label (e v) (e w)) : ZMod (ℓ ^ min (level v) (level w))) =
      Φ.label v w)
    (h₁ : ∀ v, (ZMod.cast (Ψ.labelOne (e v)) : ZMod (ℓ ^ level v)) = Φ.labelOne v)
    (h₂ : ∀ v, (ZMod.cast (Ψ.labelTwo (e v)) : ZMod (ℓ ^ level v)) = Φ.labelTwo v) (v : V) :
    ofCast (Φ := Φ) (Ψ := Ψ) e hl hg ha h₁ h₂ v = e v := (rfl)

/-- The identity on a decorated graph. -/
def refl (Φ : DecoratedGraph ℓ L V level) : Iso Φ Φ where
  toEquiv := .refl _
  level_apply' _ := rfl
  val_gen_apply' _ := rfl
  val_label_apply' _ _ := rfl
  val_labelOne_apply' _ := rfl
  val_labelTwo_apply' _ := rfl

/-- Compose two decorated graph isomorphisms in diagrammatic order. -/
def trans (e : Iso Φ Ψ) (f : Iso Ψ Ξ) : Iso Φ Ξ where
  toEquiv := e.toEquiv.trans f.toEquiv
  level_apply' v := (f.level_apply' _).trans (e.level_apply' v)
  val_gen_apply' v := (f.val_gen_apply' _).trans (e.val_gen_apply' v)
  val_label_apply' v w := (f.val_label_apply' _ _).trans (e.val_label_apply' v w)
  val_labelOne_apply' v := (f.val_labelOne_apply' _).trans (e.val_labelOne_apply' v)
  val_labelTwo_apply' v := (f.val_labelTwo_apply' _).trans (e.val_labelTwo_apply' v)

/-- Invert a decorated graph isomorphism. -/
def symm (e : Iso Φ Ψ) : Iso Ψ Φ where
  toEquiv := e.toEquiv.symm
  level_apply' v := by
    have h := e.level_apply' (e.toEquiv.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  val_gen_apply' v := by
    have h := e.val_gen_apply' (e.toEquiv.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  val_label_apply' v w := by
    have h := e.val_label_apply' (e.toEquiv.symm v) (e.toEquiv.symm w)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  val_labelOne_apply' v := by
    have h := e.val_labelOne_apply' (e.toEquiv.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  val_labelTwo_apply' v := by
    have h := e.val_labelTwo_apply' (e.toEquiv.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

@[simp]
theorem toEquiv_symm_apply (e : Iso Φ Ψ) (w : W) : e.toEquiv.symm w = e.symm w := (rfl)

@[simp]
theorem refl_apply (Φ : DecoratedGraph ℓ L V level) (v : V) : refl Φ v = v := (rfl)

@[simp]
theorem trans_apply (e : Iso Φ Ψ) (f : Iso Ψ Ξ) (v : V) : e.trans f v = f (e v) := (rfl)

@[simp]
theorem symm_apply_apply (e : Iso Φ Ψ) (v : V) : e.symm (e v) = v :=
  e.toEquiv.symm_apply_apply v

@[simp]
theorem apply_symm_apply (e : Iso Φ Ψ) (w : W) : e (e.symm w) = w :=
  e.toEquiv.apply_symm_apply w

@[simp]
theorem symm_symm (e : Iso Φ Ψ) : e.symm.symm = e := by
  ext v
  apply (EquivLike.injective e.symm)
  simp

end Iso

/-- Isomorphism is an equivalence relation on decorated graphs with fixed levels. -/
theorem iso_equivalence :
    Equivalence (fun Φ Ψ : DecoratedGraph ℓ L V level => Nonempty (Iso Φ Ψ)) where
  refl Φ := ⟨Iso.refl Φ⟩
  symm h := h.map Iso.symm
  trans h k := h.elim fun e => k.map e.trans

/-! ### The reciprocity law -/

/-- The **reciprocity law** of Koymans–Pagano, Definition 3.2, read modulo `2`:
`λ(v, w) ≡ λ(w, v) + λ(v₂(2), v) λ(v₂(2), w)` for all distinct finite vertices `v`, `w`. It is
meaningful, and imposed, only at `ℓ = 2`; at `v = w` of level `1` it would fail, so it is not asked
there. -/
def IsReciprocity (Φ : DecoratedGraph ℓ L V level) : Prop :=
  ∀ v w, v ≠ w → ((Φ.label v w).cast : ZMod 2) =
    (Φ.label w v).cast + ((Φ.labelTwo v).cast : ZMod 2) * (Φ.labelTwo w).cast

/-- The defining property of `TauCeti.DecoratedGraph.IsReciprocity`, at every prime `ℓ`. -/
theorem isReciprocity_def (Φ : DecoratedGraph ℓ L V level) :
    Φ.IsReciprocity ↔ ∀ v w, v ≠ w → ((Φ.label v w).cast : ZMod 2) =
      (Φ.label w v).cast + ((Φ.labelTwo v).cast : ZMod 2) * (Φ.labelTwo w).cast :=
  Iff.rfl

/-- At `ℓ = 2` the parity of `λ(v₂(2), w)` is the indicator of `f(w) = 1`. -/
theorem cast_labelTwo_of_eq_two (Φ : DecoratedGraph ℓ L V level) (h2 : ℓ = 2) (w : V) :
    ((Φ.labelTwo w).cast : ZMod 2) = if level w = 1 then 1 else 0 := by
  rw [ZMod.cast_eq_val, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (Φ.labelTwo w).val with h | h
  · rw [ite_eq_right fun hw ↦ by simp [(Φ.labelTwo_odd_iff h2 w).2 hw] at h, h, Nat.cast_zero]
  · rw [ite_eq_left ((Φ.labelTwo_odd_iff h2 w).1 h), h, Nat.cast_one]

/-- At `ℓ = 2` the **reciprocity law** says that, for all distinct finite vertices `v` and `w`,
`λ(v, w) + λ(w, v)` is odd exactly when both `v` and `w` have level `1`. -/
theorem isReciprocity_iff (Φ : DecoratedGraph ℓ L V level) (h2 : ℓ = 2) :
    Φ.IsReciprocity ↔ ∀ v w, v ≠ w →
      ((Φ.label v w).cast : ZMod 2) + (Φ.label w v).cast =
        if level v = 1 ∧ level w = 1 then 1 else 0 := by
  refine forall₂_congr fun v w ↦ imp_congr_right fun _ ↦ ?_
  rw [Φ.cast_labelTwo_of_eq_two h2, Φ.cast_labelTwo_of_eq_two h2, eq_add_ite_mul_ite_iff_of_charTwo]

/-! ### Scaling -/

/-- **Scaling** a decorated graph by `γ ∈ ∏_v (ℤ/ℓ^{f(v)})ˣ`: the label `λ(v, w)` out of each
finite vertex `v` is multiplied by `γ_v`. The units and the labels out of `v_ℓ(1)` and `v_ℓ(2)`
are unchanged. -/
def scale (Φ : DecoratedGraph ℓ L V level) (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) :
    DecoratedGraph ℓ L V level where
  gen := Φ.gen
  label v w := ((γ v : ZMod (ℓ ^ level v)).cast : ZMod (ℓ ^ min (level v) (level w))) * Φ.label v w
  labelOne := Φ.labelOne
  labelTwo := Φ.labelTwo
  level_pos := Φ.level_pos
  label_self v := by rw [Φ.label_self, mul_zero]
  labelOne_eq := Φ.labelOne_eq
  labelTwo_odd_iff := Φ.labelTwo_odd_iff

section scale

variable (Φ : DecoratedGraph ℓ L V level) (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ)

@[simp]
theorem scale_gen : (Φ.scale γ).gen = Φ.gen :=
  (rfl)

@[simp]
theorem scale_label (v w : V) :
    (Φ.scale γ).label v w =
      ((γ v : ZMod (ℓ ^ level v)).cast : ZMod (ℓ ^ min (level v) (level w))) * Φ.label v w :=
  (rfl)

@[simp]
theorem scale_labelOne : (Φ.scale γ).labelOne = Φ.labelOne :=
  (rfl)

@[simp]
theorem scale_labelTwo : (Φ.scale γ).labelTwo = Φ.labelTwo :=
  (rfl)

end scale

@[simp]
theorem scale_one (Φ : DecoratedGraph ℓ L V level) : Φ.scale 1 = Φ := by
  refine DecoratedGraph.ext (scale_gen _ _) (funext₂ fun v w ↦ ?_) (scale_labelOne _ _)
    (scale_labelTwo _ _)
  simp [ZMod.cast_one (pow_dvd_pow ℓ (min_le_left (level v) (level w)))]

@[simp]
theorem scale_scale (Φ : DecoratedGraph ℓ L V level) (γ δ : (v : V) → (ZMod (ℓ ^ level v))ˣ) :
    (Φ.scale δ).scale γ = Φ.scale (γ * δ) := by
  refine DecoratedGraph.ext rfl (funext₂ fun v w ↦ ?_) rfl rfl
  simp [ZMod.cast_mul (pow_dvd_pow ℓ (min_le_left (level v) (level w))), mul_assoc]

/-- Scaling is an action of `∏_v (ℤ/ℓ^{f(v)})ˣ` on decorated graphs, `γ • Φ = Φ.scale γ`. -/
instance : MulAction ((v : V) → (ZMod (ℓ ^ level v))ˣ) (DecoratedGraph ℓ L V level) where
  smul γ Φ := Φ.scale γ
  one_smul := scale_one
  mul_smul γ δ Φ := (scale_scale Φ γ δ).symm

@[simp]
theorem smul_eq_scale (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) (Φ : DecoratedGraph ℓ L V level) :
    γ • Φ = Φ.scale γ :=
  rfl

/-- At `ℓ = 2`, scaling does not change the parity of a label. -/
theorem cast_scale_label_of_eq_two (Φ : DecoratedGraph ℓ L V level) (h2 : ℓ = 2)
    (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) (v w : V) :
    (((Φ.scale γ).label v w).cast : ZMod 2) = (Φ.label v w).cast := by
  have hmin := lt_min (Φ.level_pos v) (Φ.level_pos w)
  have h : 2 ∣ ℓ ^ min (level v) (level w) := by
    subst h2
    exact dvd_pow_self 2 (by omega)
  exact ZMod.cast_mul_eq_cast_right_of_two_dvd_of_isUnit h
    (ZMod.isUnit_cast_of_dvd (pow_dvd_pow ℓ (min_le_left _ _)) _) _

/-- At `ℓ = 2`, **scaling preserves the reciprocity law**, since units of `ℤ/2^m`, `m ≥ 1`, are
odd. At odd `ℓ` the law is not preserved. -/
theorem IsReciprocity.scale (h2 : ℓ = 2) {Φ : DecoratedGraph ℓ L V level} (hΦ : Φ.IsReciprocity)
    (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) : (Φ.scale γ).IsReciprocity := by
  intro v w hvw
  simpa only [cast_scale_label_of_eq_two Φ h2, scale_labelTwo] using hΦ v w hvw

/-- At `ℓ = 2`, a decorated graph satisfies the reciprocity law exactly when its scalings do. -/
@[simp]
theorem isReciprocity_scale_iff (h2 : ℓ = 2) {Φ : DecoratedGraph ℓ L V level}
    (γ : (v : V) → (ZMod (ℓ ^ level v))ˣ) : (Φ.scale γ).IsReciprocity ↔ Φ.IsReciprocity := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.scale h2 γ⟩
  simpa using h.scale h2 γ⁻¹

end DecoratedGraph

end TauCeti
