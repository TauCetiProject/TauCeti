/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import TauCeti.Data.ZMod.Cast
import TauCeti.Data.ZMod.Two

/-!
# Decorated graphs

Fix a prime `ℓ`. A *decorated graph* in the sense of Koymans and Pagano has a countable vertex set
`Ω = V ⊔ {v_ℓ(1), v_ℓ(2)}`. The two vertices `v_ℓ(1)`, `v_ℓ(2)` have level `∞`; every other vertex
`v ∈ V` has a level `f(v) ≥ 1`, a unit `g(v)` of `ℤ/ℓ^{f(v)}`, and every ordered pair of vertices
other than `{v_ℓ(1), v_ℓ(2)}` carries a label `λ(v, w) ∈ ℤ/ℓ^{min(f(v), f(w))}`. The labels into
the two infinite vertices vanish, and the labels out of `v_ℓ(1)` are determined by the levels and
the units through an `ℓ`-adic logarithm. At `ℓ = 2` the parity of the labels out of `v₂(2)` is
determined by the levels, and *reciprocity graphs* satisfy a reciprocity law modulo `2`.

Decorated graphs record the extension classes of two-step nilpotent pro-`ℓ` groups whose
abelianization is `ℤ_ℓ² × ∏_{v ∈ V} ℤ/ℓ^{f(v)}`; the Rado conditions on them, which govern when
two such groups are isomorphic, are in `TauCeti.Combinatorics.DecoratedGraph.Rado`.

In Lean the vertex type `V` holds only the finite vertices and the levels are a function
`level : V → ℕ`. `V` is an arbitrary type: countability is not part of the structure, and is
assumed only by the results that need it. The labels out of the infinite vertices are the fields
`labelOne` and `labelTwo`; the labels into them, which vanish, are not stored. The diagonal labels
are stored and vanish.

## Main definitions

* `TauCeti.LogNormalization ℓ`: a group isomorphism from the principal units `1 + qℤ_ℓ`
  (`q = ℓ` for odd `ℓ`, `q = 4` for `ℓ = 2`) onto `ℤ_ℓ`. One exists, `u ↦ log u / q`.
* `TauCeti.logLabel L n α`: the label `log_ℓ(1 + α ℓ^n) mod ℓ^n` prescribed from `v_ℓ(1)` to a
  vertex of level `n` and unit `α`.
* `TauCeti.DecoratedGraph ℓ L V level`: decorated graphs on `V` with levels `level`.
* `TauCeti.DecoratedGraph.Iso`: isomorphisms of decorated graphs, with `refl`, `symm` and `trans`.
* `TauCeti.DecoratedGraph.IsReciprocity`: the reciprocity law modulo `2`.
* `TauCeti.DecoratedGraph.scale`: scaling the labels out of each finite vertex by a unit; it is a
  group action of `∏_v (ℤ/ℓ^{f(v)})ˣ`.

## Main results

* `TauCeti.DecoratedGraph.isReciprocity_iff`: at `ℓ = 2` the reciprocity law says that, for
  distinct finite vertices `v` and `w`, `λ(v, w) + λ(w, v)` is odd exactly when `f(v) = f(w) = 1`.
* `TauCeti.DecoratedGraph.IsReciprocity.scale`: at `ℓ = 2` scaling preserves the reciprocity law.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Definitions 2.1, 3.1 and 3.2 and §2.
-/

public section

namespace TauCeti

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-! ### The logarithm normalization -/

variable (ℓ) in
/-- A **logarithm normalization** at the prime `ℓ`: an isomorphism `log_ℓ` from the group of
principal units `1 + qℤ_ℓ` onto the additive group `ℤ_ℓ`, where `q = ℓ ^ padicUnitsDepth ℓ` is `ℓ`
for odd `ℓ` and `4` for `ℓ = 2`. Decorated graphs and the labels out of `v_ℓ(1)` are taken relative
to one normalization; `TauCeti.unitsPrincipalLogEquiv`, `u ↦ log u / q`, is one. -/
abbrev LogNormalization : Type :=
  unitsPrincipal ℓ (padicUnitsDepth ℓ) ≃* Multiplicative ℤ_[ℓ]

/-- Logarithm normalizations exist: `u ↦ log u / q` is one. -/
instance LogNormalization.instNonempty : Nonempty (LogNormalization ℓ) :=
  ⟨(unitsPrincipalLogEquiv ℓ).toMulEquiv⟩

/-- For `q = ℓ ^ padicUnitsDepth ℓ` dividing `ℓ ^ n`, the element `1 + a ℓ ^ n` is `1` modulo
`q`. -/
private theorem pow_padicUnitsDepth_dvd_one_add_mul_pow_sub_one {n : ℕ}
    (h : padicUnitsDepth ℓ ≤ n) (a : ℤ_[ℓ]) :
    (ℓ : ℤ_[ℓ]) ^ padicUnitsDepth ℓ ∣ 1 + a * (ℓ : ℤ_[ℓ]) ^ n - 1 := by
  rw [add_sub_cancel_left]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ h) a

/-- The label `log_ℓ(1 + α ℓ^n) mod ℓ^n` prescribed from the infinite vertex `v_ℓ(1)` to a vertex
of level `n` and unit `α`. Here `α` is lifted to `ℤ_ℓ` through its representative in `[0, ℓ^n)`.
For positive `n`, the element `1 + α ℓ^n` is a principal unit `1 + qℤ_ℓ` exactly when `q ∣ ℓ^n`,
that is, for every `n ≥ 1` when `ℓ` is odd and for `n ≥ 2` when `ℓ = 2`; below that the label is
not prescribed, and `logLabel` is `0`. At `n = 0` the label lies in the trivial ring `ℤ/1`. -/
noncomputable def logLabel (L : LogNormalization ℓ) (n : ℕ) (α : (ZMod (ℓ ^ n))ˣ) :
    ZMod (ℓ ^ n) :=
  if h : padicUnitsDepth ℓ ≤ n then
    PadicInt.toZModPow n (L (unitsPrincipalMk (padicUnitsDepth_pos ℓ).ne'
      (pow_padicUnitsDepth_dvd_one_add_mul_pow_sub_one h
        (((α : ZMod (ℓ ^ n)).val : ℕ) : ℤ_[ℓ])))).toAdd
  else 0

/-- `logLabel L n α` is the reduction modulo `ℓ ^ n` of the logarithm of the principal unit
`1 + α ℓ ^ n`, for the representative of `α` in `[0, ℓ^n)`, whenever this is a principal unit of
`1 + qℤ_ℓ`. -/
theorem logLabel_eq_toZModPow (L : LogNormalization ℓ) {n : ℕ} (α : (ZMod (ℓ ^ n))ˣ)
    (u : unitsPrincipal ℓ (padicUnitsDepth ℓ))
    (hu : ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 + (((α : ZMod (ℓ ^ n)).val : ℕ) : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ n) :
    logLabel L n α = PadicInt.toZModPow n (L u).toAdd := by
  by_cases h : padicUnitsDepth ℓ ≤ n
  · have hu' : u = unitsPrincipalMk (padicUnitsDepth_pos ℓ).ne'
        (pow_padicUnitsDepth_dvd_one_add_mul_pow_sub_one h
          (((α : ZMod (ℓ ^ n)).val : ℕ) : ℤ_[ℓ])) := by
      ext
      rw [hu, coe_unitsPrincipalMk]
    simp only [logLabel, h, ↓reduceDIte, hu']
  -- Below the depth, either `n = 0` and `ℤ/ℓ^n` is trivial, or `ℓ = 2`, `n = 1` and
  -- `1 + 2α = 3` is not `1` modulo `4`.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (ZMod (ℓ ^ 0)) := by
      rw [pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  have h2 : ℓ = 2 := by
    by_contra h2
    rw [padicUnitsDepth_of_ne_two h2] at h
    omega
  subst h2
  obtain rfl : n = 1 := by
    rw [padicUnitsDepth_two] at h
    omega
  have : Fact (1 < 2 ^ 1) := ⟨by norm_num⟩
  have hα : (α : ZMod (2 ^ 1)).val = 1 :=
    (ZMod.val_eq_one (by norm_num) _).2 (ZMod.ne_zero_iff_eq_one.1 α.ne_zero)
  have hu2 := u.prop
  rw [mem_unitsPrincipal_iff_toZModPow, hu, hα, padicUnitsDepth_two] at hu2
  simp only [map_add, map_one, map_mul, map_natCast, pow_one] at hu2
  exact absurd hu2 (by decide)

/-- Below the range where it is prescribed, `logLabel` is `0`. -/
@[simp]
theorem logLabel_eq_zero_of_lt (L : LogNormalization ℓ) {n : ℕ} (h : n < padicUnitsDepth ℓ)
    (α : (ZMod (ℓ ^ n))ˣ) : logLabel L n α = 0 := by
  simp only [logLabel, h.not_ge, ↓reduceDIte]

/-! ### Decorated graphs -/

variable (ℓ) in
/-- A **decorated graph** at the prime `ℓ` (Koymans–Pagano, Definitions 2.1 and 3.1) on the finite
vertices `V`, with levels `f = level`, relative to the logarithm normalization `L`.

The two vertices `v_ℓ(1)`, `v_ℓ(2)` of level `∞` are not elements of `V`: the labels out of them
are `labelOne` and `labelTwo`, the labels into them are `0` and not stored, and the pair
`{v_ℓ(1), v_ℓ(2)}` carries no label. The labels out of `v_ℓ(1)` are the prescribed values
`logLabel` wherever these are defined, that is, except at vertices of level `1` when `ℓ = 2`. At
`ℓ = 2` the label out of `v₂(2)` into `w` is odd exactly when `f(w) = 1`. -/
@[ext]
structure DecoratedGraph (L : LogNormalization ℓ) (V : Type*) (level : V → ℕ) where
  /-- The unit `g(v)` of `ℤ/ℓ^{f(v)}` at a finite vertex `v`. -/
  gen : (v : V) → (ZMod (ℓ ^ level v))ˣ
  /-- The label `λ(v, w) ∈ ℤ/ℓ^{min(f(v), f(w))}` of an ordered pair of finite vertices. -/
  label : (v w : V) → ZMod (ℓ ^ min (level v) (level w))
  /-- The label `λ(v_ℓ(1), w) ∈ ℤ/ℓ^{f(w)}`. -/
  labelOne : (w : V) → ZMod (ℓ ^ level w)
  /-- The label `λ(v_ℓ(2), w) ∈ ℤ/ℓ^{f(w)}`. -/
  labelTwo : (w : V) → ZMod (ℓ ^ level w)
  /-- Finite levels are at least `1`. -/
  level_pos : ∀ v, 1 ≤ level v
  /-- The diagonal labels vanish. -/
  label_self : ∀ v, label v v = 0
  /-- The labels out of `v_ℓ(1)` are prescribed by the levels and the units, except at vertices
  of level `1` when `ℓ = 2`. -/
  labelOne_eq : ∀ w, padicUnitsDepth ℓ ≤ level w → labelOne w = logLabel L (level w) (gen w)
  /-- At `ℓ = 2` the label `λ(v₂(2), w)` is odd exactly when `f(w) = 1`. -/
  cast_labelTwo_eq_one_iff : ℓ = 2 → ∀ w, ((labelTwo w).cast : ZMod 2) = 1 ↔ level w = 1

namespace DecoratedGraph

variable {L : LogNormalization ℓ} {V W X : Type*} {level : V → ℕ} {level' : W → ℕ}
  {level'' : X → ℕ}

attribute [simp] label_self

/-! ### Isomorphisms -/

/-- An **isomorphism of decorated graphs**: a bijection of the finite vertices preserving the
levels, the units and all labels, those out of `v_ℓ(1)` and `v_ℓ(2)` included. Since the levels
agree, the comparisons are casts between equal moduli. Such an isomorphism fixes `v_ℓ(1)` and
`v_ℓ(2)`; between Rado graphs no bijection of `Ω` preserving the decorations exchanges them. -/
structure Iso (Φ : DecoratedGraph ℓ L V level) (Ψ : DecoratedGraph ℓ L W level') where
  /-- The bijection of finite vertices. -/
  toEquiv : V ≃ W
  /-- The bijection preserves the levels. -/
  level_apply : ∀ v, level' (toEquiv v) = level v
  /-- The bijection preserves the units. -/
  gen_apply : ∀ v,
    ((Ψ.gen (toEquiv v) : ZMod (ℓ ^ level' (toEquiv v))).cast : ZMod (ℓ ^ level v)) = Φ.gen v
  /-- The bijection preserves the labels between finite vertices. -/
  label_apply : ∀ v w,
    ((Ψ.label (toEquiv v) (toEquiv w)).cast : ZMod (ℓ ^ min (level v) (level w))) = Φ.label v w
  /-- The bijection preserves the labels out of `v_ℓ(1)`. -/
  labelOne_apply : ∀ v, ((Ψ.labelOne (toEquiv v)).cast : ZMod (ℓ ^ level v)) = Φ.labelOne v
  /-- The bijection preserves the labels out of `v_ℓ(2)`. -/
  labelTwo_apply : ∀ v, ((Ψ.labelTwo (toEquiv v)).cast : ZMod (ℓ ^ level v)) = Φ.labelTwo v

namespace Iso

variable {Φ : DecoratedGraph ℓ L V level} {Ψ : DecoratedGraph ℓ L W level'}
  {Ξ : DecoratedGraph ℓ L X level''}

/-- The identity isomorphism of a decorated graph. -/
def refl (Φ : DecoratedGraph ℓ L V level) : Φ.Iso Φ where
  toEquiv := Equiv.refl V
  level_apply _ := rfl
  gen_apply _ := ZMod.cast_id _ _
  label_apply _ _ := ZMod.cast_id _ _
  labelOne_apply _ := ZMod.cast_id _ _
  labelTwo_apply _ := ZMod.cast_id _ _

/-- The inverse of an isomorphism of decorated graphs. -/
def symm (e : Φ.Iso Ψ) : Ψ.Iso Φ where
  toEquiv := e.toEquiv.symm
  level_apply w := by
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
    rw [Equiv.symm_apply_apply, e.level_apply]
  gen_apply w := by
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
    rw [Equiv.symm_apply_apply, ← e.gen_apply, ZMod.cast_cast_zmod_of_le (by rw [e.level_apply])]
  label_apply w w' := by
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
    obtain ⟨v', rfl⟩ := e.toEquiv.surjective w'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← e.label_apply,
      ZMod.cast_cast_zmod_of_le (by rw [e.level_apply, e.level_apply])]
  labelOne_apply w := by
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
    rw [Equiv.symm_apply_apply, ← e.labelOne_apply,
      ZMod.cast_cast_zmod_of_le (by rw [e.level_apply])]
  labelTwo_apply w := by
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
    rw [Equiv.symm_apply_apply, ← e.labelTwo_apply,
      ZMod.cast_cast_zmod_of_le (by rw [e.level_apply])]

/-- The composition of two isomorphisms of decorated graphs. -/
def trans (e : Φ.Iso Ψ) (f : Ψ.Iso Ξ) : Φ.Iso Ξ where
  toEquiv := e.toEquiv.trans f.toEquiv
  level_apply v := (f.level_apply _).trans (e.level_apply v)
  gen_apply v := by
    rw [Equiv.trans_apply, ← e.gen_apply, ← f.gen_apply,
      ZMod.cast_cast_of_dvd (by rw [e.level_apply]) (by rw [f.level_apply])]
  label_apply v w := by
    rw [Equiv.trans_apply, Equiv.trans_apply, ← e.label_apply, ← f.label_apply,
      ZMod.cast_cast_of_dvd (by rw [e.level_apply, e.level_apply])
        (by rw [f.level_apply, f.level_apply])]
  labelOne_apply v := by
    rw [Equiv.trans_apply, ← e.labelOne_apply, ← f.labelOne_apply,
      ZMod.cast_cast_of_dvd (by rw [e.level_apply]) (by rw [f.level_apply])]
  labelTwo_apply v := by
    rw [Equiv.trans_apply, ← e.labelTwo_apply, ← f.labelTwo_apply,
      ZMod.cast_cast_of_dvd (by rw [e.level_apply]) (by rw [f.level_apply])]

@[simp]
theorem refl_toEquiv (Φ : DecoratedGraph ℓ L V level) : (refl Φ).toEquiv = Equiv.refl V :=
  (rfl)

@[simp]
theorem symm_toEquiv (e : Φ.Iso Ψ) : e.symm.toEquiv = e.toEquiv.symm :=
  (rfl)

@[simp]
theorem trans_toEquiv (e : Φ.Iso Ψ) (f : Ψ.Iso Ξ) :
    (e.trans f).toEquiv = e.toEquiv.trans f.toEquiv :=
  (rfl)

end Iso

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
  split_ifs with hw
  · exact (Φ.cast_labelTwo_eq_one_iff h2 w).2 hw
  · exact not_not.1 fun h ↦ hw <| (Φ.cast_labelTwo_eq_one_iff h2 w).1 (ZMod.ne_zero_iff_eq_one.1 h)

/-- At `ℓ = 2` the **reciprocity law** says that, for all distinct finite vertices `v` and `w`,
`λ(v, w) + λ(w, v)` is odd exactly when both `v` and `w` have level `1`. -/
theorem isReciprocity_iff (Φ : DecoratedGraph ℓ L V level) (h2 : ℓ = 2) :
    Φ.IsReciprocity ↔ ∀ v w, v ≠ w →
      ((Φ.label v w).cast : ZMod 2) + (Φ.label w v).cast =
        if level v = 1 ∧ level w = 1 then 1 else 0 := by
  refine forall₂_congr fun v w ↦ imp_congr_right fun _ ↦ ?_
  rw [Φ.cast_labelTwo_of_eq_two h2, Φ.cast_labelTwo_of_eq_two h2, ite_zero_mul_ite_zero, one_mul,
    add_comm, CharTwo.eq_add_iff_add_eq]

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
  cast_labelTwo_eq_one_iff := Φ.cast_labelTwo_eq_one_iff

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
  have hmin := le_min (Φ.level_pos v) (Φ.level_pos w)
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
