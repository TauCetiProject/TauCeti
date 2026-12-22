/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
public import TauCeti.CategoryTheory.Functor.ProZero
import Mathlib.RingTheory.Multiplicity

/-!
# Pro-zero towers of modules

A tower of modules `A₀ ← A₁ ← A₂ ← ⋯` is pro-zero (`CategoryTheory.Functor.IsProZero`) when every
term `Aₙ` is killed by some composite transition `Aₘ → Aₙ`. This file shows that a pro-zero tower
has `lim A = 0` and `lim¹ A = 0`, so pro-zero error terms are invisible to `lim` and `lim¹`.

The basic family of examples is the tower `R ← R ← ⋯` whose transitions are right multiplication
by an element `a`: it is pro-zero exactly when `a` is nilpotent. In particular, for a prime `p` the
tower `ℤ ← ℤ ← ⋯` with transitions multiplication by `p` is not pro-zero.

The file also gives a pro-zero criterion for towers over a commutative ring `R` with an ideal `I`.
Suppose that from some level `d` on every transition map `Aₖ₊₁ → Aₖ` lands in `I • Aₖ`. Then the
composite transition `A_{w+n} → A_w` lands in `Iⁿ • A_w` for `w ≥ d`, and if moreover each `Aₙ` is
killed by a power of `I`, the tower is pro-zero.

This is the Artin–Rees step in Huber's proof that a Huber ring with a noetherian ring of
definition is sheafy. There `Aₖ = Hᵖ(Y, Iᵏ𝒢)` for `p ≥ 1` and a coherent sheaf `𝒢` on a scheme
`Y` proper over a noetherian ring `C` with ideal `I`, and the transitions are induced by the
inclusions `Iᵏ⁺¹𝒢 ⊆ Iᵏ𝒢`. The direct sum `⨁ₖ Aₖ` is a finitely generated graded module over the
Rees algebra `C[It]` (EGA III, 3.3.2). So by
`reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul` every element of `Aₖ₊₁`, for `k`
large, is a sum of products `(a t) • x` with `a ∈ I` and `x ∈ Aₖ`. The transition sends such a
product to `a • x`, so it lands in `I • Aₖ`. When `Y → Spec C` is an isomorphism over the
complement of `V(I)`, as for the submodule blowup of Huber's proof, a power of `I` kills each `Aₖ`
(`TauCeti.Huber.PairOfDefinition.exists_pow_le_annihilator_cohomology_submoduleBlowup`). The tower
is then pro-zero: for each `u` there is `v` such that every class of `A_v` dies in `A_u`.

The torsion hypothesis cannot be dropped: in the multiplication-by-`p` tower of integers every
transition lands in `p • ℤ`, but the tower is not pro-zero.

## Main declarations

* `TauCeti.ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero`: a tower of modules is pro-zero
  exactly when every term is killed by some composite transition `transitionOfLE`.
* `TauCeti.ModuleTower.lim_eq_bot_of_isProZero`,
  `TauCeti.ModuleTower.subsingleton_limOne_of_isProZero`: pro-zero towers have vanishing `lim` and
  `lim¹`; `TauCeti.ModuleTower.isMittagLeffler_of_isProZero`: they are Mittag-Leffler.
* `TauCeti.ModuleTower.limMap_comp_eq_zero_of_isProZero`,
  `TauCeti.ModuleTower.limOneMap_comp_eq_zero_of_isProZero`: a morphism of towers factoring
  through a pro-zero tower induces zero on `lim` and on `lim¹`.
* `TauCeti.ModuleTower.range_transitionOfLE_le_pow_smul_top`: if the transitions between levels
  `w` and `k` land in `I` times their targets, the composite transition `Aₖ → A_w` lands in
  `I ^ (k - w) • A_w`.
* `TauCeti.ModuleTower.transitionOfLE_eq_zero_of_pow_le_annihilator`: an explicit level from
  which the composite transitions into `Aₙ` vanish, when `I ^ c` kills `Aₙ`.
* `TauCeti.ModuleTower.isProZero_of_range_transition_le_smul_top`: a tower whose transitions
  eventually land in `I` times their targets, and whose terms are killed by powers of `I`, is
  pro-zero.
* `TauCeti.ModuleTower.multiplicationTower`: the tower `R ← R ← ⋯` with transitions right
  multiplication by `a`.
* `TauCeti.ModuleTower.multiplicationTowerProductEquiv`: the product of its terms is the module of
  sequences `ℕ → R`, on which the shift is `δ(x)ₙ = xₙ - xₙ₊₁ * a`
  (`TauCeti.ModuleTower.multiplicationTowerProductEquiv_shift`).
* `TauCeti.ModuleTower.lim_multiplicationTower_eq_bot`: for an integer `p` that is not a unit, the
  multiplication-by-`p` tower of integers has `lim = 0`.
* `TauCeti.ModuleTower.isProZero_multiplicationTower_iff`: it is pro-zero exactly when `a` is
  nilpotent; `TauCeti.ModuleTower.isProZero_multiplicationTower_iff_eq_zero` is the case of a
  reduced ring.

## References

* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212 (2018),
  §3 (pro-zero towers, in their almost form).
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §2, proof of (1.3.1)(i), p. 528.
* A. Grothendieck, *Éléments de géométrie algébrique III*, Publ. Math. IHÉS 11 (1961),
  Ch. III, (3.3.1) and (3.3.2).
-/

public section

noncomputable section

namespace TauCeti

namespace ModuleTower

open CategoryTheory Opposite

universe v u

section IsProZero

variable {R : Type u} [Ring R] (F : ModuleTower.{v} R)

/-- A tower of modules is pro-zero exactly when every term `Aₙ` is killed by some composite
transition `Aₘ → Aₙ`. -/
theorem isProZero_iff_exists_transitionOfLE_eq_zero :
    F.IsProZero ↔ ∀ n, ∃ (m : ℕ) (h : n ≤ m), F.transitionOfLE h = 0 := by
  rw [Functor.isProZero_iff_forall_exists_le]
  simp only [ModuleCat.hom_ext_iff, ModuleCat.hom_zero, transitionOfLE_def]

variable {F}

/-- A pro-zero tower has `lim A = 0`. -/
theorem lim_eq_bot_of_isProZero (hF : F.IsProZero) : F.lim = ⊥ := by
  have h := hF.isZero_of_isLimit F.isLimitLimCone
  rw [limCone_pt, ModuleCat.isZero_of_iff_subsingleton] at h
  exact Submodule.subsingleton_iff_eq_bot.1 h

/-- A pro-zero tower is Mittag-Leffler: the images of the composite transitions into each term
are eventually zero. -/
theorem isMittagLeffler_of_isProZero (hF : F.IsProZero) : F.IsMittagLeffler := by
  refine (F.isMittagLeffler_iff_ranges).2 fun n ↦ ?_
  obtain ⟨m, h, hm⟩ := (F.isProZero_iff_exists_transitionOfLE_eq_zero).1 hF n
  exact ⟨m, h, fun k hmk ↦ by simp [← F.transitionOfLE_comp_transitionOfLE h hmk, hm]⟩

/-- A pro-zero tower has `lim¹ A = 0`. -/
theorem subsingleton_limOne_of_isProZero (hF : F.IsProZero) : Subsingleton F.limOne :=
  F.subsingleton_limOne_of_isMittagLeffler (isMittagLeffler_of_isProZero hF)

variable {G Q : ModuleTower.{v} R}

/-- A morphism of towers that factors through a pro-zero tower induces zero on inverse limits. -/
theorem limMap_comp_eq_zero_of_isProZero (π : F ⟶ Q) (ι : Q ⟶ G) (hQ : Q.IsProZero) :
    limMap (π ≫ ι) = 0 := by
  have : Subsingleton Q.lim := Submodule.subsingleton_iff_eq_bot.mpr (lim_eq_bot_of_isProZero hQ)
  exact LinearMap.ext fun x ↦ by simp [Subsingleton.elim (limMap π x) 0]

/-- A morphism of towers that factors through a pro-zero tower induces zero on first derived
limits. -/
theorem limOneMap_comp_eq_zero_of_isProZero (π : F ⟶ Q) (ι : Q ⟶ G) (hQ : Q.IsProZero) :
    limOneMap (π ≫ ι) = 0 := by
  have := subsingleton_limOne_of_isProZero hQ
  exact LinearMap.ext fun x ↦ by simp [Subsingleton.elim (limOneMap π x) 0]

end IsProZero

section IdealContracting

/-! ### Towers whose transitions land in `I` times their targets -/

variable {R : Type u} [CommRing R] (F : ModuleTower.{v} R) (I : Ideal R)

/-- If every transition `Aⱼ₊₁ → Aⱼ` with `w ≤ j < k` lands in `I • Aⱼ`, then the composite
transition `Aₖ → A_w` lands in `I ^ (k - w) • A_w`. -/
theorem range_transitionOfLE_le_pow_smul_top {w k : ℕ} (hwk : w ≤ k)
    (hF : ∀ j, w ≤ j → j < k → LinearMap.range (F.transition j) ≤ I • ⊤) :
    LinearMap.range (F.transitionOfLE hwk) ≤ I ^ (k - w) • ⊤ := by
  induction k, hwk using Nat.le_induction with
  | base => simp
  | succ k hwk ih =>
    rw [← F.transitionOfLE_comp_transitionOfLE hwk (Nat.le_succ k), transitionOfLE_succ,
      LinearMap.range_comp, Nat.sub_add_comm hwk, pow_succ', Submodule.mul_smul]
    calc (LinearMap.range (F.transition k)).map (F.transitionOfLE hwk)
        _ ≤ (I • ⊤ : Submodule R (F.obj (op k))).map (F.transitionOfLE hwk) :=
          Submodule.map_mono (hF k hwk k.lt_succ_self)
        _ = I • LinearMap.range (F.transitionOfLE hwk) := by
          rw [Submodule.map_smul'', Submodule.map_top]
        _ ≤ I • I ^ (k - w) • ⊤ :=
          Submodule.smul_mono le_rfl (ih fun j hwj hjk ↦ hF j hwj (hjk.trans k.lt_succ_self))

/-- **An explicit vanishing level.** Suppose `I ^ c` kills `Aₙ`, and every transition
`Aⱼ₊₁ → Aⱼ` with `w ≤ j < k` lands in `I • Aⱼ`, where `n ≤ w` and `w + c ≤ k`. Then the composite
transition `Aₖ → Aₙ` vanishes. -/
theorem transitionOfLE_eq_zero_of_pow_le_annihilator {n k : ℕ} (h : n ≤ k) {w c : ℕ}
    (hnw : n ≤ w) (hwk : w + c ≤ k)
    (hF : ∀ j, w ≤ j → j < k → LinearMap.range (F.transition j) ≤ I • ⊤)
    (hc : I ^ c ≤ Module.annihilator R (F.obj (op n))) :
    F.transitionOfLE h = 0 := by
  have hw : w ≤ k := (Nat.le_add_right w c).trans hwk
  rw [← LinearMap.range_eq_bot, ← F.transitionOfLE_comp_transitionOfLE hnw hw,
    LinearMap.range_comp, eq_bot_iff]
  calc (LinearMap.range (F.transitionOfLE hw)).map (F.transitionOfLE hnw)
      _ ≤ (I ^ c • ⊤ : Submodule R (F.obj (op w))).map (F.transitionOfLE hnw) :=
        Submodule.map_mono <| (F.range_transitionOfLE_le_pow_smul_top I hw hF).trans <|
          Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))
      _ ≤ I ^ c • ⊤ := by
        rw [Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top
      _ = ⊥ := by
        rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
        exact hc

/-- **Pro-zero towers from `I`-contracting transitions.** If from some level on every transition
`Aₖ₊₁ → Aₖ` lands in `I • Aₖ`, and every term `Aₙ` is killed by some power of `I`, then the tower
is pro-zero: every `Aₙ` is killed by some composite transition `Aₘ → Aₙ`.

This is the Artin–Rees step of Huber's proof of (1.3.1)(i), applied to the cohomology modules
`Aₖ = Hᵖ(Y, Iᵏ𝒢)`. -/
theorem isProZero_of_range_transition_le_smul_top
    (hF : ∃ d, ∀ k ≥ d, LinearMap.range (F.transition k) ≤ I • ⊤)
    (htors : ∀ n, ∃ c, I ^ c ≤ Module.annihilator R (F.obj (op n))) :
    F.IsProZero := by
  obtain ⟨d, hd⟩ := hF
  rw [isProZero_iff_exists_transitionOfLE_eq_zero]
  intro n
  obtain ⟨c, hc⟩ := htors n
  refine ⟨max n d + c, by omega, ?_⟩
  exact F.transitionOfLE_eq_zero_of_pow_le_annihilator I _ (le_max_left n d) le_rfl
    (fun j hj _ ↦ hd j ((le_max_right n d).trans hj)) hc

end IdealContracting

section MultiplicationTower

variable {R : Type u} [Ring R]

/-- The tower `R ← R ← R ← ⋯` of left `R`-modules whose transition maps are right multiplication
`x ↦ x * a` by an element `a`. -/
@[expose] def multiplicationTower (a : R) : ModuleTower.{u} R :=
  Functor.ofOpSequence (X := fun _ ↦ ModuleCat.of R R) fun _ ↦
    ModuleCat.ofHom (LinearMap.toSpanSingleton R R a)

@[simp]
theorem multiplicationTower_obj (a : R) (n : ℕ) :
    (multiplicationTower a).obj (op n) = ModuleCat.of R R :=
  (rfl)

@[simp]
theorem multiplicationTower_transition (a : R) (n : ℕ) :
    (multiplicationTower a).transition n = LinearMap.toSpanSingleton R R a := by
  simp only [multiplicationTower, transition_def, Functor.ofOpSequence_map_homOfLE_succ]
  -- `ModuleCat.hom_ofHom`, stated for the carrier `R` rather than `ModuleCat.of R R`
  rfl

/-- The composite transition `Aₖ → Aₙ` of `multiplicationTower a` is right multiplication by
`a ^ (k - n)`. -/
@[simp]
theorem multiplicationTower_transitionOfLE (a : R) {n k : ℕ} (h : n ≤ k) :
    (multiplicationTower a).transitionOfLE h = LinearMap.toSpanSingleton R R (a ^ (k - n)) := by
  -- The `have`s are stated for `R →ₗ[R] R`; the goals are about the defeq carrier of
  -- `ModuleCat.of R R`, on which the `toSpanSingleton` lemmas do not fire syntactically.
  induction k, h using Nat.le_induction with
  | base =>
    have key : (LinearMap.id : R →ₗ[R] R) = LinearMap.toSpanSingleton R R (a ^ (n - n)) := by
      ext; simp
    rw [transitionOfLE_refl]
    exact key
  | succ k h ih =>
    have key : LinearMap.toSpanSingleton R R (a ^ (k - n)) ∘ₗ LinearMap.toSpanSingleton R R a =
        LinearMap.toSpanSingleton R R (a ^ (k + 1 - n)) := by
      rw [LinearMap.toSpanSingleton_comp_toSpanSingleton, smul_eq_mul, Nat.succ_sub h, pow_succ']
    rw [← transitionOfLE_comp_transitionOfLE _ h (Nat.le_succ k), ih, transitionOfLE_succ,
      multiplicationTower_transition]
    exact key

/-- The terms of `multiplicationTower a` are `R` itself, so the product of its terms is the module
of sequences `ℕ → R`. -/
def multiplicationTowerProductEquiv (a : R) : (multiplicationTower a).Product ≃ₗ[R] (ℕ → R) :=
  -- `(multiplicationTower a).obj (op n)` is `ModuleCat.of R R` by definition
  LinearEquiv.refl R (ℕ → R)

/-- The `n`-th term of the sequence attached to a family `x` is its component `xₙ`. Not `@[simp]`:
it would rewrite the left-hand side of `multiplicationTowerProductEquiv_shift`. -/
theorem multiplicationTowerProductEquiv_apply (a : R) (x : (multiplicationTower a).Product)
    (n : ℕ) : multiplicationTowerProductEquiv a x n = x n :=
  (rfl)

/-- The component `xₙ` of the family attached to a sequence `x` is its `n`-th term. -/
theorem multiplicationTowerProductEquiv_symm_apply (a : R) (x : ℕ → R) (n : ℕ) :
    (multiplicationTowerProductEquiv a).symm x n = x n :=
  (rfl)

/-- The shift map of `multiplicationTower a`, as a map of sequences:
`δ(x)ₙ = xₙ - xₙ₊₁ * a`. -/
@[simp]
theorem multiplicationTowerProductEquiv_shift (a : R) (x : (multiplicationTower a).Product)
    (n : ℕ) :
    multiplicationTowerProductEquiv a ((multiplicationTower a).shift x) n =
      multiplicationTowerProductEquiv a x n - multiplicationTowerProductEquiv a x (n + 1) * a := by
  rw [← smul_eq_mul, ← LinearMap.toSpanSingleton_apply, ← multiplicationTower_transition]
  exact shift_apply _ x n

/-- A sequence lies in `lim` of `multiplicationTower a` exactly when `xₙ₊₁ * a = xₙ` for all
`n`. -/
theorem mem_lim_multiplicationTower_iff {a : R} {x : (multiplicationTower a).Product} :
    x ∈ (multiplicationTower a).lim ↔ ∀ n,
      multiplicationTowerProductEquiv a x (n + 1) * a = multiplicationTowerProductEquiv a x n := by
  rw [lim_eq_ker, LinearMap.mem_ker, ← (multiplicationTowerProductEquiv a).map_eq_zero_iff,
    funext_iff]
  simp only [multiplicationTowerProductEquiv_shift, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun n ↦ eq_comm

/-- **The multiplication-by-`p` tower has vanishing limit** for every integer `p` that is not a
unit: every term of a compatible family is divisible by every power of `p`. -/
theorem lim_multiplicationTower_eq_bot {p : ℤ} (hp : ¬IsUnit p) :
    (multiplicationTower p).lim = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot ℤ).2 <|
    (multiplicationTowerProductEquiv p).map_eq_zero_iff.1 (funext fun n ↦ ?_)
  set e := multiplicationTowerProductEquiv p
  have hx' := mem_lim_multiplicationTower_iff.1 hx
  have key (k : ℕ) : e x n = e x (n + k) * p ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, ← hx' (n + k), pow_succ', ← mul_assoc, add_assoc]
  have hdvd (k : ℕ) : p ^ k ∣ e x n := ⟨e x (n + k), by rw [key k, mul_comm]⟩
  by_contra h0
  obtain ⟨k, hk⟩ := Int.finiteMultiplicity_iff.2 ⟨mt Int.isUnit_iff_natAbs_eq.2 hp, h0⟩
  exact hk (hdvd (k + 1))

/-- **The multiplication tower is pro-zero exactly for nilpotent elements.** -/
theorem isProZero_multiplicationTower_iff (a : R) :
    (multiplicationTower a).IsProZero ↔ IsNilpotent a := by
  rw [isProZero_iff_exists_transitionOfLE_eq_zero]
  constructor
  · intro h
    obtain ⟨m, _, hm⟩ := h 0
    rw [multiplicationTower_transitionOfLE] at hm
    exact ⟨m - 0, (LinearMap.toSpanSingleton_eq_zero_iff R R).1 hm⟩
  · rintro ⟨k, hk⟩ n
    refine ⟨n + k, by lia, ?_⟩
    rw [multiplicationTower_transitionOfLE, Nat.add_sub_cancel_left, hk]
    exact LinearMap.toSpanSingleton_zero R R

/-- Over a reduced ring the multiplication tower by `a` is pro-zero only for `a = 0`. For instance,
for a prime `p` the tower `ℤ ← ℤ ← ⋯` with transitions multiplication by `p` is not pro-zero. -/
theorem isProZero_multiplicationTower_iff_eq_zero [IsReduced R] (a : R) :
    (multiplicationTower a).IsProZero ↔ a = 0 := by
  rw [isProZero_multiplicationTower_iff, isNilpotent_iff_eq_zero]

end MultiplicationTower

end ModuleTower

end TauCeti
