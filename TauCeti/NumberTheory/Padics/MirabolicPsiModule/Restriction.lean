/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.Padics.MirabolicPsiModule
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# `(P(ℤ_p), φ, ψ)`-modules and restriction to residue balls

Write `u(b) = (1 b; 0 1)` for the unipotent elements of the mirabolic group `P(ℤ_p)`, realised as
`TauCeti.AffineGroup ℤ_[p]`. Following Colmez, a `(P(ℤ_p), φ, ψ)`-module is a
`(P(ℤ_p), ψ)`-module `M` (`TauCeti.MirabolicPsiModule`) with an operator `φ` satisfying

* `φ ∘ (b, a) = (p b, a) ∘ φ`: `φ` commutes with the diagonal units and `φ u(b) = u(p b) φ`;
* `ψ φ = id`, which together with `ψ ∘ (p b, a) = (b, a) ∘ ψ` is the law `ψ u(p b) φ = u(b)`;
* `ψ u(b) φ = 0` for every unit `b ∈ ℤ_pˣ`;
* `∑_{i = 0}^{p - 1} u(i) φ ψ u(-i) = id`.

These are the laws satisfied by measures on `ℤ_p` (with `φ` the pushforward along `x ↦ p x`) and
by étale `(φ, Γ)`-modules. They give a restriction calculus: for `a ∈ ℤ_p` and `n ≥ 0`, the
operator `Res_{a + pⁿℤ_p} = u(a) φⁿ ψⁿ u(-a)` (`TauCeti.MirabolicPhiPsiModule.resBall`) depends
only on the ball `a + pⁿℤ_p`, the operators of nested balls compose to the smaller one and those
of disjoint balls compose to zero, each ball is the sum of the `p` balls of the next depth that it
contains, and `P(ℤ_p)` permutes the operators as it permutes the balls. On measures `Res_U` is
restriction to `U`. The partition law then gives `Res_{ℤ_pˣ} = id - φ ψ`, whose image is the
kernel of `ψ`.

Finally `M` embeds in `M ⊠ ℚ_p` by `ι(z) = (φⁿ z)ₙ`, whose image is `M ⊠ ℤ_p`, and
`Res_{ℤ_p}(x) = ι(x₀)` is a `P(ℤ_p)`-equivariant projector of `M ⊠ ℚ_p` onto `M ⊠ ℤ_p`.

## Main definitions

* `TauCeti.MirabolicPhiPsiModule`: a `(P(ℤ_p), ψ)`-module with an operator `φ` satisfying
  Colmez's four additional laws.
* `TauCeti.MirabolicPhiPsiModule.resBall`: the restriction `Res_{a + pⁿℤ_p} = u(a) φⁿ ψⁿ u(-a)`.
* `TauCeti.MirabolicPhiPsiModule.toBoxtimesQp`: the embedding `ι : M → M ⊠ ℚ_p`.
* `TauCeti.MirabolicPhiPsiModule.boxtimesZp`: its image `M ⊠ ℤ_p`.
* `TauCeti.MirabolicPhiPsiModule.resZp`: the restriction `Res_{ℤ_p}` on `M ⊠ ℚ_p`.

## Main results

* `TauCeti.MirabolicPhiPsiModule.resBall_eq_resBall`: `Res_{a + pⁿℤ_p}` depends only on `a`
  modulo `pⁿ`.
* `TauCeti.MirabolicPhiPsiModule.resBall_comp_resBall_of_le`,
  `TauCeti.MirabolicPhiPsiModule.resBall_comp_resBall_of_ge`: `Res_U Res_V = Res_{U ∩ V}` for
  residue balls `U, V`.
* `TauCeti.MirabolicPhiPsiModule.resBall_eq_sum`: subdivision of a ball into the `pⁿ` balls
  of depth `n` more that it contains; `TauCeti.MirabolicPhiPsiModule.sum_resBall`: the balls of
  depth `n` partition the identity, so linear maps out of `M` can be compared ball by ball
  (`TauCeti.MirabolicPhiPsiModule.linearMap_ext_resBall`).
* `TauCeti.MirabolicPhiPsiModule.ρ_resBall_apply`: `g Res_U = Res_{g U} g` for `g ∈ P(ℤ_p)`.
* `TauCeti.MirabolicPhiPsiModule.resBall_succ_mul_apply`: `Res_{pU} = φ Res_U ψ` for a residue
  ball `U`, with the resulting rules for `ψ` and `φ` against a residue ball
  (`TauCeti.MirabolicPhiPsiModule.ψ_resBall_succ_mul_apply`,
  `TauCeti.MirabolicPhiPsiModule.ψ_resBall_succ_apply_of_isUnit`,
  `TauCeti.MirabolicPhiPsiModule.φ_resBall_apply`).
* `TauCeti.MirabolicPhiPsiModule.sum_Ico_resBall_one`: `Res_{ℤ_pˣ} = id - φ ψ`, and
  `TauCeti.MirabolicPhiPsiModule.range_sum_Ico_resBall_one`: its image is `ker ψ`.
* `TauCeti.MirabolicPhiPsiModule.isProj_resZp`,
  `TauCeti.MirabolicPhiPsiModule.resZp_boxtimesRep_padicPhi_pow_apply`: `Res_{ℤ_p}` projects onto
  `M ⊠ ℤ_p`, and after `diag(p^k, 1)` it is `ι(x_k)`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  §I.3.3–I.3.4, in particular the laws before Proposition I.3.7.
-/

public noncomputable section

namespace TauCeti

open AffineGroup

variable (p : ℕ) [Fact p.Prime]

/-- A `(P(ℤ_p), φ, ψ)`-module in the sense of Colmez, without topology: a `(P(ℤ_p), ψ)`-module
with an `R`-linear operator `φ` such that `φ ∘ (b, a) = (p b, a) ∘ φ`, `ψ φ = id`,
`ψ u(b) φ = 0` for units `b`, and `∑_{i < p} u(i) φ ψ u(-i) = id`, where `u(b) = (b, 1)` is the
unipotent element `(1 b; 0 1)`. -/
@[ext]
structure MirabolicPhiPsiModule (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    extends MirabolicPsiModule p R M where
  /-- The operator `φ`. -/
  φ : M →ₗ[R] M
  /-- `φ ∘ (b, a) = (p b, a) ∘ φ`. -/
  φ_comp_ρ (b : ℤ_[p]) (a : ℤ_[p]ˣ) :
    φ ∘ₗ ρ ⟨.ofAdd b, a⟩ = ρ ⟨.ofAdd ((p : ℤ_[p]) * b), a⟩ ∘ₗ φ
  /-- `ψ` is a left inverse of `φ`. -/
  ψ_comp_φ : ψ ∘ₗ φ = LinearMap.id
  /-- `ψ u(b) φ = 0` for every unit `b`. -/
  ψ_comp_ρ_comp_φ_of_isUnit (b : ℤ_[p]ˣ) : ψ ∘ₗ ρ ⟨.ofAdd (b : ℤ_[p]), 1⟩ ∘ₗ φ = 0
  /-- The residue classes modulo `p` partition the identity: `∑_{i < p} u(i) φ ψ u(-i) = id`. -/
  sum_ρ_comp_φ_comp_ψ_comp_ρ :
    ∑ i ∈ Finset.range p,
      ρ ⟨.ofAdd (i : ℤ_[p]), 1⟩ ∘ₗ φ ∘ₗ ψ ∘ₗ ρ ⟨.ofAdd (-(i : ℤ_[p])), 1⟩ = LinearMap.id

namespace MirabolicPhiPsiModule

variable {p} {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (D : MirabolicPhiPsiModule p R M)

/-! ### The laws in pointwise form -/

/-- `φ (ρ(b, a) z) = ρ(p b, a) (φ z)`. -/
theorem φ_ρ_apply (b : ℤ_[p]) (a : ℤ_[p]ˣ) (z : M) :
    D.φ (D.ρ ⟨.ofAdd b, a⟩ z) = D.ρ ⟨.ofAdd ((p : ℤ_[p]) * b), a⟩ (D.φ z) :=
  LinearMap.congr_fun (D.φ_comp_ρ b a) z

/-- `ψ (φ z) = z`. -/
@[simp]
theorem ψ_φ_apply (z : M) : D.ψ (D.φ z) = z :=
  LinearMap.congr_fun D.ψ_comp_φ z

/-- `ψ (u(b) (φ z)) = 0` for every unit `b`. -/
theorem ψ_ρ_φ_apply_of_isUnit (b : ℤ_[p]ˣ) (z : M) :
    D.ψ (D.ρ ⟨.ofAdd (b : ℤ_[p]), 1⟩ (D.φ z)) = 0 :=
  LinearMap.congr_fun (D.ψ_comp_ρ_comp_φ_of_isUnit b) z

/-- `φ` is injective. -/
theorem φ_injective : Function.Injective D.φ :=
  Function.LeftInverse.injective D.ψ_φ_apply

/-- `ψ` is surjective. -/
theorem ψ_surjective : Function.Surjective D.ψ :=
  Function.LeftInverse.surjective D.ψ_φ_apply

/-- **Colmez's law `ψ u(p b) φ = u(b)`**, the form in which `ψ φ = id` is usually stated,
here for any diagonal unit `a`: `ψ ρ(p b, a) φ = ρ(b, a)`. Colmez's law is the case `a = 1`. -/
theorem ψ_comp_ρ_mul_comp_φ (b : ℤ_[p]) (a : ℤ_[p]ˣ) :
    D.ψ ∘ₗ D.ρ ⟨.ofAdd ((p : ℤ_[p]) * b), a⟩ ∘ₗ D.φ = D.ρ ⟨.ofAdd b, a⟩ := by
  ext z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MirabolicPsiModule.ψ_ρ_apply, ψ_φ_apply]

/-! ### Iterates of `φ` and `ψ` -/

/-- `φⁿ (ρ(b, a) z) = ρ(pⁿ b, a) (φⁿ z)`. -/
theorem φ_pow_ρ_apply (n : ℕ) (b : ℤ_[p]) (a : ℤ_[p]ˣ) (z : M) :
    (D.φ ^ n) (D.ρ ⟨.ofAdd b, a⟩ z) = D.ρ ⟨.ofAdd ((p : ℤ_[p]) ^ n * b), a⟩ ((D.φ ^ n) z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' D.φ, mul_apply_eq_comp, ih, φ_ρ_apply, ← mul_assoc, ← pow_succ',
      mul_apply_eq_comp]

/-- `ψⁿ (φⁿ z) = z`. -/
@[simp]
theorem ψ_pow_φ_pow_apply (n : ℕ) (z : M) : (D.ψ ^ n) ((D.φ ^ n) z) = z := by
  rw [pow_apply_eq_iterate, pow_apply_eq_iterate]
  exact Function.LeftInverse.iterate D.ψ_φ_apply n z

/-- `ψⁿ (ρ(pⁿ c, a) (φⁿ z)) = ρ(c, a) z`; for `a = 1` this is `ψⁿ (u(pⁿ c) (φⁿ z)) = u(c) z`. -/
theorem ψ_pow_ρ_φ_pow_apply_mul (n : ℕ) (c : ℤ_[p]) (a : ℤ_[p]ˣ) (z : M) :
    (D.ψ ^ n) (D.ρ ⟨.ofAdd ((p : ℤ_[p]) ^ n * c), a⟩ ((D.φ ^ n) z)) = D.ρ ⟨.ofAdd c, a⟩ z := by
  rw [MirabolicPsiModule.ψ_pow_ρ_apply, ψ_pow_φ_pow_apply]

/-- `ψⁿ (u(c) (φⁿ z)) = 0` unless `pⁿ` divides `c`. -/
theorem ψ_pow_ρ_φ_pow_apply_of_not_dvd {n : ℕ} {c : ℤ_[p]} (hc : ¬(p : ℤ_[p]) ^ n ∣ c)
    (z : M) : (D.ψ ^ n) (D.ρ ⟨.ofAdd c, 1⟩ ((D.φ ^ n) z)) = 0 := by
  induction n generalizing c with
  | zero => simp at hc
  | succ n ih =>
    rw [pow_succ D.ψ, pow_succ' D.φ, mul_apply_eq_comp, mul_apply_eq_comp]
    by_cases hpc : (p : ℤ_[p]) ∣ c
    · obtain ⟨c, rfl⟩ := hpc
      rw [D.ψ_ρ_apply, ψ_φ_apply]
      exact ih fun h ↦ hc (by rw [pow_succ']; exact mul_dvd_mul_left _ h)
    · have hu : IsUnit c := not_not.mp (mt PadicInt.not_isUnit_iff_dvd.mp hpc)
      rw [← hu.unit_spec, ψ_ρ_φ_apply_of_isUnit, map_zero]

/-! ### Restriction to residue balls -/

/-- Unipotent elements compose by adding their entries. -/
theorem ρ_ofAdd_ρ_ofAdd_apply (b c : ℤ_[p]) (z : M) :
    D.ρ ⟨.ofAdd b, 1⟩ (D.ρ ⟨.ofAdd c, 1⟩ z) = D.ρ ⟨.ofAdd (b + c), 1⟩ z := by
  rw [← mul_apply_eq_comp, ← map_mul]
  congr 2
  ext <;> simp

/-- The unipotent element `u(0)` is the identity. -/
theorem ρ_ofAdd_zero_apply (z : M) : D.ρ ⟨.ofAdd 0, 1⟩ z = z := by
  rw [show (⟨.ofAdd 0, 1⟩ : AffineGroup ℤ_[p]) = 1 by ext <;> simp, map_one,
    one_apply_eq_self]

/-- **Restriction to the residue ball `a + pⁿℤ_p`**: the operator `u(a) φⁿ ψⁿ u(-a)`. It depends
only on the ball (`TauCeti.MirabolicPhiPsiModule.resBall_eq_resBall`). -/
def resBall (n : ℕ) (a : ℤ_[p]) : M →ₗ[R] M :=
  D.ρ ⟨.ofAdd a, 1⟩ ∘ₗ (D.φ ^ n) ∘ₗ (D.ψ ^ n) ∘ₗ D.ρ ⟨.ofAdd (-a), 1⟩

/-- `Res_{a + pⁿℤ_p} z = u(a) φⁿ ψⁿ u(-a) z`. -/
theorem resBall_apply (n : ℕ) (a : ℤ_[p]) (z : M) :
    D.resBall n a z = D.ρ ⟨.ofAdd a, 1⟩ ((D.φ ^ n) ((D.ψ ^ n) (D.ρ ⟨.ofAdd (-a), 1⟩ z))) :=
  (rfl)

/-- At depth zero the only ball is `ℤ_p`, and its restriction is the identity. -/
@[simp]
theorem resBall_zero (a : ℤ_[p]) : D.resBall 0 a = LinearMap.id := by
  ext z
  simp [resBall_apply]

/-- Restriction to `pℤ_p` is `φ ψ`. -/
theorem resBall_one_zero : D.resBall 1 0 = D.φ ∘ₗ D.ψ := by
  ext z
  simp [resBall_apply]

/-- If `φ`, `ψ` and the translations `u(b)`, `b ∈ ℤ_p`, act continuously, then restriction to a
residue ball is continuous. -/
theorem continuous_resBall [TopologicalSpace M] (hφ : Continuous D.φ) (hψ : Continuous D.ψ)
    (hρ : ∀ b : ℤ_[p], Continuous (D.ρ ⟨.ofAdd b, 1⟩)) (n : ℕ) (a : ℤ_[p]) :
    Continuous (D.resBall n a) := by
  simp only [resBall, LinearMap.coe_comp, FunLike.coe_pow_eq_iterate]
  exact (hρ _).comp ((hφ.iterate n).comp ((hψ.iterate n).comp (hρ _)))

/-- **Independence of the representative**: `Res_{a + pⁿℤ_p}` only depends on `a` modulo
`pⁿ`. -/
theorem resBall_eq_resBall {n : ℕ} {a b : ℤ_[p]}
    (h : PadicInt.toZModPow n a = PadicInt.toZModPow n b) : D.resBall n a = D.resBall n b := by
  obtain ⟨c, hc⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub n).mp h
  obtain rfl : b = a + (p : ℤ_[p]) ^ n * c := by rw [← hc]; ring
  have e : -(a + (p : ℤ_[p]) ^ n * c) = (p : ℤ_[p]) ^ n * -c + -a := by ring
  ext z
  rw [resBall_apply, resBall_apply, e, ← ρ_ofAdd_ρ_ofAdd_apply D ((p : ℤ_[p]) ^ n * -c),
    MirabolicPsiModule.ψ_pow_ρ_apply, ← ρ_ofAdd_ρ_ofAdd_apply D a, ← φ_pow_ρ_apply,
    ρ_ofAdd_ρ_ofAdd_apply D c, add_neg_cancel, ρ_ofAdd_zero_apply]

/-- **`Res_U Res_V = Res_{U ∩ V}` for residue balls, the smaller one applied first**: for
`m ≤ n`, `Res_{a + p^mℤ_p} Res_{b + pⁿℤ_p}` is `Res_{b + pⁿℤ_p}` if `b + pⁿℤ_p ⊆ a + p^mℤ_p`,
and `0` otherwise. -/
theorem resBall_comp_resBall_of_le {m n : ℕ} (hmn : m ≤ n) (a b : ℤ_[p]) :
    D.resBall m a ∘ₗ D.resBall n b =
      if PadicInt.toZModPow m a = PadicInt.toZModPow m b then D.resBall n b else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  split_ifs with h
  · rw [D.resBall_eq_resBall h]
    ext z
    rw [LinearMap.comp_apply, resBall_apply, resBall_apply, ρ_ofAdd_ρ_ofAdd_apply, neg_add_cancel,
      ρ_ofAdd_zero_apply, pow_add D.φ, mul_apply_eq_comp (D.φ ^ m), ψ_pow_φ_pow_apply]
  · ext z
    rw [LinearMap.comp_apply, resBall_apply, resBall_apply, ρ_ofAdd_ρ_ofAdd_apply, pow_add D.φ,
      mul_apply_eq_comp (D.φ ^ m), ψ_pow_ρ_φ_pow_apply_of_not_dvd, map_zero, map_zero,
      LinearMap.zero_apply]
    rwa [neg_add_eq_sub, ← PadicInt.toZModPow_eq_iff_dvd_sub]

/-- Restrictions to residue balls of the same depth are orthogonal idempotents. -/
theorem resBall_comp_resBall (n : ℕ) (a b : ℤ_[p]) :
    D.resBall n a ∘ₗ D.resBall n b =
      if PadicInt.toZModPow n a = PadicInt.toZModPow n b then D.resBall n a else 0 := by
  rw [resBall_comp_resBall_of_le D le_rfl]
  split_ifs with h
  · exact D.resBall_eq_resBall h.symm
  · rfl

/-- Restriction to a residue ball is idempotent. -/
@[simp]
theorem resBall_comp_self (n : ℕ) (a : ℤ_[p]) : D.resBall n a ∘ₗ D.resBall n a = D.resBall n a :=
  by simp [resBall_comp_resBall]

/-- Restricting twice to the same residue ball is the same as restricting once. -/
@[simp]
theorem resBall_resBall_apply (n : ℕ) (a : ℤ_[p]) (z : M) :
    D.resBall n a (D.resBall n a z) = D.resBall n a z :=
  LinearMap.congr_fun (D.resBall_comp_self n a) z

/-- **Subdivision into the next depth**: `Res_{a + p^mℤ_p}` is the sum of the restrictions to the
`p` balls `a + p^m i + p^(m + 1)ℤ_p`, `i < p`. -/
theorem resBall_eq_sum_resBall_succ (m : ℕ) (a : ℤ_[p]) :
    D.resBall m a = ∑ i ∈ Finset.range p, D.resBall (m + 1) (a + (p : ℤ_[p]) ^ m * i) := by
  ext z
  conv_lhs => rw [resBall_apply, ← LinearMap.id_apply (R := R) ((D.ψ ^ m) _),
    ← D.sum_ρ_comp_φ_comp_ψ_comp_ρ]
  rw [LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.comp_apply]
  rw [φ_pow_ρ_apply, ← MirabolicPsiModule.ψ_pow_ρ_apply, ρ_ofAdd_ρ_ofAdd_apply,
    ρ_ofAdd_ρ_ofAdd_apply, ← mul_apply_eq_comp (D.φ ^ m), ← pow_succ, ← mul_apply_eq_comp D.ψ,
    ← pow_succ',
    show (p : ℤ_[p]) ^ m * -(i : ℤ_[p]) + -a = -(a + (p : ℤ_[p]) ^ m * i) by ring,
    resBall_apply]

/-- **Subdivision**: `Res_{a + p^mℤ_p}` is the sum of the restrictions to the `pⁿ` balls
`a + p^m i + p^(m + n)ℤ_p`, `i < pⁿ`. -/
theorem resBall_eq_sum (m n : ℕ) (a : ℤ_[p]) :
    D.resBall m a = ∑ i ∈ Finset.range (p ^ n), D.resBall (m + n) (a + (p : ℤ_[p]) ^ m * i) := by
  induction n generalizing m a with
  | zero => simp
  | succ n ih =>
    rw [D.resBall_eq_sum_resBall_succ, pow_succ', Finset.sum_range_mul_eq_sum_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show m + (n + 1) = m + 1 + n by omega]
    congr 1
    push_cast
    ring

/-- Restrictions to residue balls of the same depth commute. -/
theorem resBall_comp_resBall_comm (n : ℕ) (a b : ℤ_[p]) :
    D.resBall n a ∘ₗ D.resBall n b = D.resBall n b ∘ₗ D.resBall n a := by
  rw [resBall_comp_resBall, resBall_comp_resBall]
  split_ifs with h h' h'
  · exact D.resBall_eq_resBall h
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · rfl

/-- **`Res_U Res_V = Res_{U ∩ V}` for residue balls, the larger one applied first**: for
`m ≤ n`, `Res_{b + pⁿℤ_p} Res_{a + p^mℤ_p}` is `Res_{b + pⁿℤ_p}` if `b + pⁿℤ_p ⊆ a + p^mℤ_p`,
and `0` otherwise. -/
theorem resBall_comp_resBall_of_ge {m n : ℕ} (hmn : m ≤ n) (a b : ℤ_[p]) :
    D.resBall n b ∘ₗ D.resBall m a =
      if PadicInt.toZModPow m a = PadicInt.toZModPow m b then D.resBall n b else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  -- Subdivide `a + p^mℤ_p` into balls of depth `m + k`, which commute with `b + p^(m + k)ℤ_p`.
  rw [← resBall_comp_resBall_of_le D hmn]
  ext z
  simp only [LinearMap.comp_apply, D.resBall_eq_sum m k a, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.congr_fun (D.resBall_comp_resBall_comm _ _ _) z

/-- **The residue balls of depth `n` partition the identity**: `∑_{i < pⁿ} Res_{i + pⁿℤ_p} = id`. -/
theorem sum_resBall (n : ℕ) :
    ∑ i ∈ Finset.range (p ^ n), D.resBall n (i : ℤ_[p]) = LinearMap.id := by
  simpa using (D.resBall_eq_sum 0 n 0).symm

/-- Two linear maps out of a `(P(ℤ_p), φ, ψ)`-module are equal as soon as they agree on the images
of the restrictions to the residue balls of some depth. -/
theorem linearMap_ext_resBall {N : Type*} [AddCommMonoid N] [Module R N] (n : ℕ)
    {f g : M →ₗ[R] N}
    (h : ∀ a z, f (D.resBall n a z) = g (D.resBall n a z)) : f = g := by
  ext z
  rw [← LinearMap.id_apply (R := R) z, ← D.sum_resBall n, LinearMap.sum_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i z

/-- **`g Res_U = Res_{g U} g`** for `g ∈ P(ℤ_p)` and a residue ball `U = c + pⁿℤ_p`, whose
image under `x ↦ g • x` is the ball `g • c + pⁿℤ_p`. -/
theorem ρ_resBall_apply (g : AffineGroup ℤ_[p]) (n : ℕ) (c : ℤ_[p]) (z : M) :
    D.ρ g (D.resBall n c z) = D.resBall n (g • c) (D.ρ g z) := by
  have h₁ (y : M) :
      D.ρ g (D.ρ ⟨.ofAdd c, 1⟩ y) = D.ρ ⟨.ofAdd (g • c), 1⟩ (D.ρ ⟨.ofAdd 0, g.right⟩ y) := by
    have h : g * ⟨.ofAdd c, 1⟩ = ⟨.ofAdd (g • c), 1⟩ * ⟨.ofAdd 0, g.right⟩ := by
      ext <;> simp [smul_def]
    simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun k ↦ D.ρ k y) h
  have h₂ (y : M) :
      D.ρ ⟨.ofAdd 0, g.right⟩ (D.ρ ⟨.ofAdd (-c), 1⟩ y) = D.ρ ⟨.ofAdd (-(g • c)), 1⟩ (D.ρ g y) := by
    have h : (⟨.ofAdd 0, g.right⟩ : AffineGroup ℤ_[p]) * ⟨.ofAdd (-c), 1⟩ =
        ⟨.ofAdd (-(g • c)), 1⟩ * g := by
      ext <;> simp [smul_def]
    simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun k ↦ D.ρ k y) h
  have hφ := D.φ_pow_ρ_apply n 0 g.right
  have hψ := D.ψ_pow_ρ_apply n 0 g.right
  simp only [mul_zero] at hφ hψ
  rw [resBall_apply, resBall_apply, h₁, ← hφ, ← hψ, h₂]

/-- **`Res_{pU} = φ Res_U ψ`** for a residue ball `U = b + pⁿℤ_p`. -/
theorem resBall_succ_mul_apply (n : ℕ) (b : ℤ_[p]) (z : M) :
    D.resBall (n + 1) (p * b) z = D.φ (D.resBall n b (D.ψ z)) := by
  simp only [resBall_apply, pow_succ' D.φ, pow_succ D.ψ, mul_apply_eq_comp]
  rw [φ_ρ_apply, ← D.ψ_ρ_apply, mul_neg]

/-- **`ψ Res_{pU} = Res_U ψ`** for a residue ball `U = b + pⁿℤ_p`. -/
theorem ψ_resBall_succ_mul_apply (n : ℕ) (b : ℤ_[p]) (z : M) :
    D.ψ (D.resBall (n + 1) (p * b) z) = D.resBall n b (D.ψ z) := by
  rw [resBall_succ_mul_apply, ψ_φ_apply]

/-- `ψ` kills the image of the restriction to a residue ball of positive depth around a unit. -/
theorem ψ_resBall_succ_apply_of_isUnit (n : ℕ) {a : ℤ_[p]} (ha : IsUnit a) (z : M) :
    D.ψ (D.resBall (n + 1) a z) = 0 := by
  simp only [resBall_apply, pow_succ' D.φ, mul_apply_eq_comp]
  rw [← ha.unit_spec, ψ_ρ_φ_apply_of_isUnit]

/-- **`φ Res_U = Res_{pU} φ`** for a residue ball `U = a + pⁿℤ_p`. -/
theorem φ_resBall_apply (n : ℕ) (a : ℤ_[p]) (z : M) :
    D.φ (D.resBall n a z) = D.resBall (n + 1) (p * a) (D.φ z) := by
  rw [resBall_succ_mul_apply, ψ_φ_apply]

/-- **`Res_{pℤ_p} + Res_{ℤ_pˣ} = id`**: the partition of the identity into the residue classes
modulo `p`, with the class of `0` written as `Res_{pℤ_p} = φ ψ`. -/
theorem φ_comp_ψ_add_sum_Ico_resBall_one :
    D.φ ∘ₗ D.ψ + ∑ i ∈ Finset.Ico 1 p, D.resBall 1 (i : ℤ_[p]) = LinearMap.id := by
  have h := D.sum_resBall 1
  rwa [pow_one, Finset.sum_range_eq_add_Ico _ (Fact.out : p.Prime).pos, Nat.cast_zero,
    resBall_one_zero] at h

/-- **The image of `Res_{ℤ_pˣ}` is the kernel of `ψ`**: `Res_{ℤ_pˣ}`, the sum of the
restrictions to the nonzero residue classes modulo `p`, is orthogonal to `Res_{pℤ_p} = φ ψ`, and
together with it partitions the identity. -/
theorem range_sum_Ico_resBall_one :
    LinearMap.range (∑ i ∈ Finset.Ico 1 p, D.resBall 1 (i : ℤ_[p])) = LinearMap.ker D.ψ := by
  have hpart (z : M) : D.φ (D.ψ z) + (∑ i ∈ Finset.Ico 1 p, D.resBall 1 (i : ℤ_[p])) z = z :=
    LinearMap.congr_fun D.φ_comp_ψ_add_sum_Ico_resBall_one z
  refine le_antisymm ?_ fun z hz ↦ ⟨z, by simpa [LinearMap.mem_ker.mp hz] using hpart z⟩
  rintro _ ⟨y, rfl⟩
  refine LinearMap.mem_ker.mpr (D.φ_injective ?_)
  rw [map_zero, ← LinearMap.comp_apply D.φ D.ψ, ← resBall_one_zero, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi0 : PadicInt.toZModPow 1 (0 : ℤ_[p]) ≠ PadicInt.toZModPow 1 (i : ℤ_[p]) := by
    obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp hi
    rw [map_zero, map_natCast, ne_comm, Ne, ZMod.natCast_eq_zero_iff, pow_one]
    exact fun h ↦ by have := Nat.eq_zero_of_dvd_of_lt h hip; omega
  rw [← LinearMap.comp_apply, resBall_comp_resBall]
  simp only [hi0, ↓reduceIte, LinearMap.zero_apply]

section AddCommGroup

variable {M : Type*} [AddCommGroup M] [Module R M] (D : MirabolicPhiPsiModule p R M)

/-- **Restriction to `ℤ_pˣ` is `id - φ ψ`**: the sum of the restrictions to the nonzero residue
classes modulo `p` is `id - φ ψ`. -/
theorem sum_Ico_resBall_one :
    ∑ i ∈ Finset.Ico 1 p, D.resBall 1 (i : ℤ_[p]) = LinearMap.id - D.φ ∘ₗ D.ψ := by
  rw [← D.φ_comp_ψ_add_sum_Ico_resBall_one, add_sub_cancel_left]

end AddCommGroup

/-! ### The embedding `ι : M → M ⊠ ℚ_p` and restriction to `ℤ_p` -/

/-- **Colmez's embedding `ι : M → M ⊠ ℚ_p`**, `ι(z) = (φⁿ z)ₙ`. -/
def toBoxtimesQp : M →ₗ[R] D.boxtimesQp :=
  LinearMap.codRestrict D.boxtimesQp (LinearMap.pi fun n : ℕ ↦ D.φ ^ n) fun z ↦
    D.mem_boxtimesQp.mpr fun n ↦ by
      rw [LinearMap.pi_apply, LinearMap.pi_apply, pow_succ' D.φ, mul_apply_eq_comp, ψ_φ_apply]

/-- The `n`-th coordinate of `ι(z)` is `φⁿ z`. -/
@[simp]
theorem coe_toBoxtimesQp_apply (z : M) (n : ℕ) :
    (D.toBoxtimesQp z : ℕ → M) n = (D.φ ^ n) z :=
  (rfl)

/-- `ι` is injective: the zeroth coordinate of `ι(z)` is `z`. -/
theorem toBoxtimesQp_injective : Function.Injective D.toBoxtimesQp := fun y z h ↦ by
  simpa using congrFun (congrArg Subtype.val h) 0

/-- `ι` is `P(ℤ_p)`-equivariant. -/
@[simp]
theorem boxtimesRep_map_toBoxtimesQp (h : AffineGroup ℤ_[p]) (z : M) :
    D.boxtimesRep (map PadicInt.Coe.ringHom h) (D.toBoxtimesQp z) =
      D.toBoxtimesQp (D.ρ h z) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  refine (D.boxtimesRep_map_apply_coe h.left.toAdd h.right (D.toBoxtimesQp z) n).trans ?_
  rw [coe_toBoxtimesQp_apply, coe_toBoxtimesQp_apply, ← φ_pow_ρ_apply]
  -- `⟨.ofAdd h.left.toAdd, h.right⟩` is `h` by structure eta.
  rfl

/-- `ι` intertwines `diag(p, 1)` on `M ⊠ ℚ_p` with `φ` on `M`. -/
@[simp]
theorem boxtimesRep_padicPhi_toBoxtimesQp (z : M) :
    D.boxtimesRep (padicPhi p) (D.toBoxtimesQp z) = D.toBoxtimesQp (D.φ z) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [MirabolicPsiModule.boxtimesRep_padicPhi_apply_coe, coe_toBoxtimesQp_apply,
    coe_toBoxtimesQp_apply, pow_succ, mul_apply_eq_comp]

/-- The submodule `M ⊠ ℤ_p` of `M ⊠ ℚ_p`: the image of `ι`. -/
def boxtimesZp : Submodule R D.boxtimesQp :=
  LinearMap.range D.toBoxtimesQp

/-- **The image of `ι` is `M ⊠ ℤ_p`.** -/
theorem range_toBoxtimesQp : LinearMap.range D.toBoxtimesQp = D.boxtimesZp :=
  (rfl)

/-- An element of `M ⊠ ℚ_p` lies in `M ⊠ ℤ_p` exactly when its coordinates are `xₙ = φⁿ x₀`. -/
theorem mem_boxtimesZp_iff {x : D.boxtimesQp} :
    x ∈ D.boxtimesZp ↔ ∀ n, (x : ℕ → M) n = (D.φ ^ n) ((x : ℕ → M) 0) := by
  refine ⟨?_, fun h ↦ ⟨(x : ℕ → M) 0, Subtype.ext (funext fun n ↦ by
    simpa only [coe_toBoxtimesQp_apply] using (h n).symm)⟩⟩
  rintro ⟨z, rfl⟩ n
  simp

/-- **Restriction to `ℤ_p` on `M ⊠ ℚ_p`**: `Res_{ℤ_p}(x) = ι(x₀)`. -/
def resZp : D.boxtimesQp →ₗ[R] D.boxtimesQp :=
  D.toBoxtimesQp ∘ₗ LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ M) 0 ∘ₗ D.boxtimesQp.subtype

/-- `Res_{ℤ_p}(x) = ι(x₀)`. -/
theorem resZp_apply (x : D.boxtimesQp) : D.resZp x = D.toBoxtimesQp ((x : ℕ → M) 0) :=
  (rfl)

/-- `Res_{ℤ_p}` fixes `ι(z)`. -/
@[simp]
theorem resZp_toBoxtimesQp (z : M) : D.resZp (D.toBoxtimesQp z) = D.toBoxtimesQp z := by
  simp [resZp_apply]

/-- **`Res_{ℤ_p}` is a projection of `M ⊠ ℚ_p` onto `M ⊠ ℤ_p`.** -/
theorem isProj_resZp : LinearMap.IsProj D.boxtimesZp D.resZp where
  map_mem x := by
    rw [resZp_apply, ← range_toBoxtimesQp]
    exact LinearMap.mem_range_self _ _
  map_id x hx := by
    rw [← range_toBoxtimesQp] at hx
    obtain ⟨z, rfl⟩ := hx
    exact D.resZp_toBoxtimesQp z

/-- `Res_{ℤ_p}` is idempotent. -/
@[simp]
theorem resZp_comp_resZp : D.resZp ∘ₗ D.resZp = D.resZp :=
  D.isProj_resZp.isIdempotentElem.eq

/-- Applying `Res_{ℤ_p}` twice is the same as applying it once. -/
@[simp]
theorem resZp_resZp_apply (x : D.boxtimesQp) : D.resZp (D.resZp x) = D.resZp x :=
  LinearMap.congr_fun D.resZp_comp_resZp x

/-- `Res_{ℤ_p}` commutes with `P(ℤ_p)`. -/
theorem resZp_boxtimesRep_map (h : AffineGroup ℤ_[p]) (x : D.boxtimesQp) :
    D.resZp (D.boxtimesRep (map PadicInt.Coe.ringHom h) x) =
      D.boxtimesRep (map PadicInt.Coe.ringHom h) (D.resZp x) := by
  rw [resZp_apply, resZp_apply, MirabolicPsiModule.boxtimesRep_map_apply_coe_zero,
    boxtimesRep_map_toBoxtimesQp]

/-- **Restriction to `ℤ_p` after `diag(p^k, 1)`**: the zeroth coordinate of
`diag(p^k, 1) x` is `x_k`, so `Res_{ℤ_p}(diag(p^k, 1) x) = ι(x_k)`. -/
@[simp]
theorem resZp_boxtimesRep_padicPhi_pow_apply (k : ℕ) (x : D.boxtimesQp) :
    D.resZp ((D.boxtimesRep (padicPhi p) ^ k) x) = D.toBoxtimesQp ((x : ℕ → M) k) := by
  rw [resZp_apply, MirabolicPsiModule.boxtimesRep_padicPhi_pow_apply_coe, zero_add]

end MirabolicPhiPsiModule

end TauCeti
