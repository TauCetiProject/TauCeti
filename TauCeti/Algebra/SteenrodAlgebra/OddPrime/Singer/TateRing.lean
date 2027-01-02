/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedRing.Bockstein
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.LaurentExterior
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.SteenrodAlgebra.CartanFormula
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedRing.LaurentExterior
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.ModTwo

/-!
# Steenrod operations on the Tate cohomology of a group of odd prime order

Let `p` be an odd prime and `G` a group of order `p` with generator `g`. Let `x ∈ H¹(G, 𝔽_p)` be the
class of the homomorphism `g ↦ 1` and `y ∈ H²(G, 𝔽_p)` its Bockstein. The Tate cohomology ring
`Ĥ*(G, 𝔽_p) = Λ(x) ⊗ 𝔽_p[y, y⁻¹]` is the localization of the cohomology ring
`H*(BG, 𝔽_p) = Λ(x) ⊗ 𝔽_p[y]`; the comparison with `BG` serves as motivation and is not proved here.
This file identifies the Tate cohomology ring with the desuspension of the Singer construction
`R₊(𝔽_p)`: the elements `y^k ⊗ 1` and `x y^k ⊗ 1` of `R₊(𝔽_p)`, which have degrees `2 k + 1` and
`2 k + 2`, correspond to the classes `y^k` and `x y^k`.

Through this isomorphism the mod `p` Steenrod algebra acts on `Ĥ*(G, 𝔽_p)`, by
`P^s y^k = (k choose s) y^(k + (p - 1) s)` and `P^s (x y^k) = (k choose s) x y^(k + (p - 1) s)` for
all integers `k`. The element `β` acts by the Bockstein of Tate cohomology, and the isomorphism
commutes with `β` up to the sign `-1` of the suspension. This is the usual action: the Cartan
formula holds, `P^s z = z^p` for classes `z` of degree `2 s ≥ 0`, and `P^s z = 0` for classes `z` of
degree `r` with `0 ≤ r < 2 s`. The Cartan formula and the values on the classes of degrees one and
two determine the action of the `P^s`. In particular it does not depend on the generator `g`.

The generator of degree two is the periodicity class `TauCeti.TateCohomology.zmodPeriodicityClass`,
denoted by `u` there, and the class of degree one is `TauCeti.TateCohomology.zmodCharacterClass`,
denoted by `b`.

## Main definitions

* `TauCeti.SingerModule.OddPrime.tateRingEquiv`: the additive isomorphism `R₊(𝔽_p) ≃ Ĥ*(G, 𝔽_p)`
  given by a generator of `G`.
* `TauCeti.TateCohomology.instModuleOddPrimeSteenrodAlgebra`: the action of the mod `p` Steenrod
  algebra on `Ĥ*(G, 𝔽_p)`.

## Main results

* `TauCeti.SingerModule.OddPrime.reducedPower_smul_tateRingEquiv`,
  `TauCeti.SingerModule.OddPrime.bockstein_smul_tateRingEquiv`: for every generator, the isomorphism
  `R₊(𝔽_p) ≃ Ĥ*(G, 𝔽_p)` commutes with the `P^s`, and with `β` up to the sign of the suspension.
* `TauCeti.TateCohomology.reducedPower_smul_of`: the reduced powers in coordinates.
* `TauCeti.TateCohomology.bockstein_smul`: `β` acts by the Bockstein of Tate cohomology.
* `TauCeti.TateCohomology.reducedPower_smul_mul`,
  `TauCeti.TateCohomology.bockstein_smul_of_mul`: the Cartan formulas.
* `TauCeti.TateCohomology.reducedPower_smul_of_eq_pow`,
  `TauCeti.TateCohomology.reducedPower_smul_of_eq_zero_of_lt`: the action is unstable in nonnegative
  degrees.
* `TauCeti.TateCohomology.eq_reducedPower_smul_of_cartan`: the Cartan formula and the values in
  degrees one and two determine the reduced powers.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50
  (1962), Chapter VI.
-/

public section

noncomputable section

namespace TauCeti

open Finset OddPrimeSteenrodAlgebra TauCeti.TateCohomology

section Generator

variable {p : ℕ} {G : Type} [CommGroup G] [Fintype G] {g : G}

namespace SingerModule.OddPrime

/-- The additive isomorphism of `R₊(𝔽_p)` with the Tate cohomology ring `Ĥ*(G, 𝔽_p)` of a finite
cyclic group `G` with generator `g`. It sends `t_r ⊗ a` to the class of degree `r` with
coordinate `a`. Hence it lowers degrees by one. Here `t_(2 k) = y^k` corresponds to the power `u^k`
of the periodicity class, and `t_(2 k + 1) = x y^k` to `b u^k` for the class `b` of `g ↦ 1`. -/
def tateRingEquiv (hg : ∀ x, x ∈ Subgroup.zpowers g) (hn : p ∣ Nat.card G) :
    SingerModule (ZMod p) ≃+ TateRing ℤ G (ZMod p) :=
  directSumEquiv fun r ↦ (zmodCoeff hg hn r).toAddEquiv

section

variable (hg : ∀ x, x ∈ Subgroup.zpowers g) (hn : p ∣ Nat.card G)

@[simp]
theorem tateRingEquiv_single (r : ℤ) (a : ZMod p) :
    tateRingEquiv hg hn (single r a) = TateRing.of r ((zmodCoeff hg hn r).symm a) :=
  directSumEquiv_single _ r a

@[simp]
theorem tateRingEquiv_symm_of (r : ℤ) (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) r) :
    (tateRingEquiv hg hn).symm (TateRing.of r x) = single r (zmodCoeff hg hn r x) := by
  simp [AddEquiv.symm_apply_eq]

/-- Products of monomials in the Tate cohomology ring, one of them of even degree. -/
private theorem tateRingEquiv_single_mul {q r : ℤ} (h : Even q ∨ Even r) (a b : ZMod p) :
    tateRingEquiv hg hn (single q a) * tateRingEquiv hg hn (single r b) =
      tateRingEquiv hg hn (single (q + r) (a * b)) := by
  simp [cupMul_zmodCoeff_symm hg hn h]

/-- Products of monomials of odd degree vanish. -/
private theorem tateRingEquiv_single_mul_of_odd (hodd : Odd p) {q r : ℤ} (hq : Odd q) (hr : Odd r)
    (a b : ZMod p) :
    tateRingEquiv hg hn (single q a) * tateRingEquiv hg hn (single r b) = 0 := by
  have : IsCyclic G := ⟨g, hg⟩
  rw [tateRingEquiv_single, tateRingEquiv_single, TateRing.of_mul_of,
    cupMul_eq_zero_of_odd hn hodd hq hr, map_zero]

end

variable [Fact p.Prime]

/-- The Bockstein of Tate cohomology is the operator `β` on `R₊(𝔽_p)`, up to the sign of the
suspension. -/
private theorem bockstein_tateRingEquiv (hg : ∀ x, x ∈ Subgroup.zpowers g) (hG : Nat.card G = p)
    (v : SingerModule (ZMod p)) :
    TateRing.bockstein G p (tateRingEquiv hg hG.symm.dvd v) =
      -tateRingEquiv hg hG.symm.dvd ((bockstein : OddPrimeSteenrodAlgebra p) • v) := by
  induction v using SingerModule.induction with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, smul_add, map_add, neg_add]
  | single d a =>
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    rw [tateRingEquiv_single, TateRing.bockstein_of, zmodCoeff_symm_intCast, map_zsmul]
    obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' d
    · rw [bockstein_zmodMonomial_of_even hg _ (even_two_mul r), bockstein_smul_single_two_mul]
      simp
    · rw [bockstein_zmodMonomial_of_odd hg hG (odd_two_mul_add_one r),
        bockstein_smul_single_two_mul_add_one, map_neg, neg_neg, tateRingEquiv_single,
        zmodCoeff_symm_intCast, show 2 * (r + 1) = 2 * r + 1 + 1 by ring]

/-! ### The reduced powers given by a generator -/

section PowerHom

variable (hg : ∀ x, x ∈ Subgroup.zpowers g) (hn : p ∣ Nat.card G)

/-- The operator `P^s` of `R₊(𝔽_p)`, on the Tate cohomology ring. -/
private def powerHom (s : ℕ) : TateRing ℤ G (ZMod p) →+ TateRing ℤ G (ZMod p) :=
  ((tateRingEquiv hg hn).toAddMonoidHom.comp
    (DistribSMul.toAddMonoidHom _ (reducedPower s : OddPrimeSteenrodAlgebra p))).comp
      (tateRingEquiv hg hn).symm.toAddMonoidHom

private theorem powerHom_tateRingEquiv (s : ℕ) (v : SingerModule (ZMod p)) :
    powerHom hg hn s (tateRingEquiv hg hn v) =
      tateRingEquiv hg hn ((reducedPower s : OddPrimeSteenrodAlgebra p) • v) := by
  simp [powerHom]

private theorem powerHom_tateRingEquiv_single (s : ℕ) (d : ℤ) (a : ZMod p) :
    powerHom hg hn s (tateRingEquiv hg hn (single d a)) =
      Ring.choose (d / 2) s • tateRingEquiv hg hn (single (d + 2 * (p - 1) * s) a) := by
  rw [powerHom_tateRingEquiv, reducedPower_smul_single_zmod, map_zsmul]

/-- The Cartan formula for two monomials, one of them of even degree. -/
private theorem powerHom_single_mul_single {q r : ℤ} (h : Even q ∨ Even r) (s : ℕ)
    (a b : ZMod p) :
    powerHom hg hn s (tateRingEquiv hg hn (single q a) * tateRingEquiv hg hn (single r b)) =
      ∑ ij ∈ antidiagonal s, powerHom hg hn ij.1 (tateRingEquiv hg hn (single q a)) *
        powerHom hg hn ij.2 (tateRingEquiv hg hn (single r b)) := by
  have hqr : (q + r) / 2 = q / 2 + r / 2 := by
    rcases h with h | h <;> obtain ⟨k, rfl⟩ := h <;> lia
  rw [tateRingEquiv_single_mul hg hn h, powerHom_tateRingEquiv_single, hqr,
    Ring.add_choose_eq s (Commute.all _ _), sum_smul]
  refine sum_congr rfl fun ij hij ↦ ?_
  have h' : Even (q + 2 * (p - 1) * ij.1) ∨ Even (r + 2 * (p - 1) * ij.2) := by
    simpa [Int.even_add, mul_assoc] using h
  rw [powerHom_tateRingEquiv_single, powerHom_tateRingEquiv_single, smul_mul_smul_comm,
    tateRingEquiv_single_mul hg hn h', ← mem_antidiagonal.1 hij,
    show q + r + 2 * ((p : ℤ) - 1) * (ij.1 + ij.2 : ℕ) =
      q + 2 * (p - 1) * ij.1 + (r + 2 * (p - 1) * ij.2) by push_cast; ring]

/-- The Cartan formula. -/
private theorem powerHom_mul (hodd : Odd p) (s : ℕ) (x y : TateRing ℤ G (ZMod p)) :
    powerHom hg hn s (x * y) =
      ∑ ij ∈ antidiagonal s, powerHom hg hn ij.1 x * powerHom hg hn ij.2 y := by
  obtain ⟨v, rfl⟩ := (tateRingEquiv hg hn).surjective x
  obtain ⟨w, rfl⟩ := (tateRingEquiv hg hn).surjective y
  induction v using SingerModule.induction with
  | zero => simp
  | add v v' hv hv' => simp only [map_add, add_mul, sum_add_distrib, hv, hv']
  | single q a =>
    induction w using SingerModule.induction with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, mul_add, sum_add_distrib, hw, hw']
    | single r b =>
      by_cases h : Even q ∨ Even r
      · exact powerHom_single_mul_single hg hn h s a b
      · -- The reduced powers preserve the parity of the degree, so all products vanish.
        rw [not_or, Int.not_even_iff_odd, Int.not_even_iff_odd] at h
        rw [tateRingEquiv_single_mul_of_odd hg hn hodd h.1 h.2, map_zero, eq_comm]
        refine sum_eq_zero fun ij _ ↦ ?_
        have ho {d : ℤ} (hd : Odd d) (i : ℕ) : Odd (d + 2 * (p - 1) * i) :=
          hd.add_even (by simp [mul_assoc])
        rw [powerHom_tateRingEquiv_single, powerHom_tateRingEquiv_single, smul_mul_smul_comm,
          tateRingEquiv_single_mul_of_odd hg hn hodd (ho h.1 _) (ho h.2 _), smul_zero]

/-- Powers of a class of even degree. -/
private theorem tateRingEquiv_single_pow (k : ℤ) (a : ZMod p) (m : ℕ) :
    tateRingEquiv hg hn (single (2 * k) a) ^ m =
      tateRingEquiv hg hn (single (2 * k * m) (a ^ m)) := by
  induction m with
  | zero => simp [← zmodCoeff_trivialOne hg hn, -zmodCoeff_trivialOne]
  | succ m ih =>
    rw [pow_succ, ih, tateRingEquiv_single_mul hg hn (.inr (even_two_mul k)), ← pow_succ,
      Nat.cast_succ, mul_add_one]

/-- On classes of degree `2 s` the operator `P^s` is the `p`-th power. -/
private theorem powerHom_of_eq_pow {s : ℕ} {r : ℤ} (h : r = 2 * s)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) r) :
    powerHom hg hn s (TateRing.of r x) = TateRing.of r x ^ p := by
  subst h
  obtain ⟨a, rfl⟩ := (zmodCoeff hg hn _).symm.surjective x
  rw [← tateRingEquiv_single, powerHom_tateRingEquiv_single, tateRingEquiv_single_pow,
    ZMod.pow_card, Int.mul_ediv_cancel_left _ two_ne_zero, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one, one_smul, show 2 * (s : ℤ) + 2 * (p - 1) * s = 2 * s * p by ring]

/-- On classes of degree `r` with `0 ≤ r < 2 s` the operator `P^s` vanishes. -/
private theorem powerHom_of_eq_zero_of_lt {s : ℕ} {r : ℤ} (h₀ : 0 ≤ r) (h : r < 2 * s)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) r) :
    powerHom hg hn s (TateRing.of r x) = 0 := by
  obtain ⟨a, rfl⟩ := (zmodCoeff hg hn _).symm.surjective x
  lift r to ℕ using h₀
  rw [← tateRingEquiv_single, powerHom_tateRingEquiv_single,
    show (r : ℤ) / 2 = (r / 2 : ℕ) by simp, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by lia), Nat.cast_zero, zero_smul]

private theorem powerHom_zero (x : TateRing ℤ G (ZMod p)) : powerHom hg hn 0 x = x := by
  simp [powerHom]

/-- The values of the operators `P^i` on classes of degree one. -/
private theorem powerHom_of_one (i : ℕ) (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) 1) :
    powerHom hg hn i (TateRing.of 1 x) = if i = 0 then TateRing.of 1 x else 0 := by
  split_ifs with h
  · rw [h, powerHom_zero]
  · exact powerHom_of_eq_zero_of_lt hg hn zero_le_one (by lia) x

/-- The values of the operators `P^i` on classes of degree two. -/
private theorem powerHom_of_two (i : ℕ) (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) 2) :
    powerHom hg hn i (TateRing.of 2 x) =
      if i = 0 then TateRing.of 2 x else if i = 1 then TateRing.of 2 x ^ p else 0 := by
  split_ifs with h h'
  · rw [h, powerHom_zero]
  · exact powerHom_of_eq_pow hg hn (by simp [h']) x
  · exact powerHom_of_eq_zero_of_lt hg hn zero_le_two (by lia) x

end PowerHom

end SingerModule.OddPrime

open SingerModule SingerModule.OddPrime

namespace TateCohomology

/-! ### Families of operators which satisfy the Cartan formula -/

section Monomial

variable (hg : ∀ x, x ∈ Subgroup.zpowers g) (hn : p ∣ Nat.card G)

/-- The monomial of degree `r`, as an element of the Tate cohomology ring. -/
private def monomial (r : ℤ) : TateRing ℤ G (ZMod p) := TateRing.of r (zmodMonomial hg hn r)

private theorem monomial_mul {q r : ℤ} (h : Even q ∨ Even r) :
    monomial hg hn q * monomial hg hn r = monomial hg hn (q + r) :=
  TateRing.of_zmodMonomial_mul_of_zmodMonomial hg hn h rfl

private theorem monomial_zero : monomial hg hn 0 = 1 := by simp [monomial]

/-- The classes of degrees one and two and the inverse of the latter generate the Tate cohomology
ring. -/
private theorem closure_monomial_eq_top :
    Subring.closure {monomial hg hn (-2), monomial hg hn 2, monomial hg hn 1} = ⊤ := by
  set S := Subring.closure {monomial hg hn (-2), monomial hg hn 2, monomial hg hn 1}
  have h₁ : monomial hg hn 1 ∈ S := Subring.subset_closure (by simp)
  have h₂ : monomial hg hn 2 ∈ S := Subring.subset_closure (by simp)
  have h₃ : monomial hg hn (-2) ∈ S := Subring.subset_closure (by simp)
  have h (k : ℤ) : monomial hg hn (2 * k) ∈ S := by
    induction k using Int.induction_on with
    | zero =>
      rw [mul_zero, monomial_zero]
      exact one_mem _
    | succ k ih =>
      rw [mul_add_one, ← monomial_mul hg hn (.inr even_two)]
      exact mul_mem ih h₂
    | pred k ih =>
      rw [mul_sub_one, sub_eq_add_neg, ← monomial_mul hg hn (.inl (even_two_mul _))]
      exact mul_mem ih h₃
  refine (Subring.eq_top_iff' _).2 fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | of r x =>
    obtain ⟨m, rfl⟩ := exists_zsmul_zmodMonomial_eq hg hn x
    rw [map_zsmul]
    refine zsmul_mem ?_ m
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' r
    · exact h k
    · have := mul_mem (h k) h₁
      rwa [monomial_mul hg hn (.inl (even_two_mul k))] at this

end Monomial

/-- Two families of additive operators on the Tate cohomology ring of a finite cyclic group which
satisfy the Cartan formula agree if they agree on the classes of degrees one and two. -/
private theorem eq_of_cartan (hg : ∀ x, x ∈ Subgroup.zpowers g) (hn : p ∣ Nat.card G)
    {T T' : ℕ → TateRing ℤ G (ZMod p) →+ TateRing ℤ G (ZMod p)}
    (hT : ∀ s x y, T s (x * y) = ∑ ij ∈ antidiagonal s, T ij.1 x * T ij.2 y)
    (hT' : ∀ s x y, T' s (x * y) = ∑ ij ∈ antidiagonal s, T' ij.1 x * T' ij.2 y)
    (h₁ : ∀ i x, T i (TateRing.of 1 x) = T' i (TateRing.of 1 x))
    (h₂ : ∀ i x, T i (TateRing.of 2 x) = T' i (TateRing.of 2 x)) (s : ℕ)
    (x : TateRing ℤ G (ZMod p)) : T s x = T' s x := by
  let u : (TateRing ℤ G (ZMod p))ˣ :=
    ⟨monomial hg hn 2, monomial hg hn (-2),
      by rw [monomial_mul hg hn (.inl even_two), add_neg_cancel, monomial_zero],
      by rw [monomial_mul hg hn (.inr even_two), neg_add_cancel, monomial_zero]⟩
  refine DFunLike.congr_fun (eq_of_cartan_of_closure_eq_top hT hT' (u := u)
    (Set.mem_insert _ _) (closure_monomial_eq_top hg hn) ?_ s) x
  rintro _ (rfl | rfl) s
  exacts [h₂ s _, h₁ s _]

variable [Fact p.Prime]

/-- The operators `P^s` on the Tate cohomology ring do not depend on the generator. -/
private theorem powerHom_eq {g' : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hg' : ∀ x, x ∈ Subgroup.zpowers g') (hG : Nat.card G = p) (s : ℕ)
    (x : TateRing ℤ G (ZMod p)) :
    powerHom hg hG.symm.dvd s x = powerHom hg' hG.symm.dvd s x := by
  obtain rfl | hodd := (Fact.out : p.Prime).eq_two_or_odd'
  · -- A group of order two has only one generator.
    have h {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) : g ≠ 1 := by
      have := orderOf_eq_card_of_forall_mem_zpowers hg
      rintro rfl
      rw [orderOf_one, hG] at this
      lia
    obtain rfl := ((Nat.card_eq_two_iff' (1 : G)).1 hG).unique (h hg) (h hg')
    rfl
  · exact eq_of_cartan hg hG.symm.dvd (powerHom_mul hg _ hodd) (powerHom_mul hg' _ hodd)
      (fun i x ↦ by rw [powerHom_of_one, powerHom_of_one])
      (fun i x ↦ by rw [powerHom_of_two, powerHom_of_two]) s x

/-! ### The action of the Steenrod algebra -/

/-- The action of the mod `p` Steenrod algebra on the Tate cohomology ring `Ĥ*(G, 𝔽_p)` of a group
of prime order `p`. The element `β` acts by the Bockstein of Tate cohomology, see
`TauCeti.TateCohomology.bockstein_smul`. The action of the reduced powers is given by
`TauCeti.TateCohomology.reducedPower_smul_of`, and for odd `p` it is characterized by
`TauCeti.TateCohomology.eq_reducedPower_smul_of_cartan`. -/
@[no_expose] instance instModuleOddPrimeSteenrodAlgebra {G : Type} [Group G] [Fintype G]
    [hG : Fact (Nat.card G = p)] : Module (OddPrimeSteenrodAlgebra p) (TateRing ℤ G (ZMod p)) :=
  have := isCyclic_of_prime_card hG.out
  let := IsCyclic.commGroup (α := G)
  have hg := (IsCyclic.exists_generator (α := G)).choose_spec
  moduleOfOperations (TateRing.nsmul_eq_zero (ZMod.natCast_self p)) (TateRing.bockstein G p)
    (powerHom hg hG.out.symm.dvd)
    (fun x ↦ by
      obtain ⟨v, rfl⟩ := (tateRingEquiv hg hG.out.symm.dvd).surjective x
      simp [bockstein_tateRingEquiv hg hG.out])
    (powerHom_zero hg _)
    (fun x ↦ by
      obtain ⟨v, rfl⟩ := (tateRingEquiv hg hG.out.symm.dvd).surjective x
      simpa [powerHom_tateRingEquiv] using (isAdemFamily_reducedPower_smul v).map
        (tateRingEquiv hg hG.out.symm.dvd).toAddMonoidHom)
    fun x ↦ by
      obtain ⟨v, rfl⟩ := (tateRingEquiv hg hG.out.symm.dvd).surjective x
      simpa [powerHom_tateRingEquiv, bockstein_tateRingEquiv hg hG.out, neg_add_eq_sub] using
        (isAdemFamily_reducedPower_smul_bockstein_smul_sub v).map
          (-(tateRingEquiv hg hG.out.symm.dvd).toAddMonoidHom)

/-- **The element `β` of the Steenrod algebra acts on `Ĥ*(G, 𝔽_p)` by the Bockstein** of
`0 → ℤ/p → ℤ/p² → ℤ/p → 0`. -/
@[simp]
theorem bockstein_smul {G : Type} [Group G] [Fintype G] [Fact (Nat.card G = p)]
    (x : TateRing ℤ G (ZMod p)) :
    (OddPrimeSteenrodAlgebra.bockstein : OddPrimeSteenrodAlgebra p) • x =
      TateRing.bockstein G p x :=
  moduleOfOperations_bockstein_smul _ _ _ _ _ _ _ x

private theorem reducedPower_smul_eq [hG : Fact (Nat.card G = p)]
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (s : ℕ) (x : TateRing ℤ G (ZMod p)) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • x = powerHom hg hG.out.symm.dvd s x :=
  (moduleOfOperations_reducedPower_smul _ _ _ _ _ _ _ s x).trans (powerHom_eq _ hg hG.out s x)

end TateCohomology

variable [Fact p.Prime] [hG : Fact (Nat.card G = p)]

namespace SingerModule.OddPrime

variable (hg : ∀ x, x ∈ Subgroup.zpowers g)

/-- **The Singer construction `R₊(𝔽_p)` is the suspension of `Ĥ*(G, 𝔽_p)`**: for every generator of
`G`, the isomorphism `R₊(𝔽_p) ≃ Ĥ*(G, 𝔽_p)` commutes with the reduced powers. For `β` see
`TauCeti.SingerModule.OddPrime.bockstein_smul_tateRingEquiv`. -/
theorem reducedPower_smul_tateRingEquiv (s : ℕ) (v : SingerModule (ZMod p)) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • tateRingEquiv hg hG.out.symm.dvd v =
      tateRingEquiv hg hG.out.symm.dvd ((reducedPower s : OddPrimeSteenrodAlgebra p) • v) := by
  rw [reducedPower_smul_eq hg, powerHom_tateRingEquiv]

/-- The isomorphism `R₊(𝔽_p) ≃ Ĥ*(G, 𝔽_p)` commutes with `β` up to the sign `-1`, since `R₊(𝔽_p)`
is the suspension of `Ĥ*(G, 𝔽_p)` and `β` has odd degree. -/
theorem bockstein_smul_tateRingEquiv (v : SingerModule (ZMod p)) :
    (OddPrimeSteenrodAlgebra.bockstein : OddPrimeSteenrodAlgebra p) •
        tateRingEquiv hg hG.out.symm.dvd v =
      -tateRingEquiv hg hG.out.symm.dvd
        ((OddPrimeSteenrodAlgebra.bockstein : OddPrimeSteenrodAlgebra p) • v) := by
  rw [bockstein_smul, bockstein_tateRingEquiv hg hG.out]

end SingerModule.OddPrime

namespace TateCohomology

/-- **The reduced powers on `Ĥ*(G, 𝔽_p) = Λ(x) ⊗ 𝔽_p[y, y⁻¹]`** are given by
`P^s y^k = (k choose s) y^(k + (p - 1) s)` and `P^s (x y^k) = (k choose s) x y^(k + (p - 1) s)`, in
degrees `r = 2 k` and `r = 2 k + 1`, where `k` is any integer. -/
theorem reducedPower_smul_of (hg : ∀ x, x ∈ Subgroup.zpowers g) (s : ℕ) {r : ℤ}
    (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) r) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • TateRing.of r x = Ring.choose (r / 2) s •
      TateRing.of (r + 2 * (p - 1) * s) ((zmodCoeff hg hG.out.symm.dvd (r + 2 * (p - 1) * s)).symm
        (zmodCoeff hg hG.out.symm.dvd r x)) := by
  have h := powerHom_tateRingEquiv_single hg hG.out.symm.dvd s r (zmodCoeff hg hG.out.symm.dvd r x)
  rwa [tateRingEquiv_single, tateRingEquiv_single, LinearEquiv.symm_apply_apply,
    ← reducedPower_smul_eq hg] at h

end TateCohomology

end Generator

open SingerModule.OddPrime

namespace TateCohomology

/-- For a group of order two there is no family of operators as in `eq_reducedPower_smul_of_cartan`:
the class `u` of degree two is the square of the class of degree one, on which the operator with
index one vanishes, but it is sent to `u² ≠ 0`. -/
private theorem false_of_cartan_of_card_eq_two {G : Type} [Group G] [Fintype G]
    (hG : Nat.card G = 2) (T : ℕ → TateRing ℤ G (ZMod 2) →+ TateRing ℤ G (ZMod 2))
    (hT : ∀ s x y, T s (x * y) = ∑ ij ∈ antidiagonal s, T ij.1 x * T ij.2 y)
    (h₁ : ∀ x, T 1 (TateRing.of 1 x) = 0)
    (h₂ : ∀ y, T 1 (TateRing.of 2 y) = TateRing.of 2 y ^ 2) : False := by
  have h := hT 1 (TateRing.of 1 ((modTwoCoeff hG 1).symm 1))
    (TateRing.of 1 ((modTwoCoeff hG 1).symm 1))
  rw [← TateRing.of_cupMul one_add_one_eq_two, h₂, pow_two,
    ← TateRing.of_cupMul (two_add_two_eq_four (R := ℤ)), sum_eq_zero fun ij hij ↦ ?_] at h
  · simpa [modTwoCoeff_cupMul] using
      congrArg (modTwoCoeff hG 4) (DirectSum.of_injective (4 : ℤ) (h.trans (map_zero _).symm))
  · obtain hij | hij : ij = (0, 1) ∨ ij = (1, 0) := by simpa [Nat.antidiagonal_succ] using hij
    all_goals simp [hij, h₁]

variable {p : ℕ} {G : Type} [Group G] [Fintype G] [Fact p.Prime] [hG : Fact (Nat.card G = p)]

/-- **The Cartan formula** for the reduced powers on `Ĥ*(G, 𝔽_p)`, for odd `p`. -/
theorem reducedPower_smul_mul (hodd : Odd p) (s : ℕ) (x y : TateRing ℤ G (ZMod p)) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • (x * y) = ∑ ij ∈ antidiagonal s,
      ((reducedPower ij.1 : OddPrimeSteenrodAlgebra p) • x) *
        ((reducedPower ij.2 : OddPrimeSteenrodAlgebra p) • y) := by
  have := isCyclic_of_prime_card hG.out
  let := IsCyclic.commGroup (α := G)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  simp only [reducedPower_smul_eq hg, powerHom_mul hg _ hodd s x y]

/-- The Cartan formula for the action of `β` on `Ĥ*(G, 𝔽_p)`:
`β(x y) = β(x) y + (-1)^q x β(y)` for `x` of degree `q`. -/
theorem bockstein_smul_of_mul {q : ℤ}
    (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) q) (y : TateRing ℤ G (ZMod p)) :
    (OddPrimeSteenrodAlgebra.bockstein : OddPrimeSteenrodAlgebra p) • (TateRing.of q x * y) =
      ((OddPrimeSteenrodAlgebra.bockstein : OddPrimeSteenrodAlgebra p) • TateRing.of q x) * y +
        q.negOnePow • (TateRing.of q x *
          ((OddPrimeSteenrodAlgebra.bockstein : OddPrimeSteenrodAlgebra p) • y)) := by
  have := isCyclic_of_prime_card hG.out
  simp only [bockstein_smul, TateRing.bockstein_of_mul hG.out.symm.dvd]

/-- On classes of degree `2 s ≥ 0` of `Ĥ*(G, 𝔽_p)` the reduced power `P^s` is the `p`-th power. -/
theorem reducedPower_smul_of_eq_pow {s : ℕ} {r : ℤ} (h : r = 2 * s)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) r) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • TateRing.of r x = TateRing.of r x ^ p := by
  have := isCyclic_of_prime_card hG.out
  let := IsCyclic.commGroup (α := G)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rw [reducedPower_smul_eq hg, powerHom_of_eq_pow hg _ h]

/-- The reduced power `P^s` vanishes on classes of degree `r` of `Ĥ*(G, 𝔽_p)` if `0 ≤ r < 2 s`. -/
theorem reducedPower_smul_of_eq_zero_of_lt {s : ℕ} {r : ℤ} (h₀ : 0 ≤ r) (h : r < 2 * s)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod p)) r) :
    (reducedPower s : OddPrimeSteenrodAlgebra p) • TateRing.of r x = 0 := by
  have := isCyclic_of_prime_card hG.out
  let := IsCyclic.commGroup (α := G)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rw [reducedPower_smul_eq hg, powerHom_of_eq_zero_of_lt hg _ h₀ h]

/-- **The Cartan formula and the values on the classes of degrees one and two determine the reduced
powers on `Ĥ*(G, 𝔽_p)`**. Let `T i` be additive operators which satisfy the Cartan
formula, such that `T 0 x = x` and `T i x = 0` for `i > 0` on classes `x` of degree one, and
`T 0 y = y`, `T 1 y = y^p` and `T i y = 0` for `i > 1` on classes `y` of degree two. Then `T i` is
`P^i`. For `p = 2` there are no such operators. -/
theorem eq_reducedPower_smul_of_cartan
    (T : ℕ → TateRing ℤ G (ZMod p) →+ TateRing ℤ G (ZMod p))
    (hT : ∀ s x y, T s (x * y) = ∑ ij ∈ antidiagonal s, T ij.1 x * T ij.2 y)
    (h₁ : ∀ x, T 0 (TateRing.of 1 x) = TateRing.of 1 x)
    (h₁' : ∀ i, 0 < i → ∀ x, T i (TateRing.of 1 x) = 0)
    (h₂ : ∀ y, T 0 (TateRing.of 2 y) = TateRing.of 2 y)
    (h₂' : ∀ y, T 1 (TateRing.of 2 y) = TateRing.of 2 y ^ p)
    (h₂'' : ∀ i, 1 < i → ∀ y, T i (TateRing.of 2 y) = 0) (s : ℕ) (x : TateRing ℤ G (ZMod p)) :
    T s x = (reducedPower s : OddPrimeSteenrodAlgebra p) • x := by
  obtain rfl | hodd := (Fact.out : p.Prime).eq_two_or_odd'
  · exact (false_of_cartan_of_card_eq_two hG.out T hT (h₁' 1 one_pos) h₂').elim
  have := isCyclic_of_prime_card hG.out
  let := IsCyclic.commGroup (α := G)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rw [reducedPower_smul_eq hg]
  refine eq_of_cartan hg hG.out.symm.dvd hT (powerHom_mul hg _ hodd) (fun i x ↦ ?_)
    (fun i x ↦ ?_) s x
  · rw [powerHom_of_one]
    split_ifs with h
    exacts [h ▸ h₁ x, h₁' i (Nat.pos_of_ne_zero h) x]
  · rw [powerHom_of_two]
    split_ifs with h h'
    exacts [h ▸ h₂ x, h' ▸ h₂' x, h₂'' i (by lia) x]

end TateCohomology

end TauCeti
