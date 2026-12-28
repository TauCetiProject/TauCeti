/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LyndonSequence
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CongruenceClasses.Principal
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Gamma.SArithmetic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.FieldTheory.Finite.Basic

/-!
# Ihara's lemma at principal level, modulo congruence classes

Let `p` be a prime not dividing `N`, let `A = diag(p, 1)`, and let `B` be an abelian group. The two
degeneracy maps from level `Γ(N) ∩ Γ₀(p)` to level `Γ(N)` give the difference

`D_p(ψ, φ)(g) = ψ(g) - φ(A g A⁻¹)`

from pairs of characters `Γ(N) → B` to characters of `Γ(N) ∩ Γ₀(p)`
(`TauCeti.gammaAwayDegeneracyDiff`). The kernel of `D_p` consists of pairs of congruence classes:
both `ψ` and `φ` vanish on `Γ(N) ∩ Γ(m)` for some `m > 0`. The same holds for the difference of the
two restrictions `H¹(Γ(N), B)² → H¹(Γ(N) ∩ Γ₀(p), B)`.

A pair in the kernel extends to a character of the amalgam `Γ_N(ℤ[1/p])` of two copies of `Γ(N)`
over `Γ(N) ∩ Γ₀(p)`. For `B = 𝔽_q`, Calegari, Dimitrov and Tang apply the congruence subgroup
property of `SL₂(ℤ[1/p])` to the kernel of that character. Here we use instead that the commutator
subgroup of `Γ_N(ℤ[1/p])` contains a principal congruence subgroup, which follows from the equality
of principal congruence subgroups and relative elementary subgroups behind that property. So there
is no condition on `B`, and the level `m` does not depend on the characters: if `p ^ k ≡ 1` modulo
`N`, then `m = N (p ^ (2 k) - 1)` will do. For `B = 𝔽_q` this includes the case `q = p`.

The kernel need not vanish. If a prime `q` divides `N` and `p ≡ 1` modulo `q`, then the character
`ψ : (a, b; c, d) ↦ b / N` of `Γ(N)` with values in `𝔽_q` is nonzero, and `(ψ, ψ)` lies in the
kernel. If multiplication by `6 N` is injective on `B`, for example if `B` is torsion-free, then
there are no nonzero congruence classes, and `D_p` is injective.

## Main definitions

* `TauCeti.gammaAwayDegeneracyDiff`: the difference `D_p` of the two degeneracy pullbacks on
  characters.

## Main results

* `TauCeti.mem_ker_gammaAwayDegeneracyDiff_iff_exists`: the kernel of `D_p` consists of the pairs of
  pullbacks of characters of `Γ_N(ℤ[1/p])`.
* `TauCeti.ker_gammaAwayDegeneracyDiff_le_congruenceClassesOfLevel`,
  `TauCeti.ker_gammaAwayDegeneracyDiff_le_congruenceClasses`: the kernel of `D_p` consists of pairs
  of congruence classes, with an explicit level.
* `TauCeti.exists_forall_mem_Gamma_eq_zero_of_forall_eq_conj`: the same statement with the second
  degeneracy map given by conjugation of rational matrices by `diag(p, 1)`.
* `TauCeti.gammaAwayDegeneracyDiff_injective`: `D_p` is injective if multiplication by `6 N` is
  injective on the coefficients.
* `Rep.H1IsoOfIsTrivial_hom_amalgamDiff_gammaAway`: for trivial coefficients, the difference of the
  two degeneracy pullbacks in `H¹` is `D_p` on characters.
* `Rep.ker_amalgamDiff_gammaAway_le_congruenceClassesH1`,
  `Rep.amalgamDiff_gammaAway_injective`: the same statements in `H¹`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, Lemma 4.6.2.
* Y. Ihara, *On modular curves over finite fields*, in *Discrete subgroups of Lie groups and
  applications to moduli* (1975), 161–202.
* K. Ribet, *Congruence relations between modular forms*, Proc. ICM Warsaw (1983), 503–514, §4.
-/

public section

noncomputable section

open CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

variable {N p : ℕ}

section Characters

variable (S B : Type*) [Semiring S] [AddCommGroup B] [Module S B]

/-- **The difference of the two degeneracy pullbacks** on characters: it sends a pair `(ψ, φ)` of
characters of `Γ(N)` to the character `g ↦ ψ(g) - φ(A g A⁻¹)` of `Γ(N) ∩ Γ₀(p)`, where
`A = diag(p, 1)`. -/
def gammaAwayDegeneracyDiff (hpN : p.Coprime N) :
    (Additive (Gamma N) →+ B) × (Additive (Gamma N) →+ B) →ₗ[S]
      (Additive ↥(Gamma N ⊓ Gamma0 p) →+ B) where
  toFun x := x.1.comp (gammaAwayEdgeHom hpN false).toAdditive -
    x.2.comp (gammaAwayEdgeHom hpN true).toAdditive
  map_add' x y := by
    ext
    simp [add_sub_add_comm]
  map_smul' c x := by
    ext
    simp [smul_sub]

variable {S B}

@[simp]
theorem gammaAwayDegeneracyDiff_apply_apply (hpN : p.Coprime N)
    (x : (Additive (Gamma N) →+ B) × (Additive (Gamma N) →+ B)) (g : ↥(Gamma N ⊓ Gamma0 p)) :
    gammaAwayDegeneracyDiff S B hpN x (Additive.ofMul g) =
      x.1 (Additive.ofMul (gammaAwayEdgeHom hpN false g)) -
        x.2 (Additive.ofMul (gammaAwayEdgeHom hpN true g)) :=
  (rfl)

/-- A pair of characters lies in the kernel of the difference of the degeneracy pullbacks exactly
when its two pullbacks to `Γ(N) ∩ Γ₀(p)` agree. -/
theorem mem_ker_gammaAwayDegeneracyDiff_iff {hpN : p.Coprime N}
    {x : (Additive (Gamma N) →+ B) × (Additive (Gamma N) →+ B)} :
    x ∈ LinearMap.ker (gammaAwayDegeneracyDiff S B hpN) ↔
      ∀ g, x.1 (Additive.ofMul (gammaAwayEdgeHom hpN false g)) =
        x.2 (Additive.ofMul (gammaAwayEdgeHom hpN true g)) := by
  simp [AddMonoidHom.ext_iff, sub_eq_zero]

section Restriction

variable (R : Type*) [CommRing R] [Algebra ℤ R] [IsLocalization.Away (p : ℤ) R]

/-- The pullbacks of a character of `Γ_N(ℤ[1/p])` along the two embeddings of `Γ(N)` vanish on
`Γ(N) ∩ Γ(m)` for `m = N (p ^ (2 k) - 1)`, if `p ^ k ≡ 1` modulo `N`. -/
theorem comp_gammaAwayVertexHom_mem_congruenceClassesOfLevel {k : ℕ} (hk : p ^ k ≡ 1 [MOD N])
    (f : Additive (GammaOver N R) →+ B) (b : Bool) :
    f.comp (gammaAwayVertexHom N p R b).toAdditive ∈
      congruenceClassesOfLevel (Gamma N) S B (N * (p ^ (2 * k) - 1)) := by
  rcases Nat.eq_zero_or_pos (p ^ (2 * k) - 1) with h0 | hpos
  · -- the level is zero, so that there is no condition
    rw [h0, mul_zero, congruenceClassesOfLevel_zero]
    exact Submodule.mem_top
  have hv : (N : R) ∣ ((awayUnit p R ^ k : Rˣ) : R) - 1 := by
    simpa using Int.cast_dvd_cast (α := R) _ _ hk.symm.dvd
  have hm : (N : R) * (((awayUnit p R ^ k : Rˣ) : R) ^ 2 - 1) ∣
      ((N * (p ^ (2 * k) - 1) : ℕ) : R) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    simp [← pow_mul, mul_comm]
  -- `GammaOver.map_eq_one_of_isLocalization_int` is stated for the canonical `ℤ`-algebra structure
  obtain rfl : ‹Algebra ℤ R› = Ring.toIntAlgebra R := Subsingleton.elim _ _
  refine mem_congruenceClassesOfLevel.2 fun g hg ↦ ?_
  simpa using GammaOver.map_eq_one_of_isLocalization_int (.powers (p : ℤ)) hv hm
    (AddMonoidHom.toMultiplicativeRight f) (gammaAwayVertexHom_mem_gammaOver p R hg b)

/-- **Descent of characters.** A pair of characters of `Γ(N)` lies in the kernel of the difference
of the degeneracy pullbacks exactly when it consists of the pullbacks of one character of
`Γ_N(ℤ[1/p])` along the two embeddings of `Γ(N)`. -/
theorem mem_ker_gammaAwayDegeneracyDiff_iff_exists [Fact p.Prime] {hpN : p.Coprime N}
    {x : (Additive (Gamma N) →+ B) × (Additive (Gamma N) →+ B)} :
    x ∈ LinearMap.ker (gammaAwayDegeneracyDiff S B hpN) ↔
      ∃ f : Additive (GammaOver N R) →+ B,
        f.comp (gammaAwayVertexHom N p R false).toAdditive = x.1 ∧
          f.comp (gammaAwayVertexHom N p R true).toAdditive = x.2 := by
  rw [mem_ker_gammaAwayDegeneracyDiff_iff]
  constructor
  · intro h
    obtain ⟨f, hf, -⟩ := existsUnique_comp_gammaAwayVertexHom_eq (R := R) hpN
      (χ := fun b ↦ AddMonoidHom.toMultiplicativeRight (bif b then x.2 else x.1))
      (MonoidHom.ext fun g ↦ by simpa using h g)
    have key (b : Bool) (g : Gamma N) := congrArg Multiplicative.toAdd (DFunLike.congr_fun (hf b) g)
    exact ⟨MonoidHom.toAdditiveLeft f, AddMonoidHom.ext fun g ↦ by simpa using key false g.toMul,
      AddMonoidHom.ext fun g ↦ by simpa using key true g.toMul⟩
  · rintro ⟨f, h₁, h₂⟩ g
    rw [← h₁, ← h₂]
    exact congrArg (fun g ↦ f (Additive.ofMul g)) (DFunLike.congr_fun
      (gammaAwayVertexHom_comp_gammaAwayEdgeHom_false_eq_true p R hpN) g)

end Restriction

variable [Fact p.Prime]

/-- **Ihara's lemma at principal level, with an explicit level.** Let `p` be a prime not dividing
`N`, with `p ^ k ≡ 1` modulo `N`. If the pullbacks of two characters of `Γ(N)` under the two
degeneracy maps to `Γ(N) ∩ Γ₀(p)` agree, then both characters vanish on `Γ(N) ∩ Γ(m)` for
`m = N (p ^ (2 k) - 1)`. For `k = 0` there is no condition, since `Γ(0)` is trivial. -/
theorem ker_gammaAwayDegeneracyDiff_le_congruenceClassesOfLevel (hpN : p.Coprime N) {k : ℕ}
    (hk : p ^ k ≡ 1 [MOD N]) :
    LinearMap.ker (gammaAwayDegeneracyDiff S B hpN) ≤
      (congruenceClassesOfLevel (Gamma N) S B (N * (p ^ (2 * k) - 1))).prod
        (congruenceClassesOfLevel (Gamma N) S B (N * (p ^ (2 * k) - 1))) := by
  rintro ⟨ψ, φ⟩ hx
  obtain ⟨f, rfl, rfl⟩ :=
    (mem_ker_gammaAwayDegeneracyDiff_iff_exists (Localization.Away (p : ℤ))).1 hx
  exact ⟨comp_gammaAwayVertexHom_mem_congruenceClassesOfLevel _ hk f false,
    comp_gammaAwayVertexHom_mem_congruenceClassesOfLevel _ hk f true⟩

/-- The level `N (p ^ (2 φ(N)) - 1)` is positive, so that its characters are congruence classes. -/
private theorem congruenceClassesOfLevel_totient_le (hpN : p.Coprime N) (Γ : Subgroup SL(2, ℤ)) :
    congruenceClassesOfLevel Γ S B (N * (p ^ (2 * N.totient) - 1)) ≤ congruenceClasses Γ S B := by
  have hp : p.Prime := Fact.out
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ hp.ne_one (by simpa [h] using hpN)
  refine congruenceClassesOfLevel_le_congruenceClasses (Nat.mul_pos hN (Nat.sub_pos_of_lt ?_))
  exact Nat.one_lt_pow (mul_ne_zero two_ne_zero (Nat.totient_pos.2 hN).ne') hp.one_lt

/-- **Ihara's lemma at principal level, modulo congruence classes.** For a prime `p` not dividing
`N`, the kernel of the difference `D_p(ψ, φ)(g) = ψ(g) - φ(A g A⁻¹)` of the two degeneracy
pullbacks from `Γ(N)` to `Γ(N) ∩ Γ₀(p)`, where `A = diag(p, 1)`, consists of pairs of congruence
classes. There is no condition on the abelian group `B` of coefficients. -/
theorem ker_gammaAwayDegeneracyDiff_le_congruenceClasses (hpN : p.Coprime N) :
    LinearMap.ker (gammaAwayDegeneracyDiff S B hpN) ≤
      (congruenceClasses (Gamma N) S B).prod (congruenceClasses (Gamma N) S B) :=
  (ker_gammaAwayDegeneracyDiff_le_congruenceClassesOfLevel hpN (Nat.ModEq.pow_totient hpN)).trans
    (Submodule.prod_mono (congruenceClassesOfLevel_totient_le hpN _)
      (congruenceClassesOfLevel_totient_le hpN _))

/-- **Ihara's lemma at principal level, in terms of matrices.** Let `p` be a prime not dividing `N`,
and let `c : Γ(N) ∩ Γ₀(p) → Γ(N)` be conjugation by `diag(p, 1)` on rational matrices. If `ψ` and
`φ` are characters of `Γ(N)` with values in an abelian group such that `ψ(g) = φ(c(g))` for every
`g ∈ Γ(N) ∩ Γ₀(p)`, then each of them vanishes on `Γ(M)` for some positive multiple `M` of `N`. -/
theorem exists_forall_mem_Gamma_eq_zero_of_forall_eq_conj (hpN : p.Coprime N)
    (c : ↥(Gamma N ⊓ Gamma0 p) →* Gamma N)
    (hc : ∀ g, (c g).val.val.map (Int.castRingHom ℚ) =
      Matrix.diagonal ![(p : ℚ), 1] * g.val.val.map (Int.castRingHom ℚ) *
        Matrix.diagonal ![(p : ℚ)⁻¹, 1])
    (ψ φ : Additive (Gamma N) →+ B)
    (h : ∀ g, ψ (Additive.ofMul ⟨g.val, g.property.1⟩) = φ (Additive.ofMul (c g))) :
    (∃ M, 0 < M ∧ N ∣ M ∧ ∀ g : Gamma N, g.val ∈ Gamma M → ψ (Additive.ofMul g) = 0) ∧
      ∃ M, 0 < M ∧ N ∣ M ∧ ∀ g : Gamma N, g.val ∈ Gamma M → φ (Additive.ofMul g) = 0 := by
  have hN : N ≠ 0 := by
    rintro rfl
    exact (Fact.out : p.Prime).ne_one (by simpa using hpN)
  have hfalse (g : ↥(Gamma N ⊓ Gamma0 p)) :
      gammaAwayEdgeHom hpN false g = ⟨g.val, g.property.1⟩ :=
    Subtype.ext (coe_gammaAwayEdgeHom_false hpN g)
  have htrue (g) : gammaAwayEdgeHom hpN true g = c g :=
    (gammaAwayEdgeHom_true_eq_iff_map_eq_conj hpN).2 (hc g)
  obtain ⟨h₁, h₂⟩ := ker_gammaAwayDegeneracyDiff_le_congruenceClasses (S := ℤ) (x := (ψ, φ)) hpN
    (mem_ker_gammaAwayDegeneracyDiff_iff.2 fun g ↦ by simpa only [htrue, hfalse] using h g)
  simpa only [mem_congruenceClassesOfLevel] using
    And.intro ((mem_congruenceClasses_iff_exists_dvd hN).1 h₁)
      ((mem_congruenceClasses_iff_exists_dvd hN).1 h₂)

/-- For a prime `p` not dividing `N`, the difference of the two degeneracy pullbacks on characters
of `Γ(N)` is injective if multiplication by `6 N` is injective on the coefficients, for instance if
they are torsion-free. -/
theorem gammaAwayDegeneracyDiff_injective (hpN : p.Coprime N) (hB : IsSMulRegular B (6 * N)) :
    Function.Injective (gammaAwayDegeneracyDiff S B hpN) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  simpa [congruenceClasses_Gamma_eq_bot hB] using
    ker_gammaAwayDegeneracyDiff_le_congruenceClasses hpN (LinearMap.mem_ker.2 hx)

end Characters

/-! ### The kernel in `H¹` -/

section H1

open _root_.groupCohomology

-- `R`, `k` and `M` are in `Type`, as in the Lyndon sequence.
variable {R : Type} [CommRing R] [Algebra ℤ R] [IsLocalization.Away (p : ℤ) R]
  {k : Type} [CommRing k] (M : Rep.{0} k (GammaOver N R)) [M.IsTrivial]

/-- **Comparison of the two degeneracy differences.** For a trivial representation `M`, the
difference `H¹(Γ(N), M)² → H¹(Γ(N) ∩ Γ₀(p), M)` of the two degeneracy pullbacks is the difference
`D_p` on characters, under the identifications `H¹(-, M) ≅ Hom(-, M)`. The restrictions of `M` to
`Γ(N)` and `Γ(N) ∩ Γ₀(p)` all have the underlying module of `M`. -/
theorem _root_.Rep.H1IsoOfIsTrivial_hom_amalgamDiff_gammaAway (hpN : p.Coprime N)
    (x : groupCohomology (Rep.res (gammaAwayVertexHom N p R false) M) 1 ×
      groupCohomology (Rep.res (gammaAwayVertexHom N p R true) M) 1) :
    (H1IsoOfIsTrivial (Rep.res (gammaAwayEdgeHom hpN false)
        (Rep.res (gammaAwayVertexHom N p R false) M))).hom
      (M.amalgamDiff 1 (gammaAwayVertexHom_comp_gammaAwayEdgeHom_false_eq_true p R hpN) x) =
      gammaAwayDegeneracyDiff k M hpN
        ((H1IsoOfIsTrivial (Rep.res (gammaAwayVertexHom N p R false) M)).hom x.1,
          (H1IsoOfIsTrivial (Rep.res (gammaAwayVertexHom N p R true) M)).hom x.2) := by
  obtain ⟨x, y⟩ := x
  induction x using H1_induction_on with | h x =>
  induction y using H1_induction_on with | h y =>
  refine AddMonoidHom.ext fun g ↦ ?_
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  rw [Rep.amalgamDiff_apply, map_sub, sub_apply,
    _root_.groupCohomology.H1IsoOfIsTrivial_hom_map, H1π_comp_map_apply,
    H1IsoOfIsTrivial_H1π_apply_apply, TauCeti.groupCohomology.mapCocycles₁_apply,
    Representation.IsIntertwiningMap.toRes_hom_apply]
  simp

variable [Fact p.Prime]

/-- **Ihara's lemma at principal level in `H¹`.** Let `p` be a prime not dividing `N` and `M` a
trivial representation. The kernel of the difference `H¹(Γ(N), M)² → H¹(Γ(N) ∩ Γ₀(p), M)` of the two
degeneracy pullbacks consists of pairs of congruence classes. -/
theorem _root_.Rep.ker_amalgamDiff_gammaAway_le_congruenceClassesH1 (hpN : p.Coprime N) :
    LinearMap.ker
        (M.amalgamDiff 1 (gammaAwayVertexHom_comp_gammaAwayEdgeHom_false_eq_true p R hpN)) ≤
      (congruenceClassesH1 (Gamma N) (Rep.res (gammaAwayVertexHom N p R false) M)).prod
        (congruenceClassesH1 (Gamma N) (Rep.res (gammaAwayVertexHom N p R true) M)) := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := ker_gammaAwayDegeneracyDiff_le_congruenceClasses hpN (LinearMap.mem_ker.2
    ((M.H1IsoOfIsTrivial_hom_amalgamDiff_gammaAway hpN x).symm.trans
      (by rw [LinearMap.mem_ker.1 hx, map_zero])))
  exact ⟨(mem_congruenceClassesH1 _).2 h₁, (mem_congruenceClassesH1 _).2 h₂⟩

/-- For a prime `p` not dividing `N` and a trivial representation `M` on which multiplication by
`6 N` is injective, the difference `H¹(Γ(N), M)² → H¹(Γ(N) ∩ Γ₀(p), M)` of the two degeneracy
pullbacks is injective. -/
theorem _root_.Rep.amalgamDiff_gammaAway_injective (hpN : p.Coprime N)
    (hM : IsSMulRegular M (6 * N)) :
    Function.Injective
      (M.amalgamDiff 1 (gammaAwayVertexHom_comp_gammaAwayEdgeHom_false_eq_true p R hpN)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  refine (M.ker_amalgamDiff_gammaAway_le_congruenceClassesH1 hpN).trans ?_
  rw [congruenceClassesH1_Gamma_eq_bot _ hM, congruenceClassesH1_Gamma_eq_bot _ hM,
    Submodule.prod_bot]

end H1

end TauCeti
