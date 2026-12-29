/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.LatticeClass.Standard
public import TauCeti.GroupTheory.GTree.Amalgam
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Gamma.Over
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.Padics.PadicInt.LocalizationAway
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.GroupTheory.PushoutI.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Localization.Int

/-!
# The principal congruence subgroup of `SL₂(ℤ[1/p])` as an amalgam

For a commutative ring `R` let `Γ_N(R)` be the kernel of `SL₂(R) → SL₂(R/N)`
(`TauCeti.GammaOver`), so that `Γ_N(ℤ) = Γ(N)`. Let `p` be a prime not dividing `N`, let
`R = ℤ[1/p]`, and let `A = diag(p, 1)`. Both `Γ(N)` and `A⁻¹ Γ(N) A` are subgroups of `Γ_N(R)`,
their intersection is `Γ(N) ∩ Γ₀(p)`, and `Γ_N(R)` is the amalgam

`Γ_N(ℤ[1/p]) = Γ(N) ∗_{Γ(N) ∩ Γ₀(p)} A⁻¹ Γ(N) A`

(`TauCeti.gammaAwayAmalgamEquiv`). At `N = 1` this is Ihara's decomposition of `SL₂(ℤ[1/p])`.

Both factors are written as `Γ(N)`, the second through the isomorphism `g ↦ A⁻¹ g A`. The two
embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)` are then the inclusion and
`g ↦ A g A⁻¹ = (a, p b; c / p, d)` (`TauCeti.gammaAwayEdgeHom`), and the two homomorphisms
`Γ(N) → Γ_N(R)` are the inclusion and `g ↦ A⁻¹ g A = (a, b / p; p c, d)`
(`TauCeti.gammaAwayVertexHom`).

The proof lets `Γ_N(R)` act on the tree of homothety classes of lattices in `ℚ_p²`
(`TauCeti.gammaAwayTree`). The stabilizer of the class of `ℤ_p²` is `Γ(N)`, because
`ℤ[1/p] ∩ ℤ_p = ℤ`. The class of `ℤ_p ⊕ p ℤ_p = p A⁻¹ ℤ_p²` is a neighbour of it, with stabilizer
`A⁻¹ Γ(N) A`. As `p` does not divide `N`, the group `Γ(N)` maps onto `SL₂(𝔽_p)`, so it permutes the
neighbours of the class of `ℤ_p²` transitively. Hence the edge joining the two classes is a
fundamental domain, and Serre's theorem applies.

## Main definitions

* `TauCeti.gammaAwayEdgeHom`: the two embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)`.
* `TauCeti.gammaAwayVertexHom`: the two embeddings of `Γ(N)` in `Γ_N(ℤ[1/p])`.
* `TauCeti.gammaAwayTree`, `TauCeti.gammaAwayEdge`: the tree of lattice classes of `ℚ_p²` as a
  `Γ_N(ℤ[1/p])`-tree, and its fundamental edge.
* `TauCeti.gammaAwayAmalgamEquiv`: the isomorphism of the amalgam with `Γ_N(ℤ[1/p])`.

## Main results

* `TauCeti.gammaAwayEdgeHom_injective`: the two embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)` are
  injective.
* `TauCeti.gammaAwayEdgeHom_true_eq_iff`: the second embedding is determined by the matrix equation
  `γ A = A g`.
* `TauCeti.gammaAwayEdgeHom_true_eq_iff_map_eq_conj`: the second embedding is conjugation by `A` on
  rational matrices.
* `TauCeti.coprime_of_forall_map_eq_conj`: conjugation by `A` on rational matrices does not map
  `Γ ∩ Γ₀(p)` to `Γ`, for `Γ(N) ≤ Γ ≤ Γ₀(N)` and `N ≠ 0`, unless `p` is prime to `N`.
* `TauCeti.mem_range_gammaAwayEdgeHom_false_iff`, `TauCeti.mem_range_gammaAwayEdgeHom_true_iff`:
  the images of the two embeddings are the matrices of `Γ(N)` whose lower-left, respectively
  upper-right, entry is divisible by `p`.
* `TauCeti.gammaAwayVertexHom_mem_gammaOver`: both embeddings of `Γ(N)` in `Γ_N(ℤ[1/p])` map
  `Γ(N) ∩ Γ(m)` into `Γ_m(ℤ[1/p])`.
* `TauCeti.range_gammaAwayVertexHom`: the images of the two embeddings of `Γ(N)` are the
  stabilizers of the two endpoints of the fundamental edge.
* `TauCeti.range_ofGamma_comp_inclusion_eq_stabilizer_gammaAwayEdge`: the image of `Γ(N) ∩ Γ₀(p)`
  is the stabilizer of the fundamental edge.
* `TauCeti.lift_gammaAwayVertexHom_bijective`: the homomorphism from the amalgam to `Γ_N(ℤ[1/p])`
  is bijective.
* `TauCeti.existsUnique_comp_gammaAwayVertexHom_eq`: a pair of homomorphisms from `Γ(N)` whose
  pullbacks to `Γ(N) ∩ Γ₀(p)` agree comes from a unique homomorphism from `Γ_N(ℤ[1/p])`.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter I, §4.1, Theorem 6, and Chapter II, §1.4,
  Theorem 3 and Corollary 2.
* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, §4.4.
-/

public section

open Matrix CongruenceSubgroup MulAction
open scoped MatrixGroups Pointwise

namespace TauCeti

/-! ### The homomorphisms of the amalgam -/

section Homs

variable {N p : ℕ}

/-- The two embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)`, for `p` prime to `N`: the inclusion, and
`g ↦ A g A⁻¹ = (a, p b; c / p, d)` for `A = diag(p, 1)`. -/
def gammaAwayEdgeHom (hpN : p.Coprime N) : Bool → (↥(Gamma N ⊓ Gamma0 p) →* Gamma N)
  | false => Subgroup.inclusion inf_le_left
  | true => ((conjScaleGamma0 dvd_rfl).comp (Subgroup.inclusion inf_le_right)).codRestrict _
      fun g => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := Gamma_mem.1 g.property.1
        obtain ⟨c, hc⟩ := mem_Gamma0_iff_dvd.1 g.property.2
        have hpu : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime p N).2 hpN
        rcases eq_or_ne p 0 with rfl | hp
        · obtain rfl : N = 1 := by simpa using hpN
          exact Gamma_mem.2 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
            Subsingleton.elim _ _⟩
        · have hc' : (c : ZMod N) = 0 := by
            rw [hc, Int.cast_mul, Int.cast_natCast] at h₃
            exact hpu.mul_right_eq_zero.1 h₃
          refine Gamma_mem.2 ?_
          simp [h₁, h₂, h₄, hc, hc', hp]

@[simp]
theorem coe_gammaAwayEdgeHom_false (hpN : p.Coprime N) (g : ↥(Gamma N ⊓ Gamma0 p)) :
    (gammaAwayEdgeHom hpN false g : SL(2, ℤ)) = g :=
  (rfl)

@[simp]
theorem coe_gammaAwayEdgeHom_true (hpN : p.Coprime N) (g : ↥(Gamma N ⊓ Gamma0 p)) :
    (gammaAwayEdgeHom hpN true g : SL(2, ℤ)) = conjScaleGamma0 dvd_rfl ⟨g, g.property.2⟩ :=
  (rfl)

/-- The second embedding of `Γ(N) ∩ Γ₀(p)` in `Γ(N)` is conjugation by `A = diag(p, 1)`, for
`p ≠ 0`: the image of `g` is the matrix `γ` with `γ A = A g`. -/
theorem gammaAwayEdgeHom_true_eq_iff [NeZero p] (hpN : p.Coprime N)
    {g : ↥(Gamma N ⊓ Gamma0 p)} {γ : Gamma N} :
    gammaAwayEdgeHom hpN true g = γ ↔
      ((γ : SL(2, ℤ)) : Matrix _ _ ℤ) * diagonal ![(p : ℤ), 1] =
        diagonal ![(p : ℤ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ) := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne p)
  have key : ((gammaAwayEdgeHom hpN true g : SL(2, ℤ)) : Matrix _ _ ℤ) * diagonal ![(p : ℤ), 1] =
      diagonal ![(p : ℤ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ) := by
    have hc := Int.mul_ediv_cancel' (mem_Gamma0_iff_dvd.1 g.property.2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm _ (p : ℤ), hc]
  refine ⟨fun h => h ▸ key, fun h => Subtype.ext (Subtype.ext ?_)⟩
  refine (isRegular_of_isLeftRegular_det ?_).right (key.trans h.symm)
  simpa using (IsRegular.of_ne_zero hp).left

/-- The second embedding of `Γ(N) ∩ Γ₀(p)` in `Γ(N)` is conjugation by `A = diag(p, 1)` on rational
matrices, for `p ≠ 0`: the image of `g` is the matrix `γ` with `γ = A g A⁻¹` over `ℚ`. -/
theorem gammaAwayEdgeHom_true_eq_iff_map_eq_conj [NeZero p] (hpN : p.Coprime N)
    {g : ↥(Gamma N ⊓ Gamma0 p)} {γ : Gamma N} :
    gammaAwayEdgeHom hpN true g = γ ↔
      ((γ : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) =
        diagonal ![(p : ℚ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) *
          diagonal ![(p : ℚ)⁻¹, 1] := by
  have hp : (p : ℚ) ≠ 0 := NeZero.ne _
  rw [gammaAwayEdgeHom_true_eq_iff,
    ← (Matrix.map_injective (Int.castRingHom ℚ).injective_int).eq_iff]
  simp only [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [field]

/-- Let `Γ(N) ≤ Γ ≤ Γ₀(N)`, where `N ≠ 0`. If conjugation of rational matrices by `diag(p, 1)`
maps `Γ ∩ Γ₀(p)` to `Γ`, then `p` is prime to `N`: for `m = lcm(N, p)`, it maps `(1, 0; m, 1)` to
`(1, 0; m / p, 1)`, which lies in `Γ₀(N)` only if `N p ∣ m`. -/
theorem coprime_of_forall_map_eq_conj (hN : N ≠ 0) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma N ≤ Γ) (hΓ₀ : Γ ≤ Gamma0 N) (c : ↥(Γ ⊓ Gamma0 p) → Γ)
    (hc : ∀ g, ((c g : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) =
      diagonal ![(p : ℚ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) *
        diagonal ![(p : ℚ)⁻¹, 1]) :
    p.Coprime N := by
  -- `p ≠ 0`, because the matrix `diag(0, 1) * diag(0, 1)` is not invertible
  have : NeZero p := ⟨by
    rintro rfl
    have h₀₀ : (c 1 : SL(2, ℤ)) 0 0 = 0 := by simpa using congr_fun₂ (hc 1) 0 0
    have h₁₀ : (c 1 : SL(2, ℤ)) 1 0 = 0 := by simpa using congr_fun₂ (hc 1) 1 0
    simpa [h₀₀, h₁₀] using (c 1 : SL(2, ℤ)).fin_two_mul_sub_mul_eq_one⟩
  let u : SL(2, ℤ) := ⟨!![1, 0; N.lcm p, 1], by simp⟩
  have hu : u ∈ Γ ⊓ Gamma0 p :=
    ⟨hΓ (Gamma_mem.2 (by simp [u, (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_lcm_left N p)])),
      mem_Gamma0_iff_dvd.2 (by simpa [u] using mod_cast Nat.dvd_lcm_right N p)⟩
  have h : ((c ⟨u, hu⟩ : SL(2, ℤ)) 1 0 : ℚ) = N.lcm p * (p : ℚ)⁻¹ := by
    simpa [u] using congr_fun₂ (hc ⟨u, hu⟩) 1 0
  replace h : (c ⟨u, hu⟩ : SL(2, ℤ)) 1 0 * p = N.lcm p := by
    exact_mod_cast (eq_mul_inv_iff_mul_eq₀ (NeZero.ne _)).1 h
  have hdvd : N.gcd p * N.lcm p ∣ 1 * N.lcm p := by
    rw [Nat.gcd_mul_lcm, one_mul, ← Int.natCast_dvd_natCast, Nat.cast_mul, ← h]
    exact mul_dvd_mul_right (mem_Gamma0_iff_dvd.1 (hΓ₀ (c ⟨u, hu⟩).property)) _
  exact Nat.coprime_comm.1 (Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right
    (Nat.lcm_pos (Nat.pos_of_ne_zero hN) (NeZero.pos p)) hdvd))

/-- The image of the first embedding of `Γ(N) ∩ Γ₀(p)` in `Γ(N)`, the inclusion, consists of the
matrices whose lower-left entry is divisible by `p`. -/
theorem mem_range_gammaAwayEdgeHom_false_iff (hpN : p.Coprime N) {γ : Gamma N} :
    γ ∈ (gammaAwayEdgeHom hpN false).range ↔ (p : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 := by
  refine ⟨?_, fun h => ⟨⟨γ, γ.property, mem_Gamma0_iff_dvd.2 h⟩,
    Subtype.ext (coe_gammaAwayEdgeHom_false hpN _)⟩⟩
  rintro ⟨g, rfl⟩
  rw [coe_gammaAwayEdgeHom_false]
  exact mem_Gamma0_iff_dvd.1 g.property.2

/-- The image of the second embedding of `Γ(N) ∩ Γ₀(p)` in `Γ(N)`, `g ↦ A g A⁻¹` for
`A = diag(p, 1)`, consists of the matrices whose upper-right entry is divisible by `p`. The
preimage of `(a, p b; c, d)` is `A⁻¹ (a, p b; c, d) A = (a, b; p c, d)`. -/
theorem mem_range_gammaAwayEdgeHom_true_iff [NeZero p] (hpN : p.Coprime N) {γ : Gamma N} :
    γ ∈ (gammaAwayEdgeHom hpN true).range ↔ (p : ℤ) ∣ (γ : SL(2, ℤ)) 0 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  rintro ⟨b, hb⟩
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := Gamma_mem.1 γ.property
  have hb' : (b : ZMod N) = 0 := by
    rw [hb, Int.cast_mul, Int.cast_natCast] at h₀₁
    exact ((ZMod.isUnit_iff_coprime p N).2 hpN).mul_right_eq_zero.1 h₀₁
  have hg : conjInvScale p γ b hb ∈ Gamma N ⊓ Gamma0 p :=
    ⟨Gamma_mem.2 (by simp [h₀₀, h₁₀, h₁₁, hb']), mem_Gamma0_iff_dvd.2 (by simp)⟩
  refine ⟨⟨_, hg⟩, (gammaAwayEdgeHom_true_eq_iff hpN).2 ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb, mul_comm]

variable (p) (R : Type*) [CommRing R] [Algebra ℤ R] [IsLocalization.Away (p : ℤ) R]

/-- The unit `p` of `ℤ[1/p]`. -/
noncomputable def awayUnit : Rˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := R) (p : ℤ)).unit

@[simp]
theorem coe_awayUnit : (awayUnit p R : R) = p := by
  simp [awayUnit]

variable (N) in
/-- The two embeddings of `Γ(N)` in `Γ_N(ℤ[1/p])`: the inclusion, and
`g ↦ A⁻¹ g A = (a, b / p; p c, d)` for `A = diag(p, 1)`. -/
noncomputable def gammaAwayVertexHom : Bool → (Gamma N →* GammaOver N R)
  | false => GammaOver.ofGamma N R
  | true => (GammaOver.conjDiagonal (awayUnit p R)).comp (GammaOver.ofGamma N R)

@[simp]
theorem gammaAwayVertexHom_false : gammaAwayVertexHom N p R false = GammaOver.ofGamma N R :=
  (rfl)

/-- The second embedding of `Γ(N)` is the first followed by conjugation by `diag(1, p)`. -/
@[simp]
theorem gammaAwayVertexHom_true_apply (γ : Gamma N) :
    gammaAwayVertexHom N p R true γ =
      GammaOver.conjDiagonal (awayUnit p R) (GammaOver.ofGamma N R γ) :=
  (rfl)

/-- Both embeddings of `Γ(N)` in `Γ_N(ℤ[1/p])` map `Γ(N) ∩ Γ(m)` into `Γ_m(ℤ[1/p])`. -/
theorem gammaAwayVertexHom_mem_gammaOver {m : ℕ} {γ : Gamma N}
    (hγ : (γ : SL(2, ℤ)) ∈ Gamma m) (b : Bool) :
    (gammaAwayVertexHom N p R b γ : SL(2, R)) ∈ GammaOver m R := by
  cases b <;> simpa using map_intCastRingHom_mem_gammaOver hγ

/-- The second embedding of `Γ(N)` in `Γ_N(ℤ[1/p])` is conjugation by `A⁻¹`, for
`A = diag(p, 1)`: if `g` is the image of `γ` then `A g = γ A`. -/
theorem diagonal_mul_gammaAwayVertexHom_true (γ : Gamma N) :
    diagonal ![(p : R), 1] * ((gammaAwayVertexHom N p R true γ : SL(2, R)) : Matrix _ _ R) =
      ((γ : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.cast : ℤ → R) * diagonal ![(p : R), 1] := by
  have h (x : R) : (p : R) * x * ((awayUnit p R)⁻¹ : Rˣ) = x := by
    rw [← coe_awayUnit p R, mul_comm (awayUnit p R : R) x, Units.mul_inv_cancel_right]
  rw [gammaAwayVertexHom_true_apply]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [mul_comm]
  · simp [← mul_assoc, h]
  · simp [mul_comm]
  · simp [h]

variable {R} in
/-- The two embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)` become equal in `Γ_N(ℤ[1/p])`. -/
theorem gammaAwayVertexHom_comp_gammaAwayEdgeHom (hpN : p.Coprime N) (b : Bool) :
    (gammaAwayVertexHom N p R b).comp (gammaAwayEdgeHom hpN b) =
      (GammaOver.ofGamma N R).comp (Subgroup.inclusion inf_le_left) := by
  cases b
  · rfl
  refine MonoidHom.ext fun g => Subtype.ext ?_
  rw [MonoidHom.comp_apply, gammaAwayVertexHom_true_apply, GammaOver.coe_conjDiagonal,
    SpecialLinearGroup.conjDiagonal_eq_iff]
  have hc : (p : R) * (((g : SL(2, ℤ)) 1 0 / p : ℤ) : R) = ((g : SL(2, ℤ)) 1 0 : R) := by
    rw [← Int.cast_natCast, ← Int.cast_mul,
      Int.mul_ediv_cancel' (mem_Gamma0_iff_dvd.1 g.property.2)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm, ← hc]

/-- The composites `Γ(N) ∩ Γ₀(p) → Γ(N) → Γ_N(ℤ[1/p])` through the two copies of `Γ(N)` are
equal. -/
theorem gammaAwayVertexHom_comp_gammaAwayEdgeHom_false_eq_true (hpN : p.Coprime N) :
    (gammaAwayVertexHom N p R false).comp (gammaAwayEdgeHom hpN false) =
      (gammaAwayVertexHom N p R true).comp (gammaAwayEdgeHom hpN true) :=
  (gammaAwayVertexHom_comp_gammaAwayEdgeHom p hpN false).trans
    (gammaAwayVertexHom_comp_gammaAwayEdgeHom p hpN true).symm

variable {p} in
/-- Both embeddings of `Γ(N) ∩ Γ₀(p)` in `Γ(N)` are injective, for `p ≠ 0`. -/
theorem gammaAwayEdgeHom_injective [NeZero p] (hpN : p.Coprime N) (b : Bool) :
    Function.Injective (gammaAwayEdgeHom hpN b) := by
  -- Followed by the embedding in `Γ_N(ℤ[1/p])`, both become the inclusion of `Γ(N) ∩ Γ₀(p)`.
  let R := Localization.Away (p : ℤ)
  have : CharZero R := charZero_localizationAway (Int.natCast_ne_zero.2 (NeZero.ne p)) R
  have h : Function.Injective
      ((gammaAwayVertexHom N p R b).comp (gammaAwayEdgeHom hpN b)) := by
    rw [gammaAwayVertexHom_comp_gammaAwayEdgeHom]
    exact GammaOver.ofGamma_injective.comp (Subgroup.inclusion_injective _)
  exact Function.Injective.of_comp h

end Homs

/-! ### The tree and its fundamental edge -/

section Tree

open LatticeClass

variable (N p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Algebra ℤ R]
  [IsLocalization.Away (p : ℤ) R]

/-- The homomorphism `Γ_N(ℤ[1/p]) → SL₂(ℚ_p)`. -/
noncomputable def gammaAwayToPadic : GammaOver N R →* SL(2, ℚ_[p]) :=
  (SpecialLinearGroup.map (IsLocalization.Away.toPadic p)).comp (GammaOver N R).subtype

@[simp]
theorem gammaAwayToPadic_apply (g : GammaOver N R) :
    gammaAwayToPadic N p R g =
      SpecialLinearGroup.map (IsLocalization.Away.toPadic p) (g : SL(2, R)) :=
  (rfl)

/-- The tree of homothety classes of `ℤ_p`-lattices in `ℚ_p²` as a `Γ_N(ℤ[1/p])`-tree. The body
is exposed so that lattice classes are vertices of the tree. -/
@[expose] noncomputable def gammaAwayTree : GTree (GammaOver N R) :=
  gTree ℤ_[p] (gammaAwayToPadic N p R)

variable {N p R}

/-- `Γ_N(ℤ[1/p])` acts on the lattice classes through its homomorphism to `SL₂(ℚ_p)`. -/
theorem gammaAwayTree_smul_vertex (g : GammaOver N R)
    (x : LatticeClass ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])) :
    HSMul.hSMul (β := (gammaAwayTree N p R).V) g x =
      SpecialLinearGroup.toLin' (gammaAwayToPadic N p R g) • x :=
  (gTree_smul_vertex _ _ _).trans (toGraphIso_apply _ _)

/-- The source of a dart of the tree is its first lattice class. -/
@[simp]
theorem gammaAwayTree_src (d : (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Dart) :
    (gammaAwayTree N p R).src d = d.fst :=
  gTree_src _ d

/-- The target of a dart of the tree is its second lattice class. -/
@[simp]
theorem gammaAwayTree_tgt (d : (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Dart) :
    (gammaAwayTree N p R).tgt d = d.snd :=
  gTree_tgt _ d

/-- An element of `Γ_N(ℤ[1/p])` maps a dart `d` of the tree to `d'` exactly when it maps the source
and the target of `d` to those of `d'`. -/
theorem gammaAwayTree_smul_dart_eq_iff (g : GammaOver N R) (d d' : (gammaAwayTree N p R).E) :
    g • d = d' ↔ g • (gammaAwayTree N p R).src d = (gammaAwayTree N p R).src d' ∧
      g • (gammaAwayTree N p R).tgt d = (gammaAwayTree N p R).tgt d' :=
  gTree_smul_dart_eq_iff _ g d d'

variable (p) in
/-- The unit `p` of `ℚ_p`. -/
private noncomputable abbrev padicUnit : ℚ_[p]ˣ := Units.mk0 p (NeZero.ne _)

/-- The homomorphism to `SL₂(ℚ_p)` turns the second embedding of `Γ(N)` into the conjugate of the
first by `diag(1, p)`. -/
private theorem toLin'_gammaAwayToPadic_conjDiagonal (g : GammaOver N R) :
    SpecialLinearGroup.toLin' (gammaAwayToPadic N p R (GammaOver.conjDiagonal (awayUnit p R) g)) =
      scaleSnd (padicUnit p) *
        SpecialLinearGroup.toLin' (gammaAwayToPadic N p R g) *
          (scaleSnd (padicUnit p))⁻¹ := by
  have hu : Units.map ((IsLocalization.Away.toPadic p : R →+* ℚ_[p]) : R →* ℚ_[p])
      (awayUnit p R) = padicUnit p :=
    Units.ext (by simp [padicUnit])
  rw [← SpecialLinearGroup.toLin'_conjDiagonal, ← hu, gammaAwayToPadic_apply,
    gammaAwayToPadic_apply, GammaOver.coe_conjDiagonal, SpecialLinearGroup.map_conjDiagonal]

variable (p) in
/-- The class of the lattice `ℤ_p²`. -/
private noncomputable abbrev stdVertex : LatticeClass ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p]) :=
  mk (stdLattice ℤ_[p] ℚ_[p] (Fin 2))

private theorem graph_adj_stdVertex :
    (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (stdVertex p)
      (scaleSnd (padicUnit p) • stdVertex p) :=
  graph_adj_mk_stdLattice_scaleSnd PadicInt.irreducible_p (by simp [padicUnit])

variable (N p R) in
/-- The fundamental edge of the tree of `Γ_N(ℤ[1/p])`: it joins the class of `ℤ_p²` to the class
of `ℤ_p ⊕ p ℤ_p = diag(1, p) ℤ_p²`. -/
noncomputable def gammaAwayEdge : (gammaAwayTree N p R).E :=
  ⟨(stdVertex p, scaleSnd (padicUnit p) • stdVertex p), graph_adj_stdVertex⟩

/-- The fundamental edge starts at the class of `ℤ_p²`. -/
@[simp]
theorem gammaAwayTree_src_gammaAwayEdge :
    (gammaAwayTree N p R).src (gammaAwayEdge N p R) = mk (stdLattice ℤ_[p] ℚ_[p] (Fin 2)) := by
  rw [gammaAwayEdge, gammaAwayTree_src]

/-- The fundamental edge ends at the class of `diag(1, p) ℤ_p²`. -/
@[simp]
theorem gammaAwayTree_tgt_gammaAwayEdge :
    (gammaAwayTree N p R).tgt (gammaAwayEdge N p R) =
      scaleSnd (Units.mk0 (p : ℚ_[p]) (NeZero.ne _)) •
        mk (stdLattice ℤ_[p] ℚ_[p] (Fin 2)) := by
  rw [gammaAwayEdge, gammaAwayTree_tgt]

/-- On `Γ(N)`, the homomorphism to `SL₂(ℚ_p)` factors through `SL₂(ℤ_p)`. -/
theorem gammaAwayToPadic_ofGamma (γ : Gamma N) :
    gammaAwayToPadic N p R (GammaOver.ofGamma N R γ) =
      SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p])
        (SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (γ : SL(2, ℤ))) := by
  ext i j
  simp

/-- An element of `Γ_N(ℤ[1/p])` fixes the class of `ℤ_p²` exactly when it lies in `Γ(N)`. -/
private theorem toLin'_gammaAwayToPadic_smul_stdVertex_iff (hpN : p.Coprime N)
    {g : GammaOver N R} :
    SpecialLinearGroup.toLin' (gammaAwayToPadic N p R g) • stdVertex p = stdVertex p ↔
      g ∈ (GammaOver.ofGamma N R).range := by
  rw [toLin'_smul_mk_stdLattice_eq_iff]
  constructor
  · intro h
    have hint (i j : Fin 2) : ∃ n : ℤ, (n : R) = (g : SL(2, R)) i j := by
      obtain ⟨z, hz⟩ := (SpecialLinearGroup.mem_range_map_iff
        (IsFractionRing.injective ℤ_[p] ℚ_[p]) _).1 h i j
      refine IsLocalization.Away.exists_intCast_eq_of_norm_toPadic_le_one (p := p) ?_
      exact (congrArg norm hz).symm.trans_le z.norm_le_one
    have : CharZero R :=
      charZero_localizationAway (Int.natCast_ne_zero.2 (NeZero.ne p)) R
    obtain ⟨γ, hγ⟩ := (SpecialLinearGroup.mem_range_map_iff
      (f := Int.castRingHom R) Int.cast_injective (g : SL(2, R))).2 hint
    refine ⟨⟨γ, ?_⟩, Subtype.ext ((GammaOver.coe_ofGamma _).trans hγ)⟩
    rw [← gammaOver_int, mem_gammaOver_iff]
    intro i j
    have hij := mem_gammaOver_iff.1 g.property i j
    rw [← hγ] at hij
    have hcast : algebraMap ℤ R N ∣
        algebraMap ℤ R (γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
      simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → R)] using hij
    obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_dvd_algebraMap_iff (p : ℤ)).1 hcast
    exact (Int.isCoprime_iff_gcd_eq_one.2
      (by simpa using hpN.symm)).pow_right.dvd_of_dvd_mul_left hn
  · rintro ⟨γ, rfl⟩
    exact ⟨_, (gammaAwayToPadic_ofGamma γ).symm⟩

/-- **The vertex stabilizers.** The images of the two embeddings of `Γ(N)` in `Γ_N(ℤ[1/p])` are the
stabilizers of the source and of the target of the fundamental edge. -/
theorem range_gammaAwayVertexHom (hpN : p.Coprime N) (b : Bool) :
    (gammaAwayVertexHom N p R b).range =
      stabilizer (GammaOver N R) ((gammaAwayTree N p R).endpoint (gammaAwayEdge N p R) b) := by
  ext g
  rw [mem_stabilizer_iff]
  cases b
  · rw [gammaAwayVertexHom_false, GTree.endpoint_false, gammaAwayTree_src_gammaAwayEdge,
      gammaAwayTree_smul_vertex]
    exact (toLin'_gammaAwayToPadic_smul_stdVertex_iff hpN).symm
  · -- Conjugate by `diag(1, p)`.
    obtain ⟨g, rfl⟩ : ∃ g', GammaOver.conjDiagonal (awayUnit p R) g' = g :=
      ⟨_, GammaOver.conjDiagonal_conjDiagonal_inv _ g⟩
    have hiff : SpecialLinearGroup.toLin'
        (gammaAwayToPadic N p R (GammaOver.conjDiagonal (awayUnit p R) g)) •
          scaleSnd (padicUnit p) • stdVertex p =
        scaleSnd (padicUnit p) • stdVertex p ↔
          g ∈ (GammaOver.ofGamma N R).range := by
      rw [toLin'_gammaAwayToPadic_conjDiagonal, ← mul_smul, inv_mul_cancel_right, mul_smul,
        smul_left_cancel_iff, toLin'_gammaAwayToPadic_smul_stdVertex_iff hpN]
    rw [GTree.endpoint_true, gammaAwayTree_tgt_gammaAwayEdge, gammaAwayTree_smul_vertex]
    refine Iff.trans ?_ hiff.symm
    exact exists_congr fun γ => (Function.LeftInverse.injective
      (GammaOver.conjDiagonal_inv_conjDiagonal (awayUnit p R))).eq_iff

/-- **The edge stabilizer.** The image of `Γ(N) ∩ Γ₀(p)` in `Γ_N(ℤ[1/p])` is the stabilizer of the
fundamental edge. -/
theorem range_ofGamma_comp_inclusion_eq_stabilizer_gammaAwayEdge (hpN : p.Coprime N) :
    ((GammaOver.ofGamma N R).comp
      (Subgroup.inclusion (inf_le_left : Gamma N ⊓ Gamma0 p ≤ Gamma N))).range =
      stabilizer (GammaOver N R) (gammaAwayEdge N p R) := by
  ext g
  have hiff : g ∈ stabilizer (GammaOver N R) (gammaAwayEdge N p R) ↔
      g ∈ (gammaAwayVertexHom N p R false).range ∧ g ∈ (gammaAwayVertexHom N p R true).range := by
    rw [range_gammaAwayVertexHom hpN, range_gammaAwayVertexHom hpN]
    simp only [mem_stabilizer_iff, GTree.endpoint_false, GTree.endpoint_true]
    exact gammaAwayTree_smul_dart_eq_iff g _ _
  rw [hiff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, DFunLike.congr_fun (gammaAwayVertexHom_comp_gammaAwayEdgeHom p hpN false) x⟩,
      ⟨_, DFunLike.congr_fun (gammaAwayVertexHom_comp_gammaAwayEdgeHom p hpN true) x⟩⟩
  · rintro ⟨⟨γ, rfl⟩, γ', h⟩
    have : CharZero R :=
      charZero_localizationAway (Int.natCast_ne_zero.2 (NeZero.ne p)) R
    -- The lower left entry of `γ = A⁻¹ γ' A` is `p` times that of `γ'`.
    refine ⟨⟨γ, γ.property, mem_Gamma0_iff_dvd.2 ⟨(γ' : SL(2, ℤ)) 1 0, ?_⟩⟩, rfl⟩
    have h10 := congrArg (fun g : GammaOver N R => (g : SL(2, R)) 1 0) h
    simp only [gammaAwayVertexHom_true_apply] at h10
    refine Int.cast_injective (α := R) ?_
    simpa using h10.symm

/-- `Γ(N)` permutes the neighbours of the class of `ℤ_p²` transitively. -/
private theorem exists_ofGamma_smul_eq (hpN : p.Coprime N)
    {y z : LatticeClass ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])}
    (hy : (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (stdVertex p) y)
    (hz : (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (stdVertex p) z) :
    ∃ γ : Gamma N, SpecialLinearGroup.toLin'
      (gammaAwayToPadic N p R (GammaOver.ofGamma N R γ)) • y = z := by
  have hS : ((Gamma N).map (SpecialLinearGroup.map (Int.castRingHom ℤ_[p]))).map
      (SpecialLinearGroup.map (IsLocalRing.residue ℤ_[p])) = ⊤ := by
    refine eq_top_iff.2 fun A _ => ?_
    obtain ⟨γ, hγ, hA⟩ := exists_mem_Gamma_map_intCast_zmod_eq hpN
      (SpecialLinearGroup.map (PadicInt.residueField (p := p) : _ →+* ZMod p) A)
    refine ⟨_, ⟨γ, hγ, rfl⟩, Matrix.SpecialLinearGroup.ext _ _ fun i j =>
      (PadicInt.residueField (p := p)).injective ?_⟩
    simpa using congrArg (fun g : SL(2, ZMod p) => g i j) hA
  obtain ⟨_, ⟨γ, hγ, rfl⟩, h⟩ := exists_mem_smul_eq_of_adj_stdLattice hS hy hz
  exact ⟨⟨γ, hγ⟩, by rw [gammaAwayToPadic_ofGamma]; exact h⟩

/-! ### The amalgam -/

/-- **Principal-level Ihara theorem.** For a prime `p` not dividing `N`, the homomorphism
`Γ(N) ∗_{Γ(N) ∩ Γ₀(p)} Γ(N) → Γ_N(ℤ[1/p])` given by the inclusion on the first factor and by
`g ↦ A⁻¹ g A` on the second, for `A = diag(p, 1)`, is bijective. -/
theorem lift_gammaAwayVertexHom_bijective (hpN : p.Coprime N) :
    Function.Bijective (Monoid.PushoutI.lift (gammaAwayVertexHom N p R)
      ((GammaOver.ofGamma N R).comp (Subgroup.inclusion inf_le_left))
      (gammaAwayVertexHom_comp_gammaAwayEdgeHom p hpN)) := by
  have : CharZero R :=
    charZero_localizationAway (Int.natCast_ne_zero.2 (NeZero.ne p)) R
  have hinj := GammaOver.ofGamma_injective (N := N) (R := R)
  have hconj : Function.Injective (GammaOver.conjDiagonal (N := N) (awayUnit p R)) :=
    Function.LeftInverse.injective (GammaOver.conjDiagonal_inv_conjDiagonal _)
  refine (gammaAwayTree N p R).pushoutI_lift_bijective (gammaAwayEdge N p R) _ ?_
    (range_gammaAwayVertexHom hpN)
    (range_ofGamma_comp_inclusion_eq_stabilizer_gammaAwayEdge hpN) ?_ ?_
  · rintro (_ | _)
    exacts [hinj, hconj.comp hinj]
  · intro d hd
    have hd' : d.fst = stdVertex p := (gammaAwayTree_src d).symm.trans hd
    obtain ⟨γ, hγ⟩ := exists_ofGamma_smul_eq (R := R) hpN graph_adj_stdVertex (hd' ▸ d.adj)
    have hsrc : GammaOver.ofGamma N R γ ∈ stabilizer _ _ :=
      (range_gammaAwayVertexHom (R := R) hpN false).le ⟨γ, rfl⟩
    refine ⟨_, hsrc, (gammaAwayTree_smul_dart_eq_iff _ _ _).2 ⟨hsrc.trans hd.symm, ?_⟩⟩
    rw [gammaAwayTree_tgt_gammaAwayEdge, gammaAwayTree_smul_vertex]
    exact hγ.trans (gammaAwayTree_tgt d).symm
  · -- Conjugating by `diag(1, p)` reduces the target to the source.
    intro d hd
    set D := scaleSnd (padicUnit p)
    have hd' : d.fst = D • stdVertex p :=
      (gammaAwayTree_src d).symm.trans (hd.trans gammaAwayTree_tgt_gammaAwayEdge)
    have hadj {y : LatticeClass ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])}
        (hy : (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (D • stdVertex p) y) :
        (graph ℤ_[p] ℚ_[p] (Fin 2 → ℚ_[p])).Adj (stdVertex p) (D⁻¹ • y) := by
      rwa [← graph_adj_smul_iff D, smul_inv_smul]
    obtain ⟨γ, hγ⟩ := exists_ofGamma_smul_eq (R := R) hpN (hadj graph_adj_stdVertex.symm)
      (hadj (hd' ▸ d.adj))
    have htgt : gammaAwayVertexHom N p R true γ ∈ stabilizer _ _ :=
      (range_gammaAwayVertexHom (R := R) hpN true).le ⟨γ, rfl⟩
    refine ⟨_, htgt, (gammaAwayTree_smul_dart_eq_iff _ _ _).2 ⟨?_, ?_⟩⟩
    · rw [SerreGraph.src_rev, hd]
      exact htgt
    · have hmove : SpecialLinearGroup.toLin' (gammaAwayToPadic N p R
          (gammaAwayVertexHom N p R true γ)) • stdVertex p = d.snd := by
        rw [gammaAwayVertexHom_true_apply, toLin'_gammaAwayToPadic_conjDiagonal, mul_smul,
          mul_smul, hγ, smul_inv_smul]
      rw [SerreGraph.tgt_rev, gammaAwayTree_src_gammaAwayEdge, gammaAwayTree_smul_vertex]
      exact hmove.trans (gammaAwayTree_tgt d).symm

variable (R) in
/-- **`Γ_N(ℤ[1/p])` is an amalgam.** For a prime `p` not dividing `N` and `A = diag(p, 1)`, the
isomorphism `Γ(N) ∗_{Γ(N) ∩ Γ₀(p)} A⁻¹ Γ(N) A ≃ Γ_N(ℤ[1/p])`. The second factor is written as
`Γ(N)`, through `g ↦ A⁻¹ g A`. -/
noncomputable def gammaAwayAmalgamEquiv (hpN : p.Coprime N) :
    Monoid.PushoutI (gammaAwayEdgeHom hpN) ≃* GammaOver N R :=
  MulEquiv.ofBijective _ (lift_gammaAwayVertexHom_bijective hpN)

@[simp]
theorem gammaAwayAmalgamEquiv_of (hpN : p.Coprime N) (b : Bool) (γ : Gamma N) :
    gammaAwayAmalgamEquiv R hpN (Monoid.PushoutI.of b γ) = gammaAwayVertexHom N p R b γ :=
  Monoid.PushoutI.lift_of _ _ (gammaAwayVertexHom_comp_gammaAwayEdgeHom p hpN) γ

@[simp]
theorem gammaAwayAmalgamEquiv_base (hpN : p.Coprime N) (γ : ↥(Gamma N ⊓ Gamma0 p)) :
    gammaAwayAmalgamEquiv R hpN (Monoid.PushoutI.base _ γ) =
      GammaOver.ofGamma N R (Subgroup.inclusion inf_le_left γ) :=
  Monoid.PushoutI.lift_base _ _ (gammaAwayVertexHom_comp_gammaAwayEdgeHom p hpN) γ

/-- **An agreeing pair of characters descends to `Γ_N(ℤ[1/p])`.** Let `χ false` and `χ true` be
homomorphisms from `Γ(N)` to a monoid `M` such that `χ false g = χ true (A g A⁻¹)` for
`g ∈ Γ(N) ∩ Γ₀(p)`, where `A = diag(p, 1)`. Then there is a unique homomorphism `Γ_N(ℤ[1/p]) → M`
whose pullbacks along the inclusion of `Γ(N)` and along `g ↦ A⁻¹ g A` are `χ false` and
`χ true`. -/
theorem existsUnique_comp_gammaAwayVertexHom_eq (hpN : p.Coprime N) {M : Type*} [Monoid M]
    {χ : Bool → (Gamma N →* M)}
    (hχ : (χ false).comp (gammaAwayEdgeHom hpN false) =
      (χ true).comp (gammaAwayEdgeHom hpN true)) :
    ∃! ψ : GammaOver N R →* M, ∀ b, ψ.comp (gammaAwayVertexHom N p R b) = χ b :=
  Monoid.PushoutI.existsUnique_comp_eq_of_bijective_lift (lift_gammaAwayVertexHom_bijective hpN)
    (Bool.forall_bool.2 ⟨hχ, rfl⟩)

end Tree

end TauCeti
