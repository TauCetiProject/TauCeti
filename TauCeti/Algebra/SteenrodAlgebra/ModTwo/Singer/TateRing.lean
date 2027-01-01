/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Augmentation
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedRing.Bockstein
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.ModTwo
import TauCeti.Algebra.SteenrodAlgebra.CartanFormula
import TauCeti.Data.ZMod.Two

/-!
# Steenrod squares on the Tate cohomology of a group of order two

Let `G` be a group of order two. Its Tate cohomology ring `Ĥ*(G, 𝔽₂)` is the localization
`𝔽₂[x, x⁻¹]` of the cohomology ring `H*(BG, 𝔽₂) = 𝔽₂[x]`; the comparison with `BG` serves as
motivation and is not proved here. This file identifies the Tate cohomology ring with the
desuspension of the Singer construction `R₊(𝔽₂)`: the element `x^r ⊗ 1` of `R₊(𝔽₂)`, which has
degree `r + 1`, corresponds to the nonzero class of degree `r`.

Through this isomorphism the mod 2 Steenrod algebra acts on `Ĥ*(G, 𝔽₂)`, by
`Sq^s x^r = (r choose s) x^(r + s)` for all integers `r`. This is the usual action: the Cartan
formula holds, `Sq^1` is the Bockstein, and `Sq^r x = x²` and `Sq^s x = 0` for classes `x` of degree
`r ≥ 0` and `s > r`. The Cartan formula and the values on `Ĥ¹(G, 𝔽₂)` determine the action.

## Main definitions

* `TauCeti.SingerModule.ModTwo.tateRingEquiv`: the additive isomorphism `R₊(𝔽₂) ≃ Ĥ*(G, 𝔽₂)`.
* `TauCeti.TateCohomology.instModuleModTwoSteenrodAlgebra`: the action of the mod 2 Steenrod algebra
  on `Ĥ*(G, 𝔽₂)`.
* `TauCeti.SingerModule.ModTwo.tateRingLinearEquiv`: the isomorphism `R₊(𝔽₂) ≃ Ĥ*(G, 𝔽₂)` of
  modules over the mod 2 Steenrod algebra.

## Main results

* `TauCeti.TateCohomology.steenrodSq_smul_of`: the squares in coordinates.
* `TauCeti.TateCohomology.steenrodSq_smul_mul`: the Cartan formula.
* `TauCeti.TateCohomology.steenrodSq_one_smul`: `Sq^1` is the Bockstein.
* `TauCeti.TateCohomology.steenrodSq_smul_of_eq`, `TauCeti.TateCohomology.steenrodSq_smul_of_lt`:
  the action is unstable in nonnegative degrees.
* `TauCeti.TateCohomology.eq_steenrodSq_smul_of_cartan`: the Cartan formula and the values in degree
  one determine the squares.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies 50
  (1962), Chapter I.
-/

public section

noncomputable section

namespace TauCeti

open Finset ModTwoSteenrodAlgebra TauCeti.TateCohomology

variable {G : Type} [Group G] [Fintype G]

namespace SingerModule.ModTwo

/-- The additive isomorphism of `R₊(𝔽₂)` with the Tate cohomology ring
`Ĥ*(G, 𝔽₂) = 𝔽₂[x, x⁻¹]` of a group `G` of order two. It sends `x^r ⊗ a` to the class of degree
`r` with coordinate `a`. Hence it lowers degrees by one. -/
def tateRingEquiv (hG : Nat.card G = 2) : SingerModule (ZMod 2) ≃+ TateRing ℤ G (ZMod 2) :=
  directSumEquiv fun r ↦ (modTwoCoeff hG r).toAddEquiv

variable (hG : Nat.card G = 2)

@[simp]
theorem tateRingEquiv_single (r : ℤ) (a : ZMod 2) :
    tateRingEquiv hG (single r a) = TateRing.of r ((modTwoCoeff hG r).symm a) :=
  directSumEquiv_single _ r a

@[simp]
theorem tateRingEquiv_symm_of (r : ℤ) (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    (tateRingEquiv hG).symm (TateRing.of r x) = single r (modTwoCoeff hG r x) := by
  simp [AddEquiv.symm_apply_eq]

/-- The product of the Tate cohomology ring in terms of the Singer construction:
`x^q x^r = x^(q + r)`. -/
private theorem tateRingEquiv_single_mul (q r : ℤ) (a b : ZMod 2) :
    tateRingEquiv hG (single q a) * tateRingEquiv hG (single r b) =
      tateRingEquiv hG (single (q + r) (a * b)) := by
  simp

/-- The squares on `R₊(𝔽₂)`: `Sq^s x^r = (r choose s) x^(r + s)`. -/
private theorem steenrodSq_smul_single_zmod (s : ℕ) (r : ℤ) (a : ZMod 2) :
    steenrodSq s • single r a = Ring.choose r s • single (r + s) a :=
  steenrodSq_smul_single_of_forall (fun _ hi ↦ steenrodSq_smul_zmod hi.ne' a) s r

end SingerModule.ModTwo

open SingerModule SingerModule.ModTwo

namespace TateCohomology

/-- The action of the mod 2 Steenrod algebra on the Tate cohomology ring `Ĥ*(G, 𝔽₂) = 𝔽₂[x, x⁻¹]`
of a group of order two. It is given by `TauCeti.TateCohomology.steenrodSq_smul_of`, and it is
characterized by `TauCeti.TateCohomology.eq_steenrodSq_smul_of_cartan`. -/
@[no_expose] instance instModuleModTwoSteenrodAlgebra [hG : Fact (Nat.card G = 2)] :
    Module ModTwoSteenrodAlgebra (TateRing ℤ G (ZMod 2)) :=
  (tateRingEquiv hG.out).symm.module ModTwoSteenrodAlgebra

/-- The nonzero class of degree `r`, the power `x^r` of the class of degree one. -/
private def monomial (hG : Nat.card G = 2) (r : ℤ) : TateRing ℤ G (ZMod 2) :=
  TateRing.of r ((modTwoCoeff hG r).symm 1)

private theorem monomial_mul (hG : Nat.card G = 2) (q r : ℤ) :
    monomial hG q * monomial hG r = monomial hG (q + r) := by
  simp [monomial]

private theorem monomial_zero (hG : Nat.card G = 2) : monomial hG 0 = 1 := by
  simp only [monomial, ← modTwoCoeff_trivialOne hG, LinearEquiv.symm_apply_apply,
    TateRing.of_trivialOne]

/-- The class of degree one and its inverse generate the Tate cohomology ring. -/
private theorem closure_monomial_eq_top (hG : Nat.card G = 2) :
    Subring.closure {monomial hG (-1), monomial hG 1} = ⊤ := by
  have h₁ : monomial hG 1 ∈ Subring.closure {monomial hG (-1), monomial hG 1} :=
    Subring.subset_closure (by simp)
  have h₂ : monomial hG (-1) ∈ Subring.closure {monomial hG (-1), monomial hG 1} :=
    Subring.subset_closure (by simp)
  have h (r : ℤ) : monomial hG r ∈ Subring.closure {monomial hG (-1), monomial hG 1} := by
    induction r using Int.induction_on with
    | zero =>
      rw [monomial_zero]
      exact one_mem _
    | succ r ih =>
      rw [← monomial_mul]
      exact mul_mem ih h₁
    | pred r ih =>
      rw [sub_eq_add_neg, ← monomial_mul]
      exact mul_mem ih h₂
  refine (Subring.eq_top_iff' _).2 fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | of r x =>
    obtain ⟨a, rfl⟩ := (modTwoCoeff hG r).symm.surjective x
    obtain rfl | rfl := ZMod.eq_zero_or_eq_one a
    · simp
    · exact h r

end TateCohomology

variable [hG : Fact (Nat.card G = 2)]

variable (G) in
/-- **The Singer construction `R₊(𝔽₂)` is the suspension of `Ĥ*(G, 𝔽₂) = 𝔽₂[x, x⁻¹]`**, for a group
`G` of order two, as a module over the mod 2 Steenrod algebra. The suspension is not visible in the
action of the squares; it is the shift of degrees by one. -/
def SingerModule.ModTwo.tateRingLinearEquiv :
    SingerModule (ZMod 2) ≃ₗ[ModTwoSteenrodAlgebra] TateRing ℤ G (ZMod 2) :=
  ((tateRingEquiv hG.out).symm.linearEquiv ModTwoSteenrodAlgebra).symm

@[simp]
theorem SingerModule.ModTwo.tateRingLinearEquiv_apply (v : SingerModule (ZMod 2)) :
    tateRingLinearEquiv G v = tateRingEquiv hG.out v :=
  (rfl)

namespace TateCohomology

private theorem steenrodSq_smul_tateRingEquiv (s : ℕ) (v : SingerModule (ZMod 2)) :
    steenrodSq s • tateRingEquiv (G := G) hG.out v = tateRingEquiv hG.out (steenrodSq s • v) := by
  rw [← tateRingLinearEquiv_apply, ← tateRingLinearEquiv_apply, map_smul]

/-- **The Steenrod squares on `Ĥ*(G, 𝔽₂) = 𝔽₂[x, x⁻¹]`** are given by
`Sq^s x^r = (r choose s) x^(r + s)`, where `r` is any integer. -/
theorem steenrodSq_smul_of (s : ℕ) {r : ℤ} (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    steenrodSq s • TateRing.of r x = Ring.choose r s •
      TateRing.of (r + s) ((modTwoCoeff hG.out (r + s)).symm (modTwoCoeff hG.out r x)) := by
  have h := steenrodSq_smul_tateRingEquiv (G := G) s (single r (modTwoCoeff hG.out r x))
  rwa [steenrodSq_smul_single_zmod, map_zsmul, tateRingEquiv_single, tateRingEquiv_single,
    LinearEquiv.symm_apply_apply] at h

/-- **The Cartan formula** for the Steenrod squares on `Ĥ*(G, 𝔽₂)`. -/
theorem steenrodSq_smul_mul (s : ℕ) (x y : TateRing ℤ G (ZMod 2)) :
    steenrodSq s • (x * y) =
      ∑ ij ∈ antidiagonal s, (steenrodSq ij.1 • x) * (steenrodSq ij.2 • y) := by
  obtain ⟨v, rfl⟩ := (tateRingEquiv hG.out).surjective x
  obtain ⟨w, rfl⟩ := (tateRingEquiv hG.out).surjective y
  induction v using SingerModule.induction with
  | zero => simp
  | add v v' hv hv' => simp only [map_add, add_mul, smul_add, sum_add_distrib, hv, hv']
  | single q a =>
    induction w using SingerModule.induction with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, mul_add, smul_add, sum_add_distrib, hw, hw']
    | single r b =>
      rw [tateRingEquiv_single_mul, steenrodSq_smul_tateRingEquiv, steenrodSq_smul_single_zmod,
        map_zsmul, Ring.add_choose_eq s (Commute.all q r), sum_smul]
      refine sum_congr rfl fun ij hij ↦ ?_
      rw [steenrodSq_smul_tateRingEquiv, steenrodSq_smul_tateRingEquiv, steenrodSq_smul_single_zmod,
        steenrodSq_smul_single_zmod, map_zsmul, map_zsmul, smul_mul_smul_comm,
        tateRingEquiv_single_mul, ← mem_antidiagonal.1 hij,
        show q + r + (ij.1 + ij.2 : ℕ) = q + ij.1 + (r + ij.2) by push_cast; ring]

/-- **The square `Sq^1` on `Ĥ*(G, 𝔽₂)` is the Bockstein** of `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`. -/
@[simp]
theorem steenrodSq_one_smul (x : TateRing ℤ G (ZMod 2)) :
    steenrodSq 1 • x = TateRing.bockstein G 2 x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy]
  | of r x =>
    rw [steenrodSq_smul_of, TateRing.bockstein_of, Ring.choose_one_right, ← map_zsmul,
      ← map_zsmul, Nat.cast_one]
    congr 1
    rw [LinearEquiv.symm_apply_eq, modTwoCoeff_bockstein]
    split_ifs with hr
    · rw [zsmul_eq_mul, (ZMod.intCast_eq_one_iff_odd).2 hr, one_mul]
    · rw [zsmul_eq_mul, (ZMod.intCast_eq_zero_iff_even).2 (Int.not_odd_iff_even.1 hr), zero_mul]

/-- On classes of degree `s ≥ 0` of `Ĥ*(G, 𝔽₂)` the square `Sq^s` is the cup square. -/
theorem steenrodSq_smul_of_eq {s : ℕ} {r : ℤ} (h : r = s)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) :
    steenrodSq s • TateRing.of r x = TateRing.of r x ^ 2 := by
  subst h
  obtain ⟨a, rfl⟩ := (modTwoCoeff hG.out s).symm.surjective x
  have h : a * a = a := by revert a; decide
  rw [steenrodSq_smul_of, Ring.choose_natCast, Nat.choose_self, pow_two, TateRing.of_mul_of,
    cupMul_modTwoCoeff_symm, h]
  simp

/-- The square `Sq^s` vanishes on classes of degree `r` of `Ĥ*(G, 𝔽₂)` if `0 ≤ r < s`. -/
theorem steenrodSq_smul_of_lt {s : ℕ} {r : ℤ} (h₀ : 0 ≤ r) (h : r < s)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod 2)) r) : steenrodSq s • TateRing.of r x = 0 := by
  lift r to ℕ using h₀
  rw [steenrodSq_smul_of, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by exact_mod_cast h)]
  simp

/-- **The Cartan formula and the values on `Ĥ¹(G, 𝔽₂)` determine the Steenrod squares on
`Ĥ*(G, 𝔽₂)`.** Let `T i` be additive operators which satisfy the Cartan formula, such that on
classes `x` of degree one `T 0 x = x`, `T 1 x = x²` and `T i x = 0` for `i > 1`. Then `T i` is
`Sq^i`. -/
theorem eq_steenrodSq_smul_of_cartan (T : ℕ → TateRing ℤ G (ZMod 2) →+ TateRing ℤ G (ZMod 2))
    (hT : ∀ s x y, T s (x * y) = ∑ ij ∈ antidiagonal s, T ij.1 x * T ij.2 y)
    (hT₀ : ∀ x, T 0 (TateRing.of 1 x) = TateRing.of 1 x)
    (hT₁ : ∀ x, T 1 (TateRing.of 1 x) = TateRing.of 1 x ^ 2)
    (hT₂ : ∀ i, 1 < i → ∀ x, T i (TateRing.of 1 x) = 0) (s : ℕ) (x : TateRing ℤ G (ZMod 2)) :
    T s x = steenrodSq s • x := by
  let Q (i : ℕ) : TateRing ℤ G (ZMod 2) →+ TateRing ℤ G (ZMod 2) :=
    DistribSMul.toAddMonoidHom _ (steenrodSq i)
  let u : (TateRing ℤ G (ZMod 2))ˣ :=
    ⟨monomial hG.out 1, monomial hG.out (-1),
      by rw [monomial_mul, add_neg_cancel, monomial_zero],
      by rw [monomial_mul, neg_add_cancel, monomial_zero]⟩
  have hu (i : ℕ) : T i u = Q i u := by
    -- By definition, `u` is the class of degree one with coordinate `1`.
    change T i (TateRing.of 1 _) = steenrodSq i • TateRing.of 1 _
    obtain _ | _ | i := i
    · rw [hT₀, steenrodSq_zero, one_smul]
    · rw [zero_add, hT₁, steenrodSq_smul_of_eq (by simp)]
    · rw [hT₂ _ (by lia), steenrodSq_smul_of_lt zero_le_one (by push_cast; lia)]
  have h : T s = Q s := eq_of_cartan_of_closure_eq_top hT
    (fun s x y ↦ by simp [Q, steenrodSq_smul_mul]) (u := u)
    (Set.mem_singleton _) (closure_monomial_eq_top hG.out) (by rintro _ rfl; exact hu) s
  exact DFunLike.congr_fun h x

end TateCohomology

end TauCeti
