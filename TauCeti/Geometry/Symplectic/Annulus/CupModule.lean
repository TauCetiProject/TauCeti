/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Circle
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Commutativity
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cube
public import TauCeti.Geometry.Symplectic.Annulus.PairDeformation

/-!
# The shifted cup module of the closing block of a chain of twist maps

Let `F_0, …, F_(n-1)` be maps of the strip `ℝ × [0, 1]` commuting with the deck translation, with
first components strictly increasing in the position, strictly increasing in the momentum for the
positive factors `k ∈ P` and strictly decreasing for the negative ones, such that the composite
chain displaces the lower boundary line to the left and the upper one to the right. Their
*closing block* is the zero level set `B ⊆ ((ℝ / ℤ) × [0, 1]^(n ∖ P)) × [0, 1]^P` of the closing
defect (`TauCeti.cubeLevelSet (TauCeti.annulusClosingDefect F n P)`), the configurations
`(x, v, u)` whose broken orbit closes up, and its *exit set* is the subset
`L = π⁻¹((ℝ / ℤ) × ∂[0, 1]^(n ∖ P))` where some negative momentum lies on a boundary line, for the
projection `π (x, v, u) = (x, v)`. Write `K` for the number of negative factors and
`α : B → ℝ / ℤ`, `(x, v, u) ↦ x`, for the circle coordinate.

The closing block is fibre homotopy equivalent to `(ℝ / ℤ) × [0, 1]^(n ∖ P)` over it
(`TauCeti.annulusClosingBlockFiberHomotopyEquiv`), so the pair `(B, L)` is homotopy equivalent to
the cube pair `(S¹ × [0, 1]^K, S¹ × ∂[0, 1]^K)`. Transporting the class of the cube pair along
this equivalence
(`TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_preimage_cubeBoundary`) gives
the **shifted cup module** of the closing block: a class `u ∈ H^K(B, L; Λ)` of Alexander–Spanier
cohomology such that in every degree `j` both

`Hʲ(ℝ / ℤ; Λ) → H^{j+K}(B, L; Λ)`, `v ↦ α^* v ⌣ u`, and
`Hʲ(B; Λ) → H^{j+K}(B, L; Λ)`, `w ↦ w ⌣ u`

are bijective (`TauCeti.exists_bijective_relativeCohomologyCup_annulusClosingBlock`). Moreover
`α` has a continuous section, through the diagonal roots at any fixed negative momenta, so its
angle class in `H¹(B; ℝ)` is nonzero
(`TauCeti.angleClass_fst_comp_cubeLevelSetProj_annulusClosingDefect_ne_zero`).

The exit set is essential. Without it the closing block simply has the cohomology of the circle
(`TauCeti.bijective_cohomologyMap_fst_comp_cubeLevelSetProj_annulusClosingDefect`), so
`Hᵐ(B; Λ) = 0` for `m ≥ 2`
(`TauCeti.subsingleton_cohomology_cubeLevelSet_annulusClosingDefect`). Hence, when `K ≥ 1`, no
class `u ∈ H^K(B, ∅; Λ)` makes `v ↦ α^* v ⌣ u` injective on `H¹(ℝ / ℤ; Λ) ≅ Λ`
(`TauCeti.not_injective_relativeCohomologyCup_empty_annulusClosingBlock`): the pair `(B, ∅)` of a
block that a flow enters through every face has no shifted cup module.

These are the cohomological inputs of the cup-length count of rest points of a gradient-like flow
in an isolating block (`Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`):
injectivity of cup product with `u` on the cohomology of the block, and a map of the block to a
circle with nonzero angle class. In the generating-function proof of the Poincaré–Birkhoff
theorem the flow is the cut-off negative gradient flow of the discrete action, and the two rest
points are two fixed points of the composite twist map.

The cup products above take the pullback class on the left, `α^* v ⌣ u`; this is the order of the
cube-pair class and of the cup-length count. For commutative coefficients the other order differs
by the Koszul sign, `u ⌣ α^* v = (-1)^(jK) α^* v ⌣ u`
(`TauCeti.AlexanderSpanier.relativeCohomologyCupRight_comm`), so `v ↦ u ⌣ α^* v` is bijective too
(`TauCeti.exists_bijective_relativeCohomologyCupRight_annulusClosingBlock`).

## Main results

* `TauCeti.exists_bijective_relativeCohomologyCup_annulusClosingBlock`: the shifted cup module of
  the closing block.
* `TauCeti.exists_bijective_relativeCohomologyCupRight_annulusClosingBlock`: the same, with the
  relative class on the left, for commutative coefficients.
* `TauCeti.bijective_cohomologyMap_fst_comp_cubeLevelSetProj_annulusClosingDefect`,
  `TauCeti.subsingleton_cohomology_cubeLevelSet_annulusClosingDefect`: the closing block has the
  cohomology of the circle.
* `TauCeti.not_injective_relativeCohomologyCup_empty_annulusClosingBlock`: relative to the empty
  set instead of the exit set, cup product with no class is injective on `H¹(ℝ / ℤ; Λ)`.
* `TauCeti.angleClass_fst_comp_cubeLevelSetProj_annulusClosingDefect_ne_zero`: the circle
  coordinate of the closing block has nonzero angle class.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6.
-/

public noncomputable section

open Set unitInterval

namespace TauCeti

open AlexanderSpanier

variable {F : ℕ → ℝ × ℝ → ℝ × ℝ} {n : ℕ} {P : Set ℕ} [DecidablePred (· ∈ P)]

/-- **The shifted cup module of the closing block.** Under the hypotheses of the deformation of the
closing block `B` onto its circle of diagonal roots, with `K` negative factors, there is a class
`u ∈ H^K(B, L; Λ)` relative to the exit set `L = π⁻¹((ℝ / ℤ) × ∂[0, 1]^(n ∖ P))` such that, in
every degree `j`, cup product with `u` is bijective both from the pullbacks along the circle
coordinate `α (x, v, u) = x`,

`Hʲ(ℝ / ℤ; Λ) → H^{j+K}(B, L; Λ)`, `v ↦ α^* v ⌣ u`,

and from all of `Hʲ(B; Λ)`. -/
theorem exists_bijective_relativeCohomologyCup_annulusClosingBlock {R : Type*} [CommRing R]
    {Λ : Type*} [Ring Λ] [Algebra R Λ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1) :
    ∃ u : relativeCohomology R Λ
        (cubeLevelSetProj (annulusClosingDefect F n P) ⁻¹' (univ ×ˢ Cube.boundary _))
        (Fintype.card {i : Fin n // (i : ℕ) ∉ P}),
      ∀ j, Function.Bijective (fun v : cohomology R (AddCircle (1 : ℝ)) Λ j ↦
          relativeCohomologyCup R Λ _ j (Fintype.card {i : Fin n // (i : ℕ) ∉ P})
            (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl ((cohomologyMap R Λ
              (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) j).hom v)
            u) ∧
        Function.Bijective fun w : cohomology R (cubeLevelSet (annulusClosingDefect F n P)) Λ j ↦
          relativeCohomologyCup R Λ _ j (Fintype.card {i : Fin n // (i : ℕ) ∉ P})
            (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl w u := by
  -- The closing block is closed in the compact space of all configurations.
  have hB : cubeLevelSet (annulusClosingDefect F n P) =
      {q | Function.uncurry (annulusClosingDefect F n P) q = 0} :=
    Set.ext fun _ ↦ mem_cubeLevelSet
  have : CompactSpace (cubeLevelSet (annulusClosingDefect F n P)) := by
    rw [← isCompact_iff_compactSpace, hB]
    exact (isClosed_eq (continuous_uncurry_annulusClosingDefect hc hF) continuous_const).isCompact
  exact exists_bijective_relativeCohomologyCup_preimage_cubeBoundary
    (annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁)

/-- **The shifted cup module of the closing block, with the relative class on the left.** Under
the hypotheses of `exists_bijective_relativeCohomologyCup_annulusClosingBlock` and for commutative
coefficients, there is a class `u ∈ H^K(B, L; Λ)` such that, in every degree `j`, cup product with
`u` on the left of the pullbacks along the circle coordinate `α (x, v, u) = x`,

`Hʲ(ℝ / ℤ; Λ) → H^{j+K}(B, L; Λ)`, `v ↦ u ⌣ α^* v`,

is bijective. This is deduced from `exists_bijective_relativeCohomologyCup_annulusClosingBlock`
by graded commutativity, `u ⌣ α^* v = (-1)^(jK) α^* v ⌣ u`; the statement itself does not
identify the two existential classes. -/
theorem exists_bijective_relativeCohomologyCupRight_annulusClosingBlock {R : Type*} [CommRing R]
    {Λ : Type*} [CommRing Λ] [Algebra R Λ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1) :
    ∃ u : relativeCohomology R Λ
        (cubeLevelSetProj (annulusClosingDefect F n P) ⁻¹' (univ ×ˢ Cube.boundary _))
        (Fintype.card {i : Fin n // (i : ℕ) ∉ P}),
      ∀ j, Function.Bijective fun v : cohomology R (AddCircle (1 : ℝ)) Λ j ↦
        relativeCohomologyCupRight R Λ _ (Fintype.card {i : Fin n // (i : ℕ) ∉ P}) j
          (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) (add_comm _ _) u
          ((cohomologyMap R Λ
            (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) j).hom v) := by
  obtain ⟨u, hu⟩ := exists_bijective_relativeCohomologyCup_annulusClosingBlock (R := R) (Λ := Λ)
    hc hF hx hP hN h₀ h₁
  refine ⟨u, fun j ↦ ?_⟩
  -- Multiplication by the Koszul sign `(-1)^(jK)` is an involution.
  have hsign : Function.Bijective fun x : relativeCohomology R Λ
      (cubeLevelSetProj (annulusClosingDefect F n P) ⁻¹' (univ ×ˢ Cube.boundary _))
      (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) ↦
        (-1 : ℤ) ^ (j * Fintype.card {i : Fin n // (i : ℕ) ∉ P}) • x :=
    Function.Involutive.bijective fun x ↦ by
      rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  convert hsign.comp (hu j).1 using 1
  funext v
  exact relativeCohomologyCupRight_comm _ rfl _ _ u

/-- **The closing block has the cohomology of the circle.** Under the hypotheses of the
deformation of the closing block `B` onto its circle of diagonal roots, pullback along the circle
coordinate `α (x, v, u) = x` is bijective in every degree `j`:

`Hʲ(ℝ / ℤ; M) ≅ Hʲ(B; M)`, `v ↦ α^* v`. -/
theorem bijective_cohomologyMap_fst_comp_cubeLevelSetProj_annulusClosingDefect (R : Type*)
    [Ring R] (M : Type*) [AddCommGroup M] [Module R M]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1)
    (j : ℕ) :
    Function.Bijective (cohomologyMap R M
      (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) j).hom := by
  have := isCompact_iff_compactSpace.1 <|
    isCompact_cubeLevelSet (continuous_uncurry_annulusClosingDefect (P := P) hc hF)
  exact bijective_cohomologyMap_fst_comp_of_fiberHomotopyEquiv R M
    (annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁) j

/-- **The cohomology of the closing block vanishes above degree one.** Under the hypotheses of
the deformation of the closing block `B` onto its circle of diagonal roots, `Hᵐ(B; Λ) = 0` for
`m ≥ 2`, as for the circle. -/
theorem subsingleton_cohomology_cubeLevelSet_annulusClosingDefect (R : Type*) [CommRing R]
    (Λ : Type*) [Ring Λ] [Algebra R Λ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1)
    {m : ℕ} (hm : 2 ≤ m) :
    Subsingleton (cohomology R (cubeLevelSet (annulusClosingDefect F n P)) Λ m) := by
  have := subsingleton_cohomology_addCircle (p := 1) R Λ hm
  exact (Equiv.ofBijective _
    (bijective_cohomologyMap_fst_comp_cubeLevelSetProj_annulusClosingDefect R Λ hc hF hx hP hN
      h₀ h₁ m)).symm.subsingleton

/-- **Without its exit set the closing block has no shifted cup module.** Under the hypotheses
of `TauCeti.exists_bijective_relativeCohomologyCup_annulusClosingBlock`, let the chain have
`K ≥ 1` negative factors and let `Λ` be nontrivial. Relative to the empty set instead of the exit
set `L`, cup product with any class `u ∈ H^K(B, ∅; Λ)` of the pullbacks along the circle
coordinate `α (x, v, u) = x` is not injective in degree one:

`H¹(ℝ / ℤ; Λ) → H^{1+K}(B, ∅; Λ)`, `v ↦ α^* v ⌣ u`.

Indeed `H¹(ℝ / ℤ; Λ) ≅ Λ` is nontrivial, while `H^{1+K}(B, ∅; Λ) ≅ H^{1+K}(B; Λ)` vanishes, as
the closing block has the cohomology of the circle. So the shifted cup module of the closing block
is a property of the pair `(B, L)`: it fails for an isolating block with empty exit set, such as
the block of a flow entering it through every face. -/
theorem not_injective_relativeCohomologyCup_empty_annulusClosingBlock (R : Type*) [CommRing R]
    {Λ : Type*} [Ring Λ] [Algebra R Λ] [Nontrivial Λ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1)
    (hK : 1 ≤ Fintype.card {i : Fin n // (i : ℕ) ∉ P})
    (u : relativeCohomology R Λ (∅ : Set (cubeLevelSet (annulusClosingDefect F n P)))
      (Fintype.card {i : Fin n // (i : ℕ) ∉ P})) :
    ¬ Function.Injective fun v : cohomology R (AddCircle (1 : ℝ)) Λ 1 ↦
      relativeCohomologyCup R Λ _ 1 (Fintype.card {i : Fin n // (i : ℕ) ∉ P})
        (1 + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl ((cohomologyMap R Λ
          (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) 1).hom v) u := by
  intro hinj
  -- The target `H^{1+K}(B, ∅; Λ) ≅ H^{1+K}(B; Λ)` vanishes.
  have := subsingleton_cohomology_cubeLevelSet_annulusClosingDefect R Λ hc hF hx hP hN h₀ h₁
    (m := 1 + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) (by omega)
  have := (Equiv.ofBijective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso
    (relativeCohomologyMap R Λ (∅ : Set (cubeLevelSet (annulusClosingDefect F n P)))
      (1 + Fintype.card {i : Fin n // (i : ℕ) ∉ P})))).subsingleton
  -- The source `H¹(ℝ / ℤ; Λ) ≅ Λ` does not.
  have : Nontrivial (cohomology R (AddCircle (1 : ℝ)) Λ 1) :=
    (nonempty_linearEquiv_cohomology_one_addCircle R Λ).some.symm.toEquiv.nontrivial
  exact not_subsingleton _ hinj.subsingleton

/-- **The circle coordinate of the closing block has nonzero angle class.** Under the hypotheses
of the deformation of the closing block onto its circle of diagonal roots, the map
`(x, v, u) ↦ x` from the closing block to `ℝ / ℤ` has a continuous section, through the diagonal
roots at the negative momenta `v = 0`, so its class in `H¹(B; ℝ)` is nonzero. -/
theorem angleClass_fst_comp_cubeLevelSetProj_annulusClosingDefect_ne_zero (R : Type*) [Ring R]
    [Module R ℝ]
    (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
    (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
    (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1) :
    angleClass R (ContinuousMap.fst.comp (cubeLevelSetProj (annulusClosingDefect F n P))) ≠ 0 := by
  set Φ := annulusClosingBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁
  refine angleClass_ne_zero_of_comp_eq_id R
    (s := Φ.invFun.comp ⟨fun x ↦ (x, 0), by fun_prop⟩)
    (ContinuousMap.ext fun x ↦ congrArg Prod.fst (DFunLike.congr_fun Φ.comp_invFun (x, 0)))

end TauCeti
