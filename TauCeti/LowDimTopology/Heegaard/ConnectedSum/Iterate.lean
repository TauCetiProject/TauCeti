/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Pi
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Flavor
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Homology

/-!
# The flavored homology and the Maslov gradings of `Y # #ᵏ (S¹ × S²)`

The `k`-fold connected sum `Y # (S¹ × S²) # ⋯ # (S¹ × S²)` of a pointed Heegaard diagram with the
genus-one diagram of `S¹ × S²`, each sum taken in the old region `r₀`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere`), has the generators `(x, ε)` of a
generator `x` of the original diagram and a choice `ε : Fin k → Fin 2` of one of the two new points
`p = 0` and `q = 1` on each new `α`-curve
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereGeneratorEquiv`), and its minus
coefficient from `(x, ε)` to `(y, δ)` is that of the original diagram from `x` to `y` when
`ε = δ`, and zero otherwise
(`TauCeti.HeegaardRegionSystem.minusCoefficient_iterateSumCircleTimesSphere`). This file draws the
consequences for the flavored complexes, their homology and their gradings, extending those of a
single connected sum in `TauCeti.LowDimTopology.Heegaard.ConnectedSum.Flavor` to `k` of them.

* **The chains.** Splitting a chain of the `k`-fold sum into its components at the generators
  `(x, ε)`, one for each `ε`
  (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereChainPiEquiv`), identifies the chains
  of `CF⁻` and `CF^∞` with `2 ^ k` copies of those of `Y`, and the minus and infinity
  differentials with those of `Y` on each copy
  (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereChainPiEquiv_comp_minusDifferential`,
  `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereChainPiEquiv_comp_infinityDifferential`).
  The splitting of `CF^∞` carries `CF⁻` onto the copies of `CF⁻(Y)`, so it descends to `CF⁺`
  (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSpherePlusChainPiEquiv`), intertwining the
  plus differentials.
* **The homology.** When the minus differential of `Y` squares to zero, these splittings induce
  isomorphisms of `(ZMod 2)[X]`-modules, with `X` acting as `U`,
  `HF°(Y # #ᵏ (S¹ × S²)) ≅ ((Fin k → Fin 2) → HF°(Y))` for `° = -, ∞, +`
  (`TauCeti.HeegaardRegionSystem.minusHomologyIterateSumCircleTimesSphereEquiv`,
  `TauCeti.HeegaardRegionSystem.infinityHomologyIterateSumCircleTimesSphereEquiv`,
  `TauCeti.HeegaardRegionSystem.plusHomologyIterateSumCircleTimesSphereEquiv`). This is
  `HF°(Y) ⊗ W^{⊗ k}`, with `W = 𝔽₂ × 𝔽₂` spanned by `p` and `q`.
* **The Maslov gradings.** The Maslov gradings of the `k`-fold sum are exactly the gradings
  `(x, ε) ↦ gr(x) - ∑ᵢ ε i` (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereGrading`)
  for the Maslov gradings `gr` of `Y`
  (`TauCeti.HeegaardRegionSystem.isMaslovGrading_iterateSumCircleTimesSphere_iff_exists`). So the
  chain splittings have degree zero when the copy of `CF°(Y)` at `ε` is shifted down by the
  number of `i` with `ε i = 1`
  (`isHomogeneous_iterateSumCircleTimesSphereChainPiEquiv_minusGrading`,
  `isHomogeneous_iterateSumCircleTimesSphereChainPiEquiv_infinityGrading`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_iterateSumCircleTimesSpherePlusChainPiEquiv`). For
  the genus-one diagram of `S³` (`p = 1`), the Maslov gradings of the generators `(x, ε)` of
  `#ᵏ (S¹ × S²)` place `(x, ε)` exactly `∑ᵢ ε i` degrees below `(x, 0)`
  (`TauCeti.HeegaardRegionSystem.isMaslovGrading_iterateSumCircleTimesSphere_lensSpace_iff`): the
  relative degrees of the exterior algebra `Λ^* H¹(#ᵏ (S¹ × S²))` on `k` generators. The
  homology `HF°(#ᵏ (S¹ × S²))` is then given by the homology equivalences above at the diagram
  `lensSpace 1 q r`.

As in `TauCeti.LowDimTopology.Heegaard.MinusDifferential`, these are counts of domains rather than
of holomorphic disks.

## Main definitions

* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereChainPiEquiv`,
  `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSpherePlusChainPiEquiv`: the splittings of
  the chains of the `k`-fold connected sum and of the chain group of its `CF⁺`.
* `TauCeti.HeegaardRegionSystem.minusHomologyIterateSumCircleTimesSphereEquiv`,
  `TauCeti.HeegaardRegionSystem.infinityHomologyIterateSumCircleTimesSphereEquiv`,
  `TauCeti.HeegaardRegionSystem.plusHomologyIterateSumCircleTimesSphereEquiv`: the induced
  isomorphisms `HF°(Y # #ᵏ (S¹ × S²)) ≅ ((Fin k → Fin 2) → HF°(Y))`.
* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereGrading`: the grading
  `(x, ε) ↦ gr(x) - ∑ᵢ ε i` of the `k`-fold connected sum.

## Main results

* `TauCeti.HeegaardRegionSystem.isMaslovGrading_iterateSumCircleTimesSphere_iff_exists`: the
  Maslov gradings of the `k`-fold connected sum.
* `TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.iterateSumCircleTimesSphere`: the grading
  `(x, ε) ↦ gr(x) - ∑ᵢ ε i` is a Maslov grading modulo `Λ` when `gr` is one.
* `isHomogeneous_iterateSumCircleTimesSphereChainPiEquiv_minusGrading`,
  `isHomogeneous_iterateSumCircleTimesSphereChainPiEquiv_infinityGrading`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_iterateSumCircleTimesSpherePlusChainPiEquiv`: the
  splittings have degree zero, with the copy at `ε` shifted by `∑ᵢ ε i`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes `CF^∞`, `CF⁻`,
  `CF⁺` and their grading).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202) (the connected sum formulas and
  `HF⁺(#ᵏ (S¹ × S²))`, §3.1).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-! ### Maslov gradings -/

section MaslovGrading

variable (r₀ : Region)

/-- The grading of the generators of the `k`-fold connected sum with `S¹ × S²` obtained from a
grading `gr` of the original generators: the generator `(x, ε)` has degree `gr(x) - ∑ᵢ ε i`, so each
new point `p = 0` keeps the degree and each new point `q = 1` lowers it by one. It is the `k`-fold
iterate of `TauCeti.HeegaardRegionSystem.addBasepointGrading`
(`TauCeti.HeegaardRegionSystem.addBasepointGrading_iterateSumCircleTimesSphereGrading`), and the
Maslov gradings of the `k`-fold connected sum are exactly these gradings for the Maslov gradings of
the original diagram
(`TauCeti.HeegaardRegionSystem.isMaslovGrading_iterateSumCircleTimesSphere_iff_exists`). -/
noncomputable def iterateSumCircleTimesSphereGrading (gr : H.Generator → ℚ) (k : ℕ) :
    (H.iterateSumCircleTimesSphere r₀ k).Generator → ℚ :=
  fun g => gr ((H.iterateSumCircleTimesSphereGeneratorEquiv r₀ k).symm g).1 -
    ∑ i, (((H.iterateSumCircleTimesSphereGeneratorEquiv r₀ k).symm g).2 i : ℚ)

/-- The generator `(x, ε)` has degree `gr(x) - ∑ᵢ ε i`. -/
@[simp]
theorem iterateSumCircleTimesSphereGrading_generator (gr : H.Generator → ℚ) (k : ℕ)
    (x : H.Generator) (ε : Fin k → Fin 2) :
    H.iterateSumCircleTimesSphereGrading r₀ gr k (H.iterateSumCircleTimesSphereGenerator r₀ x k ε) =
      gr x - ∑ i, (ε i : ℚ) := by
  simp [iterateSumCircleTimesSphereGrading]

/-- On the `0`-fold connected sum, the original diagram, the grading is the original one. -/
@[simp]
theorem iterateSumCircleTimesSphereGrading_zero (gr : H.Generator → ℚ) :
    H.iterateSumCircleTimesSphereGrading r₀ gr 0 = gr :=
  funext fun g => by
    obtain ⟨⟨x, ε⟩, rfl⟩ := (H.iterateSumCircleTimesSphereGeneratorEquiv r₀ 0).surjective g
    rw [iterateSumCircleTimesSphereGeneratorEquiv_apply,
      iterateSumCircleTimesSphereGrading_generator, iterateSumCircleTimesSphereGenerator_zero,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero]

/-- The grading of the `(k + 1)`-fold connected sum is obtained from that of the `k`-fold one by
the grading `(g, i) ↦ gr(g) - i` of a single connected sum. -/
theorem addBasepointGrading_iterateSumCircleTimesSphereGrading (gr : H.Generator → ℚ) (k : ℕ) :
    (H.iterateSumCircleTimesSphere r₀ k).addBasepointGrading (IteratedSum.inl r₀ k)
        (H.iterateSumCircleTimesSphereGrading r₀ gr k) =
      H.iterateSumCircleTimesSphereGrading r₀ gr (k + 1) := by
  funext g
  obtain ⟨⟨x, ε⟩, rfl⟩ := (H.iterateSumCircleTimesSphereGeneratorEquiv r₀ (k + 1)).surjective g
  rw [iterateSumCircleTimesSphereGeneratorEquiv_apply, iterateSumCircleTimesSphereGrading_generator,
    iterateSumCircleTimesSphereGenerator_succ, addBasepointGrading_addBasepointGenerator,
    iterateSumCircleTimesSphereGrading_generator, Fin.sum_univ_castSucc]
  simp only [Fin.init]
  ring

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ} {Λ : AddSubgroup ℚ}

variable {H}

/-- **Maslov gradings modulo `Λ` of the `k`-fold connected sum.** If `gr` is a Maslov grading
modulo `Λ` of a diagram, then `(x, ε) ↦ gr(x) - ∑ᵢ ε i` is a Maslov grading modulo `Λ` of its
`k`-fold connected sum with `S¹ × S²`. -/
theorem IsMaslovGradingMod.iterateSumCircleTimesSphere {gr : H.Generator → ℚ}
    (h : H.IsMaslovGradingMod Λ χ gr) :
    ∀ k, (H.iterateSumCircleTimesSphere r₀ k).IsMaslovGradingMod Λ
      (iterateSumCircleTimesSphereEuler χ r₀ k) (H.iterateSumCircleTimesSphereGrading r₀ gr k)
  | 0 => by
    rw [iterateSumCircleTimesSphereEuler_zero, iterateSumCircleTimesSphereGrading_zero]
    -- The `0`-fold sum is by definition the original diagram (`iterateSumCircleTimesSphere_zero`);
    -- rewriting with that lemma is blocked by the type of the grading, which depends on the
    -- diagram, so this closes by definitional unfolding.
    exact h
  | k + 1 => by
    rw [iterateSumCircleTimesSphereEuler_succ,
      ← addBasepointGrading_iterateSumCircleTimesSphereGrading]
    -- The `(k + 1)`-fold sum is by definition the connected sum of the `k`-fold one
    -- (`iterateSumCircleTimesSphere_succ`).
    exact (IsMaslovGradingMod.iterateSumCircleTimesSphere h k).sumCircleTimesSphere
      (IteratedSum.inl r₀ k)

/-- **The Maslov gradings of the `k`-fold connected sum with `S¹ × S²`.** Every Maslov grading of
the `k`-fold connected sum is `(x, ε) ↦ gr(x) - ∑ᵢ ε i`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereGrading`) for a Maslov grading `gr` of
the original diagram, and every such grading is a Maslov grading. -/
theorem isMaslovGrading_iterateSumCircleTimesSphere_iff_exists :
    ∀ k {gr' : (H.iterateSumCircleTimesSphere r₀ k).Generator → ℚ},
      (H.iterateSumCircleTimesSphere r₀ k).IsMaslovGrading
          (iterateSumCircleTimesSphereEuler χ r₀ k) gr' ↔
        ∃ gr, H.IsMaslovGrading χ gr ∧ gr' = H.iterateSumCircleTimesSphereGrading r₀ gr k
  | 0, gr' => by
    -- As above, the `0`-fold sum is by definition the original diagram.
    rw [iterateSumCircleTimesSphereEuler_zero]
    refine ⟨fun h => ⟨gr', h, (iterateSumCircleTimesSphereGrading_zero H r₀ gr').symm⟩, ?_⟩
    rintro ⟨gr, h, rfl⟩
    rw [iterateSumCircleTimesSphereGrading_zero]
    exact h
  | k + 1, gr' => by
    -- The `(k + 1)`-fold sum is by definition the connected sum of the `k`-fold one
    -- (`iterateSumCircleTimesSphere_succ`), so the single-step characterization applies.
    rw [iterateSumCircleTimesSphereEuler_succ]
    refine (isMaslovGrading_sumCircleTimesSphere_iff_exists
      (H := H.iterateSumCircleTimesSphere r₀ k) (IteratedSum.inl r₀ k)).trans ⟨?_, ?_⟩
    · rintro ⟨gr₁, h₁, rfl⟩
      obtain ⟨gr, h, rfl⟩ := (isMaslovGrading_iterateSumCircleTimesSphere_iff_exists k).mp h₁
      exact ⟨gr, h, H.addBasepointGrading_iterateSumCircleTimesSphereGrading r₀ gr k⟩
    · rintro ⟨gr, h, rfl⟩
      exact ⟨_, (isMaslovGrading_iterateSumCircleTimesSphere_iff_exists k).mpr ⟨gr, h, rfl⟩,
        (H.addBasepointGrading_iterateSumCircleTimesSphereGrading r₀ gr k).symm⟩

/-- **Maslov gradings of the `k`-fold connected sum.** If `gr` is a Maslov grading of a diagram,
then `(x, ε) ↦ gr(x) - ∑ᵢ ε i` is a Maslov grading of its `k`-fold connected sum with `S¹ × S²`. -/
theorem IsMaslovGrading.iterateSumCircleTimesSphere {gr : H.Generator → ℚ}
    (h : H.IsMaslovGrading χ gr) (k : ℕ) :
    (H.iterateSumCircleTimesSphere r₀ k).IsMaslovGrading (iterateSumCircleTimesSphereEuler χ r₀ k)
      (H.iterateSumCircleTimesSphereGrading r₀ gr k) :=
  (isMaslovGrading_iterateSumCircleTimesSphere_iff_exists r₀ k).mpr ⟨gr, h, rfl⟩

/-- The `k`-fold connected sum with `S¹ × S²` carries a Maslov grading modulo `Λ` exactly when the
original diagram does. -/
theorem exists_isMaslovGradingMod_iterateSumCircleTimesSphere_iff :
    ∀ k, (∃ gr', (H.iterateSumCircleTimesSphere r₀ k).IsMaslovGradingMod Λ
        (iterateSumCircleTimesSphereEuler χ r₀ k) gr') ↔ ∃ gr, H.IsMaslovGradingMod Λ χ gr
  | 0 => by
    -- As above, the `0`-fold sum is by definition the original diagram.
    rw [iterateSumCircleTimesSphereEuler_zero]
    exact Iff.rfl
  | k + 1 => by
    rw [iterateSumCircleTimesSphereEuler_succ]
    exact (exists_isMaslovGradingMod_sumCircleTimesSphere_iff
      (H := H.iterateSumCircleTimesSphere r₀ k) (IteratedSum.inl r₀ k)).trans
        (exists_isMaslovGradingMod_iterateSumCircleTimesSphere_iff k)

/-- The `k`-fold connected sum with `S¹ × S²` carries a Maslov grading exactly when the original
diagram does. -/
theorem exists_isMaslovGrading_iterateSumCircleTimesSphere_iff (k : ℕ) :
    (∃ gr', (H.iterateSumCircleTimesSphere r₀ k).IsMaslovGrading
        (iterateSumCircleTimesSphereEuler χ r₀ k) gr') ↔ ∃ gr, H.IsMaslovGrading χ gr := by
  simp only [← isMaslovGradingMod_bot_iff,
    exists_isMaslovGradingMod_iterateSumCircleTimesSphere_iff]

/-- **The Maslov gradings of `L(p, q) # #ᵏ (S¹ × S²)`.** On the `k`-fold connected sum of the
genus-one diagram of a lens space with `S¹ × S²`, a grading `gr'` of the generators is a Maslov
grading exactly when `gr'(x, ε) = gr'(x, 0) - ∑ᵢ ε i` for every generator `x` of the lens space and
every `ε`. For `p = 1`, the diagram of `#ᵏ (S¹ × S²)`, these are the relative degrees of the
exterior algebra `Λ^* H¹(#ᵏ (S¹ × S²))` on `k` generators, with the generator `0` on top. -/
theorem isMaslovGrading_iterateSumCircleTimesSphere_lensSpace_iff {p : ℕ} [NeZero p]
    {q : (ZMod p)ˣ} {r r₀ : ZMod p} (k : ℕ)
    {gr' : ((lensSpace p q r).iterateSumCircleTimesSphere r₀ k).Generator → ℚ} :
    ((lensSpace p q r).iterateSumCircleTimesSphere r₀ k).IsMaslovGrading
        (iterateSumCircleTimesSphereEuler 1 r₀ k) gr' ↔
      ∀ x ε, gr' ((lensSpace p q r).iterateSumCircleTimesSphereGenerator r₀ x k ε) =
        gr' ((lensSpace p q r).iterateSumCircleTimesSphereGenerator r₀ x k 0) -
          ∑ i, (ε i : ℚ) := by
  rw [isMaslovGrading_iterateSumCircleTimesSphere_iff_exists]
  refine ⟨?_, fun h =>
    ⟨fun x => gr' ((lensSpace p q r).iterateSumCircleTimesSphereGenerator r₀ x k 0),
      isMaslovGrading_lensSpace _, funext fun g => ?_⟩⟩
  · rintro ⟨gr, -, rfl⟩ x ε
    simp
  · obtain ⟨⟨x, ε⟩, rfl⟩ :=
      ((lensSpace p q r).iterateSumCircleTimesSphereGeneratorEquiv r₀ k).surjective g
    rw [iterateSumCircleTimesSphereGeneratorEquiv_apply, h,
      iterateSumCircleTimesSphereGrading_generator]

end MaslovGrading

/-! ### The splitting of the chains -/

section Chain

variable (R : Type*) [Semiring R] (r₀ : Region)

/-- The splitting of the chains of the `k`-fold connected sum with `S¹ × S²`, with coefficients in
a semiring `R`, into their components at the generators `(x, ε)`, one chain of the original
diagram for each choice `ε : Fin k → Fin 2` of a new point on each new `α`-curve. -/
noncomputable def iterateSumCircleTimesSphereChainPiEquiv (k : ℕ) :
    ((H.iterateSumCircleTimesSphere r₀ k).Generator →₀ R) ≃ₗ[R]
      ((Fin k → Fin 2) → H.Generator →₀ R) :=
  (Finsupp.domLCongr ((H.iterateSumCircleTimesSphereGeneratorEquiv r₀ k).symm.trans
      (Equiv.prodComm _ _))).trans
    ((Finsupp.curryLinearEquiv R).trans (Finsupp.linearEquivFunOnFinite R _ _))

/-- The component at `ε` of a chain of the `k`-fold connected sum has coefficient at `x` the
coefficient of the chain at the generator `(x, ε)`. -/
@[simp]
theorem iterateSumCircleTimesSphereChainPiEquiv_apply (k : ℕ)
    (c : (H.iterateSumCircleTimesSphere r₀ k).Generator →₀ R) (ε : Fin k → Fin 2)
    (x : H.Generator) :
    H.iterateSumCircleTimesSphereChainPiEquiv R r₀ k c ε x =
      c (H.iterateSumCircleTimesSphereGenerator r₀ x k ε) := by
  simp [iterateSumCircleTimesSphereChainPiEquiv, Finsupp.domLCongr_apply]

/-- The chain with components `c` has coefficient `c ε x` at the generator `(x, ε)`. -/
@[simp]
theorem iterateSumCircleTimesSphereChainPiEquiv_symm_apply (k : ℕ)
    (c : (Fin k → Fin 2) → H.Generator →₀ R) (x : H.Generator) (ε : Fin k → Fin 2) :
    (H.iterateSumCircleTimesSphereChainPiEquiv R r₀ k).symm c
        (H.iterateSumCircleTimesSphereGenerator r₀ x k ε) = c ε x := by
  rw [← iterateSumCircleTimesSphereChainPiEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The splitting of the basis chain `single (x, ε) a` has the single component `single x a`, at
`ε`. -/
@[simp]
theorem iterateSumCircleTimesSphereChainPiEquiv_single (k : ℕ) (x : H.Generator)
    (ε : Fin k → Fin 2) (a : R) :
    H.iterateSumCircleTimesSphereChainPiEquiv R r₀ k
        (Finsupp.single (H.iterateSumCircleTimesSphereGenerator r₀ x k ε) a) =
      Pi.single ε (Finsupp.single x a) := by
  classical
  funext δ
  ext y
  have hinj := (H.iterateSumCircleTimesSphereGenerator_injective r₀ k).eq_iff
    (a := (y, δ)) (b := (x, ε))
  simp only [Prod.mk.injEq] at hinj
  rw [iterateSumCircleTimesSphereChainPiEquiv_apply, Finsupp.single_apply]
  simp only [hinj]
  by_cases hε : ε = δ
  · subst hε
    simp [Finsupp.single_apply]
  · simp [Ne.symm hε]

end Chain

/-! ### The chain group of `CF⁺` -/

section PlusChain

variable (R : Type*) [CommRing R] (r₀ : Region)

/-- The splitting of the chains of `CF^∞` of the `k`-fold connected sum with `S¹ × S²` carries the
chains with polynomial coefficients, `CF⁻`, onto the families of chains with polynomial
coefficients. -/
theorem map_minusLattice_iterateSumCircleTimesSphereChainPiEquiv (k : ℕ) :
    ((H.iterateSumCircleTimesSphere r₀ k).minusLattice R).map
        ((H.iterateSumCircleTimesSphereChainPiEquiv R[T;T⁻¹] r₀ k).restrictScalars
          R[X]).toLinearMap =
      Submodule.pi Set.univ fun _ => H.minusLattice R := by
  ext c
  simp only [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, Submodule.mem_pi,
    Set.mem_univ, true_implies, mem_minusLattice_iff]
  rw [← (H.iterateSumCircleTimesSphereGeneratorEquiv r₀ k).forall_congr_right]
  simp only [Prod.forall, iterateSumCircleTimesSphereGeneratorEquiv_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_symm_apply,
    iterateSumCircleTimesSphereChainPiEquiv_symm_apply]
  exact forall_comm

/-- The splitting of the chain group of `CF⁺ = CF^∞ ⧸ CF⁻` of the `k`-fold connected sum with
`S¹ × S²` into `2 ^ k` copies of that of the original diagram, induced by the splitting of `CF^∞`
into the components at the generators `(x, ε)`. -/
noncomputable def iterateSumCircleTimesSpherePlusChainPiEquiv (k : ℕ) :
    (((H.iterateSumCircleTimesSphere r₀ k).Generator →₀ R[T;T⁻¹]) ⧸
        (H.iterateSumCircleTimesSphere r₀ k).minusLattice R) ≃ₗ[R[X]]
      ((Fin k → Fin 2) → (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) :=
  (Submodule.Quotient.equiv _ _
    ((H.iterateSumCircleTimesSphereChainPiEquiv R[T;T⁻¹] r₀ k).restrictScalars R[X])
    (H.map_minusLattice_iterateSumCircleTimesSphereChainPiEquiv R r₀ k)).trans
    (Submodule.quotientPi _)

/-- The splitting of `CF⁺` sends the class of a chain of `CF^∞` to the family of the classes of its
components. -/
@[simp]
theorem iterateSumCircleTimesSpherePlusChainPiEquiv_mk (k : ℕ)
    (c : (H.iterateSumCircleTimesSphere r₀ k).Generator →₀ R[T;T⁻¹]) (ε : Fin k → Fin 2) :
    H.iterateSumCircleTimesSpherePlusChainPiEquiv R r₀ k (Submodule.Quotient.mk c) ε =
      Submodule.Quotient.mk (H.iterateSumCircleTimesSphereChainPiEquiv R[T;T⁻¹] r₀ k c ε) := by
  simp [iterateSumCircleTimesSpherePlusChainPiEquiv]

/-- The inverse of the splitting of `CF⁺` sends the family of the classes of chains `c ε` of `CF^∞`
to the class of the chain with these components. -/
@[simp]
theorem iterateSumCircleTimesSpherePlusChainPiEquiv_symm_mk (k : ℕ)
    (c : (Fin k → Fin 2) → H.Generator →₀ R[T;T⁻¹]) :
    (H.iterateSumCircleTimesSpherePlusChainPiEquiv R r₀ k).symm
        (fun ε => Submodule.Quotient.mk (c ε)) =
      Submodule.Quotient.mk ((H.iterateSumCircleTimesSphereChainPiEquiv R[T;T⁻¹] r₀ k).symm c) := by
  rw [LinearEquiv.symm_apply_eq]
  funext ε
  rw [iterateSumCircleTimesSpherePlusChainPiEquiv_mk, LinearEquiv.apply_symm_apply]

end PlusChain

/-! ### The differentials -/

section Differential

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] (r₀ : Region)
  (χ : Region → ℤ)

/-- **The minus complex of the `k`-fold connected sum with `S¹ × S²`.** Under the splitting of the
chains of the `k`-fold connected sum into their components at the generators `(x, ε)`, its minus
differential is the minus differential of the original diagram on each component. So
`CF⁻(Y # #ᵏ (S¹ × S²))` is `CF⁻(Y) ⊗_{𝔽₂} W^{⊗ k}`, with `W` the two-dimensional space on `p` and
`q` carrying the zero differential. -/
theorem iterateSumCircleTimesSphereChainPiEquiv_comp_minusDifferential (k : ℕ) :
    (H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[X] r₀ k).toLinearMap ∘ₗ
        (H.iterateSumCircleTimesSphere r₀ k).minusDifferential
          (iterateSumCircleTimesSphereEuler χ r₀ k) =
      LinearMap.piMap (fun _ => H.minusDifferential χ) ∘ₗ
        (H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[X] r₀ k).toLinearMap := by
  refine Finsupp.lhom_ext fun g a => ?_
  obtain ⟨⟨x, ε⟩, rfl⟩ := (H.iterateSumCircleTimesSphereGeneratorEquiv r₀ k).surjective g
  rw [iterateSumCircleTimesSphereGeneratorEquiv_apply]
  funext δ
  ext y
  by_cases hε : ε = δ
  · subst hε
    simp
  · simp [hε]

/-- **The infinity complex of the `k`-fold connected sum with `S¹ × S²`.** Under the splitting of
the chains of the `k`-fold connected sum into their components at the generators `(x, ε)`, its
infinity differential is the infinity differential of the original diagram on each component. -/
theorem iterateSumCircleTimesSphereChainPiEquiv_comp_infinityDifferential (k : ℕ) :
    (H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k).toLinearMap ∘ₗ
        (H.iterateSumCircleTimesSphere r₀ k).infinityDifferential
          (iterateSumCircleTimesSphereEuler χ r₀ k) =
      LinearMap.piMap (fun _ => H.infinityDifferential χ) ∘ₗ
        (H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k).toLinearMap := by
  refine Finsupp.lhom_ext fun g a => ?_
  obtain ⟨⟨x, ε⟩, rfl⟩ := (H.iterateSumCircleTimesSphereGeneratorEquiv r₀ k).surjective g
  rw [iterateSumCircleTimesSphereGeneratorEquiv_apply]
  funext δ
  ext y
  by_cases hε : ε = δ
  · subst hε
    simp
  · simp [hε]

/-- The splitting of the chains of the `k`-fold connected sum, with coefficients
`(ZMod 2)[T;T⁻¹]` and as a `(ZMod 2)[X]`-linear map, intertwines the infinity differentials. -/
theorem restrictScalars_iterateSumCircleTimesSphereChainPiEquiv_comp_infinityDifferential
    (k : ℕ) :
    ((H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k).restrictScalars
          (ZMod 2)[X]).toLinearMap ∘ₗ
        ((H.iterateSumCircleTimesSphere r₀ k).infinityDifferential
          (iterateSumCircleTimesSphereEuler χ r₀ k)).restrictScalars (ZMod 2)[X] =
      LinearMap.piMap (fun _ => (H.infinityDifferential χ).restrictScalars (ZMod 2)[X]) ∘ₗ
        ((H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k).restrictScalars
          (ZMod 2)[X]).toLinearMap :=
  LinearMap.ext fun c => by
    simpa using LinearMap.congr_fun
      (H.iterateSumCircleTimesSphereChainPiEquiv_comp_infinityDifferential r₀ χ k) c

/-! ### The homology -/

/-- **`HF⁻` of the `k`-fold connected sum with `S¹ × S²`**: the splitting of the chains with
coefficients `(ZMod 2)[X]` (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereChainPiEquiv`)
induces an isomorphism of `(ZMod 2)[X]`-modules
`HF⁻(Y # #ᵏ (S¹ × S²)) ≅ ((Fin k → Fin 2) → HF⁻(Y))`. -/
noncomputable def minusHomologyIterateSumCircleTimesSphereEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ) :
    (H.iterateSumCircleTimesSphere r₀ k).minusHomology (iterateSumCircleTimesSphereEuler χ r₀ k)
        ((H.minusDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero_iff r₀ χ k).mpr
          hd) ≃ₗ[(ZMod 2)[X]]
      ((Fin k → Fin 2) → H.minusHomology χ hd) :=
  ((H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[X] r₀ k).homologyEquiv _
      (LinearMap.piMap_comp_piMap_eq_zero fun _ => hd)
      (H.iterateSumCircleTimesSphereChainPiEquiv_comp_minusDifferential r₀ χ k)).trans
    (LinearMap.homologyPiEquiv (fun _ => H.minusDifferential χ) fun _ => hd)

/-- `TauCeti.HeegaardRegionSystem.minusHomologyIterateSumCircleTimesSphereEquiv` sends the class of
a cycle `z` to the family of the classes of its components at the generators `(x, ε)`. -/
@[simp]
theorem minusHomologyIterateSumCircleTimesSphereEquiv_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ)
    (z : LinearMap.ker ((H.iterateSumCircleTimesSphere r₀ k).minusDifferential
      (iterateSumCircleTimesSphereEuler χ r₀ k))) (ε : Fin k → Fin 2) :
    H.minusHomologyIterateSumCircleTimesSphereEquiv r₀ χ hd k (Submodule.Quotient.mk z) ε =
      Submodule.Quotient.mk ⟨H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[X] r₀ k z ε,
        congr_fun (LinearMap.mem_ker.mp (LinearMap.map_mem_ker_of_comp_eq
          (H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[X] r₀ k).toLinearMap
          (H.iterateSumCircleTimesSphereChainPiEquiv_comp_minusDifferential r₀ χ k)
          z.property)) ε⟩ := by
  rw [minusHomologyIterateSumCircleTimesSphereEquiv, LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, LinearMap.homologyPiEquiv_mk]

/-- The inverse of `TauCeti.HeegaardRegionSystem.minusHomologyIterateSumCircleTimesSphereEquiv`
sends the family of the classes of cycles `z ε` to the class of the cycle with component `z ε` at
the generators `(x, ε)`. -/
@[simp]
theorem minusHomologyIterateSumCircleTimesSphereEquiv_symm_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ)
    (z : (Fin k → Fin 2) → LinearMap.ker (H.minusDifferential χ)) :
    (H.minusHomologyIterateSumCircleTimesSphereEquiv r₀ χ hd k).symm
        (fun ε => Submodule.Quotient.mk (z ε)) =
      Submodule.Quotient.mk
        ⟨(H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[X] r₀ k).symm fun ε => z ε,
          LinearMap.map_mem_ker_of_comp_eq
            (H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[X] r₀ k).symm.toLinearMap
            ((LinearEquiv.symm_comp_eq_comp_symm_iff _).2
              (H.iterateSumCircleTimesSphereChainPiEquiv_comp_minusDifferential r₀ χ k))
            (LinearMap.mem_ker.mpr (funext fun ε => LinearMap.mem_ker.mp (z ε).property))⟩ := by
  rw [minusHomologyIterateSumCircleTimesSphereEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearMap.homologyPiEquiv_symm_mk, LinearEquiv.homologyEquiv_symm_mk]

/-- **`HF^∞` of the `k`-fold connected sum with `S¹ × S²`**: the splitting of the chains with
coefficients `(ZMod 2)[T;T⁻¹]` induces an isomorphism of `(ZMod 2)[X]`-modules
`HF^∞(Y # #ᵏ (S¹ × S²)) ≅ ((Fin k → Fin 2) → HF^∞(Y))`. -/
noncomputable def infinityHomologyIterateSumCircleTimesSphereEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ) :
    (H.iterateSumCircleTimesSphere r₀ k).infinityHomology (iterateSumCircleTimesSphereEuler χ r₀ k)
        ((H.minusDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero_iff r₀ χ k).mpr
          hd) ≃ₗ[(ZMod 2)[X]]
      ((Fin k → Fin 2) → H.infinityHomology χ hd) :=
  (((H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k).restrictScalars
        (ZMod 2)[X]).homologyEquiv _
      (LinearMap.piMap_comp_piMap_eq_zero fun _ =>
        restrictScalars_infinityDifferential_comp_self_eq_zero hd)
      (H.restrictScalars_iterateSumCircleTimesSphereChainPiEquiv_comp_infinityDifferential r₀ χ
        k)).trans
    (LinearMap.homologyPiEquiv _ _)

/-- `TauCeti.HeegaardRegionSystem.infinityHomologyIterateSumCircleTimesSphereEquiv` sends the class
of a cycle `z` to the family of the classes of its components at the generators `(x, ε)`. -/
@[simp]
theorem infinityHomologyIterateSumCircleTimesSphereEquiv_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ)
    (z : LinearMap.ker (((H.iterateSumCircleTimesSphere r₀ k).infinityDifferential
      (iterateSumCircleTimesSphereEuler χ r₀ k)).restrictScalars (ZMod 2)[X]))
    (ε : Fin k → Fin 2) :
    H.infinityHomologyIterateSumCircleTimesSphereEquiv r₀ χ hd k (Submodule.Quotient.mk z) ε =
      Submodule.Quotient.mk ⟨H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k z ε,
        congr_fun (LinearMap.mem_ker.mp (LinearMap.map_mem_ker_of_comp_eq
          ((H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k).restrictScalars
            (ZMod 2)[X]).toLinearMap
          (H.restrictScalars_iterateSumCircleTimesSphereChainPiEquiv_comp_infinityDifferential r₀
            χ k)
          z.property)) ε⟩ := by
  rw [infinityHomologyIterateSumCircleTimesSphereEquiv, LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, LinearMap.homologyPiEquiv_mk]
  simp only [LinearEquiv.restrictScalars_apply]

/-- The inverse of `TauCeti.HeegaardRegionSystem.infinityHomologyIterateSumCircleTimesSphereEquiv`
sends the family of the classes of cycles `z ε` to the class of the cycle with component `z ε` at
the generators `(x, ε)`. -/
@[simp]
theorem infinityHomologyIterateSumCircleTimesSphereEquiv_symm_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ)
    (z : (Fin k → Fin 2) → LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])) :
    (H.infinityHomologyIterateSumCircleTimesSphereEquiv r₀ χ hd k).symm
        (fun ε => Submodule.Quotient.mk (z ε)) =
      Submodule.Quotient.mk
        ⟨(H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k).symm fun ε => z ε,
          LinearMap.map_mem_ker_of_comp_eq
            ((H.iterateSumCircleTimesSphereChainPiEquiv (ZMod 2)[T;T⁻¹] r₀ k).restrictScalars
              (ZMod 2)[X]).symm.toLinearMap
            ((LinearEquiv.symm_comp_eq_comp_symm_iff _).2
              (H.restrictScalars_iterateSumCircleTimesSphereChainPiEquiv_comp_infinityDifferential
                r₀ χ k))
            (LinearMap.mem_ker.mpr (funext fun ε => LinearMap.mem_ker.mp (z ε).property))⟩ := by
  rw [infinityHomologyIterateSumCircleTimesSphereEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearMap.homologyPiEquiv_symm_mk, LinearEquiv.homologyEquiv_symm_mk]
  simp only [LinearEquiv.restrictScalars_symm_apply]

/-- **The plus complex of the `k`-fold connected sum with `S¹ × S²`.** Under the splitting of
`CF⁺`, the plus differential of the `k`-fold connected sum is the plus differential of the original
diagram on each component. -/
theorem iterateSumCircleTimesSpherePlusChainPiEquiv_comp_plusDifferential (k : ℕ) :
    (H.iterateSumCircleTimesSpherePlusChainPiEquiv (ZMod 2) r₀ k).toLinearMap ∘ₗ
        (H.iterateSumCircleTimesSphere r₀ k).plusDifferential
          (iterateSumCircleTimesSphereEuler χ r₀ k) =
      LinearMap.piMap (fun _ => H.plusDifferential χ) ∘ₗ
        (H.iterateSumCircleTimesSpherePlusChainPiEquiv (ZMod 2) r₀ k).toLinearMap := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => funext fun ε => ?_)
  have h := congr_fun (LinearMap.congr_fun
    (H.iterateSumCircleTimesSphereChainPiEquiv_comp_infinityDifferential r₀ χ k) c) ε
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_piMap, Pi.map_apply] at h
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    LinearEquiv.coe_toLinearMap, plusDifferential_mk, LinearMap.coe_piMap, Pi.map_apply,
    iterateSumCircleTimesSpherePlusChainPiEquiv_mk, h]

/-- **`HF⁺` of the `k`-fold connected sum with `S¹ × S²`**: the splitting of `CF⁺`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSpherePlusChainPiEquiv`) induces an isomorphism
of `(ZMod 2)[X]`-modules `HF⁺(Y # #ᵏ (S¹ × S²)) ≅ ((Fin k → Fin 2) → HF⁺(Y))`. -/
noncomputable def plusHomologyIterateSumCircleTimesSphereEquiv
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ) :
    (H.iterateSumCircleTimesSphere r₀ k).plusHomology (iterateSumCircleTimesSphereEuler χ r₀ k)
        ((H.minusDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero_iff r₀ χ k).mpr
          hd) ≃ₗ[(ZMod 2)[X]]
      ((Fin k → Fin 2) → H.plusHomology χ hd) :=
  ((H.iterateSumCircleTimesSpherePlusChainPiEquiv (ZMod 2) r₀ k).homologyEquiv _
      (LinearMap.piMap_comp_piMap_eq_zero fun _ => plusDifferential_comp_self_eq_zero hd)
      (H.iterateSumCircleTimesSpherePlusChainPiEquiv_comp_plusDifferential r₀ χ k)).trans
    (LinearMap.homologyPiEquiv _ _)

/-- `TauCeti.HeegaardRegionSystem.plusHomologyIterateSumCircleTimesSphereEquiv` sends the class of a
cycle `z` of `CF⁺` to the family of the classes of its components under the splitting
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSpherePlusChainPiEquiv`. -/
@[simp]
theorem plusHomologyIterateSumCircleTimesSphereEquiv_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ)
    (z : LinearMap.ker ((H.iterateSumCircleTimesSphere r₀ k).plusDifferential
      (iterateSumCircleTimesSphereEuler χ r₀ k))) (ε : Fin k → Fin 2) :
    H.plusHomologyIterateSumCircleTimesSphereEquiv r₀ χ hd k (Submodule.Quotient.mk z) ε =
      Submodule.Quotient.mk ⟨H.iterateSumCircleTimesSpherePlusChainPiEquiv (ZMod 2) r₀ k z ε,
        congr_fun (LinearMap.mem_ker.mp (LinearMap.map_mem_ker_of_comp_eq
          (H.iterateSumCircleTimesSpherePlusChainPiEquiv (ZMod 2) r₀ k).toLinearMap
          (H.iterateSumCircleTimesSpherePlusChainPiEquiv_comp_plusDifferential r₀ χ k)
          z.property)) ε⟩ := by
  rw [plusHomologyIterateSumCircleTimesSphereEquiv, LinearEquiv.trans_apply,
    LinearEquiv.homologyEquiv_mk, LinearMap.homologyPiEquiv_mk]

/-- The inverse of `TauCeti.HeegaardRegionSystem.plusHomologyIterateSumCircleTimesSphereEquiv`
sends the family of the classes of cycles `z ε` of `CF⁺` to the class of the cycle with these
components under the splitting
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSpherePlusChainPiEquiv`. -/
@[simp]
theorem plusHomologyIterateSumCircleTimesSphereEquiv_symm_mk
    (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0) (k : ℕ)
    (z : (Fin k → Fin 2) → LinearMap.ker (H.plusDifferential χ)) :
    (H.plusHomologyIterateSumCircleTimesSphereEquiv r₀ χ hd k).symm
        (fun ε => Submodule.Quotient.mk (z ε)) =
      Submodule.Quotient.mk
        ⟨(H.iterateSumCircleTimesSpherePlusChainPiEquiv (ZMod 2) r₀ k).symm fun ε => z ε,
          LinearMap.map_mem_ker_of_comp_eq
            (H.iterateSumCircleTimesSpherePlusChainPiEquiv (ZMod 2) r₀ k).symm.toLinearMap
            ((LinearEquiv.symm_comp_eq_comp_symm_iff _).2
              (H.iterateSumCircleTimesSpherePlusChainPiEquiv_comp_plusDifferential r₀ χ k))
            (LinearMap.mem_ker.mpr (funext fun ε => LinearMap.mem_ker.mp (z ε).property))⟩ := by
  rw [plusHomologyIterateSumCircleTimesSphereEquiv, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearMap.homologyPiEquiv_symm_mk, LinearEquiv.homologyEquiv_symm_mk]

end Differential

/-! ### The degrees of the chains -/

section ChainGrading

variable (R : Type*) [CommRing R] (r₀ : Region) (gr : H.Generator → ℚ)

/-- **The splitting of `CF⁻` of the `k`-fold connected sum is graded.** Grade the chain group of
`CF⁻` of the `k`-fold connected sum with `S¹ × S²` by `(x, ε) ↦ gr(x) - ∑ᵢ ε i`, and the copy of
`CF⁻(Y)` at `ε` by the shift of `gr` by `∑ᵢ ε i`. Then the splitting
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereChainPiEquiv` into the components at the
generators `(x, ε)` has degree zero. -/
theorem isHomogeneous_iterateSumCircleTimesSphereChainPiEquiv_minusGrading (k : ℕ) :
    LinearMap.IsHomogeneous (H.iterateSumCircleTimesSphereChainPiEquiv R[X] r₀ k).toLinearMap
      ((H.iterateSumCircleTimesSphere r₀ k).minusGrading R
        (H.iterateSumCircleTimesSphereGrading r₀ gr k)).piece
      (fun q => Submodule.pi Set.univ fun ε : Fin k → Fin 2 =>
        (H.minusGrading R gr).piece (q + ∑ i, (ε i : ℚ))) 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  simp only [minusGrading_piece, mem_minusGradedPiece_iff, add_zero, Submodule.mem_pi,
    Set.mem_univ, true_implies, LinearEquiv.coe_toLinearMap,
    iterateSumCircleTimesSphereChainPiEquiv_apply] at hc ⊢
  intro ε x m hm
  have h := hc _ m hm
  rw [iterateSumCircleTimesSphereGrading_generator] at h
  linarith

/-- **The splitting of `CF^∞` of the `k`-fold connected sum is graded.** Grade the chain group of
`CF^∞` of the `k`-fold connected sum with `S¹ × S²` by `(x, ε) ↦ gr(x) - ∑ᵢ ε i`, and the copy of
`CF^∞(Y)` at `ε` by the shift of `gr` by `∑ᵢ ε i`. Then the splitting
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereChainPiEquiv` into the components at the
generators `(x, ε)` has degree zero. -/
theorem isHomogeneous_iterateSumCircleTimesSphereChainPiEquiv_infinityGrading (k : ℕ) :
    LinearMap.IsHomogeneous (H.iterateSumCircleTimesSphereChainPiEquiv R[T;T⁻¹] r₀ k).toLinearMap
      ((H.iterateSumCircleTimesSphere r₀ k).infinityGrading R
        (H.iterateSumCircleTimesSphereGrading r₀ gr k)).piece
      (fun q => Submodule.pi Set.univ fun ε : Fin k → Fin 2 =>
        (H.infinityGrading R gr).piece (q + ∑ i, (ε i : ℚ))) 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  simp only [infinityGrading_piece, mem_infinityGradedPiece_iff, add_zero, Submodule.mem_pi,
    Set.mem_univ, true_implies, LinearEquiv.coe_toLinearMap,
    iterateSumCircleTimesSphereChainPiEquiv_apply] at hc ⊢
  intro ε x m hm
  have h := hc _ m hm
  rw [iterateSumCircleTimesSphereGrading_generator] at h
  linarith

/-- **The splitting of `CF⁺` of the `k`-fold connected sum is graded.** Grade the chain group of
`CF⁺` of the `k`-fold connected sum with `S¹ × S²` by `(x, ε) ↦ gr(x) - ∑ᵢ ε i`, and the copy of
`CF⁺(Y)` at `ε` by the shift of `gr` by `∑ᵢ ε i`. Then the splitting
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSpherePlusChainPiEquiv` has degree zero. -/
theorem isHomogeneous_iterateSumCircleTimesSpherePlusChainPiEquiv (k : ℕ) :
    LinearMap.IsHomogeneous (H.iterateSumCircleTimesSpherePlusChainPiEquiv R r₀ k).toLinearMap
      ((H.iterateSumCircleTimesSphere r₀ k).plusGrading R
        (H.iterateSumCircleTimesSphereGrading r₀ gr k)).piece
      (fun q => Submodule.pi Set.univ fun ε : Fin k → Fin 2 =>
        (H.plusGrading R gr).piece (q + ∑ i, (ε i : ℚ))) 0 := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨c, hc, rfl⟩ := mem_plusGrading_piece_iff.mp hy
  rw [← infinityGrading_piece] at hc
  have hc' := LinearMap.IsHomogeneous.map_mem
    (H.isHomogeneous_iterateSumCircleTimesSphereChainPiEquiv_infinityGrading R r₀ gr k) hc
  simp only [add_zero, Submodule.mem_pi, Set.mem_univ, true_implies, infinityGrading_piece,
    LinearEquiv.coe_toLinearMap] at hc' ⊢
  intro ε
  rw [iterateSumCircleTimesSpherePlusChainPiEquiv_mk]
  exact mk_mem_plusGrading_piece (hc' ε)

end ChainGrading

end HeegaardRegionSystem

end TauCeti
