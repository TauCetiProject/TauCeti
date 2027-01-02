/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FirstHomology
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Hurewicz
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup

/-!
# Reduced homology of double loop spaces and the first nonvanishing higher homotopy group

The reduced homology `H~_*(Ω²X)` of a double loop space is the kernel of the map
`H_*(Ω²X) → H_*(pt)` induced by the map to a point. This file proves that it detects the first
nontrivial higher homotopy group `π_k(X, x)`, `k ≥ 2`, of a pointed space.

In degree zero, the path components of `Ω²X` are the elements of `π₂(X, x)`, so the reduced
zeroth homology `H~₀(Ω²X; R)` is the coproduct of copies of `R` indexed by the nontrivial
elements of `π₂(X, x)`, the generator at `a` being `[γ] - [1]` for a double loop `γ` of class `a`.
If `π₂(X, x)` is nontrivial, `H~₀(Ω²X; R)` therefore contains a copy of `R`; for `R = ℤ` this is
an infinite cyclic subgroup. Over a ring with the strong rank condition, such as a field or `ℤ`, the
rank of `H~₀(Ω²X; R)` is the number of nontrivial elements of `π₂(X, x)`, one less than its order
when it is finite.

In positive degrees reduced and ordinary homology agree (`TauCeti.reducedSingularHomologySuccIso`),
and if `π_j(X, x)` vanishes for `2 ≤ j < k` and `k ≥ 3`, then `H~_{k-2}(Ω²X; ℤ) ≅ π_k(X, x)`
(`TauCeti.doubleLoopSpaceReducedHomologyAddEquiv`) by the Hurewicz theorem for the
`(k - 3)`-connected space `Ω²X`. In ordinary homology this theorem is
`TauCeti.pathLoopSpaceFirstHomologyAddEquiv` for the loop space `Ω X x` when `k = 3`, and
`TauCeti.doubleLoopSpaceHomologyAddEquiv` when `k ≥ 4`; for Moore loops it is
`TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv` and
`TauCeti.MooreLoopSpace.doubleHomologyAddEquiv`.

These are the homological facts behind the first part of Proposition 5.11 of
Barraud--Damian--Humilière--Oancea. In the paper's argument, the map
`i_{Q*} : H_*(Q; i_Q^*𝓕) → H_*(𝓛₀Q; 𝓕)`, for the DG local system `𝓕 = C_*(Ω𝓛₀Q)`, is
identified with the map `H_*(Ω²Q) → H_*(pt)`, whose kernel is `H~_*(Ω²Q)`. The results of this
file are statements about `H~_*(Ω²Q)`; for the direct map of a Brown model, the identification of
`ker i_{Q*}` with `H~_*(Ω²Q)` is
`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`. The kernel of the
corresponding inclusion of total spaces of path fibrations is computed in
`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ConstantLoopKernel`. The case of the sphere `S²` is
`TauCeti.MooreLoopSpace.doubleReducedHomology₀SphereIso`, with the homotopy groups of spheres.

Both the fixed-interval double loop space `Ω (Ω X x) (Path.refl x)` and the double Moore loop
space `MooreLoopSpace (MooreLoopSpace X x) 1` are treated in degree zero. The statements with
coefficients in a ring `R` take `R` and `X` in the same universe, so that `R`-modules live in the
universe of the space.

The path components of `Ω²X` and `ΩᴹΩᴹX` are identified with the elements of `π₂(X, x)` by
`TauCeti.zerothHomotopyDoubleLoopSpaceEquiv` and `TauCeti.MooreLoopSpace.zerothHomotopyDoubleEquiv`.

## Main definitions

* `TauCeti.loopSpaceReducedHomology₀Iso`: `H~₀(Ω X x; R) ≅ ∐_{a ∈ π₁(X, x), a ≠ 1} R`.
* `TauCeti.doubleLoopSpaceReducedHomology₀Iso`, `TauCeti.MooreLoopSpace.doubleReducedHomology₀Iso`:
  `H~₀(Ω²X; R) ≅ ∐_{a ∈ π₂(X, x), a ≠ 1} R`.
* `TauCeti.doubleLoopSpaceReducedHomologyAddEquiv`: `π_{n+3}(X, x) ≅ H~_{n+1}(Ω²X; ℤ)` if
  `π_{j+2}(X, x)` vanishes for `j ≤ n`.

## Main results

* `TauCeti.exists_injective_loopSpaceReducedHomology₀`: if `π₁(X, x)` is nontrivial, `H~₀(Ω X x; R)`
  contains a copy of `R`.
* `TauCeti.exists_injective_doubleLoopSpaceReducedHomology₀`,
  `TauCeti.MooreLoopSpace.exists_injective_doubleReducedHomology₀`: if `π₂(X, x)` is nontrivial,
  the reduced zeroth homology of the double loop space with coefficients in a ring `R` contains a
  copy of `R`, so an infinite cyclic subgroup for `R = ℤ`.
* `TauCeti.rank_doubleLoopSpaceReducedHomology₀`,
  `TauCeti.MooreLoopSpace.rank_doubleReducedHomology₀`: over a ring with the strong rank
  condition, the rank of the reduced zeroth homology of the double loop space is the number of
  nontrivial elements of `π₂(X, x)`; `TauCeti.finrank_doubleLoopSpaceReducedHomology₀` and
  `TauCeti.MooreLoopSpace.finrank_doubleReducedHomology₀` give `|π₂(X, x)| - 1` when `π₂(X, x)` is
  finite.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11.
* A. Hatcher, *Algebraic Topology*, Proposition 2.7.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy

namespace TauCeti

universe w v u

/-! ### Reduced zeroth homology -/

section DegreeZero

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] [HasKernels C] (R : C) {X : Type w} [TopologicalSpace X]

/-- **Reduced zeroth homology of a loop space.** `H~₀(Ω X x; R)` is the coproduct of copies of
`R` indexed by the nontrivial elements of `π₁(X, x)`. -/
def loopSpaceReducedHomology₀Iso (x : X) :
    (reducedSingularHomologyFunctor R 0).obj (TopCat.of (Ω X x)) ≅
      ∐ fun _ : {a : FundamentalGroup X x // a ≠ 1} ↦ R :=
  reducedSingularHomology₀IsoOfEquiv R (Y := TopCat.of (Ω X x)) (Path.refl x)
    zerothHomotopyLoopSpaceEquivFundamentalGroup
    (zerothHomotopyLoopSpaceEquivFundamentalGroup_mk (Path.refl x))

/-- The generator of `TauCeti.loopSpaceReducedHomology₀Iso` at the class of a loop `γ` is
`[γ] - [Path.refl x]`. -/
@[reassoc]
theorem ι_loopSpaceReducedHomology₀Iso_inv_ι (x : X) (γ : Ω X x)
    (h : zerothHomotopyLoopSpaceEquivFundamentalGroup (.mk γ) ≠ 1) :
    Sigma.ι (fun _ : {a : FundamentalGroup X x // a ≠ 1} ↦ R)
        ⟨zerothHomotopyLoopSpaceEquivFundamentalGroup (.mk γ), h⟩ ≫
        (loopSpaceReducedHomology₀Iso R x).inv ≫
          (reducedSingularHomologyι R 0).app (TopCat.of (Ω X x)) =
      singularHomology₀Section R (X := TopCat.of (Ω X x)) γ -
        singularHomology₀Section R (X := TopCat.of (Ω X x)) (Path.refl x) :=
  ι_reducedSingularHomology₀IsoOfEquiv_inv_ι R (Y := TopCat.of (Ω X x)) _ γ _ _ h

/-- **Reduced zeroth homology of the double loop space.** `H~₀(Ω²X; R)` is the coproduct of
copies of `R` indexed by the nontrivial elements of `π₂(X, x)`. -/
def doubleLoopSpaceReducedHomology₀Iso (x : X) :
    (reducedSingularHomologyFunctor R 0).obj (TopCat.of (Ω (Ω X x) (Path.refl x))) ≅
      ∐ fun _ : {a : π_ 2 X x // a ≠ 1} ↦ R :=
  reducedSingularHomology₀IsoOfEquiv R (Y := TopCat.of (Ω (Ω X x) (Path.refl x)))
    (Path.refl (Path.refl x)) (zerothHomotopyDoubleLoopSpaceEquiv x)
    (zerothHomotopyDoubleLoopSpaceEquiv_mk_refl x)

/-- The generator of `TauCeti.doubleLoopSpaceReducedHomology₀Iso` at the class of a double loop
`γ` is `[γ] - [1]`. -/
@[reassoc]
theorem ι_doubleLoopSpaceReducedHomology₀Iso_inv_ι (x : X) (γ : Ω (Ω X x) (Path.refl x))
    (h : zerothHomotopyDoubleLoopSpaceEquiv x (.mk γ) ≠ 1) :
    Sigma.ι (fun _ : {a : π_ 2 X x // a ≠ 1} ↦ R)
        ⟨zerothHomotopyDoubleLoopSpaceEquiv x (.mk γ), h⟩ ≫
        (doubleLoopSpaceReducedHomology₀Iso R x).inv ≫
          (reducedSingularHomologyι R 0).app (TopCat.of (Ω (Ω X x) (Path.refl x))) =
      singularHomology₀Section R (X := TopCat.of (Ω (Ω X x) (Path.refl x))) γ -
        singularHomology₀Section R (X := TopCat.of (Ω (Ω X x) (Path.refl x)))
          (Path.refl (Path.refl x)) :=
  ι_reducedSingularHomology₀IsoOfEquiv_inv_ι R (Y := TopCat.of (Ω (Ω X x) (Path.refl x))) _ γ _
    _ h

namespace MooreLoopSpace

/-- **Reduced zeroth homology of the double Moore loop space.** `H~₀(ΩᴹΩᴹX; R)` is the coproduct of
copies of `R` indexed by the nontrivial elements of `π₂(X, x)`. -/
def doubleReducedHomology₀Iso (x : X) :
    (reducedSingularHomologyFunctor R 0).obj
        (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) ≅
      ∐ fun _ : {a : π_ 2 X x // a ≠ 1} ↦ R :=
  reducedSingularHomology₀IsoOfEquiv R (Y := TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))
    1 (zerothHomotopyDoubleEquiv x) (zerothHomotopyDoubleEquiv_mk_one x)

/-- The generator of `TauCeti.MooreLoopSpace.doubleReducedHomology₀Iso` at the class of a double
Moore loop `γ` is `[γ] - [1]`. -/
@[reassoc]
theorem ι_doubleReducedHomology₀Iso_inv_ι (x : X) (γ : MooreLoopSpace (MooreLoopSpace X x) 1)
    (h : zerothHomotopyDoubleEquiv x (.mk γ) ≠ 1) :
    Sigma.ι (fun _ : {a : π_ 2 X x // a ≠ 1} ↦ R) ⟨zerothHomotopyDoubleEquiv x (.mk γ), h⟩ ≫
        (doubleReducedHomology₀Iso R x).inv ≫
          (reducedSingularHomologyι R 0).app
            (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) =
      singularHomology₀Section R (X := TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) γ -
        singularHomology₀Section R (X := TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) 1 :=
  ι_reducedSingularHomology₀IsoOfEquiv_inv_ι R
    (Y := TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) _ γ _ _ h

end MooreLoopSpace

end DegreeZero

/-! ### Statements with coefficients in a ring -/

section Ring

variable {R : Type u} [Ring R] {X : Type u} [TopologicalSpace X]

/-- If `π₁(X, x)` is nontrivial, the reduced zeroth homology `H~₀(Ω X x; R)` contains a copy
of `R`. -/
theorem exists_injective_loopSpaceReducedHomology₀ (x : X) [Nontrivial (π_ 1 X x)] :
    ∃ f : R →ₗ[R]
        (reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj (TopCat.of (Ω X x)),
      Function.Injective f := by
  have : Nontrivial (FundamentalGroup X x) :=
    pi1MulEquivFundamentalGroup.toEquiv.nontrivial_congr.1 inferInstance
  have : Nonempty {a : FundamentalGroup X x // a ≠ 1} :=
    nonempty_subtype.2 (exists_ne (1 : FundamentalGroup X x))
  exact ModuleCat.exists_injective_of_iso_sigma (loopSpaceReducedHomology₀Iso _ x)

/-- **The degree-zero homological input to Proposition 5.11 of Barraud--Damian--Humilière--Oancea
(case `k = 2`).** If `π₂(X, x)` is nontrivial, the reduced zeroth homology of the double loop
space with coefficients in `R`, the kernel of `H₀(Ω²X; R) → H₀(pt; R)`, contains a copy of `R`; for
`R = ℤ` this is an infinite cyclic subgroup. This kernel is identified with `ker i_{Q*}` in degree
zero by `TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`. -/
theorem exists_injective_doubleLoopSpaceReducedHomology₀ (x : X) [Nontrivial (π_ 2 X x)] :
    ∃ f : R →ₗ[R] (reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
        (TopCat.of (Ω (Ω X x) (Path.refl x))),
      Function.Injective f :=
  have := nonempty_subtype.2 (exists_ne (1 : π_ 2 X x))
  ModuleCat.exists_injective_of_iso_sigma (doubleLoopSpaceReducedHomology₀Iso _ x)

namespace MooreLoopSpace

/-- **The degree-zero homological input to Proposition 5.11 of Barraud--Damian--Humilière--Oancea
(case `k = 2`), for Moore double loops.** If `π₂(X, x)` is nontrivial, the reduced zeroth homology
of the double Moore loop space with coefficients in `R` contains a copy of `R`; for `R = ℤ` this is
an infinite cyclic subgroup. -/
theorem exists_injective_doubleReducedHomology₀ (x : X) [Nontrivial (π_ 2 X x)] :
    ∃ f : R →ₗ[R] (reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
        (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)),
      Function.Injective f :=
  have := nonempty_subtype.2 (exists_ne (1 : π_ 2 X x))
  ModuleCat.exists_injective_of_iso_sigma (doubleReducedHomology₀Iso _ x)

end MooreLoopSpace

end Ring

/-! ### Positive degrees -/

section Integral

variable {X : Type} [TopologicalSpace X] (x : X)

/-- **The reduced homology of `Ω²X` below the first nontrivial higher homotopy group.** If
`π_{j+2}(X, x)` vanishes for `j ≤ n`, then `π_{n+3}(X, x) ≅ H~_{n+1}(Ω²X; ℤ)`. This is the Hurewicz
isomorphism of the double loop space, through the comparison of reduced and ordinary homology in
positive degrees. -/
def doubleLoopSpaceReducedHomologyAddEquiv :
    (n : ℕ) → (∀ j ≤ n, Subsingleton (π_ (j + 2) X x)) →
      (Additive (π_ (n + 3) X x) ≃+
        (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) (n + 1)).obj
          (TopCat.of (Ω (Ω X x) (Path.refl x))))
  | 0, hX =>
    have : PathConnectedSpace (Ω (Ω X x) (Path.refl x)) :=
      (pathConnectedSpace_doubleLoopSpace_iff x).2 (hX 0 le_rfl)
    ((pathLoopSpaceMulEquiv (X := X) (x := x) 1).symm.toAdditive.trans
        (pathLoopSpaceFirstHomologyAddEquiv (Path.refl x))).trans
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).app _).symm.toLinearEquiv.toAddEquiv
  | m + 1, hX =>
    (doubleLoopSpaceHomologyAddEquiv x m fun j hj ↦ hX j (by omega)).trans
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (m + 1)).app
        _).symm.toLinearEquiv.toAddEquiv

/-- Read in ordinary homology, `TauCeti.doubleLoopSpaceReducedHomologyAddEquiv` in the case `n = 0`
is the loop-space shift followed by the Hurewicz isomorphism `π₁(Ω²X) ≅ H₁(Ω²X; ℤ)`. -/
theorem reducedSingularHomologyι_doubleLoopSpaceReducedHomologyAddEquiv_zero_apply
    (hX : ∀ j ≤ 0, Subsingleton (π_ (j + 2) X x)) (a : Additive (π_ 3 X x)) :
    (reducedSingularHomologyι (ModuleCat.of ℤ ℤ) 1).app (TopCat.of (Ω (Ω X x) (Path.refl x)))
        (doubleLoopSpaceReducedHomologyAddEquiv x 0 hX a) =
      haveI : PathConnectedSpace (Ω (Ω X x) (Path.refl x)) :=
        (pathConnectedSpace_doubleLoopSpace_iff x).2 (hX 0 le_rfl)
      pathLoopSpaceFirstHomologyAddEquiv (Path.refl x)
        (Additive.ofMul ((pathLoopSpaceMulEquiv (X := X) (x := x) 1).symm a.toMul)) := by
  rw [← reducedSingularHomologySuccIso_hom, ← Iso.app_hom]
  -- The two factors of `doubleLoopSpaceReducedHomologyAddEquiv` meet in the homology of the
  -- singular chains, which is singular homology by definition only. So `AddEquiv.trans_apply` does
  -- not rewrite, and `exact` unfolds the composite.
  exact Iso.inv_hom_id_apply ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).app _) _

/-- Read in ordinary homology, `TauCeti.doubleLoopSpaceReducedHomologyAddEquiv` in the case
`n = m + 1` is the Hurewicz isomorphism `TauCeti.doubleLoopSpaceHomologyAddEquiv` of the double loop
space. -/
theorem reducedSingularHomologyι_doubleLoopSpaceReducedHomologyAddEquiv_succ_apply (m : ℕ)
    (hX : ∀ j ≤ m + 1, Subsingleton (π_ (j + 2) X x)) (a : Additive (π_ (m + 4) X x)) :
    (reducedSingularHomologyι (ModuleCat.of ℤ ℤ) (m + 2)).app
        (TopCat.of (Ω (Ω X x) (Path.refl x)))
        (doubleLoopSpaceReducedHomologyAddEquiv x (m + 1) hX a) =
      doubleLoopSpaceHomologyAddEquiv x m (fun j hj ↦ hX j (by omega)) a := by
  rw [← reducedSingularHomologySuccIso_hom, ← Iso.app_hom]
  -- As in degree one, `exact` unfolds the composite.
  exact Iso.inv_hom_id_apply
    ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (m + 1)).app _) _

end Integral

/-! ### The rank of reduced zeroth homology -/

section Rank

variable {R : Type u} [Ring R] [StrongRankCondition R] {X : Type u} [TopologicalSpace X]

/-- **The rank of the reduced zeroth homology of the double loop space** is the number of
nontrivial elements of `π₂(X, x)`: with coefficients in a ring with the strong rank condition,
such as a field or `ℤ`, `H~₀(Ω²X; R)` is free on the classes `[γ] - [1]`, one for each nontrivial
element of `π₂(X, x)`. -/
theorem rank_doubleLoopSpaceReducedHomology₀ (x : X) :
    Module.rank R ((reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) = Cardinal.mk {a : π_ 2 X x // a ≠ 1} := by
  rw [rank_reducedSingularHomologyFunctor_zero (Path.refl (Path.refl x))]
  exact Cardinal.mk_congr ((zerothHomotopyDoubleLoopSpaceEquiv x).subtypeEquiv fun c ↦ by
    rw [← zerothHomotopyDoubleLoopSpaceEquiv_mk_refl x,
      (zerothHomotopyDoubleLoopSpaceEquiv x).injective.ne_iff])

/-- **The dimension of the reduced zeroth homology of the double loop space.** Over a ring with the
strong rank condition, `H~₀(Ω²X; R)` has rank one less than the order of `π₂(X, x)` when this group
is finite; when it is infinite, both sides are `0`. -/
theorem finrank_doubleLoopSpaceReducedHomology₀ (x : X) :
    Module.finrank R ((reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) = Nat.card (π_ 2 X x) - 1 := by
  rw [finrank_reducedSingularHomologyFunctor_zero (Path.refl (Path.refl x)),
    Nat.card_congr (zerothHomotopyDoubleLoopSpaceEquiv x)]

namespace MooreLoopSpace

/-- **The rank of the reduced zeroth homology of the double Moore loop space** is the number of
nontrivial elements of `π₂(X, x)`, over a ring with the strong rank condition. -/
theorem rank_doubleReducedHomology₀ (x : X) :
    Module.rank R ((reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))) =
      Cardinal.mk {a : π_ 2 X x // a ≠ 1} := by
  rw [rank_reducedSingularHomologyFunctor_zero (1 : MooreLoopSpace (MooreLoopSpace X x) 1)]
  exact Cardinal.mk_congr ((zerothHomotopyDoubleEquiv x).subtypeEquiv fun c ↦ by
    rw [← zerothHomotopyDoubleEquiv_mk_one x, (zerothHomotopyDoubleEquiv x).injective.ne_iff])

/-- **The dimension of the reduced zeroth homology of the double Moore loop space.** Over a ring
with the strong rank condition, it has rank one less than the order of `π₂(X, x)` when this group is
finite; when it is infinite, both sides are `0`. -/
theorem finrank_doubleReducedHomology₀ (x : X) :
    Module.finrank R ((reducedSingularHomologyFunctor (ModuleCat.of R R) 0).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))) = Nat.card (π_ 2 X x) - 1 := by
  rw [finrank_reducedSingularHomologyFunctor_zero (1 : MooreLoopSpace (MooreLoopSpace X x) 1),
    Nat.card_congr (zerothHomotopyDoubleEquiv x)]

end MooreLoopSpace

end Rank

end TauCeti
