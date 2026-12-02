/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Kunneth
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Cochain
public import TauCeti.Algebra.Homology.PrincipalIdealRing

/-!
# The Künneth sequence of a twisted complex over a principal ideal domain

Let `m` be a twisting cocycle on a finite set `P` graded by `ind`, with values in a differential
graded algebra `A` over a commutative ring `R`, and let `(ℳ, dM)` be a differential graded right
module over `A` on which every entry of `m` acts by a scalar, `α · m x y = c x y • α` for a matrix
`c` over `R`. Then the twisted complex `ℳ ⊗ ⟨P⟩` is the tensor product `𝒞 ⊗ 𝒦_c` of the underlying
cochain complex `𝒞` of the coefficients with the complex `𝒦_c` of free `R`-modules on `P` whose
differential has the matrix `c` (`TauCeti.TwistingCocycle.twistedCochainComplexMatrixTensorIso`).
Over a semisimple ring, for instance a field, the Künneth map is then an isomorphism
(`TauCeti.TwistingCocycle.twistedHomologyKunnethIso`).

This file treats a principal ideal domain `R`, such as `ℤ`, where torsion in the homology of the
coefficients and of `𝒦_c` creates homology of the twisted complex that the cross products do not
reach. The cycles of the free complex `𝒦_c` and the quotients of its terms by them are free, so
the Künneth sequence of cochain complexes (`CochainComplex.homologyKunnethShortComplex_shortExact`)
applies to `𝒞 ⊗ 𝒦_c`. Transported along `twistedCochainComplexMatrixTensorIso`, it gives the
**Künneth sequence of the twisted complex**

`0 ⟶ ⨁_{p + q = n} Hᵖ(ℳ) ⊗ H^q(𝒦_c) ⟶ Hⁿ(ℳ ⊗ ⟨P⟩) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(ℳ), H^q(𝒦_c)) ⟶ 0`

(`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex_shortExact`), with no hypothesis on
the coefficients. It splits when the cycles of the coefficient complex split off its terms
(`TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplexSplitting`), for instance when its
terms are free, as for chains with integer coefficients. In the homological degrees `H_k = H^{-k}`
the last term is `⨁_{a + b = k - 1} Tor₁(H_a(ℳ), H_b(𝒦_c))`.

The main case is the image `ε ∘ m` of a twisting cocycle under the trivial action of an
augmentation `ε : A → R`, whose entries act by the scalars `ε(m x y)` on every module, with the
augmented complex of `m` (`TauCeti.TwistingCocycle.augmentedCochainComplex`) for `𝒦_c`. For the
Barraud–Cornea cocycle of a Morse function and the DG local system of a trivial fibration, this is
the Künneth theorem for DG Morse homology over `ℤ`.

## Main definitions

In the namespace `TauCeti.TwistingCocycle`:

* `twistedHomologyToTor`: the map `Hⁿ(ℳ ⊗ ⟨P⟩) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(ℳ), H^q(𝒦_c))`.
* `twistedHomologyKunnethShortComplex`: the Künneth short complex of the twisted complex.
* `twistedHomologyKunnethShortComplexSplitting`: its splitting when the cycles of the coefficients
  split off their terms.

## Main results

* `TauCeti.TwistingCocycle.twistedHomologyKunnethShortComplex_shortExact`: **the Künneth sequence
  of a twisted complex** over a principal ideal domain.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.3, the Künneth formula.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 7.
-/

public section

noncomputable section

open CategoryTheory MulOpposite HomologicalComplex

namespace TauCeti

universe u uA

namespace TwistingCocycle

variable {R : Type u} {A : Type uA} {M : Type u}
  [CommRing R] [NoZeroDivisors R] [IsPrincipalIdealRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {P : Type u} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM) (m : TwistingCocycle 𝒜 d P ind)
  (c : Matrix P P R) (hc : ∀ x y, c x y ≠ 0 → -ind y = -ind x + 1) (hcc : c * c = 0)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒞" => gradedCochainComplex ℳ dM hM.isHomogeneous fun _ x ↦ hM.sq_zero x

/-- The complex of the graded matrix `c`, the generator `x` sitting in degree `-ind x`. -/
local notation "𝒦" => gradedMatrixComplex (fun x ↦ -ind x) c hc hcc

/-- The twisted complex of `m`. -/
local notation "𝒯" => m.twistedCochainComplex dM hM

/-- The map `Hⁿ(ℳ ⊗ ⟨P⟩) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(ℳ), H^q(𝒦_c))` of the Künneth sequence of the
twisted complex of a cocycle acting by scalars: the map in homology of the inverse of
`twistedCochainComplexMatrixTensorIso`, followed by the map to `Tor₁` of the Künneth sequence of
cochain complexes (`CochainComplex.homologyToTor`). -/
def twistedHomologyToTor (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    (𝒯).homology n ⟶ CochainComplex.homologyTor 𝒞 𝒦 (n + 1) :=
  homologyMap (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc).inv n ≫
    CochainComplex.homologyToTor 𝒞 𝒦 n

/-- The map in homology of `twistedCochainComplexMatrixTensorIso`, followed by
`twistedHomologyToTor`, is the map to `Tor₁` of the Künneth sequence of `𝒞 ⊗ 𝒦_c`. -/
@[reassoc (attr := simp)]
theorem homologyMap_twistedCochainComplexMatrixTensorIso_hom_comp_twistedHomologyToTor
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    homologyMap (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc).hom n ≫
        twistedHomologyToTor hM m c hc hcc hmc n =
      CochainComplex.homologyToTor 𝒞 𝒦 n := by
  rw [twistedHomologyToTor, ← Category.assoc, ← homologyMap_comp, Iso.hom_inv_id, homologyMap_id,
    Category.id_comp]

/-- The Künneth short complex of the twisted complex of a cocycle acting by scalars,

`⨁_{p + q = n} Hᵖ(ℳ) ⊗ H^q(𝒦_c) ⟶ Hⁿ(ℳ ⊗ ⟨P⟩) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(ℳ), H^q(𝒦_c))`.

Its first map is the Künneth map `HomologicalComplex.homologyKunneth`, assembled from the cross
products, followed by the map in homology of `twistedCochainComplexMatrixTensorIso`, and its second
map is `twistedHomologyToTor`. -/
abbrev twistedHomologyKunnethShortComplex (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α)
    (n : ℤ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk
    (homologyKunneth 𝒞 𝒦 n ≫
      homologyMap (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc).hom n)
    (twistedHomologyToTor hM m c hc hcc hmc n) <| by
      rw [Category.assoc,
        homologyMap_twistedCochainComplexMatrixTensorIso_hom_comp_twistedHomologyToTor,
        CochainComplex.homologyKunneth_comp_homologyToTor]

/-- The Künneth short complex of the cochain complexes `𝒞` and `𝒦_c` is that of the twisted complex,
through the isomorphism induced in homology by `twistedCochainComplexMatrixTensorIso`. -/
private def kunnethShortComplexIso (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    CochainComplex.homologyKunnethShortComplex 𝒞 𝒦 n ≅
      twistedHomologyKunnethShortComplex hM m c hc hcc hmc n :=
  ShortComplex.isoMk (Iso.refl _)
    (homologyMapIso (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc) n) (Iso.refl _)
    (Category.id_comp _)
    ((homologyMap_twistedCochainComplexMatrixTensorIso_hom_comp_twistedHomologyToTor
      hM m c hc hcc hmc n).trans (Category.comp_id _).symm)

/-- **The Künneth theorem for a twisted complex of a cocycle acting by scalars.** If every entry of
the twisting cocycle `m` acts on the coefficients `(ℳ, dM)` by a scalar, `α · m x y = c x y • α`,
and the ground ring `R` is a principal ideal domain, such as `ℤ`, then the sequence

`0 ⟶ ⨁_{p + q = n} Hᵖ(ℳ) ⊗ H^q(𝒦_c) ⟶ Hⁿ(ℳ ⊗ ⟨P⟩) ⟶ ⨁_{p + q = n + 1} Tor₁(Hᵖ(ℳ), H^q(𝒦_c)) ⟶ 0`

is exact, where `𝒦_c` is the complex of free modules on `P` whose differential has the matrix `c`.
No hypothesis is imposed on the coefficients: the cycles of `𝒦_c` and the quotients of its terms by
them are free (`HomologicalComplex.free_cycles_of_isPrincipalIdealRing`,
`HomologicalComplex.free_cokernel_iCycles_of_isPrincipalIdealRing`), which is what the Künneth
sequence of cochain complexes (`CochainComplex.homologyKunnethShortComplex_shortExact`) needs. -/
theorem twistedHomologyKunnethShortComplex_shortExact
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    (twistedHomologyKunnethShortComplex hM m c hc hcc hmc n).ShortExact :=
  ShortComplex.shortExact_of_iso (kunnethShortComplexIso hM m c hc hcc hmc n)
    (CochainComplex.homologyKunnethShortComplex_shortExact 𝒞 𝒦 n)

/-- **The Künneth sequence of the twisted complex splits** when, in addition, the cycles of the
coefficient complex split off its terms, for instance when its terms are projective over a
principal ideal domain. The splitting is transported from that of the Künneth sequence of cochain
complexes (`CochainComplex.homologyKunnethShortComplexSplitting`), which is built from chosen
splittings of the cycles and is not natural. -/
def twistedHomologyKunnethShortComplexSplitting [∀ p, IsSplitMono ((𝒞).iCycles p)]
    (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    (twistedHomologyKunnethShortComplex hM m c hc hcc hmc n).Splitting :=
  (CochainComplex.homologyKunnethShortComplexSplitting 𝒞 𝒦 n).ofIso
    (kunnethShortComplexIso hM m c hc hcc hmc n)

end TwistingCocycle

end TauCeti
