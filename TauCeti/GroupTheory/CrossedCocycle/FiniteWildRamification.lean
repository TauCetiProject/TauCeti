/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.FGContinuous
public import TauCeti.GroupTheory.CrossedCocycle.WildCutoff

/-!
# Finite wild ramification of crossed cocycles with values in an affine group

Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical, for example `ℤ_ℓ`, let `H`
be a Hopf algebra of finite type over a commutative ring `k`, and let `A` be a commutative algebra
over `k` and over `R`. The basic case is `k = R`. Let a group `Q` act on the group of `A`-points of
`H`, let `η : Γ → Q` be a homomorphism, and let `c` be a crossed cocycle of `Γ` with values in the
`A`-points of `H`. Let `P` be a compact subgroup of `Γ` whose pro-order is invertible in `R`, for
example a pro-`p` subgroup with `p ≠ ℓ`, such that `P ⊓ ker η` is open in `P`.

Suppose that `c` is continuous on `P` in the sense of Fargues and Scholze: for each `h ∈ H`, the
function `x ↦ c x h` on `P` is FG-continuous over `R` (`TauCeti.FGContinuous`). Then the wild cutoff
of `c`, the subgroup of `P` where both `c` and `η` are trivial, is open in `P`, so `c` takes
finitely many values on `P`
(`TauCeti.CrossedCocycle.finite_image_of_isOpen_wildCutoff_subgroupOf`). Indeed, `c` restricts to a
homomorphism on `P ⊓ ker η`, and this homomorphism has open kernel by
`MonoidHom.isOpen_ker_of_forall_fgContinuous`.

The ring `A` carries no topology, and no flatness or finiteness is assumed. So this is not a case of
`TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_of_hasNoSmallSubgroups`, whose coefficients are
a topological group with no small subgroups.

## Main results

* `TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_of_forall_fgContinuous`: the wild cutoff of
  a cocycle that is continuous on `P` is open in `P`. This does not need `P` to be compact, if the
  pro-order of `P ⊓ ker η` is invertible in `R`.
* `TauCeti.CrossedCocycle.isOpen_wildCutoff_subgroupOf_iff_forall_fgContinuous`: for compact `P`,
  the wild cutoff is open in `P` exactly when the cocycle is continuous on `P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1,
  Remark VIII.1.2 and the proof of Theorem VIII.1.3.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2 and §2.1.
-/

public section

namespace TauCeti.CrossedCocycle

variable {R k Γ Q H A : Type*} [CommRing R] [TopologicalSpace R] [IsNoetherianRing R] [Group Γ]
  [TopologicalSpace Γ] [Group Q] [CommRing k] [Ring H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing A] [Algebra k A] [Algebra R A] {I : Ideal R}
  {β : Q →* MulAut (WithConv (H →ₐ[k] A))} {η : Γ →* Q}
  {c : CrossedCocycle (β.comp η)} {P : Subgroup Γ}

/-- **Finite wild ramification.** Let `c` be a crossed cocycle with values in the `A`-points of a
Hopf algebra `H` of finite type over a commutative ring `k`, for an action through `η`. Let `A` also
be an algebra over a noetherian `I`-adic ring `R` with `I` in the Jacobson radical. Let `P` be a
subgroup such that `P ⊓ ker η` is open in `P` and has invertible pro-order in `R`. If `x ↦ c x h` is
FG-continuous on `P` for each `h : H`, then the wild cutoff of `c` is open in `P`.

If `P` is compact with invertible pro-order, so is `P ⊓ ker η`
(`TauCeti.HasUnitProOrder.of_isOpen`). -/
theorem isOpen_wildCutoff_subgroupOf_of_forall_fgContinuous (hI : IsAdic I)
    (hIj : I ≤ Ring.jacobson R) (hη : IsOpen (η.ker.subgroupOf P : Set P))
    (hP : HasUnitProOrder R (η.ker.subgroupOf P))
    (hc : ∀ h, FGContinuous R fun x : P ↦ (c x).ofConv h) :
    IsOpen ((c.wildCutoff P).subgroupOf P : Set P) :=
  (isOpen_wildCutoff_subgroupOf_iff_isOpen_ker hη).2 <|
    MonoidHom.isOpen_ker_of_forall_fgContinuous hI hIj hP fun h ↦ by
      simpa using (hc h).comp continuous_subtypeVal

/-- Let `c` be a crossed cocycle with values in the `A`-points of a Hopf algebra `H` of finite type
over a commutative ring `k`, for an action through `η`. Let `A` also be an algebra over a noetherian
`I`-adic ring `R` with `I` in the Jacobson radical. Let `P` be a compact subgroup whose pro-order is
invertible in `R`, such that `P ⊓ ker η` is open in `P`. The wild cutoff of `c` is open in `P`
exactly when `c` is continuous on `P`, that is, when `x ↦ c x h` is FG-continuous on `P` for each
`h : H`. -/
theorem isOpen_wildCutoff_subgroupOf_iff_forall_fgContinuous [SeparatelyContinuousMul P]
    (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R) (hPc : IsCompact (P : Set Γ))
    (hP : HasUnitProOrder R P) (hη : IsOpen (η.ker.subgroupOf P : Set P)) :
    IsOpen ((c.wildCutoff P).subgroupOf P : Set P) ↔
      ∀ h, FGContinuous R fun x : P ↦ (c x).ofConv h := by
  have := isCompact_iff_compactSpace.1 hPc
  exact ⟨fun h a ↦ .of_isLocallyConstant
      ((isLocallyConstant_of_isOpen_wildCutoff_subgroupOf h).comp fun g ↦ g.ofConv a),
    isOpen_wildCutoff_subgroupOf_of_forall_fgContinuous hI hIj hη (hP.of_isOpen hη)⟩

end TauCeti.CrossedCocycle
