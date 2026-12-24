/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Descent
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.PrimitiveRoot
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Rank

/-!
# The multiplicative level problem where the level is invertible

Let `N ≥ 1` and let `B` be a scheme on which `N` is invertible. A multiplicative level structure of
level `N` on an elliptic curve `E/S` over `B` is a closed immersion of group schemes
`μ_{N,S} ↪ E[N]`. This file proves that the moduli problem of these structures is relatively
representable over `Ell/B`, finite étale and surjective of rank `J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)`,
where `J₂` is Jordan's totient function, and that it is rigid for `N ≥ 4`. The base `B` need not
contain a primitive `N`-th root of unity.

The proof descends these statements from `[Γ₁(N)]`. There is a finite étale surjective `B' ⟶ B` such
that `μ_N` has a primitive section `ζ` over `B'` (`GroupScheme.exists_isPrimitiveSection`). Over
`Ell/B'`, evaluation at `ζ` is an isomorphism from the multiplicative level problem to `[Γ₁(N)]`
(`ModuliProblem.multiplicativeLevelIsoGammaOne`), which is finite étale and rigid for `N ≥ 4`. As
multiplicative level structures satisfy fpqc descent, relative representability, finiteness,
étaleness and rigidity descend to `Ell/B`. The isomorphism itself depends on `ζ`, so this does not
identify the two problems over `Ell/B`.

The rank is the number of closed immersions `μ_N ↪ E[N]` for an elliptic curve `E` over an
algebraically closed field (`EllipticCurveGeom.natCard_muImmersion`). Since it is positive, the
problem is surjective over `Ell/B`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.multiplicativeLevelRelRepData hN`: schemes representing
  the multiplicative level problem relatively over `Ell/B`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.natCard_muImmersion`: over a separably closed field
  in which `N` is invertible, there are `J₂(N)` closed immersions of group schemes `μ_N ↪ E[N]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_multiplicativeLevel`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_multiplicativeLevel` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_multiplicativeLevel`: the
  multiplicative level problem is finite étale and surjective over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.finrank_multiplicativeLevel_rep_hom`: its rank is
  `J₂(N)`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_multiplicativeLevel`: it is rigid for `N ≥ 4`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.7 and Chapter 4.
* M. Fütterer, *Motivic p-adic L-functions for families of modular forms*, doctoral thesis,
  Heidelberg, 2018, Chapter II §3.4, pp. 95–96: the multiplicative marking `μ_N ↪ E[N]`.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open ArithmeticFunction (jordanTotient)

universe u

namespace TauCeti.AlgebraicGeometry

variable {N : ℕ} [NeZero N]

/-- **The number of multiplicative level structures.** Over a separably closed field in which `N` is
invertible, an elliptic curve `E` has `J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)` closed immersions of group
schemes `μ_N ↪ E[N]`, as many as points of exact order `N`. -/
theorem EllipticCurveGeom.natCard_muImmersion {K : Type u} [Field K] [IsSepClosed K]
    (E : EllipticCurveGeom (Spec (.of K))) (hN : (N : K) ≠ 0) :
    (Nat.card {α : (GroupScheme.mu (Spec (.of K)) N).X ⟶ (E.torsion N).X //
      IsMonHom α ∧ IsClosedImmersion α.left} : ℤ) = jordanTotient 2 N := by
  have : NeZero (N : K) := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  rw [Nat.card_congr (muImmersionEquivExactOrder hζ.isPrimitiveSection),
    E.natCard_isOfExactOrder hN]

namespace ModuliProblem

variable {B : Scheme.{u}}

/-- **Comparison with `[Γ₁(N)]` over a cover.** Let `p : B' ⟶ B` be surjective, flat and
quasi-compact, and suppose that `μ_N` has a primitive section over `B'`. A property of morphisms
which descends along such covers holds for the multiplicative level problem over `Ell/B` exactly
when it holds for `[Γ₁(N)]` over `Ell/B'`. -/
theorem hasProperty_multiplicativeLevel_iff_gammaOne {B' : Scheme.{u}} (p : B' ⟶ B) [Surjective p]
    [Flat p] [QuasiCompact p] {ζ : 𝟙_ (Over B') ⟶ (GroupScheme.mu B' N).X}
    (hζ : GroupScheme.IsPrimitiveSection ζ) (D : (multiplicativeLevel B N).RelRepData)
    (W : MorphismProperty Scheme.{u}) [W.RespectsIso]
    [W.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    D.HasProperty W ↔ (gammaOneRelRepData B' N).HasProperty W := by
  let D' := (gammaOneRelRepData B' N).ofIso (multiplicativeLevelIsoGammaOne hζ).symm
  rw [← hasProperty_multiplicativeLevel_iff_of_cover p D D' W]
  exact D'.hasProperty_iff_of_iso _ (multiplicativeLevelIsoGammaOne hζ) W

variable (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

include hN in
/-- Where `N` is invertible, the multiplicative level problem is relatively representable. -/
theorem nonempty_relRepData_multiplicativeLevel :
    Nonempty (multiplicativeLevel B N).RelRepData := by
  obtain ⟨B', p, ζ, _, _, _, hζ⟩ := GroupScheme.exists_isPrimitiveSection hN
  have hD' : ((gammaOneRelRepData B' N).ofIso
      (multiplicativeLevelIsoGammaOne hζ).symm).HasProperty @IsAffineHom := by
    refine (RelRepData.hasProperty_iff _).mpr fun X ↦ ?_
    have := (RelRepData.hasProperty_iff _).mp (hasProperty_isFinite_gammaOneRelRepData B' N) X
    rw [RelRepData.ofIso_rep]
    infer_instance
  obtain ⟨D, -⟩ := exists_relRepData_multiplicativeLevel_of_cover p _ hD'
  exact ⟨D⟩

/-- **Relative representability of the multiplicative level problem** where `N` is invertible: for
every elliptic curve `E/S` over `B`, a scheme over `S` whose points with values in `T` are the
closed immersions of group schemes `μ_{N,T} ↪ E_T[N]`. -/
noncomputable def multiplicativeLevelRelRepData : (multiplicativeLevel B N).RelRepData :=
  (nonempty_relRepData_multiplicativeLevel hN).some

variable (D : (multiplicativeLevel B N).RelRepData)
include hN

/-- **The multiplicative level problem is finite over `Ell/B`** where `N` is invertible. -/
theorem hasProperty_isFinite_multiplicativeLevel : D.HasProperty @IsFinite := by
  obtain ⟨B', p, ζ, _, _, _, hζ⟩ := GroupScheme.exists_isPrimitiveSection hN
  exact (hasProperty_multiplicativeLevel_iff_gammaOne p hζ D _).mpr
    (hasProperty_isFinite_gammaOneRelRepData B' N)

/-- **The multiplicative level problem is étale over `Ell/B`** where `N` is invertible. -/
theorem hasProperty_etale_multiplicativeLevel : D.HasProperty @Etale := by
  obtain ⟨B', p, ζ, _, _, _, hζ⟩ := GroupScheme.exists_isPrimitiveSection hN
  exact (hasProperty_multiplicativeLevel_iff_gammaOne p hζ D _).mpr
    (hasProperty_etale_gammaOneRelRepData B' N hζ.natCast_residueField_ne_zero)

/-- **The rank of the multiplicative level problem.** Where `N` is invertible on `B`, every scheme
representing the multiplicative level problem over an object `(E/S)` of `Ell/B` has rank
`J₂(N) = N² ∏_{p ∣ N} (1 - p⁻²)` over `S`
(see `ArithmeticFunction.jordanTotient_eq_prod` for the product formula). -/
theorem finrank_multiplicativeLevel_rep_hom (X : EllObj B) (s : X.base) :
    ((D.rep X).hom.finrank s : ℤ) = jordanTotient 2 N := by
  refine D.finrank_rep_hom_eq (hasProperty_isFinite_multiplicativeLevel hN D)
    (hasProperty_etale_multiplicativeLevel hN D) (fun {K} _ _ b E ↦ ?_) X s
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  rw [Nat.card_congr (multiplicativeLevelEquiv _)]
  exact E.natCard_muImmersion <| (Spec.natCast_residueField_ne_zero_iff p).mp
    (b.natCast_residueField_ne_zero_iff.mpr (hN _))

/-- **The multiplicative level problem is surjective over `Ell/B`** where `N` is invertible: every
elliptic curve has a multiplicative level structure in each geometric fibre. -/
theorem hasProperty_surjective_multiplicativeLevel : D.HasProperty @Surjective := by
  refine D.hasProperty_iff.mpr fun X ↦ ⟨fun s ↦ not_not.mp fun h ↦ ?_⟩
  have := D.hasProperty_iff.mp (hasProperty_isFinite_multiplicativeLevel hN D) X
  have := D.hasProperty_iff.mp (hasProperty_etale_multiplicativeLevel hN D) X
  -- the rank vanishes outside the image, but it is `J₂(N) > 0`
  have h0 := finrank_multiplicativeLevel_rep_hom hN D X s
  rw [((D.rep X).hom.finrank_eq_zero_iff_notMem_range s).mpr h] at h0
  exact (ArithmeticFunction.jordanTotient_pos two_ne_zero (NeZero.ne N)).ne h0

/-- **Multiplicative level structures are rigid for `N ≥ 4`** where `N` is invertible: an
automorphism of an elliptic curve which fixes a closed immersion `μ_N ↪ E[N]` is the identity. -/
theorem isRigid_multiplicativeLevel (h4 : 4 ≤ N) : (multiplicativeLevel B N).IsRigid := by
  obtain ⟨B', p, ζ, _, _, _, hζ⟩ := GroupScheme.exists_isPrimitiveSection hN
  exact (isRigid_multiplicativeLevel_iff_of_cover p).mp <|
    (isRigid_gammaOne B' N hζ.natCast_residueField_ne_zero h4).of_hom
      (multiplicativeLevelIsoGammaOne hζ).hom

end ModuliProblem

end TauCeti.AlgebraicGeometry
