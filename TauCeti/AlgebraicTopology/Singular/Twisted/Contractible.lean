/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Disk
public import TauCeti.AlgebraicTopology.Singular.DiskSphere
public import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Naturality
public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Zero

/-!
# Relative homology with local coefficients of a pair with contractible ambient space

Let `(X, A)` be a pair whose ambient space `X` is contractible. Every local coefficient system `L`
on `X` is then constant: a contraction `H` of `X` onto a point `x` identifies `L` with the
constant system at its fibre `L x` (`TauCeti.LocalCoefficientSystem.isoConstantOfHomotopy`). So
relative homology with coefficients in `L` is ordinary relative singular homology with coefficients
in `L x` (`TopPair.twistedHomologyIsoOfHomotopy`).

For the disk pair `(Dⁿ, Sⁿ⁻¹)` this carries over the vanishing outside degree `n`:
`Hₖ(Dⁿ, Sⁿ⁻¹; L) = 0` for `k ≠ n` (`TopPair.isZero_twistedHomology_diskBoundaryPair_of_ne`). This is
the disk computation behind cellular homology with local coefficients, where the characteristic
maps of the `n`-cells of a CW complex identify the relative homology of consecutive skeleta with
that of a disjoint union of disk pairs.

## Main results

* `TopPair.twistedHomologyIsoOfHomotopy`: `Hₖ(X, A; L) ≅ Hₖ(X, A; L x)` for a contraction of `X`
  onto `x`.
* `TopPair.isZero_twistedHomology_diskBoundaryPair_of_ne`: `Hₖ(Dⁿ, Sⁿ⁻¹; L) = 0` for `k ≠ n`.
* `TauCeti.twistedHomologyDiskBoundaryPairIso`: `Hₙ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)`, by transport along the
  straight-line contraction `TauCeti.diskContraction` onto the centre.
* `TopPair.twistedHomologyIsoOfHomotopy_hom_naturality`: the identification
  `Hₖ(X, A; L) ≅ Hₖ(X, A; L x)` is natural in the local system.
* `TauCeti.twistedHomologyDiskBoundaryPairIso_hom_naturality`,
  `TauCeti.twistedHomologyDiskBoundaryPairIso_inv_naturality`: the identification
  `Hₙ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)` is natural in the local system, carrying the map induced by a morphism
  `η` of local systems to the component of `η` at the centre; elementwise, this is
  `TauCeti.twistedHomologyCoefficientMap_twistedHomologyDiskBoundaryPairIso_inv_apply`.
* `TauCeti.twistedHomologyDiskBoundaryPairIso_constantFunctor_hom`: on a constant system it is the
  comparison with ordinary relative homology followed by
  `TauCeti.singularHomologyDiskBoundaryPairIso`.
* `TauCeti.twistedHomologyDiskBoundaryPairIso_zero_inv`: in dimension zero, its inverse sends a
  coefficient over the point `D⁰` to its class in zeroth homology.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Corollary 2.24, and Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem

universe u v w

namespace TopPair

variable {R : Type u} [Ring R]

/-- **Relative homology with local coefficients of a pair with contractible ambient space**: a
homotopy `H` from the identity of the ambient space `X` to the constant map at `x` identifies
`Hₖ(X, A; L)` with the ordinary relative singular homology `Hₖ(X, A; L x)`, through the
identification of `L` with the constant system at `L x` by transport along the paths traced by
`H`. -/
def twistedHomologyIsoOfHomotopy (P : TopPair.{v}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) (k : ℕ) :
    P.twistedHomology L k ≅ P.singularHomology (L.obj (FundamentalGroupoid.mk x)) k :=
  asIso (P.twistedHomologyCoefficientMap (isoConstantOfHomotopy H L).hom k) ≪≫
    P.twistedHomologyConstantIso _ k

/-- `TopPair.twistedHomologyIsoOfHomotopy` is the change of coefficients along the identification
of `L` with a constant system, followed by the comparison of relative twisted homology with
constant coefficients and ordinary relative singular homology. -/
lemma twistedHomologyIsoOfHomotopy_hom (P : TopPair.{v}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) (k : ℕ) :
    (P.twistedHomologyIsoOfHomotopy H L k).hom =
      P.twistedHomologyCoefficientMap (isoConstantOfHomotopy H L).hom k ≫
        (P.twistedHomologyConstantIso _ k).hom :=
  (rfl)

/-- The inverse of `TopPair.twistedHomologyIsoOfHomotopy` is the comparison of ordinary relative
singular homology with relative twisted homology with constant coefficients, followed by the
change of coefficients from the constant system back to `L`. -/
lemma twistedHomologyIsoOfHomotopy_inv (P : TopPair.{v}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) (k : ℕ) :
    (P.twistedHomologyIsoOfHomotopy H L k).inv =
      (P.twistedHomologyConstantIso (L.obj (FundamentalGroupoid.mk x)) k).inv ≫
        P.twistedHomologyCoefficientMap (isoConstantOfHomotopy H L).inv k := by
  apply Iso.inv_ext
  rw [twistedHomologyIsoOfHomotopy_hom, Category.assoc, Iso.hom_inv_id_assoc,
    twistedHomologyCoefficientMap_hom_inv_id]

/-- **The identification of the relative homology of a pair with contractible ambient space is
natural in the local system.** For a null-homotopy `H` of the identity of the ambient space onto
`x`, the identifications `Hₖ(X, A; L) ≅ Hₖ(X, A; L x)` of `TopPair.twistedHomologyIsoOfHomotopy`
carry the map induced by a morphism `η : L ⟶ L'` of local coefficient systems to the change of
coefficients along its component `η x`. -/
@[reassoc]
theorem twistedHomologyIsoOfHomotopy_hom_naturality (P : TopPair.{v}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    {L L' : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ L') (k : ℕ) :
    P.twistedHomologyCoefficientMap η k ≫ (P.twistedHomologyIsoOfHomotopy H L' k).hom =
      (P.twistedHomologyIsoOfHomotopy H L k).hom ≫
        P.singularHomologyCoefficientMap (η.app (FundamentalGroupoid.mk x)) k := by
  rw [twistedHomologyIsoOfHomotopy_hom, twistedHomologyIsoOfHomotopy_hom,
    ← twistedHomologyCoefficientMap_comp_assoc, isoConstantOfHomotopy_hom_naturality,
    twistedHomologyCoefficientMap_comp_assoc, twistedHomologyConstantIso_hom_naturality,
    singularHomologyCoefficientMap_def, Category.assoc]

/-- **The relative homology of a disk with local coefficients vanishes outside its dimension**:
`Hₖ(Dⁿ, Sⁿ⁻¹; L) = 0` for `k ≠ n` and every local coefficient system `L` on `Dⁿ`. -/
theorem isZero_twistedHomology_diskBoundaryPair_of_ne {n k : ℕ} (hk : k ≠ n)
    (L : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst) :
    IsZero ((diskBoundaryPair.{v} n).twistedHomology L k) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic (diskBoundaryPair.{v} n).fst
  exact (isZero_singularHomology_diskBoundaryPair_of_ne _ hk).of_iso
    ((diskBoundaryPair.{v} n).twistedHomologyIsoOfHomotopy H L k)

end TopPair

namespace TauCeti

variable {R : Type u} [Ring R]

/-- **The relative homology of the disk with local coefficients in its dimension** is the fibre of
the system over the centre: `Hₙ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)`. It is the identification of `L` with the
constant system `L(0)` by transport along the straight-line contraction onto the centre, followed
by `TauCeti.singularHomologyDiskBoundaryPairIso`. -/
def twistedHomologyDiskBoundaryPairIso (n : ℕ)
    (L : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst) :
    (diskBoundaryPair.{v} n).twistedHomology L n ≅ L.obj (FundamentalGroupoid.mk (diskCenter n)) :=
  (diskBoundaryPair.{v} n).twistedHomologyIsoOfHomotopy (diskContraction n) L n ≪≫
    singularHomologyDiskBoundaryPairIso _ n

/-- `TauCeti.twistedHomologyDiskBoundaryPairIso` is the identification of the coefficients with a
constant system along the straight-line contraction `TauCeti.diskContraction`, followed by the
computation of the relative homology of the disk with constant coefficients. -/
lemma twistedHomologyDiskBoundaryPairIso_hom (n : ℕ)
    (L : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst) :
    (twistedHomologyDiskBoundaryPairIso n L).hom =
      ((diskBoundaryPair.{v} n).twistedHomologyIsoOfHomotopy (diskContraction n) L n).hom ≫
        (singularHomologyDiskBoundaryPairIso
          (L.obj (FundamentalGroupoid.mk (diskCenter n))) n).hom :=
  (rfl)

/-- The inverse of `TauCeti.twistedHomologyDiskBoundaryPairIso` is the inverse computation of the
relative homology of the disk with constant coefficients, followed by the inverse identification of
the coefficients with a constant system along `TauCeti.diskContraction`. -/
lemma twistedHomologyDiskBoundaryPairIso_inv (n : ℕ)
    (L : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst) :
    (twistedHomologyDiskBoundaryPairIso n L).inv =
      (singularHomologyDiskBoundaryPairIso
          (L.obj (FundamentalGroupoid.mk (diskCenter n))) n).inv ≫
        ((diskBoundaryPair.{v} n).twistedHomologyIsoOfHomotopy (diskContraction n) L n).inv :=
  (rfl)

/-- **The identification of the relative homology of a disk with local coefficients is natural in
the local system.** The identifications `Hₙ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)` of
`TauCeti.twistedHomologyDiskBoundaryPairIso` carry the map induced by a morphism `η : L ⟶ L'` of
local coefficient systems on the disk to the component of `η` at the centre. -/
@[reassoc]
theorem twistedHomologyDiskBoundaryPairIso_hom_naturality (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst} (η : L ⟶ L') :
    (diskBoundaryPair.{v} n).twistedHomologyCoefficientMap η n ≫
        (twistedHomologyDiskBoundaryPairIso n L').hom =
      (twistedHomologyDiskBoundaryPairIso n L).hom ≫
        η.app (FundamentalGroupoid.mk (diskCenter n)) := by
  rw [twistedHomologyDiskBoundaryPairIso_hom, twistedHomologyDiskBoundaryPairIso_hom]
  refine (TopPair.twistedHomologyIsoOfHomotopy_hom_naturality_assoc (diskBoundaryPair.{v} n)
    (diskContraction n) η n _).trans ?_
  rw [singularHomologyDiskBoundaryPairIso_hom_coefficient_naturality, Category.assoc]

/-- The inverse form of `TauCeti.twistedHomologyDiskBoundaryPairIso_hom_naturality`: a coefficient
over the centre is carried by the component of `η` at the centre to the coefficient whose class is
the image under `η` of its class. -/
@[reassoc]
theorem twistedHomologyDiskBoundaryPairIso_inv_naturality (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst} (η : L ⟶ L') :
    η.app (FundamentalGroupoid.mk (diskCenter n)) ≫ (twistedHomologyDiskBoundaryPairIso n L').inv =
      (twistedHomologyDiskBoundaryPairIso n L).inv ≫
        (diskBoundaryPair.{v} n).twistedHomologyCoefficientMap η n := by
  rw [Iso.comp_inv_eq, Category.assoc, twistedHomologyDiskBoundaryPairIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- The elementwise form of `TauCeti.twistedHomologyDiskBoundaryPairIso_inv_naturality`: the change
of coefficients along `η` of the class that `TauCeti.twistedHomologyDiskBoundaryPairIso` attaches to
a coefficient `x` over the centre is the class it attaches to the component of `η` at `x`. -/
theorem twistedHomologyCoefficientMap_twistedHomologyDiskBoundaryPairIso_inv_apply (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} n).fst} (η : L ⟶ L')
    (x : L.obj (FundamentalGroupoid.mk (diskCenter n))) :
    (diskBoundaryPair.{v} n).twistedHomologyCoefficientMap η n
        ((twistedHomologyDiskBoundaryPairIso n L).inv x) =
      (twistedHomologyDiskBoundaryPairIso n L').inv (η.app _ x) := by
  have h := ConcreteCategory.congr_hom (twistedHomologyDiskBoundaryPairIso_inv_naturality n η) x
  simp only [ConcreteCategory.comp_apply] at h
  exact h.symm

/-- On a constant system, the identification `Hₙ(Dⁿ, Sⁿ⁻¹; M) ≅ M` of
`TauCeti.twistedHomologyDiskBoundaryPairIso` is the comparison with ordinary relative homology
followed by `TauCeti.singularHomologyDiskBoundaryPairIso`. -/
theorem twistedHomologyDiskBoundaryPairIso_constantFunctor_hom (n : ℕ) (M : ModuleCat.{max v w} R) :
    (twistedHomologyDiskBoundaryPairIso n
        ((constantFunctor (diskBoundaryPair.{v} n).fst).obj M)).hom =
      ((diskBoundaryPair.{v} n).twistedHomologyConstantIso M n).hom ≫
        (singularHomologyDiskBoundaryPairIso M n).hom := by
  rw [twistedHomologyDiskBoundaryPairIso_hom]
  refine congrArg (· ≫ _) ((TopPair.twistedHomologyIsoOfHomotopy_hom _ _ _ _).trans ?_)
  -- The fibre of the constant system over the centre is `M` only up to unfolding, so the identity
  -- coefficient change is removed by `exact` rather than by rewriting.
  exact (congrArg (· ≫ _) ((congrArg (fun η ↦ (diskBoundaryPair.{v} n).twistedHomologyCoefficientMap
    η n) (isoConstantOfHomotopy_constantFunctor_hom (diskContraction n) M)).trans
      (TopPair.twistedHomologyCoefficientMap_id _ _ n))).trans (Category.id_comp _)

/-- The inverse form of `TauCeti.twistedHomologyDiskBoundaryPairIso_constantFunctor_hom`. -/
theorem twistedHomologyDiskBoundaryPairIso_constantFunctor_inv (n : ℕ) (M : ModuleCat.{max v w} R) :
    (twistedHomologyDiskBoundaryPairIso n
        ((constantFunctor (diskBoundaryPair.{v} n).fst).obj M)).inv =
      (singularHomologyDiskBoundaryPairIso M n).inv ≫
        ((diskBoundaryPair.{v} n).twistedHomologyConstantIso M n).inv := by
  rw [twistedHomologyDiskBoundaryPairIso_inv]
  refine congrArg (_ ≫ ·) ((TopPair.twistedHomologyIsoOfHomotopy_inv _ _ _ _).trans ?_)
  -- As for the forward map, the identity coefficient change is removed by `exact`.
  exact (congrArg (_ ≫ ·) ((congrArg (fun η ↦ (diskBoundaryPair.{v} n).twistedHomologyCoefficientMap
    η n) (isoConstantOfHomotopy_constantFunctor_inv (diskContraction n) M)).trans
      (TopPair.twistedHomologyCoefficientMap_id _ _ n))).trans (Category.comp_id _)

/-- **The relative homology of the point with local coefficients.** In dimension zero, the inverse
of the identification `H₀(D⁰, ∅; L) ≅ L(0)` of `TauCeti.twistedHomologyDiskBoundaryPairIso` sends
a coefficient over the point `D⁰` to its class in `H₀(D⁰; L)`, read in the relative homology of the
pair `(D⁰, ∅)`. -/
theorem twistedHomologyDiskBoundaryPairIso_zero_inv
    (L : LocalCoefficientSystem.{u, v, max v w} R (diskBoundaryPair.{v} 0).fst) :
    (twistedHomologyDiskBoundaryPairIso 0 L).inv =
      ιTwistedHomology₀ L (diskCenter 0) ≫ (diskBoundaryPair.{v} 0).twistedHomologyπ L 0 := by
  let P := diskBoundaryPair.{v} 0
  let M := L.obj (FundamentalGroupoid.mk (diskCenter.{v} 0))
  have hπ : P.singularHomologyπ M 0 ≫ (P.twistedHomologyConstantIso M 0).inv =
      (twistedHomologyConstantIso P.fst M 0).inv ≫
        P.twistedHomologyπ ((constantFunctor P.fst).obj M) 0 := by
    -- The two presentations of the homology of `D⁰` agree only up to unfolding the pair, so the
    -- isomorphisms are moved across by unification rather than by rewriting.
    exact (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
      (TopPair.twistedHomologyπ_comp_twistedHomologyConstantIso_hom P M 0).symm))
  have hη : (isoConstantOfHomotopy (diskContraction 0) L).inv.app
      (FundamentalGroupoid.mk (diskCenter.{v} 0)) = 𝟙 _ :=
    (isoConstantOfHomotopy_inv_app (diskContraction 0) L (𝟙 _)).trans (L.map_id _)
  rw [twistedHomologyDiskBoundaryPairIso_inv, singularHomologyDiskBoundaryPairIso_zero_inv]
  -- The disk `D⁰` of the pair is `TopCat.disk 0` only up to unfolding the pair, so the goal is not
  -- type-correct at instance transparency; the composites are matched by unification.
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) (TopPair.twistedHomologyIsoOfHomotopy_inv _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hπ).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (TopPair.twistedHomologyπ_comp_twistedHomologyCoefficientMap _ _ _))))))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((singularHomology₀Section_twistedHomologyConstantIso_inv_assoc _ _ _).trans
      ((ιTwistedHomology₀_coefficientMap _ _ _).trans ?_))))
  exact (congrArg (· ≫ _) hη).trans (Category.id_comp _)

end TauCeti
