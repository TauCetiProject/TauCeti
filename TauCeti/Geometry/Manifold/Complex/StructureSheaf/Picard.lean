/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Picard.Cohomology
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Units
public import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# The Picard group of a complex manifold

Let `X` be a complex manifold with structure sheaf `𝒪`. Its Picard group `Pic(X)` is the group of
isomorphism classes of invertible `𝒪`-modules, those which are locally free of rank one, under the
tensor product. This file specializes to `𝒪` the isomorphism of the Picard group of a
sheaf of rings with the first cohomology of its units:
`Pic(X) ≃* H¹(X, 𝒪ˣ)`.

Two holomorphic frames `s` and `t` of an invertible module over an open set `U` differ by a unique
holomorphic map `g : U → ℂˣ`, with `t = g • s`. For frames `eᵢ` over an open cover, these are the
transition functions `gᵢⱼ` with `eⱼ = gᵢⱼ • eᵢ`, which carry `j`-coordinates to `i`-coordinates.
The class of the module in `H¹(X, 𝒪ˣ)` is that of its torsor of frames, on which `𝒪ˣ` acts by
multiplication. In the convention of `CategoryTheory.Sheaf.Torsor.oneCocycle`, the cocycle of the
sections `eᵢ` of this torsor is `gᵢⱼ⁻¹`.

This is the description of the Picard group by sheaves of modules. The description by line bundles
is `TauCeti.ContMDiffPicardGroup`, the group of isomorphism classes of tensor-invertible `C^n`
vector bundle cores. The comparison of the two groups is not proved here.

## Main declarations

* `TauCeti.HolomorphicPicardGroup I X`: the Picard group of `X`.
* `TauCeti.HolomorphicPicardGroup.mulEquivSheafH`: the isomorphism `Pic(X) ≃* H¹(X, 𝒪ˣ)`.
* `TauCeti.holomorphicStructureSheaf.existsUnique_unitsLift_smul_eq`: the transition function of two
  frames.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (8.2), for smooth
  line bundles; the holomorphic case has the same proof.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- The Picard group of a complex manifold `X`: the isomorphism classes of invertible modules over
the sheaf of holomorphic functions, with the tensor product as multiplication. For the group of
isomorphism classes of line bundles, given by vector bundle cores, see
`TauCeti.ContMDiffPicardGroup`. -/
abbrev HolomorphicPicardGroup : Type 1 :=
  Sheaf.Pic (holomorphicStructureSheaf I X)

/-- **The Picard group of a complex manifold is `H¹(X, 𝒪ˣ)`**: the isomorphism sends an invertible
module to the class of its torsor of holomorphic frames. The inverse sends the class of a torsor to
the module glued from trivial lines along it. -/
abbrev HolomorphicPicardGroup.mulEquivSheafH :
    HolomorphicPicardGroup I X ≃* Multiplicative ((holomorphicUnitsSheaf I X).H 1) :=
  Sheaf.Pic.mulEquivSheafH.{0, 0} (holomorphicStructureSheaf I X)

namespace holomorphicStructureSheaf

variable {I X}

/-- Two holomorphic frames `s` and `t` of a sheaf of modules over `U` differ by a unique
holomorphic map `g : U → ℂˣ`, the transition function with `t = g • s`. -/
theorem existsUnique_unitsLift_smul_eq
    {M : SheafOfModules.{0} (SheafOfModules.ringCatSheaf (holomorphicStructureSheaf I X))}
    {U : Opens X} {s t : M.val.obj (op U)} (hs : SheafOfModules.IsFrame s)
    (ht : SheafOfModules.IsFrame t) :
    ∃! g : C^ω⟮I, U; 𝓘(ℂ), ℂˣ⟯,
      ((unitsLift I X U g : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ) :
        (holomorphicStructureSheaf I X).obj.obj (op U)) • s = t :=
  ((unitsLift I X U).bijective.existsUnique_iff
    (p := fun u ↦ (u : (holomorphicStructureSheaf I X).obj.obj (op U)) • s = t)).1
      (hs.existsUnique_units_smul_eq ht)

end holomorphicStructureSheaf

end TauCeti
