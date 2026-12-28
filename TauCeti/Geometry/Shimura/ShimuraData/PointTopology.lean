/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Pure
public import TauCeti.Topology.Algebra.GroupAction.Transitive
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# The topology on a Shimura conjugacy class

Let `X` be a conjugacy class of homomorphisms from the Deligne torus to a real affine group `G`.
The group `G(ℝ)` with its point topology acts transitively on `X` by conjugation, and `X` carries
the topology of the homogeneous space `G(ℝ) ⧸ K_h`, where `K_h` is the centralizer of a member `h`.
It does not depend on `h`: it is the orbit topology `TauCeti.orbitTopology`. The centralizer is
closed, so `X` is Hausdorff. For a pure Shimura datum this is the topology underlying the Hermitian
symmetric structure of `X`.

For a pure Shimura datum `(G, X)` the rational points `G(ℚ)` act on `X` by homeomorphisms.

## Main declarations

* `TauCeti.ShimuraData.ConjugacyClass.isOpenQuotientMap_smul`: every orbit map `G(ℝ) → X`,
  `g ↦ g • h`, is an open quotient map.
* `G(ℝ)` acts continuously on `X`, and `X` is Hausdorff (instances). If `G` is of finite type, `X`
  is locally compact (instance).
* `TauCeti.ShimuraData.ConjugacyClass.continuous_mapPoint`: homomorphisms of groups induce
  continuous maps of conjugacy classes.
* `TauCeti.Shimura.PureDatum.isOpenQuotientMap_smul`: the orbit maps for the conjugacy class of a
  pure Shimura datum. The topology and the continuity of the action are instances there too.
* `TauCeti.Shimura.PureDatum.Hom.continuous_mapPoint`: morphisms of data induce continuous maps of
  conjugacy classes.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Definition 5.5
  and Proposition 5.9, pp. 54–56.
-/

public section

open CategoryTheory TensorProduct

open scoped TauCeti.PointTopology

namespace TauCeti

noncomputable section

namespace ShimuraData.ConjugacyClass

variable {H K : CommHopfAlgCat ℝ} (X : ConjugacyClass H)

/-- The members of a conjugacy class carry the topology of a homogeneous space of `G(ℝ)`. -/
instance instTopologicalSpaceOrbit : TopologicalSpace X.orbit :=
  orbitTopology (WithConv (H →ₐ[ℝ] ℝ)) X.orbit

/-- **The orbit maps of a conjugacy class.** Each orbit map `g ↦ g • h` is an open quotient map from
the real points onto the conjugacy class. -/
theorem isOpenQuotientMap_smul (h : X.orbit) :
    IsOpenQuotientMap fun g : WithConv (H →ₐ[ℝ] ℝ) ↦ g • h :=
  isOpenQuotientMap_smul_orbitTopology h

/-- The real points act continuously on a conjugacy class. -/
instance instContinuousSMulOrbit : ContinuousSMul (WithConv (H →ₐ[ℝ] ℝ)) X.orbit :=
  continuousSMul_orbitTopology

/-- A conjugacy class is Hausdorff, because the centralizer of each member is closed. -/
instance instT2SpaceOrbit : T2Space X.orbit := by
  obtain ⟨h⟩ := X.nonempty_orbit.to_subtype
  refine t2Space_orbitTopology (G := WithConv (H →ₐ[ℝ] ℝ)) h ?_
  convert h.val.isClosed_stabilizer using 1
  ext g
  exact Subtype.ext_iff

/-- A conjugacy class in a group of finite type is locally compact, as an open quotient of the
locally compact group of real points. -/
instance instLocallyCompactSpaceOrbit [Algebra.FiniteType ℝ H] : LocallyCompactSpace X.orbit := by
  obtain ⟨h⟩ := X.nonempty_orbit.to_subtype
  exact (X.isOpenQuotientMap_smul h).locallyCompactSpace

/-- A homomorphism of groups induces a continuous map of conjugacy classes. -/
theorem continuous_mapPoint (f : K ⟶ H) : Continuous (mapPoint f X) :=
  continuous_orbitTopology_iff.2 fun h ↦
    ((continuous_smul_orbitTopology (mapPoint f X h)).comp
      f.hom.continuous_mapDomain).congr fun g ↦ (mapPoint_smul f X g h).symm

end ShimuraData.ConjugacyClass

namespace Shimura.PureDatum

variable {D : PureDatum}

-- Instance search does not see through the scalar extension in the type of `D.X`, so the next
-- declarations apply the ones for conjugacy classes by name.
/-- The conjugacy class of a datum carries the topology of a homogeneous space of `G(ℝ)`. -/
instance : TopologicalSpace D.Point :=
  D.X.instTopologicalSpaceOrbit

instance : T2Space D.Point :=
  D.X.instT2SpaceOrbit

/-- The conjugacy class of a datum is locally compact, because its group is of finite type. -/
instance : LocallyCompactSpace D.Point :=
  D.X.instLocallyCompactSpaceOrbit

/-- The real points act continuously on the conjugacy class of a datum. -/
instance : ContinuousSMul
    (WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ)) D.Point :=
  D.X.instContinuousSMulOrbit

/-- Each orbit map `g ↦ g • x` is an open quotient map from the real points onto the conjugacy
class of a datum. -/
theorem isOpenQuotientMap_smul (x : D.Point) :
    IsOpenQuotientMap fun g : WithConv (CommHopfAlgCat.baseChange (K := ℝ) D.G.obj.obj →ₐ[ℝ] ℝ) ↦
      g • x :=
  D.X.isOpenQuotientMap_smul x

/-- Rational points act on the conjugacy class of a datum by homeomorphisms. -/
instance : ContinuousConstSMul D.RationalPoints D.Point :=
  ⟨fun γ ↦ continuous_const_smul (AlgHom.pointsBaseChange (A := D.G.obj.obj) ℝ γ)⟩

/-- A morphism of data induces a continuous map of conjugacy classes. -/
@[fun_prop]
theorem Hom.continuous_mapPoint {E : PureDatum} (f : D ⟶ E) : Continuous f.mapPoint := by
  -- The map of conjugacy classes has values in the image class, which `f.map_X` identifies with
  -- the class of `E`.
  have key {H K : CommHopfAlgCat ℝ} {X : ShimuraData.ConjugacyClass H}
      {Y : ShimuraData.ConjugacyClass K} (F : K ⟶ H) (hY : X.map F = Y) (φ : X.orbit → Y.orbit)
      (hφ : ∀ x, (φ x).val = F ≫ x.val) : Continuous φ := by
    subst hY
    exact (X.continuous_mapPoint F).congr fun x ↦
      Subtype.ext ((ShimuraData.ConjugacyClass.coe_mapPoint F X x).trans (hφ x).symm)
  exact key _ f.map_X f.mapPoint f.coe_mapPoint

end Shimura.PureDatum

end

end TauCeti
