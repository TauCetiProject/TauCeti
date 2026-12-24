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
# The topology and the rational action on a Shimura conjugacy class

Let `X` be a conjugacy class of homomorphisms from the Deligne torus to a real affine group `G`.
The group `G(ℝ)` with its point topology acts transitively on `X` by conjugation, and `X` carries
the topology of the homogeneous space `G(ℝ) ⧸ K_h`, where `K_h` is the centralizer of a member `h`.
It does not depend on `h`: it is the orbit topology `TauCeti.orbitTopology`. The centralizer is
closed, so `X` is Hausdorff. For a pure Shimura datum this is the topology underlying the Hermitian
symmetric structure of `X`.

For a pure Shimura datum `(G, X)` the rational points `G(ℚ)` act on `X` through `G(ℚ) → G(ℝ)`.

## Main declarations

* `TauCeti.ShimuraData.ConjugacyClass.isOpenQuotientMap_smul`: every orbit map `G(ℝ) → X`,
  `g ↦ g • h`, is an open quotient map.
* `G(ℝ)` acts continuously on `X`, and `X` is Hausdorff (instances).
* `TauCeti.ShimuraData.ConjugacyClass.continuous_mapPoint`: homomorphisms of groups induce
  continuous maps of conjugacy classes.
* `TauCeti.Shimura.PureDatum.RationalPoints`: the group `G(ℚ)`, with its action on `X`
  (`TauCeti.Shimura.PureDatum.rational_smul_def`).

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
  -- A real point fixes `h` exactly when it commutes with the image of every point of `S`.
  have hset : (MulAction.stabilizer (WithConv (H →ₐ[ℝ] ℝ)) h : Set (WithConv (H →ₐ[ℝ] ℝ))) =
      ⋂ (A : CommAlgCat.{0} ℝ) (s : WithConv (DeligneTorus.S →ₐ[ℝ] A)),
        {g | Commute (AlgHom.mapValue (Algebra.ofId ℝ A) g)
          (BialgHom.mapDomain (A := A) h.val.hom s)} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, AlgHom.mapValue_apply,
      ← HopfAlgebra.extendPoint_apply]
    exact Subtype.ext_iff.trans (CommHopfAlgCat.Hom.mem_stabilizer_iff h.val g)
  rw [hset]
  exact isClosed_iInter fun A ↦ isClosed_iInter fun s ↦
    PointTopology.isClosed_setOf_commute_mapValue _

/-- A homomorphism of groups induces a continuous map of conjugacy classes. -/
theorem continuous_mapPoint (f : K ⟶ H) : Continuous (mapPoint f X) :=
  continuous_orbitTopology_iff.2 fun h ↦
    ((continuous_smul_orbitTopology (mapPoint f X h)).comp
      f.hom.continuous_mapDomain).congr fun g ↦ (mapPoint_smul f X g h).symm

end ShimuraData.ConjugacyClass

namespace Shimura.PureDatum

variable (D : PureDatum)

/-- The group `G(ℚ)` of rational points of a pure Shimura datum `(G, X)`. -/
abbrev RationalPoints : Type := WithConv (D.G.obj.obj →ₐ[ℚ] ℚ)

/-- The rational points act on the conjugacy class by conjugation through `G(ℚ) → G(ℝ)`. -/
instance : MulAction D.RationalPoints D.Point :=
  MulAction.compHom _ (AlgHom.pointsBaseChange (A := D.G.obj.obj) ℝ)

variable {D}

/-- A rational point acts through its image in the real points. -/
theorem rational_smul_def (γ : D.RationalPoints) (x : D.Point) :
    γ • x = AlgHom.pointsBaseChange (A := D.G.obj.obj) ℝ γ • x :=
  (rfl)

-- Instance search does not see through the scalar extension in the type of `D.X`, so the next three
-- instances apply the ones for conjugacy classes by name.
/-- The conjugacy class of a datum carries the topology of a homogeneous space of `G(ℝ)`. -/
instance : TopologicalSpace D.Point :=
  D.X.instTopologicalSpaceOrbit

instance : T2Space D.Point :=
  D.X.instT2SpaceOrbit

/-- Rational points act on the conjugacy class of a datum by homeomorphisms. -/
instance : ContinuousConstSMul D.RationalPoints D.Point :=
  ⟨fun γ ↦ have := D.X.instContinuousSMulOrbit
    continuous_const_smul (AlgHom.pointsBaseChange (A := D.G.obj.obj) ℝ γ)⟩

end Shimura.PureDatum

end

end TauCeti
