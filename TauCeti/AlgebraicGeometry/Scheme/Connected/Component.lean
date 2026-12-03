/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import TauCeti.Topology.ConnectedComponents
import Mathlib.AlgebraicGeometry.Limits

/-!
# Connected components as open subschemes

On a locally connected scheme, a connected component is open and closed. Equip it with the
open-subscheme structure, so that its inclusion is both an open and a closed immersion.
This keeps the scheme structure on each component, including nilpotents, rather than giving
the closed set its reduced induced structure.

Components indexed by the quotient `ConnectedComponents X` carry the same open-subscheme
structure and connectedness and closed-immersion instances.

## References

* The Stacks Project, Topology, Section 5.7, connected components.
-/

public section

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u}) [LocallyConnectedSpace X]

/-- The connected component of a point, with its open-subscheme structure. -/
def connectedComponentOpen (x : X) : X.Opens :=
  ⟨connectedComponent x, isOpen_connectedComponent⟩

/-- The points of the component open are precisely the topological connected component. -/
@[simp]
theorem coe_connectedComponentOpen (x : X) :
    (connectedComponentOpen X x : Set X) = connectedComponent x :=
  (rfl)

/-- A component open is connected and nonempty. -/
instance connectedSpace_connectedComponentOpen (x : X) :
    ConnectedSpace (connectedComponentOpen X x).toScheme :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

/-- The inclusion of a component open is also a closed immersion. -/
instance isClosedImmersion_connectedComponentOpen_ι (x : X) :
    IsClosedImmersion (connectedComponentOpen X x).ι :=
  (connectedComponentOpen X x).isClosedImmersion_ι_iff.mpr
    (by simpa only [coe_connectedComponentOpen] using isClosed_connectedComponent (x := x))

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} [LocallyConnectedSpace X]

/-- The quotient-indexed component of a point agrees with its connected-component open. -/
@[simp]
theorem opens_mk_eq_connectedComponentOpen (x : X) :
    (ConnectedComponents.mk x).opens = X.connectedComponentOpen x := by
  apply TopologicalSpace.Opens.ext
  exact ConnectedComponents.coe_opens_mk x

/-- A quotient-indexed connected component, with its open-subscheme structure, is connected. -/
instance connectedSpace_connectedComponentsOpens (C : ConnectedComponents X) :
    ConnectedSpace (Scheme.Opens.toScheme C.opens) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [opens_mk_eq_connectedComponentOpen]
  infer_instance

/-- The inclusion of a quotient-indexed connected component is a closed immersion. -/
instance isClosedImmersion_connectedComponentsOpens_ι (C : ConnectedComponents X) :
    IsClosedImmersion (Scheme.Opens.ι C.opens) :=
  (Opens.isClosedImmersion_ι_iff C.opens).mpr C.isClopen_opens.isClosed

variable (X) in
/-- If every connected component has affine neighborhoods of finite sets inside prescribed opens,
then so does the scheme. Only the components that meet the given finite set are needed. -/
theorem exists_isAffineOpen_superset_of_connectedComponents
    (h : ∀ C : ConnectedComponents X, ∀ {s : Set (Scheme.Opens.toScheme C.opens)}
      {W : (Scheme.Opens.toScheme C.opens).Opens},
      s.Finite → s ⊆ W → ∃ U : (Scheme.Opens.toScheme C.opens).Opens,
        IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W)
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  let components : Set (ConnectedComponents X) := ConnectedComponents.mk '' s
  have : Finite components := (hs.image ConnectedComponents.mk).to_subtype
  let j (C : components) := Scheme.Opens.ι C.val.opens
  have hchoose (C : components) :
      ∃ V : (Scheme.Opens.toScheme C.val.opens).Opens, IsAffineOpen V ∧ j C ⁻¹' s ⊆ V ∧
        V ≤ j C ⁻¹ᵁ W :=
    h C.val (hs.preimage (j C).isOpenEmbedding.injective.injOn) (Set.preimage_mono hsW)
  choose V hV hsV hVW using hchoose
  let U (C : components) := j C ''ᵁ V C
  have hUC (C : components) : U C ≤ C.val.opens :=
    Scheme.Opens.ι_image_le C.val.opens (V C)
  have hdisj : Pairwise fun C D : components ↦ Disjoint (U C) (U D) :=
    fun C D hCD ↦ (ConnectedComponents.pairwise_disjoint_opens
      (fun hval ↦ hCD (Subtype.ext hval))).mono (hUC C) (hUC D)
  refine ⟨⨆ C, U C, IsAffineOpen.iSup_of_disjoint
    (fun C ↦ (hV C).image_of_isOpenImmersion (j C)) hdisj, ?_, ?_⟩
  · intro x hx
    let C : components := ⟨ConnectedComponents.mk x, ⟨x, hx, rfl⟩⟩
    have hxC : x ∈ (C.val.opens : Set X) := by
      dsimp only [C]
      rw [ConnectedComponents.coe_opens_mk]
      exact mem_connectedComponent
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨C, ⟨⟨x, hxC⟩, hsV C hx, rfl⟩⟩
  · refine iSup_le fun C ↦ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hVW C hy

end AlgebraicGeometry.Scheme
