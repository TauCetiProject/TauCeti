/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Fiber
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.UniversalProperty
import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.GroupScheme.Unramified

/-!
# The component group of an affine algebraic group

Let `G` be an affine group scheme of finite type over a field `k`. Its component group `π₀(G)` is
the quotient of `G` by the identity component `G⁰`. This file constructs it as a finite étale group
scheme over `k` with a faithfully flat homomorphism `G ⟶ π₀(G)`, and shows that

`1 ⟶ G⁰ ⟶ G ⟶ π₀(G) ⟶ 1`

is exact: `G⁰` is the kernel of the projection and `π₀(G)` is the cokernel of the inclusion of `G⁰`.
No smoothness is assumed, and the field need not be perfect. A homomorphism from `G` to an étale
group scheme kills `G⁰`, because `G⁰` is connected, so it factors uniquely through `π₀(G)`. In
particular `π₀` is a functor.

The coordinate ring of `π₀(G)` is the Hopf algebra of functions on `G` invariant under `G⁰`. It is
étale over `k`
(`TauCeti.HopfIdeal.IsNormal.algebraEtale_coinvariants_iff_le_identityComponentHopfIdeal`), the
coordinate ring of `G` is faithfully flat over it, and by Takeuchi's theorem the kernel of the
projection is `G⁰` (`TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι`).

## Main declarations

* `CategoryTheory.Grp.componentGroup` and `CategoryTheory.Grp.toComponentGroup`: the component group
  and the projection to it.
* `CategoryTheory.Grp.componentGroup_def` and `CategoryTheory.Grp.toComponentGroup_def`: their
  description by the Hopf algebra of invariant functions.
* `CategoryTheory.Grp.comp_toComponentGroup_eq_one_iff`: a point of `G` maps to the unit of the
  component group exactly when its image lies in the connected component of the identity.
* `CategoryTheory.Grp.isLimitIdentityComponentι`: the identity component is the kernel of the
  projection.
* `CategoryTheory.Grp.isColimitToComponentGroup`: the component group is the cokernel of the
  inclusion of the identity component.
* `CategoryTheory.Grp.componentGroupDesc`: the factorization through the component group of a
  homomorphism that is trivial on the identity component, such as one to an étale group scheme.
* `CategoryTheory.Grp.componentGroupMap`: functoriality.
* `CategoryTheory.Grp.toComponentGroup_eq_zero_iff`: the projection is trivial exactly when `G` is
  connected.
* `CategoryTheory.Grp.componentGroupAt` and `CategoryTheory.Grp.toComponentGroupAt`: the component
  group of the fibre over a point `s` of a group scheme over any base, when the fibre is affine of
  finite type, and the projection to it.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 2.37 and 5.58.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 6.7.
-/

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti
open scoped MonObj

universe u

namespace CategoryTheory.Grp

noncomputable section

variable {k : Type u} [Field k]

/-! ### Coordinate rings -/

section Coordinates

variable (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The coordinate Hopf algebra of the component group: the functions invariant under the identity
component. -/
abbrev invariants : _root_.CommHopfAlgCat.{u} k :=
  TauCeti.CommHopfAlgCat.coinvariants
    (FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal H)

/-- The inclusion of the functions invariant under the identity component. -/
abbrev invariantsι : invariants H ⟶ H.obj :=
  TauCeti.CommHopfAlgCat.coinvariantsι
    (FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal H)

/-- The kernel of the projection dual to `invariantsι` is the identity component, so it is
connected. -/
instance connectedSpace_kernelSpec :
    ConnectedSpace (TauCeti.CommHopfAlgCat.kernelSpec (invariantsι H)).X.left := by
  rw [TauCeti.CommHopfAlgCat.kernelSpec, TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι]
  have h := FiniteTypeCommHopfAlgCat.connectedSpace_identityComponentSpec H
  rwa [FiniteTypeCommHopfAlgCat.identityComponentSpec_eq_hopfSpec] at h

end Coordinates

variable (G : Grp (Over (Spec (.of k)))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

public section

/-- The component group `π₀(G)` of an affine group scheme `G` of finite type over a field: the
spectrum of the Hopf algebra of functions on `G` invariant under the identity component. -/
def componentGroup : Grp (Over (Spec (.of k))) :=
  (hopfSpec (.of k)).obj (op (invariants G.coordinateHopfAlgebra))

/-- The projection from `G` to its component group. -/
def toComponentGroup : G ⟶ G.componentGroup :=
  G.hopfSpecCoordinateHopfAlgebraIso.inv ≫
    (hopfSpec (.of k)).map (invariantsι G.coordinateHopfAlgebra).op

/-- The component group is the Hopf spectrum of the algebra of functions on `G` invariant under the
identity component. -/
theorem componentGroup_def :
    G.componentGroup = (hopfSpec (.of k)).obj (op (TauCeti.CommHopfAlgCat.coinvariants
      (FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal G.coordinateHopfAlgebra))) :=
  (rfl)

/-- The projection to the component group is dual to the inclusion of the functions on `G`
invariant under the identity component. -/
theorem toComponentGroup_def :
    G.toComponentGroup ≫ eqToHom G.componentGroup_def =
      G.hopfSpecCoordinateHopfAlgebraIso.inv ≫
        (hopfSpec (.of k)).map (TauCeti.CommHopfAlgCat.coinvariantsι
          (FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal
            G.coordinateHopfAlgebra)).op :=
  -- `G.componentGroup` is this Hopf spectrum by definition, so `eqToHom` is an identity, and the
  -- right side is the definition of `G.toComponentGroup`.
  Category.comp_id _

private instance : Algebra.Etale k (invariants G.coordinateHopfAlgebra) :=
  (FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal
    G.coordinateHopfAlgebra).algebraEtale_coinvariants_iff_le_identityComponentHopfIdeal.2 le_rfl

instance isAffine_componentGroup : IsAffine G.componentGroup.X.left := by
  rw [componentGroup, hopfSpec_obj_X_left]
  infer_instance

instance etale_componentGroup : Etale G.componentGroup.X.hom := by
  rw [componentGroup]
  exact (algebraEtale_iff_etale_hopfSpec k _).1 inferInstance

instance isFinite_componentGroup : IsFinite G.componentGroup.X.hom := by
  have : Module.Finite k (invariants G.coordinateHopfAlgebra) :=
    FiniteTypeCommHopfAlgCat.moduleFinite_coinvariants_of_le_identityComponentHopfIdeal
      G.coordinateHopfAlgebra _ le_rfl
  rw [componentGroup]
  exact (moduleFinite_iff_isFinite_hopfSpec k _).1 inferInstance

-- The composite of the two forgetful functors sends a homomorphism `f` to `f.hom.hom.left` by
-- definition.
private instance : IsIso G.hopfSpecCoordinateHopfAlgebraIso.inv.hom.hom.left :=
  inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).map
    G.hopfSpecCoordinateHopfAlgebraIso.inv)))

private theorem flat_and_surjective_invariantsι :
    Flat (Spec.map (CommRingCat.ofHom
        (invariantsι G.coordinateHopfAlgebra).hom.toAlgHom.toRingHom)) ∧
      Surjective (Spec.map (CommRingCat.ofHom
        (invariantsι G.coordinateHopfAlgebra).hom.toAlgHom.toRingHom)) :=
  (flat_and_surjective_SpecMap_iff _).2 (TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι
    (FiniteTypeCommHopfAlgCat.isNormal_identityComponentHopfIdeal G.coordinateHopfAlgebra))

/-- On underlying schemes, the projection is the spectrum of the inclusion of the invariant
functions, up to the isomorphism `hopfSpecCoordinateHopfAlgebraIso`. -/
private theorem toComponentGroup_hom_hom_left :
    G.toComponentGroup.hom.hom.left = G.hopfSpecCoordinateHopfAlgebraIso.inv.hom.hom.left ≫
      Spec.map (CommRingCat.ofHom
        (invariantsι G.coordinateHopfAlgebra).hom.toAlgHom.toRingHom) := by
  -- The composite defining `toComponentGroup` ends in a Hopf spectrum and not in `componentGroup`,
  -- so after `rw [toComponentGroup]` the next rewrites fail. Restating the goal unfolds both.
  change (G.hopfSpecCoordinateHopfAlgebraIso.inv ≫
    (hopfSpec (.of k)).map (invariantsι G.coordinateHopfAlgebra).op).hom.hom.left = _
  rw [Grp.comp_hom_hom, Over.comp_left]
  exact congrArg (_ ≫ ·) (hopfSpec_map_hom_hom_left _)

-- In the next two proofs, instance search does not see that the underlying scheme of a Hopf
-- spectrum is by definition the spectrum of the algebra, so the composition lemma is applied
-- explicitly.
instance surjective_toComponentGroup : Surjective G.toComponentGroup.hom.hom.left := by
  rw [toComponentGroup_hom_hom_left]
  exact ⟨G.flat_and_surjective_invariantsι.2.surj.comp (Scheme.Hom.surjective _)⟩

instance flat_toComponentGroup : Flat G.toComponentGroup.hom.hom.left := by
  rw [toComponentGroup_hom_hom_left]
  exact MorphismProperty.comp_mem @Flat _ _ inferInstance G.flat_and_surjective_invariantsι.1

instance epi_toComponentGroup : Epi G.toComponentGroup :=
  epi_of_isColimit_cofork (TauCeti.GroupScheme.isColimitKernelCofork G.toComponentGroup)

/-- The projection to the component group is trivial on the identity component. -/
@[reassoc (attr := simp)]
theorem identityComponentι_comp_toComponentGroup :
    G.identityComponentι ≫ G.toComponentGroup = 0 :=
  eq_zero_of_preconnectedSpace_of_formallyUnramified _

/-- The kernel of the projection to the component group factors through the identity component. -/
private theorem exists_comp_identityComponentι_eq_kernel_ι :
    ∃ j, j ≫ G.identityComponentι = kernel.ι G.toComponentGroup := by
  let e := G.hopfSpecCoordinateHopfAlgebraIso
  let i := TauCeti.CommHopfAlgCat.kernelSpecι (invariantsι G.coordinateHopfAlgebra)
  let l := (TauCeti.CommHopfAlgCat.isPullback_kernelSpec (invariantsι G.coordinateHopfAlgebra)).lift
    (kernel.ι G.toComponentGroup ≫ e.inv) 0
    (by
      rw [Category.assoc, zero_comp]
      -- The composite `e.inv ≫ (hopfSpec _).map _` is the definition of `G.toComponentGroup`.
      exact kernel.condition G.toComponentGroup)
  have hl : l ≫ i = kernel.ι G.toComponentGroup ≫ e.inv := IsPullback.lift_fst ..
  exact ⟨l ≫ G.identityComponentLift (i ≫ e.hom), by simp [reassoc_of% hl]⟩

/-- The identity component is the kernel of the projection to the component group. -/
def isLimitIdentityComponentι :
    IsLimit (KernelFork.ofι G.identityComponentι G.identityComponentι_comp_toComponentGroup) :=
  KernelFork.IsLimit.ofι' _ _ fun f hf ↦
    ⟨kernel.lift _ f hf ≫ G.exists_comp_identityComponentι_eq_kernel_ι.choose, by
      rw [Category.assoc, G.exists_comp_identityComponentι_eq_kernel_ι.choose_spec,
        kernel.lift_ι]⟩

/-- A point of `G` maps to the unit of the component group exactly when its image lies in the
connected component of the identity. -/
theorem comp_toComponentGroup_eq_one_iff {T : Over (Spec (.of k))} (x : T ⟶ G.X) :
    x ≫ G.toComponentGroup.hom.hom = 1 ↔
      Set.range x.left ⊆ connectedComponent (Over.pointValue η[G.X]) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (TauCeti.GroupScheme.exists_comp_kernel_ι_hom_iff x).2 hx
    obtain ⟨j, hj⟩ := G.exists_comp_identityComponentι_eq_kernel_ι
    exact (G.exists_comp_identityComponentι_iff_range_subset _).1
      ⟨y ≫ j.hom.hom, by rw [← hj, Grp.comp_hom_hom, Category.assoc]⟩
  · obtain ⟨y, rfl⟩ := (G.exists_comp_identityComponentι_iff_range_subset x).2 hx
    rw [Category.assoc, ← Grp.comp_hom_hom, identityComponentι_comp_toComponentGroup,
      Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, MonObj.comp_one]

/-- The component group is the cokernel of the inclusion of the identity component. -/
def isColimitToComponentGroup :
    IsColimit (CokernelCofork.ofπ G.toComponentGroup
      G.identityComponentι_comp_toComponentGroup) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun f hf ↦
    CokernelCofork.IsColimit.desc' (TauCeti.GroupScheme.isColimitKernelCofork G.toComponentGroup) f
      (by
        obtain ⟨j, hj⟩ := G.exists_comp_identityComponentι_eq_kernel_ι
        rw [← hj, Category.assoc, hf, comp_zero])

section Desc

variable {G} {E : Grp (Over (Spec (.of k)))}

/-- A homomorphism from `G` that is trivial on the identity component factors through the component
group. If the target `E` is étale over `k`, the hypothesis holds by
`CategoryTheory.Grp.eq_zero_of_preconnectedSpace_of_formallyUnramified`. The factorization is unique
because `toComponentGroup` is an epimorphism. -/
def componentGroupDesc (f : G ⟶ E) (hf : G.identityComponentι ≫ f = 0) :
    G.componentGroup ⟶ E :=
  G.isColimitToComponentGroup.desc (CokernelCofork.ofπ f hf)

/-- Composing the projection with the factorization recovers the original homomorphism. -/
@[reassoc (attr := simp)]
theorem toComponentGroup_comp_componentGroupDesc (f : G ⟶ E)
    (hf : G.identityComponentι ≫ f = 0) : G.toComponentGroup ≫ componentGroupDesc f hf = f :=
  G.isColimitToComponentGroup.fac (CokernelCofork.ofπ f hf) WalkingParallelPair.one

end Desc

section Map

variable {G} {H K : Grp (Over (Spec (.of k)))} [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom]

/-- The homomorphism of component groups induced by a homomorphism of group schemes. -/
def componentGroupMap (f : G ⟶ H) : G.componentGroup ⟶ H.componentGroup :=
  componentGroupDesc (f ≫ H.toComponentGroup) (eq_zero_of_preconnectedSpace_of_formallyUnramified _)

/-- The projections to the component groups are natural. -/
@[reassoc (attr := simp)]
theorem toComponentGroup_comp_componentGroupMap (f : G ⟶ H) :
    G.toComponentGroup ≫ componentGroupMap f = f ≫ H.toComponentGroup :=
  toComponentGroup_comp_componentGroupDesc _ _

/-- The identity of `G` induces the identity of its component group. -/
@[simp]
theorem componentGroupMap_id : componentGroupMap (𝟙 G) = 𝟙 G.componentGroup := by
  simp [← cancel_epi G.toComponentGroup]

/-- The construction `componentGroupMap` is compatible with composition. -/
@[simp, reassoc]
theorem componentGroupMap_comp (f : G ⟶ H) (g : H ⟶ K) :
    componentGroupMap (f ≫ g) = componentGroupMap f ≫ componentGroupMap g := by
  simp [← cancel_epi G.toComponentGroup]

end Map

/-- The projection to the component group is trivial exactly when `G` is connected. -/
theorem toComponentGroup_eq_zero_iff : G.toComponentGroup = 0 ↔ PreconnectedSpace G.X.left := by
  refine ⟨fun h ↦ ?_, fun _ ↦ eq_zero_of_preconnectedSpace_of_formallyUnramified _⟩
  have h1 := (G.comp_toComponentGroup_eq_one_iff (𝟙 G.X)).1
    (by rw [Category.id_comp, h, Grp.zero_hom, Mon.zero_hom, Hom.one_def])
  have h2 : Set.univ ⊆ connectedComponent (Over.pointValue η[G.X]) := fun y _ ↦ h1 ⟨y, rfl⟩
  exact ⟨Set.univ_subset_iff.1 h2 ▸ isPreconnected_connectedComponent⟩

/-! ### The component group of a fibre -/

section Fiber

variable {S : Scheme.{u}} (G : Grp (Over S)) (s : S) [IsAffine (G.X.hom.fiber s)]
  [LocallyOfFiniteType ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G).X.hom]

/-- The component group of the fibre of `G` over `s`, a finite étale group scheme over the residue
field of `s`. -/
abbrev componentGroupAt : Grp (Over (Spec (S.residueField s))) :=
  componentGroup (k := S.residueField s) ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G)

/-- The projection from the fibre of `G` over `s` to its component group. -/
abbrev toComponentGroupAt :
    (Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G ⟶ G.componentGroupAt s :=
  toComponentGroup (k := S.residueField s) ((Over.pullback (S.fromSpecResidueField s)).mapGrp.obj G)

-- Instance search does not identify the base `Spec (S.residueField s)` with
-- `Spec (.of (S.residueField s))` on its own, so the instances for group schemes over a field are
-- restated here with the field supplied explicitly.
instance isAffine_componentGroupAt : IsAffine (G.componentGroupAt s).X.left :=
  isAffine_componentGroup (k := S.residueField s) _

instance etale_componentGroupAt : Etale (G.componentGroupAt s).X.hom :=
  etale_componentGroup (k := S.residueField s) _

instance isFinite_componentGroupAt : IsFinite (G.componentGroupAt s).X.hom :=
  isFinite_componentGroup (k := S.residueField s) _

instance surjective_toComponentGroupAt : Surjective (G.toComponentGroupAt s).hom.hom.left :=
  surjective_toComponentGroup (k := S.residueField s) _

instance flat_toComponentGroupAt : Flat (G.toComponentGroupAt s).hom.hom.left :=
  flat_toComponentGroup (k := S.residueField s) _

instance epi_toComponentGroupAt : Epi (G.toComponentGroupAt s) :=
  epi_toComponentGroup (k := S.residueField s) _

end Fiber

end

end

end CategoryTheory.Grp
