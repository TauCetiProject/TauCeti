/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Even
public import TauCeti.Topology.FiberBundle.Associated.FiberInclusion
public import TauCeti.Topology.FiberBundle.Associated.Homotopy
public import TauCeti.Topology.FiberBundle.Associated.TrivialAction
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Equivariant cohomology

Let `G` be a topological group acting continuously on a space `X`. The **Borel construction** of
`X` is the bundle `EG ×_G X → BG` with fibre `X` associated with the universal principal `G`-bundle,
for which we take Milnor's infinite join `EG → BG` (`TauCeti.MilnorBundleFiber`), whose total space
is contractible. The **equivariant cohomology** of `X` with coefficients in a commutative ring `k`
is the singular cohomology ring of the Borel construction,

`H_G^*(X; k) = H^*(EG ×_G X; k)`

(`TauCeti.EquivariantCohomology`).

The projection `π : EG ×_G X → BG` makes `H_G^*(X; k)` a module over the cohomology of the
classifying space, by `c • y = π^* c ⌣ y`
(`TauCeti.EquivariantCohomology.of_smul_equivBorel_symm_of`, for homogeneous classes). The
cohomology ring of a space is only graded commutative. We use the scalars of even degree: the ring
`⨁ i, H²ⁱ(BG; k)` (`TauCeti.EvenClassifyingCohomology`) is commutative and its image in
`H_G^*(X; k)` is central
(`TopCat.commute_singularCohomologyAlgHom_evenSingularCohomologyInclusion`), so `H_G^*(X; k)` is an
algebra over it. For a torus this ring is the whole cohomology of `BG`, but that is not used here. A
continuous equivariant map `f : X → Y` induces a homomorphism `f^* : H_G^*(Y; k) → H_G^*(X; k)` of
algebras over this ring (`TauCeti.EquivariantCohomology.map`), functorially.

Two computations are recorded.

* An equivariant deformation retraction of `X` onto `A` induces an isomorphism
  `H_G^*(X; k) ≅ H_G^*(A; k)` (`TauCeti.EquivariantCohomology.bijective_map_of_homotopy`).
* If `G` acts trivially on `X`, then `EG ×_G X = BG × X`, so `H_G^*(X; k)` is the cohomology ring of
  the product (`TauCeti.EquivariantCohomology.equivProdOfTrivial`), and the scalars act through the
  first projection (`TauCeti.EquivariantCohomology.equivProdOfTrivial_algebraMap`).

## Main definitions

* `TauCeti.BorelConstruction G X`: the total space of `EG ×_G X`.
* `TauCeti.EvenClassifyingCohomology G k`: the commutative ring `⨁ i, H²ⁱ(BG; k)`.
* `TauCeti.EquivariantCohomology G X k`: the ring `H_G^*(X; k)`, an algebra over `k` and over
  `⨁ i, H²ⁱ(BG; k)`.
* `TauCeti.EquivariantCohomology.map`: the pullback along a continuous equivariant map.
* `TauCeti.EquivariantCohomology.equivProdOfTrivial`: the equivariant cohomology of a trivial
  action.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, Chapter III.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap DirectSum MonoidalCategory TauCeti.AssociatedBundle

universe u

namespace TauCeti

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (k : Type u) [CommRing k]

/-- The **Borel construction** `EG ×_G X` of a space `X` with a continuous action of `G`: the total
space of the bundle with fibre `X` associated with Milnor's universal principal `G`-bundle. -/
abbrev BorelConstruction : Type u :=
  TotalSpace X (AssociatedBundle G (MilnorBundleFiber G) X)

/-- The **even cohomology ring of the classifying space**, `⨁ i, H²ⁱ(BG; k)`. It is a commutative
ring, over which the equivariant cohomology of every `G`-space is an algebra. -/
abbrev EvenClassifyingCohomology : Type u :=
  ⨁ i, ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
    (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) (2 * i) : Type u)

/-- The **equivariant cohomology ring** `H_G^*(X; k)` of a space `X` with a continuous action of
`G`: the singular cohomology ring of the Borel construction `EG ×_G X`. -/
def EquivariantCohomology : Type u :=
  ⨁ n, ((TopCat.of (BorelConstruction G X)).singularCohomology
    (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n : Type u)

namespace EquivariantCohomology

instance instRing : Ring (EquivariantCohomology G X k) :=
  inferInstanceAs (Ring (⨁ n, ((TopCat.of (BorelConstruction G X)).singularCohomology
    (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n : Type u)))

instance instAlgebra : Algebra k (EquivariantCohomology G X k) :=
  inferInstanceAs (Algebra k (⨁ n, ((TopCat.of (BorelConstruction G X)).singularCohomology
    (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n : Type u)))

/-- The equivariant cohomology ring is the cohomology ring of the Borel construction. -/
def equivBorel : EquivariantCohomology G X k ≃ₐ[k]
    ⨁ n, ((TopCat.of (BorelConstruction G X)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n : Type u) :=
  AlgEquiv.refl

/-- The classes pulled back from the even cohomology ring of `BG` are central. -/
private theorem equivBorel_symm_mul_comm (c : EvenClassifyingCohomology G k)
    (y : EquivariantCohomology G X k) :
    (equivBorel G X k).symm (TopCat.singularCohomologyAlgHom (projHom G (MilnorBundleFiber G) X)
        ((TopCat.of (MilnorClassifyingSpace G)).evenSingularCohomologyInclusion c)) * y =
      y * (equivBorel G X k).symm (TopCat.singularCohomologyAlgHom
        (projHom G (MilnorBundleFiber G) X)
        ((TopCat.of (MilnorClassifyingSpace G)).evenSingularCohomologyInclusion c)) := by
  refine (equivBorel G X k).injective ?_
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
  exact (TopCat.commute_singularCohomologyAlgHom_evenSingularCohomologyInclusion _ c _).eq

/-- The equivariant cohomology ring is an algebra over the even cohomology ring of `BG`, through
the projection `π : EG ×_G X → BG`: the scalar `c` acts as the cup product with `π^* c`. -/
instance instAlgebraEven :
    Algebra (EvenClassifyingCohomology G k) (EquivariantCohomology G X k) :=
  RingHom.toAlgebra' ((equivBorel G X k).symm.toAlgHom.comp
    ((TopCat.singularCohomologyAlgHom (projHom G (MilnorBundleFiber G) X)).comp
      (TopCat.of (MilnorClassifyingSpace G)).evenSingularCohomologyInclusion)).toRingHom
    -- A tactic block keeps the private lemma inside a proof, which the public instance does not
    -- expose; its statement is the required one once the coercion of the composite is unfolded.
    fun c y ↦ by exact equivBorel_symm_mul_comm G X k c y

variable {G X k}

/-- The structure map of the equivariant cohomology ring over the even cohomology ring of `BG` is
the pullback along `EG ×_G X → BG`. -/
@[simp]
theorem equivBorel_algebraMap (c : EvenClassifyingCohomology G k) :
    equivBorel G X k (algebraMap _ _ c) =
      TopCat.singularCohomologyAlgHom (projHom G (MilnorBundleFiber G) X)
        ((TopCat.of (MilnorClassifyingSpace G)).evenSingularCohomologyInclusion c) :=
  (equivBorel G X k).apply_symm_apply _

/-- The product of a homogeneous class of `BG` with a homogeneous class of the Borel construction is
the cup product with the pullback along `EG ×_G X → BG`. -/
theorem of_smul_equivBorel_symm_of {i d : ℕ}
    (a : (TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) (2 * i))
    (y : (TopCat.of (BorelConstruction G X)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d) :
    (DirectSum.of (fun i ↦ ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
        (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) (2 * i) : Type u)) i a :
        EvenClassifyingCohomology G k) • (equivBorel G X k).symm (DirectSum.of _ d y) =
      (equivBorel G X k).symm (DirectSum.of _ (2 * i + d)
        ((TopCat.of (BorelConstruction G X)).singularCup k (λ_ _).inv (λ_ _).hom (2 * i) d
          (2 * i + d) rfl
          (TopCat.singularCohomologyMap (projHom G (MilnorBundleFiber G) X) (2 * i) a) y)) := by
  refine (equivBorel G X k).injective ?_
  rw [Algebra.smul_def, map_mul, equivBorel_algebraMap, AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, TopCat.evenSingularCohomologyInclusion_of,
    TopCat.singularCohomologyAlgHom_of, TopCat.of_mul_of_singularCohomology]

instance instIsScalarTower :
    IsScalarTower k (EvenClassifyingCohomology G k) (EquivariantCohomology G X k) :=
  .of_algebraMap_eq fun r ↦ (equivBorel G X k).injective <| by
    rw [equivBorel_algebraMap, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]

/-- The equivariant cohomology of the empty space is zero. -/
instance instSubsingletonOfIsEmpty [IsEmpty X] : Subsingleton (EquivariantCohomology G X k) :=
  have : IsEmpty (BorelConstruction G X) := ⟨fun ⟨_, w⟩ ↦ by
    obtain ⟨-, x, -⟩ := exists_mk w
    exact isEmptyElim x⟩
  have : IsEmpty (TopCat.of (BorelConstruction G X)) := this
  (equivBorel G X k).toEquiv.subsingleton

/-! ### Functoriality -/

section Map

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

variable (k) in
/-- **The pullback in equivariant cohomology** `f^* : H_G^*(Y; k) → H_G^*(X; k)` along a continuous
equivariant map `f : X → Y`, as a homomorphism of algebras over the even cohomology ring of `BG`. It
is the pullback along the induced map `EG ×_G X → EG ×_G Y`. -/
def map (f : X →[G] Y) (hf : Continuous f) :
    EquivariantCohomology G Y k →ₐ[EvenClassifyingCohomology G k] EquivariantCohomology G X k :=
  { ((equivBorel G X k).symm.toAlgHom.comp
      ((TopCat.singularCohomologyAlgHom (TopCat.ofHom
        ⟨totalSpaceMap (P := MilnorBundleFiber G) f, continuous_totalSpaceMap f hf⟩)).comp
        (equivBorel G Y k).toAlgHom)).toRingHom with
    commutes' c := by
      -- The induced map of Borel constructions lies over `BG`.
      have h : TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) f,
          continuous_totalSpaceMap f hf⟩ ≫ projHom G (MilnorBundleFiber G) Y =
          projHom G (MilnorBundleFiber G) X := TopCat.ext fun z ↦ totalSpaceMap_proj f z
      refine (equivBorel G X k).injective ?_
      refine (AlgEquiv.apply_symm_apply _ _).trans ?_
      rw [equivBorel_algebraMap, ← h, TopCat.singularCohomologyAlgHom_comp, AlgHom.comp_apply,
        ← equivBorel_algebraMap, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] }

/-- The pullback along `f` is the pullback along the map of Borel constructions induced by `f`. -/
@[simp]
theorem equivBorel_map (f : X →[G] Y) (hf : Continuous f) (y : EquivariantCohomology G Y k) :
    equivBorel G X k (map k f hf y) = TopCat.singularCohomologyAlgHom (TopCat.ofHom
        ⟨totalSpaceMap (P := MilnorBundleFiber G) f, continuous_totalSpaceMap f hf⟩)
      (equivBorel G Y k y) :=
  (equivBorel G X k).apply_symm_apply _

/-- The identity map induces the identity in equivariant cohomology. -/
@[simp]
theorem map_id : map k (MulActionHom.id G : X →[G] X) continuous_id = AlgHom.id _ _ := by
  refine AlgHom.ext fun y ↦ (equivBorel G X k).injective ?_
  have h : TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) (MulActionHom.id G : X →[G] X),
      continuous_totalSpaceMap _ continuous_id⟩ = 𝟙 _ := TopCat.ext fun z ↦ totalSpaceMap_id z
  rw [equivBorel_map, h, TopCat.singularCohomologyAlgHom_id, AlgHom.id_apply, AlgHom.id_apply]

/-- **Functoriality of equivariant cohomology**: `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem map_comp (f : X →[G] Y) (g : Y →[G] Z) (hf : Continuous f) (hg : Continuous g) :
    map k (g.comp f) (hg.comp hf) = (map k f hf).comp (map k g hg) := by
  refine AlgHom.ext fun y ↦ (equivBorel G X k).injective ?_
  have h : TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) (g.comp f),
      continuous_totalSpaceMap _ (hg.comp hf)⟩ =
      TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) f, continuous_totalSpaceMap f hf⟩ ≫
        TopCat.ofHom ⟨totalSpaceMap (P := MilnorBundleFiber G) g, continuous_totalSpaceMap g hg⟩ :=
    TopCat.ext fun z ↦ totalSpaceMap_comp f g z
  rw [AlgHom.comp_apply, equivBorel_map, equivBorel_map, equivBorel_map, h,
    TopCat.singularCohomologyAlgHom_comp, AlgHom.comp_apply]

variable (k) in
/-- **Equivariant deformation retractions compute equivariant cohomology.** Let `i : X → Y` and
`r : Y → X` be continuous equivariant maps with `r ∘ i = id`, and let `i ∘ r` be joined to the
identity of `Y` by a homotopy through equivariant maps. Then `i^* : H_G^*(Y; k) → H_G^*(X; k)` is
bijective. -/
theorem bijective_map_of_homotopy (i : X →[G] Y) (r : Y →[G] X) (hi : Continuous i)
    (hr : Continuous r) (hri : ∀ x, r (i x) = x)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id Y))
    (hH : ∀ (s : unitInterval) (g : G) (y : Y), H (s, g • y) = g • H (s, y)) :
    Function.Bijective (map k i hi) := by
  have h := TopCat.bijective_singularCohomologyAlgHom (k := k) (TopCat.ofHom
      ⟨totalSpaceMap (P := MilnorBundleFiber G) i, continuous_totalSpaceMap i hi⟩) fun n ↦ by
    rw [← totalSpaceHomotopyEquivOfDeformationRetraction_toFun i r hi hr hri H hH]
    exact HomotopyEquiv.isIso_singularCohomologyMap _ (ModuleCat.of k k) k _ n
  exact (equivBorel G X k).symm.bijective.comp (h.comp (equivBorel G Y k).bijective)

end Map

/-! ### Trivial actions -/

section Trivial

variable (k) in
/-- **The equivariant cohomology of a trivial action** is the cohomology ring of `BG × X`, through
the homeomorphism `EG ×_G X ≃ₜ BG × X`. -/
def equivProdOfTrivial (hX : ∀ (g : G) (x : X), g • x = x) :
    EquivariantCohomology G X k ≃ₐ[k]
      (⨁ n, ((TopCat.of (MilnorClassifyingSpace G × X)).singularCohomology
        (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n : Type u)) :=
  let e := TopCat.isoOfHomeo (prodHomeomorphOfTrivial (MilnorBundleFiber G) hX)
  (equivBorel G X k).trans (AlgEquiv.ofAlgHom
    (TopCat.singularCohomologyAlgHom e.inv) (TopCat.singularCohomologyAlgHom e.hom)
    (by rw [← TopCat.singularCohomologyAlgHom_comp, e.inv_hom_id,
      TopCat.singularCohomologyAlgHom_id])
    (by rw [← TopCat.singularCohomologyAlgHom_comp, e.hom_inv_id,
      TopCat.singularCohomologyAlgHom_id]))

/-- The inverse of the isomorphism `TauCeti.EquivariantCohomology.equivProdOfTrivial` is the
pullback along the homeomorphism `EG ×_G X ≃ₜ BG × X`. -/
@[simp]
theorem equivBorel_equivProdOfTrivial_symm (hX : ∀ (g : G) (x : X), g • x = x)
    (y : ⨁ n, ((TopCat.of (MilnorClassifyingSpace G × X)).singularCohomology
      (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) n : Type u)) :
    equivBorel G X k ((equivProdOfTrivial k hX).symm y) = TopCat.singularCohomologyAlgHom
      (TopCat.isoOfHomeo (prodHomeomorphOfTrivial (MilnorBundleFiber G) hX)).hom y :=
  (equivBorel G X k).apply_symm_apply _

/-- For a trivial action, the even cohomology ring of `BG` acts on `H_G^*(X; k) = H^*(BG × X; k)`
through the pullback along the first projection. -/
theorem equivProdOfTrivial_algebraMap (hX : ∀ (g : G) (x : X), g • x = x)
    (c : EvenClassifyingCohomology G k) :
    equivProdOfTrivial k hX (algebraMap _ _ c) = TopCat.singularCohomologyAlgHom
      (TopCat.ofHom (ContinuousMap.fst : C(MilnorClassifyingSpace G × X, _)))
      ((TopCat.of (MilnorClassifyingSpace G)).evenSingularCohomologyInclusion c) := by
  refine ((equivProdOfTrivial k hX).symm.injective ((equivBorel G X k).injective ?_)).symm
  have h : (TopCat.isoOfHomeo (prodHomeomorphOfTrivial (MilnorBundleFiber G) hX)).hom ≫
      TopCat.ofHom (ContinuousMap.fst : C(MilnorClassifyingSpace G × X, _)) =
      projHom G (MilnorBundleFiber G) X := TopCat.ext fun z ↦ fst_prodHomeomorphOfTrivial hX z
  rw [AlgEquiv.symm_apply_apply, equivBorel_equivProdOfTrivial_symm, equivBorel_algebraMap,
    ← AlgHom.comp_apply, ← TopCat.singularCohomologyAlgHom_comp, h]

end Trivial

end EquivariantCohomology

end TauCeti
