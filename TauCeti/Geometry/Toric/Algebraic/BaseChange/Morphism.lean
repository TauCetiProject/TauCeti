/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Separated
public import TauCeti.Geometry.Toric.Algebraic.Fan.LeastCone
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Morphisms of toric schemes over arbitrary commutative rings

Let `f : FanHom Φ Ψ` be a morphism of finite fans, given by a lattice homomorphism `f.latticeMap`
whose real-linear extension carries each cone of `Φ` into a cone of `Ψ`. For any commutative ring
`R`, each affine chart `Spec R[P_σ]` maps into the chart `Spec R[P_τ]` of the least cone `τ` of
`Ψ` containing the image of `σ`, through restriction of characters `R[P_τ] → R[P_σ]`. These
chart morphisms are compatible with face inclusions, so they glue to a morphism of `Spec R`-schemes

`f.finiteFanSchemeMap R : Φ.finiteFanScheme R ⟶ Ψ.finiteFanScheme R`.

This construction is functorial in `f` (preserving identities and compositions), commutes with
arbitrary coefficient ring changes `R → S`, and is automatically separated, quasi-compact, and
locally of finite type over every commutative ring `R`.

## Main definitions and results

* `TauCeti.Toric.coneChartRingMap` and `TauCeti.Toric.coneChartMap`: the chart ring map
  `R[P_τ] →ₐ[R] R[P_σ]` and the affine chart morphism `Spec R[P_σ] ⟶ Spec R[P_τ]` induced by a
  compatible map of lattices carrying `σ` into `τ`.
* `TauCeti.Toric.FanHom.affineChartMap` and `TauCeti.Toric.FanHom.finiteFanSchemeMap`: the chart
  morphism to the least target cone and the glued morphism of toric schemes over `Spec R`.
* `TauCeti.Toric.FanHom.affineChartι_comp_finiteFanSchemeMap_of_mapsTo`: chartwise description for
  any target cone containing the image of `σ`.
* `TauCeti.Toric.FanHom.finiteFanSchemeMap_id`, `TauCeti.Toric.FanHom.finiteFanSchemeMap_comp`,
  and `TauCeti.Toric.FanHom.fan_finiteFanSchemeMap_comp_finiteFanSchemeMap`: functoriality and
  compatibility with arbitrary coefficient change.
* `TauCeti.Toric.FanHom.locallyOfFiniteType_finiteFanSchemeMap`: local finite type.
  Separatedness and quasi-compactness follow from the general scheme instances.

The affine maps generalize the complex-coefficient constructions of
`TauCeti/Geometry/Toric/Algebraic/AffineScheme.lean` and
`TauCeti/Geometry/Toric/Algebraic/FaceLocalization.lean`. The construction by gluing
generalizes `TauCeti/Geometry/Toric/Algebraic/Fan/Scheme.lean` to arbitrary commutative rings.
## References

* W. Fulton, *Introduction to Toric Varieties*, §1.4 and §3.3.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Theorem 3.3.4.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, §6.1.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

/-! ### Cone chart morphisms -/

section ConeChartRing

variable (R : Type*) [CommSemiring R] {N N' N'' V V' V'' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V'']
  [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'} {υ : PointedCone ℝ V''}

/-- The `R`-algebra map `R[P_τ] →ₐ[R] R[P_σ]` induced by a compatible map of integral lattices
carrying the cone `σ` into `τ`. -/
noncomputable def coneChartRingMap (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    affineChartRing R hi' τ →ₐ[R] affineChartRing R hi σ :=
  mapDomainAlgHom R R (dualSemigroupMap hi hi' f g hfg hστ)

/-- The cone chart ring map sends a character monomial to the monomial of its pullback. -/
@[simp]
theorem coneChartRingMap_single (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) (m : dualSemigroup hi' τ) (r : R) :
    coneChartRingMap R hi hi' f g hfg hστ (single m r) =
      single (dualSemigroupMap hi hi' f g hfg hστ m) r := by
  simp [coneChartRingMap]

/-- The cone chart ring map of the identity is the identity. -/
@[simp]
theorem coneChartRingMap_id (hi : IsIntegralLattice i) :
    coneChartRingMap R hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
        (Set.mapsTo_id (σ : Set V)) =
      AlgHom.id R (affineChartRing R hi σ) := by
  rw [coneChartRingMap, dualSemigroupMap_id, AddMonoidAlgebra.mapDomainAlgHom_id]

/-- Cone chart ring maps compose contravariantly. -/
@[simp]
theorem coneChartRingMap_comp (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (hi'' : IsIntegralLattice i'') (f : N →+ N') (f' : N' →+ N'')
    (g : V →ₗ[ℝ] V') (g' : V' →ₗ[ℝ] V'')
    (hfg : ∀ n, g (i n) = i' (f n)) (hf'g' : ∀ n, g' (i' n) = i'' (f' n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V'))
    (hτυ : Set.MapsTo g' (τ : Set V') (υ : Set V'')) :
    (coneChartRingMap R hi hi' f g hfg hστ).comp
        (coneChartRingMap R hi' hi'' f' g' hf'g' hτυ) =
      coneChartRingMap R hi hi'' (f'.comp f) (g' ∘ₗ g)
        (fun n ↦ by simp [hfg, hf'g']) (hτυ.comp hστ) := by
  unfold coneChartRingMap
  rw [dualSemigroupMap_comp, AddMonoidAlgebra.mapDomainAlgHom_comp]

/-- Face restriction is the special case of `coneChartRingMap` for the identity lattice map. -/
theorem faceAffineChartRingMap_eq_coneChartRingMap (hi : IsIntegralLattice i)
    {τ σ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) :
    faceAffineChartRingMap R hi hτσ =
      coneChartRingMap R hi hi (AddMonoidHom.id N) (LinearMap.id : V →ₗ[ℝ] V) (fun _ ↦ rfl)
        (show Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) (τ : Set V) (σ : Set V) from
          fun _ hx ↦ hτσ.le hx) := by
  apply AlgHom.toRingHom_injective
  refine (faceAffineChartRingMap_toRingHom R hi hτσ).trans ?_
  have h : Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) (τ : Set V) (σ : Set V) :=
    fun _ hx ↦ hτσ.le hx
  exact congrArg (mapDomainRingHom R) (show AddSubmonoid.inclusion (dualSemigroup_anti hi hτσ.le) =
      dualSemigroupMap hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl) h from
    AddMonoidHom.ext fun m ↦ Subtype.ext (coe_dualSemigroupMap_id hi h m).symm)

/-- Changing coefficients commutes with the cone chart ring map. -/
theorem coneChartRingMap_comp_algebraMap (S : Type*) [CommSemiring S] [Algebra R S]
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    (coneChartRingMap S hi hi' f g hfg hστ).toRingHom.comp
        (algebraMap (affineChartRing R hi' τ) (affineChartRing S hi' τ)) =
      (algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ)).comp
        (coneChartRingMap R hi hi' f g hfg hστ).toRingHom := by
  exact (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom (algebraMap R S)
    (dualSemigroupMap hi hi' f g hfg hστ)).symm

end ConeChartRing

section ConeChartScheme

universe u

variable (R : Type u) [CommRing R] {N N' N'' : Type u} {V V' V'' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V'']
  [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'} {υ : PointedCone ℝ V''}

/-- The morphism of affine toric charts `Spec R[P_σ] ⟶ Spec R[P_τ]` induced by a compatible map
of integral lattices carrying `σ` into `τ`. -/
noncomputable def coneChartMap (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    affineChart R hi σ ⟶ affineChart R hi' τ :=
  Spec.map (CommRingCat.ofHom (coneChartRingMap R hi hi' f g hfg hστ).toRingHom)

/-- The cone chart map of the identity is the identity. -/
@[simp]
theorem coneChartMap_id (hi : IsIntegralLattice i) :
    coneChartMap R hi hi (AddMonoidHom.id N) LinearMap.id (fun _ ↦ rfl)
        (Set.mapsTo_id (σ : Set V)) =
      𝟙 (affineChart R hi σ) := by
  rw [coneChartMap, coneChartRingMap_id]
  exact Spec.map_id _

/-- Cone chart maps compose covariantly. -/
@[simp]
theorem coneChartMap_comp (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (hi'' : IsIntegralLattice i'') (f : N →+ N') (f' : N' →+ N'')
    (g : V →ₗ[ℝ] V') (g' : V' →ₗ[ℝ] V'')
    (hfg : ∀ n, g (i n) = i' (f n)) (hf'g' : ∀ n, g' (i' n) = i'' (f' n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V'))
    (hτυ : Set.MapsTo g' (τ : Set V') (υ : Set V'')) :
    coneChartMap R hi hi' f g hfg hστ ≫ coneChartMap R hi' hi'' f' g' hf'g' hτυ =
      coneChartMap R hi hi'' (f'.comp f) (g' ∘ₗ g)
        (fun n ↦ by simp [hfg, hf'g']) (hτυ.comp hστ) := by
  rw [coneChartMap, coneChartMap, coneChartMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h.toRingHom))
    (coneChartRingMap_comp R hi hi' hi'' f f' g g' hfg hf'g' hστ hτυ)

/-- A cone chart map lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem coneChartMap_comp_specMap_algebraMap (hi : IsIntegralLattice i)
    (hi' : IsIntegralLattice i') (f : N →+ N') (g : V →ₗ[ℝ] V')
    (hfg : ∀ n, g (i n) = i' (f n)) (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    coneChartMap R hi hi' f g hfg hστ ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (affineChartRing R hi' τ))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (affineChartRing R hi σ))) := by
  exact Spec.map_algHom_comp_map_algebraMap (coneChartRingMap R hi hi' f g hfg hστ)

/-- Face chart morphisms are the special case of `coneChartMap` for the identity lattice map. -/
theorem faceAffineChartMap_eq_coneChartMap (hi : IsIntegralLattice i)
    {τ σ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) :
    faceAffineChartMap R hi hτσ =
      coneChartMap R hi hi (AddMonoidHom.id N) (LinearMap.id : V →ₗ[ℝ] V) (fun _ ↦ rfl)
        (show Set.MapsTo (LinearMap.id : V →ₗ[ℝ] V) (τ : Set V) (σ : Set V) from
          fun _ hx ↦ hτσ.le hx) := by
  rw [faceAffineChartMap_def, coneChartMap, faceAffineChartRingMap_eq_coneChartRingMap]

/-- Changing coefficients commutes with the cone chart map. -/
theorem affineChartMap_comp_coneChartMap (S : Type u) [CommRing S] [Algebra R S]
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hστ : Set.MapsTo g (σ : Set V) (τ : Set V')) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ))) ≫
        coneChartMap R hi hi' f g hfg hστ =
      coneChartMap S hi hi' f g hfg hστ ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (affineChartRing R hi' τ) (affineChartRing S hi' τ))) := by
  rw [coneChartMap, coneChartMap, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h ↦ Spec.map (CommRingCat.ofHom h))
    (coneChartRingMap_comp_algebraMap R S hi hi' f g hfg hστ).symm

end ConeChartScheme

/-! ### Morphisms of toric schemes induced by fan morphisms -/

namespace FanHom

universe u

variable {N N' N'' : Type u} {V V' V'' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V'']
  [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {Φ : Fan i} {Ψ : Fan i'} {Ω : Fan i''}

/-- The affine chart map induced by a fan morphism `f : FanHom Φ Ψ` from the chart of `σ` over `R`
to the chart of the least target cone containing `f(σ)`. -/
noncomputable def affineChartMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R] (σ : Φ.cones) :
    affineChart R Φ.lattice σ ⟶
      affineChart R Ψ.lattice (f.leastCone σ.property) :=
  coneChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
    (f.mapsTo_leastCone σ.property)

/-- The chart maps induced by a fan morphism commute with face inclusions. -/
@[reassoc (attr := simp)]
theorem faceAffineChartMap_comp_affineChartMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R]
    {τ σ : Φ.cones} (h : τ.val.IsFaceOf σ.val) :
    faceAffineChartMap R Φ.lattice h ≫ f.affineChartMap R σ =
      f.affineChartMap R τ ≫ faceAffineChartMap R Ψ.lattice
        (f.leastCone_isFaceOf (τ := τ.val) (σ := σ.val) σ.property h) := by
  unfold affineChartMap
  rw [faceAffineChartMap_eq_coneChartMap, faceAffineChartMap_eq_coneChartMap,
    coneChartMap_comp, coneChartMap_comp]
  rfl

private theorem finiteFanSchemeMap_compat (f : FanHom Φ Ψ) (R : Type u) [CommRing R]
    {τ σ : Φ.cones} (h : τ ≤ σ) :
    faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property h) ≫
        (f.affineChartMap R σ ≫
          Ψ.affineChartι R ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩) =
      f.affineChartMap R τ ≫
        Ψ.affineChartι R ⟨f.leastCone τ.property, f.leastCone_mem τ.property⟩ := by
  have hface := f.leastCone_isFaceOf (τ := τ.val) (σ := σ.val) σ.property
    (Φ.isFaceOf_of_le σ.property τ.property h)
  have h1 := f.faceAffineChartMap_comp_affineChartMap_assoc R
    (Φ.isFaceOf_of_le σ.property τ.property h)
    (Ψ.affineChartι R ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩)
  exact h1.trans (congrArg (f.affineChartMap R τ ≫ ·)
    (Ψ.faceAffineChartMap_comp_affineChartι R
      (τ := ⟨f.leastCone τ.property, f.leastCone_mem τ.property⟩)
      (σ := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩) hface))

/-- The morphism of toric schemes `Φ.finiteFanScheme R ⟶ Ψ.finiteFanScheme R` induced by a
morphism of finite fans `f : FanHom Φ Ψ`, obtained by gluing the chart maps. -/
noncomputable def finiteFanSchemeMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    Φ.finiteFanScheme R ⟶ Ψ.finiteFanScheme R :=
  Φ.finiteFanSchemeDesc R
    (fun σ ↦ f.affineChartMap R σ ≫
      Ψ.affineChartι R ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩)
    (f.finiteFanSchemeMap_compat R)

/-- On each source chart, `f.finiteFanSchemeMap R` agrees with `f.affineChartMap R σ` followed by
the inclusion of the least target chart. -/
@[reassoc (attr := simp)]
theorem affineChartι_comp_finiteFanSchemeMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R]
    (σ : Φ.cones) :
    Φ.affineChartι R σ ≫ f.finiteFanSchemeMap R =
      f.affineChartMap R σ ≫
        Ψ.affineChartι R ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩ :=
  Φ.affineChartι_finiteFanSchemeDesc R _ (f.finiteFanSchemeMap_compat R) σ

/-- If a target cone `τ` contains the image of `σ`, then on the chart of `σ` the morphism
`f.finiteFanSchemeMap R` is the cone chart map into the chart of `τ` followed by its inclusion. -/
theorem affineChartι_comp_finiteFanSchemeMap_of_mapsTo (f : FanHom Φ Ψ) (R : Type u) [CommRing R]
    (σ : Φ.cones) (τ : Ψ.cones) (hmaps : Set.MapsTo f.realMap (σ.val : Set V) (τ.val : Set V')) :
    Φ.affineChartι R σ ≫ f.finiteFanSchemeMap R =
      coneChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps ≫
        Ψ.affineChartι R τ := by
  have hface : (f.leastCone σ.property).IsFaceOf τ.val :=
    Ψ.isFaceOf_of_le τ.property (f.leastCone_mem σ.property)
      (f.leastCone_le σ.property τ.property hmaps.image_subset)
  have hcompat := Ψ.faceAffineChartMap_comp_affineChartι R
    (τ := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩) (σ := τ) hface
  rw [f.affineChartι_comp_finiteFanSchemeMap R σ, ← hcompat, ← Category.assoc]
  refine congrArg (· ≫ Ψ.affineChartι R τ) ?_
  rw [affineChartMap, faceAffineChartMap_eq_coneChartMap]
  refine (coneChartMap_comp R Φ.lattice Ψ.lattice Ψ.lattice f.latticeMap (AddMonoidHom.id N')
    f.realMap LinearMap.id f.map_lattice (fun _ ↦ rfl) _ _).trans ?_
  simp

/-- The morphism induced by a fan morphism lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem finiteFanSchemeMap_comp_finiteFanSchemeToSpec (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    f.finiteFanSchemeMap R ≫ Ψ.finiteFanSchemeToSpec R = Φ.finiteFanSchemeToSpec R := by
  refine Φ.finiteFanScheme_hom_ext R fun σ ↦ ?_
  rw [f.affineChartι_comp_finiteFanSchemeMap_assoc R σ,
    Ψ.affineChartι_finiteFanSchemeToSpec R, Φ.affineChartι_finiteFanSchemeToSpec R,
    affineChartMap, coneChartMap_comp_specMap_algebraMap]

/-- `f.finiteFanSchemeMap R` is a morphism over `Spec R`. -/
instance isOver_finiteFanSchemeMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    (f.finiteFanSchemeMap R).IsOver (Spec (.of R)) where
  comp_over := f.finiteFanSchemeMap_comp_finiteFanSchemeToSpec R

/-- The identity fan morphism induces the identity on toric schemes. -/
@[simp]
theorem finiteFanSchemeMap_id (Φ : Fan i) (R : Type u) [CommRing R] :
    (FanHom.id Φ).finiteFanSchemeMap R = 𝟙 (Φ.finiteFanScheme R) := by
  refine Φ.finiteFanScheme_hom_ext R fun σ ↦ ?_
  have hmaps : Set.MapsTo (FanHom.id Φ).realMap (σ.val : Set V) (σ.val : Set V) := by
    rw [id_realMap]; exact Set.mapsTo_id _
  rw [(FanHom.id Φ).affineChartι_comp_finiteFanSchemeMap_of_mapsTo R σ σ hmaps]
  simp

/-- Composition of fan morphisms induces composition of toric scheme morphisms. -/
@[simp]
theorem finiteFanSchemeMap_comp (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    (g.comp f).finiteFanSchemeMap R = f.finiteFanSchemeMap R ≫ g.finiteFanSchemeMap R := by
  refine Φ.finiteFanScheme_hom_ext R fun σ ↦ ?_
  let τ : Ψ.cones := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩
  let υ : Ω.cones := ⟨g.leastCone τ.property, g.leastCone_mem τ.property⟩
  have hmaps_f : Set.MapsTo f.realMap (σ.val : Set V) (τ.val : Set V') :=
    f.mapsTo_leastCone σ.property
  have hmaps_g : Set.MapsTo g.realMap (τ.val : Set V') (υ.val : Set V'') :=
    g.mapsTo_leastCone τ.property
  have hmaps_gf : Set.MapsTo (g.comp f).realMap (σ.val : Set V) (υ.val : Set V'') := by
    rw [comp_realMap]
    exact hmaps_g.comp hmaps_f
  rw [(g.comp f).affineChartι_comp_finiteFanSchemeMap_of_mapsTo R σ υ hmaps_gf,
    f.affineChartι_comp_finiteFanSchemeMap_assoc R σ,
    g.affineChartι_comp_finiteFanSchemeMap R τ, ← Category.assoc]
  refine congrArg (· ≫ Ω.affineChartι R υ) ?_
  unfold affineChartMap
  rw [coneChartMap_comp]
  simp only [comp_latticeMap, comp_realMap]

/-- The toric scheme morphism induced by a fan morphism commutes with arbitrary change of
coefficients `R → S`. -/
theorem fan_finiteFanSchemeMap_comp_finiteFanSchemeMap (f : FanHom Φ Ψ)
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Φ.finiteFanSchemeMap R S ≫ f.finiteFanSchemeMap R =
      f.finiteFanSchemeMap S ≫ Ψ.finiteFanSchemeMap R S := by
  refine Φ.finiteFanScheme_hom_ext S fun σ ↦ ?_
  rw [Φ.affineChartι_finiteFanSchemeMap_assoc R S σ,
    f.affineChartι_comp_finiteFanSchemeMap R σ,
    f.affineChartι_comp_finiteFanSchemeMap_assoc S σ,
    Ψ.affineChartι_finiteFanSchemeMap R S ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ Ψ.affineChartι R _) ?_
  rw [affineChartMap, affineChartMap]
  exact affineChartMap_comp_coneChartMap R S Φ.lattice Ψ.lattice f.latticeMap f.realMap
    f.map_lattice _

/-- The toric scheme morphism induced by a fan morphism is locally of finite type. -/
instance locallyOfFiniteType_finiteFanSchemeMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    LocallyOfFiniteType (f.finiteFanSchemeMap R) := by
  have : LocallyOfFiniteType (f.finiteFanSchemeMap R ≫ Ψ.finiteFanSchemeToSpec R) := by
    rw [f.finiteFanSchemeMap_comp_finiteFanSchemeToSpec R]; infer_instance
  exact locallyOfFiniteType_of_comp (f.finiteFanSchemeMap R) (Ψ.finiteFanSchemeToSpec R)

end FanHom

end TauCeti.Toric
