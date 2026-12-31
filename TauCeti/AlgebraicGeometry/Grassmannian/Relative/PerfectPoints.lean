/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Perfect
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Pullback
public import TauCeti.RingTheory.Grassmannian.Perfect
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.FiberComparison

/-!
# Relative Grassmannians as functors on perfect algebras

Let `X` be a perfect scheme over `R` and `E` a quasi-coherent module on `X`. The relative
Grassmannian `G(d, E)` over `X` has a functor of points on perfect `R`-algebras, and its fibre over
the inclusion of an affine open `U` of `X` is the functor of rank `d` quotients of the module
`Γ(E, U)`. Conversely, let `F → X` be a map from a Zariski sheaf on perfect `R`-algebras, whose
fibre over every affine open `U` is the functor of rank `d` quotients of `Γ(E, U)`, compatibly with
restriction. Then `F` is the functor of points of `G(d, E)`. The relative Grassmannian as a scheme
over `R` is `AlgebraicGeometry.Scheme.Modules.grassmannianOver X E d`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianFiberMap X E d U`: the map from the Grassmannian
  functor of `Γ(E, U)` to the functor of points of `G(d, E)`.
* `AlgebraicGeometry.Scheme.Modules.perfectPointsFunctorGrassmannianOverIso p f d i`: for
  `f : T ⟶ X` bijective on points over perfect algebras and `i : f^* E ≅ E'`, the isomorphism
  between the functors of points of `G(d, E')` and of `G(d, E)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiber_grassmannianFiberMap`: the fibre of `G(d, E)` over `U`
  is the Grassmannian functor of `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_perfectPointsFunctor_grassmannianOver`: a sheaf over
  `X` whose fibres are these Grassmannian functors, compatibly with restriction, is the functor of
  points of `G(d, E)`, compatibly with the identifications of the fibres.
* `AlgebraicGeometry.Scheme.Modules.isIso_perfectPointsFunctor_map_grassmannianPullbackHom`: a
  morphism `f : T ⟶ X` which is bijective on points over perfect algebras, such as `X^perf ⟶ X`,
  induces a bijection between the points of `G(d, E')`, for `E' ≅ f^* E`, and of `G(d, E)`.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.
-/

public section

open CategoryTheory Opposite CommAlgCat TauCeti TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect
open scoped TensorProduct Module.Grassmannian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] (X : Over (Spec (CommRingCat.of R)))
  [Scheme.IsPerfect X.left p] (E : X.left.Modules) [E.IsQuasicoherent] (d : ℕ)

attribute [local instance] Over.sectionsAlgebra

/-- For an affine open `U` of `X`, the map from the functor of rank `d` quotients of `Γ(E, U)` to
the points of the relative Grassmannian `G(d, E)`. -/
noncomputable def grassmannianFiberMap (U : X.left.affineOpens) :
    Grassmannian.perfectFunctor p Γ(E, U.val) d ⟶
      perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) U.val).obj) ⋙
        (perfectPointsFunctor p R).obj (grassmannianOver X E d) where
  -- By definition a point over `T` of the first functor is a quotient `N` of `T ⊗ Γ(E, U)`, and one
  -- of the second is a morphism `Spec T ⟶ G(d, E)` over `Spec R`.
  app T := ↾fun (N : G(d, T.obj ⊗[Γ(X.left, U.val)] Γ(E, U.val); T.obj)) ↦
    Over.homMk (Module.Grassmannian.toSchemeHom N ≫ grassmannianι E d U :
        Spec (.of T.obj) ⟶ grassmannian E d) <| by
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ X.hom) (toSchemeHom_comp_grassmannianι_toBase E d U N))).trans ?_
      exact (congrArg (· ≫ X.hom)
        (X.map_perfectStructureMap_fromSpecOver_left U.property T)).symm.trans (Over.w _)
  naturality T T' χ := by
    apply ConcreteCategory.hom_ext
    intro (N : G(d, T.obj ⊗[Γ(X.left, U.val)] Γ(E, U.val); T.obj))
    refine Over.OverMorphism.ext ?_
    refine Eq.trans ?_ (perfectPointsFunctor_obj_map_apply_left (X := grassmannianOver X E d)
      ((perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) U.val).obj)).map χ)
        _).symm
    exact (congrArg (· ≫ grassmannianι E d U)
      (Module.Grassmannian.toSchemeHom_map χ.hom.hom N)).trans (Category.assoc _ _ _)

/-- The morphism of schemes attached to a quotient of `Γ(E, U)` by `grassmannianFiberMap`: it is the
morphism to the Grassmannian of `Γ(E, U)` followed by the chart of `G(d, E)`. -/
theorem grassmannianFiberMap_app_left (U : X.left.affineOpens)
    (T : PerfectFpAlgCat.{u} p (X.perfectSectionsAlg (p := p) U.val).obj)
    (N : G(d, T.obj ⊗[Γ(X.left, U.val)] Γ(E, U.val); T.obj)) :
    Over.Hom.left ((grassmannianFiberMap X E d U).app T N) =
      Module.Grassmannian.toSchemeHom N ≫ grassmannianι E d U :=
  (rfl)

/-- The fibre of `G(d, E)` over the inclusion of an affine open `U` is the functor of rank `d`
quotients of `Γ(E, U)`. -/
theorem isFiber_grassmannianFiberMap (U : X.left.affineOpens) :
    IsFiber (S := X.perfectSectionsAlg (p := p) U.val)
      ((perfectPointsFunctor p R).map (grassmannianOverToBase X E d))
      (U.property.fromSpecOver (R := R)) (grassmannianFiberMap X E d U) where
  injective T N N' h := by
    refine Module.Grassmannian.toSchemeHom_injective <| (cancel_mono (grassmannianι E d U)).1 ?_
    exact (grassmannianFiberMap_app_left X E d U T N).symm.trans <|
      (congrArg (fun z ↦ Over.Hom.left z) h).trans (grassmannianFiberMap_app_left X E d U T N')
  mem_range_iff {T y} := by
    constructor
    · rintro ⟨N, rfl⟩
      refine Over.OverMorphism.ext <| (perfectPointsFunctor_map_app_apply_left _ _).trans ?_
      exact (congrArg (· ≫ grassmannianToBase E d)
        (grassmannianFiberMap_app_left X E d U T N)).trans <|
          (toSchemeHom_comp_grassmannianι_toBase E d U (T := T.obj) N).trans
            (X.map_perfectStructureMap_fromSpecOver_left U.property T).symm
    · intro h
      let f : Spec (.of T.obj) ⟶ grassmannian E d := Over.Hom.left y
      have hf : Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, U.val) T.obj)) ≫
          U.property.fromSpec = f ≫ grassmannianToBase E d :=
        (X.map_perfectStructureMap_fromSpecOver_left U.property T).symm.trans
          ((congrArg (fun z ↦ Over.Hom.left z) h).symm.trans
            (perfectPointsFunctor_map_app_apply_left _ y))
      have H := isPullback_grassmannianι_fromSpec E d U
      obtain ⟨N, hN⟩ := Module.Grassmannian.exists_toSchemeHom_eq (H.lift _ _ hf) (H.lift_fst _ _ _)
      exact ⟨N, Over.OverMorphism.ext <| (grassmannianFiberMap_app_left X E d U T N).trans <|
        (congrArg (· ≫ _) hN).trans (H.lift_snd _ _ _)⟩

variable {X d}

/-- Let `V ≤ U` be affine opens. If the chart `G(d, Γ(E, V)) ⟶ G(d, Γ(E, U))` sends `N` to `N'`,
then `N` and `N'` define the same point of `G(d, E)`. -/
private theorem map_grassmannianFiberMap_app {U V : X.left.affineOpens} (h : V.val ≤ U.val)
    (T : PerfectFpAlgCat.{u} p (X.perfectSectionsAlg (p := p) V.val).obj)
    (ψ : (perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) U.val).obj)).obj
        ((perfectRestrictScalars (X.left.presheaf.map (homOfLE h).op).hom).obj T) ⟶
      (perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) V.val).obj)).obj T)
    (hψ : ∀ t : T.obj, ψ.hom.hom t = t)
    (N : (Grassmannian.perfectFunctor p Γ(E, V.val) d).obj T)
    (N' : (Grassmannian.perfectFunctor p Γ(E, U.val) d).obj
      ((perfectRestrictScalars (X.left.presheaf.map (homOfLE h).op).hom).obj T))
    (hN : (Module.Grassmannian.toSchemeHom N ≫ grassmannianChartMap E d h :
        Spec (.of T.obj) ⟶ _) = Module.Grassmannian.toSchemeHom N') :
    ((perfectPointsFunctor p R).obj (grassmannianOver X E d)).map ψ
        ((grassmannianFiberMap X E d U).app _ N') = (grassmannianFiberMap X E d V).app T N := by
  have hψ' : Spec.map (CommRingCat.ofHom (ψ.hom.hom.toRingHom : T.obj →+* T.obj)) = 𝟙 _ :=
    (congrArg (fun g : T.obj →+* T.obj ↦ Spec.map (CommRingCat.ofHom g))
      (RingHom.ext hψ : _ = RingHom.id T.obj)).trans (Spec.map_id _)
  -- Both points are the morphism `Spec T ⟶ G(d, Γ(E, V)) ⟶ G(d, E)` defined by `N`.
  refine Over.OverMorphism.ext <| (perfectPointsFunctor_obj_map_apply_left ψ _).trans <|
    (congrArg₂ (· ≫ ·) hψ' (grassmannianFiberMap_app_left X E d U _ N')).trans <|
      (Category.id_comp _).trans <| Eq.trans ?_ (grassmannianFiberMap_app_left X E d V T N).symm
  refine (congrArg (· ≫ grassmannianι E d U) hN.symm).trans ?_
  rw [Category.assoc, grassmannianChartMap_grassmannianι]

/-- **Recognizing a relative Grassmannian.** Let `F` be a Zariski sheaf on perfect `R`-algebras with
a map `π` to the functor of points of a perfect scheme `X`, and let `E` be a quasi-coherent module
on `X`. Suppose that maps `j U` identify the fibre of `π` over every affine open `U` with the
functor of rank `d` quotients of `Γ(E, U)`. Suppose also that they are compatible with restriction
to `V ≤ U`: if the kernel of a quotient `N'` of `T ⊗ Γ(E, U)` is the preimage of the kernel of a
quotient `N` of `T ⊗ Γ(E, V)`, then `N'` and `N` define the same point of `F(T)`. The identity `ψ`
of `T` is written out because the `R`-algebra structures of `T` through `Γ(X, U)` and through
`Γ(X, V)` agree only propositionally. Then `F` is isomorphic over `X` to the functor of points of
the relative Grassmannian `G(d, E)`, and the isomorphism takes `j U` to `grassmannianFiberMap`: the
point `j U` of `F` defined by a quotient of `T ⊗ Γ(E, U)` corresponds to the point of `G(d, E)`
defined by this quotient. -/
theorem exists_iso_perfectPointsFunctor_grassmannianOver {F : PerfectFpAlgCat.{u} p R ⥤ Type u}
    (hF : Presieve.IsSheaf (perfectZariskiTopology p R) (unopUnop _ ⋙ F))
    (π : F ⟶ (perfectPointsFunctor p R).obj X)
    (j : ∀ U : X.left.affineOpens, Grassmannian.perfectFunctor p Γ(E, U.val) d ⟶
      perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) U.val).obj) ⋙ F)
    (hj : ∀ U : X.left.affineOpens, IsFiber (S := X.perfectSectionsAlg (p := p) U.val) π
      (U.property.fromSpecOver (R := R)) (j U))
    (hjj : ∀ {U V : X.left.affineOpens} (h : V.val ≤ U.val)
      (T : PerfectFpAlgCat.{u} p (X.perfectSectionsAlg (p := p) V.val).obj)
      (ψ : (perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) U.val).obj)).obj
          ((perfectRestrictScalars (X.left.presheaf.map (homOfLE h).op).hom).obj T) ⟶
        (perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) V.val).obj)).obj T)
      (_ : ∀ t : T.obj, ψ.hom.hom t = t)
      (N : (Grassmannian.perfectFunctor p Γ(E, V.val) d).obj T)
      (N' : (Grassmannian.perfectFunctor p Γ(E, U.val) d).obj
        ((perfectRestrictScalars (X.left.presheaf.map (homOfLE h).op).hom).obj T))
      (_ : ∀ z, z ∈ N'.toSubmodule ↔
        LinearMap.restrictScalarsTensorMap (σ := (X.left.presheaf.map (homOfLE h).op).hom)
          (E.val.restrictₛₗ (homOfLE h).op) T.obj z ∈ N.toSubmodule),
      F.map ψ ((j U).app _ N') = (j V).app T N) :
    ∃ e : F ≅ (perfectPointsFunctor p R).obj (grassmannianOver X E d),
      e.hom ≫ (perfectPointsFunctor p R).map (grassmannianOverToBase X E d) = π ∧
        ∀ U, j U ≫ Functor.whiskerLeft _ e.hom = grassmannianFiberMap X E d U := by
  refine exists_iso_of_isFiber (S := fun U : X.left.affineOpens ↦ X.perfectSectionsAlg U.val)
    (j := j) (j' := grassmannianFiberMap X E d) hF (isSheaf_perfectPointsFunctor_obj p _)
    (isSheaf_perfectPointsFunctor_obj p _).isSeparated hj (isFiber_grassmannianFiberMap X E d)
    (fun U ↦ U.property.isOpenChart_fromSpecOver) (fun K hK y ↦ ?_) (fun K hK U V θ θ' h ↦ ?_)
    ?_
  · let := hK.toField
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top (Over.Hom.left y (IsLocalRing.closedPoint K.obj)))
    exact ⟨⟨U, hU⟩, hU.exists_map_fromSpecOver_eq_iff_closedPoint_mem.2 hxU⟩
  · let := hK.toField
    have hxU := U.property.exists_map_fromSpecOver_eq_iff_closedPoint_mem.1 ⟨θ, rfl⟩
    have hxV := V.property.exists_map_fromSpecOver_eq_iff_closedPoint_mem.1 ⟨θ', h.symm⟩
    obtain ⟨W, hW, hxW, hWUV⟩ :=
      exists_isAffineOpen_mem_and_subset (U := U.val ⊓ V.val) ⟨hxU, hxV⟩
    exact ⟨⟨W, hW⟩, hWUV.trans inf_le_left, hWUV.trans inf_le_right,
      hW.exists_map_fromSpecOver_eq_iff_closedPoint_mem.2 hxW⟩
  · intro U V h T N
    let ρ : Γ(X.left, U.val) →+* Γ(X.left, V.val) := (X.left.presheaf.map (homOfLE h).op).hom
    obtain ⟨N', hN', hNN'⟩ := exists_toSchemeHom_comp_grassmannianChartMap_eq h T.obj N
    -- The two `R`-algebra structures of `T`, through `U` and through `V`, agree.
    have hρ : algebraMap R Γ(X.left, V.val) = ρ.comp (algebraMap R Γ(X.left, U.val)) := by
      rw [← (X.hom.resₐ h).comp_algebraMap]
      exact congr($(X.hom.resₐ_toRingHom h).comp _)
    let ψ : (perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) U.val).obj)).obj
          ((perfectRestrictScalars ρ).obj T) ⟶
        (perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) V.val).obj)).obj T :=
      ObjectProperty.homMk <| (RingHom.commAlgCatRestrictScalarsComp _ _ _
        hρ).inv.app T.obj
    have hψ (t : T.obj) : ψ.hom.hom t = t :=
      RingHom.commAlgCatRestrictScalarsComp_inv_app_hom_apply _ _ _ _ T.obj t
    exact ⟨_, ψ, N', hjj h T ψ hψ N N' hN', map_grassmannianFiberMap_app E h T ψ hψ N N' hNN'⟩

section BaseChange

variable (p : ℕ) {R : Type u} [CommRing R] {T X : Over (Spec (CommRingCat.of R))} (f : T ⟶ X)
  (E : X.left.Modules) [E.IsQuasicoherent] (d : ℕ)

/-- **Points of a relative Grassmannian under a bijection on points.** Let `f : T ⟶ X` be a morphism
of schemes over `R` which is bijective on points over perfect `R`-algebras, such as the projection
from the perfection of `X`, and let `i : f^* E ⟶ E'` be an isomorphism of quasi-coherent modules on
`T`. Then the morphism `G(d, E') ⟶ G(d, E)` over `f` is bijective on points over perfect
`R`-algebras. -/
theorem isIso_perfectPointsFunctor_map_grassmannianPullbackHom
    [IsIso ((perfectPointsFunctor p R).map f)] {E' : T.left.Modules} [E'.IsQuasicoherent]
    (i : (pullback f.left).obj E ⟶ E') [IsIso i] :
    IsIso ((perfectPointsFunctor p R).map (Over.homMk (i.grassmannianPullbackHom d) (by simp) :
      grassmannianOver T E' d ⟶ grassmannianOver X E d)) := by
  have h : IsPullback (grassmannianOverToBase T E' d)
      (Over.homMk (i.grassmannianPullbackHom d) (by simp) :
        grassmannianOver T E' d ⟶ grassmannianOver X E d) f (grassmannianOverToBase X E d) :=
    .of_map (Over.forget _) (Over.OverMorphism.ext (by simp))
      (Hom.isPullback_grassmannianPullbackHom i d)
  exact (h.map (perfectPointsFunctor p R)).isIso_snd_of_isIso

variable {E} in
/-- For a morphism `f : T ⟶ X` which is bijective on points over perfect `R`-algebras and an
isomorphism `i : f^* E ≅ E'`, the functors of points of `G(d, E')` and of `G(d, E)` on perfect
`R`-algebras are isomorphic, through the morphism `G(d, E') ⟶ G(d, E)` over `f`. -/
noncomputable def perfectPointsFunctorGrassmannianOverIso [IsIso ((perfectPointsFunctor p R).map f)]
    {E' : T.left.Modules} [E'.IsQuasicoherent] (i : (pullback f.left).obj E ≅ E') :
    (perfectPointsFunctor p R).obj (grassmannianOver T E' d) ≅
      (perfectPointsFunctor p R).obj (grassmannianOver X E d) :=
  @asIso _ _ _ _ _ (isIso_perfectPointsFunctor_map_grassmannianPullbackHom p f E d i.hom)

section Iso

variable [IsIso ((perfectPointsFunctor p R).map f)] {E' : T.left.Modules} [E'.IsQuasicoherent]
  (i : (pullback f.left).obj E ≅ E')

/-- `perfectPointsFunctorGrassmannianOverIso` is composition with the morphism
`AlgebraicGeometry.Scheme.Modules.Hom.grassmannianPullbackHom`. -/
@[simp]
theorem perfectPointsFunctorGrassmannianOverIso_hom :
    (perfectPointsFunctorGrassmannianOverIso p f d i).hom =
      (perfectPointsFunctor p R).map (Over.homMk (i.hom.grassmannianPullbackHom d) (by simp) :
        grassmannianOver T E' d ⟶ grassmannianOver X E d) :=
  (rfl)

/-- The isomorphism `perfectPointsFunctorGrassmannianOverIso` lies over `f`. -/
@[reassoc]
theorem perfectPointsFunctorGrassmannianOverIso_hom_comp_toBase :
    (perfectPointsFunctorGrassmannianOverIso p f d i).hom ≫
        (perfectPointsFunctor p R).map (grassmannianOverToBase X E d) =
      (perfectPointsFunctor p R).map (grassmannianOverToBase T E' d) ≫
        (perfectPointsFunctor p R).map f := by
  rw [perfectPointsFunctorGrassmannianOverIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (Over.OverMorphism.ext (by simp))

/-- The inverse of `perfectPointsFunctorGrassmannianOverIso` lies over `f` as well. -/
@[reassoc]
theorem perfectPointsFunctorGrassmannianOverIso_inv_comp_toBase :
    (perfectPointsFunctorGrassmannianOverIso p f d i).inv ≫
        (perfectPointsFunctor p R).map (grassmannianOverToBase T E' d) ≫
          (perfectPointsFunctor p R).map f =
      (perfectPointsFunctor p R).map (grassmannianOverToBase X E d) := by
  rw [Iso.inv_comp_eq, perfectPointsFunctorGrassmannianOverIso_hom_comp_toBase]

end Iso

end BaseChange

end AlgebraicGeometry.Scheme.Modules
