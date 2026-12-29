/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Perfect
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.RingTheory.Grassmannian.Perfect
public import TauCeti.RingTheory.Grassmannian.RestrictScalars
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.FiberComparison

/-!
# Relative Grassmannians as functors on perfect algebras

Let `X` be a perfect scheme over `R` and `E` a quasi-coherent module on `X`. The relative
Grassmannian `G(d, E)` over `X` has a functor of points on perfect `R`-algebras, and its fibre over
the inclusion of an affine open `U` of `X` is the functor of rank `d` quotients of the module
`Γ(E, U)`. Conversely, let `F → X` be a map from a Zariski sheaf on perfect `R`-algebras, whose
fibre over every affine open `U` is the functor of rank `d` quotients of `Γ(E, U)`, compatibly with
restriction. Then `F` is the functor of points of `G(d, E)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianOver X E d`: the relative Grassmannian as a scheme
  over `R`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianFiberMap X E d U`: the map from the Grassmannian
  functor of `Γ(E, U)` to the functor of points of `G(d, E)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isFiber_grassmannianFiberMap`: the fibre of `G(d, E)` over `U`
  is the Grassmannian functor of `Γ(E, U)`.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_perfectPointsFunctor_grassmannianOver`: a sheaf over
  `X` whose fibres are these Grassmannian functors is the functor of points of `G(d, E)`.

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

omit [Fact p.Prime] [Scheme.IsPerfect X.left p] in
/-- The relative Grassmannian `G(d, E)` of a quasi-coherent module `E` on `X`, as a scheme over `R`.
-/
noncomputable abbrev grassmannianOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (grassmannianToBase E d ≫ X.hom)

/-- The projection of the relative Grassmannian `G(d, E)` to `X`, as a morphism over `R`. -/
noncomputable abbrev grassmannianOverToBase : grassmannianOver X E d ⟶ X :=
  Over.homMk (grassmannianToBase E d)

private theorem toSchemeHom_grassmannianι_toBase (U : X.left.affineOpens) {T : Type u} [CommRing T]
    [Algebra Γ(X.left, U.val) T] (N : G(d, T ⊗[Γ(X.left, U.val)] Γ(E, U.val); T)) :
    (Module.Grassmannian.toSchemeHom N ≫ grassmannianι E d U) ≫ grassmannianToBase E d =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, U.val) T)) ≫ U.property.fromSpec := by
  rw [Category.assoc, grassmannianι_toBase, Module.Grassmannian.toSchemeHom_toSpec_assoc]

/-- For an affine open `U` of `X`, the map from the functor of rank `d` quotients of `Γ(E, U)` to
the points of the relative Grassmannian `G(d, E)`. -/
noncomputable def grassmannianFiberMap (U : X.left.affineOpens) :
    Grassmannian.perfectFunctor p Γ(E, U.val) d ⟶
      perfectRestrictScalars (algebraMap R (X.perfectSectionsAlg (p := p) U.val).obj) ⋙
        (perfectPointsFunctor p R).obj (grassmannianOver X E d) where
  app T := ↾fun (N : G(d, T.obj ⊗[Γ(X.left, U.val)] Γ(E, U.val); T.obj)) ↦
    Over.homMk (Module.Grassmannian.toSchemeHom N ≫ grassmannianι E d U :
        Spec (.of T.obj) ⟶ grassmannian E d) <| by
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ X.hom) (toSchemeHom_grassmannianι_toBase X E d U N))).trans ?_
      exact (congrArg (· ≫ X.hom)
        (X.map_perfectStructureMap_fromSpecOver_left U.property T)).symm.trans (Over.w _)
  naturality T T' χ := by
    apply ConcreteCategory.hom_ext
    intro (N : G(d, T.obj ⊗[Γ(X.left, U.val)] Γ(E, U.val); T.obj))
    refine Over.OverMorphism.ext ?_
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
      exact Over.OverMorphism.ext <| (congrArg (· ≫ grassmannianToBase E d)
        (grassmannianFiberMap_app_left X E d U T N)).trans <|
          (toSchemeHom_grassmannianι_toBase X E d U N).trans
            (X.map_perfectStructureMap_fromSpecOver_left U.property T).symm
    · intro h
      let f : Spec (.of T.obj) ⟶ grassmannian E d := Over.Hom.left y
      have hf : Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, U.val) T.obj)) ≫
          U.property.fromSpec = f ≫ grassmannianToBase E d :=
        (X.map_perfectStructureMap_fromSpecOver_left U.property T).symm.trans
          (congrArg (fun z ↦ Over.Hom.left z) h).symm
      have H := isPullback_grassmannianι_fromSpec E d U
      obtain ⟨N, hN⟩ := Module.Grassmannian.exists_toSchemeHom_eq (H.lift _ _ hf) (H.lift_fst _ _ _)
      exact ⟨N, Over.OverMorphism.ext <| (grassmannianFiberMap_app_left X E d U T N).trans <|
        (congrArg (· ≫ _) hN).trans (H.lift_snd _ _ _)⟩

variable {X d}

/-- Let `V ≤ U` be affine opens. A quotient `N` of `T ⊗ Γ(E, V)` gives a quotient `N'` of
`T ⊗ Γ(E, U)`, whose kernel is the preimage of the kernel of `N`, and the chart `G(d, Γ(E, V)) ⟶
G(d, Γ(E, U))` of the relative Grassmannian sends `N` to `N'`. -/
private theorem exists_toSchemeHom_comp_grassmannianChartMap_eq {X : Scheme.{u}} {E : X.Modules}
    [E.IsQuasicoherent] {d : ℕ} {U V : X.affineOpens} (h : V.val ≤ U.val)
    (T : CommAlgCat.{u} Γ(X, V.val)) (N : G(d, T ⊗[Γ(X, V.val)] Γ(E, V.val); T)) :
    letI := ((CommAlgCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).obj T).algebra
    ∃ N' : G(d, T ⊗[Γ(X, U.val)] Γ(E, U.val); T),
      (∀ z, z ∈ N'.toSubmodule ↔
        LinearMap.restrictScalarsTensorMap (σ := (X.presheaf.map (homOfLE h).op).hom)
          (E.val.restrictₛₗ (homOfLE h).op) T z ∈ N.toSubmodule) ∧
      Module.Grassmannian.toSchemeHom N ≫ grassmannianChartMap E d h =
        Module.Grassmannian.toSchemeHom N' := by
  let := Scheme.restrictionAlgebra h
  let := E.restrictionModule h
  have := E.isScalarTower_restriction h
  let := ((CommAlgCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).obj T).algebra
  have : IsScalarTower Γ(X, U.val) Γ(X, V.val) T := .of_algebraMap_eq' rfl
  have hf := E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h fun _ ↦ rfl
  have hs : (E.sectionsRestrictionLinearMap h fun _ ↦ rfl).toSemilinearMapOfCompHom
      (fun a m ↦ (algebraMap_smul Γ(X, V.val) a m).symm) =
        E.val.restrictₛₗ (homOfLE h).op :=
    LinearMap.ext fun s ↦ (congrFun (LinearMap.coe_toSemilinearMapOfCompHom _ _) s).trans <|
      (sectionsRestrictionLinearMap_apply ..).trans <|
        (E.val.presheaf_map_apply_coe (homOfLE h).op s).trans
          (E.val.restrictₛₗ_apply (homOfLE h).op s).symm
  refine ⟨(hf.grassmannianFunctorIso d).inv.app T N,
    fun _ ↦ hs ▸ hf.mem_grassmannianFunctorIso_inv_iff, ?_⟩
  rw [grassmannianChartMap_eq]
  exact (IsBaseChange.toSchemeHom_comp_grassmannianSchemeHom hf N).trans
    (congrArg _ (hf.grassmannianFunctorIso_inv_app_apply N).symm)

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
  refine Over.OverMorphism.ext <| (congrArg₂ (· ≫ ·) hψ' (grassmannianFiberMap_app_left X E d U
    _ N')).trans <| (Category.id_comp _).trans <| Eq.trans ?_
      (grassmannianFiberMap_app_left X E d V T N).symm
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
the relative Grassmannian `G(d, E)`. -/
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
      e.hom ≫ (perfectPointsFunctor p R).map (grassmannianOverToBase X E d) = π := by
  refine (exists_iso_of_isFiber (S := fun U : X.left.affineOpens ↦ X.perfectSectionsAlg U.val)
    (j := j) (j' := grassmannianFiberMap X E d) hF (isSheaf_perfectPointsFunctor_obj p _)
    (isSheaf_perfectPointsFunctor_obj p _).isSeparated hj (isFiber_grassmannianFiberMap X E d)
    (fun U ↦ U.property.isOpenChart_fromSpecOver) (fun K hK y ↦ ?_) (fun K hK U V θ θ' h ↦ ?_)
    ?_).imp fun _ h ↦ h.1
  · refine Over.exists_map_fromSpecOver_eq (fun U : X.left.affineOpens ↦ U.property) hK y
      fun x _ ↦ ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    exact ⟨⟨U, hU⟩, hxU⟩
  · have hxU := U.property.exists_map_fromSpecOver_eq_iff.1 ⟨θ, rfl⟩
    have hxV := V.property.exists_map_fromSpecOver_eq_iff.1 ⟨θ', h.symm⟩
    obtain ⟨⟨W, hW⟩, χ, hχ⟩ := Over.exists_map_fromSpecOver_eq
      (fun W : {W : X.left.affineOpens // W.val ≤ U.val ⊓ V.val} ↦ W.val.property) hK _
        fun x hx ↦ by
          obtain ⟨W, hW, hxW, hWUV⟩ :=
            exists_isAffineOpen_mem_and_subset (U := U.val ⊓ V.val) ⟨hxU hx, hxV hx⟩
          exact ⟨⟨⟨W, hW⟩, hWUV⟩, hxW⟩
    exact ⟨W, hW.trans inf_le_left, hW.trans inf_le_right, χ, hχ⟩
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

end AlgebraicGeometry.Scheme.Modules
