/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Full
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Truncation

/-!
# Classical local systems in the derived category of DG local systems

Let `(X, x)` be a path-connected pointed space and `R` a commutative ring. A classical local
system `L` on `X` is a DG local system over the chains `C_*(Ω_x X; R)` on the Moore loops: its
fibre at the basepoint, concentrated in degree zero (`TauCeti.classicalDGLocalSystemFunctor`).
After inverting quasi-isomorphisms, the classical local systems are exactly the DG local systems
whose homology is concentrated in degree zero:

* the functor from classical local systems to the derived category of DG local systems is fully
  faithful (`TauCeti.classicalDGLocalSystemDerivedFunctorFullyFaithful`);
* its essential image consists of the objects whose local systems of homology `H^p` vanish for
  every `p ≠ 0` (`TauCeti.mem_essImage_classicalDGLocalSystemDerivedFunctor_iff`);
* so it is an equivalence onto that full subcategory
  (`TauCeti.classicalDGLocalSystemDerivedEquivalence`), whose inverse is the local system of
  homology in degree zero, `𝓕 ↦ H^0(𝓕)`
  (`TauCeti.classicalDGLocalSystemDerivedEquivalenceInverseIso`).

A DG local system with homology in degree zero need not be concentrated in degree zero: the DG
local system `C_*(F')` of a covering map is in general nonzero in positive degrees. This is why
the statement lives in the derived category. Composed with
`TauCeti.LocalCoefficientSystem.ofRepresentationFunctor`, the classical local systems are the
representations of `π₁(X, x)` over `R`; on the circle, where `π₁ = ℤ`, these are the modules over
the Laurent polynomials `R[t, t⁻¹]`. Through the grading bridge `C^{-q} = C_q`, homological degree
`q` is cohomological degree `-q`.

The homology of a DG local system in degree `p`, with the action of the fundamental group, is a
classical local system `H^p(𝓕)`, functorially
(`TauCeti.DGRightModuleCat.cohomologyLocalSystemFunctor`). Quasi-isomorphisms induce isomorphisms
of it (`TauCeti.DGRightModuleCat.isIso_cohomologyLocalSystemMap`), so it descends to the derived
category (`TauCeti.DGRightModuleCat.derivedCohomologyLocalSystemFunctor`). The comparison
`𝓕 ← τ^{≤ 0} 𝓕 → H^0(𝓕)` of `TauCeti.DGRightModuleCat.derivedIsoClassicalDGLocalSystem` is
natural in `𝓕`: the canonical truncation is a functor preserving quasi-isomorphisms
(`TauCeti.DGRightModuleCat.truncLEFunctor`, `TauCeti.DGRightModuleCat.isQuasiIso_truncLEMap`), and
the comparison is a natural transformation
(`TauCeti.DGRightModuleCat.truncLEZeroToClassicalNatTrans`). Both legs of the zigzag therefore
descend to natural transformations of functors on the derived category. On the DG local system of
a classical local system `L` the first leg is invertible, and the zigzag is the image of a natural
isomorphism `L ≅ H^0(L)`. Naturality with respect to every morphism of the derived category then
says that a morphism between classical local systems in the derived category is the image of its
map on `H^0`, which is full faithfulness.

## Main definitions

* `TauCeti.DGRightModuleCat.cohomologyLocalSystemFunctor`: `𝓕 ↦ H^p(𝓕)`, as a functor to
  classical local systems.
* `TauCeti.DGRightModuleCat.derivedCohomologyLocalSystemFunctor`: the same on the derived category.
* `TauCeti.DGRightModuleCat.truncLEZeroToClassicalNatTrans`: the comparison `τ^{≤ 0} 𝓕 ⟶ H^0(𝓕)`,
  natural in `𝓕`.
* `TauCeti.HasHomologyInDegreeZero`: the objects of the derived category with homology in degree
  zero.
* `TauCeti.classicalDGLocalSystemDerivedFunctorFullyFaithful`: classical local systems are fully
  faithful in the derived category.
* `TauCeti.classicalDGLocalSystemDerivedEquivalence`: classical local systems are equivalent to
  the DG local systems with homology in degree zero, in the derived category.
* `TauCeti.classicalDGLocalSystemDerivedEquivalenceInverseIso`: the inverse of this equivalence
  is `H^0`.

## Main results

* `TauCeti.DGRightModuleCat.isIso_cohomologyLocalSystemMap`: a quasi-isomorphism induces
  isomorphisms of the local systems of homology.
* `TauCeti.mem_essImage_classicalDGLocalSystemDerivedFunctor_iff`: the essential image of
  classical local systems in the derived category.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
* B. Keller, *Deriving DG categories*, Annales scientifiques de l'École Normale Supérieure 27
  (1994), Sections 2–3.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §1.2 (truncations).
-/

public section

noncomputable section

open CategoryTheory DirectSum

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {x : X} [PathConnectedSpace X]

namespace DGRightModuleCat

/-! ### The local systems of homology, as functors -/

section Functor

variable {M N P : DGLocalSystem.{w} X x R}

/-- The map induced on `H^p` by a morphism of DG local systems. -/
def cohomologyGradingMap (f : M ⟶ N) (p : ℤ) :
    M.isDGRightModule.cohomologyGrading p →ₗ[R] N.isDGRightModule.cohomologyGrading p where
  toFun v := ⟨DGRightModuleHom.cohomologyMap f v,
    DGRightModuleHom.cohomologyMap_mem_cohomologyGrading f v.property⟩
  map_add' v w := Subtype.ext (map_add _ (v : M.isDGRightModule.Cohomology) w)
  map_smul' r v := Subtype.ext (DGRightModuleHom.cohomologyMap_smul f r v)

omit [PathConnectedSpace X] in
@[simp]
theorem coe_cohomologyGradingMap_apply (f : M ⟶ N) (p : ℤ)
    (v : M.isDGRightModule.cohomologyGrading p) :
    (cohomologyGradingMap f p v : N.isDGRightModule.Cohomology) =
      DGRightModuleHom.cohomologyMap f v :=
  (rfl)

/-- The map induced on `H^p` by a morphism of DG local systems, as an intertwining map of the
representations of the fundamental group. -/
def cohomologyGradingIntertwiningMap (f : M ⟶ N) (p : ℤ) :
    (M.isDGRightModule.cohomologyGradingRepresentation p).IntertwiningMap
      (N.isDGRightModule.cohomologyGradingRepresentation p) where
  toLinearMap := cohomologyGradingMap f p
  isIntertwining' g := LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_cohomologyGradingMap_apply,
      IsDGRightModule.coe_cohomologyGradingRepresentation_apply,
      IsDGRightModule.coe_cohomologyGradingRepresentation_apply, coe_cohomologyGradingMap_apply]
    exact DGRightModuleHom.cohomologyMap_cohomologyRepresentation f g v

omit [PathConnectedSpace X] in
@[simp]
theorem cohomologyGradingIntertwiningMap_apply (f : M ⟶ N) (p : ℤ)
    (v : M.isDGRightModule.cohomologyGrading p) :
    cohomologyGradingIntertwiningMap f p v = cohomologyGradingMap f p v :=
  (rfl)

omit [PathConnectedSpace X] in
theorem cohomologyGradingIntertwiningMap_id (p : ℤ) :
    cohomologyGradingIntertwiningMap (𝟙 M) p = .id _ :=
  Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [Representation.IntertwiningMap.coe_toLinearMap, cohomologyGradingIntertwiningMap_apply,
      coe_cohomologyGradingMap_apply, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.id_apply]
    exact LinearMap.congr_fun (DGRightModuleHom.cohomologyMap_id (hM := M.isDGRightModule))
      (v : M.isDGRightModule.Cohomology)

omit [PathConnectedSpace X] in
theorem cohomologyGradingIntertwiningMap_comp (f : M ⟶ N) (g : N ⟶ P) (p : ℤ) :
    cohomologyGradingIntertwiningMap (f ≫ g) p =
      (cohomologyGradingIntertwiningMap g p).comp (cohomologyGradingIntertwiningMap f p) :=
  Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [Representation.IntertwiningMap.coe_toLinearMap, cohomologyGradingIntertwiningMap_apply,
      coe_cohomologyGradingMap_apply, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.comp_apply, cohomologyGradingIntertwiningMap_apply,
      cohomologyGradingIntertwiningMap_apply, coe_cohomologyGradingMap_apply,
      coe_cohomologyGradingMap_apply]
    exact LinearMap.congr_fun (DGRightModuleHom.cohomologyMap_comp g f)
      (v : M.isDGRightModule.Cohomology)

/-- **The morphism of local systems of homology** `H^p(f) : H^p(𝓕) ⟶ H^p(𝓖)` induced by a
morphism `f` of DG local systems: on every fibre it is the map induced by `f` on `H^p`. -/
def cohomologyLocalSystemMap (f : M ⟶ N) (p : ℤ) :
    M.cohomologyLocalSystem p ⟶ N.cohomologyLocalSystem p :=
  LocalCoefficientSystem.ofRepresentationMap x (cohomologyGradingIntertwiningMap f p)

/-- On every fibre, `H^p(f)` is the map induced by `f` on `H^p`. -/
@[simp]
theorem cohomologyLocalSystemMap_app_apply (f : M ⟶ N) (p : ℤ) (y : FundamentalGroupoid X)
    (v : M.isDGRightModule.cohomologyGrading p) :
    ((cohomologyLocalSystemMap f p).app y).hom v = cohomologyGradingMap f p v :=
  LocalCoefficientSystem.ofRepresentationMap_app_apply x _ y v

theorem cohomologyLocalSystemMap_id (p : ℤ) :
    cohomologyLocalSystemMap (𝟙 M) p = 𝟙 (M.cohomologyLocalSystem p) := by
  rw [cohomologyLocalSystemMap, cohomologyGradingIntertwiningMap_id]
  exact LocalCoefficientSystem.ofRepresentationMap_id x

theorem cohomologyLocalSystemMap_comp (f : M ⟶ N) (g : N ⟶ P) (p : ℤ) :
    cohomologyLocalSystemMap (f ≫ g) p =
      cohomologyLocalSystemMap f p ≫ cohomologyLocalSystemMap g p := by
  rw [cohomologyLocalSystemMap, cohomologyGradingIntertwiningMap_comp]
  exact LocalCoefficientSystem.ofRepresentationMap_comp x _ _

variable (R x) in
/-- **The local system of homology in degree `p`, as a functor** from DG local systems on a
path-connected space to classical local systems: `𝓕 ↦ H^p(𝓕)`. -/
-- Exposed so that its values are `cohomologyLocalSystem` by definition downstream.
@[expose] def cohomologyLocalSystemFunctor (p : ℤ) :
    DGLocalSystem.{w} X x R ⥤ LocalCoefficientSystem.{u, u, w} R X where
  obj M := M.cohomologyLocalSystem p
  map f := cohomologyLocalSystemMap f p
  map_id _ := cohomologyLocalSystemMap_id p
  map_comp f g := cohomologyLocalSystemMap_comp f g p

@[simp]
theorem cohomologyLocalSystemFunctor_obj (p : ℤ) :
    (cohomologyLocalSystemFunctor R x p).obj M = M.cohomologyLocalSystem p :=
  (rfl)

@[simp]
theorem cohomologyLocalSystemFunctor_map (f : M ⟶ N) (p : ℤ) :
    (cohomologyLocalSystemFunctor R x p).map f = cohomologyLocalSystemMap f p :=
  (rfl)

/-- **A quasi-isomorphism induces an isomorphism of the local systems of homology** in every
degree. -/
theorem isIso_cohomologyLocalSystemMap {f : M ⟶ N} (hf : IsQuasiIso f) (p : ℤ) :
    IsIso (cohomologyLocalSystemMap f p) := by
  have hb : Function.Bijective (cohomologyGradingMap f p) := by
    refine ⟨fun v w hvw ↦ Subtype.ext (((DGRightModuleHom.isQuasiIso_iff f).1 hf).1 ?_),
      fun w ↦ ?_⟩
    · rw [← coe_cohomologyGradingMap_apply, ← coe_cohomologyGradingMap_apply, hvw]
    · obtain ⟨v, hv, hfv⟩ :=
        DGRightModuleHom.IsQuasiIso.exists_mem_cohomologyGrading_cohomologyMap_eq hf w.property
      exact ⟨⟨v, hv⟩, Subtype.ext hfv⟩
  have (y : FundamentalGroupoid X) : IsIso ((cohomologyLocalSystemMap f p).app y) := by
    have e : ⇑(ConcreteCategory.hom ((cohomologyLocalSystemMap f p).app y)) =
        ⇑(cohomologyGradingMap f p) :=
      funext fun v ↦ cohomologyLocalSystemMap_app_apply f p y v
    rw [ConcreteCategory.isIso_iff_bijective, e]
    exact hb
  exact NatIso.isIso_of_isIso_app _

/-- The local system `H^p(𝓕)` is zero exactly when `H^p(𝓕) = 0`. -/
theorem isZero_cohomologyLocalSystem_iff (p : ℤ) :
    Limits.IsZero (M.cohomologyLocalSystem p) ↔ M.isDGRightModule.cohomologyGrading p = ⊥ := by
  rw [Functor.isZero_iff]
  simp_rw [cohomologyLocalSystem_obj, ModuleCat.isZero_of_iff_subsingleton,
    Submodule.subsingleton_iff_eq_bot]
  exact ⟨fun h ↦ h (FundamentalGroupoid.mk x), fun h _ ↦ h⟩

end Functor

/-! ### The truncation comparison is natural -/

section Naturality

variable {M N : DGLocalSystem.{w} X x R}

/-- **The comparison `τ^{≤ 0} 𝓕 ⟶ H^0(𝓕)` is natural in `𝓕`**, stated on elements: the class
of the degree-zero component of `f y` is the image under `f` of the class of that of `y`. -/
theorem truncLEZeroToClassical_truncLEMap_apply (f : M ⟶ N)
    (y : M.truncLE (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0) :
    N.truncLEZeroToClassical (truncLEMap _ f 0 y) =
      classicalDGLocalSystemMap (x := x) (cohomologyLocalSystemMap f 0)
        (M.truncLEZeroToClassical y) := by
  refine Eq.trans ?_ ((classicalDGLocalSystemMap_apply _ _).trans
    (cohomologyLocalSystemMap_app_apply f 0 _ _)).symm
  -- The values live in `H^0` of the classical DG local systems, whose carriers are `H^0(𝓕)` only
  -- by unfolding, so the comparison is assembled from the value lemmas by `Eq.trans`.
  refine Subtype.ext <| (coe_truncLEZeroToClassical_apply N _).trans <| Eq.trans ?_
    ((coe_cohomologyGradingMap_apply f 0 _).trans
      (congrArg (DGRightModuleHom.cohomologyMap f) (coe_truncLEZeroToClassical_apply M y))).symm
  rw [DGRightModuleHom.cohomologyMap_mk]
  congr 1
  refine Subtype.ext ?_
  rw [DGRightModuleHom.cyclesMap_apply_coe]
  exact (congrArg (fun z ↦ (decompose N.grading z 0 : N)) (coe_truncLEEquiv_truncLEMap f 0 y)).trans
    (DirectSum.map_decompose_restrict N.grading M.grading f
      (fun _ _ hz ↦ GradedFunLike.map_mem f hz) 0 _).symm

variable (R x) in
/-- **The comparison `τ^{≤ 0} 𝓕 ⟶ H^0(𝓕)`, as a natural transformation** from the canonical
truncation to the DG local system of the local system of homology in degree zero. -/
def truncLEZeroToClassicalNatTrans :
    truncLEFunctor (loopChain_isDGAlgebra X x R) (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0 ⟶
      cohomologyLocalSystemFunctor.{u, w} R x 0 ⋙ classicalDGLocalSystemFunctor R x where
  app M := M.truncLEZeroToClassical
  naturality _ _ f := hom_ext fun y ↦
    ((comp_apply _ _ y).trans (truncLEZeroToClassical_truncLEMap_apply f y)).trans
      (comp_apply (N := classicalDGLocalSystem x _) (P := classicalDGLocalSystem x _) _
        (classicalDGLocalSystemMap (cohomologyLocalSystemMap f 0)) y).symm

@[simp]
theorem truncLEZeroToClassicalNatTrans_app (M : DGLocalSystem.{w} X x R) :
    (truncLEZeroToClassicalNatTrans R x).app M = M.truncLEZeroToClassical :=
  (rfl)

end Naturality

/-! ### The local systems of homology on the derived category -/

section Derived

variable (R x) in
/-- **The local system of homology in degree `p` on the derived category** of DG local systems:
`𝓕 ↦ H^p(𝓕)` inverts quasi-isomorphisms (`isIso_cohomologyLocalSystemMap`), so it descends along
the localization. -/
def derivedCohomologyLocalSystemFunctor (p : ℤ) :
    DerivedCategory.{u, u, w} (loopChain_isDGAlgebra X x R) ⥤
      LocalCoefficientSystem.{u, u, w} R X :=
  Localization.lift (cohomologyLocalSystemFunctor R x p)
    (fun _ _ f hf ↦ isIso_cohomologyLocalSystemMap ((quasiIsos_iff f).1 hf) p)
    (DerivedCategory.Q (loopChain_isDGAlgebra X x R))

variable (R x) in
/-- On a DG local system, the derived local system of homology is its local system of homology,
naturally. -/
def derivedCohomologyLocalSystemFunctorFactors (p : ℤ) :
    DerivedCategory.Q (loopChain_isDGAlgebra X x R) ⋙ derivedCohomologyLocalSystemFunctor R x p ≅
      cohomologyLocalSystemFunctor.{u, w} R x p :=
  Localization.fac _ _ _

instance (p : ℤ) :
    Localization.Lifting (DerivedCategory.Q (loopChain_isDGAlgebra X x R)) (quasiIsos _)
      (cohomologyLocalSystemFunctor.{u, w} R x p) (derivedCohomologyLocalSystemFunctor R x p) :=
  ⟨derivedCohomologyLocalSystemFunctorFactors R x p⟩

/-- The lifting isomorphism of the derived local system of homology is
`derivedCohomologyLocalSystemFunctorFactors`. -/
@[simp]
theorem liftingIso_derivedCohomologyLocalSystemFunctor (p : ℤ) :
    Localization.Lifting.iso (DerivedCategory.Q (loopChain_isDGAlgebra X x R)) (quasiIsos _)
        (cohomologyLocalSystemFunctor.{u, w} R x p) (derivedCohomologyLocalSystemFunctor R x p) =
      derivedCohomologyLocalSystemFunctorFactors R x p :=
  (rfl)

/-- A DG local system has vanishing `H^p` exactly when its derived local system of homology in
degree `p` vanishes. -/
theorem isZero_derivedCohomologyLocalSystemFunctor_obj_Q_obj_iff (M : DGLocalSystem.{w} X x R)
    (p : ℤ) :
    Limits.IsZero ((derivedCohomologyLocalSystemFunctor R x p).obj
        ((DerivedCategory.Q (loopChain_isDGAlgebra X x R)).obj M)) ↔
      M.isDGRightModule.cohomologyGrading p = ⊥ := by
  rw [← isZero_cohomologyLocalSystem_iff]
  exact ⟨fun h ↦ h.of_iso ((derivedCohomologyLocalSystemFunctorFactors R x p).app M).symm,
    fun h ↦ h.of_iso ((derivedCohomologyLocalSystemFunctorFactors R x p).app M)⟩

end Derived

end DGRightModuleCat

/-! ### Classical local systems in the derived category -/

section Classical

open DGRightModuleCat Localization

variable (R x) in
/-- **The functor from classical local systems to the derived category of DG local systems**: a
local system goes to its fibre at the basepoint, concentrated in degree zero. -/
abbrev classicalDGLocalSystemDerivedFunctor :
    LocalCoefficientSystem.{u, u, w} R X ⥤
      DerivedCategory.{u, u, w} (loopChain_isDGAlgebra X x R) :=
  classicalDGLocalSystemFunctor R x ⋙ DGRightModuleCat.DerivedCategory.Q _

omit [PathConnectedSpace X] in
/-- The DG local system of a classical local system has homology only in degree zero. -/
theorem cohomologyGrading_classicalDGLocalSystem_eq_bot (L : LocalCoefficientSystem.{u, u, w} R X)
    {p : ℤ} (hp : p ≠ 0) :
    (classicalDGLocalSystem x L).isDGRightModule.cohomologyGrading p = ⊥ :=
  (classicalDGLocalSystem x L).isDGRightModule.cohomologyGrading_eq_bot_of_grading_eq_bot
    (trivialGrading_eq_bot R _ hp)

omit [PathConnectedSpace X] in
/-- A bijective morphism between the DG local systems of classical local systems is an
isomorphism. -/
private theorem isIso_of_bijective {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (g : classicalDGLocalSystem x L ⟶ classicalDGLocalSystem x L') (hg : Function.Bijective g) :
    IsIso g := by
  let e := LinearEquiv.ofBijective g.toLinearMap hg
  let i : classicalDGLocalSystem x L ≅ classicalDGLocalSystem x L' :=
    isoMk e (fun _ _ ↦ (mem_trivialGrading_iff R (L.obj (FundamentalGroupoid.mk x))).trans
        ((or_congr_right e.map_eq_zero_iff.symm).trans
          (mem_trivialGrading_iff R (L'.obj (FundamentalGroupoid.mk x))).symm))
      (fun v ↦ by
        rw [classicalDGLocalSystem_differential, classicalDGLocalSystem_differential,
          LinearMap.zero_apply, LinearMap.zero_apply, map_zero])
  have hi : i.hom = g := hom_ext fun v ↦ (isoMk_hom_apply _ _ _ v).trans
    (LinearEquiv.ofBijective_apply _ v)
  exact hi ▸ inferInstance

variable (R x) in
/-- The truncation `τ^{≤ 0}` on DG local systems. -/
private abbrev trunc : DGLocalSystem.{w} X x R ⥤ DGLocalSystem.{w} X x R :=
  truncLEFunctor (loopChain_isDGAlgebra X x R) (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0

variable (R x) in
/-- The inclusion `τ^{≤ 0} ⟶ 𝟭` on DG local systems. -/
private abbrev ιTrunc : trunc.{u, w} R x ⟶ 𝟭 _ :=
  ιTruncLENatTrans (loopChain_isDGAlgebra X x R) (fun _ ↦ cubicalChainGrading_eq_bot _ _) 0

omit [PathConnectedSpace X] in
/-- The truncation `τ^{≤ 0}` of the DG local system of a classical local system is all of it. -/
private theorem isIso_ιTrunc_app (L : LocalCoefficientSystem.{u, u, w} R X) :
    IsIso ((ιTrunc R x).app ((classicalDGLocalSystemFunctor R x).obj L)) :=
  isIso_ιTruncLE_of_differential_eq_zero (classicalDGLocalSystem_differential L)
    fun _ hp ↦ trivialGrading_eq_bot R _ hp.ne'

/-- The comparison `L ⟶ H^0(L)` of a classical local system with the local system of homology of
its DG local system, the preimage of the zigzag `L ≅ τ^{≤ 0} L ⟶ H^0(L)`. -/
private def unitMap (L : LocalCoefficientSystem.{u, u, w} R X) :
    L ⟶ (cohomologyLocalSystemFunctor R x 0).obj ((classicalDGLocalSystemFunctor R x).obj L) :=
  haveI := isIso_ιTrunc_app (x := x) L
  (classicalDGLocalSystemFunctor R x).preimage
    (inv ((ιTrunc R x).app ((classicalDGLocalSystemFunctor R x).obj L)) ≫
      (truncLEZeroToClassicalNatTrans R x).app ((classicalDGLocalSystemFunctor R x).obj L))

private theorem map_unitMap (L : LocalCoefficientSystem.{u, u, w} R X) :
    haveI := isIso_ιTrunc_app (x := x) L
    (classicalDGLocalSystemFunctor R x).map (unitMap L) =
      inv ((ιTrunc R x).app ((classicalDGLocalSystemFunctor R x).obj L)) ≫
        (truncLEZeroToClassicalNatTrans R x).app ((classicalDGLocalSystemFunctor R x).obj L) :=
  Functor.map_preimage _ _

private theorem isIso_unitMap (L : LocalCoefficientSystem.{u, u, w} R X) :
    IsIso (unitMap (x := x) L) := by
  have := isIso_ιTrunc_app (x := x) L
  have hq : IsQuasiIso ((classicalDGLocalSystemFunctor R x).map (unitMap (x := x) L)) := by
    rw [map_unitMap]
    exact IsQuasiIso.comp (isQuasiIso_of_isIso _) (isQuasiIso_truncLEZeroToClassical _
      fun p hp ↦ cohomologyGrading_classicalDGLocalSystem_eq_bot L hp.ne)
  have : IsIso ((classicalDGLocalSystemFunctor R x).map (unitMap (x := x) L)) :=
    isIso_of_bijective _ (IsQuasiIso.bijective_of_differential_eq_zero hq
      (classicalDGLocalSystem_differential (x := x) L)
      (classicalDGLocalSystem_differential (x := x) ((cohomologyLocalSystemFunctor R x 0).obj
        ((classicalDGLocalSystemFunctor R x).obj L))))
  exact isIso_of_reflects_iso _ (classicalDGLocalSystemFunctor R x)

/-- The comparison `L ⟶ H^0(L)` is natural in `L`. -/
private theorem unitMap_naturality {L L' : LocalCoefficientSystem.{u, u, w} R X} (f : L ⟶ L') :
    f ≫ unitMap L' = unitMap L ≫
      (classicalDGLocalSystemFunctor R x ⋙ cohomologyLocalSystemFunctor R x 0).map f := by
  have := isIso_ιTrunc_app (x := x) L
  have := isIso_ιTrunc_app (x := x) L'
  have hι := (ιTrunc R x).naturality ((classicalDGLocalSystemFunctor R x).map f)
  rw [Functor.id_map] at hι
  refine (classicalDGLocalSystemFunctor R x).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, map_unitMap, map_unitMap, Category.assoc,
    IsIso.eq_inv_comp, ← Category.assoc, ← hι, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (truncLEZeroToClassicalNatTrans R x).naturality ((classicalDGLocalSystemFunctor R x).map f)

variable (R x) in
/-- The truncation `τ^{≤ 0}` on the derived category. -/
private def truncDerived :
    DerivedCategory.{u, u, w} (loopChain_isDGAlgebra X x R) ⥤
      DerivedCategory.{u, u, w} (loopChain_isDGAlgebra X x R) :=
  lift (trunc R x ⋙ DGRightModuleCat.DerivedCategory.Q _)
    (fun _ _ f hf ↦ (DGRightModuleCat.DerivedCategory.isIso_Q_map_iff_isQuasiIso _ _).2
      (isQuasiIso_truncLEMap ((quasiIsos_iff f).1 hf) 0))
    (DGRightModuleCat.DerivedCategory.Q _)

private instance : Lifting (DGRightModuleCat.DerivedCategory.Q (loopChain_isDGAlgebra X x R))
    (quasiIsos _) (trunc.{u, w} R x ⋙ DGRightModuleCat.DerivedCategory.Q _) (truncDerived R x) :=
  ⟨Localization.fac _ _ _⟩

variable (R x) in
/-- The inclusion `τ^{≤ 0} ⟶ 𝟭` on the derived category. -/
private def ιTruncDerived : truncDerived.{u, w} R x ⟶ 𝟭 _ :=
  liftNatTrans (DGRightModuleCat.DerivedCategory.Q _) (quasiIsos _) _
    (DGRightModuleCat.DerivedCategory.Q _) _ (𝟭 _)
    (Functor.whiskerRight (ιTrunc R x) (DGRightModuleCat.DerivedCategory.Q _) ≫
      (Functor.leftUnitor _).hom)

variable (R x) in
/-- The comparison `τ^{≤ 0} ⟶ H^0` on the derived category. -/
private def βDerived : truncDerived.{u, w} R x ⟶
    derivedCohomologyLocalSystemFunctor R x 0 ⋙ classicalDGLocalSystemDerivedFunctor R x :=
  liftNatTrans (DGRightModuleCat.DerivedCategory.Q _) (quasiIsos _) _
    (cohomologyLocalSystemFunctor R x 0 ⋙ classicalDGLocalSystemDerivedFunctor R x) _ _
    (Functor.whiskerRight (truncLEZeroToClassicalNatTrans R x)
      (DGRightModuleCat.DerivedCategory.Q _) ≫ (Functor.associator _ _ _).hom)

omit [PathConnectedSpace X] in
private theorem ιTruncDerived_app (M : DGLocalSystem.{w} X x R) :
    (ιTruncDerived R x).app ((DGRightModuleCat.DerivedCategory.Q _).obj M) =
      (Lifting.iso (DGRightModuleCat.DerivedCategory.Q _) (quasiIsos _)
        (trunc R x ⋙ DGRightModuleCat.DerivedCategory.Q _) (truncDerived R x)).hom.app M ≫
        (DGRightModuleCat.DerivedCategory.Q _).map ((ιTrunc R x).app M) := by
  simp [ιTruncDerived]

private theorem βDerived_app (M : DGLocalSystem.{w} X x R) :
    (βDerived R x).app ((DGRightModuleCat.DerivedCategory.Q _).obj M) =
      (Lifting.iso (DGRightModuleCat.DerivedCategory.Q _) (quasiIsos _)
        (trunc R x ⋙ DGRightModuleCat.DerivedCategory.Q _) (truncDerived R x)).hom.app M ≫
        (DGRightModuleCat.DerivedCategory.Q _).map ((truncLEZeroToClassicalNatTrans R x).app M) ≫
          (classicalDGLocalSystemDerivedFunctor R x).map
            ((derivedCohomologyLocalSystemFunctorFactors R x 0).inv.app M) := by
  simp [βDerived]

omit [PathConnectedSpace X] in
private theorem isIso_ιTruncDerived_app (L : LocalCoefficientSystem.{u, u, w} R X) :
    IsIso ((ιTruncDerived R x).app ((classicalDGLocalSystemDerivedFunctor R x).obj L)) := by
  have := isIso_ιTrunc_app (x := x) L
  rw [Functor.comp_obj, ιTruncDerived_app]
  infer_instance

/-- The comparison of a classical local system with its local system of homology in degree zero,
read on the derived category: `L ⟶ H^0(L)` followed by the lifting isomorphism. -/
private def unitDerived (L : LocalCoefficientSystem.{u, u, w} R X) :
    L ⟶ (derivedCohomologyLocalSystemFunctor R x 0).obj
      ((classicalDGLocalSystemDerivedFunctor R x).obj L) :=
  unitMap L ≫ (derivedCohomologyLocalSystemFunctorFactors R x 0).inv.app _

private theorem isIso_unitDerived (L : LocalCoefficientSystem.{u, u, w} R X) :
    IsIso (unitDerived (x := x) L) := by
  have := isIso_unitMap (x := x) L
  rw [unitDerived]
  infer_instance

/-- The comparison `L ⟶ H^0(L)`, read on the derived category, is natural in `L`. -/
private theorem unitDerived_naturality {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (f : L ⟶ L') :
    unitDerived L ≫ (derivedCohomologyLocalSystemFunctor R x 0).map
        ((classicalDGLocalSystemDerivedFunctor R x).map f) = f ≫ unitDerived L' := by
  have h := (derivedCohomologyLocalSystemFunctorFactors R x 0).inv.naturality
    ((classicalDGLocalSystemFunctor R x).map f)
  rw [Functor.comp_map] at h
  rw [unitDerived, unitDerived, Category.assoc, Functor.comp_map, ← h, ← Category.assoc,
    ← Functor.comp_map (classicalDGLocalSystemFunctor R x) (cohomologyLocalSystemFunctor R x 0),
    ← unitMap_naturality, Category.assoc]

/-- On a classical local system, the zigzag `𝓕 ← τ^{≤ 0} 𝓕 → H^0(𝓕)` of the derived category is
the image of `unitDerived`. -/
private theorem inv_ιTruncDerived_app_comp (L : LocalCoefficientSystem.{u, u, w} R X) :
    haveI := isIso_ιTruncDerived_app (x := x) L
    inv ((ιTruncDerived R x).app ((classicalDGLocalSystemDerivedFunctor R x).obj L)) ≫
        (βDerived R x).app ((classicalDGLocalSystemDerivedFunctor R x).obj L) =
      (classicalDGLocalSystemDerivedFunctor R x).map (unitDerived L) := by
  have := isIso_ιTrunc_app (x := x) L
  rw [IsIso.inv_comp_eq,
    show (ιTruncDerived R x).app ((classicalDGLocalSystemDerivedFunctor R x).obj L) = _ from
      ιTruncDerived_app ((classicalDGLocalSystemFunctor R x).obj L),
    show (βDerived R x).app ((classicalDGLocalSystemDerivedFunctor R x).obj L) = _ from
      βDerived_app ((classicalDGLocalSystemFunctor R x).obj L), unitDerived,
    Functor.map_comp,
    Functor.comp_map (classicalDGLocalSystemFunctor R x) (DGRightModuleCat.DerivedCategory.Q _)
      (unitMap L), map_unitMap, Category.assoc, ← Functor.map_comp_assoc,
    IsIso.hom_inv_id_assoc]

/-- The zigzag `𝓕 ← τ^{≤ 0} 𝓕 → H^0(𝓕)` is natural on the derived category: for every morphism
`φ` between classical local systems in the derived category, `φ` commutes with the comparisons
`unitDerived` and the map `H^0(φ)`. -/
private theorem map_unitDerived_naturality {L L' : LocalCoefficientSystem.{u, u, w} R X}
    (φ : (classicalDGLocalSystemDerivedFunctor R x).obj L ⟶
      (classicalDGLocalSystemDerivedFunctor R x).obj L') :
    φ ≫ (classicalDGLocalSystemDerivedFunctor R x).map (unitDerived L') =
      (classicalDGLocalSystemDerivedFunctor R x).map (unitDerived L) ≫
        (classicalDGLocalSystemDerivedFunctor R x).map
          ((derivedCohomologyLocalSystemFunctor R x 0).map φ) := by
  have := isIso_ιTruncDerived_app (x := x) L
  have := isIso_ιTruncDerived_app (x := x) L'
  have hι := (ιTruncDerived R x).naturality φ
  have hβ := (βDerived R x).naturality φ
  rw [Functor.id_map] at hι
  rw [Functor.comp_map] at hβ
  rw [← inv_ιTruncDerived_app_comp, ← inv_ιTruncDerived_app_comp, Category.assoc, ← hβ,
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← hι, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

variable (R x) in
/-- **Classical local systems are fully faithful in the derived category of DG local systems**:
on a path-connected space, the functor sending a local system to its fibre at the basepoint,
concentrated in degree zero, is fully faithful into the derived category of DG local systems over
`C_*(Ω_x X; R)`. On morphisms, its inverse is the local system of homology in degree zero. -/
def classicalDGLocalSystemDerivedFunctorFullyFaithful :
    (classicalDGLocalSystemDerivedFunctor.{u, w} R x).FullyFaithful where
  preimage {L L'} φ :=
    haveI := isIso_unitDerived (x := x) L'
    unitDerived L ≫ (derivedCohomologyLocalSystemFunctor R x 0).map φ ≫ inv (unitDerived L')
  map_preimage {L L'} φ := by
    have := isIso_unitDerived (x := x) L'
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, ← Category.assoc,
      ← map_unitDerived_naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  preimage_map {L L'} f := by
    have := isIso_unitDerived (x := x) L'
    rw [← Category.assoc, IsIso.comp_inv_eq, unitDerived_naturality]

variable (R x) in
/-- **The DG local systems with homology in degree zero**, as objects of the derived category:
their local systems of homology `H^p` vanish for every `p ≠ 0`. -/
def HasHomologyInDegreeZero :
    ObjectProperty (DerivedCategory.{u, u, w} (loopChain_isDGAlgebra X x R)) :=
  fun K ↦ ∀ p ≠ 0, Limits.IsZero ((derivedCohomologyLocalSystemFunctor R x p).obj K)

/-- A DG local system has homology in degree zero in the derived category exactly when
`H^p(𝓕) = 0` for every `p ≠ 0`. -/
theorem hasHomologyInDegreeZero_Q_obj_iff (M : DGLocalSystem.{w} X x R) :
    HasHomologyInDegreeZero R x ((DGRightModuleCat.DerivedCategory.Q _).obj M) ↔
      ∀ p ≠ 0, M.isDGRightModule.cohomologyGrading p = ⊥ :=
  forall₂_congr fun p _ ↦ isZero_derivedCohomologyLocalSystemFunctor_obj_Q_obj_iff M p

/-- **The essential image of classical local systems in the derived category** is the DG local
systems with homology in degree zero. -/
theorem mem_essImage_classicalDGLocalSystemDerivedFunctor_iff
    (K : DerivedCategory.{u, u, w} (loopChain_isDGAlgebra X x R)) :
    (classicalDGLocalSystemDerivedFunctor R x).essImage K ↔ HasHomologyInDegreeZero R x K := by
  have := essSurj (DGRightModuleCat.DerivedCategory.Q (loopChain_isDGAlgebra X x R)) (quasiIsos _)
  obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DGRightModuleCat.DerivedCategory.Q (loopChain_isDGAlgebra X x R)) K
  have hK : HasHomologyInDegreeZero R x K ↔
      HasHomologyInDegreeZero R x ((DGRightModuleCat.DerivedCategory.Q _).obj M) :=
    forall₂_congr fun p _ ↦
      ⟨fun h ↦ h.of_iso ((derivedCohomologyLocalSystemFunctor R x p).mapIso e),
        fun h ↦ h.of_iso ((derivedCohomologyLocalSystemFunctor R x p).mapIso e).symm⟩
  rw [hK, hasHomologyInDegreeZero_Q_obj_iff]
  refine ⟨fun ⟨L, ⟨i⟩⟩ p hp ↦ ?_, fun hM ↦
    ⟨_, ⟨(M.derivedIsoClassicalDGLocalSystem hM).symm ≪≫ e⟩⟩⟩
  -- `H^p` is invariant under the isomorphism `L ≅ M` of the derived category.
  rw [← isZero_derivedCohomologyLocalSystemFunctor_obj_Q_obj_iff]
  refine Limits.IsZero.of_iso ?_
    ((derivedCohomologyLocalSystemFunctor R x p).mapIso (i ≪≫ e.symm)).symm
  exact (isZero_derivedCohomologyLocalSystemFunctor_obj_Q_obj_iff _ p).2
    (cohomologyGrading_classicalDGLocalSystem_eq_bot L hp)

/-- The DG local system of a classical local system has homology in degree zero. -/
theorem hasHomologyInDegreeZero_classicalDGLocalSystemDerivedFunctor_obj
    (L : LocalCoefficientSystem.{u, u, w} R X) :
    HasHomologyInDegreeZero R x ((classicalDGLocalSystemDerivedFunctor R x).obj L) :=
  (mem_essImage_classicalDGLocalSystemDerivedFunctor_iff _).1 (Functor.obj_mem_essImage _ L)

variable (R x) in
/-- **Classical local systems are the DG local systems with homology in degree zero, in the
derived category**: on a path-connected space, the functor sending a local system to its fibre at
the basepoint, concentrated in degree zero, is an equivalence from classical local systems onto the
full subcategory of the derived category of DG local systems over `C_*(Ω_x X; R)` whose homology is
concentrated in degree zero. -/
def classicalDGLocalSystemDerivedEquivalence :
    LocalCoefficientSystem.{u, u, w} R X ≌ (HasHomologyInDegreeZero.{u, w} R x).FullSubcategory :=
  haveI := (classicalDGLocalSystemDerivedFunctorFullyFaithful.{u, w} R x).full
  haveI := (classicalDGLocalSystemDerivedFunctorFullyFaithful.{u, w} R x).faithful
  haveI : ((HasHomologyInDegreeZero R x).lift (classicalDGLocalSystemDerivedFunctor.{u, w} R x)
      hasHomologyInDegreeZero_classicalDGLocalSystemDerivedFunctor_obj).EssSurj :=
    ⟨fun K ↦
      let h := (mem_essImage_classicalDGLocalSystemDerivedFunctor_iff K.obj).2 K.property
      ⟨h.witness, ⟨(ObjectProperty.fullyFaithfulι _).preimageIso h.getIso⟩⟩⟩
  haveI : ((HasHomologyInDegreeZero R x).lift (classicalDGLocalSystemDerivedFunctor.{u, w} R x)
      hasHomologyInDegreeZero_classicalDGLocalSystemDerivedFunctor_obj).IsEquivalence := { }
  ((HasHomologyInDegreeZero R x).lift (classicalDGLocalSystemDerivedFunctor.{u, w} R x)
    hasHomologyInDegreeZero_classicalDGLocalSystemDerivedFunctor_obj).asEquivalence

/-- The functor of the equivalence is the functor to the derived category, with values in the full
subcategory of the DG local systems with homology in degree zero. -/
@[simp]
theorem classicalDGLocalSystemDerivedEquivalence_functor :
    (classicalDGLocalSystemDerivedEquivalence R x).functor =
      (HasHomologyInDegreeZero R x).lift (classicalDGLocalSystemDerivedFunctor.{u, w} R x)
        hasHomologyInDegreeZero_classicalDGLocalSystemDerivedFunctor_obj :=
  (rfl)

/-- **The inverse of the equivalence is the local system of homology in degree zero**: a DG local
system with homology in degree zero corresponds to the classical local system `H^0(𝓕)`. -/
def classicalDGLocalSystemDerivedEquivalenceInverseIso :
    (classicalDGLocalSystemDerivedEquivalence R x).inverse ≅
      (HasHomologyInDegreeZero.{u, w} R x).ι ⋙ derivedCohomologyLocalSystemFunctor R x 0 :=
  let e := classicalDGLocalSystemDerivedEquivalence.{u, w} R x
  -- On classical local systems, `H^0` after the equivalence is the identity, through the
  -- comparisons `L ⟶ H^0(L)`.
  let η : e.functor ⋙ (HasHomologyInDegreeZero R x).ι ⋙
      derivedCohomologyLocalSystemFunctor R x 0 ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun L ↦ haveI := isIso_unitDerived (x := x) L; (asIso (unitDerived L)).symm)
      fun {L L'} f ↦ by
        have := isIso_unitDerived (x := x) L
        have := isIso_unitDerived (x := x) L'
        rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv]
        -- The two sides are typed through different but equal composites of functors, so the
        -- equation is assembled in term mode, where they are compared up to unfolding.
        exact (IsIso.comp_inv_eq (unitDerived (x := x) L')).2
          (((IsIso.eq_inv_comp (unitDerived (x := x) L)).2 (unitDerived_naturality f)).trans
            (Category.assoc _ _ _).symm)
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft e.inverse η.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _

end Classical

end TauCeti
