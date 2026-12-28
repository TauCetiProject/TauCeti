/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.Topology.Homotopy.MappingPath.LocalSystem
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Comparing homology of strict and homotopy fibres

There are two descriptions of the local coefficients in the homological Serre spectral
sequence. The system `TauCeti.TopCat.serreFiberLocalSystem` uses strict fibres and inverts
the homology maps of the fibre inclusions into the pullback over a path. Applying singular
homology to the mapping-path fibres instead uses concatenation of paths.

For a Serre fibration the inclusion by constant paths identifies these two local systems.
This compares the monodromy on the whole fundamental groupoid, with no lifting function on
the original fibration. The bridge is the endpoint fibration of the mapping-path replacement,
whose explicit lifting function realises concatenation.

See A. Hatcher, *Algebraic Topology*, §§3.H and 4.2, for local coefficients and the comparison
of fibres with homotopy fibres.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology

universe u w

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p)
  {R : Type w} [Ring R] (M : ModuleCat.{u} R) (n : ℕ)

/-- Serre transport on singular homology agrees, via the constant-path inclusions, with
the action of path concatenation on the homology of mapping-path fibres. -/
@[reassoc]
theorem fiberHomologyTransport_comp_map_ofFiber {x y : B} (γ : Path x y) :
    fiberHomologyTransport hp M n γ ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (TopCat.ofHom (MappingPathFiber.ofFiber p.hom y)) =
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (TopCat.ofHom (MappingPathFiber.ofFiber p.hom x)) ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (TopCat.ofHom (MappingPathFiber.transport p.hom γ)) := by
  let q := TopCat.ofHom (MappingPathSpace.endpoint p.hom)
  have hq : serreFibrations q :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} p.hom).mem_serreFibrations
  let sq : CommSq (TopCat.ofHom (MappingPathSpace.incl p.hom)) p q (𝟙 B) :=
    ⟨TopCat.ext fun e ↦ ContinuousMap.congr_fun (MappingPathSpace.endpoint_comp_incl p.hom) e⟩
  let e (b : B) : TopCat.of (MappingPathFiber p.hom b) ≅ q.fiber b :=
    TopCat.isoOfHomeo (MappingPathFiber.endpointHomeomorph p.hom b)
  have he (b : B) :
      TopCat.ofHom (MappingPathFiber.ofFiber p.hom b) ≫ (e b).hom = sq.fiberMap b := by
    ext z : 1
    exact Subtype.ext ((MappingPathFiber.endpointHomeomorph_ofFiber_val p.hom b z).trans
      (sq.fiberMap_apply_coe b z).symm)
  have ht : TopCat.ofHom (MappingPathFiber.transport p.hom γ) ≫ (e y).hom =
      (e x).hom ≫ fiberTransport (p := q) (MappingPathSpace.endpointLiftingFunction p.hom) γ := by
    apply TopCat.hom_ext
    rw [TopCat.hom_comp, TopCat.hom_comp, fiberTransport_hom]
    refine ContinuousMap.ext fun z ↦ ?_
    exact Subtype.ext (MappingPathFiber.endpointHomeomorph_transport p.hom γ z)
  let F := (singularHomologyFunctor (ModuleCat.{u} R) n).obj M
  -- Use naturality for the square into the endpoint fibration, identifying its fibres
  -- with the mapping-path fibres by e.
  rw [← cancel_mono (F.map (e y).hom)]
  have h := fiberHomologyTransport_naturality hp M n sq hq γ
  have hγ : γ.map (𝟙 B : B ⟶ B).hom.continuous = γ := Path.map_id γ
  rw [hγ] at h
  simp only [F, Category.assoc, ← Functor.map_comp, he, ht]
  rw [← Category.assoc, F.map_comp _ (fiberTransport (p := q)
    (MappingPathSpace.endpointLiftingFunction p.hom) γ), he,
    ← fiberHomologyTransport_eq_singularHomologyMap_fiberTransport hq M n
      (MappingPathSpace.endpointLiftingFunction p.hom) γ]
  exact h

/-- The local system of singular homology of the homotopy fibres of any map, with coefficients
in a module `M`. -/
abbrev homotopyFiberHomologyLocalSystem (p : E ⟶ B) :
    LocalCoefficientSystem.{w, u, u} R B :=
  p.hom.homotopyFiberLocalSystem ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M)
    (fun _ _ _ _ h ↦ ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic M n h)

/-- The constant-path inclusion identifies the strict-fibre local system of a Serre fibration
with the singular homology local system of its homotopy fibres. -/
def serreFiberLocalSystemIsoHomotopyFiber :
    serreFiberLocalSystem hp M n ≅ homotopyFiberHomologyLocalSystem M n p :=
  NatIso.ofComponents (fun b ↦
    letI := (isWeakHomotopyEquivalence_ofFiber hp b.as).isIso_singularHomologyMap M n
    serreFiberLocalSystemObjIso hp M n b ≪≫
      asIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
        (TopCat.ofHom (MappingPathFiber.ofFiber p.hom b.as))) ≪≫
      (p.hom.homotopyFiberLocalSystemObjIso _ _ b).symm)
    fun {x y} q ↦ by
      induction q using Path.Homotopic.Quotient.ind with | mk γ =>
      simp only [homotopyFiberHomologyLocalSystem, serreFiberLocalSystem_map_mk,
        ContinuousMap.homotopyFiberLocalSystem_map_mk, Iso.trans_hom, Iso.symm_hom, asIso_hom,
        Category.assoc, Iso.inv_hom_id_assoc, fiberHomologyTransport_comp_map_ofFiber_assoc]

/-- The component of the comparison is induced by inclusion by constant paths. -/
@[simp]
theorem serreFiberLocalSystemIsoHomotopyFiber_hom_app (b : FundamentalGroupoid B) :
    (serreFiberLocalSystemIsoHomotopyFiber hp M n).hom.app b =
      (serreFiberLocalSystemObjIso hp M n b).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj M).map
          (TopCat.ofHom (MappingPathFiber.ofFiber p.hom b.as)) ≫
        (p.hom.homotopyFiberLocalSystemObjIso ((singularHomologyFunctor _ n).obj M)
          (fun _ _ _ _ h ↦ ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic M n h)
          b).inv :=
  (rfl)

/-- The comparison of local systems is natural in the coefficient module. -/
@[reassoc]
theorem serreFiberLocalSystemMapCoeff_comp_serreFiberLocalSystemIsoHomotopyFiber_hom
    {N : ModuleCat.{u} R} (φ : M ⟶ N) :
    serreFiberLocalSystemMapCoeff hp M n φ ≫
        (serreFiberLocalSystemIsoHomotopyFiber hp N n).hom =
      (serreFiberLocalSystemIsoHomotopyFiber hp M n).hom ≫
        p.hom.homotopyFiberLocalSystemMapCoeff _ _ _ ((singularHomologyFunctor _ n).map φ) := by
  ext b : 2
  simp

end TauCeti.TopCat

namespace CategoryTheory.CommSq

open TauCeti TauCeti.TopCat

/-- For a map of Serre fibrations the induced maps on singular homology of strict and
homotopy fibres agree as morphisms into the pullback local system. -/
@[reassoc]
theorem serreFiberLocalSystemMap_comp_serreFiberLocalSystemIsoHomotopyFiber_hom
    {E B E' B' : TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ B} {p' : E' ⟶ B'} {g : B ⟶ B'}
    (sq : CommSq f p p' g) (hp : serreFibrations p) (hp' : serreFibrations p')
    {R : Type w} [Ring R] (M : ModuleCat.{u} R) (n : ℕ) :
    sq.serreFiberLocalSystemMap hp hp' M n ≫
        (LocalCoefficientSystem.pullback g.hom).map
          (serreFiberLocalSystemIsoHomotopyFiber hp' M n).hom =
      (serreFiberLocalSystemIsoHomotopyFiber hp M n).hom ≫
        ((ContinuousMap.Homotopy.refl (p'.hom.comp f.hom)).cast rfl
          sq.hom_comp_eq).homotopyFiberLocalSystemMap _ _ := by
  ext b : 2
  -- Pullback of local systems is precomposition with the induced functor on groupoids.
  erw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [serreFiberLocalSystemMap_app,
    LocalCoefficientSystem.pullback_map_app, serreFiberLocalSystemIsoHomotopyFiber_hom_app,
    ContinuousMap.Homotopy.homotopyFiberLocalSystemMap_refl_app,
    LocalCoefficientSystem.pullback_obj_obj, FundamentalGroupoid.map,
    homotopyFiberHomologyLocalSystem, Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact TopCat.hom_ext (MappingPathFiber.map_comp_ofFiber f.hom g.hom sq.hom_comp_eq.symm
    rfl (sq.fiberMap_apply_coe b.as)).symm

end CategoryTheory.CommSq
