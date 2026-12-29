/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.KrullDimension

/-!
# The projective spectrum of a symmetric algebra

The coefficient morphism `Proj(Sym M) ⟶ Spec R` is proper when `M` is a finite
`R`-module, even when `M` is not free or projective. Over a Noetherian coefficient ring,
its source is a Noetherian scheme. These are the finiteness properties needed to apply
Chevalley's theorem to projective orbit morphisms.

The convention is that `M` consists of homogeneous linear coordinates. For the space of
lines in a finite locally free representation `V`, use `M = V∨`.

`SymmetricAlgebra.projToSpec` is the structural morphism over `R`, which makes
`Proj(Sym M)` a scheme over `Spec R`. Its properness and
quasi-compactness instances require only `Module.Finite R M`; its Noetherianity instance
also requires `IsNoetherianRing R`. The chart formula describes this morphism on the
standard affine charts. Nonempty finite intersections of the standard opens of linear forms
are affine. The opens of a spanning family cover the projective spectrum; for `M` free of
rank one the standard open of the coordinate is already everything. Its source is Jacobson
whenever `Spec R` is Jacobson. The morphism
`Proj(Sym M) ⟶ Proj(Sym N)` induced by a graded lift `Sym N → Sym M` lies over `Spec R`.

For an arbitrary family of coordinate modules, projection onto a block `M i` induces the
closed immersion `projPiι R M i : Proj(Sym (M i)) ⟶ Proj(Sym (Π i, M i))` over `Spec R`.
The lemma `projPiι_preimage_basicOpen_ι` describes its pullback of a standard open, and
`pairwise_disjoint_range_projPiι` shows that distinct blocks have disjoint images, without
any finiteness assumption on the family. These embeddings are used to embed finite scheme
coproducts of projective schemes in the projective spectrum of a finite coordinate module.

For a nonzero free module `M` over a domain, `Proj(Sym M)` is integral. Over a field `k` it is
the projective space of lines in `M∨`, of Krull dimension at most `dim M - 1`. These are the
ambient facts needed to recognize a dense subset of a projective space by its dimension.
For `M = 0`, the scheme `Proj(Sym M)` is empty.

## References

* Stacks Project, §27.8, the projective spectrum of a graded ring.
* J. S. Milne, *Algebraic Groups* (2017), §§7.d–7.f, projective orbits.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.SymmetricAlgebra

universe u

variable (R : Type u) (M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]

/-- The structural morphism from the projective spectrum of a symmetric algebra to the
spectrum of its coefficient ring. -/
noncomputable def projToSpec : Proj (homogeneousSubmodule R M) ⟶ Spec (.of R) :=
  Proj.toSpecZero (homogeneousSubmodule R M) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (homogeneousSubmodule R M 0)))

/-- The coefficient morphism is `Proj.toSpecZero` followed by the scalar identification. -/
theorem projToSpec_def :
    projToSpec R M = Proj.toSpecZero (homogeneousSubmodule R M) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (homogeneousSubmodule R M 0))) :=
  (rfl)

private theorem isIso_scalarSpecMap :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap R (homogeneousSubmodule R M 0)))) := by
  have h : Function.Bijective (algebraMap R (homogeneousSubmodule R M 0)) := by
    have h_eq : ⇑(homogeneousSubmoduleZeroEquiv R M).symm =
        algebraMap R (homogeneousSubmodule R M 0) := by
      funext r
      apply Subtype.ext
      simpa only [SetLike.GradeZero.coe_algebraMap] using
        coe_homogeneousSubmoduleZeroEquiv_symm_apply R M r
    rw [← h_eq]
    exact (homogeneousSubmoduleZeroEquiv R M).symm.bijective
  have : IsIso (CommRingCat.ofHom (algebraMap R (homogeneousSubmodule R M 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  infer_instance

/-- On a standard affine chart, the coefficient morphism comes from the inclusion of
scalars into the homogeneous localization. -/
@[reassoc (attr := simp)]
theorem awayι_projToSpec {f : SymmetricAlgebra R M} {n : ℕ}
    (hf : f ∈ homogeneousSubmodule R M n) (hn : 0 < n) :
    Proj.awayι (homogeneousSubmodule R M) f hf hn ≫ projToSpec R M =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (homogeneousSubmodule R M)
          (Submonoid.powers f)).comp (algebraMap R (homogeneousSubmodule R M 0)))) := by
  rw [projToSpec_def, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rw [← CommRingCat.ofHom_comp]

/-- The standard opens `D₊(v j)` of a spanning family `v` of linear forms cover the projective
spectrum of the symmetric algebra. -/
theorem iSup_basicOpen_ι_eq_top {κ : Type*} (v : κ → M)
    (hv : Submodule.span R (Set.range v) = ⊤) :
    ⨆ j, Proj.basicOpen (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M (v j)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_ι v hv).le

/-- A nonempty finite intersection of standard opens of linear forms is affine. -/
theorem isAffineOpen_finset_inf_basicOpen_ι {κ : Type*} (v : κ → M)
    (s : Finset κ) (hs : s.Nonempty) :
    IsAffineOpen (s.inf fun i ↦
      Proj.basicOpen (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M (v i))) :=
  IsAffineOpen.finset_inf s hs fun i _ ↦
    Proj.isAffineOpen_basicOpen _ _ (ι_mem_homogeneousSubmodule R M (v i)) Nat.one_pos

/-- If a single element `x` spans `M` (for instance the coordinate of projective space of
dimension zero), the standard open `D₊(x)` is the whole of `Proj (Sym M)`. -/
theorem basicOpen_ι_eq_top {x : M} (hx : Submodule.span R {x} = ⊤) :
    Proj.basicOpen (homogeneousSubmodule R M) (_root_.SymmetricAlgebra.ι R M x) = ⊤ := by
  simpa using iSup_basicOpen_ι_eq_top R M (fun _ : Unit ↦ x) (by simpa using hx)

/-- For `M = 0`, that is with no homogeneous coordinates, `Proj (Sym M)` is empty. -/
instance instIsEmptyProj [Subsingleton M] :
    IsEmpty (Proj (homogeneousSubmodule R M)) := by
  have htop : (⊤ : (Proj (homogeneousSubmodule R M)).Opens) = ⊥ := by
    simpa using (iSup_basicOpen_ι_eq_top R M (fun x : Empty ↦ x.elim) (Subsingleton.elim _ _)).symm
  exact ⟨fun x ↦ TopologicalSpace.Opens.mem_bot.mp (htop ▸ TopologicalSpace.Opens.mem_top x)⟩

/-- The projective spectrum of a finite module is proper over the coefficient ring.
Freeness and projectivity are not required. -/
instance instIsProperProjToSpec [Module.Finite R M] : IsProper (projToSpec R M) := by
  -- Use Mathlib's properness theorem for `Proj.toSpecZero` and the degree-zero equivalence.
  have := isIso_scalarSpecMap R M
  rw [projToSpec_def]
  infer_instance

/-- The projective spectrum of a symmetric algebra is a scheme over its coefficient ring, through
the coefficient morphism `projToSpec`. -/
noncomputable instance instOverProj : (Proj (homogeneousSubmodule R M)).Over (Spec (.of R)) :=
  ⟨projToSpec R M⟩

/-- The structure morphism of the projective spectrum of a symmetric algebra is `projToSpec`. -/
theorem over_eq_projToSpec : Proj (homogeneousSubmodule R M) ↘ Spec (.of R) = projToSpec R M :=
  (rfl)

/-- The projective morphism induced by a graded lift `Sym_R N → Sym_R M` of a linear map from `N`
to the degree-one part of `Sym_R M` commutes with the coefficient morphisms `projToSpec`. -/
@[reassoc (attr := simp)]
theorem map_gradedLift_projToSpec {N : Type u} [AddCommMonoid N] [Module R N]
    (f : N →ₗ[R] homogeneousSubmodule R M 1)
    (hf : HomogeneousIdeal.irrelevant (homogeneousSubmodule R M) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule R N)).map
        (_root_.SymmetricAlgebra.gradedLift R (homogeneousSubmodule R M) f)) :
    Proj.map (_root_.SymmetricAlgebra.gradedLift R (homogeneousSubmodule R M) f) hf ≫
      projToSpec R N = projToSpec R M := by
  rw [projToSpec_def, projToSpec_def, ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
  exact Proj.map_toSpecCoeff _ _ hf
    (_root_.SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R _ f)

/-- The projective morphism induced by a graded lift `Sym_R N → Sym_R M` lies over the
coefficient ring. -/
instance instIsOverMapGradedLift {N : Type u} [AddCommMonoid N] [Module R N]
    (f : N →ₗ[R] homogeneousSubmodule R M 1)
    (hf : HomogeneousIdeal.irrelevant (homogeneousSubmodule R M) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule R N)).map
        (_root_.SymmetricAlgebra.gradedLift R (homogeneousSubmodule R M) f)) :
    (Proj.map (_root_.SymmetricAlgebra.gradedLift R (homogeneousSubmodule R M) f) hf).IsOver
      (Spec (.of R)) :=
  ⟨map_gradedLift_projToSpec R M f hf⟩

/-- The projective spectrum of a finite module is proper over the coefficient ring, as a scheme
over it. -/
instance instIsProperOver [Module.Finite R M] :
    IsProper (Proj (homogeneousSubmodule R M) ↘ Spec (.of R)) :=
  instIsProperProjToSpec R M

/-- The projective spectrum of a finite module is quasi-compact, over any coefficient ring. -/
instance instCompactSpaceProj [Module.Finite R M] :
    CompactSpace (Proj (homogeneousSubmodule R M)) :=
  QuasiCompact.compactSpace_of_compactSpace (projToSpec R M)

/-- Over a Noetherian ring, the projective spectrum of a finite module is Noetherian. -/
instance instIsNoetherianProj [Module.Finite R M] [IsNoetherianRing R] :
    IsNoetherian (Proj (homogeneousSubmodule R M)) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (projToSpec R M)
  toCompactSpace := inferInstance

/-- The projective spectrum of a finite module over a Jacobson spectrum is Jacobson. -/
instance instJacobsonSpaceProj [Module.Finite R M] [JacobsonSpace (Spec (.of R))] :
    JacobsonSpace (Proj (homogeneousSubmodule R M)) :=
  LocallyOfFiniteType.jacobsonSpace (projToSpec R M)

/-- The irrelevant ideal of the symmetric algebra of a nonzero module is nonzero: it contains the
nonzero linear forms. -/
theorem irrelevant_ne_bot [Nontrivial M] :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule R M) ≠ ⊥ := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  intro h
  have hmem : _root_.SymmetricAlgebra.ι R M m ∈ HomogeneousIdeal.irrelevant
      (homogeneousSubmodule R M) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne _ (ι_mem_homogeneousSubmodule R M m) one_ne_zero]
  rw [h, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hmem
  exact hm (SymmetricAlgebra.ι_injective R M (hmem.trans (map_zero _).symm))

/-- The projective spectrum of the symmetric algebra of a nonzero free module over a domain is an
integral scheme. -/
instance instIsIntegralProj [IsDomain R] [Module.Free R M] [Nontrivial M] :
    IsIntegral (Proj (homogeneousSubmodule R M)) :=
  have : IsDomain (_root_.SymmetricAlgebra R M) := NoZeroDivisors.to_isDomain _
  Proj.isIntegral_of_isDomain _ (irrelevant_ne_bot R M)

/-- Over a field, the projective spectrum of the symmetric algebra of a finite-dimensional vector
space `M`, the projective space of lines in the dual of `M`, has Krull dimension at most
`dim M - 1`. -/
theorem topologicalKrullDim_proj_add_one_le_finrank (k : Type u) [Field k] [Module k M]
    [Module.Finite k M] :
    topologicalKrullDim (Proj (homogeneousSubmodule k M)) + 1 ≤ Module.finrank k M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  exact (Proj.topologicalKrullDim_add_one_le_ringKrullDim _).trans_eq
    (ringKrullDim_eq_finrank k M)

end TauCeti.SymmetricAlgebra

namespace AlgebraicGeometry.Proj

open TauCeti.SymmetricAlgebra

variable (R : Type u) [CommRing R] {M N : Type u}
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable (M) in
/-- The coefficient structure map of the projective spectrum of a symmetric algebra is
`TauCeti.SymmetricAlgebra.projToSpec`. -/
theorem toSpecCoeff_homogeneousSubmodule :
    toSpecCoeff (homogeneousSubmodule R M) = projToSpec R M := by
  rw [toSpecCoeff_def, projToSpec_def]

/-- When the graded lift of a linear map satisfies the irrelevant-ideal condition, the induced
morphism of projective spectra commutes with the coefficient structure morphisms
`TauCeti.SymmetricAlgebra.projToSpec`. -/
@[reassoc (attr := simp)]
theorem map_gradedMap_projToSpec (f : M →ₗ[R] N)
    (hf : HomogeneousIdeal.irrelevant (homogeneousSubmodule R N) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)).map
        (SymmetricAlgebra.gradedMap R f)) :
    map (SymmetricAlgebra.gradedMap R f) hf ≫ projToSpec R M = projToSpec R N := by
  rw [projToSpec_def, projToSpec_def, ← toSpecCoeff_def, ← toSpecCoeff_def, map_toSpecCoeff]
  intro r
  apply Subtype.ext
  simp [GradedRingHom.gradedZeroRingHom]

end AlgebraicGeometry.Proj

namespace TauCeti.SymmetricAlgebra

universe v

variable (R : Type (max u v)) [CommRing R] {ι : Type v}
  (M : ι → Type (max u v)) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The embedding of the projective spectrum of one coordinate block in that of the full
product of coordinate modules. -/
noncomputable def projPiι (i : ι) :
    Proj (homogeneousSubmodule R (M i)) ⟶ Proj (homogeneousSubmodule R (∀ i, M i)) :=
  Proj.map (SymmetricAlgebra.gradedMap R (LinearMap.proj i : (∀ i, M i) →ₗ[R] M i))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (SymmetricAlgebra.gradedMap_surjective R (LinearMap.proj i) (Function.surjective_eval i)))

/-- A coordinate-block embedding is the Proj map of the graded coordinate projection,
independently of the proof that the irrelevant ideal maps onto the target irrelevant ideal. -/
theorem projPiι_def (i : ι)
    (h : HomogeneousIdeal.irrelevant (homogeneousSubmodule R (M i)) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule R (∀ i, M i))).map
        (SymmetricAlgebra.gradedMap R (LinearMap.proj i))) :
    projPiι R M i = Proj.map (SymmetricAlgebra.gradedMap R (LinearMap.proj i)) h := (rfl)

/-- Each coordinate-block map is a closed immersion into the Proj of the product module. -/
instance isClosedImmersion_projPiι (i : ι) : IsClosedImmersion (projPiι R M i) := by
  rw [projPiι_def R M i (HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (SymmetricAlgebra.gradedMap_surjective R _ (Function.surjective_eval i)))]
  exact Proj.isClosedImmersion_map _ _
    (SymmetricAlgebra.gradedMap_surjective R (LinearMap.proj i) (Function.surjective_eval i))

/-- Coordinate-block embeddings are morphisms over the coefficient ring. -/
instance instIsOverProjPiι (i : ι) : (projPiι R M i).IsOver (Spec (.of R)) := by
  rw [projPiι_def R M i (HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (SymmetricAlgebra.gradedMap_surjective R _ (Function.surjective_eval i)))]
  simp only [SymmetricAlgebra.gradedMap_def]
  exact instIsOverMapGradedLift R _ _ _

/-- Pulling back a standard open along a coordinate-block embedding evaluates its linear
coordinate in that block. -/
@[simp]
theorem projPiι_preimage_basicOpen_ι (i : ι) (m : ∀ i, M i) :
    projPiι R M i ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R (∀ i, M i))
      (SymmetricAlgebra.ι R (∀ i, M i) m) =
        Proj.basicOpen (homogeneousSubmodule R (M i)) (SymmetricAlgebra.ι R (M i) (m i)) := by
  simp [projPiι]

/-- The coordinate-block images in the projective spectrum of the product are pairwise
disjoint for arbitrary index families and coordinate modules, with no finiteness hypothesis.
This holds over every commutative ring, including nonreduced rings. -/
theorem pairwise_disjoint_range_projPiι :
    Pairwise fun i j ↦ Disjoint (Set.range (projPiι R M i)) (Set.range (projPiι R M j)) := by
  classical
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩
  -- The degree-one standard-open cover supplies a nonvanishing coordinate in this block.
  have hcover := iSup_basicOpen_ι_eq_top R (M i) (id : M i → M i)
    (by simp)
  simp only [id_eq] at hcover
  have hx : x ∈ ⨆ m : M i, Proj.basicOpen (homogeneousSubmodule R (M i))
      (SymmetricAlgebra.ι R (M i) m) := by rw [hcover]; trivial
  obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let v : ∀ i, M i := Pi.single i m
  let U := Proj.basicOpen (homogeneousSubmodule R (∀ i, M i))
    (SymmetricAlgebra.ι R (∀ i, M i) v)
  have hxU : projPiι R M i x ∈ U := by
    have heq := projPiι_preimage_basicOpen_ι R M i v
    apply (Scheme.Hom.mem_preimage _).mp
    rw [heq]
    simpa [v] using hm
  have hyU : y ∈ projPiι R M j ⁻¹ᵁ U :=
    (Scheme.Hom.mem_preimage _).mpr (hxy ▸ hxU)
  have heq := projPiι_preimage_basicOpen_ι R M j v
  have : y ∈ Proj.basicOpen (homogeneousSubmodule R (M j)) (0 : SymmetricAlgebra R (M j)) := by
    simpa [U, v, hij.symm] using (congrArg (fun W ↦ y ∈ W) heq).mp hyU
  simp at this

end TauCeti.SymmetricAlgebra
