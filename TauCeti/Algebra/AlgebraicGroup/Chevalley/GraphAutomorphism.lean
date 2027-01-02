/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.DiagramAutomorphism.Root.Subgroup
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.CharacterMap
import TauCeti.Algebra.Group.End

/-!
# Pinned graph automorphisms of Chevalley points

Every numbered diagram symmetry acts on the points of the simply connected Chevalley group
scheme over every commutative ring. The action preserves the positive and negative simple-root
parameters, retains the Chevalley signs at general roots, and relabels fundamental-weight torus
coordinates by the inverse permutation. It is natural in the value ring, so commutes with field
maps and Frobenius. Consequently, for `σ ^ r = 1` the `r`-th iterate of `γ_σ ∘ G(φ)`, for an
endomorphism `φ` of the value ring, is `G(φ ^ r)` (`iterate_chevalleyGraphAut_comp_map`). In
particular the `r`-th power of the graph–Frobenius map `γ_σ ∘ Frob_{p ^ k}` is `Frob_{p ^ (k * r)}`
(`chevalleyGraphAut_comp_frobenius_pow`). The graph–field maps, and in particular the
graph–Frobenius maps, are natural in the value ring (`map_chevalleyGraphAut_comp_map`,
`map_comp_chevalleyGraphAut_comp_frobenius`), so they carry fixed points to fixed points
(`map_fixedSubgroup_chevalleyGraphAut_comp_map_le`), and along an injective map of value rings onto
the fixed points in its image (`map_fixedSubgroup_chevalleyGraphAut_comp_map_of_injective`).

`chevalleyGraphAut` uses the independently constructed full-weight lattice symmetry
`scToralDiagramAutPoints`. The proved equality
`chevalleyGroup_eq_kostantToralPointsSubgroup` identifies its point interface with the
full-weight Chevalley datum, without changing any underlying matrix. No generation of scheme
points by root subgroups is assumed. This provides the graph factor for Steinberg maps directly
on the same point group as the datum's root and torus maps.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 10, Theorem 29.
* R. W. Carter, *Finite Groups of Lie Type*, §§1.15–1.17.
-/

public section

namespace TauCeti.DynkinType

open _root_.TauCeti.UniversalEnvelopingAlgebra

universe v v'

noncomputable section

variable {t : DynkinType} (ht : t.Valid) {σ τ : Equiv.Perm (Fin t.rank)}

/-- The pinned graph automorphism on the points of the simply connected Chevalley group,
induced by the integral full-weight lattice symmetry. -/
def chevalleyGraphAut (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A] :
    MulAut ((t.scChevalleyDatum ht).points A) :=
  MulAut.congr (MulEquiv.subgroupCongr
    (t.chevalleyGroup_eq_kostantToralPointsSubgroup ht A)).symm
      (t.scToralDiagramAutPoints ht hσ A)

/-- The graph automorphism transports the full-weight toral action to Chevalley points. -/
theorem chevalleyGraphAut_def (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A] :
    t.chevalleyGraphAut ht hσ A =
      MulAut.congr (MulEquiv.subgroupCongr
        (t.chevalleyGroup_eq_kostantToralPointsSubgroup ht A)).symm
          (t.scToralDiagramAutPoints ht hσ A) := (rfl)

/-- On matrices the graph automorphism is conjugation by the integral lattice symmetry. -/
-- Keep the matrix dimensions on the datum interface so simp needs no unfolding of the datum.
@[simp]
theorem coe_chevalleyGraphAut (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A]
    (g : (t.scChevalleyDatum ht).points A) :
    (t.chevalleyGraphAut ht hσ A g).val =
      (show Matrix.GeneralLinearGroup (Fin (t.scChevalleyDatum ht).dim) A from
        kostantNumberedSymmetryMatrix (t.scLattice ht).toAddSubgroup (t.scWeightBasis ht)
          (t.scModuleDiagramEquiv ht hσ)
          (fun _ => t.scModuleDiagramEquiv_mem_scLattice_iff ht hσ) A) * g.val *
      (show Matrix.GeneralLinearGroup (Fin (t.scChevalleyDatum ht).dim) A from
        kostantNumberedSymmetryMatrix (t.scLattice ht).toAddSubgroup (t.scWeightBasis ht)
          (t.scModuleDiagramEquiv ht hσ)
          (fun _ => t.scModuleDiagramEquiv_mem_scLattice_iff ht hσ) A)⁻¹ :=
  t.coe_scToralDiagramAutPoints ht hσ A
    (MulEquiv.subgroupCongr (t.chevalleyGroup_eq_kostantToralPointsSubgroup ht A) g)

/-- On matrices the inverse graph action conjugates by the inverse lattice symmetry. -/
-- Keep the matrix dimensions on the datum interface so simp needs no unfolding of the datum.
@[simp]
theorem coe_chevalleyGraphAut_symm (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A]
    (g : (t.scChevalleyDatum ht).points A) :
    ((t.chevalleyGraphAut ht hσ A).symm g).val =
      (show Matrix.GeneralLinearGroup (Fin (t.scChevalleyDatum ht).dim) A from
        kostantNumberedSymmetryMatrix (t.scLattice ht).toAddSubgroup (t.scWeightBasis ht)
          (t.scModuleDiagramEquiv ht hσ)
          (fun _ => t.scModuleDiagramEquiv_mem_scLattice_iff ht hσ) A)⁻¹ * g.val *
      (show Matrix.GeneralLinearGroup (Fin (t.scChevalleyDatum ht).dim) A from
        kostantNumberedSymmetryMatrix (t.scLattice ht).toAddSubgroup (t.scWeightBasis ht)
          (t.scModuleDiagramEquiv ht hσ)
          (fun _ => t.scModuleDiagramEquiv_mem_scLattice_iff ht hσ) A) :=
  t.coe_scToralDiagramAutPoints_symm ht hσ A
    (MulEquiv.subgroupCongr (t.chevalleyGroup_eq_kostantToralPointsSubgroup ht A) g)

/-- The diagram symmetry group acts on the entire Chevalley point group. -/
def chevalleyGraphAutHom (A : Type v) [CommRing A] :
    t.diagramSymmetry →* MulAut ((t.scChevalleyDatum ht).points A) :=
  (MulAut.congr (MulEquiv.subgroupCongr
    (t.chevalleyGroup_eq_kostantToralPointsSubgroup ht A)).symm).toMonoidHom.comp
      (t.scToralDiagramAutPointsHom ht A)

/-- Evaluation of the bundled diagram action. -/
@[simp]
theorem chevalleyGraphAutHom_apply (A : Type v) [CommRing A] (s : t.diagramSymmetry) :
    t.chevalleyGraphAutHom ht A s = t.chevalleyGraphAut ht s.property A := by
  exact congrArg (MulAut.congr (MulEquiv.subgroupCongr
    (t.chevalleyGroup_eq_kostantToralPointsSubgroup ht A)).symm)
      (t.scToralDiagramAutPointsHom_apply ht A s)

/-- The identity diagram symmetry acts identically. -/
@[simp]
theorem chevalleyGraphAut_one (A : Type v) [CommRing A] :
    t.chevalleyGraphAut ht t.diagramSymmetry.one_mem A = 1 := by
  simpa only [chevalleyGraphAutHom_apply] using map_one (t.chevalleyGraphAutHom ht A)

/-- Multiplication of numbered symmetries agrees with composition of their graph actions. -/
@[simp]
theorem chevalleyGraphAut_mul (hσ : σ ∈ t.diagramSymmetry)
    (hτ : τ ∈ t.diagramSymmetry) (A : Type v) [CommRing A] :
    t.chevalleyGraphAut ht (t.diagramSymmetry.mul_mem hσ hτ) A =
      t.chevalleyGraphAut ht hσ A * t.chevalleyGraphAut ht hτ A := by
  simpa only [chevalleyGraphAutHom_apply] using
    map_mul (t.chevalleyGraphAutHom ht A) ⟨σ, hσ⟩ ⟨τ, hτ⟩

/-- The inverse diagram symmetry induces the inverse graph automorphism. -/
@[simp]
theorem chevalleyGraphAut_inv (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A] :
    t.chevalleyGraphAut ht (t.diagramSymmetry.inv_mem hσ) A =
      (t.chevalleyGraphAut ht hσ A)⁻¹ := by
  simpa only [chevalleyGraphAutHom_apply] using
    map_inv (t.chevalleyGraphAutHom ht A) ⟨σ, hσ⟩

/-- The inverse graph action is the graph action of the inverse diagram symmetry. -/
theorem chevalleyGraphAut_symm (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A] :
    (t.chevalleyGraphAut ht hσ A).symm =
      t.chevalleyGraphAut ht (t.diagramSymmetry.inv_mem hσ) A := by
  rw [chevalleyGraphAut_inv]
  rfl

/-- Every order relation of the diagram permutation holds on Chevalley points. -/
theorem chevalleyGraphAut_pow_eq_one (hσ : σ ∈ t.diagramSymmetry)
    (A : Type v) [CommRing A] {n : ℕ} (hn : σ ^ n = 1) :
    t.chevalleyGraphAut ht hσ A ^ n = 1 := by
  have hn' : (⟨σ, hσ⟩ : t.diagramSymmetry) ^ n = 1 := Subtype.ext hn
  rw [← t.chevalleyGraphAutHom_apply ht A ⟨σ, hσ⟩, ← map_pow, hn', map_one]

/-- The pinned graph action carries every root subgroup to its diagram image with the sign
of the independently normalized Chevalley root vector. -/
@[simp]
theorem chevalleyGraphAut_rootSubgroupPoints (hσ : σ ∈ t.diagramSymmetry)
    (α : Fin t.numRoots) (A : Type v) [CommRing A] (u : Multiplicative A) :
    t.chevalleyGraphAut ht hσ A
        ((t.scChevalleyDatum ht).rootSubgroupPoints α A u) =
      (t.scChevalleyDatum ht).rootSubgroupPoints (t.diagramRootPerm ht hσ α) A
        (Multiplicative.ofAdd
          (((t.chevalleyDiagramSign ht hσ α : ℤ) : A) * Multiplicative.toAdd u)) := by
  apply Subtype.ext
  have h := congrArg Subtype.val
    (t.scToralDiagramAutPoints_chevalleyToralRootSubgroupPoints ht hσ α A
      (Multiplicative.toAdd u))
  simp only [coe_scToralDiagramAutPoints, coe_chevalleyToralRootSubgroupPoints] at h
  have hg := t.coe_chevalleyGraphAut ht hσ A
    ((t.scChevalleyDatum ht).rootSubgroupPoints α A u)
  rw [ChevalleyDatum.coe_rootSubgroupPoints] at hg
  exact hg.trans (h.trans
    ((t.scChevalleyDatum ht).coe_rootSubgroupPoints _ A _).symm)

/-- Positive simple-root parameters are unchanged by the pinned graph action. -/
-- Apply the pinning formula before the general-root formula introduces its signed index.
@[simp high]
theorem chevalleyGraphAut_rootSubgroupPoints_simpleIndex (hσ : σ ∈ t.diagramSymmetry)
    (i : Fin t.rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    t.chevalleyGraphAut ht hσ A
        ((t.scChevalleyDatum ht).rootSubgroupPoints (t.simpleIndex ht i) A u) =
      (t.scChevalleyDatum ht).rootSubgroupPoints (t.simpleIndex ht (σ i)) A u := by
  simpa only [diagramRootPerm_simpleIndex, chevalleyDiagramSign_simpleIndex, Units.val_one,
    Int.cast_one, one_mul, ofAdd_toAdd] using
    t.chevalleyGraphAut_rootSubgroupPoints ht hσ (t.simpleIndex ht i) A u

/-- Negative simple-root parameters are unchanged by the pinned graph action. -/
@[simp high]
theorem chevalleyGraphAut_rootSubgroupPoints_reflectionPerm_simpleIndex
    (hσ : σ ∈ t.diagramSymmetry) (i : Fin t.rank) (A : Type v) [CommRing A]
    (u : Multiplicative A) :
    t.chevalleyGraphAut ht hσ A
        ((t.scChevalleyDatum ht).rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
            (t.simpleIndex ht i)) A u) =
      (t.scChevalleyDatum ht).rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht (σ i))
          (t.simpleIndex ht (σ i))) A u := by
  have hp := (t.diagramAut ht hσ).toHom.indexEquiv_reflectionPerm
    (t.simpleIndex ht i) (t.simpleIndex ht i)
  simp only [diagramAut_indexEquiv, diagramRootPerm_simpleIndex] at hp
  simpa only [hp, chevalleyDiagramSign_reflectionPerm_self, chevalleyDiagramSign_simpleIndex,
    Units.val_one, Int.cast_one, one_mul, ofAdd_toAdd] using
    t.chevalleyGraphAut_rootSubgroupPoints ht hσ
      ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
        (t.simpleIndex ht i)) A u

/-- The inverse graph action carries a root subgroup to its inverse diagram image, with
its Chevalley sign evaluated at that preimage. -/
@[simp]
theorem chevalleyGraphAut_symm_rootSubgroupPoints (hσ : σ ∈ t.diagramSymmetry)
    (α : Fin t.numRoots) (A : Type v) [CommRing A] (u : Multiplicative A) :
    (t.chevalleyGraphAut ht hσ A).symm
        ((t.scChevalleyDatum ht).rootSubgroupPoints α A u) =
      (t.scChevalleyDatum ht).rootSubgroupPoints ((t.diagramRootPerm ht hσ).symm α) A
        (Multiplicative.ofAdd
          (((t.chevalleyDiagramSign ht hσ ((t.diagramRootPerm ht hσ).symm α) : ℤ) : A) *
            Multiplicative.toAdd u)) := by
  apply (t.chevalleyGraphAut ht hσ A).symm_apply_eq.mpr
  rw [chevalleyGraphAut_rootSubgroupPoints]
  simp only [Equiv.apply_symm_apply, toAdd_ofAdd, ← mul_assoc, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul, ofAdd_toAdd]

/-- The inverse pinned graph action preserves positive simple-root parameters. -/
@[simp high]
theorem chevalleyGraphAut_symm_rootSubgroupPoints_simpleIndex (hσ : σ ∈ t.diagramSymmetry)
    (i : Fin t.rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    (t.chevalleyGraphAut ht hσ A).symm
        ((t.scChevalleyDatum ht).rootSubgroupPoints (t.simpleIndex ht i) A u) =
      (t.scChevalleyDatum ht).rootSubgroupPoints (t.simpleIndex ht (σ⁻¹ i)) A u := by
  apply (t.chevalleyGraphAut ht hσ A).symm_apply_eq.mpr
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
    (t.chevalleyGraphAut_rootSubgroupPoints_simpleIndex ht hσ (σ⁻¹ i) A u).symm

/-- The inverse pinned graph action preserves negative simple-root parameters. -/
@[simp high]
theorem chevalleyGraphAut_symm_rootSubgroupPoints_reflectionPerm_simpleIndex
    (hσ : σ ∈ t.diagramSymmetry) (i : Fin t.rank) (A : Type v) [CommRing A]
    (u : Multiplicative A) :
    (t.chevalleyGraphAut ht hσ A).symm
        ((t.scChevalleyDatum ht).rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
            (t.simpleIndex ht i)) A u) =
      (t.scChevalleyDatum ht).rootSubgroupPoints
        ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht (σ⁻¹ i))
          (t.simpleIndex ht (σ⁻¹ i))) A u := by
  apply (t.chevalleyGraphAut ht hσ A).symm_apply_eq.mpr
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
    (t.chevalleyGraphAut_rootSubgroupPoints_reflectionPerm_simpleIndex ht hσ (σ⁻¹ i) A u).symm

/-- The graph action relabels fundamental-weight torus parameters by the inverse symmetry. -/
@[simp]
theorem chevalleyGraphAut_torusPoints (hσ : σ ∈ t.diagramSymmetry)
    (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) :
    t.chevalleyGraphAut ht hσ A ((t.scChevalleyDatum ht).torusPoints A s) =
      (t.scChevalleyDatum ht).torusPoints A (fun j => s (σ⁻¹ j)) := by
  apply Subtype.ext
  have h := congrArg Subtype.val
    (t.scToralDiagramAutPoints_kostantToralWeightTorusPoints ht hσ A s)
  simp only [coe_scToralDiagramAutPoints, coe_kostantToralWeightTorusPoints] at h
  have hg := t.coe_chevalleyGraphAut ht hσ A ((t.scChevalleyDatum ht).torusPoints A s)
  rw [ChevalleyDatum.coe_torusPoints, scChevalleyDatum_coordinateWeight] at hg
  have hT := (t.scChevalleyDatum ht).coe_torusPoints A (fun j => s (σ⁻¹ j))
  rw [scChevalleyDatum_coordinateWeight] at hT
  exact hg.trans (h.trans hT.symm)

/-- The inverse graph action relabels fundamental-weight torus parameters by the symmetry. -/
@[simp]
theorem chevalleyGraphAut_symm_torusPoints (hσ : σ ∈ t.diagramSymmetry)
    (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) :
    (t.chevalleyGraphAut ht hσ A).symm ((t.scChevalleyDatum ht).torusPoints A s) =
      (t.scChevalleyDatum ht).torusPoints A (fun j => s (σ j)) := by
  apply (t.chevalleyGraphAut ht hσ A).symm_apply_eq.mpr
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
    (t.chevalleyGraphAut_torusPoints ht hσ A (fun j => s (σ j))).symm

/-- The character pullback of the graph action is the inverse diagram datum action. -/
theorem isCharacterMap_chevalleyGraphAut (hσ : σ ∈ t.diagramSymmetry)
    (A : Type v) [CommRing A] :
    IsCharacterMap ((t.scChevalleyDatum ht).torusPoints A)
      (t.chevalleyGraphAut ht hσ A).toMonoidHom (t.diagramAut ht hσ)⁻¹.toHom.weightMap := by
  refine isCharacterMap_iff.mpr fun s => ?_
  rw [diagramAut_inv_weightMap, torusPointMap_funCongrLeft]
  exact t.chevalleyGraphAut_torusPoints ht hσ A s

/-- The character pullback of the inverse graph action is the diagram datum action. -/
theorem isCharacterMap_chevalleyGraphAut_symm (hσ : σ ∈ t.diagramSymmetry)
    (A : Type v) [CommRing A] :
    IsCharacterMap ((t.scChevalleyDatum ht).torusPoints A)
      (t.chevalleyGraphAut ht hσ A).symm.toMonoidHom (t.diagramAut ht hσ).toHom.weightMap := by
  refine isCharacterMap_iff.mpr fun s => ?_
  rw [diagramAut_weightMap, torusPointMap_funCongrLeft]
  exact t.chevalleyGraphAut_symm_torusPoints ht hσ A s

/-- Graph automorphisms are natural under every change of value ring. In particular, they
commute with arbitrary field endomorphisms, including all iterates of Frobenius. -/
theorem map_chevalleyGraphAut (hσ : σ ∈ t.diagramSymmetry)
    {A : Type v} {B : Type v'} [CommRing A] [CommRing B] (f : A →+* B)
    (g : (t.scChevalleyDatum ht).points A) :
    ((t.scChevalleyDatum ht).pointsPresentation A).map
        ((t.scChevalleyDatum ht).pointsPresentation B) f (t.chevalleyGraphAut ht hσ A g) =
      t.chevalleyGraphAut ht hσ B
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation B) f g) := by
  apply Subtype.ext
  -- Match the datum dimension with the full-weight basis cardinality in the two point APIs.
  erw [GeneralLinear.IntegralPointsPresentation.coe_map, coe_chevalleyGraphAut,
    coe_chevalleyGraphAut, GeneralLinear.IntegralPointsPresentation.coe_map]
  dsimp +instances only [scChevalleyDatum]
  simp only [map_mul, map_inv, map_kostantNumberedSymmetryMatrix]

/-- Inverse graph automorphisms are natural under every change of value ring. -/
theorem map_chevalleyGraphAut_symm (hσ : σ ∈ t.diagramSymmetry)
    {A : Type v} {B : Type v'} [CommRing A] [CommRing B] (f : A →+* B)
    (g : (t.scChevalleyDatum ht).points A) :
    ((t.scChevalleyDatum ht).pointsPresentation A).map
        ((t.scChevalleyDatum ht).pointsPresentation B) f ((t.chevalleyGraphAut ht hσ A).symm g) =
      (t.chevalleyGraphAut ht hσ B).symm
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation B) f g) := by
  apply (t.chevalleyGraphAut ht hσ B).injective
  rw [MulEquiv.apply_symm_apply, ← map_chevalleyGraphAut, MulEquiv.apply_symm_apply]

/-- Graph automorphisms commute with the Frobenius of the full-weight Chevalley datum,
pointwise: `γ_σ (Frob g) = Frob (γ_σ g)`. -/
theorem chevalleyGraphAut_frobenius (hσ : σ ∈ t.diagramSymmetry) (p k : ℕ) (A : Type v)
    [CommRing A] [ExpChar A p] (g : (t.scChevalleyDatum ht).points A) :
    t.chevalleyGraphAut ht hσ A ((t.scChevalleyDatum ht).frobenius p k A g) =
      (t.scChevalleyDatum ht).frobenius p k A (t.chevalleyGraphAut ht hσ A g) := by
  rw [ChevalleyDatum.frobenius_def]
  exact (t.map_chevalleyGraphAut ht hσ (iterateFrobenius A p k) g).symm

/-- Graph automorphisms commute with the Frobenius of the full-weight Chevalley datum. -/
theorem chevalleyGraphAut_comp_frobenius (hσ : σ ∈ t.diagramSymmetry) (p k : ℕ) (A : Type v)
    [CommRing A] [ExpChar A p] :
    (t.chevalleyGraphAut ht hσ A).toMonoidHom.comp ((t.scChevalleyDatum ht).frobenius p k A) =
      ((t.scChevalleyDatum ht).frobenius p k A).comp (t.chevalleyGraphAut ht hσ A).toMonoidHom :=
  MonoidHom.ext (t.chevalleyGraphAut_frobenius ht hσ p k A)

/-- **Graph–field maps on the torus.** The graph automorphism `γ_σ`, applied after the map induced
by an endomorphism `φ` of the value ring, applies `φ` to the parameters of a torus point and
relabels them by the inverse symmetry. -/
theorem chevalleyGraphAut_map_torusPoints (hσ : σ ∈ t.diagramSymmetry) {A : Type v} [CommRing A]
    (φ : A →+* A) (s : Fin t.rank → Aˣ) :
    t.chevalleyGraphAut ht hσ A (((t.scChevalleyDatum ht).pointsPresentation A).map
        ((t.scChevalleyDatum ht).pointsPresentation A) φ
          ((t.scChevalleyDatum ht).torusPoints A s)) =
      (t.scChevalleyDatum ht).torusPoints A
        (((Units.map (φ : A →* A)).compLeft (Fin t.rank)).comp
          (MulEquiv.arrowCongr σ (MulEquiv.refl Aˣ)).toMonoidHom s) := by
  rw [ChevalleyDatum.map_torusPoints, chevalleyGraphAut_torusPoints]
  exact congrArg _ (funext fun i ↦ by simp)

/-- The graph–field map `γ_σ ∘ G(φ)` fixes the torus point `T(s)` exactly when `φ (s i) = s (σ i)`
for every node `i`. -/
theorem chevalleyGraphAut_map_torusPoints_eq_iff (hσ : σ ∈ t.diagramSymmetry) {A : Type v}
    [CommRing A] (φ : A →+* A) (s : Fin t.rank → Aˣ) :
    (t.chevalleyGraphAut ht hσ A).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation A) φ)
        ((t.scChevalleyDatum ht).torusPoints A s) = (t.scChevalleyDatum ht).torusPoints A s ↔
      ∀ i, Units.map (φ : A →* A) (s i) = s (σ i) := by
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, chevalleyGraphAut_map_torusPoints,
    (ChevalleyDatum.torusPoints_injective _ A).eq_iff,
    funext_iff, ← σ.forall_congr_right]
  simp

/-- Let `c` be a unit of infinite order fixed by `φ`. The graph–field map `γ_σ ∘ G(φ)` fixes
`T(c^l)` exactly when the cocharacter `l` is invariant under `σ`. -/
theorem chevalleyGraphAut_map_torusPoints_zpow_eq_iff (hσ : σ ∈ t.diagramSymmetry) {A : Type v}
    [CommRing A] {φ : A →+* A} {c : Aˣ} (hφ : φ c = c) (hc : ¬IsOfFinOrder c)
    (l : Fin t.rank → ℤ) :
    (t.chevalleyGraphAut ht hσ A).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation A) φ)
        ((t.scChevalleyDatum ht).torusPoints A fun i ↦ c ^ l i) =
          (t.scChevalleyDatum ht).torusPoints A (fun i ↦ c ^ l i) ↔
      ∀ i, l (σ i) = l i := by
  have hφ' : Units.map (φ : A →* A) c = c := Units.ext (by simpa using hφ)
  rw [chevalleyGraphAut_map_torusPoints_eq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [map_zpow, hφ', (injective_zpow_iff_not_isOfFinOrder.mpr hc).eq_iff, eq_comm]

/-- **Graph–field maps are natural in the value ring.** A homomorphism `f` of value rings that
intertwines the endomorphisms `φ` and `ψ` intertwines the maps `γ_σ ∘ G(φ)` and `γ_σ ∘ G(ψ)` of the
two point groups. -/
theorem map_chevalleyGraphAut_comp_map (hσ : σ ∈ t.diagramSymmetry) {A : Type v} {B : Type v'}
    [CommRing A] [CommRing B] {f : A →+* B} {φ : A →+* A} {ψ : B →+* B}
    (h : ∀ x, ψ (f x) = f (φ x)) (g : (t.scChevalleyDatum ht).points A) :
    ((t.scChevalleyDatum ht).pointsPresentation A).map
        ((t.scChevalleyDatum ht).pointsPresentation B) f
        ((t.chevalleyGraphAut ht hσ A).toMonoidHom.comp
          (((t.scChevalleyDatum ht).pointsPresentation A).map
            ((t.scChevalleyDatum ht).pointsPresentation A) φ) g) =
      (t.chevalleyGraphAut ht hσ B).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation B).map
          ((t.scChevalleyDatum ht).pointsPresentation B) ψ)
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation B) f g) := by
  have h' : f.comp φ = ψ.comp f := RingHom.ext fun x ↦ (h x).symm
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [map_chevalleyGraphAut, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply (_ : _ →* _),
    ← GeneralLinear.IntegralPointsPresentation.map_comp,
    ← GeneralLinear.IntegralPointsPresentation.map_comp, h']

/-- A homomorphism `f` of value rings that intertwines the endomorphisms `φ` and `ψ` carries the
points fixed by `γ_σ ∘ G(φ)` to points fixed by `γ_σ ∘ G(ψ)`. -/
theorem map_fixedSubgroup_chevalleyGraphAut_comp_map_le (hσ : σ ∈ t.diagramSymmetry) {A : Type v}
    {B : Type v'} [CommRing A] [CommRing B] {f : A →+* B} {φ : A →+* A} {ψ : B →+* B}
    (h : ∀ x, ψ (f x) = f (φ x)) :
    (fixedSubgroup ((t.chevalleyGraphAut ht hσ A).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation A) φ))).map
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation B) f) ≤
      fixedSubgroup ((t.chevalleyGraphAut ht hσ B).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation B).map
          ((t.scChevalleyDatum ht).pointsPresentation B) ψ)) :=
  map_fixedSubgroup_le _ (MonoidHom.ext (t.map_chevalleyGraphAut_comp_map ht hσ h))

/-- An injective homomorphism `f` of value rings that intertwines the endomorphisms `φ` and `ψ`
identifies the points fixed by `γ_σ ∘ G(φ)` with the points in the image of `f` fixed by
`γ_σ ∘ G(ψ)`. -/
theorem map_fixedSubgroup_chevalleyGraphAut_comp_map_of_injective (hσ : σ ∈ t.diagramSymmetry)
    {A : Type v} {B : Type v'} [CommRing A] [CommRing B] {f : A →+* B} {φ : A →+* A} {ψ : B →+* B}
    (h : ∀ x, ψ (f x) = f (φ x)) (hf : Function.Injective f) :
    (fixedSubgroup ((t.chevalleyGraphAut ht hσ A).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation A) φ))).map
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation B) f) =
      (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation B) f).range ⊓
        fixedSubgroup ((t.chevalleyGraphAut ht hσ B).toMonoidHom.comp
          (((t.scChevalleyDatum ht).pointsPresentation B).map
            ((t.scChevalleyDatum ht).pointsPresentation B) ψ)) :=
  MonoidHom.map_fixedSubgroup_of_injective _
    (MonoidHom.ext (t.map_chevalleyGraphAut_comp_map ht hσ h))
    (GeneralLinear.IntegralPointsPresentation.map_injective _ _ hf)

/-- **An iterate of a graph–field map is a field map.** If `σ ^ n = 1`, the `n`-th iterate of
`γ_σ ∘ G(φ)`, for an endomorphism `φ` of the value ring, is `G(φ ^ n)`, because the two factors
commute. -/
theorem iterate_chevalleyGraphAut_comp_map (hσ : σ ∈ t.diagramSymmetry) {A : Type v} [CommRing A]
    (φ : A →+* A) {n : ℕ} (hn : σ ^ n = 1) :
    (⇑((t.chevalleyGraphAut ht hσ A).toMonoidHom.comp
        (((t.scChevalleyDatum ht).pointsPresentation A).map
          ((t.scChevalleyDatum ht).pointsPresentation A) φ)))^[n] =
      ((t.scChevalleyDatum ht).pointsPresentation A).map
        ((t.scChevalleyDatum ht).pointsPresentation A) (φ ^ n) := by
  have hγ : (⇑(t.chevalleyGraphAut ht hσ A))^[n] = id := by
    rw [← FunLike.coe_pow_eq_iterate, t.chevalleyGraphAut_pow_eq_one ht hσ A hn, MulAut.coe_one]
  have hmap (m : ℕ) : (((t.scChevalleyDatum ht).pointsPresentation A).map
      ((t.scChevalleyDatum ht).pointsPresentation A) φ)^[m] =
      ((t.scChevalleyDatum ht).pointsPresentation A).map
        ((t.scChevalleyDatum ht).pointsPresentation A) (φ ^ m) := by
    induction m with
    | zero =>
      rw [pow_zero, RingHom.one_def, GeneralLinear.IntegralPointsPresentation.map_id,
        Function.iterate_zero, MonoidHom.coe_id]
    | succ m ih =>
      rw [Function.iterate_succ, ih, pow_succ, RingHom.mul_def,
        GeneralLinear.IntegralPointsPresentation.map_comp _
          ((t.scChevalleyDatum ht).pointsPresentation A), MonoidHom.coe_comp]
  rw [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.Commute.comp_iterate
    fun g ↦ (t.map_chevalleyGraphAut ht hσ φ g).symm, hγ, hmap, Function.id_comp]

/-- **A power of the graph–Frobenius map is a Frobenius.** If `σ ^ r = 1`, the `r`-th power of
`γ_σ ∘ Frob_{p ^ k}` is `Frob_{p ^ (k * r)}`, because the two factors commute. -/
-- Select composition, rather than pointwise operations on bundled homomorphisms.
theorem chevalleyGraphAut_comp_frobenius_pow (hσ : σ ∈ t.diagramSymmetry) (p k : ℕ) (A : Type v)
    [CommRing A] [ExpChar A p] {r : ℕ} (hr : σ ^ r = 1) :
    (show _root_.Monoid.End ((t.scChevalleyDatum ht).points A) from
        (t.chevalleyGraphAut ht hσ A : _ →* _).comp
          ((t.scChevalleyDatum ht).frobenius p k A)) ^ r =
      (t.scChevalleyDatum ht).frobenius p (k * r) A := by
  refine MonoidHom.ext fun g => (congrFun (_root_.Monoid.End.coe_pow _ _ r) g).trans ?_
  have hφ : iterateFrobenius A p k ^ r = iterateFrobenius A p (k * r) := RingHom.ext fun a => by
    rw [RingHom.coe_pow, coe_iterateFrobenius_mul]
  simp only [ChevalleyDatum.frobenius_def, ← hφ]
  -- The one definitional step, forced by the statement: `Monoid.End G` unfolds to `G →* G`, so the
  -- iterated map, coerced as an element of `Monoid.End G`, is the one of the lemma below.
  exact congrFun (t.iterate_chevalleyGraphAut_comp_map ht hσ (iterateFrobenius A p k) hr) g

/-- A homomorphism of value rings intertwines the graph–Frobenius maps `γ_σ ∘ Frob_{p ^ k}` of
the two point groups. -/
theorem map_comp_chevalleyGraphAut_comp_frobenius (hσ : σ ∈ t.diagramSymmetry) {p k : ℕ}
    {A : Type v} {B : Type v'} [CommRing A] [CommRing B] [ExpChar A p] [ExpChar B p]
    (f : A →+* B) :
    (((t.scChevalleyDatum ht).pointsPresentation A).map
        ((t.scChevalleyDatum ht).pointsPresentation B) f).comp
      ((t.chevalleyGraphAut ht hσ A : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k A)) =
    ((t.chevalleyGraphAut ht hσ B : _ →* _).comp
        ((t.scChevalleyDatum ht).frobenius p k B)).comp
      (((t.scChevalleyDatum ht).pointsPresentation A).map
        ((t.scChevalleyDatum ht).pointsPresentation B) f) := by
  simp only [ChevalleyDatum.frobenius_def]
  exact MonoidHom.ext (t.map_chevalleyGraphAut_comp_map ht hσ fun x ↦
    (f.map_iterateFrobenius p x k).symm)

end

end TauCeti.DynkinType
