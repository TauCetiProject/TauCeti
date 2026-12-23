/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Rigidified.Jet

import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Base change of rigidified lattices

Compatible maps `B → B'`, `K → K'` and `C → C'` of commutative rings, where `K = B[S⁻¹]` and
`K' = B'[S⁻¹]` contains `B'`, induce a map from rigidified lattices for `B → K` and `B → C` to those
for `B' → K'` and `B' → C'`: the lattice is base changed along `B → B'`
(`TauCeti.ProjectiveLattice.baseChange`), and the trivialization of its reduction along `C → C'`.
This map is compatible with lifts of trivializations, with the action of `GL ι C`, with the
rigidified lattices of invertible matrices and with jets.

## Main definitions

* `TauCeti.RigidifiedLattice.reductionBaseChangeEquiv`: the reduction over `C'` of the base change
  of a lattice is the base change along `C → C'` of its reduction over `C`.
* `TauCeti.RigidifiedLattice.baseChange`: base change of rigidified lattices.
* `TauCeti.RigidifiedLattice.trivBaseChange`: base change of a trivialization.

## Main results

* `TauCeti.RigidifiedLattice.baseChange_mk`,
  `TauCeti.RigidifiedLattice.trivBaseChange_algebraMap_comp`: the trivialization of the base change.
* `TauCeti.RigidifiedLattice.IsLift.baseChange`: the image of a lift is a lift.
* `TauCeti.RigidifiedLattice.baseChange_op_smul`, `TauCeti.RigidifiedLattice.baseChange_ofGL` and
  `TauCeti.RigidifiedLattice.jet_baseChange`: compatibility with the change of trivialization, with
  the rigidified lattices of invertible matrices and with jets.
-/

public section

open Matrix MulOpposite
open scoped TensorProduct

namespace TauCeti.RigidifiedLattice

variable {B K C B' K' C' ι : Type*} [CommRing B] [CommRing K] [CommRing C] [CommRing B']
  [CommRing K'] [CommRing C'] [Algebra B K] [Algebra B C] [Algebra B' K'] [Algebra B' C']
  [Algebra B B'] [Algebra K K'] [Algebra C C'] [Algebra B K'] [Algebra B C']
  [IsScalarTower B K K'] [IsScalarTower B B' K'] [IsScalarTower B C C'] [IsScalarTower B B' C']
  (S : Submonoid B) [IsLocalization S K] [IsLocalization (Algebra.algebraMapSubmonoid B' S) K']
  [FaithfulSMul B' K']

section Finite

variable [Finite ι]

variable (C B' C') in
/-- The reduction over `C'` of the base change of a lattice `Λ` along `B → B'` is the base change
along `C → C'` of the reduction of `Λ` over `C`. -/
noncomputable def reductionBaseChangeEquiv (Λ : ProjectiveLattice B K (ι → K)) :
    C' ⊗[C] (C ⊗[B] Λ.toSubmodule) ≃ₗ[C']
      C' ⊗[B'] (Λ.baseChange B' S (.finitePow ι (.linearMap K K'))).toSubmodule :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange B C C' C' Λ.toSubmodule).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange B B' C' C' Λ.toSubmodule).symm.trans
      ((Λ.baseChangeEquiv B' S (.finitePow ι (.linearMap K K'))).baseChange B' C' _ _))

/-- The equivalence `reductionBaseChangeEquiv` sends `c' ⊗ (c ⊗ v)` to `(c • c') ⊗ v`, with `v`
regarded as a vector of the base change. -/
theorem reductionBaseChangeEquiv_tmul (Λ : ProjectiveLattice B K (ι → K)) (c' : C') (c : C)
    (v : Λ.toSubmodule) :
    reductionBaseChangeEquiv (K' := K') C B' C' S Λ (c' ⊗ₜ (c ⊗ₜ v)) =
      (c • c') ⊗ₜ Λ.baseChangeEquiv B' S (.finitePow ι (.linearMap K K')) (1 ⊗ₜ v) := by
  simp [reductionBaseChangeEquiv]

/-- The reductions of the inclusions of lattices into the standard lattices commute with base
change. -/
private theorem liftBaseChange_toPi_reductionBaseChangeEquiv [FaithfulSMul B K]
    {Λ : ProjectiveLattice B K (ι → K)} (h : Λ ≤ ProjectiveLattice.standard B K ι)
    (h' : Λ.baseChange B' S (.finitePow ι (.linearMap K K')) ≤ ProjectiveLattice.standard B' K' ι)
    (t : C ⊗[B] Λ.toSubmodule) :
    ((Algebra.linearMap B' C').compLeft ι ∘ₗ ProjectiveLattice.toPi _ h').liftBaseChange C'
        (reductionBaseChangeEquiv C B' C' S Λ (1 ⊗ₜ t)) =
      algebraMap C C' ∘ ((Algebra.linearMap B C).compLeft ι ∘ₗ Λ.toPi h).liftBaseChange C t := by
  induction t with
  | add t t' ht ht' => rw [TensorProduct.tmul_add, map_add, map_add, ht, ht', map_add]; ext; simp
  | tmul c v =>
    have hv : ProjectiveLattice.toPi _ h'
        (Λ.baseChangeEquiv B' S (.finitePow ι (.linearMap K K')) (1 ⊗ₜ v)) =
          algebraMap B B' ∘ Λ.toPi h v := by
      refine ProjectiveLattice.toPi_eq h' (funext fun i ↦ ?_)
      have hi := congrFun (ProjectiveLattice.algebraMap_comp_toPi h v) i
      rw [ProjectiveLattice.baseChangeEquiv_tmul, one_smul]
      simp [← hi, ← IsScalarTower.algebraMap_apply]
    rw [reductionBaseChangeEquiv_tmul, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, hv]
    ext i
    simp [← IsScalarTower.algebraMap_apply, Algebra.smul_def]

end Finite

variable [Fintype ι] [DecidableEq ι]

variable (B' K' C') in
/-- The trivialization of the base change of a rigidified lattice with underlying lattice `Λ` and
trivialization `e`. -/
noncomputable def trivBaseChange {Λ : ProjectiveLattice B K (ι → K)}
    (e : (ι → C) ≃ₗ[C] C ⊗[B] Λ.toSubmodule) :
    (ι → C') ≃ₗ[C'] C' ⊗[B'] (Λ.baseChange B' S (.finitePow ι (.linearMap K K'))).toSubmodule :=
  (TensorProduct.piScalarRight C C' C' ι).symm.trans
    ((e.baseChange C C' _ _).trans (reductionBaseChangeEquiv C B' C' S Λ))

/-- The base change of the trivialization `e` sends the image of `v` to the image of `e v`. -/
theorem trivBaseChange_algebraMap_comp {Λ : ProjectiveLattice B K (ι → K)}
    (e : (ι → C) ≃ₗ[C] C ⊗[B] Λ.toSubmodule) (v : ι → C) :
    trivBaseChange B' K' C' S e (algebraMap C C' ∘ v) =
      reductionBaseChangeEquiv C B' C' S Λ (1 ⊗ₜ e v) := by
  have hv : (TensorProduct.piScalarRight C C' C' ι).symm (algebraMap C C' ∘ v) = 1 ⊗ₜ v :=
    TensorProduct.piScalarRight_symm_algebraMap C C' ι v
  rw [trivBaseChange, LinearEquiv.trans_apply, hv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul]

/-- The base change of the trivialization `e` on the standard basis vectors. -/
theorem trivBaseChange_single {Λ : ProjectiveLattice B K (ι → K)}
    (e : (ι → C) ≃ₗ[C] C ⊗[B] Λ.toSubmodule) (j : ι) :
    trivBaseChange B' K' C' S e (Pi.single j 1) =
      reductionBaseChangeEquiv C B' C' S Λ (1 ⊗ₜ e (Pi.single j 1)) := by
  simp [trivBaseChange]

variable (B' K' C') in
/-- The base change of a rigidified lattice along compatible ring maps `B → B'`, `K → K'` and
`C → C'`: the lattice is base changed along `B → B'`, and its trivialization along `C → C'`. -/
noncomputable def baseChange (x : RigidifiedLattice B K C ι) : RigidifiedLattice B' K' C' ι where
  lattice := x.lattice.baseChange B' S (.finitePow ι (.linearMap K K'))
  triv := trivBaseChange B' K' C' S x.triv

/-- The lattice of the base change is the base change of the lattice. -/
@[simp]
theorem lattice_baseChange (x : RigidifiedLattice B K C ι) :
    (x.baseChange B' K' C' S).lattice =
      x.lattice.baseChange B' S (.finitePow ι (.linearMap K K')) :=
  (rfl)

/-- The base change of a rigidified lattice given by its components. -/
theorem baseChange_mk (Λ : ProjectiveLattice B K (ι → K))
    (e : (ι → C) ≃ₗ[C] C ⊗[B] Λ.toSubmodule) :
    (mk Λ e).baseChange B' K' C' S = mk _ (trivBaseChange B' K' C' S e) :=
  (rfl)

variable {S}

/-- If `g` lifts the trivialization of `x`, its image over `K'` lifts the trivialization of the base
change of `x`. -/
theorem IsLift.baseChange {x : RigidifiedLattice B K C ι} {g : Matrix ι ι K} (hg : x.IsLift g) :
    (x.baseChange B' K' C' S).IsLift (g.map (algebraMap K K')) := by
  obtain ⟨Λ, e⟩ := x
  rw [baseChange_mk]
  refine isLift_iff.mpr fun j ↦ ?_
  have hcol : (Λ.baseChangeEquiv B' S (.finitePow ι (.linearMap K K'))
      (1 ⊗ₜ ⟨g.col j, hg.col_mem j⟩) : ι → K') = (g.map (algebraMap K K')).col j := by
    rw [ProjectiveLattice.baseChangeEquiv_tmul, one_smul]
    ext i
    simp
  refine ⟨hcol ▸ Subtype.property _, ?_⟩
  rw [trivBaseChange_single, hg.triv_single, reductionBaseChangeEquiv_tmul, one_smul]
  exact congrArg _ (Subtype.ext hcol)

variable (S)

/-- Base change commutes with the change of trivialization. -/
@[simp]
theorem baseChange_op_smul (γ : GL ι C) (x : RigidifiedLattice B K C ι) :
    (op γ • x).baseChange B' K' C' S =
      op (GeneralLinearGroup.map (algebraMap C C') γ) • x.baseChange B' K' C' S := by
  obtain ⟨Λ, e⟩ := x
  rw [op_smul_mk, baseChange_mk, baseChange_mk, op_smul_mk]
  refine congrArg (mk _) ((Pi.basisFun C' ι).ext' fun j ↦ ?_)
  have hγ : (GeneralLinearGroup.map (algebraMap C C') γ : Matrix ι ι C') *ᵥ Pi.single j 1 =
      algebraMap C C' ∘ ((γ : Matrix ι ι C) *ᵥ Pi.single j 1) := by
    ext i
    simp
  rw [Pi.basisFun_apply, trivBaseChange_single, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  simp only [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    GeneralLinearGroup.coe_toLin, mulVecLin_apply]
  rw [hγ, trivBaseChange_algebraMap_comp]

/-- Base change of the rigidified lattice of an invertible matrix over `K`. -/
@[simp]
theorem baseChange_ofGL [FaithfulSMul B K] (g : GL ι K) :
    (ofGL B C g).baseChange B' K' C' S =
      ofGL B' C' (GeneralLinearGroup.map (algebraMap K K') g) := by
  refine ext_of_isLift ?_ (isLift_ofGL g).baseChange (isLift_ofGL _)
  rw [lattice_baseChange, lattice_ofGL, lattice_ofGL, ProjectiveLattice.baseChange_GL_smul,
    ProjectiveLattice.baseChange_standard]

/-- The jet of the base change of `x` is the image over `C'` of the jet of `x`. -/
theorem jet_baseChange [FaithfulSMul B K]
    {x : RigidifiedLattice B K C ι} (h : x.lattice ≤ ProjectiveLattice.standard B K ι)
    (h' : (x.baseChange B' K' C' S).lattice ≤ ProjectiveLattice.standard B' K' ι) :
    (x.baseChange B' K' C' S).jet h' = (x.jet h).map (algebraMap C C') := by
  obtain ⟨Λ, e⟩ := x
  -- The jet depends on `h'`, whose type changes with the rewriting.
  revert h'
  rw [baseChange_mk]
  intro h'
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [jet_mulVec, trivBaseChange_single, liftBaseChange_toPi_reductionBaseChangeEquiv S h h',
    ← jet_mulVec h]
  ext i
  simp

/-- Base change of the rigidified lattice of a matrix in the determinant locus. -/
theorem baseChange_ofDetLocus [FaithfulSMul B K] {π : B} {N : ℕ}
    (hπK : IsUnit (algebraMap B K π)) (hπK' : IsUnit (algebraMap B' K' (algebraMap B B' π)))
    (A : detLocus ι π N) :
    (ofDetLocus C hπK A).baseChange B' K' C' S =
      ofDetLocus C' hπK' ⟨(A : Matrix ι ι B).map (algebraMap B B'),
        map_mem_detLocus _ A.property⟩ := by
  obtain ⟨g, hg⟩ := isUnit_map_of_mem_detLocus hπK A.property
  rw [ofDetLocus_eq_ofGL hg.symm, baseChange_ofGL, ofDetLocus_eq_ofGL]
  ext i j
  simp [hg, ← IsScalarTower.algebraMap_apply]

end TauCeti.RigidifiedLattice
