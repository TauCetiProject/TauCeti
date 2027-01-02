/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Covector
public import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.Data.Set.PowersetCard

/-!
# Differential forms with coefficients in a scalar function space

A scalar subspace `P` specifies a space of covector fields by testing on all constant tuples.
In finite dimension it suffices to test on increasing tuples from any one basis. The resulting
coordinates identify the space with a product of copies of `P`, even if `P` is infinite dimensional.

This construction lets one transfer a grading of scalar polynomials to polynomial forms.
We use the dual of Mathlib's exterior power basis to recover a field from its coefficients.
-/

public section

noncomputable section

open Module Set
open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

namespace TauCeti

/-- Differential `k`-forms whose evaluations on all constant tuples belong to `P`. -/
def formsWithCoeffs (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (P : Submodule ℝ (E → ℝ)) : Submodule ℝ (E → Covector E k) :=
  ⨅ v : Fin k → E, P.comap (((ContinuousAlternatingMap.apply ℝ E ℝ v).toLinearMap.comp
    (Covector.ofCovectorₗ E k).toLinearMap).compLeft E)

variable {P Q : Submodule ℝ (E → ℝ)} {u : E → Covector E k}

theorem mem_formsWithCoeffs_iff :
    u ∈ formsWithCoeffs E k P ↔ ∀ v : Fin k → E, (fun x ↦ (u x).ofCovector v) ∈ P := by
  simp [formsWithCoeffs, Submodule.mem_iInf, LinearMap.compLeft, Function.comp_def]

/-- Enlarging the scalar space enlarges the space of forms in each degree. -/
theorem formsWithCoeffs_mono (h : P ≤ Q) : formsWithCoeffs E k P ≤ formsWithCoeffs E k Q :=
  fun _ hu ↦ mem_formsWithCoeffs_iff.mpr fun v ↦ h (mem_formsWithCoeffs_iff.mp hu v)

/-- A scalar function in `P` times a fixed covector has coefficients in `P`. -/
theorem smul_const_mem_formsWithCoeffs {f : E → ℝ} (hf : f ∈ P) (a : Covector E k) :
    (fun x ↦ f x • a) ∈ formsWithCoeffs E k P := by
  refine mem_formsWithCoeffs_iff.mpr fun v ↦ ?_
  simpa [Pi.smul_def, mul_comm] using P.smul_mem (a.ofCovector v) hf

/-- Independence of scalar subspaces passes to their spaces of forms. -/
theorem iSupIndep_formsWithCoeffs {ι : Type*} {p : ι → Submodule ℝ (E → ℝ)}
    (hp : iSupIndep p) : iSupIndep fun i ↦ formsWithCoeffs E k (p i) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hp ⊢
  intro s f hf hsum i hi
  funext x
  apply Covector.ext
  ext v
  have hsum' : (∑ j ∈ s, fun y ↦ (f j y).ofCovector v) = 0 := by
    funext y
    have h := congrArg (Covector.ofCovectorₗ E k) (congrFun hsum y)
    simp only [Finset.sum_apply, Pi.zero_apply, map_sum, map_zero, Covector.ofCovectorₗ_apply] at h
    simpa [Finset.sum_apply] using DFunLike.congr_fun h v
  have h := hp s _ (fun j hj ↦ mem_formsWithCoeffs_iff.mp (hf j hj) v) hsum' i hi
  simpa using congrFun h x

end TauCeti

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace Module.Basis

/-- The basis of covectors dual to the increasing exterior products of vectors of `b`. -/
def covector (b : Basis ι ℝ E) (k : ℕ) : Basis (powersetCard ι k) ℝ (Covector E k) :=
  (b.exteriorPower k).dualBasis.map
    (exteriorPower.alternatingMapLinearEquiv.symm.trans
      (AlternatingMap.toContinuousAlternatingMap.trans (Covector.ofCovectorₗ E k).symm))

/-- Evaluation of a basis covector reads off the matching coordinate of the exterior product. -/
theorem covector_apply (b : Basis ι ℝ E) (s : powersetCard ι k) (v : Fin k → E) :
    (b.covector k s).ofCovector v =
      (b.exteriorPower k).repr (exteriorPower.ιMulti ℝ k v) s := by
  simp [covector, exteriorPower.alternatingMapLinearEquiv_symm_apply]

/-- Coordinates in the dual exterior basis are evaluations on increasing tuples. -/
@[simp]
theorem covector_repr (b : Basis ι ℝ E) (a : Covector E k) (s : powersetCard ι k) :
    (b.covector k).repr a s = a.ofCovector (b ∘ powersetCard.ofFinEmbEquiv.symm s) := by
  simp [covector, exteriorPower.basis_apply, exteriorPower.ιMulti_family]

omit [Fintype ι] in
/-- A covector field is determined by its increasing coefficients in any basis. -/
theorem covector_ext (b : Basis ι ℝ E) {u w : E → Covector E k}
    (h : ∀ s : powersetCard ι k, ∀ x,
      (u x).ofCovector (b ∘ powersetCard.ofFinEmbEquiv.symm s) =
        (w x).ofCovector (b ∘ powersetCard.ofFinEmbEquiv.symm s)) : u = w := by
  let := FiniteDimensional.fintypeBasisIndex b
  funext x
  apply (b.covector k).repr.injective
  ext s
  simpa using h s x

/-- Expansion of a covector field in the constant dual exterior basis. -/
theorem sum_covector_eq (b : Basis ι ℝ E) (u : E → Covector E k) :
    (∑ s : powersetCard ι k, fun x ↦
      (u x).ofCovector (b ∘ powersetCard.ofFinEmbEquiv.symm s) • b.covector k s) = u := by
  funext x
  simpa [Finset.sum_apply] using (b.covector k).sum_repr (u x)

omit [Fintype ι] in
/-- The coefficient condition can be checked in any one basis, with no orthogonality required. -/
theorem mem_formsWithCoeffs_iff (b : Basis ι ℝ E) {P : Submodule ℝ (E → ℝ)}
    {u : E → Covector E k} :
    u ∈ formsWithCoeffs E k P ↔ ∀ s : powersetCard ι k,
      (fun x ↦ (u x).ofCovector (b ∘ powersetCard.ofFinEmbEquiv.symm s)) ∈ P := by
  let := FiniteDimensional.fintypeBasisIndex b
  refine ⟨fun hu _ ↦ TauCeti.mem_formsWithCoeffs_iff.mp hu _, fun h ↦ ?_⟩
  rw [← b.sum_covector_eq u]
  exact Submodule.sum_mem _ fun s _ ↦ smul_const_mem_formsWithCoeffs (h s) _

/-- Taking coefficients on the increasing basis tuples identifies forms with tuples of
scalar functions in the prescribed space. -/
def formsWithCoeffsEquiv (b : Basis ι ℝ E) (k : ℕ) (P : Submodule ℝ (E → ℝ)) :
    formsWithCoeffs E k P ≃ₗ[ℝ] (powersetCard ι k → P) where
  toFun u s := ⟨_, b.mem_formsWithCoeffs_iff.mp u.property s⟩
  invFun f := ⟨fun x ↦ (b.covector k).equivFun.symm (fun s ↦ (f s).val x), by
    apply b.mem_formsWithCoeffs_iff.mpr
    intro s
    simpa only [← covector_repr, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      using (f s).property⟩
  left_inv u := by
    apply Subtype.ext
    funext x
    simp only [← covector_repr, ← Basis.equivFun_apply, LinearEquiv.symm_apply_apply]
  right_inv f := by
    funext s
    apply Subtype.ext
    funext x
    simp only [← covector_repr, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem formsWithCoeffsEquiv_apply (b : Basis ι ℝ E) (k : ℕ) (P : Submodule ℝ (E → ℝ))
    (u : formsWithCoeffs E k P) (s : powersetCard ι k) (x : E) :
    (b.formsWithCoeffsEquiv k P u s).val x =
      (u.val x).ofCovector (b ∘ powersetCard.ofFinEmbEquiv.symm s) := (rfl)

@[simp]
theorem formsWithCoeffsEquiv_symm_apply (b : Basis ι ℝ E) (k : ℕ) (P : Submodule ℝ (E → ℝ))
    (f : powersetCard ι k → P) (x : E) (s : powersetCard ι k) :
    (((b.formsWithCoeffsEquiv k P).symm f).val x).ofCovector
      (b ∘ powersetCard.ofFinEmbEquiv.symm s) = (f s).val x := by
  rw [← formsWithCoeffsEquiv_apply, LinearEquiv.apply_symm_apply]

end Module.Basis

namespace TauCeti

variable (E) (k : ℕ) (P : Submodule ℝ (E → ℝ))

instance [FiniteDimensional ℝ P] : FiniteDimensional ℝ (formsWithCoeffs E k P) :=
  ((Module.finBasis ℝ E).formsWithCoeffsEquiv k P).symm.finiteDimensional

/-- Each increasing tuple contributes one copy of the scalar coefficient space. -/
theorem finrank_formsWithCoeffs :
    finrank ℝ (formsWithCoeffs E k P) = (finrank ℝ E).choose k * finrank ℝ P := by
  rw [((Module.finBasis ℝ E).formsWithCoeffsEquiv k P).finrank_eq]
  rw [Module.finrank, rank_fun_eq_lift_mul, powersetCard.fintypeCard, Fintype.card_fin]
  simp [Module.finrank]

/-- Taking forms commutes with sums of scalar spaces. Only finitely many coefficients
are needed, irrespective of the size of the indexing family. -/
theorem formsWithCoeffs_iSup {α : Sort*} (p : α → Submodule ℝ (E → ℝ)) :
    formsWithCoeffs E k (⨆ i, p i) = ⨆ i, formsWithCoeffs E k (p i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ formsWithCoeffs_mono (le_iSup p i))
  intro u hu
  let b := Module.finBasis ℝ E
  rw [← b.sum_covector_eq u]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  have h := b.mem_formsWithCoeffs_iff.mp hu s
  refine Submodule.iSup_induction p (motive := fun f ↦
    (fun x ↦ f x • b.covector k s) ∈ ⨆ i, formsWithCoeffs E k (p i)) h ?_ ?_ ?_
  · exact fun i _ hf ↦ Submodule.mem_iSup_of_mem i (smul_const_mem_formsWithCoeffs hf _)
  · simp only [Pi.zero_apply, zero_smul]
    exact zero_mem _
  · intro f g hf hg
    simpa [Pi.add_def, add_smul] using add_mem hf hg

end TauCeti
