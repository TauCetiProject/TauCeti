/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Space
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# `U_k`-linear maps between type-1 modules are graded

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at any `q ∈ kˣ` and in any
characteristic. On the weight space `M_μ` of a type-1 module, the toral binomial `[K_y; c choose n]`
acts by the scalar `[⟨μ, y⟩ + c choose n]_q`. These scalars separate the weights: if `μ ≠ ν`, some
`y ∈ Y` has `d = ⟨ν - μ, y⟩ > 0`, and the binomial `[K_y; -⟨μ, y⟩ choose d]` acts on `M_μ` by
`[0 choose d]_q = 0` and on `M_ν` by `[d choose d]_q = 1`.

So the weight space `M_μ` is the joint eigenspace of the toral binomials with these eigenvalues
(`SatisfiesWeightLaws.mem_piece_iff`). Hence the grading of a type-1 module is determined by its
`U_k`-module structure (`SatisfiesWeightLaws.unique`), and every `U_k`-linear map between type-1
modules preserves weight spaces (`SatisfiesWeightLaws.map_mem_piece`,
`SatisfiesWeightLaws.isHomogeneous`). These results hold in arbitrary characteristic and for every
`q ∈ kˣ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_eigenvalue_injective`: the eigenvalues of the
  toral binomials separate the weights.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.mem_piece_iff`: `M_μ` is the joint
  eigenspace of the toral binomials.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.piece_eq_toralWeightSpace` and
  `TauCeti.QuantizedEnvelopingAlgebra.isTypeOne_iff_iSup_toralWeightSpace_eq_top`: the pieces of the
  grading are the toral weight spaces, and a module is type-1 exactly when it is their sum.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.isHomogeneous_submodule`: every
  `U_k`-submodule of a type-1 module is homogeneous.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.unique`: a `U_k`-module has at most one
  type-1 grading.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.isHomogeneous`: a `U_k`-linear map
  between type-1 modules is homogeneous of degree `0`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.submodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.quotient`: submodules and quotients of type-1
  modules are type-1.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 31.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

omit [DecidableEq ι] in
variable (D) in
/-- The toral binomials separate the weights: for `μ ≠ ν` some `[K_y; c choose n]` has different
eigenvalues on `M_μ` and `M_ν`. -/
theorem exists_toralBinomial_eigenvalue_ne (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra ℤ[T;T⁻¹] R] {μ ν : X} (h : μ ≠ ν) :
    ∃ (y : Y) (c : ℤ) (n : ℕ),
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing μ y + c) n) ≠
        algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing ν y + c) n) := by
  obtain ⟨y, hy⟩ : ∃ y, D.pairing μ y < D.pairing ν y := by
    obtain ⟨y, hy⟩ : ∃ y, D.pairing μ y ≠ D.pairing ν y := by
      by_contra! hall
      exact h ((LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext hall))
    rcases lt_or_gt_of_ne hy with hlt | hlt
    · exact ⟨y, hlt⟩
    · exact ⟨-y, by simpa only [map_neg] using neg_lt_neg hlt⟩
  -- Shift by `-⟨μ, y⟩` and take `n = ⟨ν, y⟩ - ⟨μ, y⟩`: the two eigenvalues are `0` and `1`.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, D.pairing ν y + -D.pairing μ y = ((d + 1 : ℕ) : ℤ) :=
    ⟨(D.pairing ν y - D.pairing μ y - 1).toNat, by omega⟩
  refine ⟨y, -D.pairing μ y, d + 1, ?_⟩
  rw [add_neg_cancel, hd, ← Nat.cast_zero, signedLaurentQuantumBinomial_natCast,
    signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_zero_succ,
    laurentQuantumBinomial_self, map_zero, map_one]
  exact zero_ne_one

omit [DecidableEq ι] in
variable (D) in
/-- Different weights give different eigenvalue functions `(y, c, n) ↦ [⟨ν, y⟩ + c choose n]_q` of
the toral binomials. -/
theorem toralBinomial_eigenvalue_injective (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra ℤ[T;T⁻¹] R] : Function.Injective fun (ν : X) (t : Y × ℤ × ℕ) =>
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing ν t.1 + t.2.1) t.2.2) := by
  intro μ ν h
  by_contra hne
  obtain ⟨y, c, n, hy⟩ := exists_toralBinomial_eigenvalue_ne D R hne
  exact hy (congrFun h (y, c, n))

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]
  {M' : Type*} [AddCommGroup M'] [Module k M'] [Module (IntegralFormBaseChange D k) M']
  [IsScalarTower k (IntegralFormBaseChange D k) M'] [DecidableEq X]

omit [DecidableEq X] in
/-- If a family `w` satisfies the weight laws, then `w μ` lies in the joint eigenspace of the toral
binomials `[K_y; c choose n]` with eigenvalues `[⟨μ, y⟩ + c choose n]_q`. -/
theorem SatisfiesWeightLaws.le_iInf_eigenspace {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) (μ : X) :
    w μ ≤ ⨅ t : Y × ℤ × ℕ, Module.End.eigenspace
      (DistribSMul.toLinearMap k M (specializedToralBinomial D k t.1 t.2.1 t.2.2))
      (algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial (D.pairing μ t.1 + t.2.1) t.2.2)) :=
  fun _ hm => (Submodule.mem_iInf _).mpr fun t =>
    Module.End.mem_eigenspace_iff.mpr (h.toralBinomial_smul hm t.1 t.2.1 t.2.2)

/-- In a type-1 module, the weight space `M_μ` is the joint eigenspace of the toral binomials
`[K_y; c choose n]` with eigenvalues `[⟨μ, y⟩ + c choose n]_q`. -/
theorem SatisfiesWeightLaws.mem_piece_iff {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) {μ : X} {m : M} :
    m ∈ G.piece μ ↔ ∀ (y : Y) (c : ℤ) (n : ℕ), specializedToralBinomial D k y c n • m =
      algebraMap ℤ[T;T⁻¹] k (signedLaurentQuantumBinomial (D.pairing μ y + c) n) • m := by
  rw [← iInf_eigenspace_eq_of_iSup_eq_top _ h.le_iInf_eigenspace
    G.isInternal.submodule_iSup_eq_top (toralBinomial_eigenvalue_injective D k) μ,
    Submodule.mem_iInf]
  simp only [Module.End.mem_eigenspace_iff, DistribSMul.toLinearMap_apply, Prod.forall]

/-- The pieces of the grading of a type-1 module are its toral weight spaces. -/
theorem SatisfiesWeightLaws.piece_eq_toralWeightSpace {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) :
    G.piece = toralWeightSpace D k M := by
  refine ((iSupIndep_toralWeightSpace D k M).le_iff_eq_of_iSup_eq_top
    G.isInternal.submodule_iSup_eq_top).mp fun μ m hm =>
      mem_toralWeightSpace.mpr ⟨fun y => ?_, h.toralBinomial_smul hm⟩
  rw [h.k_smul hm, algebraMap_T_eq_laurentParameter_zpow]

/-- A type-1 module is the sum of its toral weight spaces. -/
theorem IsTypeOne.iSup_toralWeightSpace_eq_top (h : IsTypeOne D k M) :
    ⨆ μ, toralWeightSpace D k M μ = ⊤ := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.mp h
  rw [← hG.piece_eq_toralWeightSpace]
  exact G.isInternal.submodule_iSup_eq_top

omit [DecidableEq X] in
variable (D k M) in
/-- The toral weight spaces of every `U_k`-module satisfy the weight laws. -/
theorem satisfiesWeightLaws_toralWeightSpace :
    SatisfiesWeightLaws D M (toralWeightSpace D k M) := by
  classical
  constructor
  · intro μ m hm y
    rw [(mem_toralWeightSpace.mp hm).1, algebraMap_T_eq_laurentParameter_zpow]
  · exact fun hm => (mem_toralWeightSpace.mp hm).2
  · intro μ m hm i n
    rw [specializedSimpleToralBinomial_smul_of_mem_toralWeightSpace hm, algebraMap_laurentEval_T]
  · exact fun hm i r =>
      smul_mem_toralWeightSpace (specializedDividedE_mem_specializedGrading i r) hm
  · intro μ m hm i r
    rw [sub_eq_add_neg]
    exact smul_mem_toralWeightSpace (specializedDividedF_mem_specializedGrading i r) hm

/-- **A `U_k`-module is type-1 exactly when it is the sum of its toral weight spaces.** -/
theorem isTypeOne_iff_iSup_toralWeightSpace_eq_top :
    IsTypeOne D k M ↔ ⨆ μ, toralWeightSpace D k M μ = ⊤ :=
  ⟨IsTypeOne.iSup_toralWeightSpace_eq_top, fun h => SatisfiesWeightLaws.isTypeOne
    (G := ⟨_, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_toralWeightSpace D k M) h⟩) (satisfiesWeightLaws_toralWeightSpace D k M)⟩

/-- Every `U_k`-submodule of a type-1 module is homogeneous: it contains the weight components of
its elements. -/
theorem SatisfiesWeightLaws.isHomogeneous_submodule {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) (N : Submodule (IntegralFormBaseChange D k) M) :
    DirectSum.SetLike.IsHomogeneous G.piece N := by
  classical
  intro μ m hm
  by_cases hμ : μ ∈ (DirectSum.decompose G.piece m).support
  · refine Submodule.mem_of_sum_mem_iInf_eigenspace (N.restrictScalars k)
      (v := fun ν => (DirectSum.decompose G.piece m ν : M)) ?_
      (toralBinomial_eigenvalue_injective D k).injOn
      (fun ν _ => h.le_iInf_eigenspace ν (SetLike.coe_mem _)) ?_ hμ
    · exact fun t x hx => N.smul_mem _ hx
    · rw [DirectSum.sum_support_decompose]
      exact hm
  · rw [DFinsupp.notMem_support_iff.mp hμ]
    exact N.zero_mem

/-- A `U_k`-module carries at most one type-1 grading. -/
theorem SatisfiesWeightLaws.unique {G H : InternalGrading k M X}
    (hG : SatisfiesWeightLaws D M G.piece) (hH : SatisfiesWeightLaws D M H.piece) : G = H :=
  InternalGrading.ext fun _ => Submodule.ext fun _ => hG.mem_piece_iff.trans hH.mem_piece_iff.symm

/-- A `U_k`-linear map from a module with a family `w` satisfying the weight laws to a type-1
module maps `w μ` into `M'_μ`. In particular it maps `M_μ` into `M'_μ` when `M` is type-1. -/
theorem SatisfiesWeightLaws.map_mem_piece {w : X → Submodule k M} {H : InternalGrading k M' X}
    (hG : SatisfiesWeightLaws D M w) (hH : SatisfiesWeightLaws D M' H.piece)
    (g : M →ₗ[IntegralFormBaseChange D k] M') {μ : X} {m : M} (hm : m ∈ w μ) :
    g m ∈ H.piece μ :=
  hH.mem_piece_iff.mpr ((hG.map g).toralBinomial_smul (μ := μ)
    (Submodule.mem_map_of_mem (f := g.restrictScalars k) hm))

/-- A `U_k`-linear map from a module with a family `w` satisfying the weight laws to a type-1
module is homogeneous of degree `0`. -/
theorem SatisfiesWeightLaws.isHomogeneous {w : X → Submodule k M} {H : InternalGrading k M' X}
    (hG : SatisfiesWeightLaws D M w) (hH : SatisfiesWeightLaws D M' H.piece)
    (g : M →ₗ[IntegralFormBaseChange D k] M') :
    LinearMap.IsHomogeneous (g.restrictScalars k) w H.piece 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hm => by
    rw [add_zero]
    exact hG.map_mem_piece hH g hm

/-! ### Submodules and quotients of type-1 modules -/

/-- A `U_k`-submodule of a type-1 module is type-1. -/
theorem IsTypeOne.submodule (h : IsTypeOne D k M)
    (N : Submodule (IntegralFormBaseChange D k) M) : IsTypeOne D k N := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.1 h
  exact (hG.submodule N (hG.isHomogeneous_submodule N)).isTypeOne

/-- A quotient of a type-1 module by a `U_k`-submodule is type-1. -/
theorem IsTypeOne.quotient (h : IsTypeOne D k M)
    (N : Submodule (IntegralFormBaseChange D k) M) : IsTypeOne D k (M ⧸ N) := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.1 h
  exact (hG.quotient N (hG.isHomogeneous_submodule N)).isTypeOne

/-- A module with an injective `U_k`-linear map to a type-1 module is type-1. -/
theorem IsTypeOne.of_injective (h : IsTypeOne D k M)
    (g : M' →ₗ[IntegralFormBaseChange D k] M) (hg : Function.Injective g) :
    IsTypeOne D k M' :=
  (h.submodule (LinearMap.range g)).of_linearEquiv (LinearEquiv.ofInjective g hg).symm

/-- A module with a surjective `U_k`-linear map from a type-1 module is type-1. -/
theorem IsTypeOne.of_surjective (h : IsTypeOne D k M)
    (g : M →ₗ[IntegralFormBaseChange D k] M') (hg : Function.Surjective g) :
    IsTypeOne D k M' :=
  (h.quotient (LinearMap.ker g)).of_linearEquiv (g.quotKerEquivOfSurjective hg)

end QuantizedEnvelopingAlgebra

end TauCeti
