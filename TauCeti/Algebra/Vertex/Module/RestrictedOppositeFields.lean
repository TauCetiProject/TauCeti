/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.WeightShift
public import TauCeti.Algebra.Vertex.Comparison.Fields
import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Restricted opposite fields on native weight spaces

The opposite coefficient of a state of integer weight d uses original mode
2d−n−2−j on L(1)^j u. Its original weight shift is n+1−d; transposition
therefore shifts the restricted dual by d−n−1.

Sources: Huang–Lepowsky–Zhang I, arXiv:1012.4193, Proposition 2.19,
equations (2.59), (2.60), (2.85), (2.99), (2.101); Popov and Rastelli
with Claude, Vertex Operator Algebras in Lean, release v1.1, §12.7,
Definition 12.29, pages 598–599. The native integration retains Fedor
Popov's Apache-2.0 attribution and Leonardo Rastelli's mathematical contribution.
The coefficient family is restricted and transposed directly into actual native weight
spaces, then extended over finite supports of both states and dual vectors. Depth one gives
ordinary weights; maximal generalized weights use depth ⊤. Exhaustion is used only by the
canonical pairing on every original module vector. No finite-dimension hypothesis enters
regularity or the vacuum identity.

Maintained formal sources (revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1):
* https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Contragredient/Modules/ContragredientAction.lean
* https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Contragredient/Modules/ContragredientJacobi.lean

Tau Ceti integration aided by Muse Spark and Codex. The contribution is aided by Muse Spark,
Codex, and Claude; the Claude credit is retained from the maintained source and textbook.
-/

public section

noncomputable section

open scoped VertexOperator BigOperators

namespace TauCeti.RestrictedOppositeFields

universe u v

section WeightTransport

variable {K : Type*} [Field K] [CharZero K]
  {V M : Type*} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
  (A : VertexOperatorAlgebraAxioms K V) (B : A.WeakModule M)

/-- Each summand in the opposite coefficient shifts weights by `n + 1 - d`,
independently of the descendant index, and preserves every fixed generalized depth. -/
theorem oppositeSummand_mapsTo_genEigenspace {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (n : ℤ) (j : ℕ) (h : K) (k : ℕ∞) :
    Set.MapsTo ((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - (j : ℤ)]])
      ((B.L 0).genEigenspace h k)
      ((B.L 0).genEigenspace (h + (n + 1 - d : ℤ)) k) := by
  have hp := ((A.hasWeight_field A.conformalVector_mem_grading_two).isHomogeneous 2).pow j
  have hd : (A.L 1 ^ j) u ∈ A.grading (d - (j : ℤ)) := by
    simpa only [A.L_def, show (1 : ℤ) + 1 = 2 by rfl,
      (show d + j • (2 - 2 - 1 : ℤ) = d - (j : ℤ) by simp [sub_eq_add_neg])] using hp.map_mem hu
  have hs := B.mode_mapsTo_genEigenspace hd (2 * d - n - 2 - (j : ℤ)) h k
  simpa only [show (d - (j : ℤ)) - (2 * d - n - 2 - (j : ℤ)) - 1 =
    n + 1 - d by ring] using hs

/-- Every finite opposite coefficient preserves the generalized depth and has shift
`n + 1 - d`; the cutoff is arbitrary and exhaustion is not required. -/
theorem oppositeCoefficient_mem_genEigenspace {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (n : ℤ) (J : ℕ) {h : K} {k : ℕ∞} {x : M} (hx : x ∈ (B.L 0).genEigenspace h k) :
    (-1 : K) ^ d • ∑ j ∈ Finset.range J, ((j.factorial : K)⁻¹) •
      ((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - (j : ℤ)]]) x ∈
        (B.L 0).genEigenspace (h + (n + 1 - d : ℤ)) k := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (oppositeSummand_mapsTo_genEigenspace A B hu n j h k hx)

end WeightTransport

variable {K : Type*} [Field K] [CharZero K]
  {V : Type u} {M : Type v} [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M]
  (A : VertexOperatorAlgebraAxioms K V) (B : A.WeakModule M)

local instance : DecidableEq K := Classical.decEq K

private def finiteCoefficient (d n : ℤ) : V →ₗ[K] Module.End K M :=
  (-1 : K) ^ d • ∑ j ∈ Finset.range ((d - A.grading_bounded_below.choose).toNat + 1),
    ((j.factorial : K)⁻¹) •
      ((LinearMap.proj (2 * d - n - 2 - (j : ℤ))).comp
        (VertexOperator.ncoeff.comp B.field)).comp (A.L 1 ^ j)

private theorem finiteCoefficient_apply (d n : ℤ) (u : V) (x : M) :
    finiteCoefficient A B d n u x =
      (-1 : K) ^ d • ∑ j ∈ Finset.range ((d - A.grading_bounded_below.choose).toNat + 1),
        ((j.factorial : K)⁻¹) •
          ((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - (j : ℤ)]]) x := by
  simp only [finiteCoefficient, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, VertexOperator.ncoeff_apply]

private theorem finiteCoefficient_apply_of_cutoff {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (n : ℤ) (J : ℕ)
    (hJ : ∀ j : ℕ, J ≤ j → (A.L 1 ^ j) u = 0) (x : M) :
    finiteCoefficient A B d n u x =
      (-1 : K) ^ d • ∑ j ∈ Finset.range J,
        ((j.factorial : K)⁻¹) •
          ((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - (j : ℤ)]]) x := by
  rw [finiteCoefficient_apply]
  congr 1
  apply Finset.sum_congr_of_eq_on_inter
  · intro j _ hnot
    have hj : J ≤ j := by simpa only [Finset.mem_range, not_lt] using hnot
    simp only [hJ j hj, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
  · intro j _ hnot
    have hj : (d - A.grading_bounded_below.choose).toNat + 1 ≤ j := by
      simpa only [Finset.mem_range, not_lt] using hnot
    rw [A.L_one_pow_apply_eq_zero_of_lower_bound A.grading_bounded_below.choose
      A.grading_bounded_below.choose_spec hu j hj]
    simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
  · intro j _ _
    rfl

private theorem finiteCoefficient_mapsTo (k : ℕ∞) (d n : ℤ) (u : A.grading d) (h : K) :
    Set.MapsTo (finiteCoefficient A B d n u) ((B.L 0).genEigenspace h k)
      ((B.L 0).genEigenspace (h + (n + 1 - d : ℤ)) k) := by
  intro x hx
  rw [finiteCoefficient_apply]
  exact oppositeCoefficient_mem_genEigenspace A B u.property n
    ((d - A.grading_bounded_below.choose).toNat + 1) hx

private def restrictedCoefficientFamily (k : ℕ∞) (d n : ℤ) (h : K) :
    A.grading d →ₗ[K] ((B.L 0).genEigenspace ((h + (d - n - 1 : ℤ))) k →ₗ[K]
      (B.L 0).genEigenspace h k) :=
  ((finiteCoefficient A B d n).domRestrict₁₂ (A.grading d)
    ((B.L 0).genEigenspace ((h + (d - n - 1 : ℤ))) k)).codRestrict₂
      ((B.L 0).genEigenspace h k).subtype (Submodule.injective_subtype _) fun u x => by
        rw [Submodule.range_subtype]
        have he : (h + (d - n - 1 : ℤ)) + (n + 1 - d : ℤ) = h := by
          push_cast
          ring
        simpa only [LinearMap.domRestrict₁₂_apply, he, SetLike.mem_coe] using
          finiteCoefficient_mapsTo A B k d n u ((h + (d - n - 1 : ℤ))) x.property

private theorem restrictedCoefficientFamily_apply (k : ℕ∞) (d n : ℤ) (h : K)
    (u : A.grading d) (x : (B.L 0).genEigenspace ((h + (d - n - 1 : ℤ))) k) :
    (restrictedCoefficientFamily A B k d n h u x : M) =
      finiteCoefficient A B d n u x := by
  rw [← Submodule.subtype_apply, restrictedCoefficientFamily,
    LinearMap.codRestrict₂_apply, LinearMap.domRestrict₁₂_apply]

private def dualHomogeneousFamily (k : ℕ∞) (d n : ℤ) :
    A.grading d →ₗ[K] Module.End K
      (DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))) :=
  (DFinsupp.lsum K).toLinearMap.comp (LinearMap.pi fun h =>
    ((Module.Dual.transpose.comp (restrictedCoefficientFamily A B k d n h)).compr₂
      (DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))
        ((h + (d - n - 1 : ℤ))))))

private theorem dualHomogeneous_lof (k : ℕ∞) (d n : ℤ) (u : A.grading d)
    (h : K) (g : Module.Dual K ((B.L 0).genEigenspace h k)) :
    dualHomogeneousFamily A B k d n u
      (DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) h g) =
      DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))
        ((h + (d - n - 1 : ℤ))) ((restrictedCoefficientFamily A B k d n h u).dualMap g) := by
  classical
  let F := (LinearMap.pi fun q : K =>
    ((Module.Dual.transpose.comp (restrictedCoefficientFamily A B k d n q)).compr₂
      (DirectSum.lof K K (fun q : K => Module.Dual K ((B.L 0).genEigenspace q k))
        (q + (d - n - 1 : ℤ))))) u
  simpa only [dualHomogeneousFamily, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    F, ← DirectSum.single_eq_lof, LinearMap.pi_apply, LinearMap.compr₂_apply,
    LinearMap.dualMap_def] using DFinsupp.lsum_single K F h g

private theorem dualHomogeneous_lof_eq_zero (k : ℕ∞) (d n : ℤ) (u : A.grading d)
    (h : K) (g : Module.Dual K ((B.L 0).genEigenspace h k))
    (hb : (fun h : K => (B.L 0).genEigenspace h k) ((h + (d - n - 1 : ℤ))) = ⊥) :
    dualHomogeneousFamily A B k d n u (DirectSum.lof K K (fun h : K => Module.Dual K ((B.L
      0).genEigenspace h k)) h g) = 0 := by
  rw [dualHomogeneous_lof]
  have : Subsingleton ((fun h : K => (B.L 0).genEigenspace h k) ((h + (d - n - 1 : ℤ)))) := by
    rw [hb]
    infer_instance
  have hz : (restrictedCoefficientFamily A B k d n h u).dualMap g = 0 :=
    Subsingleton.elim _ _
  rw [hz, map_zero]

private theorem dualHomogeneous_regular (k : ℕ∞)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    (d : ℤ) (u : A.grading d) (f : DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace
      h k))) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → dualHomogeneousFamily A B k d n u f = 0 := by
  classical
  refine DirectSum.induction_on f ?_ ?_ ?_
  · exact ⟨0, fun n _ => map_zero _⟩
  · intro h g
    obtain ⟨b, hbot⟩ := hb h
    refine ⟨d - b, fun n hn => ?_⟩
    rw [← DirectSum.lof_eq_of K]
    exact dualHomogeneous_lof_eq_zero A B k d n u h g (hbot _ (by omega))
  · rintro f g ⟨Nf, hf⟩ ⟨Ng, hg⟩
    refine ⟨max Nf Ng, fun n hn => ?_⟩
    rw [map_add, hf n (le_trans (le_max_left _ _) hn),
      hg n (le_trans (le_max_right _ _) hn), add_zero]

private def dualMode (k : ℕ∞) (n : ℤ) :
    V →ₗ[K] Module.End K (DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))) :=
  let := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  DirectSum.homogeneousExtend A.grading fun d => dualHomogeneousFamily A B k d n

private theorem dualMode_homogeneous (k : ℕ∞) (n : ℤ) {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) :
    dualMode A B k n u = dualHomogeneousFamily A B k d n ⟨u, hu⟩ := by
  let := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  exact DirectSum.homogeneousExtend_of_mem A.grading _ hu

private theorem dualMode_regular (k : ℕ∞)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    (u : V) (f : DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → dualMode A B k n u f = 0 := by
  classical
  refine A.isInternal_grading.induction
    (motive := fun u => ∃ N : ℤ, ∀ n : ℤ, N ≤ n → dualMode A B k n u f = 0)
    ?_ ?_ ?_ u
  · intro d u hu
    obtain ⟨N, hN⟩ := dualHomogeneous_regular A B k hb d ⟨u, hu⟩ f
    refine ⟨N, fun n hn => ?_⟩
    rw [dualMode_homogeneous A B k n hu]
    exact hN n hn
  · exact ⟨0, fun n _ => by simp only [map_zero, LinearMap.zero_apply]⟩
  · rintro u v ⟨Nu, hu⟩ ⟨Nv, hv⟩
    refine ⟨max Nu Nv, fun n hn => ?_⟩
    rw [map_add, LinearMap.add_apply, hu n (le_trans (le_max_left _ _) hn),
      hv n (le_trans (le_max_right _ _) hn), add_zero]

private def coefficients (k : ℕ∞) :
    VertexCoefficientComparison.StateCoefficients K V (DirectSum K ((fun h : K => Module.Dual K
      ((B.L 0).genEigenspace h k)))) :=
  LinearMap.pi fun j => dualMode A B k (-j - 1)

private theorem coefficients_apply (k : ℕ∞) (u : V) (n : ℤ) :
    coefficients A B k u (-n - 1) = dualMode A B k n u := by
  simp only [coefficients, LinearMap.pi_apply,
    show -(-n - 1) - 1 = n by omega]

private theorem coefficients_regular (k : ℕ∞)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥) :
    VertexCoefficientComparison.IsRegular (coefficients A B k) := by
  rw [VertexCoefficientComparison.isRegular_iff]
  intro u f
  obtain ⟨N, hN⟩ := dualMode_regular A B k hb u f
  refine ⟨N, fun n hn => ?_⟩
  rw [coefficients_apply]
  exact hN n hn

/-- The actual regular field on the restricted dual of native generalized weight spaces.
Only per-integer-coset lower truncation is used; field construction requires no exhaustion. -/
def fields (k : ℕ∞)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥) :
    V →ₗ[K] VertexOperator K (DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h
      k))) :=
  VertexCoefficientComparison.toNativeFields (coefficients A B k)
    (coefficients_regular A B k hb)

private theorem fields_ncoeff (k : ℕ∞)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    (u : V) (n : ℤ) : (fields A B k hb u)[[n]] = dualMode A B k n u := by
  rw [fields, VertexCoefficientComparison.ncoeff_toNativeFields]
  rw [coefficients_apply]

/-- A homogeneous dual summand is sent to the shifted summand, with the functional
computed on every vector of that shifted generalized weight space. Exhaustion is not used. -/
theorem fields_ncoeff_lof (k : ℕ∞)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (J : ℕ)
    (hJ : ∀ j : ℕ, J ≤ j → (A.L 1 ^ j) u = 0)
    (h : K) (g : Module.Dual K ((B.L 0).genEigenspace h k)) :
    ∃ φ : Module.Dual K ((B.L 0).genEigenspace (h + (d - n - 1 : ℤ)) k),
      (((fields A B k hb u)[[n]])
        (DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) h g)) =
          DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))
            (h + (d - n - 1 : ℤ)) φ ∧
      ∀ x : (B.L 0).genEigenspace (h + (d - n - 1 : ℤ)) k,
        φ x = g ⟨(-1 : K) ^ d •
          ∑ j ∈ Finset.range J,
            ((j.factorial : K)⁻¹) •
              ((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - (j : ℤ)]]) (x : M), by
          have he : (h + (d - n - 1 : ℤ)) + (n + 1 - d : ℤ) = h := by
            push_cast
            ring
          simpa only [he] using oppositeCoefficient_mem_genEigenspace A B hu n
            J x.property⟩ := by
  refine ⟨(restrictedCoefficientFamily A B k d n h ⟨u, hu⟩).dualMap g, ?_, ?_⟩
  · simp only [fields_ncoeff, dualMode_homogeneous A B k n hu,
      dualHomogeneous_lof]
  · intro x
    rw [LinearMap.dualMap_apply]
    congr 1
    apply Subtype.ext
    rw [restrictedCoefficientFamily_apply, finiteCoefficient_apply_of_cutoff A B hu n J hJ]

/-- The occupied summand's own per-coset cutoff kills every sufficiently large mode. -/
theorem fields_ncoeff_lof_eq_zero_of_cutoff (k : ℕ∞)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ)
    (h : K) (g : Module.Dual K ((B.L 0).genEigenspace h k)) (b : ℤ)
    (hcut : ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    (hn : d - b ≤ n) :
    (((fields A B k hb u)[[n]]) (DirectSum.lof K K (fun h : K => Module.Dual K ((B.L
      0).genEigenspace h k)) h g)) = 0 := by
  rw [fields_ncoeff, dualMode_homogeneous A B k n hu]
  exact dualHomogeneous_lof_eq_zero A B k d n ⟨u, hu⟩ h g (hcut _ (by omega))

/-- Canonical evaluation of the restricted dual on the original module.
Exhaustion identifies the module with the internal direct sum of its generalized weights. -/
def evaluation (k : ℕ∞) (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤) :
    DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) →ₗ[K]
      Module.Dual K M :=
  let := DirectSum.IsInternal.chooseDecomposition (fun h : K => (B.L 0).genEigenspace h k)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((B.L 0).independent_genEigenspace k) hc)
  DirectSum.toModule K K (Module.Dual K M) fun h =>
    (homogeneousProj (fun h : K => (B.L 0).genEigenspace h k) h).dualMap

/-- Evaluation on a single dual summand uses the corresponding native projection. -/
theorem evaluation_lof (k : ℕ∞) (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤)
    (h : K) (g : Module.Dual K ((B.L 0).genEigenspace h k)) (x : M) :
    evaluation A B k hc
      (DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) h g) x =
      let := DirectSum.IsInternal.chooseDecomposition (fun h : K => (B.L 0).genEigenspace h k)
        (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          ((B.L 0).independent_genEigenspace k) hc)
      g (homogeneousProj (fun h : K => (B.L 0).genEigenspace h k) h x) := by
  simp only [evaluation, DirectSum.toModule_lof, LinearMap.dualMap_apply]

/-- A dual summand evaluates directly on a vector of its own generalized weight. -/
theorem evaluation_lof_of_mem (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤)
    (h : K) (g : Module.Dual K ((B.L 0).genEigenspace h k)) {x : M}
    (hx : x ∈ (B.L 0).genEigenspace h k) :
    evaluation A B k hc
      (DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) h g) x =
      g ⟨x, hx⟩ := by
  let := DirectSum.IsInternal.chooseDecomposition (fun h : K => (B.L 0).genEigenspace h k)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((B.L 0).independent_genEigenspace k) hc)
  rw [evaluation_lof]
  dsimp only
  rw [homogeneousProj_apply_of_mem (fun h : K => (B.L 0).genEigenspace h k) hx]

/-- A dual summand annihilates vectors in a different generalized weight space. -/
theorem evaluation_lof_of_mem_ne (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤)
    (h : K) (g : Module.Dual K ((B.L 0).genEigenspace h k)) {q : K} {x : M}
    (hx : x ∈ (B.L 0).genEigenspace q k) (hqh : q ≠ h) :
    evaluation A B k hc
      (DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) h g) x =
      0 := by
  let := DirectSum.IsInternal.chooseDecomposition (fun h : K => (B.L 0).genEigenspace h k)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((B.L 0).independent_genEigenspace k) hc)
  rw [evaluation_lof]
  dsimp only
  rw [homogeneousProj_apply_of_mem_ne (fun h : K => (B.L 0).genEigenspace h k) hx hqh, map_zero]

/-- On a weight vector, evaluation reads the corresponding actual restricted-dual component. -/
theorem evaluation_apply_of_mem (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤)
    (f : DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)))
    {h : K} {x : M} (hx : x ∈ (B.L 0).genEigenspace h k) :
    evaluation A B k hc f x = f h ⟨x, hx⟩ := by
  refine DirectSum.induction_on f ?_ ?_ ?_
  · simp only [map_zero, LinearMap.zero_apply, DirectSum.zero_apply]
  · intro q g
    rw [← DirectSum.lof_eq_of K]
    by_cases hqh : q = h
    · subst q
      rw [evaluation_lof_of_mem A B k hc h g hx, ← DirectSum.single_eq_lof,
        DFinsupp.single_eq_same]
    · rw [evaluation_lof_of_mem_ne A B k hc q g hx (Ne.symm hqh),
        ← DirectSum.single_eq_lof, DFinsupp.single_eq_of_ne (Ne.symm hqh), LinearMap.zero_apply]
  · intro f g hf hg
    rw [map_add, LinearMap.add_apply, hf, hg, DirectSum.add_apply, LinearMap.add_apply]

/-- Pairing with every original module vector separates restricted-dual vectors. -/
theorem evaluation_injective (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤) :
    Function.Injective (evaluation A B k hc) := by
  intro f g hfg
  apply DFinsupp.ext
  intro h
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun hfg (x : M)
  simpa only [evaluation_apply_of_mem A B k hc f x.property,
    evaluation_apply_of_mem A B k hc g x.property] using he

private theorem dualHomogeneous_pairing_lof (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤) (d n : ℤ) (u : A.grading d)
    (h : K) (g : Module.Dual K ((B.L 0).genEigenspace h k)) (x : M) :
    evaluation A B k hc
      (dualHomogeneousFamily A B k d n u (DirectSum.lof K K
        (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) h g)) x =
      evaluation A B k hc (DirectSum.lof K K
        (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) h g)
        (finiteCoefficient A B d n u x) := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition (fun h : K => (B.L 0).genEigenspace h k)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((B.L 0).independent_genEigenspace k) hc)
  rw [dualHomogeneous_lof, evaluation_lof, evaluation_lof, LinearMap.dualMap_apply]
  apply congrArg g
  apply Subtype.ext
  rw [restrictedCoefficientFamily_apply, homogeneousProj_apply, homogeneousProj_apply]
  have he : (h + (d - n - 1 : ℤ)) + (n + 1 - d : ℤ) = h := by
    push_cast
    ring
  have hp := DirectSum.map_decompose_shift (fun h : K => (B.L 0).genEigenspace h k)
    (fun h : K => (B.L 0).genEigenspace h k)
    (finiteCoefficient A B d n u).toAddMonoidHom (fun q : K => q + (n + 1 - d : ℤ))
    (fun _ _ he => add_right_cancel he)
    (fun q y hy => finiteCoefficient_mapsTo A B k d n u q hy)
    ((h + (d - n - 1 : ℤ))) x
  exact hp.trans (congrArg (fun q : K =>
    (DirectSum.decompose (fun h : K => (B.L 0).genEigenspace h k)
      (finiteCoefficient A B d n u x) q : M)) he)

private theorem dualHomogeneous_pairing (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤) (d n : ℤ) (u : A.grading d)
    (f : DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))) (x : M) :
    evaluation A B k hc (dualHomogeneousFamily A B k d n u f) x =
      evaluation A B k hc f (finiteCoefficient A B d n u x) := by
  classical
  refine DirectSum.induction_on f ?_ ?_ ?_
  · simp only [map_zero, LinearMap.zero_apply]
  · intro h g
    exact dualHomogeneous_pairing_lof A B k hc d n u h g x
  · intro f g hf hg
    simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hf hg


private theorem restrictedCoefficientFamily_vacuum (k : ℕ∞) (n : ℤ) (h : K)
    (x : (fun h : K => (B.L 0).genEigenspace h k) ((h + (0 - n - 1 : ℤ)))) :
    (restrictedCoefficientFamily A B k 0 n h
      ⟨A.vacuum, A.vacuum_mem_grading_zero⟩ x : M) =
        if n = -1 then (x : M) else 0 := by
  rw [restrictedCoefficientFamily_apply, finiteCoefficient_apply]
  simp only [zpow_zero, one_smul]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      pow_zero, one_apply_eq_self, Nat.cast_zero]
    rw [B.ncoeff_field_vacuum]
    by_cases hn : n = -1
    · subst n
      norm_num
    · simp only [ite_eq_right hn, LinearMap.zero_apply,
        ite_eq_right (show (2 * 0 - n - 2 - 0 : ℤ) ≠ -1 by omega)]
  · intro j _ hne
    have hnil : (A.L 1 ^ j) A.vacuum = 0 := by
      cases j with
      | zero => exact (hne rfl).elim
      | succ j =>
        have hv : A.L 1 A.vacuum = 0 := by
          simpa only [A.L_def, show (1 : ℤ) + 1 = 2 by rfl] using
            A.ncoeff_field_apply_vacuum_of_nonneg A.conformalVector 2 (by norm_num)
        simp only [pow_succ, mul_apply_eq_comp, hv, map_zero]
    rw [hnil, map_zero]
    simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- The native restricted-dual field has the vacuum identity on every dual vector. -/
@[simp] theorem fields_vacuum (k : ℕ∞)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥) :
    fields A B k hb A.vacuum =
      VertexOperator.idField (R := K) (V := DirectSum K (fun h : K => Module.Dual K ((B.L
        0).genEigenspace h k))) := by
  apply VertexOperator.ext_ncoeff
  intro n
  rw [fields_ncoeff, VertexOperator.ncoeff_idField,
    dualMode_homogeneous A B k n A.vacuum_mem_grading_zero]
  apply DirectSum.linearMap_ext K
  intro h
  apply LinearMap.ext
  intro g
  rw [LinearMap.comp_apply, dualHomogeneous_lof]
  by_cases hn : n = -1
  · subst n
    norm_num
    have hl : ∀ (q : K) (T : ((B.L 0).genEigenspace q k) →ₗ[K] ((B.L 0).genEigenspace h k)),
        q = h → (∀ x, (T x : M) = x) →
        DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) q (T.dualMap
          g) =
          DirectSum.lof K K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)) h g := by
      intro q T hq hT
      subst q
      congr 1
      apply LinearMap.ext
      intro x
      simp only [LinearMap.dualMap_apply]
      congr 1
      exact Subtype.ext (hT x)
    apply hl ((h + (0 - (-1) - 1 : ℤ)))
      (restrictedCoefficientFamily A B k 0 (-1) h ⟨A.vacuum, A.vacuum_mem_grading_zero⟩)
    · simp
    · intro x
      rw [restrictedCoefficientFamily_vacuum]
      simp
  · have hz : (restrictedCoefficientFamily A B k 0 n h
        ⟨A.vacuum, A.vacuum_mem_grading_zero⟩).dualMap g = 0 := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.dualMap_apply, LinearMap.zero_apply]
      have hzero : restrictedCoefficientFamily A B k 0 n h
          ⟨A.vacuum, A.vacuum_mem_grading_zero⟩ x = 0 := by
        apply Subtype.ext
        rw [restrictedCoefficientFamily_vacuum, ite_eq_right hn]
        simpa only [Submodule.subtype_apply] using (((B.L 0).genEigenspace h
          k)).subtype.map_zero.symm
      rw [hzero, map_zero]
    simp only [ite_eq_right hn, LinearMap.comp_apply, LinearMap.zero_apply, hz, map_zero]

/-- Pairing with a supplied nilpotence cutoff `J`: all descendants indexed at least
`J` vanish, and the sum runs over `j < J`. No global bound on module weights is required. -/
theorem fields_pairing_cutoff (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ) (J : ℕ)
    (hJ : ∀ j : ℕ, J ≤ j → (A.L 1 ^ j) u = 0)
    (f : DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))) (x : M) :
    evaluation A B k hc (((fields A B k hb u)[[n]]) f) x =
      (-1 : K) ^ d • ∑ j ∈ Finset.range J,
        ((j.factorial : K)⁻¹) • evaluation A B k hc f
          (((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - (j : ℤ)]]) x) := by
  classical
  rw [fields_ncoeff, dualMode_homogeneous A B k n hu,
    dualHomogeneous_pairing A B k hc,
    finiteCoefficient_apply_of_cutoff A B hu n J hJ, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]

/-- A state-grading lower bound supplies the homogeneous all-vector pairing, including negative
state weights. Exhaustion is needed only for evaluation on every original module vector. -/
theorem fields_pairing_of_lower_bound (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    (b : ℤ) (hV : ∀ i : ℤ, i < b → A.grading i = ⊥)
    {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ)
    (f : DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k))) (x : M) :
    evaluation A B k hc (((fields A B k hb u)[[n]]) f) x =
      (-1 : K) ^ d • ∑ j ∈ Finset.range ((d - b).toNat + 1),
        ((j.factorial : K)⁻¹) • evaluation A B k hc f
          (((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - (j : ℤ)]]) x) := by
  exact fields_pairing_cutoff A B k hc hb hu n ((d - b).toNat + 1)
    (fun j hj => A.L_one_pow_apply_eq_zero_of_lower_bound b hV hu j hj) f x

/-- Every state's pairing is a finite sum over its grading support and finite `L(1)` towers.
No global bound on module weights or uniform Jordan exponent is required. The global
state-grading lower bound determines the finite descendant sums. -/
theorem fields_pairing_all_states_of_lower_bound (k : ℕ∞)
    (hc : (⨆ h : K, (B.L 0).genEigenspace h k) = ⊤)
    (hb : ∀ h : K, ∃ b : ℤ, ∀ i : ℤ, i < b → (B.L 0).genEigenspace (h + i) k = ⊥)
    (b : ℤ) (hV : ∀ i : ℤ, i < b → A.grading i = ⊥)
    (u : V) (n : ℤ) (f : DirectSum K (fun h : K => Module.Dual K ((B.L 0).genEigenspace h k)))
    (x : M) :
    let := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
    evaluation A B k hc (((fields A B k hb u)[[n]]) f) x =
      ∑ d ∈ (DirectSum.decompose A.grading u).support,
        (-1 : K) ^ d • ∑ j ∈ Finset.range ((d - b).toNat + 1),
          ((j.factorial : K)⁻¹) • evaluation A B k hc f
            (((B.field ((A.L 1 ^ j) (DirectSum.decompose A.grading u d : V)))
              [[2 * d - n - 2 - (j : ℤ)]]) x) := by
  classical
  let := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  dsimp only
  rw [fields_ncoeff]
  calc
    _ = ∑ d ∈ (DirectSum.decompose A.grading u).support,
        evaluation A B k hc (dualMode A B k n (DirectSum.decompose A.grading u d : V) f) x := by
      conv_lhs => rw [← DirectSum.sum_support_decompose A.grading u]
      simp only [map_sum, LinearMap.sum_apply]
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      simpa only [fields_ncoeff] using fields_pairing_of_lower_bound A B k hc hb b hV
        (DirectSum.decompose A.grading u d).property n f x


end TauCeti.RestrictedOppositeFields
