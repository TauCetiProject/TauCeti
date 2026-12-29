/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Module.GradedModule.Coarsen
import TauCeti.Algebra.Module.Submodule.RestrictScalars
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Space

/-!
# Degrees of weights that vanish on the roots

Let `D` be a Cartan datum with weight lattice `X`, let `R` be a commutative `ℤ[v, v⁻¹]`-algebra, and
let `U_R` be the specialized integral form of the quantized enveloping algebra. Let `f : X → T` be a
homomorphism to an abelian group that vanishes on the simple roots. Elements of `U_R` shift weights
by integral combinations of simple roots, so they do not change `f` of a weight. Hence, for every
`U_R`-module `M` and every `t : T`, the sum `M_t` of the weight spaces `M_μ` with `f μ = t` is a
`U_R`-submodule. These submodules are independent, a `U_R`-linear map carries `M_t` into `M'_t`, and
`M` is their direct sum if it is the sum of its weight spaces.

For the projection of `X` onto its quotient by the root lattice (`CartanDatum.rootCoset`) this is
the decomposition of `M` by the cosets of the root lattice.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.toralDegreeSubmodule`: the submodule `M_t`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.iSupIndep_toralDegreeSubmodule` and
  `TauCeti.QuantizedEnvelopingAlgebra.isInternal_toralDegreeSubmodule`: the `M_t` are independent,
  and `M = ⨁ M_t` if `M` is the sum of its weight spaces.
* `LinearMap.map_mem_toralDegreeSubmodule`: `U_R`-linear maps preserve the decomposition.
* `TauCeti.QuantizedEnvelopingAlgebra.map_subtype_toralWeightSpace_toralDegreeSubmodule` and
  `TauCeti.QuantizedEnvelopingAlgebra.toralWeightSpace_toralDegreeSubmodule_eq_bot`: the weight
  space `M_μ` is the weight space of `M_t` if `f μ = t`, and `M_t` has no nonzero vectors of
  weight `μ` otherwise.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_forall_eq_of_isSimpleModule`: the weights of a simple
  `U_R`-module have the same degree.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapter 31.
-/

public section

open LaurentPolynomial
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y T : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T] [DecidableEq ι]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module (IntegralFormBaseChange D R) M]
  [IsScalarTower R (IntegralFormBaseChange D R) M]
  {M' : Type*} [AddCommGroup M'] [Module R M'] [Module (IntegralFormBaseChange D R) M']
  [IsScalarTower R (IntegralFormBaseChange D R) M']

variable (R M) in
/-- Let `f` be a homomorphism from the weight lattice that vanishes on the simple roots. The sum of
the weight spaces `M_μ` with `f μ = t` is a `U_R`-submodule of `M`. -/
def toralDegreeSubmodule (f : X →+ T) (hf : ∀ i, f (D.root i) = 0) (t : T) :
    Submodule (IntegralFormBaseChange D R) M where
  toAddSubmonoid := (coarsenGrading (toralWeightSpace D R M) f t).toAddSubmonoid
  smul_mem' u m hm := by
    classical
    rw [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
      Submodule.mem_toAddSubmonoid] at hm ⊢
    -- Every homogeneous part of `U_R` maps `m` into the sum of the weight spaces of degree `t`.
    let N : Submodule R (IntegralFormBaseChange D R) :=
      (coarsenGrading (toralWeightSpace D R M) f t).comap
        ((LinearMap.toSpanSingleton (IntegralFormBaseChange D R) M m).restrictScalars R)
    have mem_N (x : IntegralFormBaseChange D R) :
        x ∈ N ↔ x • m ∈ coarsenGrading (toralWeightSpace D R M) f t := by
      rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]
    have hN : ⨆ ν, (specializedGrading D R).piece ν ≤ N :=
      iSup_le fun ν => specializedGrading_piece_le_iff.mpr fun c x _ hx => by
        have h := smul_mem_coarsenGrading
          (fun _ _ hm => one_tmul_smul_mem_toralWeightSpace (R := R) hx hm) f hm
        have hc : f (Finsupp.linearCombination ℤ D.root c) = 0 := by
          simp [Finsupp.linearCombination_apply, Finsupp.sum, hf]
        rwa [hc, add_zero, ← mem_N] at h
    rw [(specializedGrading D R).isInternal.submodule_iSup_eq_top] at hN
    exact (mem_N u).mp (hN Submodule.mem_top)

variable {f : X →+ T} (hf : ∀ i, f (D.root i) = 0)

theorem mem_toralDegreeSubmodule {t : T} {m : M} :
    m ∈ toralDegreeSubmodule R M f hf t ↔ m ∈ coarsenGrading (toralWeightSpace D R M) f t :=
  Iff.rfl

/-- As an `R`-module, `M_t` is the sum of the weight spaces `M_μ` with `f μ = t`. -/
@[simp]
theorem restrictScalars_toralDegreeSubmodule (t : T) :
    (toralDegreeSubmodule R M f hf t).restrictScalars R =
      coarsenGrading (toralWeightSpace D R M) f t := (rfl)

/-- A vector of weight `μ` lies in the submodule of degree `f μ`. -/
theorem mem_toralDegreeSubmodule_of_mem {μ : X} {m : M} (hm : m ∈ toralWeightSpace D R M μ) :
    m ∈ toralDegreeSubmodule R M f hf (f μ) :=
  mem_coarsenGrading_of_mem f hm

/-- A `U_R`-submodule contains `M_t` when it contains the weight spaces `M_μ` with `f μ = t`. -/
theorem toralDegreeSubmodule_le_iff {t : T} {N : Submodule (IntegralFormBaseChange D R) M} :
    toralDegreeSubmodule R M f hf t ≤ N ↔
      ∀ μ, f μ = t → toralWeightSpace D R M μ ≤ N.restrictScalars R :=
  coarsenGrading_le_iff (N := N.restrictScalars R)

/-- **A `U_R`-linear map carries `M_t` into `M'_t`.** -/
theorem _root_.LinearMap.map_mem_toralDegreeSubmodule (g : M →ₗ[IntegralFormBaseChange D R] M')
    {t : T} {m : M} (hm : m ∈ toralDegreeSubmodule R M f hf t) :
    g m ∈ toralDegreeSubmodule R M' f hf t := by
  have hg : LinearMap.IsHomogeneous g (toralWeightSpace D R M) (toralWeightSpace D R M') 0 :=
    LinearMap.isHomogeneous_def.mpr fun _ _ hx => by
      simpa only [add_zero] using g.map_mem_toralWeightSpace hx
  rw [mem_toralDegreeSubmodule] at hm ⊢
  simpa only [add_zero] using (hg.coarsenGrading_zero f).map_mem hm

/-- **The submodules `M_t` for different `t` are independent**, for every `U_R`-module `M`. -/
theorem iSupIndep_toralDegreeSubmodule :
    iSupIndep (toralDegreeSubmodule R M f hf) := by
  rw [← Submodule.iSupIndep_restrictScalars_iff R]
  simp only [restrictScalars_toralDegreeSubmodule]
  exact (iSupIndep_toralWeightSpace D R M).coarsenGrading f

/-- The `M_t` span `M` if the weight spaces do. -/
theorem iSup_toralDegreeSubmodule_eq_top (h : ⨆ μ, toralWeightSpace D R M μ = ⊤) :
    ⨆ t, toralDegreeSubmodule R M f hf t = ⊤ := by
  rw [← Submodule.restrictScalars_eq_top_iff R, Submodule.restrictScalars_iSup]
  simp only [restrictScalars_toralDegreeSubmodule, iSup_coarsenGrading, h]

/-- **A `U_R`-module that is the sum of its weight spaces is the direct sum of the submodules
`M_t`.** -/
theorem isInternal_toralDegreeSubmodule [DecidableEq T] (h : ⨆ μ, toralWeightSpace D R M μ = ⊤) :
    DirectSum.IsInternal (toralDegreeSubmodule R M f hf) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_toralDegreeSubmodule hf)
    (iSup_toralDegreeSubmodule_eq_top hf h)

/-- The weights of `M_t` have degree `t`. -/
theorem toralWeightSpace_toralDegreeSubmodule_eq_bot {t : T} {μ : X} (hμ : f μ ≠ t) :
    toralWeightSpace D R (toralDegreeSubmodule R M f hf t) μ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun m hm => Subtype.ext ?_
  exact Submodule.disjoint_def.mp ((iSupIndep_toralDegreeSubmodule hf).pairwiseDisjoint hμ) (m : M)
    (mem_toralDegreeSubmodule_of_mem hf
      ((toralDegreeSubmodule R M f hf t).subtype.map_mem_toralWeightSpace hm)) m.property

/-- The vectors of weight `μ` in `M_t` are those of `M` if `f μ = t`. -/
theorem map_subtype_toralWeightSpace_toralDegreeSubmodule {t : T} {μ : X} (hμ : f μ = t) :
    (toralWeightSpace D R (toralDegreeSubmodule R M f hf t) μ).map
      ((toralDegreeSubmodule R M f hf t).subtype.restrictScalars R) = toralWeightSpace D R M μ := by
  subst hμ
  ext m
  refine ⟨?_, fun hm => ⟨⟨m, mem_toralDegreeSubmodule_of_mem hf hm⟩,
    mem_toralWeightSpace_submodule_iff.mpr hm, rfl⟩⟩
  rintro ⟨m, hm, rfl⟩
  exact mem_toralWeightSpace_submodule_iff.mp hm

/-- If `M` is the sum of its weight spaces, then `M = M_t` exactly when the weights of `M` have
degree `t`. -/
theorem toralDegreeSubmodule_eq_top_iff (h : ⨆ μ, toralWeightSpace D R M μ = ⊤) {t : T} :
    toralDegreeSubmodule R M f hf t = ⊤ ↔ ∀ μ, toralWeightSpace D R M μ ≠ ⊥ → f μ = t := by
  rw [← Submodule.restrictScalars_eq_top_iff R, restrictScalars_toralDegreeSubmodule]
  refine ⟨fun ht μ hμ => (iSupIndep_toralWeightSpace D R M).mem_of_biSup_eq_top (s := f ⁻¹' {t})
    ((coarsenGrading_apply _ _ _).symm.trans ht) hμ,
    fun ht => top_le_iff.mp (h ▸ iSup_le fun μ => ?_)⟩
  by_cases hμ : toralWeightSpace D R M μ = ⊥
  · exact hμ ▸ bot_le
  · exact ht μ hμ ▸ le_coarsenGrading _ f μ

include hf in
/-- **The weights of a simple `U_R`-module have the same degree**, for a degree `f` that vanishes on
the simple roots. In particular they lie in one coset of the root lattice. -/
theorem exists_forall_eq_of_isSimpleModule [IsSimpleModule (IntegralFormBaseChange D R) M] :
    ∃ t, ∀ μ, toralWeightSpace D R M μ ≠ ⊥ → f μ = t := by
  have := IsSimpleModule.nontrivial (IntegralFormBaseChange D R) M
  have htop {μ : X} (hμ : toralWeightSpace D R M μ ≠ ⊥) :
      toralDegreeSubmodule R M f hf (f μ) = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun h => hμ <| (Submodule.eq_bot_iff _).mpr fun m hm =>
      (Submodule.eq_bot_iff _).mp h m (mem_toralDegreeSubmodule_of_mem hf hm)
  by_cases h : ∃ μ, toralWeightSpace D R M μ ≠ ⊥
  · obtain ⟨μ, hμ⟩ := h
    have hne {ν : X} (hν : toralWeightSpace D R M ν ≠ ⊥) :
        toralDegreeSubmodule R M f hf (f ν) ≠ ⊥ := htop hν ▸ top_ne_bot
    exact ⟨f μ, fun ν hν => (iSupIndep_toralDegreeSubmodule (R := R) (M := M) hf).injOn (hne hν)
      (hne hμ) ((htop hν).trans (htop hμ).symm)⟩
  · exact ⟨0, fun μ hμ => (h ⟨μ, hμ⟩).elim⟩

end TauCeti.QuantizedEnvelopingAlgebra
