/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* `LinearMap.eq_zero_of_toralWeightSpace_eq_bot`: a `U_R`-linear map from a sum of weight spaces to
  a module with no weight in common with the source is zero.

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
    refine coarsenGrading_induction hm (fun μ hμ m hm => ?_) (by simp) fun _ _ h h' => ?_
    · -- Every homogeneous part of `U_R` maps `m` into the sum of the weight spaces of degree `t`.
      let N : Submodule R (IntegralFormBaseChange D R) :=
        (coarsenGrading (toralWeightSpace D R M) f t).comap
          ((LinearMap.toSpanSingleton (IntegralFormBaseChange D R) M m).restrictScalars R)
      have hN : ⨆ ν, (specializedGrading D R).piece ν ≤ N :=
        iSup_le fun ν => specializedGrading_piece_le_iff.mpr fun c x _ hx => by
          have hc : f (μ + Finsupp.linearCombination ℤ D.root c) = t := by
            simp [Finsupp.linearCombination_apply, Finsupp.sum, hf, hμ]
          have h := mem_coarsenGrading_of_mem f (one_tmul_smul_mem_toralWeightSpace (R := R) hx hm)
          rw [hc] at h
          exact h
      rw [(specializedGrading D R).isInternal.submodule_iSup_eq_top] at hN
      exact hN (Submodule.mem_top (x := u))
    · rw [smul_add]
      exact (coarsenGrading (toralWeightSpace D R M) f t).add_mem h h'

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
    g m ∈ toralDegreeSubmodule R M' f hf t :=
  (toralDegreeSubmodule_le_iff hf (N := (toralDegreeSubmodule R M' f hf t).comap g)).mpr
    (fun μ hμ x hx => by
      subst hμ
      exact mem_toralDegreeSubmodule_of_mem hf (g.map_mem_toralWeightSpace hx)) hm

/-- **The submodules `M_t` for different `t` are independent**, for every `U_R`-module `M`. -/
theorem iSupIndep_toralDegreeSubmodule :
    iSupIndep (toralDegreeSubmodule R M f hf) := by
  refine iSupIndep_def.mpr fun t => Submodule.disjoint_def.mpr fun m hm hm' => ?_
  have hd : Disjoint (⨆ μ ∈ f ⁻¹' {t}, toralWeightSpace D R M μ)
      (⨆ μ ∈ (f ⁻¹' {t})ᶜ, toralWeightSpace D R M μ) :=
    (iSupIndep_toralWeightSpace D R M).disjoint_biSup_biSup disjoint_compl_right
  refine Submodule.disjoint_def.mp hd m ?_ ?_
  · rw [mem_toralDegreeSubmodule, coarsenGrading_apply] at hm
    exact hm
  · have hm' : m ∈ (⨆ s, ⨆ (_ : s ≠ t), toralDegreeSubmodule R M f hf s).restrictScalars R := hm'
    simp only [Submodule.restrictScalars_iSup, restrictScalars_toralDegreeSubmodule] at hm'
    refine (iSup₂_le fun s hs => coarsenGrading_le_iff.mpr fun μ hμ => ?_) hm'
    exact le_iSup₂_of_le μ (fun h : f μ = t => hs (hμ.symm.trans h)) le_rfl

/-- The `M_t` span `M` if the weight spaces do. -/
theorem iSup_toralDegreeSubmodule (h : ⨆ μ, toralWeightSpace D R M μ = ⊤) :
    ⨆ t, toralDegreeSubmodule R M f hf t = ⊤ := by
  refine (Submodule.restrictScalars_eq_top_iff R _ _).mp
    (top_le_iff.mp (h ▸ iSup_le fun μ m hm => ?_))
  exact Submodule.mem_iSup_of_mem (p := toralDegreeSubmodule R M f hf) (f μ)
    (mem_toralDegreeSubmodule_of_mem hf hm)

/-- **A `U_R`-module that is the sum of its weight spaces is the direct sum of the submodules
`M_t`.** -/
theorem isInternal_toralDegreeSubmodule [DecidableEq T] (h : ⨆ μ, toralWeightSpace D R M μ = ⊤) :
    DirectSum.IsInternal (toralDegreeSubmodule R M f hf) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_toralDegreeSubmodule hf)
    (iSup_toralDegreeSubmodule hf h)

/-- The weights of `M_t` have degree `t`. -/
theorem toralWeightSpace_toralDegreeSubmodule_eq_bot {t : T} {μ : X} (hμ : f μ ≠ t) :
    toralWeightSpace D R (toralDegreeSubmodule R M f hf t) μ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun m hm => Subtype.ext ?_
  exact Submodule.disjoint_def.mp ((iSupIndep_toralDegreeSubmodule hf).pairwiseDisjoint hμ) (m : M)
    (mem_toralDegreeSubmodule_of_mem hf
      ((toralDegreeSubmodule R M f hf t).subtype.map_mem_toralWeightSpace hm)) m.property

/-- If `M` is the sum of its weight spaces, then `M = M_t` exactly when the weights of `M` have
degree `t`. -/
theorem toralDegreeSubmodule_eq_top_iff (h : ⨆ μ, toralWeightSpace D R M μ = ⊤) {t : T} :
    toralDegreeSubmodule R M f hf t = ⊤ ↔ ∀ μ, toralWeightSpace D R M μ ≠ ⊥ → f μ = t := by
  refine ⟨fun ht μ hμ => by_contra fun hne => hμ ((Submodule.eq_bot_iff _).mpr fun m hm => ?_),
    fun ht => (Submodule.restrictScalars_eq_top_iff R _ _).mp
      (top_le_iff.mp (h ▸ iSup_le fun μ => ?_))⟩
  · exact Submodule.disjoint_def.mp ((iSupIndep_toralDegreeSubmodule hf).pairwiseDisjoint hne) m
      (mem_toralDegreeSubmodule_of_mem hf hm) (ht ▸ Submodule.mem_top)
  · by_cases hμ : toralWeightSpace D R M μ = ⊥
    · exact hμ ▸ bot_le
    · exact fun m hm => ht μ hμ ▸ mem_toralDegreeSubmodule_of_mem hf hm

/-- **There are no nonzero `U_R`-linear maps between modules without a common weight**, if the
source is the sum of its weight spaces. -/
theorem _root_.LinearMap.eq_zero_of_toralWeightSpace_eq_bot
    (h : ⨆ μ, toralWeightSpace D R M μ = ⊤)
    (h' : ∀ μ, toralWeightSpace D R M μ ≠ ⊥ → toralWeightSpace D R M' μ = ⊥)
    (g : M →ₗ[IntegralFormBaseChange D R] M') : g = 0 := by
  have hle : ⨆ μ, toralWeightSpace D R M μ ≤ (LinearMap.ker g).restrictScalars R := by
    refine iSup_le fun μ m hm => ?_
    by_cases hμ : toralWeightSpace D R M μ = ⊥
    · rw [hμ, Submodule.mem_bot] at hm
      exact hm ▸ zero_mem _
    · have hg := g.map_mem_toralWeightSpace hm
      rwa [h' μ hμ, Submodule.mem_bot] at hg
  exact LinearMap.ext fun m => hle (h ▸ Submodule.mem_top)

end TauCeti.QuantizedEnvelopingAlgebra
