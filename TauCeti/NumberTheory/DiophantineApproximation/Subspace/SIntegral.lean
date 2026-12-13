/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.AffineProd
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Theorem

/-!
# The Subspace Theorem for S-integral points

The affine form covers nonzero tuples of S-integers whose product of linear-form values at
all infinite places and the finite places of `S` is at most a negative power of the projective
height. The forms have coefficients in a number field extension, and the absolute values at
which they are measured restrict to the indicated places of the base field.

For the converse passage, one can enlarge `S` once so every projective solution has an
S-primitive representative satisfying the affine inequality. At each added place the coordinate
forms contribute a factor at most one to the projective product.

## Main results

* `TauCeti.NumberField.exists_finset_submodule_of_integer_of_affineProd_le`: the affine
  Subspace Theorem.
* `TauCeti.NumberField.exists_finset_submodule_setOf_integer_and_affineProd_le_subset`: its
  inclusion form.
* `TauCeti.NumberField.exists_isPrimitive_smul_affineProd_le_of_approxProd_le`: passage from
  projective to affine solutions by enlarging the sets of places and taking primitive multiples.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Corollary 7.2.5 and Theorem 7.2.6.
-/

public section

open Finset Height IsDedekindDomain Module _root_.NumberField

namespace TauCeti.NumberField

variable {K F ι : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  [Fintype ι]

/-- **The affine Subspace Theorem** (Bombieri–Gubler, Corollary 7.2.5). Let `S` be a finite
set of finite places of `K`, and at every infinite place and every place of `S` let `L v` be a
linearly independent family of forms measured by an absolute value `w v` over `v`. If the
coordinate type has at least two elements and `ε > 0`, finitely many proper subspaces contain
every nonzero S-integral point `x` with `affineProd S w L x ≤ mulHeight x ^ (-ε)`. -/
theorem exists_finset_submodule_of_integer_of_affineProd_le [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.val).LiesOver v.val)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).val).LiesOver (FinitePlace.mk v).val)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.val))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 → (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        affineProd S w L x ≤ mulHeight x ^ (-ε) → ∃ W ∈ T, x ∈ W := by
  classical
  obtain ⟨T, hT, hcover⟩ := exists_finset_submodule_of_approxProd_le_extension
    univ (S.image FinitePlace.mk) w (fun v _ ↦ hwInf v) (forall_mem_image.mpr hwFin)
    L (fun v _ ↦ hLInf v) (forall_mem_image.mpr hLFin) hε
  exact ⟨T, hT, fun x hx hxS hle ↦ hcover x hx (approxProd_le_of_affineProd_le S w L hxS hle)⟩

/-- **The affine Subspace Theorem, inclusion form.** The set of nonzero S-integral solutions
of the affine inequality is contained in a finite union of proper subspaces. -/
theorem exists_finset_submodule_setOf_integer_and_affineProd_le_subset [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.val).LiesOver v.val)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).val).LiesOver (FinitePlace.mk v).val)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.val))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
        affineProd S w L x ≤ mulHeight x ^ (-ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hcover⟩ :=
    exists_finset_submodule_of_integer_of_affineProd_le S w hwInf hwFin L hLInf hLFin hε
  refine ⟨T, hT, fun x ⟨hx, hxS, hle⟩ ↦ ?_⟩
  obtain ⟨W, hW, hxW⟩ := hcover x hx hxS hle
  exact Set.mem_biUnion hW hxW

/-- **Passage from projective to affine solutions.** Enlarge the finite set `S` to `S'` and use
all infinite places. The extended system agrees with the old one at each original place, and
uses coordinate forms at the added ones. Every nonzero point has an S'-primitive multiple
`c • x`, hence one with S'-integral coordinates, which satisfies the affine inequality whenever
`x` satisfies the projective inequality with the same `ε`. The enlarged system works uniformly
for all points and exponents and retains linear independence wherever the original system has it.
-/
theorem exists_isPrimitive_smul_affineProd_le_of_approxProd_le [DecidableEq (FinitePlace K)]
    (Sinf : Finset (InfinitePlace K)) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).val).LiesOver (FinitePlace.mk v).val)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) :
    ∃ (S' : Finset (HeightOneSpectrum (𝓞 K))) (w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
      (L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)),
      S ⊆ S' ∧
      (∀ v ∈ Sinf, w' v.val = w v.val ∧ L' v.val = L v.val) ∧
      (∀ v ∈ S, w' (FinitePlace.mk v).val = w (FinitePlace.mk v).val ∧
        L' (FinitePlace.mk v).val = L (FinitePlace.mk v).val) ∧
      (∀ v : InfinitePlace K, (w' v.val).LiesOver v.val) ∧
      (∀ v ∈ S', (w' (FinitePlace.mk v).val).LiesOver (FinitePlace.mk v).val) ∧
      (∀ v : InfinitePlace K, v ∉ Sinf → L' v.val = LinearMap.proj) ∧
      (∀ v ∈ S', v ∉ S → L' (FinitePlace.mk v).val = LinearMap.proj) ∧
      ∀ x : ι → K, x ≠ 0 → ∃ c : K, c ≠ 0 ∧
        (S' : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive (c • x) ∧
          ∀ ε : ℝ, approxProd Sinf (S.image FinitePlace.mk) w L x ≤
            mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
            affineProd S' w' L' (c • x) ≤ mulHeight (c • x) ^ (-ε) := by
  classical
  obtain ⟨S', hSS', hprimitive⟩ := exists_finset_superset_forall_exists_mulHeight_eq (ι := ι) S
  let Sfin := S.image FinitePlace.mk
  obtain ⟨w', L', hInf, hFin, hInfNew, hFinNew⟩ :=
    exists_extend_absoluteValue_linearMap_proj Sinf Sfin w L
  have hw'Inf (v : InfinitePlace K) : (w' v.val).LiesOver v.val := by
    by_cases hv : v ∈ Sinf
    · simpa only [(hInf v hv).1] using hwInf v hv
    · exact (hInfNew v hv).1
  have hw'Fin (v : FinitePlace K) : (w' v.val).LiesOver v.val := by
    by_cases hv : v ∈ Sfin
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      simpa only [(hFin (FinitePlace.mk p) hv).1] using hwFin p hp
    · exact (hFinNew v hv).1
  have hFinMem (v : HeightOneSpectrum (𝓞 K)) : FinitePlace.mk v ∈ Sfin ↔ v ∈ S := by
    simp [Sfin, FinitePlace.mk_injective.eq_iff]
  refine ⟨S', w', L', hSS', hInf, fun v hv ↦ hFin _ ((hFinMem v).2 hv), hw'Inf,
    fun v _ ↦ hw'Fin _, fun v hv ↦ (hInfNew v hv).2,
    fun v _ hv ↦ (hFinNew _ (mt (hFinMem v).1 hv)).2, ?_⟩
  intro x hx
  obtain ⟨c, hc, hprim, -⟩ := hprimitive x hx
  refine ⟨c, hc, hprim, fun ε hle ↦ (affineProd_le_iff_approxProd_le S' w' L' hprim).2 ?_⟩
  rw [approxProd_smul (fun v _ ↦ hw'Inf v) (fun v _ ↦ hw'Fin v) hc,
    mulHeight_smul_eq_mulHeight x hc]
  calc
    approxProd univ (S'.image FinitePlace.mk) w' L' x ≤ approxProd Sinf Sfin w' L' x :=
      approxProd_le_approxProd_of_subset (subset_univ _) (image_subset_image hSS')
        (fun v _ _ ↦ hw'Inf v) (fun v _ _ ↦ hw'Fin v)
        (fun v _ hv i ↦ congrFun (hInfNew v hv).2 i)
        (fun v _ hv i ↦ congrFun (hFinNew v hv).2 i) x
    _ = approxProd Sinf Sfin w L x := approxProd_congr hInf hFin x
    _ ≤ _ := hle

end TauCeti.NumberField
