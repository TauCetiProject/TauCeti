/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Examples.ComplexProjectiveSpace.CappedOrbit
public import TauCeti.RingTheory.NovikovModule.Specialization

/-!
# The cyclic Floer complex of a small Morse Hamiltonian on complex projective space

Let `CPⁿ⁺¹` carry its Fubini–Study form, let `f` be its moment function with pairwise distinct
weights (`TauCeti.ComplexProjectiveSpace.momentFunction`), let `c` be the first Chern number of the
Fubini–Study form on `H₂(CPⁿ⁺¹; ℤ)`, and let `ε > 0` be small. The contractible `1`-periodic orbits
of `ε f` are the constant loops at the `n + 2` critical points of `f`
(`TauCeti.Floer.exists_pos_forall_encard_contractiblePeriodicSolutions_momentFunction`). The
critical points have even Morse indices, the constant orbit at a critical point of index `j` has
grading `j - (n + 1)`, and recapping by a class `B` of the period group raises the grading by
`2 c₁(B)`, a multiple of `2 (n + 2)`
(`TauCeti.Floer.CappedOrbit.grading_vadd_modEq_projectiveSpace`). So every capped orbit has a
grading of the parity of `n + 1`
(`TauCeti.Floer.exists_pos_forall_even_grading_add_momentFunction`).

Consequently every map between the capped generators that raises the cochain degree `n + 1 - μ` by
an odd integer vanishes (`TauCeti.Floer.exists_pos_forall_eq_zero_of_odd_momentFunction`). This
applies to every Laurent kernel of odd degree (`TauCeti.NovikovModule.IsLaurentKernel`) of the
finite Laurent model: the Floer differential, of degree `1`, and the homotopy of degree `-1` on the
Floer complex in its comparison with the Morse complex are zero, whatever the moduli spaces count.

The specialization `t ↦ 1` of a Laurent differential is the cyclic complex
(`TauCeti.NovikovModule.cyclicComplex`), with one generator for each orbit, graded by the cochain
degree modulo `2 (n + 2)`. It has zero differential, so its homology has total rank the number of
orbits, `n + 2`, over every nontrivial commutative ring
(`TauCeti.Floer.exists_pos_forall_sum_finrank_homology_cyclicComplex_momentFunction`). This is the
total Betti number of `CPⁿ⁺¹`, so here the chain-rank bound
`TauCeti.NovikovModule.sum_finrank_homology_cyclicComplex_le_card` for the number of orbits is an
equality.

## Main results

* `TauCeti.Floer.CappedOrbit.grading_vadd_modEq_projectiveSpace`: on `CPⁿ⁺¹`, recapping does not
  change the grading modulo `2 (n + 2)`.
* `TauCeti.Floer.exists_pos_forall_encard_contractiblePeriodicSolutions_momentFunction`: for small
  `ε > 0`, `ε f` has `n + 2` contractible `1`-periodic orbits.
* `TauCeti.Floer.exists_pos_forall_even_grading_add_momentFunction`: for small `ε > 0`, every
  capped orbit of `ε f` has a grading of the parity of `n + 1`.
* `TauCeti.Floer.exists_pos_forall_eq_zero_of_odd_momentFunction`: for small `ε > 0`, every map of
  odd degree between the capped orbits of `ε f` vanishes.
* `TauCeti.Floer.exists_pos_forall_sum_finrank_homology_cyclicComplex_momentFunction`: for small
  `ε > 0`, the cyclic complex of every Laurent differential on the capped orbits of `ε f` has
  homology of total rank `n + 2`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Floer complex of a small Morse Hamiltonian).
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524 (the cyclic grading on monotone manifolds).
-/

public section

open Function Set Module AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.Floer

open ComplexProjectiveSpace NovikovModule

variable {n : ℕ} {w : Fin (n + 2) → ℝ}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (ComplexProjectiveSpace (n + 1))) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (ComplexProjectiveSpace (n + 1))) →+ ℤ}
  (hc : ∀ y a, c (hurewiczIntHom (ComplexProjectiveSpace (n + 1)) y 1 a) =
    isSymplectic_fubiniStudyForm.isNondegenerate.firstChernHom y a)

include hc in
/-- **Recapping on `CPⁿ⁺¹` keeps the grading modulo `2 (n + 2)`.** When `c` is the first Chern
number of the Fubini–Study form, gluing a class `B` of the period group to a capped orbit changes
its grading by the degree `2 c₁(B)` of `B`, a multiple of `2 (n + 2)`. -/
theorem CappedOrbit.grading_vadd_modEq_projectiveSpace
    {X : ℝ → (x : ComplexProjectiveSpace (n + 1)) → TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (n + 1) → ℂ)) 𝓘(ℝ, Fin (n + 1) → ℂ).tangent
      ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ComplexProjectiveSpace (n + 1) ↦
        (⟨q.2, X q.1 q.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))))
    {Ham : ℝ → ComplexProjectiveSpace (n + 1) → ℝ}
    (hXH : ∀ t, (fubiniStudyForm (n + 1)).IsHamiltonianVectorField (Ham t) (X t))
    (hHam : ∀ t, ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ) 2 (Ham t))
    (x : contractiblePeriodicSolutions X 1) (B : SphericalPeriodGroup ω c)
    (q : OrbitCapClass ω c x) :
    CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc ⟨x, B +ᵥ q⟩ ≡
      CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc ⟨x, q⟩
        [ZMOD 2 * (n + 2)] := by
  rw [CappedOrbit.grading_vadd, Int.modEq_iff_dvd, sub_add_cancel_left, dvd_neg]
  exact (SphericalPeriodGroup.exists_degree_eq_iff_projectiveSpace_of_firstChernHom hc _).1
    ⟨B, rfl⟩

/-- **The number of orbits of a small Morse Hamiltonian on `CPⁿ⁺¹`.** For pairwise distinct
weights `w`, there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of
the autonomous Hamiltonian `Ham t = ε • momentFunction w`, there are exactly `n + 2` contractible
`1`-periodic orbits of `X`, the constant loops at the critical points of the moment function. -/
theorem exists_pos_forall_encard_contractiblePeriodicSolutions_momentFunction (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ComplexProjectiveSpace (n + 1)) → TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) x}
        {Ham : ℝ → ComplexProjectiveSpace (n + 1) → ℝ},
        (∀ t, (fubiniStudyForm (n + 1)).IsHamiltonianVectorField (Ham t) (X t)) →
        (∀ t, Ham t = ε • momentFunction w) →
        (contractiblePeriodicSolutions X 1).encard = n + 2 := by
  have h := (isSymplectic_fubiniStudyForm (n := n + 1)).isNondegenerate
  obtain ⟨ε₀, hε₀, hset⟩ :=
    h.exists_pos_forall_contractiblePeriodicSolutions_hamiltonianVectorField_smul_eq_image
      ((isMorse_momentFunction hw).contMDiff.of_le (by norm_num))
  refine ⟨ε₀, hε₀, fun ε hε hεle X Ham hXH hHamε ↦ ?_⟩
  -- The vector fields are those of the Hamiltonian `ε f`.
  obtain rfl : Ham = fun _ ↦ ε • momentFunction w := funext hHamε
  obtain rfl := h.forall_isHamiltonianVectorField_iff_eq.1 hXH
  refine ((congrArg encard (hset ε hε hεle)).trans
    ((const_injective (α := ℝ)).encard_image _)).trans ?_
  rw [← totalCriticalCount_def, totalCriticalCount_momentFunction hw]
  push_cast
  ring

include hc in
/-- **The capped orbits of a small Morse Hamiltonian on `CPⁿ⁺¹` have gradings of one parity.**
For pairwise distinct weights `w`, there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and Hamiltonian
vector fields `X t` of the autonomous Hamiltonian `Ham t = ε • momentFunction w`, every capped
contractible `1`-periodic orbit of `X` has a grading `μ` with `μ + n + 1` even. -/
theorem exists_pos_forall_even_grading_add_momentFunction (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ComplexProjectiveSpace (n + 1)) → TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (n + 1) → ℂ)) 𝓘(ℝ, Fin (n + 1) → ℂ).tangent
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : ℝ × ComplexProjectiveSpace (n + 1) ↦
            (⟨q.2, X q.1 q.2⟩ :
              TangentBundle 𝓘(ℝ, Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))))
        {Ham : ℝ → ComplexProjectiveSpace (n + 1) → ℝ}
        (hXH : ∀ t, (fubiniStudyForm (n + 1)).IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ) 2 (Ham t)),
        (∀ t, Ham t = ε • momentFunction w) → ∀ p : CappedOrbit ω c X,
        Even (CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc p + (n + 1)) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_encard_grading_momentFunction_eq_ite hc hw
  refine ⟨ε₀, hε₀, fun ε hε hεle X hX Ham hXH hHam hHamε p ↦ ?_⟩
  -- A capped orbit of the other parity would lie in an empty set of capped orbits.
  by_contra hp
  have h0 := h ε hε hεle hX hXH hHam hHamε
    (CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc p)
  simp only [hp, ↓reduceIte, encard_eq_zero, eq_empty_iff_forall_notMem] at h0
  exact h0 p rfl

/-- The cochain degree `n + 1 - μ` of a grading `μ` with `μ + n + 1` even is even. -/
private theorem intCast_sub_eq_zero {μ : ℤ} (h : Even (μ + (n + 1))) :
    ((((n : ℤ) + 1) - μ : ℤ) : ZMod 2) = 0 := by
  rw [ZMod.intCast_eq_zero_iff_even, Int.even_sub]
  rw [Int.even_add] at h
  exact h.symm

include hc in
/-- **Maps of odd degree between the capped orbits on `CPⁿ⁺¹` vanish.** For pairwise distinct
weights `w`, there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of
the autonomous Hamiltonian `Ham t = ε • momentFunction w`, every function `m` on pairs of capped
orbits of `X` that is nonzero only where it raises the cochain degree `n + 1 - μ` by an odd integer
`k` vanishes. Every Laurent kernel of degree `k` has this property
(`TauCeti.NovikovModule.IsLaurentKernel.degree_eq`): so the Floer differential of the finite
Laurent model, of degree `1`, and the homotopy of degree `-1` on the Floer complex in its
comparison with the Morse complex are zero. -/
theorem exists_pos_forall_eq_zero_of_odd_momentFunction (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ComplexProjectiveSpace (n + 1)) → TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (n + 1) → ℂ)) 𝓘(ℝ, Fin (n + 1) → ℂ).tangent
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : ℝ × ComplexProjectiveSpace (n + 1) ↦
            (⟨q.2, X q.1 q.2⟩ :
              TangentBundle 𝓘(ℝ, Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))))
        {Ham : ℝ → ComplexProjectiveSpace (n + 1) → ℝ}
        (hXH : ∀ t, (fubiniStudyForm (n + 1)).IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ) 2 (Ham t)),
        (∀ t, Ham t = ε • momentFunction w) →
        ∀ {R : Type*} [Zero R] {m : CappedOrbit ω c X → CappedOrbit ω c X → R} {k : ℤ}, Odd k →
          (∀ p q, m p q ≠ 0 →
            (n + 1 : ℤ) - CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc q =
              (n + 1 : ℤ) - CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc p +
                k) →
          m = 0 := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_even_grading_add_momentFunction (ω := ω) hc hw
  refine ⟨ε₀, hε₀, fun ε hε hεle X hX Ham hXH hHam hHamε R _ m k hk hm ↦ ?_⟩
  have hev := h ε hε hεle hX hXH hHam hHamε
  -- Read modulo `2`, every cochain degree is `0` and `k` is `1`.
  refine gradedMatrix_eq_zero_of_map_eq (D := m) hm (Int.castAddHom (ZMod 2)) ?_ fun p q ↦ ?_
  · simpa [ZMod.intCast_eq_zero_iff_even] using hk
  · simp only [Int.coe_castAddHom, intCast_sub_eq_zero (hev q), intCast_sub_eq_zero (hev p)]

include hc in
/-- **The cyclic Floer complex of a small Morse Hamiltonian on `CPⁿ⁺¹`.** For pairwise distinct
weights `w`, there is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of
the autonomous Hamiltonian `Ham t = ε • momentFunction w` the following holds. Grade the capped
orbits of `X` by the cochain degree `d = n + 1 - μ` read modulo `2 (n + 2)`, which recapping
preserves (`TauCeti.Floer.CappedOrbit.grading_vadd_modEq_projectiveSpace`). Then over every
nontrivial commutative ring, the homology of the cyclic complex of every Laurent differential on
the capped orbits has total rank `n + 2`, the number of orbits, because all the cochain degrees
are even and so the differential vanishes. -/
theorem exists_pos_forall_sum_finrank_homology_cyclicComplex_momentFunction (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : ComplexProjectiveSpace (n + 1)) → TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (n + 1) → ℂ)) 𝓘(ℝ, Fin (n + 1) → ℂ).tangent
          ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q : ℝ × ComplexProjectiveSpace (n + 1) ↦
            (⟨q.2, X q.1 q.2⟩ :
              TangentBundle 𝓘(ℝ, Fin (n + 1) → ℂ) (ComplexProjectiveSpace (n + 1)))))
        {Ham : ℝ → ComplexProjectiveSpace (n + 1) → ℝ}
        (hXH : ∀ t, (fubiniStudyForm (n + 1)).IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ) 2 (Ham t)),
        (∀ t, Ham t = ε • momentFunction w) →
        ∀ [Fintype (contractiblePeriodicSolutions X 1)] {R : Type*} [CommRing R] [Nontrivial R]
          {d : CappedOrbit ω c X → ZMod (2 * (n + 2))},
          (∀ p, d p = (((n + 1 : ℤ) -
            CappedOrbit.grading hX isSymplectic_fubiniStudyForm hXH hHam hc p : ℤ) :
              ZMod (2 * (n + 2)))) →
          ∀ (hd : ∀ x (B : SphericalPeriodGroup ω c) (q : OrbitCapClass ω c x),
              d ⟨x, B +ᵥ q⟩ = d ⟨x, q⟩)
            {δ : CappedOrbit ω c X → CappedOrbit ω c X → R} (hδ : IsLaurentKernel d d 1 δ)
            (hδδ : ∀ p q, kernelComp δ δ p q = 0),
            ∑ a, finrank R ((cyclicComplex R d hd δ hδ hδδ).homology a) = n + 2 := by
  obtain ⟨ε₁, hε₁, hev⟩ := exists_pos_forall_even_grading_add_momentFunction hc hw
  obtain ⟨ε₂, hε₂, hcard⟩ :=
    exists_pos_forall_encard_contractiblePeriodicSolutions_momentFunction hw
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
    fun ε hε hεle X hX Ham hXH hHam hHamε _ R _ _ d hdeg hd δ hδ hδδ ↦ ?_⟩
  -- Read modulo `2`, every cochain degree is `0`, so the differential vanishes.
  have hχd (p : CappedOrbit ω c X) :
      (ZMod.castHom (dvd_mul_right 2 (n + 2)) (ZMod 2)).toAddMonoidHom (d p) = 0 := by
    simpa [hdeg, ZMod.cast_intCast (dvd_mul_right 2 (n + 2))] using
      intCast_sub_eq_zero (hev ε hε (hεle.trans (min_le_left _ _)) hX hXH hHam hHamε p)
  rw [sum_finrank_homology_cyclicComplex_of_map_eq
    (ZMod.castHom (dvd_mul_right 2 (n + 2)) (ZMod 2)).toAddMonoidHom (by simp)
    fun p q ↦ by rw [hχd, hχd]]
  -- The orbits are the `n + 2` constant loops at the critical points.
  have h := hcard ε hε (hεle.trans (min_le_right _ _)) hXH hHamε
  rw [encard_eq_coe_toFinset_card, toFinset_card] at h
  exact_mod_cast h

end TauCeti.Floer
