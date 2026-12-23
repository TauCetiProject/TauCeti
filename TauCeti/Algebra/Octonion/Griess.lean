/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.FixedVector
public import TauCeti.Algebra.Octonion.Normalizer
public import TauCeti.RepresentationTheory.ClassicalGroups.Restriction
public import TauCeti.RepresentationTheory.Intertwining.DualSum

/-!
# Griess's conjugacy theorem for `G₂` with a fixed vector

Let `K` be an algebraically closed field in which `2 ≠ 0`, so that the automorphism group of the
split octonions `𝕆 = TauCeti.Octonion K` is `G₂(K)`, acting on the imaginary octonions by its
seven-dimensional representation `v`. Griess's theorem says that two homomorphisms
`ρ, ρ' : Γ → G₂(K)` with `v ∘ ρ ≅ v ∘ ρ'` completely reducible are conjugate in `G₂(K)`. This file
proves it when `v ∘ ρ` has a nonzero fixed vector
(`TauCeti.Octonion.exists_conj_eq_iff_of_invariants_imaginaryRep_ne_bot`).

The argument follows Gan and Savin:

* By `TauCeti.Octonion.exists_conj_eq_specialLinearAut_iff_invariants_imaginaryRep_ne_bot`, both
  `ρ` and `ρ'` are conjugate into the long-root `SL₃` (`TauCeti.Octonion.specialLinearAut`).
* Under the long-root `SL₃` the imaginary octonions are `1 ⊕ Std ⊕ Std^∨`, the coordinates `a`, `v`
  and `w` (`TauCeti.Octonion.imaginaryRepSpecialLinearAutEquiv`).
* For `τ, τ' : Γ → SL₃(K)`, cancelling the trivial line in `v ∘ τ ≅ v ∘ τ'` leaves
  `Std τ ⊕ (Std τ)^∨ ≅ Std τ' ⊕ (Std τ')^∨`, so `Std τ'` is `Std τ` or its dual
  (`Representation.nonempty_prod_dual_equiv_iff`). In the first case `τ` and `τ'` are conjugate in
  `SL₃(K)` (`TauCeti.nonempty_equiv_comp_stdSLRep_iff`). In the second, the dual is the standard
  representation twisted by the graph automorphism
  (`TauCeti.stdSLRepCompTypeAGraphAutomorphismEquiv`), so `τ'` is conjugate to the graph twist of
  `τ`. Either way the long-root normalizer conjugates `τ` to `τ'`
  (`TauCeti.Octonion.exists_mem_normalizer_conj_specialLinearAut_iff`).

## Main definitions

* `TauCeti.Octonion.imaginaryRepSpecialLinearAutEquiv`: the branching `v ∘ τ ≅ 1 ⊕ Std ⊕ Std^∨`
  of the imaginary octonions under the long-root `SL₃`.

## Main results

* `TauCeti.Octonion.nonempty_imaginaryRep_specialLinearAut_equiv_iff`: for `τ, τ' : Γ → SL₃(K)`,
  `v ∘ τ ≅ v ∘ τ'` exactly when the long-root normalizer conjugates `τ` to `τ'`.
* `TauCeti.Octonion.exists_conj_eq_iff_of_invariants_imaginaryRep_ne_bot`: Griess's theorem when
  `v ∘ ρ` has a nonzero fixed vector.

## References

* W. T. Gan and G. Savin, *The local Langlands conjecture for `G₂`*, Forum Math. Pi 11 (2023), e28,
  Lemma 2.4 and Section 3.4.
* R. L. Griess, Jr., *Basic conjugacy theorems for `G₂`*, Invent. Math. 121 (1995), 257–277,
  Theorem 1.
-/

public section

namespace TauCeti

namespace Octonion

open Matrix

/-! ### The branching of the imaginary octonions under the long-root `SL₃` -/

section Branching

variable {R : Type*} [CommRing R] {Γ : Type*} [Monoid Γ]

/-- **The imaginary octonions under the long-root `SL₃` are `1 ⊕ Std ⊕ Std^∨`**: for
`τ : Γ → SL₃(R)`, the coordinates `⟨a, -a, v, w⟩ ↦ (a, v, w)` are an equivalence of
`v ∘ specialLinearAut ∘ τ` with the trivial line plus the standard representation plus its dual.
The lower vector entry `w`, on which `A` acts by `(Aᵀ)⁻¹`, is the dual through the dot product. -/
noncomputable def imaginaryRepSpecialLinearAutEquiv (τ : Γ →* SpecialLinearGroup (Fin 3) R) :
    (imaginaryRep (specialLinearAut.comp τ)).Equiv
      ((Representation.trivial R Γ R).prod
        (Representation.prod ((stdSLRep R 3).comp τ) ((stdSLDualRep R 3).comp τ))) :=
  .mk ((imaginaryLinearEquivProd R).trans
      ((LinearEquiv.refl R R).prodCongr
        ((LinearEquiv.refl R _).prodCongr (dotProductEquiv R (Fin 3))))) fun γ =>
    LinearMap.ext fun x => by
      refine Prod.ext ?_ (Prod.ext ?_ (LinearMap.ext fun u => ?_))
      · simp
      · simp
      · simp [stdSLDualRep_apply, Module.Dual.transpose_apply, Matrix.mulVec_transpose,
          Matrix.dotProduct_mulVec]

/-- The equivalence `TauCeti.Octonion.imaginaryRepSpecialLinearAutEquiv` reads off the coordinates
`a` and `v` of an imaginary octonion, and pairs with its coordinate `w` by the dot product. -/
@[simp]
theorem imaginaryRepSpecialLinearAutEquiv_apply (τ : Γ →* SpecialLinearGroup (Fin 3) R)
    (x : imaginary R) :
    imaginaryRepSpecialLinearAutEquiv τ x =
      (x.val.a, x.val.v, dotProductEquiv R (Fin 3) x.val.w) := by
  rw [imaginaryRepSpecialLinearAutEquiv, Representation.Equiv.mk_apply]
  simp

/-- The inverse of `TauCeti.Octonion.imaginaryRepSpecialLinearAutEquiv` assembles the imaginary
octonion `⟨a, -a, v, w⟩` from `a`, `v` and the linear form `w ⬝ᵥ ·`. -/
@[simp]
theorem coe_imaginaryRepSpecialLinearAutEquiv_symm_apply (τ : Γ →* SpecialLinearGroup (Fin 3) R)
    (p : R × (Fin 3 → R) × Module.Dual R (Fin 3 → R)) :
    ((imaginaryRepSpecialLinearAutEquiv τ).symm p : Octonion R) =
      ⟨p.1, -p.1, p.2.1, (dotProductEquiv R (Fin 3)).symm p.2.2⟩ :=
  coe_imaginaryLinearEquivProd_symm_apply (p.1, p.2.1, (dotProductEquiv R (Fin 3)).symm p.2.2)

end Branching

/-! ### Conjugacy in the long-root `SL₃` -/

variable {K : Type*} [Field K] {Γ : Type*} [Group Γ]

/-- **Homomorphisms into the long-root `SL₃` with equivalent `v ∘ τ` are conjugate under its
normalizer**, over an algebraically closed field: by the branching `1 ⊕ Std ⊕ Std^∨`, the
standard representation of `τ'` is that of `τ` or its dual, and the dual is the standard
representation twisted by the graph automorphism. -/
theorem nonempty_imaginaryRep_specialLinearAut_equiv_iff [IsAlgClosed K]
    {τ τ' : Γ →* SpecialLinearGroup (Fin 3) K} :
    Nonempty ((imaginaryRep (specialLinearAut.comp τ)).Equiv
        (imaginaryRep (specialLinearAut.comp τ'))) ↔
      ∃ g ∈ Subgroup.normalizer (specialLinearAut (R := K)).range,
        ∀ γ, MulAut.conj g (specialLinearAut (τ γ)) = specialLinearAut (τ' γ) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨g, _, hg⟩ => ?_⟩
  · -- Cancel the trivial line, then compare the standard representations.
    have h := (Representation.nonempty_prod_equiv_prod_iff (Representation.trivial K Γ K)).1
      ⟨(imaginaryRepSpecialLinearAutEquiv τ).symm.trans
        (e.trans (imaginaryRepSpecialLinearAutEquiv τ'))⟩
    simp only [stdSLDualRep_eq_dual, ← Representation.dual_comp] at h
    have hdet (σ : Γ →* SpecialLinearGroup (Fin 3) K) :
        Representation.detChar ((stdSLRep K 3).comp σ) = 1 := by
      rw [Representation.detChar_comp, detChar_stdSLRep, MonoidHom.one_comp]
    rw [Representation.nonempty_prod_dual_equiv_iff (by simp) (hdet τ) (hdet τ')] at h
    rw [exists_mem_normalizer_conj_specialLinearAut_iff]
    refine h.imp (fun ⟨φ⟩ => nonempty_equiv_comp_stdSLRep_iff.1 ⟨φ.symm⟩) fun ⟨φ⟩ =>
      (nonempty_equiv_comp_stdSLRep_iff
        (σ := (SpecialLinearGroup.typeAGraphAutomorphism 2 K).toMonoidHom.comp τ)).1 ⟨?_⟩
    rw [← MonoidHom.comp_assoc]
    refine ((stdSLRepCompTypeAGraphAutomorphismEquiv K 2).res τ).trans ?_
    rw [stdSLDualRep_eq_dual, ← Representation.dual_comp]
    exact φ.symm
  · -- A conjugating automorphism is an equivalence.
    have hρ : (MulAut.conj g : _ →* _).comp (specialLinearAut.comp τ) =
        specialLinearAut.comp τ' :=
      MonoidHom.ext hg
    exact ⟨hρ ▸ imaginaryRepConjEquiv (specialLinearAut.comp τ) g⟩

/-! ### Griess's theorem with a fixed vector -/

/-- **Griess's conjugacy theorem for `G₂` when `v ∘ ρ` has a nonzero fixed vector**: over an
algebraically closed field in which `2 ≠ 0`, if `v ∘ ρ` is semisimple and fixes a nonzero imaginary
octonion, then `ρ'` is conjugate to `ρ` in `G₂ = Aut(𝕆)` exactly when `v ∘ ρ ≅ v ∘ ρ'`. Both
homomorphisms are conjugate into the long-root `SL₃`, where
`TauCeti.Octonion.nonempty_imaginaryRep_specialLinearAut_equiv_iff` applies. -/
theorem exists_conj_eq_iff_of_invariants_imaginaryRep_ne_bot [IsAlgClosed K] [NeZero (2 : K)]
    {ρ ρ' : Γ →* automorphismGroup K (Octonion K)} [(imaginaryRep ρ).IsSemisimpleRepresentation]
    (h : (imaginaryRep ρ).invariants ≠ ⊥) :
    (∃ g, ∀ γ, MulAut.conj g (ρ γ) = ρ' γ) ↔
      Nonempty ((imaginaryRep ρ).Equiv (imaginaryRep ρ')) := by
  refine ⟨fun ⟨g, hg⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · have hρ : (MulAut.conj g : _ →* _).comp ρ = ρ' := MonoidHom.ext hg
    exact ⟨hρ ▸ imaginaryRepConjEquiv ρ g⟩
  -- The hypotheses on `v ∘ ρ` transfer to `v ∘ ρ'`.
  have : (imaginaryRep ρ').IsSemisimpleRepresentation := e.isSemisimpleRepresentation_iff.1 ‹_›
  have h' : (imaginaryRep ρ').invariants ≠ ⊥ := by
    rw [← Submodule.nontrivial_iff_ne_bot] at h ⊢
    exact e.invariantsLinearEquiv.toEquiv.nontrivial_congr.1 h
  -- Conjugate both homomorphisms into the long-root `SL₃`.
  obtain ⟨g, τ, hg⟩ := exists_conj_eq_specialLinearAut_iff_invariants_imaginaryRep_ne_bot.2 h
  obtain ⟨g', τ', hg'⟩ := exists_conj_eq_specialLinearAut_iff_invariants_imaginaryRep_ne_bot.2 h'
  have hτ : (MulAut.conj g : _ →* _).comp ρ = specialLinearAut.comp τ := MonoidHom.ext hg
  have hτ' : (MulAut.conj g' : _ →* _).comp ρ' = specialLinearAut.comp τ' := MonoidHom.ext hg'
  obtain ⟨n, -, hn⟩ := nonempty_imaginaryRep_specialLinearAut_equiv_iff.1
    ⟨(hτ ▸ imaginaryRepConjEquiv ρ g).symm.trans (e.trans (hτ' ▸ imaginaryRepConjEquiv ρ' g'))⟩
  refine ⟨g'⁻¹ * n * g, fun γ => ?_⟩
  simp [MulAut.mul_apply, hg, hn, ← hg', mul_assoc]

end Octonion

end TauCeti
