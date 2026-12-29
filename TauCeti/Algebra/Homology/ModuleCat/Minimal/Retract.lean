/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Minimal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Homotopy.Cancellation
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.RingTheory.LocalRing.Module

/-!
# Minimal deformation retracts of finite projective complexes

Let `(R, 𝔪)` be a local ring and `C` a complex of finite projective `R`-modules with only finitely
many nonzero terms. Then `C` has a *minimal* deformation retract: a minimal complex `N` of finite
free modules (every differential lands in `𝔪` times its target) together with chain maps
`N ⟶ C` and `C ⟶ N` whose composite `N ⟶ C ⟶ N` is `𝟙 N` on the nose and whose composite
`C ⟶ N ⟶ C` is homotopic to `𝟙 C`. The terms of `N` are direct summands of those of `C`, so
`N` vanishes wherever `C` does; in particular a bounded cochain complex retracts onto a minimal
one in the same term interval.

The proof cancels contractible summands, one disk at a time. If a differential `d : Cⁱ ⟶ Cʲ` sends
some `y` outside `𝔪 Cʲ`, a linear form `s : Cʲ → R` takes the value `1` at `d y`, and the map
`σ = (z ↦ s z • y)` from `Cʲ` to `Cⁱ` satisfies `σ ∘ d ∘ σ = σ`. By
`HomologicalComplex.exists_homotopyEquiv_of_comp_d_comp_eq` the complex `C` retracts by deformation
onto the kernel of the idempotent chain map `π` equal to `σ ∘ d` in degree `i`, to `d ∘ σ` in degree
`j`, and `0` elsewhere. This `π` projects onto the disk `R y ⟶ R (d y)`, so the ranks of the retract
drop by one in degrees `i` and `j` and are unchanged elsewhere. Induction on the total rank ends at
a minimal complex. By `HomologicalComplex.IsMinimal.isIso_hom_of_homotopyEquiv` the minimal retract
is unique up to isomorphism of complexes.

The shape is assumed to have no loops `c.Rel i i`, as for chain and cochain complexes indexed by
`ℕ` or `ℤ`, so that the two degrees of a disk are distinct.

## Main results

* `HomologicalComplex.exists_homotopyEquiv_of_d_apply_notMem`: a differential with a value outside
  `𝔪` times its target splits off a disk, lowering the ranks in its two degrees by one.
* `HomologicalComplex.exists_isMinimal_homotopyEquiv`: a complex of finite projective modules over
  a local ring with finitely many nonzero terms has a minimal deformation retract with finite free
  terms.
* `CochainComplex.exists_isMinimal_homotopyEquiv`: the same for a bounded cochain complex, with
  the minimal retract supported in the same interval.

## References

* C. Khare, J. A. Thorne, *Potential automorphy and the Leopoldt conjecture*, Amer. J. Math. 139
  (2017), 1205–1273, Section 2.2, Lemma 2.3: minimal complexes.
* The Stacks Project, Lemma 15.77.6 (0BCC), for cancelling unit entries of finite free complexes.
-/

public section

open CategoryTheory Limits Module

universe u v

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- A differential with a value outside `𝔪` times its target is one allowed by the shape. -/
private theorem rel_of_d_apply_notMem {C : HomologicalComplex (ModuleCat.{v} R) c} {I : Ideal R}
    {i j : ι} {y : C.X i} (hy : (C.d i j).hom y ∉ I • (⊤ : Submodule R (C.X j))) : c.Rel i j := by
  by_contra h
  simp [C.shape i j h] at hy

/-- If a deformation retract `N` of `C` is cut out in degree `k` by the idempotent `1 - q`, then its
term in degree `k` is the kernel of `q`. -/
private theorem nonempty_linearEquiv_ker {N C : HomologicalComplex (ModuleCat.{v} R) c}
    (e : HomotopyEquiv N C) (he : e.hom ≫ e.inv = 𝟙 N) {k : ι} {q : C.X k →ₗ[R] C.X k}
    (hq : (e.inv ≫ e.hom).f k = 𝟙 _ - ModuleCat.ofHom q) :
    Nonempty (N.X k ≃ₗ[R] LinearMap.ker q) := by
  have hleft : Function.LeftInverse (e.inv.f k).hom (e.hom.f k).hom := fun x ↦ by
    simpa using congr(($he).f k x)
  have hq' (z : C.X k) : (e.hom.f k).hom ((e.inv.f k).hom z) = z - q z := by
    simpa using congr($hq z)
  refine ⟨(LinearEquiv.ofInjective _ hleft.injective).trans (LinearEquiv.ofEq _ _ ?_)⟩
  ext z
  refine ⟨?_, fun hz ↦ ⟨(e.inv.f k).hom z, by rw [hq', LinearMap.mem_ker.1 hz, sub_zero]⟩⟩
  rintro ⟨x, rfl⟩
  have h := hq' ((e.hom.f k).hom x)
  rw [hleft x] at h
  exact LinearMap.mem_ker.2 (sub_eq_self.1 h.symm)

/-- **Cancelling a disk.** Let `C` be a complex of finite projective modules over a local ring
`(R, 𝔪)`, and suppose the differential `d : Cⁱ ⟶ Cʲ`, with `i ≠ j`, sends some `y` outside
`𝔪 Cʲ` (so that `c.Rel i j`). Then `C` has a deformation retract `N`, with finite free terms,
whose ranks are those of `C` lowered by one in degrees `i` and `j`: chain maps `e.hom : N ⟶ C`
and `e.inv : C ⟶ N` with `e.hom ≫ e.inv = 𝟙 N` and `e.inv ≫ e.hom` homotopic to `𝟙 C`. -/
theorem exists_homotopyEquiv_of_d_apply_notMem [IsLocalRing R]
    (C : HomologicalComplex (ModuleCat.{v} R) c) [∀ k, Module.Projective R (C.X k)]
    [∀ k, Module.Finite R (C.X k)] {i j : ι} (hne : i ≠ j) {y : C.X i}
    (hy : (C.d i j).hom y ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R (C.X j))) :
    ∃ (N : HomologicalComplex (ModuleCat.{v} R) c) (e : HomotopyEquiv N C),
      e.hom ≫ e.inv = 𝟙 N ∧ (∀ k, Module.Free R (N.X k) ∧ Module.Finite R (N.X k)) ∧
      finrank R (N.X i) + 1 = finrank R (C.X i) ∧ finrank R (N.X j) + 1 = finrank R (C.X j) ∧
      ∀ k, k ≠ i → k ≠ j → finrank R (N.X k) = finrank R (C.X k) := by
  obtain ⟨s, hs⟩ := Module.isUnimodular_iff.1
    (Module.isUnimodular_iff_notMem_jacobson_smul_top.2
      (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal R]))
  obtain ⟨N, e, he, hi, hj, hk⟩ := C.exists_homotopyEquiv_of_comp_d_comp_eq
    (ModuleCat.ofHom (s.smulRight y)) hne (by ext; simp [hs])
  -- The term of `N` is the kernel of a linear form taking the value `1` in degrees `i` and `j`, and
  -- all of `C` elsewhere.
  have hsd : (s ∘ₗ (C.d i j).hom) y = 1 := hs
  obtain ⟨ei⟩ : Nonempty (N.X i ≃ₗ[R] LinearMap.ker (s ∘ₗ (C.d i j).hom)) := by
    rw [← LinearMap.ker_smulRight_of_apply_eq_one hsd]
    exact nonempty_linearEquiv_ker e he (hi.trans (by congr 1))
  obtain ⟨ej⟩ : Nonempty (N.X j ≃ₗ[R] LinearMap.ker s) := by
    rw [← LinearMap.ker_smulRight_of_apply_eq_one hs]
    exact nonempty_linearEquiv_ker e he (hj.trans (by congr 1; ext; simp))
  have ek (k : ι) (h₁ : k ≠ i) (h₂ : k ≠ j) : Nonempty (N.X k ≃ₗ[R] C.X k) :=
    (nonempty_linearEquiv_ker (q := 0) e he ((hk k h₁ h₂).trans (by simp))).map
      (·.trans (LinearEquiv.ofTop _ LinearMap.ker_zero))
  refine ⟨N, e, he, fun k ↦ ?_, ?_, ?_, fun k h₁ h₂ ↦ (ek k h₁ h₂).some.finrank_eq⟩
  · by_cases h₁ : k = i
    · subst h₁
      have := TauCeti.IsLocalRing.free_ker_of_apply_eq_one hsd
      have := LinearMap.finite_ker_of_apply_eq_one hsd
      exact ⟨.of_equiv ei.symm, .equiv ei.symm⟩
    by_cases h₂ : k = j
    · subst h₂
      have := TauCeti.IsLocalRing.free_ker_of_apply_eq_one hs
      have := LinearMap.finite_ker_of_apply_eq_one hs
      exact ⟨.of_equiv ej.symm, .equiv ej.symm⟩
    obtain ⟨f⟩ := ek k h₁ h₂
    have : Module.Free R (C.X k) := Module.free_of_projective_of_isLocalRing
    exact ⟨.of_equiv f.symm, .equiv f.symm⟩
  · rw [ei.finrank_eq, TauCeti.IsLocalRing.finrank_ker_add_one_of_apply_eq_one hsd]
  · rw [ej.finrank_eq, TauCeti.IsLocalRing.finrank_ker_add_one_of_apply_eq_one hs]

/-- **Minimal deformation retracts.** A complex `C` of finite projective modules over a local ring,
with finitely many nonzero terms and indexed by a shape without loops, retracts by deformation onto
a minimal complex `N` of finite free modules: there are chain maps `e.hom : N ⟶ C` and
`e.inv : C ⟶ N` with `e.hom ≫ e.inv = 𝟙 N` and `e.inv ≫ e.hom` homotopic to `𝟙 C`. As a
retract, `N` vanishes in every degree where `C` does. -/
theorem exists_isMinimal_homotopyEquiv [IsLocalRing R] (hc : ∀ k, ¬ c.Rel k k)
    (C : HomologicalComplex (ModuleCat.{v} R) c) [∀ k, Module.Projective R (C.X k)]
    [∀ k, Module.Finite R (C.X k)] (hC : {k | ¬ IsZero (C.X k)}.Finite) :
    ∃ (N : HomologicalComplex (ModuleCat.{v} R) c) (e : HomotopyEquiv N C),
      N.IsMinimal ∧ e.hom ≫ e.inv = 𝟙 N ∧ (∀ k, IsZero (C.X k) → IsZero (N.X k)) ∧
        ∀ k, Module.Free R (N.X k) ∧ Module.Finite R (N.X k) := by
  set S := hC.toFinset
  -- Induction on the total rank `∑ k ∈ S, rank Cᵏ`, over complexes vanishing outside `S`.
  suffices H : ∀ (n : ℕ) (C : HomologicalComplex (ModuleCat.{v} R) c)
      [∀ k, Module.Projective R (C.X k)] [∀ k, Module.Finite R (C.X k)],
      (∀ k ∉ S, IsZero (C.X k)) → ∑ k ∈ S, finrank R (C.X k) ≤ n →
      ∃ (N : HomologicalComplex (ModuleCat.{v} R) c) (e : HomotopyEquiv N C),
        N.IsMinimal ∧ e.hom ≫ e.inv = 𝟙 N ∧ (∀ k, IsZero (C.X k) → IsZero (N.X k)) ∧
          ∀ k, Module.Free R (N.X k) ∧ Module.Finite R (N.X k) from
    H _ C (fun k hk ↦ by simpa [S] using hk) le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C _ _ hCS hn
  by_cases hmin : C.IsMinimal
  · exact ⟨C, HomotopyEquiv.refl C, hmin, by simp, fun _ h ↦ h,
      fun k ↦ ⟨Module.free_of_projective_of_isLocalRing, inferInstance⟩⟩
  simp only [isMinimal_iff_range_le_maximalIdeal_smul, not_forall, not_le_iff_exists_mem_notMem,
    LinearMap.mem_range] at hmin
  obtain ⟨i, j, _, ⟨y, rfl⟩, hy⟩ := hmin
  have hij := rel_of_d_apply_notMem hy
  have hne : i ≠ j := fun h ↦ hc i (h ▸ hij)
  obtain ⟨N, e, he, hN, hNi, hNj, hNk⟩ := C.exists_homotopyEquiv_of_d_apply_notMem hne hy
  have : ∀ k, Module.Projective R (N.X k) := fun k ↦ have := (hN k).1; inferInstance
  have : ∀ k, Module.Finite R (N.X k) := fun k ↦ (hN k).2
  -- `N` is a retract of `C` in each degree, so it vanishes where `C` does.
  have hNC (k : ι) (hk : IsZero (C.X k)) : IsZero (N.X k) := by
    have : IsSplitMono (e.hom.f k) := IsSplitMono.mk' ⟨e.inv.f k, by rw [← comp_f, he, id_f]⟩
    exact hk.of_mono (e.hom.f k)
  -- The total rank drops, since it drops in degree `i`, where `C` does not vanish.
  have hlt : ∑ k ∈ S, finrank R (N.X k) < ∑ k ∈ S, finrank R (C.X k) := by
    have hiS : i ∈ S := by
      by_contra hiS
      have : Subsingleton (C.X i) := ModuleCat.subsingleton_of_isZero (hCS i hiS)
      exact hy (by simp [Subsingleton.elim y 0])
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, hiS, by lia⟩
    by_cases h₁ : k = i
    · subst h₁; lia
    by_cases h₂ : k = j
    · subst h₂; lia
    exact (hNk k h₁ h₂).le
  obtain ⟨N', e', hN', he', hN'N, hfree⟩ :=
    ih _ (lt_of_lt_of_le hlt hn) N (fun k hk ↦ hNC k (hCS k hk)) le_rfl
  exact ⟨N', e'.trans e, hN', by simp [reassoc_of% he, he'], fun k hk ↦ hN'N k (hNC k hk),
    hfree⟩

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **Minimal deformation retracts of bounded complexes.** A cochain complex of finite projective
modules over a local ring, concentrated in degrees `a ≤ k ≤ b`, retracts by deformation onto a
minimal complex of finite free modules concentrated in the same degrees. -/
theorem exists_isMinimal_homotopyEquiv (C : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [C.IsStrictlyGE a] [C.IsStrictlyLE b] [∀ k, Module.Projective R (C.X k)]
    [∀ k, Module.Finite R (C.X k)] :
    ∃ (N : CochainComplex (ModuleCat.{v} R) ℤ) (e : HomotopyEquiv N C),
      N.IsMinimal ∧ e.hom ≫ e.inv = 𝟙 N ∧ N.IsStrictlyGE a ∧ N.IsStrictlyLE b ∧
        ∀ k, Module.Free R (N.X k) ∧ Module.Finite R (N.X k) := by
  obtain ⟨N, e, hN, he, hzero, hfree⟩ := HomologicalComplex.exists_isMinimal_homotopyEquiv
    (fun k ↦ by simp) C (C.finite_setOf_not_isZero_X a b)
  refine ⟨N, e, hN, he, (isStrictlyGE_iff N a).2 fun k hk ↦ hzero k
    (C.isZero_of_isStrictlyGE a k hk), (isStrictlyLE_iff N b).2 fun k hk ↦ hzero k
    (C.isZero_of_isStrictlyLE b k hk), hfree⟩

end CochainComplex
