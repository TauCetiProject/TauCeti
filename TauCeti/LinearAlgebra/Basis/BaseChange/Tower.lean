/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.RingTheory.TowerLimit
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Compatible bases in towers of finite projective modules

Along a surjective ring map reflecting units, prescribed lifts of a basis of the reduction
of a finite projective module form a basis. In fact it suffices that the semilinear map
have kernel in the module radical. For scalar extension along a surjection this follows
from `IsBaseChange.iff_of_surjective_algebraMap` and `Ring.jacobson_smul_top_le`, since
the ring kernel lies in the Jacobson radical. The linear combination map of the lifts is then a
projective cover of a projective module.

Applied in each degree of a tower of complexes, this gives bases indexed by the same set
at every stage, with transitions acting coordinatewise by the ring maps. These are the
coordinates used to take termwise limits in the proof of
[Stacks Project, Tag 0CQF](https://stacks.math.columbia.edu/tag/0CQF).
-/

public section

open Module Submodule TauCeti

namespace LinearMap

variable {R S M N ι : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {σ : R →+* S} [RingHomSurjective σ] [IsLocalHom σ]
  [Module.Finite R M] [Module.Projective R M]

/-- Prescribed lifts of a basis along a semilinear map with radical kernel form a basis
of the finite projective source if the scalar map is surjective and reflects units. -/
theorem exists_basis_coe_eq_of_ker_le_jacobson (f : M →ₛₗ[σ] N)
    (hk : f.ker ≤ Module.jacobson R M) (b : Basis ι S N) (v : ι → M)
    (hv : ∀ i, f (v i) = b i) : ∃ e : Basis ι R M, ⇑e = v := by
  have hm : (span R (Set.range v)).map f = ⊤ := by
    have he : f ∘ v = ⇑b := funext hv
    rw [map_span, ← Set.range_comp, he, b.span_eq]
  have hs : span R (Set.range v) = ⊤ := by
    apply (isSuperfluous_of_le_jacobson hk).eq_top_of_sup_eq_top
    rw [sup_comm, ← comap_map_eq, hm, comap_top]
  refine ⟨Basis.mk ?_ hs.ge, Basis.coe_mk ..⟩
  rcases subsingleton_or_nontrivial S with hS | hS
  · have : Subsingleton R := subsingleton_iff_zero_eq_one.mp (isUnit_zero_iff.mp
      (isUnit_of_map_unit σ 0 (by rw [Subsingleton.elim (σ 0) 1]; exact isUnit_one)))
    exact linearIndependent_of_subsingleton
  have : Module.Finite S N := Module.Finite.of_surjective f (by
    rw [← range_eq_top, ← Submodule.map_top, ← hs, hm])
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let g := Fintype.linearCombination R v
  have hg : IsProjectiveCover g := by
    refine ⟨inferInstance, range_eq_top.mp ((Fintype.range_linearCombination R v).trans hs),
      isSuperfluous_of_le_jacobson ?_⟩
    intro x hx
    have h : ∑ i, σ (x i) • b i = 0 := by
      simpa only [g, Fintype.linearCombination_apply, map_sum, map_smulₛₗ, hv, map_zero]
        using congrArg f (mem_ker.mp hx)
    have hx' := Fintype.linearIndependent_iff.mp b.linearIndependent (σ ∘ x) h
    apply Ring.jacobson_smul_top_le R (ι → R)
    rw [(Pi.basisFun R ι).mem_smul_top_iff]
    intro i
    apply TauCeti.Ring.ker_le_jacobson_of_isLocalHom σ
    rw [Pi.basisFun_repr, RingHom.mem_ker]
    exact hx' i
  exact linearIndependent_iff_injective_fintypeLinearCombination.mpr hg.bijective_of_projective.1

end LinearMap

variable {A M : ℕ → Type*} [∀ n, Ring (A n)] [∀ n, AddCommGroup (M n)]
  [∀ n, Module (A n) (M n)] {τ : ∀ n, A (n + 1) →+* A n} {ι : Type*}

/-- A chosen basis at stage zero lifts through an entire tower of finite projective
modules with surjective transitions having radical kernels. The ring transitions must
be surjective and reflect units. Only the positive stages need separate finiteness
and projectivity hypotheses. -/
theorem Module.Basis.exists_compatible_of_ker_le_jacobson (b : Basis ι (A 0) (M 0))
    (f : ∀ n, M (n + 1) →ₛₗ[τ n] M n)
    (hs : ∀ n, Function.Surjective (τ n)) (hl : ∀ n, IsLocalHom (τ n))
    (hf : ∀ n, Function.Surjective (f n)) (hk : ∀ n, (f n).ker ≤ Module.jacobson _ _)
    (hfin : ∀ n, Module.Finite (A (n + 1)) (M (n + 1)))
    (hproj : ∀ n, Module.Projective (A (n + 1)) (M (n + 1))) :
    ∃ e : ∀ n, Basis ι (A n) (M n), e 0 = b ∧ ∀ n i, f n (e (n + 1) i) = e n i := by
  have step (n : ℕ) (c : Basis ι (A n) (M n)) :
      ∃ d : Basis ι (A (n + 1)) (M (n + 1)), ∀ i, f n (d i) = c i := by
    have : RingHomSurjective (τ n) := ⟨hs n⟩
    choose v hv using fun i ↦ hf n (c i)
    obtain ⟨d, hd⟩ := (f n).exists_basis_coe_eq_of_ker_le_jacobson (hk n) c v hv
    exact ⟨d, by rw [hd]; exact hv⟩
  choose next hnext using step
  -- The recursion preserves the given basis at zero by construction.
  let e := Nat.rec (motive := fun n ↦ Basis ι (A n) (M n)) b next
  exact ⟨e, rfl, fun n ↦ hnext n (e n)⟩

/-- Over the limit ring, a finite family projecting to bases at every stage is a basis
provided the module projections are compatible and jointly injective. In particular this
applies to the family of compatible basis vectors in a termwise inverse limit. -/
theorem TauCeti.IsRingTowerLimit.exists_basis_coe_eq {R L : Type*} [Ring R]
    [AddCommGroup L] [Module R L] {π : ∀ n, R →+* A n} (h : IsRingTowerLimit τ π)
    (f : ∀ n, M (n + 1) →ₛₗ[τ n] M n) (p : ∀ n, L →ₛₗ[π n] M n)
    (hp : ∀ n x, f n (p (n + 1) x) = p n x)
    (hinj : Function.Injective fun x ↦ fun n ↦ p n x)
    [Finite ι] (b : ∀ n, Basis ι (A n) (M n)) (v : ι → L)
    (hv : ∀ n i, p n (v i) = b n i) : ∃ e : Basis ι R L, ⇑e = v := by
  let := Fintype.ofFinite ι
  refine ⟨Basis.mk ?_ ?_, Basis.coe_mk ..⟩
  · refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ h.ext fun n ↦ ?_
    have hz : ∑ j, π n (a j) • b n j = 0 := by
      simpa only [map_sum, map_smulₛₗ, hv, map_zero] using congrArg (p n) ha
    rw [map_zero]
    exact Fintype.linearIndependent_iff.mp (b n).linearIndependent (π n ∘ a) hz i
  · intro x _
    have hc (i : ι) (n : ℕ) :
        τ n ((b (n + 1)).repr (p (n + 1) x) i) = (b n).repr (p n x) i := by
      have he : f n = (b (n + 1)).semilinearMap (τ n) (b n) := by
        apply (b (n + 1)).ext
        intro j
        rw [Basis.semilinearMap_apply_self, ← hv, ← hv, hp]
      rw [← hp n x, he, Basis.repr_semilinearMap_apply]
    choose a ha using fun i ↦ (h.existsUnique (fun n ↦ (b n).repr (p n x) i) (hc i)).exists
    have he : ∑ i, a i • v i = x := by
      apply hinj
      funext n
      simp only [map_sum, map_smulₛₗ, hv, ha, Basis.sum_repr]
    rw [← he]
    exact Submodule.sum_mem _ fun i _ ↦ smul_mem _ _ (subset_span (Set.mem_range_self i))
