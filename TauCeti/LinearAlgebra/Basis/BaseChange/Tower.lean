/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.BaseChange.Jacobson
public import TauCeti.RingTheory.TowerLimit
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Compatible bases in towers of finite projective modules

In a tower of finite projective modules, `Module.Basis.exists_compatible_of_ker_le_jacobson`
lifts a chosen basis at stage zero to compatible bases at all stages. The ring maps must be
surjective and reflect units, and the semilinear module maps must be surjective with kernels
contained in the Jacobson radicals of their source modules.

`TauCeti.IsRingTowerLimit.exists_basis_coe_eq` shows that a finite family in a module over
the limit ring is a basis if it projects to a basis at every stage and the module projections
are compatible and jointly injective.

Applied degree by degree, these results give bases for the terms of the limit complex in the
proof of [Stacks Project, Tag 0CQF](https://stacks.math.columbia.edu/tag/0CQF).
-/

public section

open Module Submodule TauCeti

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
