/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.Exponent.Coprime

/-!
# Modules with bounded power torsion

Let `a` be an element of a commutative ring `R`. An `R`-module `M` has *bounded `a`-power torsion*
if a single power of `a` kills every element of `M` that is killed by some power of `a`. For `a = p`
a prime number this is the condition of bounded `p^∞`-torsion. It holds if `a` acts injectively
on `M`, if a power of `a` kills `M`, and if `M` is noetherian. An abelian group of finite exponent
has bounded `n`-power torsion for every natural number `n`. The condition passes to submodules and
finite products, and to the tensor product with a flat module; it fails for infinite products, for
instance for `p` acting on `∏ n, ℤ/pⁿ`.

`TauCeti.HasBoundedPowTorsion a` asks this of every finitely generated `R`-module at once. It is a
condition on `a` alone, stronger than bounded `a`-power torsion of `R`.

## Main definitions

* `TauCeti.Module.HasBoundedPowTorsion M a`: a power of `a` kills the `a`-power torsion of `M`.

## Main results

* `TauCeti.Module.hasBoundedPowTorsion_iff_torsion'_le`: the condition in terms of torsion
  submodules.
* `TauCeti.Module.HasBoundedPowTorsion.of_isNoetherian`: noetherian modules have bounded power
  torsion.
* `AddMonoid.ExponentExists.hasBoundedPowTorsion`: groups of finite exponent have bounded power
  torsion.
* `TauCeti.Module.HasBoundedPowTorsion.of_forall_eq_zero`: bounded power torsion passes to a module
  that embeds in a finite product of modules having it, and
  `TauCeti.Module.hasBoundedPowTorsion_pi_iff` is the case of the product itself.
* `TauCeti.Module.HasBoundedPowTorsion.tensorProduct`: bounded power torsion passes to `M ⊗[R] N`
  for `N` flat, and `TauCeti.Module.HasBoundedPowTorsion.of_flat` from `R` to every flat module.
* `TauCeti.Module.hasBoundedPowTorsion_algebraMap_iff`: independence of the base ring, and
  `TauCeti.Module.hasBoundedPowTorsion_natCast_iff` for natural numbers.
* `TauCeti.Module.not_hasBoundedPowTorsion_pi_zmod`: `∏ n, ℤ/pⁿ` does not have bounded `p`-power
  torsion.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace Module

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable (M) in
/-- An `R`-module `M` has *bounded `a`-power torsion* if there is an `n` such that `a ^ n` kills
every element of `M` killed by some power of `a`. -/
def HasBoundedPowTorsion (a : R) : Prop :=
  ∃ n : ℕ, ∀ (x : M) (k : ℕ), a ^ k • x = 0 → a ^ n • x = 0

variable {a : R}

/-- The defining condition of `TauCeti.Module.HasBoundedPowTorsion`. -/
theorem hasBoundedPowTorsion_iff :
    HasBoundedPowTorsion M a ↔ ∃ n : ℕ, ∀ (x : M) (k : ℕ), a ^ k • x = 0 → a ^ n • x = 0 :=
  Iff.rfl

namespace HasBoundedPowTorsion

/-- A module on which `a` acts injectively has bounded `a`-power torsion. -/
theorem of_isSMulRegular (h : IsSMulRegular M a) : HasBoundedPowTorsion M a :=
  ⟨0, fun x k hx ↦ by
    rw [h.pow k (hx.trans (smul_zero _).symm), smul_zero]⟩

/-- A module killed by a power of `a` has bounded `a`-power torsion. -/
theorem of_forall_pow_smul_eq_zero {n : ℕ} (h : ∀ x : M, a ^ n • x = 0) :
    HasBoundedPowTorsion M a :=
  ⟨n, fun x _ _ ↦ h x⟩

/-- If finitely many linear maps `f i : M → N i` are jointly injective and every `N i` has bounded
`a`-power torsion, then so has `M`. -/
theorem of_forall_eq_zero {ι : Type*} [Finite ι] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (N i)] (h : ∀ i, HasBoundedPowTorsion (N i) a) (f : ∀ i, M →ₗ[R] N i)
    (hf : ∀ x, (∀ i, f i x = 0) → x = 0) : HasBoundedPowTorsion M a := by
  have := Fintype.ofFinite ι
  choose n hn using h
  refine ⟨∑ i, n i, fun x k hx ↦ hf _ fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum_of_canonicallyOrdered
    (f := n) (Finset.mem_univ i))
  rw [map_smul, hm, pow_add, mul_smul, hn i (f i x) k (by rw [← map_smul, hx, map_zero]), smul_zero]

/-- Bounded power torsion passes to a module that embeds in one having it. -/
theorem of_injective (h : HasBoundedPowTorsion N a) (f : M →ₗ[R] N) (hf : Function.Injective f) :
    HasBoundedPowTorsion M a :=
  of_forall_eq_zero (ι := Unit) (fun _ ↦ h) (fun _ ↦ f)
    fun _ hx ↦ hf ((hx ()).trans (map_zero f).symm)

end HasBoundedPowTorsion

/-- Bounded power torsion is invariant under linear equivalences. -/
theorem _root_.LinearEquiv.hasBoundedPowTorsion_iff (e : M ≃ₗ[R] N) :
    HasBoundedPowTorsion M a ↔ HasBoundedPowTorsion N a :=
  ⟨fun h ↦ h.of_injective e.symm.toLinearMap e.symm.injective,
    fun h ↦ h.of_injective e.toLinearMap e.injective⟩

/-- A finite product of modules has bounded `a`-power torsion exactly when every factor has. -/
@[simp]
theorem hasBoundedPowTorsion_pi_iff {ι : Type*} [Finite ι] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] :
    HasBoundedPowTorsion (∀ i, N i) a ↔ ∀ i, HasBoundedPowTorsion (N i) a := by
  classical
  exact ⟨fun h i ↦ h.of_injective (LinearMap.single R N i) (Pi.single_injective i),
    fun h ↦ .of_forall_eq_zero h LinearMap.proj fun _ hx ↦ funext hx⟩

/-- Bounded `n`-power torsion for a natural number `n` does not depend on whether `n` acts as a
natural number or as an element of `R`. -/
@[simp]
theorem hasBoundedPowTorsion_natCast_iff {n : ℕ} :
    HasBoundedPowTorsion M (n : R) ↔ HasBoundedPowTorsion M n := by
  simp only [hasBoundedPowTorsion_iff, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- **A commutative monoid of finite exponent has bounded `n`-power torsion** for every natural
number `n`, prime or not. -/
theorem _root_.AddMonoid.ExponentExists.hasBoundedPowTorsion {M : Type*} [AddCommMonoid M]
    (hM : AddMonoid.ExponentExists M) (n : ℕ) : HasBoundedPowTorsion M n := by
  obtain ⟨N, m, hm, h⟩ := hM.exists_coprime_forall_pow_mul_nsmul_eq_zero n
  exact ⟨N, fun x k hx ↦ AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent hm (h x)
    (AddCommMonoid.mem_primaryComponent.mpr ⟨k, hx⟩)⟩

end Semiring

section Algebra

variable {R S M : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M]

/-- For an `S`-module `M` and an `R`-algebra `S`, bounded `a`-power torsion of `M` may be tested
over `R` or over `S`. -/
@[simp]
theorem hasBoundedPowTorsion_algebraMap_iff {a : R} :
    HasBoundedPowTorsion M (algebraMap R S a) ↔ HasBoundedPowTorsion M a := by
  simp only [hasBoundedPowTorsion_iff, ← map_pow, algebraMap_smul]

end Algebra

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a : R}

/-- `M` has bounded `a`-power torsion exactly when its `a`-power torsion submodule is contained in
the submodule of elements killed by a fixed power of `a`. -/
theorem hasBoundedPowTorsion_iff_torsion'_le :
    HasBoundedPowTorsion M a ↔
      ∃ n : ℕ, Submodule.torsion' R M (Submonoid.powers a) ≤ Submodule.torsionBy R M (a ^ n) := by
  simp only [hasBoundedPowTorsion_iff, IsMemLE.le_iff_mem_imp_mem,
    Submodule.mem_torsion'_powers_iff, Submodule.mem_torsionBy_iff, forall_exists_index]

/-- Noetherian modules have bounded power torsion. -/
theorem HasBoundedPowTorsion.of_isNoetherian [IsNoetherian R M] (a : R) :
    HasBoundedPowTorsion M a := by
  -- The submodules of elements killed by `a ^ k` form an increasing sequence, which is stationary.
  let chain : ℕ →o Submodule R M := ⟨_, Submodule.monotone_torsionBy_pow R M a⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹_› chain
  refine ⟨n, fun x k hx ↦ (Submodule.mem_torsionBy_iff (a ^ n) x).mp ?_⟩
  have hk : x ∈ chain (max n k) :=
    chain.monotone (le_max_right n k) ((Submodule.mem_torsionBy_iff (a ^ k) x).mpr hx)
  exact (hn _ (le_max_left n k)).ge hk

end CommSemiring

section Flat

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {a : R}

/-- **Bounded power torsion passes to the tensor product with a flat module.** -/
theorem HasBoundedPowTorsion.tensorProduct (h : HasBoundedPowTorsion M a) [Module.Flat R N] :
    HasBoundedPowTorsion (M ⊗[R] N) a := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun x k hx ↦ ?_⟩
  -- As `N` is flat, the elements of `M ⊗[R] N` killed by `a ^ k` come from `M[a ^ k] ⊗[R] N`.
  have hsmul : (LinearMap.lsmul R M (a ^ k)).rTensor N = a ^ k • LinearMap.id :=
    TensorProduct.ext' fun m b ↦ by simp [TensorProduct.smul_tmul']
  have hexact : Function.Exact (Submodule.torsionBy R M (a ^ k)).subtype
      (LinearMap.lsmul R M (a ^ k)) := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.torsionBy_eq_ker_lsmul]
  obtain ⟨y, rfl⟩ := (Module.Flat.rTensor_exact N hexact x).mp <| by
    rw [hsmul, LinearMap.smul_apply, LinearMap.id_apply, hx]
  clear hx
  induction y with
  | add y z hy hz => rw [map_add, smul_add, hy, hz, add_zero]
  | tmul m b =>
    rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', Submodule.subtype_apply,
      hn _ k ((Submodule.mem_torsionBy_iff _ _).mp m.property), TensorProduct.zero_tmul]

/-- If `R` has bounded `a`-power torsion, then so has every flat `R`-module. -/
theorem HasBoundedPowTorsion.of_flat (h : HasBoundedPowTorsion R a) [Module.Flat R N] :
    HasBoundedPowTorsion N a :=
  (TensorProduct.lid R N).hasBoundedPowTorsion_iff.mp h.tensorProduct

end Flat

/-- For `1 < p`, the infinite product `∏ n, ℤ/pⁿ` does not have bounded `p`-power torsion. -/
theorem not_hasBoundedPowTorsion_pi_zmod {p : ℕ} (hp : 1 < p) :
    ¬ HasBoundedPowTorsion (∀ n : ℕ, ZMod (p ^ n)) p := by
  classical
  rintro ⟨n, hn⟩
  have h := congr_fun (hn (Pi.single (n + 1) 1) (n + 1) ?_) (n + 1)
  · rw [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, nsmul_one, ZMod.natCast_eq_zero_iff,
      Nat.pow_dvd_pow_iff_le_right hp] at h
    omega
  · rw [← Pi.single_smul, nsmul_one, ZMod.natCast_self, Pi.single_zero]

end Module

end TauCeti
