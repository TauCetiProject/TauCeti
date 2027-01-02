/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.OfEnd
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.Derivation.Basic

/-!
# The symmetric algebra of a Lie module and its invariants

Let `L` be a Lie algebra over a commutative ring `R` and `M` a Lie module. Each endomorphism
`m ↦ ⁅x, m⁆` of `M` extends uniquely to a derivation of the symmetric algebra `S(M)`, and these
derivations preserve brackets, so `S(M)` is again a Lie module over `L` and the generic Lie-module
API applies to it. For `M = L` this is the adjoint action of `L` on `S(L)`; for the dual `M = L*`,
with Mathlib's contragredient action `⁅x, φ⁆ = -φ ∘ ad x`, it is the coadjoint action on `S(L*)`,
the algebra of polynomial functions on `L`. The action is natural in `M`, and for the adjoint
action also in `L`.

The elements of `S(M)` killed by every derivation `⁅x, -⁆` form a subalgebra, the **Lie
invariants** `S(M)^L`. The derivations preserve each homogeneous degree, so the homogeneous
components of an invariant are again invariant. A Lie module equivalence `M ≃ N` induces an
algebra equivalence `S(M) ≃ S(N)` intertwining the two actions, which therefore carries `S(M)^L`
onto `S(N)^L`; likewise a Lie algebra equivalence `L ≃ L'` carries the adjoint invariants `S(L)^L`
onto `S(L')^{L'}`.

For a finite-dimensional semisimple Lie algebra over an algebraically closed field of
characteristic zero, the invariants `S(L)^L` are the leading symbols of the centre of the
enveloping algebra, and Chevalley's restriction theorem identifies the invariant polynomial
functions `S(L*)^L` with the Weyl-invariant polynomial functions on a Cartan subalgebra.

## Main definitions

* `TauCeti.SymmetricAlgebra.lieModuleDerivation`: the action of `L` on `S(M)` by derivations.
* `TauCeti.SymmetricAlgebra.instLieRingModule`, `TauCeti.SymmetricAlgebra.instLieModule`: `S(M)`
  is a Lie module over `L` through these derivations, with
  `TauCeti.SymmetricAlgebra.lie_eq_lieModuleDerivation` identifying the bracket.
* `TauCeti.SymmetricAlgebra.lieInvariants`: the subalgebra `S(M)^L` of Lie invariants.
* `TauCeti.SymmetricAlgebra.homogeneousLieInvariant`: the homogeneous invariants `S^n(M)^L` of
  degree `n`.
* `TauCeti.SymmetricAlgebra.gradedAlgebraLieInvariants`: the grading of the algebra `S(M)^L` by its
  homogeneous parts.
* `LieModuleEquiv.lieInvariantsEquiv`: `S(M)^L ≃ₐ S(N)^L` for a Lie module equivalence `M ≃ N`.
* `TauCeti.SymmetricAlgebra.lieInvariantsCongr`: `S(L)^L ≃ₐ S(L')^{L'}` for a Lie algebra
  equivalence `L ≃ L'`.

## Main results

* `TauCeti.SymmetricAlgebra.lieModuleDerivation_ι`: `x` sends a generator `ι m` to `ι ⁅x, m⁆`.
* `TauCeti.SymmetricAlgebra.lieModuleDerivation_pderiv`: the commutator of the action of `x` with
  the derivative along a linear form `φ` is the derivative along `⁅x, φ⁆`.
* `TauCeti.SymmetricAlgebra.lift_lieModuleDerivation`: the derivative of a function along the
  action of `x`, evaluated at a linear form.
* `LieModuleHom.map_apply_lieModuleDerivation`: naturality under Lie module maps.
* `LieHom.map_apply_lieModuleDerivation`: naturality of the adjoint action under Lie algebra maps.
* `TauCeti.SymmetricAlgebra.lieModuleDerivation_mem_homogeneousSubmodule`: the action preserves
  each homogeneous degree.
* `TauCeti.SymmetricAlgebra.mem_lieInvariants_iff_mem_maxTrivSubmodule`: the invariants are the
  maximal trivial submodule of the Lie module `S(M)`.
* `TauCeti.SymmetricAlgebra.ι_mem_lieInvariants_iff` and
  `TauCeti.SymmetricAlgebra.ι_mem_lieInvariants_iff_apply_lie_eq_zero`: the invariants of degree
  one are the generators of the vectors killed by `L`, and on `M*` the linear functions vanishing
  on all brackets.
* `TauCeti.SymmetricAlgebra.decompose_mem_lieInvariants_iff`: an element is invariant exactly when
  all of its homogeneous components are.
* `LieModuleEquiv.map_lieInvariants`: a Lie module equivalence carries the invariants
  onto the invariants.
* `LieEquiv.map_mem_lieInvariants_iff`, `LieEquiv.map_lieInvariants`: transport of the adjoint
  invariants along a Lie algebra equivalence.
* `TauCeti.SymmetricAlgebra.lift_eval_eq_zero_of_mem_homogeneousLieInvariant`,
  `TauCeti.SymmetricAlgebra.lift_eval_eq_zero_of_mem_lieInvariants`: an invariant polynomial
  function on `M` of positive degree, respectively with zero constant term, vanishes at every
  eigenvector `⁅y, x⁆ = a • x` of a nonzero eigenvalue `a`, by Euler's identity.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.1 and
  §23.3, where `L` acts on `S(L)` and on the polynomial functions `S(L*)` by derivations.
* J. Dixmier, *Enveloping Algebras*, §2.4.
-/

public section

namespace TauCeti.SymmetricAlgebra

open _root_.SymmetricAlgebra

universe u v w w'

variable (R : Type u) (L : Type v) (M : Type w) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

local notation "S" => SymmetricAlgebra R M
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The action by derivations -/

/-- The action of `L` on the symmetric algebra of a Lie module `M`, by derivations: `x` acts by the
derivation extending the endomorphism `m ↦ ⁅x, m⁆` of `M`. For `M = L` this is the adjoint action
of `L` on `S(L)`, by the derivations extending `LieAlgebra.ad`. -/
noncomputable def lieModuleDerivation : L →ₗ⁅R⁆ Derivation R S S :=
  (derivationOfEnd R M).comp (LieModule.toEnd R L M)

/-- The derivation by which `x` acts is the derivation induced by the endomorphism `⁅x, -⁆`. -/
theorem lieModuleDerivation_apply (x : L) :
    lieModuleDerivation R L M x = derivationOfEnd R M (LieModule.toEnd R L M x) :=
  (rfl)

/-- The action of `x` sends a symmetric generator `ι m` to `ι ⁅x, m⁆`. -/
@[simp]
theorem lieModuleDerivation_ι (x : L) (m : M) :
    lieModuleDerivation R L M x (ι R M m) = ι R M ⁅x, m⁆ := by
  rw [lieModuleDerivation_apply, derivationOfEnd_ι, LieModule.toEnd_apply_apply]

/-- The symmetric algebra of `M` is a Lie ring module over `L` through the derivations
`lieModuleDerivation`. -/
noncomputable instance instLieRingModule : LieRingModule L S :=
  LieRingModule.compLieHom S (lieModuleDerivation R L M)

/-- The symmetric algebra of `M` is a Lie module over `L` through the derivations
`lieModuleDerivation`. -/
noncomputable instance instLieModule : LieModule R L S :=
  LieModule.compLieHom S (lieModuleDerivation R L M)

/-- The bracket of `x : L` with `p ∈ S(M)` is the derivation by which `x` acts, applied to `p`. -/
@[simp]
theorem lie_eq_lieModuleDerivation (x : L) (p : S) : ⁅x, p⁆ = lieModuleDerivation R L M x p :=
  (rfl)

/-- The action of `L` preserves each homogeneous submodule of the symmetric algebra. -/
theorem lieModuleDerivation_mem_homogeneousSubmodule (x : L) {n : ℕ} {p : S}
    (hp : p ∈ homogeneousSubmodule R M n) :
    lieModuleDerivation R L M x p ∈ homogeneousSubmodule R M n :=
  derivationOfEnd_mem_homogeneousSubmodule R M _ hp

/-- The action of `L` commutes with the projections onto the homogeneous components. -/
theorem lieModuleDerivation_decompose (x : L) (p : S) (n : ℕ) :
    lieModuleDerivation R L M x (DirectSum.decompose (homogeneousSubmodule R M) p n : S) =
      (DirectSum.decompose (homogeneousSubmodule R M) (lieModuleDerivation R L M x p) n : S) :=
  DirectSum.map_decompose_shift (homogeneousSubmodule R M) (homogeneousSubmodule R M)
    (lieModuleDerivation R L M x).toLinearMap.toAddMonoidHom id
    Function.injective_id (fun _ _ hq ↦ lieModuleDerivation_mem_homogeneousSubmodule R L M x hq)
    n p

section PDeriv

variable {R L M}

/-- The commutator of the action of `x : L` on `S(M)` with the derivative along a linear form `φ`
on `M` is the derivative along `⁅x, φ⁆`. -/
theorem lieModuleDerivation_pderiv (x : L) (φ : Module.Dual R M) (p : S) :
    lieModuleDerivation R L M x (pderiv φ p) =
      pderiv φ (lieModuleDerivation R L M x p) + pderiv ⁅x, φ⁆ p := by
  have h : ⁅lieModuleDerivation R L M x, pderiv φ⁆ = pderiv ⁅x, φ⁆ :=
    derivation_ext fun m ↦ by simp [Derivation.commutator_apply]
  rw [← h, Derivation.commutator_apply, add_sub_cancel]

/-- The action of `x : L` on a polynomial function, evaluated at a linear form `φ`, is minus the
derivative along the infinitesimal motion `⁅x, φ⁆` of `φ`. -/
theorem lift_lieModuleDerivation (x : L) (φ : Module.Dual R M) (p : S) :
    lift φ (lieModuleDerivation R L M x p) = -lift φ (pderiv ⁅x, φ⁆ p) := by
  induction p using _root_.SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul p q hp hq => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hq]; ring
  | add p q hp hq => simp only [map_add, hp, hq, neg_add]

end PDeriv

section Naturality

variable {R L M}

section LieModuleHom

variable {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The symmetric-algebra map induced by a morphism of Lie modules intertwines the actions. -/
theorem _root_.LieModuleHom.map_apply_lieModuleDerivation (f : M →ₗ⁅R,L⁆ N) (x : L) (p : S) :
    map R (f : M →ₗ[R] N) (lieModuleDerivation R L M x p) =
      lieModuleDerivation R L N x (map R (f : M →ₗ[R] N) p) :=
  map_apply_derivationOfEnd R (f : M →ₗ[R] N) (f := LieModule.toEnd R L M x)
    (g := LieModule.toEnd R L N x) (LinearMap.ext fun m ↦ by simp) p

end LieModuleHom

section LieHom

variable {L' : Type w'} [LieRing L'] [LieAlgebra R L']

/-- The symmetric-algebra map induced by a Lie algebra homomorphism intertwines the adjoint
actions. -/
theorem _root_.LieHom.map_apply_lieModuleDerivation (f : L →ₗ⁅R⁆ L') (x : L)
    (p : SymmetricAlgebra R L) :
    map R f.toLinearMap (lieModuleDerivation R L L x p) =
      lieModuleDerivation R L' L' (f x) (map R f.toLinearMap p) :=
  map_apply_derivationOfEnd R f.toLinearMap (f := LieModule.toEnd R L L x)
    (g := LieModule.toEnd R L' L' (f x)) (LinearMap.ext fun y ↦ by simp) p

end LieHom

end Naturality

/-! ### The invariants -/

/-- The **Lie invariants** `S(M)^L`: the elements of the symmetric algebra killed by the action of
every element of `L`. -/
noncomputable def lieInvariants : Subalgebra R S :=
  ⨅ x : L, (lieModuleDerivation R L M x).kerSubalgebra

variable {R L M}

/-- Membership in the invariants: `p` is killed by the action of every element of `L`. -/
theorem mem_lieInvariants {p : S} :
    p ∈ lieInvariants R L M ↔ ∀ x : L, lieModuleDerivation R L M x p = 0 := by
  simp [lieInvariants, Algebra.mem_iInf]

/-- The action of `L` kills the invariants. -/
@[simp]
theorem lieModuleDerivation_coe_lieInvariants (x : L) (p : lieInvariants R L M) :
    lieModuleDerivation R L M x p = 0 :=
  mem_lieInvariants.1 p.property x

/-- The invariants of `S(M)` are the vectors of the Lie module `S(M)` killed by `L`. -/
theorem mem_lieInvariants_iff_mem_maxTrivSubmodule {p : S} :
    p ∈ lieInvariants R L M ↔ p ∈ LieModule.maxTrivSubmodule R L S := by
  rw [mem_lieInvariants, LieModule.mem_maxTrivSubmodule]
  simp only [lie_eq_lieModuleDerivation]

/-- The generator `ι m` is invariant exactly when the vector `m` is killed by `L`. -/
@[simp]
theorem ι_mem_lieInvariants_iff {m : M} :
    ι R M m ∈ lieInvariants R L M ↔ ∀ x : L, ⁅x, m⁆ = 0 := by
  simp only [mem_lieInvariants, lieModuleDerivation_ι,
    map_eq_zero_iff _ (_root_.SymmetricAlgebra.ι_injective R M)]

/-- A linear function on `M` is killed by the contragredient action, so that its generator is an
invariant polynomial function on `M` of degree one, exactly when it vanishes on all brackets
`⁅x, m⁆`. For `M = L` these are the linear functions vanishing on `⁅L, L⁆`. -/
theorem ι_mem_lieInvariants_iff_apply_lie_eq_zero {φ : Module.Dual R M} :
    ι R (Module.Dual R M) φ ∈ lieInvariants R L (Module.Dual R M) ↔
      ∀ (x : L) (m : M), φ ⁅x, m⁆ = 0 := by
  simp [LinearMap.ext_iff]

/-- **The invariants are graded**: an element of the symmetric algebra is invariant exactly when
each of its homogeneous components is. -/
theorem decompose_mem_lieInvariants_iff {p : S} :
    (∀ n, (DirectSum.decompose (homogeneousSubmodule R M) p n : S) ∈ lieInvariants R L M) ↔
      p ∈ lieInvariants R L M := by
  simp only [mem_lieInvariants, lieModuleDerivation_decompose]
  refine ⟨fun h x ↦ ?_, fun h n x ↦ by simp [h x]⟩
  refine (DirectSum.decompose (homogeneousSubmodule R M)).injective ?_
  ext n
  simpa using h n x

/-- A homogeneous component of an invariant is invariant. -/
theorem decompose_mem_lieInvariants {p : S} (hp : p ∈ lieInvariants R L M) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule R M) p n : S) ∈ lieInvariants R L M :=
  decompose_mem_lieInvariants_iff.mpr hp n

variable (R L M) in
/-- The invariants are a homogeneous subalgebra of the symmetric algebra. -/
theorem isHomogeneous_lieInvariants :
    DirectSum.SetLike.IsHomogeneous (homogeneousSubmodule R M) (lieInvariants R L M) :=
  fun n _ hp ↦ decompose_mem_lieInvariants hp n

/-- The algebra of invariants is graded by its homogeneous parts. -/
noncomputable instance gradedAlgebraLieInvariants :
    GradedAlgebra ((lieInvariants R L M).grading (homogeneousSubmodule R M)) :=
  Subalgebra.gradedAlgebra (isHomogeneous_lieInvariants R L M)

variable (R L M) in
/-- The **homogeneous Lie invariants** `S^n(M)^L` of degree `n`: the invariants that are
homogeneous of degree `n`. -/
noncomputable def homogeneousLieInvariant (n : ℕ) : Submodule R S :=
  Subalgebra.toSubmodule (lieInvariants R L M) ⊓ homogeneousSubmodule R M n

/-- Membership in the homogeneous Lie invariants of degree `n`: `p` is invariant and homogeneous
of degree `n`. -/
@[simp]
theorem mem_homogeneousLieInvariant {n : ℕ} {p : S} :
    p ∈ homogeneousLieInvariant R L M n ↔
      p ∈ lieInvariants R L M ∧ p ∈ homogeneousSubmodule R M n :=
  Iff.rfl

section Equiv

variable {N : Type w'} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- The symmetric-algebra map induced by a Lie module equivalence intertwines the actions. -/
theorem _root_.LieModuleEquiv.map_apply_lieModuleDerivation (e : M ≃ₗ⁅R,L⁆ N) (x : L) (p : S) :
    map R ((e : M ≃ₗ[R] N) : M →ₗ[R] N) (lieModuleDerivation R L M x p) =
      lieModuleDerivation R L N x (map R ((e : M ≃ₗ[R] N) : M →ₗ[R] N) p) :=
  (e : M →ₗ⁅R,L⁆ N).map_apply_lieModuleDerivation x p

/-- An element is invariant exactly when its image under the symmetric-algebra map of a Lie module
equivalence is. -/
@[simp]
theorem _root_.LieModuleEquiv.map_mem_lieInvariants_iff (e : M ≃ₗ⁅R,L⁆ N) {p : S} :
    map R ((e : M ≃ₗ[R] N) : M →ₗ[R] N) p ∈ lieInvariants R L N ↔ p ∈ lieInvariants R L M := by
  rw [mem_lieInvariants, mem_lieInvariants]
  refine forall_congr' fun x ↦ ?_
  rw [← e.map_apply_lieModuleDerivation, ← mapEquiv_apply, EmbeddingLike.map_eq_zero_iff]

/-- **Transport of invariants**: the symmetric-algebra map of a Lie module equivalence carries the
invariants onto the invariants. -/
theorem _root_.LieModuleEquiv.map_lieInvariants (e : M ≃ₗ⁅R,L⁆ N) :
    (lieInvariants R L M).map (map R ((e : M ≃ₗ[R] N) : M →ₗ[R] N)) = lieInvariants R L N := by
  ext q
  rw [Subalgebra.mem_map]
  refine ⟨fun ⟨p, hp, hpq⟩ ↦ hpq ▸ e.map_mem_lieInvariants_iff.mpr hp, fun hq ↦ ?_⟩
  have hq' : map R ((e : M ≃ₗ[R] N) : M →ₗ[R] N) ((mapEquiv R (e : M ≃ₗ[R] N)).symm q) = q := by
    rw [← mapEquiv_apply, AlgEquiv.apply_symm_apply]
  exact ⟨_, e.map_mem_lieInvariants_iff.mp (hq'.symm ▸ hq), hq'⟩

/-- **Transport of invariants** along a Lie module equivalence `e : M ≃ N`: `S(M)^L ≃ₐ S(N)^L`, the
restriction of `SymmetricAlgebra.mapEquiv` of `e`. -/
noncomputable def _root_.LieModuleEquiv.lieInvariantsEquiv (e : M ≃ₗ⁅R,L⁆ N) :
    lieInvariants R L M ≃ₐ[R] lieInvariants R L N :=
  ((mapEquiv R (e : M ≃ₗ[R] N)).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ <| by rw [mapEquiv_toAlgHom, e.map_lieInvariants])

/-- `e.lieInvariantsEquiv` is the symmetric-algebra map of `e`. -/
@[simp]
theorem _root_.LieModuleEquiv.coe_lieInvariantsEquiv_apply (e : M ≃ₗ⁅R,L⁆ N)
    (p : lieInvariants R L M) :
    (e.lieInvariantsEquiv p : SymmetricAlgebra R N) =
      map R ((e : M ≃ₗ[R] N) : M →ₗ[R] N) p := by
  rw [LieModuleEquiv.lieInvariantsEquiv, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    AlgEquiv.subalgebraMap_apply_coe, mapEquiv_apply]

/-- The inverse of `e.lieInvariantsEquiv` is the restriction of the inverse of
`SymmetricAlgebra.mapEquiv` of `e`. -/
@[simp]
theorem _root_.LieModuleEquiv.coe_lieInvariantsEquiv_symm_apply (e : M ≃ₗ⁅R,L⁆ N)
    (q : lieInvariants R L N) :
    (e.lieInvariantsEquiv.symm q : SymmetricAlgebra R M) =
      (mapEquiv R (e : M ≃ₗ[R] N)).symm q := by
  rw [AlgEquiv.eq_symm_apply, mapEquiv_apply, ← e.coe_lieInvariantsEquiv_apply,
    AlgEquiv.apply_symm_apply]

end Equiv

section LieEquiv

variable {L' : Type w'} [LieRing L'] [LieAlgebra R L']

/-- The symmetric-algebra equivalence induced by the linear equivalence underlying a Lie algebra
equivalence `e` is the symmetric-algebra map of `e`. -/
theorem _root_.LieEquiv.coe_mapEquiv_toLinearEquiv (e : L ≃ₗ⁅R⁆ L') :
    ⇑(mapEquiv R e.toLinearEquiv) = map R e.toLinearMap :=
  -- the linear map underlying `e.toLinearEquiv` unfolds to `e.toLinearMap`
  funext (mapEquiv_apply R e.toLinearEquiv)

/-- An element of `S(L)` is invariant exactly when its image under the symmetric-algebra map of a
Lie algebra equivalence `L ≃ L'` is. -/
@[simp]
theorem _root_.LieEquiv.map_mem_lieInvariants_iff (e : L ≃ₗ⁅R⁆ L') {p : SymmetricAlgebra R L} :
    map R e.toLinearMap p ∈ lieInvariants R L' L' ↔ p ∈ lieInvariants R L L := by
  rw [mem_lieInvariants, mem_lieInvariants, e.surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [← e.toLieHom.map_apply_lieModuleDerivation, ← e.coe_mapEquiv_toLinearEquiv,
    EmbeddingLike.map_eq_zero_iff]

/-- **Transport of invariants**: the symmetric-algebra map of a Lie algebra equivalence `L ≃ L'`
carries the adjoint invariants `S(L)^L` onto `S(L')^{L'}`. -/
theorem _root_.LieEquiv.map_lieInvariants (e : L ≃ₗ⁅R⁆ L') :
    (lieInvariants R L L).map (map R e.toLinearMap) = lieInvariants R L' L' := by
  ext q
  rw [Subalgebra.mem_map]
  refine ⟨fun ⟨p, hp, hpq⟩ ↦ hpq ▸ e.map_mem_lieInvariants_iff.mpr hp, fun hq ↦ ?_⟩
  have hq' : map R e.toLinearMap ((mapEquiv R e.toLinearEquiv).symm q) = q := by
    rw [← e.coe_mapEquiv_toLinearEquiv, AlgEquiv.apply_symm_apply]
  exact ⟨_, e.map_mem_lieInvariants_iff.mp (hq'.symm ▸ hq), hq'⟩

variable (R) in
/-- **Transport of invariants** along a Lie algebra equivalence `e : L ≃ L'`:
`S(L)^L ≃ₐ S(L')^{L'}`, the restriction of `SymmetricAlgebra.mapEquiv` of `e`. -/
noncomputable def lieInvariantsCongr (e : L ≃ₗ⁅R⁆ L') :
    lieInvariants R L L ≃ₐ[R] lieInvariants R L' L' :=
  ((mapEquiv R e.toLinearEquiv).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ <| by
      rw [mapEquiv_toAlgHom]
      exact e.map_lieInvariants)

/-- `lieInvariantsCongr e` is the symmetric-algebra map of `e`. -/
@[simp]
theorem coe_lieInvariantsCongr_apply (e : L ≃ₗ⁅R⁆ L') (p : lieInvariants R L L) :
    (lieInvariantsCongr R e p : SymmetricAlgebra R L') = map R e.toLinearMap p := by
  rw [lieInvariantsCongr, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    AlgEquiv.subalgebraMap_apply_coe, e.coe_mapEquiv_toLinearEquiv]

/-- The inverse of `lieInvariantsCongr e` is the symmetric-algebra map of `e⁻¹`. -/
@[simp]
theorem coe_lieInvariantsCongr_symm_apply (e : L ≃ₗ⁅R⁆ L') (q : lieInvariants R L' L') :
    ((lieInvariantsCongr R e).symm q : SymmetricAlgebra R L) = map R e.symm.toLinearMap q := by
  obtain ⟨p, rfl⟩ := (lieInvariantsCongr R e).surjective q
  -- the composite of the symmetric-algebra maps of `e` and `e⁻¹` is the map of `e⁻¹ ∘ e = id`
  rw [AlgEquiv.symm_apply_apply, coe_lieInvariantsCongr_apply, ← AlgHom.comp_apply, map_comp_map,
    show e.symm.toLinearMap ∘ₗ e.toLinearMap = .id from LinearMap.ext e.symm_apply_apply, map_id,
    AlgHom.id_apply]

end LieEquiv

/-! ### Vanishing at eigenvectors -/

section Eigenvector

open Module LieModule

variable {R L M : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **A homogeneous invariant polynomial function of positive degree vanishes at every eigenvector
of a nonzero eigenvalue.** If `p` on the Lie module `M` is invariant and homogeneous of degree
`n ≠ 0`, and `⁅y, x⁆ = a • x` with `a ≠ 0`, then `p (x) = 0`. -/
theorem lift_eval_eq_zero_of_mem_homogeneousLieInvariant {n : ℕ} (hn : n ≠ 0)
    {p : _root_.SymmetricAlgebra R (Dual R M)} (hp : p ∈ homogeneousLieInvariant R L (Dual R M) n)
    {y : L} {x : M} {a : R} (hyx : ⁅y, x⁆ = a • x) (ha : a ≠ 0) :
    lift (Dual.eval R M x) p = 0 := by
  rw [mem_homogeneousLieInvariant] at hp
  -- evaluation at `x` turns the coadjoint action of `y` into multiplication by `-a`
  have h := (lift (Dual.eval R M x)).apply_derivationOfEnd_eq_mul_of_mem_homogeneousSubmodule
    (f := toEnd R L (Dual R M) y) (c := -a) (fun ξ ↦ by simp [hyx]) hp.2
  rw [← lieModuleDerivation_apply, mem_lieInvariants.mp hp.1 y, map_zero] at h
  simpa [hn, ha] using h.symm

/-- **An invariant polynomial function with zero constant term vanishes at every eigenvector of a
nonzero eigenvalue.** If `p` on the Lie module `M` is invariant with `algebraMapInv p = 0`, and
`⁅y, x⁆ = a • x` with `a ≠ 0`, then `p (x) = 0`. -/
theorem lift_eval_eq_zero_of_mem_lieInvariants {p : _root_.SymmetricAlgebra R (Dual R M)}
    (hp : p ∈ lieInvariants R L (Dual R M)) (hp₀ : algebraMapInv p = 0) {y : L} {x : M} {a : R}
    (hyx : ⁅y, x⁆ = a • x) (ha : a ≠ 0) :
    lift (Dual.eval R M x) p = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R (Dual R M)) p, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · -- the degree-zero component is the constant term
    have h₀ := congr($(projZeroRingHom_eq_algebraMap_comp_algebraMapInv R (Dual R M)) p)
    rw [GradedRing.projZeroRingHom_apply] at h₀
    rw [h₀, RingHom.comp_apply, RingHom.coe_coe, hp₀, map_zero, map_zero]
  · refine lift_eval_eq_zero_of_mem_homogeneousLieInvariant hn ?_ hyx ha
    exact mem_homogeneousLieInvariant.mpr ⟨decompose_mem_lieInvariants hp n, SetLike.coe_mem _⟩

end Eigenvector

end TauCeti.SymmetricAlgebra
