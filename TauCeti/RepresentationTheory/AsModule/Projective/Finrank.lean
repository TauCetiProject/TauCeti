/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.RepresentationTheory.AsModule
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Module.Equiv.Finrank
import TauCeti.RepresentationTheory.AsModule.Projective
import TauCeti.RepresentationTheory.AsModule.Projective.BaseChange
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.CharacterTable.BlockRepresentation
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Semisimple
import TauCeti.RepresentationTheory.GroupAlgebra.ProjectiveLift
import TauCeti.RepresentationTheory.GroupAlgebra.TraceSplit
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.PadicInt
import TauCeti.RingTheory.WittVector.ResidueField
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Dimensions of Hom spaces between projective modules over a finite group algebra

Let `k` be a field and `G` a finite group. For finitely generated projective `k[G]`-modules `P i`,
the matrix of the dimensions `dim_k Hom(P i, P j)` is `Mᵀ M` for a matrix `M` of natural numbers
whose rows are indexed by the conjugacy classes of `G`. In particular it is symmetric. The symmetry
`dim_k Hom(P, Q) = dim_k Hom(Q, P)` holds more generally as soon as one of the two modules is
finitely generated and projective, although it fails for arbitrary modules over `k[G]`. These
statements need no `p`-modular system, and no hypothesis that `k` splits `G`.

## Proof

For the symmetry, let `P` be finitely generated and projective. By Higman's criterion there is a
`k`-linear endomorphism `φ` of `P` with `∑ g, g⁻¹ φ(g ·) = id`. The pairing
`(f, h) ↦ tr (φ ∘ h ∘ f)` between `Hom(P, Q)` and `Hom(Q, P)` is nondegenerate on both sides: its
value at the sum of the conjugates of a `k`-linear map `u` is `tr (u ∘ f)` or `tr (h ∘ u)`.

For the matrix `M`, if `k` has characteristic zero, extend scalars to an algebraic closure and
decompose the semisimple modules `P i` into irreducibles. If `k` has characteristic `p`, extend
scalars to the residue field `F` of the ring of Witt vectors `O` of an algebraic closure of `k`. The
modules `F ⊗ P i` lift to projective `O[G]`-modules, and the dimension of `Hom` between two of these
is the same over `F` as over an algebraic closure `K` of the fraction field of `O`. So it is
computed over the semisimple algebra `K[G]`, and the entries of `M` are the multiplicities of the
irreducible characters in the characters of the projective lifts.

## Main results

* `Representation.exists_finrank_intertwiningMap_eq_sum_mul_of_projective`,
  `TauCeti.exists_finrank_linearMap_eq_sum_mul_of_projective`: `dim_k Hom(P i, P j)` is the
  `(i, j)` entry of `Mᵀ M`.
* `Representation.finrank_intertwiningMap_comm_of_projective`,
  `TauCeti.finrank_linearMap_comm_of_projective`: `dim_k Hom(P, Q) = dim_k Hom(Q, P)` if `P` is
  finitely generated and projective.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 9.5.4 and Corollary 9.5.6.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III.
-/

public section

open scoped MonoidAlgebra TensorProduct

universe u

/-! ### Symmetry -/

namespace TauCeti

section Pairing

variable {k G P Q : Type*} [Field k] [Group G] [Fintype G]
  [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
  [AddCommGroup Q] [Module k Q] [Module k[G] Q] [IsScalarTower k k[G] Q]

/-- The sum of conjugates is self-adjoint for the trace form on endomorphisms. -/
private theorem trace_comp_sumOfConjugates (φ ψ : P →ₗ[k] P) :
    LinearMap.trace k P (φ ∘ₗ ψ.sumOfConjugates G) =
      LinearMap.trace k P (φ.sumOfConjugates G ∘ₗ ψ) := by
  simp only [LinearMap.sumOfConjugates, ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul,
    map_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g ↦ ?_
  simp only [LinearMap.conjugate, Equiv.inv_apply, inv_inv]
  exact LinearMap.trace_mul_cycle' k (φ ∘ₗ MonoidAlgebra.GroupSMul.linearMap k P g⁻¹) ψ
    (MonoidAlgebra.GroupSMul.linearMap k P g)

/-- The pairing `(f, h) ↦ tr (φ ∘ h ∘ f)` between `Hom(P, Q)` and `Hom(Q, P)`. -/
private noncomputable def tracePairing (φ : P →ₗ[k] P) :
    (P →ₗ[k[G]] Q) →ₗ[k] (Q →ₗ[k[G]] P) →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun f h ↦ LinearMap.trace k P (φ ∘ₗ h.restrictScalars k ∘ₗ f.restrictScalars k))
    (fun _ _ _ ↦ by simp [LinearMap.comp_add]) (fun _ _ _ ↦ by simp [LinearMap.comp_smul])
    (fun _ _ _ ↦ by simp [LinearMap.comp_add, LinearMap.add_comp])
    (fun _ _ _ ↦ by simp [LinearMap.comp_smul, LinearMap.smul_comp])

omit [Fintype G] in
private theorem tracePairing_apply (φ : P →ₗ[k] P) (f : P →ₗ[k[G]] Q) (h : Q →ₗ[k[G]] P) :
    tracePairing φ f h =
      LinearMap.trace k P (φ ∘ₗ h.restrictScalars k ∘ₗ f.restrictScalars k) :=
  rfl

variable [FiniteDimensional k P] {φ : P →ₗ[k] P}

/-- If the sum of conjugates of `φ` is the identity, a map `P → Q` is determined by its pairings
with the sums of conjugates of the `k`-linear maps `Q → P` of rank one. -/
private theorem tracePairing_injective (hφ : φ.sumOfConjugates G = LinearMap.id) :
    Function.Injective (tracePairing φ : (P →ₗ[k[G]] Q) →ₗ[k] _) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ LinearMap.ext fun x ↦ ?_
  refine (Module.forall_dual_apply_eq_zero_iff k (f x)).1 fun ξ ↦ ?_
  have h := LinearMap.congr_fun hf ((ξ.smulRight x).sumOfConjugatesEquivariant G)
  have hu : ((ξ.smulRight x).sumOfConjugatesEquivariant G).restrictScalars k =
      (ξ.smulRight x).sumOfConjugates G := rfl
  rw [tracePairing_apply, hu, ← LinearMap.sumOfConjugates_comp_restrictScalars,
    trace_comp_sumOfConjugates, hφ, LinearMap.id_comp] at h
  exact (LinearMap.trace_smulRight (ξ ∘ₗ f.restrictScalars k) x).symm.trans h

/-- If the sum of conjugates of `φ` is the identity, a map `Q → P` is determined by its pairings
with the sums of conjugates of the `k`-linear maps `P → Q` of rank one. -/
private theorem tracePairing_flip_injective (hφ : φ.sumOfConjugates G = LinearMap.id) :
    Function.Injective (tracePairing φ : (P →ₗ[k[G]] Q) →ₗ[k] _).flip := by
  refine (injective_iff_map_eq_zero _).2 fun h hh ↦ LinearMap.ext fun x ↦ ?_
  refine (Module.forall_dual_apply_eq_zero_iff k (h x)).1 fun ξ ↦ ?_
  have H := LinearMap.congr_fun hh ((ξ.smulRight x).sumOfConjugatesEquivariant G)
  have hu : ((ξ.smulRight x).sumOfConjugatesEquivariant G).restrictScalars k =
      (ξ.smulRight x).sumOfConjugates G := rfl
  rw [LinearMap.flip_apply, tracePairing_apply, hu,
    ← LinearMap.sumOfConjugates_restrictScalars_comp, trace_comp_sumOfConjugates, hφ,
    LinearMap.id_comp] at H
  have hx : h.restrictScalars k ∘ₗ ξ.smulRight x = ξ.smulRight (h x) :=
    LinearMap.ext fun y ↦ by simp
  rwa [hx, LinearMap.trace_smulRight] at H

end Pairing

/-- **The dimension of `Hom` with a projective module is symmetric**:
`dim_k Hom(P, Q) = dim_k Hom(Q, P)` for a finitely generated projective module `P` and any module
`Q` over the group algebra of a finite group over any field. If one of the spaces is
infinite-dimensional, so is the other, and both sides are `0`. The symmetry can fail if neither
module is projective: over a field of characteristic `3`, let `N` be the nonsplit extension of the
trivial module of `S₃` by the sign module, with the trivial module as quotient. Then `Hom(N, k)` has
dimension `1` but `Hom(k, N) = 0`. -/
theorem finrank_linearMap_comm_of_projective {k G : Type*} [Field k] [Group G] [Finite G]
    (P Q : Type*) [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [Module.Finite k[G] P] [Module.Projective k[G] P]
    [AddCommGroup Q] [Module k Q] [Module k[G] Q] [IsScalarTower k k[G] Q] :
    Module.finrank k (P →ₗ[k[G]] Q) = Module.finrank k (Q →ₗ[k[G]] P) := by
  have := Fintype.ofFinite G
  have : FiniteDimensional k P := Module.Finite.trans k[G] P
  obtain ⟨φ, hφ⟩ := exists_sumOfConjugates_eq_id_of_moduleProjective (k := k) (G := G) (V := P)
  have hl := tracePairing_injective (Q := Q) hφ
  have hr := tracePairing_flip_injective (Q := Q) hφ
  by_cases hPQ : FiniteDimensional k (P →ₗ[k[G]] Q)
  · have := LinearMap.IsPerfPair.of_injective hl hr
    exact Module.finrank_of_isPerfPair (tracePairing φ)
  · -- Each space embeds in the dual of the other, so both are infinite-dimensional.
    have hQP : ¬ FiniteDimensional k (Q →ₗ[k[G]] P) := fun _ ↦ hPQ (.of_injective _ hl)
    rw [Module.finrank_of_not_finite hPQ, Module.finrank_of_not_finite hQP]

end TauCeti

/-- **The dimension of the space of intertwining maps with a projective representation is
symmetric**: `dim_k Hom_G(ρ, σ) = dim_k Hom_G(σ, ρ)` for representations of a finite group over any
field, if `ρ` is finite-dimensional and projective over `k[G]`. This is
`TauCeti.finrank_linearMap_comm_of_projective` for representations. -/
theorem Representation.finrank_intertwiningMap_comm_of_projective {k G V W : Type*} [Field k]
    [Group G] [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W]
    [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
    [Module.Projective k[G] ρ.asModule] :
    Module.finrank k (IntertwiningMap ρ σ) = Module.finrank k (IntertwiningMap σ ρ) := by
  have : Module.Finite k[G] ρ.asModule := .of_restrictScalars_finite k _ _
  rw [(IntertwiningMap.equivLinearMapAsModule ρ σ).finrank_eq,
    (IntertwiningMap.equivLinearMapAsModule σ ρ).finrank_eq]
  exact TauCeti.finrank_linearMap_comm_of_projective ρ.asModule σ.asModule

/-! ### Projective representations -/

namespace Representation

open IsLocalRing (ResidueField)

section AlgClosed

variable {K G : Type u} [Field K] [IsAlgClosed K] [Group G] [NeZero (Nat.card G : K)]
  [Fintype (ConjClasses G)]

/-- Over an algebraically closed field in which `|G|` is invertible, the dimensions of the spaces of
intertwining maps are sums of products of multiplicities of the irreducible representations. -/
private theorem exists_finrank_intertwiningMap_eq_sum_mul_of_isAlgClosed {ι : Type*}
    {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (ρ : ∀ i, Representation K G (V i)) :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank K (IntertwiningMap (ρ i) (ρ j)) = ∑ c, M c i * M c j := by
  have : Finite G := TauCeti.finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : K))
  obtain ⟨d, σ, hirr, hσ, -⟩ := TauCeti.exists_irreducible_family_conjClasses K G
  let _ : Invertible (Nat.card G : K) := invertibleOfNonzero (NeZero.ne _)
  refine ⟨fun c i ↦ Module.finrank K (IntertwiningMap (ρ i) (σ c)), fun i j ↦
    finrank_intertwiningMap_eq_sum_mul σ hσ (fun V' _ _ _ σ' _ ↦
      TauCeti.ClassFunction.exists_nonempty_equiv σ hσ rfl σ') (fun c ↦ ?_) (ρ i) (ρ j)⟩
  exact (IntertwiningMap.equivLinearMapAsModule (σ c) (σ c)).finrank_eq.symm.trans
    (IsIrreducible.finrank_intertwiningMap_self (σ c))

end AlgClosed

section SameUniverse

variable {k G : Type u} [Field k] [Group G] [Finite G] [Fintype (ConjClasses G)]

/-- `Representation.exists_finrank_intertwiningMap_eq_sum_mul_of_projective` for representations in
the universe of `k` and `G`. -/
private theorem exists_finrank_intertwiningMap_eq_sum_mul_of_projective_aux {ι : Type*}
    {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Module.Projective k[G] (ρ i).asModule] :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank k (IntertwiningMap (ρ i) (ρ j)) = ∑ c, M c i * M c j := by
  have hfin (i : ι) : Module.Finite k[G] (ρ i).asModule := .of_restrictScalars_finite k _ _
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · -- In characteristic `p`, lift to the Witt vectors `O` of an algebraic closure of `k`.
    have : Fact p.Prime := ⟨hprime⟩
    have : CharP (AlgebraicClosure k) p :=
      charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
    let O := WittVector p (AlgebraicClosure k)
    let F := ResidueField O
    let _ : Algebra k F :=
      ((WittVector.residueFieldEquiv p (AlgebraicClosure k)).symm.toRingHom.comp
        (algebraMap k (AlgebraicClosure k))).toAlgebra
    let K := AlgebraicClosure (FractionRing O)
    have hOK : Function.Injective (algebraMap O K) := by
      rw [IsScalarTower.algebraMap_eq O (FractionRing O) K]
      exact (algebraMap (FractionRing O) K).injective.comp (IsFractionRing.injective O _)
    have : CharZero K := charZero_of_injective_algebraMap hOK
    have : FaithfulSMul O K := (faithfulSMul_iff_algebraMap_injective O K).mpr hOK
    have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    choose n X ξ hfree hfinite hproj e using fun i ↦
      TauCeti.exists_representation_projective_nonempty_equiv_baseChange_ofModule' (O := O) (G := G)
        (baseChange F (ρ i)).asModule
    let e' (i : ι) : (baseChange F (ξ i)).Equiv (baseChange F (ρ i)) :=
      TauCeti.Representation.equivOfAsModuleLinearEquiv
        ((TauCeti.Representation.asModuleLinearEquivOfEquiv (e i).some).trans
          (TauCeti.Representation.ofModule'AsModuleEquiv (k := F) (G := G) _))
    obtain ⟨M, hM⟩ := exists_finrank_intertwiningMap_eq_sum_mul_of_isAlgClosed
      fun i ↦ baseChange K (ξ i)
    refine ⟨M, fun i j ↦ ?_⟩
    rw [← hM, ← finrank_intertwiningMap_baseChange_eq_of_projective F K (ξ i) (ξ j),
      ((e' i).intertwiningMapCongr (e' j)).finrank_eq,
      finrank_intertwiningMap_baseChange (L := F) (ρ i) (ρ j)]
  · -- In characteristic zero, extend scalars to an algebraic closure.
    have : CharZero k := CharP.charP_to_charZero k
    let K := AlgebraicClosure k
    have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨M, hM⟩ := exists_finrank_intertwiningMap_eq_sum_mul_of_isAlgClosed
      fun i ↦ baseChange K (ρ i)
    exact ⟨M, fun i j ↦ by rw [← hM, finrank_intertwiningMap_baseChange]⟩

end SameUniverse

section Shrink

variable {k : Type u} {G : Type*} [Field k] [Group G]

/-- The model of a finite-dimensional representation on a space in the universe of `k`, for a group
in that universe isomorphic to `G`. -/
private noncomputable abbrev shrink [Finite G] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) : FDRep k (Shrink.{u} G) :=
  FDRep.ofShrink (ρ.comp (Shrink.mulEquiv : Shrink.{u} G ≃* G).toMonoidHom)

variable [Finite G] {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Passing to the small models does not change the dimension of the space of intertwining maps. -/
private theorem finrank_intertwiningMap_shrink (ρ : Representation k G V)
    (σ : Representation k G W) :
    Module.finrank k (IntertwiningMap (shrink ρ).ρ (shrink σ).ρ) =
      Module.finrank k (IntertwiningMap ρ σ) :=
  ((FDRep.ofShrinkEquiv _).intertwiningMapCongr (FDRep.ofShrinkEquiv _)).finrank_eq.trans
    (IntertwiningMap.resLinearEquivOfSurjective
      (Shrink.mulEquiv : Shrink.{u} G ≃* G).toMonoidHom Shrink.mulEquiv.surjective).finrank_eq.symm

/-- The small model of a projective representation is projective. -/
private theorem moduleProjective_asModule_shrink (ρ : Representation k G V)
    [Module.Projective k[G] ρ.asModule] :
    Module.Projective k[Shrink.{u} G] (asModule (shrink ρ).ρ) :=
  have := ρ.moduleProjective_asModule_comp_of_injective
    (Shrink.mulEquiv : Shrink.{u} G ≃* G).toMonoidHom Shrink.mulEquiv.injective
  .of_equiv (TauCeti.Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv _)).symm

end Shrink

variable {k : Type u} {G : Type*} [Field k] [Group G] [Finite G]

/-- **Dimensions of Hom spaces between projective representations.** Let `k` be a field, `G` a
finite group and `(ρ i)` finite-dimensional representations of `G` over `k`, projective over `k[G]`.
There is a matrix `M` of natural numbers, with rows indexed by the conjugacy classes of `G`, such
that `dim_k Hom_G(ρ i, ρ j)` is the `(i, j)` entry of `Mᵀ M`. -/
theorem exists_finrank_intertwiningMap_eq_sum_mul_of_projective
    [Fintype (ConjClasses G)] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Module.Projective k[G] (ρ i).asModule] :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank k (IntertwiningMap (ρ i) (ρ j)) = ∑ c, M c i * M c j := by
  let φ : ConjClasses (Shrink.{u} G) ≃ ConjClasses G := Shrink.mulEquiv.conjClassesEquiv
  let _ : Fintype (ConjClasses (Shrink.{u} G)) := .ofEquiv _ φ.symm
  have : Finite (Shrink.{u} G) := .of_equiv G (equivShrink.{u} G)
  have (i : ι) := moduleProjective_asModule_shrink (ρ i)
  obtain ⟨M, hM⟩ :=
    exists_finrank_intertwiningMap_eq_sum_mul_of_projective_aux fun i ↦ (shrink (ρ i)).ρ
  refine ⟨fun c ↦ M (φ.symm c), fun i j ↦ ?_⟩
  rw [← finrank_intertwiningMap_shrink, hM]
  exact (φ.symm.sum_comp fun c ↦ M c i * M c j).symm

end Representation

/-! ### Projective modules -/

namespace TauCeti

variable {k G : Type*} [Field k] [Group G] [Finite G]

/-- **Dimensions of Hom spaces between projective modules.** Let `(P i)` be finitely generated
projective modules over `k[G]`, for a field `k` and a finite group `G`. There is a matrix `M` of
natural numbers, with rows indexed by the conjugacy classes of `G`, such that `dim_k Hom(P i, P j)`
is the `(i, j)` entry of `Mᵀ M`. -/
theorem exists_finrank_linearMap_eq_sum_mul_of_projective [Fintype (ConjClasses G)] {ι : Type*}
    (P : ι → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, Module k[G] (P i)]
    [∀ i, IsScalarTower k k[G] (P i)] [∀ i, Module.Finite k[G] (P i)]
    [∀ i, Module.Projective k[G] (P i)] :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank k (P i →ₗ[k[G]] P j) = ∑ c, M c i * M c j := by
  have (i : ι) : FiniteDimensional k (P i) := Module.Finite.trans k[G] (P i)
  let e (i : ι) := Representation.ofModule'AsModuleEquiv (k := k) (G := G) (P i)
  have (i : ι) := Module.Projective.of_equiv (e i).symm
  obtain ⟨M, hM⟩ :=
    _root_.Representation.exists_finrank_intertwiningMap_eq_sum_mul_of_projective fun i ↦
      _root_.Representation.ofModule' (k := k) (G := G) (P i)
  exact ⟨M, fun i j ↦ by
    rw [← hM, (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq,
      LinearEquiv.finrank_linearMap_congr k (e i) (e j)]⟩

end TauCeti
