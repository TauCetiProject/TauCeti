/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Lie.Chevalley.Basic
import TauCeti.Algebra.Lie.Chevalley.BaseChange
import TauCeti.Algebra.Lie.Chevalley.Reductive
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Weight spaces of modules over the Chevalley Lie algebra

Let `P` be a finite integral root pairing on `X` and `Y` with a table `c` of Chevalley constants,
and let `M` be a module over the extension `K ⊗ ChevalleyLieAlgebra c` of the Chevalley Lie algebra
to a commutative ring `K`. The Cartan weight space of a character `x : X` consists of the vectors on
which the Cartan vector `H_y` of every cocharacter `y : Y` acts by `⟨x, y⟩`. The weights are
integral and take the central directions of `Y` into account.

The root vector `eᵢ` shifts the weights by `αᵢ`, so the sum of the weight spaces is a submodule, and
an irreducible module with a nonzero weight vector is the sum of its weight spaces. If the module is
finite-dimensional over a field of characteristic zero, it then has a basis of weight vectors.

## Main definitions

* `RootPairing.ChevalleyLieAlgebra.cartanWeightSpace`: the weight space of a character.

## Main results

* `RootPairing.ChevalleyLieAlgebra.tmul_root_lie_mem_cartanWeightSpace`: root vectors shift the
  weights.
* `RootPairing.ChevalleyLieAlgebra.iSupIndep_cartanWeightSpace`: the weight spaces of a torsion-free
  module over a domain of characteristic zero are independent.
* `RootPairing.ChevalleyLieAlgebra.lie_mem_iSup_cartanWeightSpace`: the sum of the weight spaces is
  stable under the Chevalley Lie algebra.
* `RootPairing.ChevalleyLieAlgebra.iSup_cartanWeightSpace_eq_top`: an irreducible module with a
  nonzero weight vector is the sum of its weight spaces.
* `RootPairing.ChevalleyLieAlgebra.exists_basis_mem_cartanWeightSpace`: over a field of
  characteristic zero, a finite-dimensional module which is the sum of its weight spaces has a basis
  of weight vectors.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §20.
-/

public section

open LieAlgebra Module TauCeti TensorProduct

namespace RootPairing.ChevalleyLieAlgebra

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (c : P.ChevalleyConstants)

section CommRing

variable (K : Type*) [CommRing K] (M : Type*) [AddCommGroup M] [Module K M]
  [LieRingModule (K ⊗[ℤ] ChevalleyLieAlgebra c) M] [LieModule K (K ⊗[ℤ] ChevalleyLieAlgebra c) M]

local notation "A₀" => K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c
local notation "e[" i "]" => ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀)
local notation "h[" y "]" => ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y : A₀)

/-- **The Cartan weight space** of a character `x : X` in a module over the scalar extended
Chevalley Lie algebra: the vectors on which the Cartan vector `H_y` of every cocharacter `y : Y`
acts by `⟨x, y⟩`. -/
noncomputable def cartanWeightSpace (x : X) : Submodule K M :=
  ⨅ y : Y, (LieModule.toEnd K A₀ M h[y]).eigenspace (P.toLinearMap x y : K)

variable {K M}

/-- A vector has weight `x` if and only if every Cartan vector `H_y` acts on it by `⟨x, y⟩`. -/
@[simp]
theorem mem_cartanWeightSpace_iff {x : X} {m : M} :
    m ∈ cartanWeightSpace c K M x ↔ ∀ y, ⁅h[y], m⁆ = (P.toLinearMap x y : K) • m := by
  simp [cartanWeightSpace, Submodule.mem_iInf]

/-- The root vector `eᵢ` shifts the weights by the root `αᵢ`. -/
theorem tmul_root_lie_mem_cartanWeightSpace {x : X} {m : M} (hm : m ∈ cartanWeightSpace c K M x)
    (i : ι) : ⁅e[i], m⁆ ∈ cartanWeightSpace c K M (x + P.root i) := by
  have h := lie_mem_iInf_eigenspace_toEnd_add (H := fun y ↦ h[y])
    (χ := fun y ↦ (P.toLinearMap (P.root i) y : K))
    (by simpa [Submodule.mem_iInf] using fun y ↦ tmul_cartan_lie_tmul_root c y i) hm
  simpa [cartanWeightSpace, add_comm] using h

/-- A morphism of modules respects the Cartan weight spaces. -/
theorem cartanWeightSpace_le_comap {N : Type*} [AddCommGroup N] [Module K N] [LieRingModule A₀ N]
    [LieModule K A₀ N] (f : M →ₗ⁅K,A₀⁆ N) (x : X) :
    cartanWeightSpace c K M x ≤ (cartanWeightSpace c K N x).comap (f : M →ₗ[K] N) := fun m hm ↦ by
  rw [mem_cartanWeightSpace_iff] at hm
  simp [← LieModuleHom.map_lie, hm]

variable (K M) in
/-- Over a domain of characteristic zero, the Cartan weight spaces of different characters in a
torsion-free module are independent. -/
theorem iSupIndep_cartanWeightSpace [IsDomain K] [CharZero K] [IsTorsionFree K M] :
    iSupIndep fun x : X ↦ cartanWeightSpace c K M x :=
  (iSupIndep_iInf_eigenspace fun y : Y ↦ LieModule.toEnd K A₀ M h[y]).comp
    (f := fun x y ↦ (P.toLinearMap x y : K)) fun _ _ h ↦
      (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
        (LinearMap.ext fun y ↦ Int.cast_injective (α := K) (congrFun h y))

/-- The sum of the Cartan weight spaces is stable under the Chevalley Lie algebra. -/
theorem lie_mem_iSup_cartanWeightSpace (z : A₀) {m : M}
    (hm : m ∈ ⨆ x, cartanWeightSpace c K M x) : ⁅z, m⁆ ∈ ⨆ x, cartanWeightSpace c K M x := by
  induction hm using Submodule.iSup_induction' with
  | mem x m hm =>
    let f : A₀ →ₗ[K] M ⧸ ⨆ x, cartanWeightSpace c K M x :=
      Submodule.mkQ _ ∘ₗ (LieModule.toEnd K A₀ M : A₀ →ₗ[K] Module.End K M).flip m
    have hf (z : A₀) : f z = 0 ↔ ⁅z, m⁆ ∈ ⨆ x, cartanWeightSpace c K M x := by simp [f]
    have h0 : f = 0 := baseChange_linearMap_ext c
      (fun y ↦ (hf _).mpr <| by
        rw [(mem_cartanWeightSpace_iff c).mp hm]
        exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem x hm))
      fun i ↦ (hf _).mpr <|
        Submodule.mem_iSup_of_mem _ (tmul_root_lie_mem_cartanWeightSpace c hm i)
    exact (hf z).mp (LinearMap.congr_fun h0 z)
  | zero => simp
  | add m m' _ _ h h' => rw [lie_add]; exact add_mem h h'

/-- **An irreducible module with a nonzero weight vector is the sum of its weight spaces.** -/
theorem iSup_cartanWeightSpace_eq_top [LieModule.IsIrreducible K A₀ M] {x : X}
    (hx : cartanWeightSpace c K M x ≠ ⊥) : ⨆ x, cartanWeightSpace c K M x = ⊤ := by
  let U : LieSubmodule K A₀ M :=
    { (⨆ x, cartanWeightSpace c K M x) with lie_mem := lie_mem_iSup_cartanWeightSpace c _ }
  have hU : U = ⊤ := (eq_bot_or_eq_top U).resolve_left fun h ↦ hx <| eq_bot_iff.mpr <|
    (le_iSup (cartanWeightSpace c K M) x).trans (LieSubmodule.mk_eq_bot_iff.mp h).le
  exact LieSubmodule.mk_eq_top_iff.mp hU

end CommRing

/-- **A basis of weight vectors.** Over a field of characteristic zero, a finite-dimensional module
which is the sum of its Cartan weight spaces has a basis `B` such that `B a` has weight `wt a`. Every
weight of the module is one of the weights `wt a`. -/
theorem exists_basis_mem_cartanWeightSpace {K M : Type*} [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] [LieRingModule (K ⊗[ℤ] ChevalleyLieAlgebra c) M]
    [LieModule K (K ⊗[ℤ] ChevalleyLieAlgebra c) M] [FiniteDimensional K M]
    (htop : ⨆ x, cartanWeightSpace c K M x = ⊤) :
    ∃ (n : ℕ) (B : Basis (Fin n) K M) (wt : Fin n → X),
      (∀ a, B a ∈ cartanWeightSpace c K M (wt a)) ∧
        ∀ x, cartanWeightSpace c K M x ≠ ⊥ → x ∈ Set.range wt := by
  classical
  have hint : DirectSum.IsInternal fun x : X ↦ cartanWeightSpace c K M x :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_cartanWeightSpace c K M, htop⟩
  let B := hint.collectedBasis fun x ↦ Basis.ofVectorSpace K _
  have := Module.Finite.finite_basis B
  let e := Finite.equivFin (Σ x, Basis.ofVectorSpaceIndex K (cartanWeightSpace c K M x))
  refine ⟨_, B.reindex e, fun a ↦ (e.symm a).1, fun a ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Basis.reindex_apply]
    exact hint.collectedBasis_mem _ _
  · have : Nontrivial (cartanWeightSpace c K M x) := Submodule.nontrivial_iff_ne_bot.mpr hx
    obtain ⟨i⟩ := (Basis.ofVectorSpace K (cartanWeightSpace c K M x)).index_nonempty
    exact ⟨e ⟨x, i⟩, by simp⟩

end RootPairing.ChevalleyLieAlgebra
