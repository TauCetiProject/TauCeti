/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.RootSystem.Base

import TauCeti.LinearAlgebra.RootSystem.BaseChange.CorootSpan
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Pairing invariance between an integral root datum and a Killing root system

For a finite-dimensional characteristic-zero Killing Lie algebra `L` with splitting Cartan
subalgebra `H`, this file transports root relations from `P : RootPairing ι ℤ X Y` along a bijection
`e : ι ≃ H.root` matching integer Cartan pairings to weights, coroots, and root spaces on `H`.

It also defines the toral map `RootPairing.cartanOfSimpleRoots` from the scalar-extended
cocharacters `K ⊗[ℤ] Y` to `H`, specified by evaluation against the simple roots of a base, and
shows that it is compatible with all roots and coroots. Its kernel is the common kernel of the
roots, and it is determined by its root evaluations, so it does not depend on the base.
-/

public section

namespace TauCeti

open LieAlgebra LieAlgebra.IsKilling LieModule Module Set

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (e : ι ≃ H.root) (he : ∀ i j, (rootSystem H).pairingIn ℤ (e i) (e j) = P.pairing i j)

include he

/-- A Cartan-matching `e : ι ≃ H.root` identifies coroot evaluations of weights with `P.pairing`. -/
theorem coe_root_coroot_eq_pairing (i j : ι) :
    (e i : Weight K H L) (coroot (e j : Weight K H L)) = (P.pairing i j : K) := by
  rw [← rootSystem_pairing_apply, ← (rootSystem H).algebraMap_pairingIn ℤ, he, eq_intCast]

/-- A Cartan-matching `e : ι ≃ H.root` intertwines self-reflection with negation of roots. -/
theorem map_reflectionPerm_self_eq_neg (a : ι) : e (P.reflectionPerm a a) = -e a :=
  let _ : Finite ι := Finite.of_equiv _ e.symm
  (RootPairing.map_reflectionPerm_of_pairingIn e
    (RootPairing.pairingIn_eq_of_pairingIn_eq_pairing he) a a).trans
    (rootSystem_reflectionPerm_self_eq_neg (e a))

/-- A Cartan-matching `e : ι ≃ H.root` carries root sums in `P` to weight sums on `H`. -/
theorem coe_weight_eq_add_of_root_eq_add {i j k : ι} (hk : P.root k = P.root i + P.root j) :
    ((e k : Weight K H L) : H → K) = ((e i : Weight K H L) : H → K) + (e j : Weight K H L) := by
  let _ : Finite ι := Finite.of_equiv _ e.symm
  have hkH := (RootPairing.root_eq_add_iff_of_pairingIn e
    (RootPairing.pairingIn_eq_of_pairingIn_eq_pairing he) k i j).mpr hk
  ext z; simpa [rootSystem_root_apply, Weight.toLinear_apply] using DFunLike.congr_fun hkH z

/-- A Cartan-matching `e : ι ≃ H.root` carries opposite roots in `P` to opposite weights on `H`. -/
theorem weight_eq_neg_of_root_add_eq_zero {i j : ι} (h0 : P.root i + P.root j = 0) :
    (e j : Weight K H L) = -(e i : Weight K H L) := by
  let _ : Finite ι := Finite.of_equiv _ e.symm
  have hH := (RootPairing.root_add_eq_zero_iff_of_pairingIn e
    (RootPairing.pairingIn_eq_of_pairingIn_eq_pairing he) i j).mpr h0
  ext z; simp only [Weight.coe_neg, Pi.neg_apply]
  exact eq_neg_of_add_eq_zero_right
    (by simpa [rootSystem_root_apply, Weight.toLinear_apply] using DFunLike.congr_fun hH z)

/-- Non-root nonzero sums in `P` correspond to trivial root spaces on `H`. -/
theorem rootSpace_add_eq_bot_of_notMem {i j : ι}
    (hnot : P.root i + P.root j ∉ range P.root) (hne : P.root i + P.root j ≠ 0) :
    rootSpace H (((e i : Weight K H L) : H → K) + (e j : Weight K H L)) = ⊥ := by
  let _ : Finite ι := Finite.of_equiv _ e.symm
  by_contra hbot
  let heIn := RootPairing.pairingIn_eq_of_pairingIn_eq_pairing he
  let χ : Weight K H L := ⟨((e i : Weight K H L) : H → K) + (e j : Weight K H L), hbot⟩
  have hχ : χ.IsNonZero := fun h0 ↦ hne <|
    (RootPairing.root_add_eq_zero_iff_of_pairingIn e heIn i j).mp <| by
      ext z; simpa [χ, rootSystem_root_apply, Weight.toLinear_apply] using congrFun h0 z
  exact hnot <| (RootPairing.root_add_mem_range_iff_of_pairingIn e heIn i j).mp
    ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ⟩,
      by ext z; simp [χ, rootSystem_root_apply, Weight.toLinear_apply]⟩

/-- Any `γ : Y →ₗ[ℤ] H` intertwining root evaluations along `e` maps `P.coroot` to `coroot`. -/
theorem map_coroot_eq_rootSystem_coroot (γ : Y →ₗ[ℤ] H)
    (hγ_pair : ∀ y i, (e i : Weight K H L) (γ y) = (P.toLinearMap (P.root i) y : K)) (i : ι) :
    γ (P.coroot i) = (rootSystem H).coroot (e i) := by
  have hsub (α : Dual K H) : α (γ (P.coroot i) - (rootSystem H).coroot (e i)) = 0 := by
    have hmem : α ∈ Submodule.span K (range (rootSystem H).root) := by
      simp [RootPairing.IsRootSystem.span_root_eq_top]
    induction hmem using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨r, rfl⟩ := hf; obtain ⟨j, rfl⟩ := e.surjective r
      rw [map_sub, sub_eq_zero, rootSystem_root_apply, Weight.toLinear_apply,
        Weight.toLinear_apply, hγ_pair, rootSystem_coroot_apply, P.root_coroot_eq_pairing,
        coe_root_coroot_eq_pairing e he]
    | zero => simp
    | add _ _ _ _ hf hg => simp only [LinearMap.add_apply, hf, hg, add_zero]
    | smul _ _ _ hf => simp only [LinearMap.smul_apply, hf, smul_zero]
  exact sub_eq_zero.mp <| (rootSystem H).toPerfPair.flip.bijective.injective <| by
    ext α; simpa using hsub α

end TauCeti

namespace RootPairing

open LieAlgebra LieAlgebra.IsKilling LieModule Module Set
open scoped TensorProduct

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) (e : ι ≃ H.root)
  (he : ∀ i j, (rootSystem H).pairingIn ℤ (e i) (e j) = P.pairing i j)
  (b : (rootSystem H).Base)

/-- The toral map to the splitting Cartan, specified by evaluation against the simple roots.
For a pairing-preserving root bijection, its kernel is the common kernel of all roots
(`RootPairing.ker_cartanOfSimpleRoots`). -/
noncomputable def cartanOfSimpleRoots : K ⊗[ℤ] Y →ₗ[K] H :=
  (Module.evalEquiv K H).symm.toLinearMap.comp <|
    (b.toWeightBasis.constr K).toLinearMap.comp
      (LinearMap.pi fun i : b.support ↦ (P.root' (e.symm i)).baseChange K)

/-- A simple root evaluates on the toral map as the corresponding root of `P`. -/
@[simp] theorem weight_cartanOfSimpleRoots_simple (i : b.support) (y : K ⊗[ℤ] Y) :
    (i : Weight K H L) (P.cartanOfSimpleRoots e b y) = (P.root' (e.symm i)).baseChange K y := by
  have h := b.toWeightBasis.constr_basis K
    ((LinearMap.pi fun i : b.support ↦ (P.root' (e.symm i)).baseChange K) y) i
  simpa only [RootPairing.cartanOfSimpleRoots, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.pi_apply, ← Weight.toLinear_apply, Module.apply_evalEquiv_symm_apply,
    RootPairing.Base.toWeightBasis_apply, rootSystem_root_apply] using h

/-- The toral map vanishes on the common kernel of the roots. -/
theorem iInf_ker_le_ker_cartanOfSimpleRoots :
    ⨅ i, LinearMap.ker ((P.root' i).baseChange K) ≤ LinearMap.ker (P.cartanOfSimpleRoots e b) := by
  intro y hy
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy ⊢
  apply (Module.evalEquiv K H).injective
  apply b.toWeightBasis.ext
  intro j
  simpa [weight_cartanOfSimpleRoots_simple] using hy (e.symm j)

include he in
/-- A coroot is sent to the corresponding coroot of the splitting Lie algebra. -/
@[simp] theorem cartanOfSimpleRoots_tmul_coroot (j : ι) :
    P.cartanOfSimpleRoots e b (1 ⊗ₜ[ℤ] P.coroot j) = (rootSystem H).coroot (e j) := by
  apply (Module.evalEquiv K H).injective
  apply b.toWeightBasis.ext
  intro i
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, RootPairing.Base.toWeightBasis_apply,
    rootSystem_root_apply, Weight.toLinear_apply, weight_cartanOfSimpleRoots_simple,
    rootSystem_coroot_apply]
  calc
    _ = (P.pairing (e.symm i) j : K) := by simp [RootPairing.root_coroot_eq_pairing]
    _ = _ := by
      simpa only [Equiv.apply_symm_apply] using
        (TauCeti.coe_root_coroot_eq_pairing e he (e.symm i) j).symm

include he in
/-- All root evaluations agree under the toral map, including the nonsimple roots. -/
@[simp] theorem weight_cartanOfSimpleRoots (i : ι) (y : K ⊗[ℤ] Y) :
    (e i : Weight K H L) (P.cartanOfSimpleRoots e b y) = (P.root' i).baseChange K y := by
  let : Finite ι := Finite.of_equiv H.root e.symm
  let f :=
    (e i : Weight K H L).toLinear.comp (P.cartanOfSimpleRoots e b) - (P.root' i).baseChange K
  have h := P.isCompl_span_coroot_iInf_ker_baseChange K
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp
    (h.sup_eq_top ▸ Submodule.mem_top (x := y))
  have ha' : f a = 0 := by
    have hspan : Submodule.span K (range fun j ↦ (1 : K) ⊗ₜ[ℤ] P.coroot j) ≤
        LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      simp [f, P.cartanOfSimpleRoots_tmul_coroot e he b, TauCeti.coe_root_coroot_eq_pairing e he,
        RootPairing.root_coroot_eq_pairing]
    exact hspan ha
  have hz' : ∀ j : ι, (P.root' j).baseChange K z = 0 := by
    simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hz
  have hγz : P.cartanOfSimpleRoots e b z = 0 := P.iInf_ker_le_ker_cartanOfSimpleRoots e b hz
  have hz'' : f z = 0 := by simp [f, hγz, hz']
  have hsum : f (a + z) = 0 := by simp [ha', hz'']
  simpa [f, sub_eq_zero] using hsum

include he in
/-- The kernel of the toral map is the common kernel of all roots. -/
theorem ker_cartanOfSimpleRoots :
    LinearMap.ker (P.cartanOfSimpleRoots e b) = ⨅ i, LinearMap.ker ((P.root' i).baseChange K) := by
  refine le_antisymm (fun y hy ↦ ?_) (P.iInf_ker_le_ker_cartanOfSimpleRoots e b)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy ⊢
  intro i
  rw [← P.weight_cartanOfSimpleRoots e he b, hy, map_zero]

/-- The toral map is determined by its simple-root evaluations: any linear map to the splitting
Cartan that evaluates against each simple root as the corresponding root of `P` is the toral
map. -/
theorem eq_cartanOfSimpleRoots_of_weight (g : K ⊗[ℤ] Y →ₗ[K] H)
    (hg : ∀ (i : b.support) y, (i : Weight K H L) (g y) = (P.root' (e.symm i)).baseChange K y) :
    g = P.cartanOfSimpleRoots e b := by
  refine LinearMap.ext fun y ↦ ?_
  apply (Module.evalEquiv K H).injective
  apply b.toWeightBasis.ext
  intro j
  simpa [weight_cartanOfSimpleRoots_simple] using hg j y

include he in
/-- For a pairing-preserving root bijection, the toral map does not depend on the base. -/
theorem cartanOfSimpleRoots_eq_cartanOfSimpleRoots (b' : (rootSystem H).Base) :
    P.cartanOfSimpleRoots e b = P.cartanOfSimpleRoots e b' :=
  P.eq_cartanOfSimpleRoots_of_weight e b' _ fun i y ↦ by
    simpa using P.weight_cartanOfSimpleRoots e he b (e.symm i) y

end RootPairing
