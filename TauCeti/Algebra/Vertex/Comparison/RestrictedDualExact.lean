/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov, and Jin-Cheng Guu.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Field.NegOnePow
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Exactness of restricted contragredients

This file advances VertexOperatorAlgebrasAndTensorCategories §1.3b. The actual carrier is the
algebraic direct sum of the duals of native conformal weights. No product dual or whole-module
finite-dimensionality replaces it. The application boundary uses actual weak-module structures
and their opposite-mode pairing equations; constructing their full Jacobi law is separate.

Sources: Axler, Linear Algebra Done Right, fourth edition, §3F, pp.111–113, Theorems 3.128–3.131;
Huang, Lepowsky and Zhang, Logarithmic tensor category theory I, Definition 2.32 and (2.102).
The ordinary forward sequence is compared with the maintained OrdinaryExact module at
jcguu95/Lean_VOA revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. Preserve Leonardo Rastelli
and Fedor K. Popov's authorship and the original companion book's with-Claude credit.
Tau Ceti integration by Jin-Cheng Guu, aided by Muse Spark, Codex, and Claude.
-/

public section

noncomputable section

open scoped DirectSum VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N P : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup P] [Module K P] {A : VertexOperatorAlgebraAxioms K V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- Exact all-mode maps restrict to exact maps on the genuine maximal generalized weights. -/
theorem Hom.exact_restrict_maxGenEigenspace_L_zero (f : B.Hom C) (g : C.Hom D)
    (hB : ⨆ a, (B.L 0).maxGenEigenspace a = ⊤) (he : Function.Exact f g) (a : K) :
    Function.Exact (f.toLinearMap.restrict (f.mapsTo_genEigenspace_L_zero a ⊤))
      (g.toLinearMap.restrict (g.mapsTo_genEigenspace_L_zero a ⊤)) := by
  intro y
  constructor
  · intro hy
    have hy' : (y : N) ∈ ((B.L 0).maxGenEigenspace a).map f.toLinearMap := by
      have hm : f.toLinearMap.IsHomogeneous
          ((B.L 0).maxGenEigenspace) ((C.L 0).maxGenEigenspace) 0 := by
        apply LinearMap.isHomogeneous_def.mpr
        intro b x hx
        rw [add_zero]
        apply (Module.End.mem_maxGenEigenspace (C.L 0) b (f.toLinearMap x)).mpr
        obtain ⟨k, hk⟩ := Module.End.mem_genEigenspace_top.mp
          (f.mapsTo_genEigenspace_L_zero b ⊤ hx)
        exact ⟨k, LinearMap.mem_ker.mp hk⟩
      have hr := hm.range_inf_eq_map hB (C.L 0).independent_maxGenEigenspace a
      rw [add_zero] at hr
      rw [← hr]
      refine ⟨?_, y.property⟩
      obtain ⟨x, hx⟩ := (he y).mp (congrArg Subtype.val hy)
      exact ⟨x, hx⟩
    obtain ⟨x, hx, hxy⟩ := hy'
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (he.apply_apply_eq_zero (x : M))

end TauCeti.FormalVertexAxioms.WeakModule

section FiniteSupport

variable {K ι : Type*} [Field K] {X Y Z : ι → Type*}
  [∀ a, AddCommGroup (X a)] [∀ a, Module K (X a)]
  [∀ a, AddCommGroup (Y a)] [∀ a, Module K (Y a)]
  [∀ a, AddCommGroup (Z a)] [∀ a, Module K (Z a)]

/-- Short exact sequences on the actual weight duals reverse on their algebraic direct sums.
Each lift is constructed on the support of the input and is zero elsewhere. -/
theorem TauCeti.shortExact_dfinsupp_dualMap (f : ∀ a, X a →ₗ[K] Y a)
    (g : ∀ a, Y a →ₗ[K] Z a) (hf : ∀ a, Function.Injective (f a))
    (he : ∀ a, Function.Exact (f a) (g a)) (hg : ∀ a, Function.Surjective (g a)) :
    let f' := DFinsupp.mapRange.linearMap fun a ↦ (f a).dualMap
    let g' := DFinsupp.mapRange.linearMap fun a ↦ (g a).dualMap
    Function.Injective g' ∧ Function.Exact g' f' ∧ Function.Surjective f' := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply DFinsupp.ext
    intro a
    apply LinearMap.dualMap_injective_of_surjective (hg a)
    simpa only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]
      using congrArg (fun z : Π₀ a, Module.Dual K (Y a) ↦ z a) hxy
  · intro v
    constructor
    · intro hv
      have hlift (a : ι) : ∃ w, (g a).dualMap w = v a := by
        apply ((he a).dualMap (v a)).mp
        have ha := congrArg (fun z : Π₀ a, Module.Dual K (X a) ↦ z a) hv
        simpa only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply,
          DFinsupp.zero_apply] using ha
      choose lift hlift using hlift
      refine ⟨DFinsupp.mk v.support (fun a ↦ lift a), DFinsupp.ext fun a ↦ ?_⟩
      simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]
      by_cases ha : a ∈ v.support
      · rw [DFinsupp.mk_of_mem ha, hlift a]
      · rw [DFinsupp.mk_of_notMem ha, map_zero, DFinsupp.notMem_support_iff.mp ha]
    · rintro ⟨w, rfl⟩
      apply DFinsupp.ext
      intro a
      simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply,
        DFinsupp.zero_apply]
      exact (he a).dualMap.apply_apply_eq_zero (w a)
  · intro v
    have hlift (a : ι) : ∃ w, (f a).dualMap w = v a :=
      LinearMap.dualMap_surjective_of_injective (hf a) (v a)
    choose lift hlift using hlift
    refine ⟨DFinsupp.mk v.support (fun a ↦ lift a), DFinsupp.ext fun a ↦ ?_⟩
    simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]
    by_cases ha : a ∈ v.support
    · rw [DFinsupp.mk_of_mem ha, hlift a]
    · rw [DFinsupp.mk_of_notMem ha, map_zero, DFinsupp.notMem_support_iff.mp ha]

end FiniteSupport

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N P : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup P] [Module K P] {A : VertexOperatorAlgebraAxioms K V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- An ordinary short exact sequence reverses on the actual direct sums of weight duals.
The forward restrictions are precisely the landed ordinary weight-space maps. -/
theorem Hom.shortExact_restrictedDual_ordinary (f : B.Hom C) (g : C.Hom D)
    (hB : B.IsOrdinary) (hC : C.IsOrdinary) (hf : Function.Injective f)
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    let f' := DFinsupp.mapRange.linearMap fun a ↦ (f.weightSpaceMap a).dualMap
    let g' := DFinsupp.mapRange.linearMap fun a ↦ (g.weightSpaceMap a).dualMap
    Function.Injective g' ∧ Function.Exact g' f' ∧ Function.Surjective f' := by
  exact TauCeti.shortExact_dfinsupp_dualMap _ _
    (Hom.injective_weightSpaceMap hf) (hB.exact_weightSpaceMap he)
    (hC.surjective_weightSpaceMap hg)

/-- An exhaustive generalized short exact sequence reverses on the same algebraic sums of
actual maximal-weight duals. No finite dimension of the whole carrier is imposed. -/
theorem Hom.shortExact_restrictedDual_generalized (f : B.Hom C) (g : C.Hom D)
    (hB : ⨆ a, (B.L 0).maxGenEigenspace a = ⊤)
    (hC : ⨆ a, (C.L 0).maxGenEigenspace a = ⊤)
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Function.Surjective g) :
    let f' := DFinsupp.mapRange.linearMap fun a ↦
      (f.toLinearMap.restrict (f.mapsTo_genEigenspace_L_zero a ⊤)).dualMap
    let g' := DFinsupp.mapRange.linearMap fun a ↦
      (g.toLinearMap.restrict (g.mapsTo_genEigenspace_L_zero a ⊤)).dualMap
    Function.Injective g' ∧ Function.Exact g' f' ∧ Function.Surjective f' := by
  have hfi (a : K) :
      Function.Injective (f.toLinearMap.restrict (f.mapsTo_genEigenspace_L_zero a ⊤)) := by
    intro x y hxy
    exact Subtype.ext (hf (congrArg Subtype.val hxy))
  have hgi (a : K) :
      Function.Surjective (g.toLinearMap.restrict (g.mapsTo_genEigenspace_L_zero a ⊤)) := by
    intro y
    have hr := TauCeti.map_maxGenEigenspace_eq_of_intertwine
      (e := g.toLinearMap) hg (fun x ↦ g.map_L_apply 0 x) hC a
    have hy : (y : P) ∈ ((C.L 0).maxGenEigenspace a).map g.toLinearMap :=
      hr.symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact TauCeti.shortExact_dfinsupp_dualMap _ _ hfi
    (f.exact_restrict_maxGenEigenspace_L_zero g hB he) hgi

end TauCeti.FormalVertexAxioms.WeakModule

section OppositePairing

open Finset
open scoped BigOperators

namespace TauCeti.FormalVertexAxioms.WeakModule.Hom

variable {V M N M' N' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N'] [Module ℂ N']
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N}
  (B' : A.WeakModule M') (C' : A.WeakModule N')
  (pB : M' →ₗ[ℂ] Module.Dual ℂ M) (pC : N' →ₗ[ℂ] Module.Dual ℂ N)
  (hopB : ∀ (d : ℤ) (u : V), u ∈ A.grading d → ∀ (n : ℤ) (k : ℕ),
    (∀ j : ℕ, k ≤ j → (A.L 1 ^ j) u = 0) → ∀ (x : M) (ψ : M'),
    pB (((B'.field u)[[n]]) ψ) x = (-1 : ℂ) ^ d •
      ∑ j ∈ range k, (j.factorial : ℂ)⁻¹ •
        pB ψ (((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - j]]) x))
  (hopC : ∀ (d : ℤ) (u : V), u ∈ A.grading d → ∀ (n : ℤ) (k : ℕ),
    (∀ j : ℕ, k ≤ j → (A.L 1 ^ j) u = 0) → ∀ (x : N) (ψ : N'),
    pC (((C'.field u)[[n]]) ψ) x = (-1 : ℂ) ^ d •
      ∑ j ∈ range k, (j.factorial : ℂ)⁻¹ •
        pC ψ (((C.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - j]]) x))

include hopB hopC in
/-- Opposite-coordinate adjunction turns the actual transpose into an all-mode intertwiner.
The original map commutes with every mode of every L(1) descendant of each homogeneous state. -/
theorem map_mode_of_opposite_pairing (f : B.Hom C) (r : N' →ₗ[ℂ] M')
    (hsep : Function.Injective pB) (hp : ∀ ψ x, pB (r ψ) x = pC ψ (f x))
    (v : V) (n : ℤ) (ψ : N') :
    r (((C'.field v)[[n]]) ψ) = ((B'.field v)[[n]]) (r ψ) := by
  have hv : v ∈ ⨆ d, A.grading d := by
    rw [A.isInternal_grading.submodule_iSup_eq_top]
    trivial
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [map_add, Pi.add_apply, LinearMap.add_apply, hu, hv]
  | mem d u hu =>
    apply hsep
    apply LinearMap.ext
    intro x
    have hL : (A.L 1).IsHomogeneous A.grading A.grading (-1 : ℤ) := by
      simpa only [A.L_def, Int.reduceAdd, Int.reduceSub] using
        (A.hasWeight_field A.conformalVector_mem_grading_two).isHomogeneous 2
    obtain ⟨b, hb⟩ := A.grading_bounded_below
    let k := (d - b + 1).toNat
    have hk (j : ℕ) (hj : k ≤ j) : (A.L 1 ^ j) u = 0 := by
      apply (hL.pow j).apply_eq_zero_of_eq_bot _ hu
      apply hb
      simp only [nsmul_eq_mul, mul_neg, mul_one]
      dsimp [k] at hj
      omega
    rw [hp, hopC d u hu n k hk, hopB d u hu n k hk]
    simp only [hp, f.map_ncoeff_field_apply]

include hopB hopC in
/-- The paired transpose is a genuine native weak-module homomorphism on the supplied carriers. -/
def ofOppositePairing (f : B.Hom C) (r : N' →ₗ[ℂ] M')
    (hsep : Function.Injective pB) (hp : ∀ ψ x, pB (r ψ) x = pC ψ (f x)) : C'.Hom B' where
  toLinearMap := r
  map_ncoeff_field_apply' := map_mode_of_opposite_pairing B' C' pB pC hopB hopC f r hsep hp

end TauCeti.FormalVertexAxioms.WeakModule.Hom

end OppositePairing

section CanonicalPairing

open Finset
open scoped BigOperators

namespace TauCeti.FormalVertexAxioms.WeakModule.Hom

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N}
  (W : ℂ → Submodule ℂ M) (Z : ℂ → Submodule ℂ N)
  (hW : ⨆ a, W a = ⊤)
  (B' : A.WeakModule (⨁ a, Module.Dual ℂ (W a)))
  (C' : A.WeakModule (⨁ a, Module.Dual ℂ (Z a)))
  (pW : (⨁ a, Module.Dual ℂ (W a)) →ₗ[ℂ] Module.Dual ℂ M)
  (pZ : (⨁ a, Module.Dual ℂ (Z a)) →ₗ[ℂ] Module.Dual ℂ N)
  (hpW : ∀ (a : ℂ) (x : W a) ψ, pW ψ (x : M) = ψ a x)
  (hpZ : ∀ (a : ℂ) (x : Z a) ψ, pZ ψ (x : N) = ψ a x)
  (hopW : ∀ (d : ℤ) (u : V), u ∈ A.grading d → ∀ (n : ℤ) (k : ℕ),
    (∀ j : ℕ, k ≤ j → (A.L 1 ^ j) u = 0) →
    ∀ (x : M) (ψ : ⨁ a, Module.Dual ℂ (W a)),
    pW (((B'.field u)[[n]]) ψ) x = (-1 : ℂ) ^ d •
      ∑ j ∈ range k, (j.factorial : ℂ)⁻¹ •
        pW ψ (((B.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - j]]) x))
  (hopZ : ∀ (d : ℤ) (u : V), u ∈ A.grading d → ∀ (n : ℤ) (k : ℕ),
    (∀ j : ℕ, k ≤ j → (A.L 1 ^ j) u = 0) →
    ∀ (x : N) (ψ : ⨁ a, Module.Dual ℂ (Z a)),
    pZ (((C'.field u)[[n]]) ψ) x = (-1 : ℂ) ^ d •
      ∑ j ∈ range k, (j.factorial : ℂ)⁻¹ •
        pZ ψ (((C.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - j]]) x))

include hW hpW hpZ hopW hopZ in
/-- The actual componentwise linear transpose is a native all-mode module map on the same
restricted sums, using only their defining opposite-coordinate pairing law. -/
def restrictedDualOfPairing (f : B.Hom C)
    (hm : ∀ a, Set.MapsTo f (W a) (Z a)) : C'.Hom B' := by
  let r := DFinsupp.mapRange.linearMap fun a ↦ (f.toLinearMap.restrict (hm a)).dualMap
  have hs : Function.Injective pW := by
    intro ψ χ h
    apply DFinsupp.ext
    intro a
    apply LinearMap.ext
    intro x
    simpa only [hpW] using DFunLike.congr_fun h (x : M)
  have hp (ψ : ⨁ a, Module.Dual ℂ (Z a)) (x : M) : pW (r ψ) x = pZ ψ (f x) := by
    have hx : x ∈ ⨆ a, W a := by rw [hW]; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mem a x hx =>
      let y : W a := ⟨x, hx⟩
      change pW (r ψ) (y : M) = pZ ψ (f.toLinearMap.restrict (hm a) y : N)
      rw [hpW, hpZ]
      rfl
  exact ofOppositePairing B' C' pW pZ hopW hopZ f r hs hp

include hW hpW hpZ hopW hopZ in
/-- The paired native morphism has the actual componentwise transpose as its linear map. -/
theorem restrictedDualOfPairing_toLinearMap (f : B.Hom C)
    (hm : ∀ a, Set.MapsTo f (W a) (Z a)) :
    (restrictedDualOfPairing W Z hW B' C' pW pZ hpW hpZ hopW hopZ f hm).toLinearMap =
      DFinsupp.mapRange.linearMap (fun a ↦ (f.toLinearMap.restrict (hm a)).dualMap) := by
  rfl

end TauCeti.FormalVertexAxioms.WeakModule.Hom

end CanonicalPairing

section Naturality

namespace TauCeti.FormalVertexAxioms.WeakModule.Hom

variable {R V M N P Q M' N' P' Q' : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] [AddCommGroup P'] [Module R P']
  [AddCommGroup Q'] [Module R Q'] {A : TauCeti.FormalVertexAxioms R V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} {E : A.WeakModule Q}
  {B' : A.WeakModule M'} {C' : A.WeakModule N'}
  {D' : A.WeakModule P'} {E' : A.WeakModule Q'}

/-- Each commutative square of original module maps reverses under the paired actual
transpose maps. Apply this to the two squares of a map of short exact sequences. -/
theorem transpose_square_of_pairings (f : B.Hom C) (g : D.Hom E)
    (u : B.Hom D) (v : C.Hom E) (hf : v.comp f = g.comp u)
    (f' : C'.Hom B') (g' : E'.Hom D') (u' : D'.Hom B') (v' : E'.Hom C')
    (pB : M' →ₗ[R] Module.Dual R M) (pC : N' →ₗ[R] Module.Dual R N)
    (pD : P' →ₗ[R] Module.Dual R P) (pE : Q' →ₗ[R] Module.Dual R Q)
    (hs : Function.Injective pB)
    (hfp : ∀ ψ x, pB (f' ψ) x = pC ψ (f x))
    (hgp : ∀ ψ x, pD (g' ψ) x = pE ψ (g x))
    (hup : ∀ ψ x, pB (u' ψ) x = pD ψ (u x))
    (hvp : ∀ ψ x, pC (v' ψ) x = pE ψ (v x)) :
    f'.comp v' = u'.comp g' := by
  apply Hom.ext
  intro ψ
  apply hs
  apply LinearMap.ext
  intro x
  simp only [Hom.comp_apply, hfp, hvp, hup, hgp]
  exact congrArg (pE ψ) (by simpa only [Hom.comp_apply] using DFunLike.congr_fun hf x)

end TauCeti.FormalVertexAxioms.WeakModule.Hom

end Naturality

section SourceComparison

variable {K M N : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]
  [AddCommMonoid N] [Module K N] (W : K → Submodule K M) (Z : K → Submodule K N)
  (hW : ⨆ a, W a = ⊤)
  (pW : (⨁ a, Module.Dual K (W a)) →ₗ[K] Module.Dual K M)
  (pZ : (⨁ a, Module.Dual K (Z a)) →ₗ[K] Module.Dual K N)
  (hpW : ∀ (a : K) (x : W a) ψ, pW ψ (x : M) = ψ a x)
  (hpZ : ∀ (a : K) (x : Z a) ψ, pZ ψ (x : N) = ψ a x)

include hW hpW hpZ in
/-- A maintained weight realization and the native one have the same evaluation on every
restricted vector. Transport precomposes each supported functional with its weight equivalence. -/
theorem TauCeti.restrictedDual_pairing_compare (e : M ≃ₗ[K] N)
    (piece : ∀ a, W a ≃ₗ[K] Z a) (he : ∀ a (x : W a), (piece a x : N) = e x)
    (x : M) (ψ : ⨁ a, Module.Dual K (W a)) :
    pZ (DFinsupp.mapRange.linearEquiv (fun a ↦ (piece a).symm.dualMap) ψ) (e x) =
      pW ψ x := by
  have hx : x ∈ ⨆ a, W a := by rw [hW]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mem a x hx =>
    let y : W a := ⟨x, hx⟩
    change pZ (DFinsupp.mapRange.linearEquiv (fun b ↦ (piece b).symm.dualMap) ψ)
      (e (y : M)) = pW ψ (y : M)
    rw [← he a y, hpZ, hpW, DFinsupp.mapRange.linearEquiv_apply,
      DFinsupp.mapRange_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]

end SourceComparison

section EvaluationSquare

namespace TauCeti.FormalVertexAxioms.WeakModule.Hom

variable {R V M N M' N' M'' N'' : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] [AddCommGroup M''] [Module R M'']
  [AddCommGroup N''] [Module R N''] {A : TauCeti.FormalVertexAxioms R V}
  {B : A.WeakModule M} {C : A.WeakModule N}
  {B' : A.WeakModule M'} {C' : A.WeakModule N'}
  {B'' : A.WeakModule M''} {C'' : A.WeakModule N''}

/-- Double transposition commutes with the actual evaluation maps. Pairing determines each
arrow uniquely; the two transpose arrows are genuine all-mode module homomorphisms. -/
theorem evaluation_doubleTranspose_square (f : B.Hom C) (f' : C'.Hom B') (f'' : B''.Hom C'')
    (pB : M' →ₗ[R] Module.Dual R M) (pC : N' →ₗ[R] Module.Dual R N)
    (pB' : M'' →ₗ[R] Module.Dual R M') (pC' : N'' →ₗ[R] Module.Dual R N')
    (eB : M →ₗ[R] M'') (eC : N →ₗ[R] N'') (hs : Function.Injective pC')
    (hf : ∀ ψ x, pB (f' ψ) x = pC ψ (f x))
    (hf' : ∀ ψ χ, pC' (f'' ψ) χ = pB' ψ (f' χ))
    (heB : ∀ x ψ, pB' (eB x) ψ = pB ψ x)
    (heC : ∀ x ψ, pC' (eC x) ψ = pC ψ x) :
    f''.toLinearMap.comp eB = eC.comp f.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply hs
  apply LinearMap.ext
  intro ψ
  simp only [LinearMap.comp_apply, coe_toLinearMap, hf', heB, heC, hf]

end TauCeti.FormalVertexAxioms.WeakModule.Hom

end EvaluationSquare
