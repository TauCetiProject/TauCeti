/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.HighestWeight
public import Mathlib.Algebra.Lie.Matrix
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Lie.Chevalley.BaseChange
import TauCeti.Algebra.Lie.Chevalley.Reductive
import TauCeti.Algebra.Lie.DirectSum
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.Integral
import TauCeti.LinearAlgebra.RootSystem.IntegralDominance
import TauCeti.RepresentationTheory.Lie.AdNilpotent

/-!
# Matrix representations of the Chevalley Lie algebra with diagonal Cartan part

Let `P` be a finite reduced root datum with character lattice `X` and cocharacter lattice `Y`, and
let `K` be a field of characteristic zero. This file studies the matrix representations `f` of the
Chevalley Lie algebra of `P` over `K` in which every Cartan vector `H_y` acts by the diagonal matrix
with entries `⟨x_a, y⟩`, for a family of weights `x_a` in `X`.

A root vector `eᵢ` then has nonzero entries only at positions `(a, a')` with `x_a = x_{a'} + αᵢ`.
If the weights span `X`, the representation is faithful, including on the centre. Such a
representation exists: the weights of the highest weight modules of finitely many dominant weights
spanning `X` span `X`, and these modules are finite-dimensional.

## Main results

* `RootPairing.ChevalleyLieAlgebra.eq_add_root_of_apply_ne_zero`: the support of a root vector.
* `RootPairing.ChevalleyLieAlgebra.map_tmul_root_ne_zero`: if the weights span the character
  lattice, then no root vector acts by zero.
* `RootPairing.ChevalleyLieAlgebra.injective_of_span_eq_top`: a representation whose weights span
  the character lattice is faithful.
* `RootPairing.ChevalleyLieAlgebra.reflection_eq_of_weylUnit_apply_ne_zero`: the Weyl element of a
  root permutes the weights by the reflection in the root.
* `RootPairing.ChevalleyLieAlgebra.exists_injective_matrix`: a faithful representation of this form
  exists.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §20–21, §27.
-/

public section

open LieAlgebra LieModule Module TauCeti TensorProduct
open RootPairing.ChevalleyLieAlgebra
open scoped DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

namespace RootPairing.ChevalleyLieAlgebra

variable {c : P.ChevalleyConstants} {K : Type*} [CommRing K]
  {n : Type*} [Fintype n] [DecidableEq n] {wt : n → X}

local notation "A₀" => K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c
local notation "e[" i "]" => ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀)
local notation "h[" y "]" => ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y : A₀)

/-- If every Cartan vector `H_y` acts by the diagonal matrix with entries `⟨x_a, y⟩`, the Cartan
subalgebra acts through the scalar extended pairing. -/
theorem map_baseChange_cartan {f : A₀ →ₗ⁅K⁆ Matrix n n K}
    (hf : ∀ y, f h[y] = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : K)) (t : K ⊗[ℤ] Y) :
    f ((cartan c).baseChange K t) = Matrix.diagonal fun a ↦
      P.toLinearMap.baseChangePairing K (1 ⊗ₜ wt a) t := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.diagonal_add]
  | tmul x y =>
    rw [LinearMap.baseChange_tmul, ← mul_one x, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      map_smul, hf]
    ext a a'
    by_cases h : a = a' <;> simp [h, Matrix.diagonal, mul_comm]

section IsDomain

variable [IsDomain K] [CharZero K]

/-- If every Cartan vector `H_y` acts by the diagonal matrix with entries `⟨x_a, y⟩`, a nonzero
entry of `eᵢ` at the position `(a, a')` forces `x_a = x_{a'} + αᵢ`. -/
theorem eq_add_root_of_apply_ne_zero {f : A₀ →ₗ⁅K⁆ Matrix n n K}
    (hf : ∀ y, f h[y] = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : K))
    {i : ι} {a a' : n} (h : f e[i] a a' ≠ 0) :
    wt a = wt a' + P.root i := by
  refine (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective (LinearMap.ext fun y ↦ ?_)
  have h' := congrFun (congrFun (congrArg f (tmul_cartan_lie_tmul_root c y i)) a) a'
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, hf, map_smul, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h'
  have : (P.toLinearMap (wt a) y : K) - P.toLinearMap (wt a') y = P.toLinearMap (P.root i) y :=
    mul_right_cancel₀ h (by linear_combination h')
  rw [map_add, LinearMap.add_apply]
  exact_mod_cast sub_eq_iff_eq_add'.mp this

omit [IsDomain K] in
/-- If every Cartan vector `H_y` acts by the diagonal matrix with entries `⟨x_a, y⟩`, and the
weights `x_a` span the character lattice, then no root vector acts by zero. -/
theorem map_tmul_root_ne_zero {f : A₀ →ₗ⁅K⁆ Matrix n n K}
    (hf : ∀ y, f h[y] = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : K))
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) (i : ι) : f e[i] ≠ 0 := fun h0 ↦ by
  -- Otherwise the coroot acts by zero, so it pairs to zero with every weight.
  have h1 : f h[P.coroot i] = 0 := by
    rw [← tmul_root_lie_tmul_root_reflectionPerm, LieHom.map_lie, h0, zero_lie]
  rw [hf] at h1
  have h2 : P.toLinearMap.flip (P.coroot i) = 0 := LinearMap.ext_on_range hwt fun a ↦ by
    simpa using congrFun (congrFun h1 a) a
  simpa using LinearMap.congr_fun h2 (P.root i)

/-- A matrix representation in which every Cartan vector `H_y` acts by the diagonal matrix with
entries `⟨x_a, y⟩` is faithful if the weights `x_a` span the character lattice. -/
theorem injective_of_span_eq_top {f : A₀ →ₗ⁅K⁆ Matrix n n K}
    (hf : ∀ y, f h[y] = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : K))
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) :
    Function.Injective f := by
  have := Module.IsReflexive.of_isPerfPair P.toLinearMap
  have : Module.Finite ℤ X := Module.finite_def.mpr (hwt ▸ Submodule.fg_span (Set.finite_range wt))
  have : Module.Free ℤ X := inferInstance
  have : Module.Finite ℤ Y := .equiv P.toLinearMap.flip.toPerfPair.symm
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨t, g⟩, rfl⟩ := (baseChangeEquiv c K).symm.surjective x
  have := Fintype.ofFinite ι
  rw [baseChangeEquiv_symm_apply, map_add, map_baseChange_cartan hf,
    Finsupp.sum_fintype _ _ (by simp), map_sum] at hx
  have hentry (a a' : n) := congrFun (congrFun hx a) a'
  have hsmul (i : ι) : f (g i ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) = g i • f e[i] := by
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [hsmul, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at hentry
  have ht : t = 0 := by
    have := Module.IsReflexive.of_isPerfPair P.toLinearMap.flip
    have : Module.Free ℤ Y := inferInstance
    refine (LinearMap.IsPerfPair.bijective_right (P.toLinearMap.baseChangePairing K)).injective ?_
    rw [map_zero]
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    refine LinearMap.ext_on_range hwt fun a ↦ ?_
    have h := hentry a a
    rw [Matrix.diagonal_apply_eq, Finset.sum_eq_zero fun i _ ↦ ?_, add_zero] at h
    · simpa using h
    · by_contra hi
      exact P.ne_zero i (left_eq_add.mp
        (eq_add_root_of_apply_ne_zero hf (right_ne_zero_of_mul hi)))
  have hg : g = 0 := by
    ext j
    obtain ⟨a, a', hj⟩ : ∃ a a', f e[j] a a' ≠ 0 := by
      by_contra! h
      exact map_tmul_root_ne_zero hf hwt j (Matrix.ext h)
    have h := hentry a a'
    rw [ht, Finset.sum_eq_single j] at h
    · simpa [Matrix.diagonal, hj] using h
    · intro i _ hij
      by_contra hi
      exact hij (P.root.injective (add_left_cancel
        ((eq_add_root_of_apply_ne_zero hf (right_ne_zero_of_mul hi)).symm.trans
          (eq_add_root_of_apply_ne_zero hf hj))))
    · simp
  rw [ht, hg, Prod.mk_zero_zero, map_zero]

end IsDomain

end RootPairing.ChevalleyLieAlgebra

namespace RootPairing.ChevalleyLieAlgebra

variable {c : P.ChevalleyConstants} {K : Type*} [Field K] [CharZero K]
  {n : Type*} [Fintype n] [DecidableEq n] {wt : n → X}

local notation "A₀" => K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c
local notation "e[" i "]" => ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀)
local notation "h[" y "]" => ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y : A₀)

/-- A root vector acts nilpotently in every finite-dimensional matrix representation. -/
theorem isNilpotent_map_tmul_root (f : A₀ →ₗ⁅K⁆ Matrix n n K) (i : ι) : IsNilpotent (f e[i]) := by
  let e : Matrix n n K ≃ₐ[K] Module.End K (n → K) := Matrix.toLinAlgEquiv'
  rw [← IsNilpotent.map_iff e.injective]
  exact isNilpotent_apply_of_lie_eq_smul (ρ := e.toLieEquiv.toLieHom.comp f) (two_ne_zero (α := K))
    ((isSl2Triple_tmul_root c K i).lie_h_e_smul K)

/-- **Weyl elements permute the weights of a matrix representation.** If every Cartan vector `H_y`
acts by the diagonal matrix with entries `⟨x_a, y⟩`, then the entry of the Weyl element
`exp(eᵢ) exp(-e₋ᵢ) exp(eᵢ)` at the position `(a, a')` vanishes unless the reflection in `αᵢ` sends
`x_a` to `x_{a'}`. -/
theorem reflection_eq_of_weylUnit_apply_ne_zero {f : A₀ →ₗ⁅K⁆ Matrix n n K}
    (hf : ∀ y, f h[y] = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : K))
    {i : ι} {a a' : n}
    (h : (weylUnit (isNilpotent_map_tmul_root f i)
      (isNilpotent_map_tmul_root f (P.reflectionPerm i i)) : Matrix n n K) a a' ≠ 0) :
    P.reflection i (wt a) = wt a' := by
  by_cases hi : f h[P.coroot i] = 0
  · -- Both root vectors act by zero, so the Weyl element is the identity.
    have he (j : ι) (hj : P.pairing j i ≠ 0) : f e[j] = 0 := by
      have h' := congrArg f (tmul_cartan_lie_tmul_root (K := K) c (P.coroot i) j)
      rw [LieHom.map_lie, hi, zero_lie, map_smul, P.root_coroot_eq_pairing, eq_comm] at h'
      exact (smul_eq_zero.mp h').resolve_left (Int.cast_ne_zero.mpr hj)
    obtain rfl : a = a' := by
      by_contra haa
      simp [he i (by simp), he (P.reflectionPerm i i) (by simp), haa] at h
    have h' := congrFun (congrFun (hf (P.coroot i)) a) a
    rw [hi, Matrix.diagonal_apply_eq, Matrix.zero_apply] at h'
    simp [P.reflection_apply, Int.cast_eq_zero.mp h'.symm]
  refine (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective (LinearMap.ext fun y ↦ ?_)
  have t := (isSl2Triple_tmul_root c K i).map f hi
  have h' := weylUnit_conj_of_lie_eq_smul (K := K) t (isNilpotent_map_tmul_root f i)
    (isNilpotent_map_tmul_root f _) (y := f h[y]) (c := (P.toLinearMap (P.root i) y : K))
    (by rw [← LieHom.map_lie, tmul_cartan_lie_tmul_root, map_smul])
    (by rw [← LieHom.map_lie, tmul_cartan_lie_tmul_root_reflectionPerm, map_neg, map_smul])
  rw [Units.mul_inv_eq_iff_eq_mul, hf, hf, ← Matrix.diagonal_smul, Matrix.diagonal_sub] at h'
  have h2 := congrFun (congrFun h' a) a'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h2
  have h3 := mul_right_cancel₀ h h2
  refine Int.cast_injective (α := K) ?_
  rw [P.reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Int.cast_sub, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Int.cast_mul, mul_comm]
  simp

end RootPairing.ChevalleyLieAlgebra

namespace RootPairing.Base

variable (b : P.Base) (c : P.ChevalleyConstants) (K : Type*) [Field K] [CharZero K]
  [Module.Finite ℤ Y]

local notation "A₀" => K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c
local notation "e[" i "]" => ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i : A₀)
local notation "h[" y "]" => ((1 : K) ⊗ₜ[ℤ] ChevalleyLieAlgebra.cartan c y : A₀)

/-- The vectors on which every Cartan vector `H_y` acts by `⟨x, y⟩`. -/
private noncomputable def cartanWeightSpace (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule A₀ M] [LieModule K A₀ M] (x : X) : Submodule K M :=
  ⨅ y : Y, (toEnd K A₀ M h[y]).eigenspace (P.toLinearMap x y : K)

omit [CharZero K] [Module.Finite ℤ Y] in
private theorem mem_cartanWeightSpace {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule A₀ M] [LieModule K A₀ M] {x : X} {m : M} :
    m ∈ cartanWeightSpace c K M x ↔ ∀ y, ⁅h[y], m⁆ = (P.toLinearMap x y : K) • m := by
  simp [cartanWeightSpace, Submodule.mem_iInf]

/-- The highest weight module is the sum of its weight spaces. -/
private theorem iSup_cartanWeightSpace_eq_top (x : X) :
    ⨆ x', cartanWeightSpace c K (b.HighestWeightModule c K x) x' = ⊤ := by
  let V := b.HighestWeightModule c K x
  let U : Submodule K V := ⨆ x', cartanWeightSpace c K V x'
  have hU (z : A₀) {m : V} (hm : m ∈ U) : ⁅z, m⁆ ∈ U := by
    induction hm using Submodule.iSup_induction' with
    | mem x' m hm =>
      have h0 : U.mkQ ∘ₗ (toEnd K A₀ V : A₀ →ₗ[K] Module.End K V).flip m = 0 := by
        refine baseChange_linearMap_ext c (fun y ↦ ?_) fun i ↦ ?_
        · rw [LinearMap.zero_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, LinearMap.flip_apply, LieHom.coe_toLinearMap,
            toEnd_apply_apply, (mem_cartanWeightSpace c K).mp hm]
          exact U.smul_mem _ (Submodule.mem_iSup_of_mem x' hm)
        · rw [LinearMap.zero_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, LinearMap.flip_apply, LieHom.coe_toLinearMap,
            toEnd_apply_apply]
          refine Submodule.mem_iSup_of_mem (x' + P.root i)
            ((mem_cartanWeightSpace c K).mpr fun y ↦ ?_)
          have h (a : K) : ⁅a • e[i], m⁆ = a • ⁅e[i], m⁆ := smul_lie a _ m
          rw [leibniz_lie, tmul_cartan_lie_tmul_root, (mem_cartanWeightSpace c K).mp hm, h,
            lie_smul, ← add_smul, map_add, LinearMap.add_apply, Int.cast_add, add_comm]
      have h := LinearMap.congr_fun h0 z
      rwa [LinearMap.zero_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at h
    | zero => rw [lie_zero]; exact U.zero_mem
    | add m m' _ _ h h' => rw [lie_add]; exact U.add_mem h h'
  let U' : LieSubmodule K A₀ V := { U with lie_mem := fun hm ↦ hU _ hm }
  have hU' : U' = ⊤ := by
    refine (eq_bot_or_eq_top U').resolve_left fun h ↦
      HighestWeightModule.generator_ne_zero b c K x ?_
    rw [← LieSubmodule.mem_bot (R := K) (L := A₀), ← h]
    exact Submodule.mem_iSup_of_mem x ((mem_cartanWeightSpace c K).mpr
      (HighestWeightModule.tmul_cartan_lie_generator b c K x))
  exact congrArg LieSubmodule.toSubmodule hU'

omit [Module.Finite ℤ Y] in
/-- A finite-dimensional weight module, in a basis of weight vectors. -/
private theorem exists_matrix (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule A₀ M] [LieModule K A₀ M] [FiniteDimensional K M]
    (htop : ⨆ x, cartanWeightSpace c K M x = ⊤) :
    ∃ (n : ℕ) (f : A₀ →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K) (wt : Fin n → X),
      (∀ x, cartanWeightSpace c K M x ≠ ⊥ → x ∈ Set.range wt) ∧
        ∀ y, f h[y] = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : K) := by
  classical
  have hinj : Function.Injective fun (x : X) (y : Y) ↦ (P.toLinearMap x y : K) := fun x x' h ↦
    (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
      (LinearMap.ext fun y ↦ Int.cast_injective (α := K) (congrFun h y))
  have hint : DirectSum.IsInternal fun x : X ↦ cartanWeightSpace c K M x :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨(iSupIndep_iInf_eigenspace fun y : Y ↦ toEnd K A₀ M h[y]).comp hinj, htop⟩
  let B := hint.collectedBasis fun x ↦ Basis.ofVectorSpace K _
  have := Module.Finite.finite_basis B
  let e := Finite.equivFin (Σ x, Basis.ofVectorSpaceIndex K (cartanWeightSpace c K M x))
  let B' := B.reindex e
  refine ⟨_, ((LinearMap.toMatrixAlgEquiv B').toLieEquiv.toLieHom.comp (toEnd K A₀ M)),
    fun a ↦ (e.symm a).1, fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have : Nontrivial (cartanWeightSpace c K M x) := Submodule.nontrivial_iff_ne_bot.mpr hx
    obtain ⟨i⟩ := (Basis.ofVectorSpace K (cartanWeightSpace c K M x)).index_nonempty
    exact ⟨e ⟨x, i⟩, by simp⟩
  · have hB (a) : ⁅h[y], B' a⁆ = (P.toLinearMap (e.symm a).1 y : K) • B' a := by
      refine (mem_cartanWeightSpace c K).mp ?_ y
      rw [Basis.reindex_apply]
      exact hint.collectedBasis_mem _ _
    have h : LinearMap.toMatrixAlgEquiv B' (toEnd K A₀ M h[y]) =
        Matrix.diagonal fun a ↦ (P.toLinearMap (e.symm a).1 y : K) := by
      ext a a'
      rw [LinearMap.toMatrixAlgEquiv_apply, toEnd_apply_apply, hB, map_smul, smul_apply,
        Basis.repr_self, smul_eq_mul]
      rcases eq_or_ne a a' with rfl | haa
      · rw [Finsupp.single_eq_same, mul_one, Matrix.diagonal_apply_eq]
      · rw [Finsupp.single_eq_of_ne haa, mul_zero, Matrix.diagonal_apply_ne _ haa]
    exact h

end RootPairing.Base

namespace RootPairing.ChevalleyLieAlgebra

open Base

variable (c : P.ChevalleyConstants) (K : Type*) [Field K] [CharZero K] [Module.Finite ℤ Y]

/-- Over a field of characteristic zero, the Chevalley Lie algebra of a reduced root datum has a
faithful matrix representation in which every Cartan vector `H_y` acts by the diagonal matrix with
entries `⟨x_a, y⟩`, for finitely many weights `x_a` spanning the character lattice. -/
theorem exists_injective_matrix :
    ∃ (n : ℕ) (f : K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K)
      (wt : Fin n → X), Function.Injective f ∧
      Submodule.span ℤ (Set.range wt) = ⊤ ∧
        ∀ y, f (1 ⊗ₜ cartan c y) = Matrix.diagonal fun a ↦ (P.toLinearMap (wt a) y : K) := by
  classical
  have := c.isReduced
  obtain ⟨b⟩ := P.nonempty_base_int
  have := Module.IsReflexive.of_isPerfPair P.toLinearMap.flip
  have : Module.Free ℤ Y := inferInstance
  have : Module.Finite ℤ X := .equiv P.toLinearMap.toPerfPair.symm
  obtain ⟨t, ht, htop⟩ := P.exists_finset_dominantChamber_span_eq_top b ℤ
  let V (j : t) := b.HighestWeightModule c K (j : X)
  have (j : t) : FiniteDimensional K (V j) :=
    (HighestWeightModule.finiteDimensional_iff b c K).mpr (ht j.property)
  have hle (j : t) (x : X) : cartanWeightSpace c K (V j) x ≤
      (cartanWeightSpace c K (⨁ j, V j) x).comap (DirectSum.lof K t V j) := fun m hm ↦ by
    rw [Submodule.mem_comap, mem_cartanWeightSpace]
    intro y
    rw [← DirectSum.lof_lie, (mem_cartanWeightSpace c K).mp hm, map_smul]
  obtain ⟨n, f, wt, hwt, hf⟩ := exists_matrix c K (⨁ j, V j) <| by
    rw [eq_top_iff, ← DFinsupp.iSup_range_lsingle, iSup_le_iff]
    intro j
    rw [LinearMap.range_eq_map, ← b.iSup_cartanWeightSpace_eq_top c K (j : X), Submodule.map_iSup]
    exact iSup_mono fun x ↦ Submodule.map_le_iff_le_comap.mpr (hle j x)
  have hspan : Submodule.span ℤ (Set.range wt) = ⊤ := by
    refine top_unique (htop.ge.trans (Submodule.span_mono fun x hx ↦ hwt x fun hbot ↦ ?_))
    have h := hle ⟨x, hx⟩ x ((mem_cartanWeightSpace c K).mpr
      (HighestWeightModule.tmul_cartan_lie_generator b c K x))
    rw [hbot, Submodule.comap_bot, LinearMap.mem_ker] at h
    exact HighestWeightModule.generator_ne_zero b c K x
      (DirectSum.of_injective (β := V) ⟨x, hx⟩ (h.trans (map_zero _).symm))
  exact ⟨n, f, wt, injective_of_span_eq_top hf hspan, hspan, hf⟩

end RootPairing.ChevalleyLieAlgebra
