/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.LinearAlgebra.SymmetricPower.TensorProduct
public import TauCeti.LinearAlgebra.TensorPower.Symmetric
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.SymmetricPower.Basis

/-!
# The determinant pairing on symmetric tensors

Wedge corresponding slots of two tensors and take the class in the symmetric power of the
exterior square. If the first tensor is permutation invariant, this pairing descends in the
second variable to the symmetric power. For a rank-two coefficient module the exterior square
is the determinant line, whose symmetric power agrees canonically with its tensor power.
For a free rank-two module, the pairing identifies symmetric tensors with the determinant-valued
dual of the symmetric power in every degree.

The contraction uses the symmetric-tensor and symmetric-quotient duality of
[Kings–Loeffler–Zerbes, *Rankin–Eisenstein classes for modular forms*, §5.1]
(https://arxiv.org/abs/1501.03289v2).
-/

public section

open PiTensorProduct Module
open scoped TensorProduct

open SymmetricPower (tmulTensorPower tmulTensorPower_reindex_tmul_reindex
  tmulTensorPower_tprod_tmul_tprod tmulTensorPower_map_tmul_map)

namespace TensorPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ}

/-- Pair a symmetric tensor with a symmetric power by wedging corresponding slots.
For rank two, the values lie in the corresponding power of the determinant line. -/
noncomputable def symmetricDeterminantPairing :
    symmetricTensors R M n →ₗ[R] Sym[R]^n M →ₗ[R] Sym[R]^n (⋀[R]^2 M) := by
  let wedge := TensorProduct.lift (exteriorPower.ιMulti R 2 :
    M [⋀^Fin 2]→ₗ[R] (⋀[R]^2 M)).toMultilinearMap.toBilinMap
  let B := TensorProduct.curry ((SymmetricPower.map wedge).comp (tmulTensorPower R (Fin n) M M))
  let F := B.flip.compl₂ (symmetricTensors R M n).subtype
  refine (SymmetricPower.lift (F.compMultilinearMap (tprod R)) ?_).flip
  intro σ
  apply MultilinearMap.ext
  intro v
  apply LinearMap.ext
  intro x
  have hre : reindex R (fun _ ↦ M) σ.symm (tprod R v) = tprod R fun i ↦ v (σ i) := by
    rw [reindex_tprod, Equiv.symm_symm]
  simp only [F, B, MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
    LinearMap.compl₂_apply, LinearMap.flip_apply, Submodule.subtype_apply,
    TensorProduct.curry_apply, LinearMap.comp_apply]
  conv_lhs =>
    rw [← hre, ← mem_symmetricTensors.mp x.property σ.symm]
  rw [tmulTensorPower_reindex_tmul_reindex]

/-- The pairing with the class of a tensor is the symmetric class of the slotwise wedges. -/
@[simp]
theorem symmetricDeterminantPairing_mk
    (x : symmetricTensors R M n) (y : ⨂[R]^n M) :
    symmetricDeterminantPairing x (SymmetricPower.mk R (Fin n) M y) =
      SymmetricPower.map (TensorProduct.lift (exteriorPower.ιMulti R 2 :
        M [⋀^Fin 2]→ₗ[R] (⋀[R]^2 M)).toMultilinearMap.toBilinMap)
        (tmulTensorPower R (Fin n) M M ((x : ⨂[R]^n M) ⊗ₜ y)) := by
  rw [symmetricDeterminantPairing, LinearMap.flip_apply, SymmetricPower.lift_mk]
  rw [← PiTensorProduct.lift_symm, LinearEquiv.apply_symm_apply]
  simp

/-- A diagonal tensor pairs by wedging its common letter with each slot. -/
@[simp]
theorem symmetricDeterminantPairing_tprod_const (u : M) (v : Fin n → M) :
    symmetricDeterminantPairing
      (⟨tprod R fun _ : Fin n ↦ u, tprod_const_mem_symmetricTensors u⟩ :
        symmetricTensors R M n) (⨂ₛ[R] i, v i) =
      ⨂ₛ[R] i, exteriorPower.ιMulti R 2 ![u, v i] := by
  rw [SymmetricPower.tprod, LinearMap.compMultilinearMap_apply, symmetricDeterminantPairing_mk,
    tmulTensorPower_tprod_tmul_tprod, SymmetricPower.map_tprod]
  simp only [TensorProduct.lift.tmul, MultilinearMap.toBilinMap_apply,
    AlternatingMap.coe_multilinearMap]

/-- The determinant pairing commutes with a linear map on the coefficient module,
acting on its values through the second exterior power. -/
theorem symmetricDeterminantPairing_map (f : M →ₗ[R] N)
    (x : symmetricTensors R M n) (y : Sym[R]^n M) :
    symmetricDeterminantPairing (mapSymmetricTensors f n x) (SymmetricPower.map f y) =
      SymmetricPower.map (exteriorPower.map 2 f) (symmetricDeterminantPairing x y) := by
  let wedgeM := TensorProduct.lift (exteriorPower.ιMulti R 2 :
    M [⋀^Fin 2]→ₗ[R] (⋀[R]^2 M)).toMultilinearMap.toBilinMap
  let wedgeN := TensorProduct.lift (exteriorPower.ιMulti R 2 :
    N [⋀^Fin 2]→ₗ[R] (⋀[R]^2 N)).toMultilinearMap.toBilinMap
  have hw : wedgeN.comp (TensorProduct.map f f) = (exteriorPower.map 2 f).comp wedgeM := by
    refine TensorProduct.ext' fun u v ↦ ?_
    simp only [wedgeM, wedgeN, LinearMap.comp_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, MultilinearMap.toBilinMap_apply, AlternatingMap.coe_multilinearMap]
    symm
    calc
      _ = exteriorPower.ιMulti R 2 (f ∘ ![u, v]) := exteriorPower.map_apply_ιMulti f _
      _ = _ := by
        apply congrArg (fun w ↦ exteriorPower.ιMulti R 2 w)
        funext j
        fin_cases j <;> rfl
  obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk R (Fin n) M) y
  simp only [SymmetricPower.map_mk, symmetricDeterminantPairing_mk, coe_mapSymmetricTensors_apply,
    tmulTensorPower_map_tmul_map]
  rw [← LinearMap.comp_apply, ← SymmetricPower.map_comp, hw, SymmetricPower.map_comp]
  rfl

/-- In a two-vector basis, pairing with a word of basis vectors reads the coordinate at
the complementary word, scaled by the symmetric product of the ordered wedges of the
complementary pairs. -/
theorem symmetricDeterminantPairing_tprod_basis_rev (b : Module.Basis (Fin 2) R M)
    (x : symmetricTensors R M n) (w : Fin n → Fin 2) :
    symmetricDeterminantPairing x (⨂ₛ[R] i, b (w i).rev) =
      (Basis.piTensorProduct fun _ ↦ b).repr (x : ⨂[R]^n M) w •
        (⨂ₛ[R] i, exteriorPower.ιMulti R 2 ![b (w i), b (w i).rev]) := by
  classical
  rw [SymmetricPower.tprod, LinearMap.compMultilinearMap_apply, symmetricDeterminantPairing_mk]
  let W := TensorProduct.lift (exteriorPower.ιMulti R 2 :
    M [⋀^Fin 2]→ₗ[R] (⋀[R]^2 M)).toMultilinearMap.toBilinMap
  let B := Basis.piTensorProduct fun _ : Fin n ↦ b
  let z := ⨂ₛ[R] i, exteriorPower.ιMulti R 2 ![b (w i), b (w i).rev]
  refine LinearMap.congr_fun (B.ext
    (f₁ := (SymmetricPower.map W).comp ((tmulTensorPower R (Fin n) M M).comp
      ((TensorProduct.mk R _ _).flip (tprod R fun i ↦ b (w i).rev))))
    (f₂ := (B.coord w).smulRight z) fun v ↦ ?_) (x : ⨂[R]^n M)
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp only [B, Basis.piTensorProduct_apply, tmulTensorPower_tprod_tmul_tprod,
    SymmetricPower.map_tprod, W, TensorProduct.lift.tmul, MultilinearMap.toBilinMap_apply,
    AlternatingMap.coe_multilinearMap]
  by_cases hv : v = w
  · subst v
    rw [Finsupp.single_eq_same, one_smul]
  · have hi : ∃ i, v i ≠ w i := by simpa only [funext_iff, not_forall] using hv
    obtain ⟨i, hi⟩ := hi
    have hrev : ∀ a c : Fin 2, a ≠ c → a = c.rev := by decide
    have heq := hrev (v i) (w i) hi
    rw [Finsupp.single_eq_of_ne (Ne.symm hv), zero_smul,
      (SymmetricPower.tprod R).map_coord_zero i]
    simp [heq]

/-- Each word of complementary wedges is a generator of the determinant power, since its
factors are the chosen determinant generator up to signs. -/
private theorem bijective_smul_tprod_complementary_wedges (b : Basis (Fin 2) R M)
    (w : Fin n → Fin 2) :
    Function.Bijective (fun r : R ↦
      r • (⨂ₛ[R] i, exteriorPower.ιMulti R 2 ![b (w i), b (w i).rev])) := by
  classical
  let d := exteriorPower.ιMulti R 2 ![b 0, b 1]
  let c := (Basis.singleton Unit R).map b.exteriorPowerTopEquiv.symm
  let e := (LinearEquiv.funUnique (Sym Unit n) R R).symm.trans (c.symmetricPower n).equivFun.symm
  have hd : ∀ j, c j = d := by
    intro j
    rw [Basis.map_apply, Basis.singleton_apply, Basis.exteriorPowerTopEquiv_symm_apply, one_smul]
    exact congrArg (exteriorPower.ιMulti R 2) (funext fun i ↦ by fin_cases i <;> rfl)
  have he : e 1 = (⨂ₛ[R] (_ : Fin n), d) := by
    have hs : (default : Sym Unit n) = Sym.ofFn (fun _ ↦ ()) := Subsingleton.elim _ _
    simp [e, LinearEquiv.funUnique, Basis.equivFun_symm_apply, Finset.univ_unique, hs, hd]
  let s : Fin n → Rˣ := fun i ↦ if w i = 0 then 1 else -1
  have hw (i : Fin n) :
      exteriorPower.ιMulti R 2 ![b (w i), b (w i).rev] = (s i : R) • d := by
    have h (j : Fin 2) : exteriorPower.ιMulti R 2 ![b j, b j.rev] =
        (↑(if j = 0 then (1 : Rˣ) else -1) : R) • d := by
      fin_cases j
      · simp [d]
      · calc
          _ = -d := exteriorPower.ιMulti_two_swap (b 0) (b 1)
          _ = _ := (neg_one_smul R d).symm
    exact h (w i)
  have hz : (⨂ₛ[R] i, exteriorPower.ιMulti R 2 ![b (w i), b (w i).rev]) =
      (↑(∏ i, s i) : R) • e 1 := by
    have hs : (↑(∏ i, s i) : R) = ∏ i, (s i : R) :=
      map_prod (Units.coeHom R) s Finset.univ
    rw [he, hs]
    simpa only [hw, RingHom.id_apply] using
      (SymmetricPower.tprod R).map_smul_univ (fun i ↦ (s i : R)) (fun _ ↦ d)
  convert (e.trans (LinearEquiv.smulOfUnit (∏ i, s i))).bijective using 1
  funext r
  rw [hz, smul_comm, ← map_smul, smul_eq_mul, _root_.mul_one]
  rfl

/-- For a free rank-two module, the determinant pairing identifies symmetric tensors with
linear maps from the symmetric power to the corresponding power of the determinant line.
This duality is integral in every degree. -/
noncomputable def symmetricDeterminantPairingEquiv (h : Nonempty (Basis (Fin 2) R M)) :
    symmetricTensors R M n ≃ₗ[R] (Sym[R]^n M →ₗ[R] Sym[R]^n (⋀[R]^2 M)) := by
  classical
  let b := Classical.choice h
  let B := Basis.piTensorProduct fun _ : Fin n ↦ b
  refine LinearEquiv.ofBijective symmetricDeterminantPairing ⟨?_, ?_⟩
  · intro x x' h
    apply Subtype.ext
    apply B.ext_elem
    intro w
    have hw := LinearMap.congr_fun h (⨂ₛ[R] i, b (w i).rev)
    rw [symmetricDeterminantPairing_tprod_basis_rev, symmetricDeterminantPairing_tprod_basis_rev]
      at hw
    exact (bijective_smul_tprod_complementary_wedges b w).1 hw
  · intro φ
    -- Recover the word coordinates by dividing by the corresponding determinant generator.
    let y := fun w : Fin n → Fin 2 ↦ (⨂ₛ[R] i, b (w i).rev)
    let z := fun w : Fin n → Fin 2 ↦
      (⨂ₛ[R] i, exteriorPower.ιMulti R 2 ![b (w i), b (w i).rev])
    choose a ha using fun w ↦ (bijective_smul_tprod_complementary_wedges b w).2 (φ (y w))
    let x := B.equivFun.symm a
    have hx (w : Fin n → Fin 2) : B.repr x w = a w := B.coord_equivFun_symm w a
    have hs : x ∈ symmetricTensors R M n := by
      refine (mem_symmetricTensors_iff_repr b).2 fun σ w ↦ ?_
      rw [hx, hx]
      apply (bijective_smul_tprod_complementary_wedges b w).1
      have hy : y (w ∘ σ) = y w := SymmetricPower.tprod_equiv (R := R) σ (fun i ↦ b (w i).rev)
      have hz : z (w ∘ σ) = z w :=
        SymmetricPower.tprod_equiv (R := R) σ
          (fun i ↦ exteriorPower.ιMulti R 2 ![b (w i), b (w i).rev])
      calc
        a (w ∘ σ) • z w = a (w ∘ σ) • z (w ∘ σ) := congrArg (a (w ∘ σ) • ·) hz.symm
        _ = φ (y w) := (ha _).trans (congrArg φ hy)
        _ = a w • z w := (ha _).symm
    refine ⟨⟨x, hs⟩, (b.symmetricPower n).ext fun s ↦ ?_⟩
    obtain ⟨v, rfl⟩ := Sym.ofFn_surjective s
    rw [Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn]
    let w : Fin n → Fin 2 := fun i ↦ (v i).rev
    have hφ := (symmetricDeterminantPairing_tprod_basis_rev b ⟨x, hs⟩ w).trans
      ((congrArg (fun r : R ↦ r • z w) (hx w)).trans (ha w))
    simpa only [y, w, Fin.rev_rev] using hφ

/-- The duality equivalence acts by the determinant pairing. -/
@[simp]
theorem symmetricDeterminantPairingEquiv_apply (h : Nonempty (Basis (Fin 2) R M))
    (x : symmetricTensors R M n) :
    symmetricDeterminantPairingEquiv h x = symmetricDeterminantPairing x :=
  (rfl)

end TensorPower
