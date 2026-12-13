/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.EvalMulLeft
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.Topology.ContinuousMap.UltrametricStoneWeierstrass
import TauCeti.Algebra.DirectSum.Supported

/-!
# Multipliers of dual Weyl modules evaluated along a family of matrices

Let `Φ` be a set of places, `z : C(X, Φ → Matrix (Fin N) (Fin N) k)` continuous and
`y : Φ → Matrix (Fin N) (Fin n) k` fixed. Evaluating polynomials in the variables `x_{τ,a,s}` at
`z γ τ * y τ` (`ContinuousMap.evalMulLeft`) sends the multi-place dual Weyl modules of the column
degrees in a set `D` onto a submodule of `C(X, k)`. The bideterminant expansion
`TauCeti.DualWeylModule.prodMvPolynomialMulLeft_prod_rename_bideterminant` is what writes the
evaluated generators as linear combinations of matrix coefficients.

If `D` is stable under raising the degree of the first column at `τ`, the first-column entries
`γ ↦ (z γ τ * y τ) a 0` are multipliers of this submodule. When the first column of every `y τ` is
one family `v`, linearly independent over a subfield `L` containing all entries of `z`, they
determine `z γ`, and the ultrametric Stone–Weierstrass theorem for modules applies: a continuous
function constant on the fibers of `z` is in the closure of the submodule if, on each fiber, some
member equals `1`. This holds as soon as every `z γ τ` is invertible and some `w` in a dual Weyl
module of a degree in `D` is a unit at `y`: the member is `γ ↦ (w y)⁻¹ * w ((z a)⁻¹ * z γ * y)`.

## Main definitions

* `ContinuousMap.evalMulLeftSubmodule`: the image of the dual Weyl modules of the degrees in `D`
  under `z.evalMulLeft y`, characterized by `ContinuousMap.mem_evalMulLeftSubmodule`.

## Main results

* `ContinuousMap.evalMulLeft_X_mem_leftOrder`: the first-column entries are multipliers.
* `ContinuousMap.exists_evalMulLeft_eq_one`: if every `z a τ` is invertible and some member of a
  dual Weyl module of a degree in `D` is a unit at `y`, then on the fiber of `z` through `a` some
  member of the submodule equals `1`.
* `ContinuousMap.mem_topologicalClosure_evalMulLeftSubmodule`: the density criterion.
* `ContinuousMap.mem_topologicalClosure_evalMulLeftSubmodule_of_isUnit`: the density criterion
  for invertible `z`.

## References

Adapted from the proof of `New.mem_uniformClosure_weylRep_coeff` (the space `S`, the multipliers
`h_mul` and the fiber comparison `z_eq`) in `src/Lib/GaloisRep/WeightCongruence.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), with the
polynomial model `TauCeti.multiDualWeylModule` in place of the semi-invariants `New.nabla`.
-/

public section

open TauCeti

namespace ContinuousMap

variable {X k Φ : Type*} [TopologicalSpace X] {N n : ℕ}

section Eval

variable [CommSemiring k] [TopologicalSpace k] [IsTopologicalSemiring k] [DecidableEq Φ]

/-- The span of the functions `γ ↦ F (z γ * y)`, for `F` in the multi-place dual Weyl modules of
`N`-rowed matrices of the column degrees in `D`. -/
noncomputable def evalMulLeftSubmodule (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) (D : Set (Φ → Fin n → ℕ)) : Submodule k C(X, k) :=
  (⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d).map (z.evalMulLeft y).toLinearMap

/-- The members of `z.evalMulLeftSubmodule y D` are the functions `γ ↦ F (z γ * y)` with `F` in
the supremum of the dual Weyl modules of the degrees in `D`. -/
theorem mem_evalMulLeftSubmodule {z : C(X, Φ → Matrix (Fin N) (Fin N) k)}
    {y : Φ → Matrix (Fin N) (Fin n) k} {D : Set (Φ → Fin n → ℕ)} {f : C(X, k)} :
    f ∈ z.evalMulLeftSubmodule y D ↔
      ∃ F ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d, z.evalMulLeft y F = f :=
  Submodule.mem_map

/-- The function `γ ↦ F (z γ * y)` lies in `z.evalMulLeftSubmodule y D` when `F` lies in the
supremum of the dual Weyl modules of the degrees in `D`. -/
theorem evalMulLeft_mem_evalMulLeftSubmodule {z : C(X, Φ → Matrix (Fin N) (Fin N) k)}
    {y : Φ → Matrix (Fin N) (Fin n) k} {D : Set (Φ → Fin n → ℕ)}
    {F : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k}
    (hF : F ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d) :
    z.evalMulLeft y F ∈ z.evalMulLeftSubmodule y D :=
  mem_evalMulLeftSubmodule.2 ⟨F, hF, rfl⟩

/-- **First-column entries are multipliers.** If raising the degree of the first column at the
place `τ` by one keeps a column degree in `D`, then for every row `a` the function
`γ ↦ (z γ τ * y τ) a 0` multiplies `z.evalMulLeftSubmodule y D` into itself. -/
theorem evalMulLeft_X_mem_leftOrder [NeZero n]
    (z : C(X, Φ → Matrix (Fin N) (Fin N) k)) (y : Φ → Matrix (Fin N) (Fin n) k)
    {D : Set (Φ → Fin n → ℕ)} (τ : Φ) (hD : ∀ d ∈ D, d + Pi.single τ (Pi.single 0 1) ∈ D)
    (a : Fin N) :
    z.evalMulLeft y (MvPolynomial.X ⟨τ, a, 0⟩) ∈ (z.evalMulLeftSubmodule y D).leftOrder := by
  -- multiplying by the variable maps the module of `d` into that of `d + Pi.single τ _`
  have hX : ∀ G ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d,
      MvPolynomial.X ⟨τ, a, 0⟩ * G ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d := by
    intro G hG
    rw [← iSup_subtype''] at hG ⊢
    refine TauCeti.DirectSum.mul_mem_iSup (S := {Pi.single τ (Pi.single 0 1)})
      (fun i hi j hj ↦ ?_) ?_ hG
    · rw [Set.mem_singleton_iff.mp hi, add_comm]
      exact hD j hj
    · exact Submodule.mem_iSup_of_mem ⟨_, rfl⟩
        (DualWeylModule.X_mem_multiDualWeylModule (N := fun _ ↦ N) (n := fun _ ↦ n) τ a)
  rw [Submodule.mem_leftOrder_iff]
  intro f hf
  obtain ⟨F, hF, rfl⟩ := mem_evalMulLeftSubmodule.1 hf
  rw [← map_mul]
  exact evalMulLeft_mem_evalMulLeftSubmodule (hX F hF)

end Eval

section Unit

variable [CommSemiring k] [TopologicalSpace k] [IsTopologicalSemiring k] [DecidableEq Φ]

/-- **A member equal to `1` on a fiber.** If every `z a τ` is invertible and `w` lies in the dual
Weyl module of a degree `d ∈ D` with `w y` a unit, then on the fiber of `z` through `a` the
function `γ ↦ (w y)⁻¹ * w ((z a)⁻¹ * z γ * y)` of `z.evalMulLeftSubmodule y D` equals `1`. -/
theorem exists_evalMulLeft_eq_one (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) {D : Set (Φ → Fin n → ℕ)}
    (a : X) (hz : ∀ τ, IsUnit (z a τ)) {d : Φ → Fin n → ℕ} (hd : d ∈ D)
    {w : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k} (hw : w ∈ multiDualWeylModule k (fun _ ↦ N) d)
    (hyw : IsUnit (MvPolynomial.eval (fun p ↦ y p.1 p.2.1 p.2.2) w)) :
    ∃ u ∈ z.evalMulLeftSubmodule y D, ∀ x, z x = z a → u x = 1 := by
  let F := Matrix.prodMvPolynomialMulLeft (fun τ ↦ (↑(hz τ).unit⁻¹ : Matrix (Fin N) (Fin N) k)) w
  have hF : F ∈ ⨆ d ∈ D, multiDualWeylModule k (fun _ ↦ N) d :=
    Submodule.mem_iSup_of_mem d <| Submodule.mem_iSup_of_mem hd <|
      DualWeylModule.prodMvPolynomialMulLeft_mem_multiDualWeylModule _ hw
  refine ⟨(↑hyw.unit⁻¹ : k) • z.evalMulLeft y F,
    Submodule.smul_mem _ _ (evalMulLeft_mem_evalMulLeftSubmodule hF), fun x hx ↦ ?_⟩
  have hinv : (fun τ ↦ (↑(hz τ).unit⁻¹ : Matrix (Fin N) (Fin N) k) * z a τ) = fun _ ↦ 1 :=
    funext fun τ ↦ (hz τ).val_inv_mul
  -- on the fiber, `(z a)⁻¹ * z x = 1`, so `F` is carried back to `w`
  have hw' : Matrix.prodMvPolynomialMulLeft (z x) F = w := by
    rw [← AlgHom.comp_apply, ← Matrix.prodMvPolynomialMulLeft_mul, hx]
    simp only [hinv, Matrix.prodMvPolynomialMulLeft_one, AlgHom.id_apply]
  rw [smul_apply, evalMulLeft_apply, hw', smul_eq_mul, IsUnit.val_inv_mul]

end Unit

section Density

variable [CompactSpace X] [NormedField k] [IsUltrametricDist k] [DecidableEq Φ] [NeZero n]

/-- **Density criterion.** Let `k` be an ultrametric normed field, `X` compact, `L` a subfield of
`k` containing every entry of `z`, and `v` a family linearly independent over `L` that is the first
column of every `y τ`. Suppose `D` is stable under raising the degree of the first column, and on
every fiber of `z` some member of `z.evalMulLeftSubmodule y D` equals `1`. Then every continuous `φ`
that is constant on the fibers of `z` lies in the closure of `z.evalMulLeftSubmodule y D`. -/
theorem mem_topologicalClosure_evalMulLeftSubmodule (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) {D : Set (Φ → Fin n → ℕ)}
    (hD : ∀ d ∈ D, ∀ τ, d + Pi.single τ (Pi.single 0 1) ∈ D) {L : Subfield k}
    (hL : ∀ γ τ i j, z γ τ i j ∈ L) {v : Fin N → k} (hv : LinearIndependent L v)
    (hy : ∀ τ b, y τ b 0 = v b) (φ : C(X, k))
    (hφ : ∀ x a, z x = z a → φ x = φ a)
    (hone : ∀ a, ∃ u ∈ z.evalMulLeftSubmodule y D, ∀ x, z x = z a → u x = 1) :
    φ ∈ (z.evalMulLeftSubmodule y D).topologicalClosure := by
  -- the rows of `z` over `L`, indexed by a place and a row
  let zL : X → Matrix (Φ × Fin N) (Fin N) L := fun γ p b ↦ ⟨z γ p.1 p.2 b, hL γ p.1 p.2 b⟩
  refine mem_topologicalClosure_of_linearIndependent_multipliers _ zL hv
    (fun p ↦ ⟨_, evalMulLeft_X_mem_leftOrder z y p.1 (fun d hd ↦ hD d hd p.1) p.2, fun γ ↦ ?_⟩)
    φ fun a ↦ ?_
  · simp [zL, Matrix.mul_apply, hy]
  · obtain ⟨u, hu, h⟩ := hone a
    refine ⟨φ a • u, Submodule.smul_mem _ _ hu, fun x hx ↦ ?_⟩
    -- equal matrices over `L` have equal entries in `k`
    have hza : z x = z a := funext fun τ ↦ Matrix.ext fun i j ↦
      congrArg Subtype.val (congrFun (congrFun hx (τ, i)) j)
    simp [hφ x a hza, h x hza]

/-- **Density criterion for invertible `z`.** The criterion
`mem_topologicalClosure_evalMulLeftSubmodule` holds when every `z γ τ` is invertible and some `w`
in the dual Weyl module of a degree in `D` does not vanish at `y`: the units on the fibers come
from `exists_evalMulLeft_eq_one`. -/
theorem mem_topologicalClosure_evalMulLeftSubmodule_of_isUnit
    (z : C(X, Φ → Matrix (Fin N) (Fin N) k)) (y : Φ → Matrix (Fin N) (Fin n) k)
    {D : Set (Φ → Fin n → ℕ)} (hD : ∀ d ∈ D, ∀ τ, d + Pi.single τ (Pi.single 0 1) ∈ D)
    {L : Subfield k} (hL : ∀ γ τ i j, z γ τ i j ∈ L) {v : Fin N → k} (hv : LinearIndependent L v)
    (hy : ∀ τ b, y τ b 0 = v b) (φ : C(X, k)) (hφ : ∀ x a, z x = z a → φ x = φ a)
    (hz : ∀ γ τ, IsUnit (z γ τ)) {d : Φ → Fin n → ℕ} (hd : d ∈ D)
    {w : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k} (hw : w ∈ multiDualWeylModule k (fun _ ↦ N) d)
    (hyw : MvPolynomial.eval (fun p ↦ y p.1 p.2.1 p.2.2) w ≠ 0) :
    φ ∈ (z.evalMulLeftSubmodule y D).topologicalClosure :=
  mem_topologicalClosure_evalMulLeftSubmodule z y hD hL hv hy φ hφ
    fun a ↦ exists_evalMulLeft_eq_one z y a (hz a) hd hw (Ne.isUnit hyw)

end Density

end ContinuousMap
