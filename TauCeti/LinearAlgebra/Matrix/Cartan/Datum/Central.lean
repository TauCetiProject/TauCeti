/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Prod
import TauCeti.LinearAlgebra.BilinearMap.Saturation
import TauCeti.LinearAlgebra.Dual.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# The central coweights of a Cartan datum

Let `D` be a Cartan datum on lattices `(X, Y)`. The **central coweights** of `D` are the `y ∈ Y`
with `⟨αᵢ, y⟩ = 0` for every `i`. They form a subgroup `Z` of `Y`. If the Cartan matrix is of finite
type and `X` and `Y` are free of finite rank, then `D` comes from a reductive group, and `Z` is the
cocharacter lattice of the connected centre of that group.

Suppose that there are finitely many simple roots. Then `Z` is a direct summand of `Y`, because the
values of the roots embed `Y / Z` in `ℤ^ι`; no finiteness of `X` or `Y` is needed. So the
restriction `X → Z^∨ = Hom(Z, ℤ)` is surjective, and its kernel consists of the weights with a
nonzero multiple in the root lattice. The Cartan matrix `A` may be singular. For every coweight `y`,
`det A • y` is the sum of a combination of the simple coroots and a central coweight; if
`det A ≠ 0`, then no nonzero combination of the simple coroots is central.

## Main definitions

* `TauCeti.CartanDatum.centralCoweights`: the coweights on which every root vanishes.
* `TauCeti.CartanDatum.restrictCentral`: the restriction of weights to the central coweights.
* `TauCeti.CartanDatum.corootCramerMap`: the integral Cramer map from coweights to coroots.

## Main results

* `TauCeti.CartanDatum.restrictCentral_surjective` and
  `TauCeti.CartanDatum.restrictCentral_eq_zero_iff`: the image and the kernel of `X → Z^∨`.
* `TauCeti.CartanDatum.exists_det_smul_eq_sum_smul_coroot_add` and
  `TauCeti.CartanDatum.eq_zero_of_sum_smul_coroot_mem_centralCoweights`: the coroot lattice and the
  central coweights span a subgroup of `Y` whose quotient is killed by `det A`, and they are
  independent if `det A ≠ 0`.
* `TauCeti.CartanDatum.mem_centralCoweights_prodTorus` and
  `TauCeti.CartanDatum.mem_centralCoweights_glTwo`: the central coweights of the product with a
  torus and of `GL₂`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §19.d and Appendix C.
-/

public section

open Function Module
open scoped Matrix

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The **central coweights** of a Cartan datum: the coweights on which every simple root
vanishes. -/
def centralCoweights : Submodule ℤ Y := ⨅ i, LinearMap.ker (D.pairing (D.root i))

@[simp]
lemma mem_centralCoweights {y : Y} :
    y ∈ D.centralCoweights ↔ ∀ i, D.pairing (D.root i) y = 0 := by
  simp [centralCoweights]

/-- **The central coweights of the product with a torus** are the pairs whose first component is
central. This is not a simp lemma, since `mem_centralCoweights` already rewrites its left side. -/
theorem mem_centralCoweights_prodTorus {T T' : Type*} [AddCommGroup T] [AddCommGroup T']
    (p : T →ₗ[ℤ] T' →ₗ[ℤ] ℤ) [p.IsPerfPair] {y : Y × T'} :
    y ∈ (D.prodTorus p).centralCoweights ↔ y.1 ∈ D.centralCoweights := by
  simp

/-- The central coweights of `GL₂` are the multiples of `e₁ + e₂`. -/
lemma mem_centralCoweights_glTwo {y : Fin 2 → ℤ} : y ∈ glTwo.centralCoweights ↔ y 0 = y 1 := by
  simp [sub_eq_zero]

/-- The restriction of a weight to the central coweights. -/
def restrictCentral : X →ₗ[ℤ] Dual ℤ D.centralCoweights :=
  D.centralCoweights.dualRestrict ∘ₗ D.pairing

@[simp]
lemma restrictCentral_apply (x : X) (z : D.centralCoweights) :
    D.restrictCentral x z = D.pairing x z := (rfl)

/-- The simple roots vanish on the central coweights. -/
@[simp]
lemma restrictCentral_root (i : ι) : D.restrictCentral (D.root i) = 0 := by
  ext z
  simpa using D.mem_centralCoweights.mp z.property i

section Finite

variable [Finite ι]

/-- **The central coweights are a direct summand of the coweights**: the quotient embeds in `ℤ^ι` by
the values of the simple roots, so it is free. -/
theorem exists_comp_subtype_centralCoweights_eq_id :
    ∃ s : Y →ₗ[ℤ] D.centralCoweights, s ∘ₗ D.centralCoweights.subtype = .id := by
  let f : Y →ₗ[ℤ] ι → ℤ := LinearMap.pi fun i ↦ D.pairing (D.root i)
  have hf : D.centralCoweights = LinearMap.ker f := (LinearMap.ker_pi _).symm
  rw [hf]
  exact f.exists_leftInverse_subtype_ker_of_projective_range

/-- **The lattice of central coweights is reflexive**, as a direct summand of `Y`. -/
instance isReflexive_centralCoweights : IsReflexive ℤ D.centralCoweights :=
  have : IsReflexive ℤ Y := .of_isPerfPair D.pairing.flip
  have ⟨_, hs⟩ := D.exists_comp_subtype_centralCoweights_eq_id
  .of_split _ _ hs

/-- **Every functional on the central coweights is the restriction of a weight.** -/
theorem restrictCentral_surjective : Surjective D.restrictCentral := by
  obtain ⟨s, hs⟩ := D.exists_comp_subtype_centralCoweights_eq_id
  have hc : IsComplemented D.centralCoweights :=
    ⟨_, LinearMap.isCompl_of_proj (LinearMap.congr_fun hs)⟩
  exact (Submodule.dualRestrict_surjective_of_isComplemented hc).comp
    (LinearMap.IsPerfPair.bijective_left D.pairing).surjective

/-- **The kernel of `X → Z^∨`**: a weight vanishes on the central coweights exactly when a nonzero
multiple of it is in the root lattice. The Cartan matrix may be singular. -/
theorem restrictCentral_eq_zero_iff {x : X} :
    D.restrictCentral x = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ (Set.range D.root) := by
  constructor
  · intro hx
    exact D.pairing.exists_smul_mem_span_range_of_forall_eq_zero
      (LinearMap.IsPerfPair.bijective_left D.pairing).injective fun y hy ↦
        LinearMap.congr_fun hx ⟨y, D.mem_centralCoweights.mpr hy⟩
  · rintro ⟨m, hm, hmx⟩
    have hle : Submodule.span ℤ (Set.range D.root) ≤ LinearMap.ker D.restrictCentral :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp)
    ext z
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp (hle hmx)) z
    rw [map_smul, LinearMap.smul_apply, LinearMap.zero_apply] at h
    exact (smul_eq_zero.mp h).resolve_left hm

end Finite

section Fintype

variable [Fintype ι] [DecidableEq ι]

/-- The integral map obtained by applying Cramer's map for the transposed Cartan matrix to the
simple root values and using the resulting coefficients on the coroots. When the Cartan matrix
is nonsingular over ℚ, this is the determinant times the rational projection onto the coroot
span along the central coweights. -/
noncomputable def corootCramerMap : Y →ₗ[ℤ] Y :=
  Fintype.linearCombination ℤ D.coroot ∘ₗ Matrix.cramer D.cartanᵀ ∘ₗ
    LinearMap.pi fun i => D.pairing (D.root i)

/-- The coroot coefficients of the Cramer map are given by Cramer's map on the simple root
values, using the transposed Cartan matrix. -/
theorem corootCramerMap_apply (y : Y) :
    D.corootCramerMap y =
      ∑ i, (D.cartanᵀ.cramer (fun j => D.pairing (D.root j) y) i) • D.coroot i := by
  simp only [corootCramerMap, LinearMap.comp_apply, Fintype.linearCombination_apply]
  rfl

/-- The Cramer map vanishes on central coweights. -/
theorem corootCramerMap_eq_zero_of_mem_centralCoweights {y : Y} (hy : y ∈ D.centralCoweights) :
    D.corootCramerMap y = 0 := by
  have h : (LinearMap.pi fun j => D.pairing (D.root j)) y = 0 :=
    funext fun j => D.mem_centralCoweights.mp hy j
  simp only [corootCramerMap, LinearMap.comp_apply, h, map_zero]

/-- Pairing the Cramer map of a coweight with a simple root scales the original root value by
the Cartan determinant. -/
@[simp]
theorem pairing_root_corootCramerMap (j : ι) (y : Y) :
    D.pairing (D.root j) (corootCramerMap D y) = D.cartan.det * D.pairing (D.root j) y := by
  rw [D.corootCramerMap_apply, D.pairing_root_sum_smul_coroot, Matrix.mulVec_cramer,
    Matrix.det_transpose]
  simp

/-- The Cramer map acts by the Cartan determinant on each simple coroot. -/
@[simp]
theorem corootCramerMap_coroot (i : ι) :
    D.corootCramerMap (D.coroot i) = D.cartan.det • D.coroot i := by
  have h : (LinearMap.pi fun j => D.pairing (D.root j)) (D.coroot i) = D.cartan i :=
    funext fun j => by simp
  simp only [corootCramerMap, LinearMap.comp_apply, h, Matrix.cramer_transpose_row_self,
    Fintype.linearCombination_apply_single]

/-- The Cramer map acts by the Cartan determinant on each symmetrized simple coroot. -/
@[simp]
theorem corootCramerMap_simpleTorus (i : ι) :
    D.corootCramerMap (D.simpleTorus i) = D.cartan.det • D.simpleTorus i := by
  rw [simpleTorus_def, map_nsmul, corootCramerMap_coroot, smul_comm]

/-- **`det A` times a coweight is the sum of a combination of coroots and a central coweight.** -/
theorem exists_det_smul_eq_sum_smul_coroot_add (y : Y) :
    ∃ c : ι → ℤ, ∃ z ∈ D.centralCoweights, D.cartan.det • y = ∑ i, c i • D.coroot i + z := by
  obtain ⟨c, hc⟩ : ∃ c, D.cartanᵀ *ᵥ c = D.cartan.det • fun i ↦ D.pairing (D.root i) y :=
    ⟨_, by rw [Matrix.mulVec_cramer, Matrix.det_transpose]⟩
  refine ⟨c, D.cartan.det • y - ∑ i, c i • D.coroot i,
    D.mem_centralCoweights.mpr fun j ↦ ?_, by abel⟩
  rw [map_sub, pairing_root_sum_smul_coroot, hc]
  simp

/-- If the Cartan matrix is nonsingular, a combination of the simple coroots on which every root
vanishes is trivial. -/
theorem eq_zero_of_sum_smul_coroot_mem_centralCoweights (hdet : D.cartan.det ≠ 0) {c : ι → ℤ}
    (hc : ∑ i, c i • D.coroot i ∈ D.centralCoweights) : c = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (M := D.cartanᵀ) (by rwa [Matrix.det_transpose])
    (funext fun j ↦ by
      rw [← pairing_root_sum_smul_coroot]; exact D.mem_centralCoweights.mp hc j)

end Fintype

end TauCeti.CartanDatum
