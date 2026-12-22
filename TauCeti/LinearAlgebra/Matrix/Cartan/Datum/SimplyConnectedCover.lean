/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Central
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Constructions
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom

/-!
# The simply connected cover of a Cartan datum times a torus

Let `D` be a Cartan datum on lattices `(X, Y)` with finitely many simple roots and nonsingular
Cartan matrix `A`, for instance a datum of finite type, and let `Z` be the lattice of its central
coweights (`TauCeti.CartanDatum.centralCoweights`). This file constructs the datum of the simply
connected cover times a torus: the product of the simply connected datum of `A`, on
`(Hom(ℤ^ι, ℤ), ℤ^ι)`, with the torus `(Hom(Z, ℤ), Z)`. It comes with a morphism to `D`, given on
coweights by `(c, z) ↦ ∑ᵢ cᵢ hᵢ + z` and on weights by `x ↦ ((⟨x, hᵢ⟩)ᵢ, x|_Z)`.

Both maps are injective, and `det A` times any coweight is in the image, so the morphism is a
central isogeny. On weights it embeds `X` in `P ⊕ Z^∨`, where `P = Hom(ℤ^ι, ℤ)` is the weight
lattice of the simply connected semisimple datum and `Z^∨ = Hom(Z, ℤ)`. The restriction `X → Z^∨` is
surjective, and its kernel consists of the weights with a nonzero multiple in the root lattice
(`TauCeti.CartanDatum.restrictCentral_surjective`,
`TauCeti.CartanDatum.restrictCentral_eq_zero_iff`). So `Z^∨` is the image of `X` under the
projection of `ℚ ⊗ X` along the span of the roots.

## Main definitions

* `TauCeti.CartanDatum.simplyConnectedProdTorus`: the simply connected cover times a torus.
* `TauCeti.CartanDatum.simplyConnectedProdTorusHom`: its morphism to the datum.

## Main results

* `TauCeti.CartanDatum.simplyConnectedProdTorusHom_injective` and
  `TauCeti.CartanDatum.weightMap_simplyConnectedProdTorusHom_injective`: the morphism is injective
  on coweights and on weights.
* `TauCeti.CartanDatum.det_smul_mem_range_simplyConnectedProdTorusHom`: its cokernel on coweights is
  killed by the determinant of the Cartan matrix.
* `TauCeti.CartanDatum.exists_smul_mem_span_root_simplyConnectedProdTorus_iff`: `P` is the
  saturation of the root lattice in `P ⊕ Z^∨`.
* `TauCeti.CartanDatum.mem_range_weightMap_simplyConnectedProdTorusHom_glTwo_iff`: for `GL₂` the
  image of the weights is `{(n, c) : n ≡ c mod 2}`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §2.2.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §19.d and Appendix C.
-/

public section

open Function Module
open scoped Matrix

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

section Fintype

variable [Fintype ι] [DecidableEq ι]

/-- **`det A` times a coweight is the sum of a combination of coroots and a central coweight.** -/
theorem exists_det_smul_eq_sum_smul_coroot_add (y : Y) :
    ∃ c : ι → ℤ, ∃ z ∈ D.centralCoweights, D.cartan.det • y = ∑ i, c i • D.coroot i + z := by
  let c : ι → ℤ := D.cartanᵀ.adjugate *ᵥ fun i ↦ D.pairing (D.root i) y
  refine ⟨c, D.cartan.det • y - ∑ i, c i • D.coroot i,
    D.mem_centralCoweights.mpr fun j ↦ ?_, by abel⟩
  rw [map_sub, pairing_root_sum_smul_coroot, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp

variable (hdet : D.cartan.det ≠ 0)
include hdet

/-- If the Cartan matrix is nonsingular, a combination of the simple coroots on which every root
vanishes is trivial. -/
theorem eq_zero_of_sum_smul_coroot_mem_centralCoweights {c : ι → ℤ}
    (hc : ∑ i, c i • D.coroot i ∈ D.centralCoweights) : c = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (M := D.cartanᵀ) (by rwa [Matrix.det_transpose])
    (funext fun j ↦ by
      rw [← pairing_root_sum_smul_coroot]; exact D.mem_centralCoweights.mp hc j)

/-! ### The simply connected cover times a torus -/

/-- The **simply connected cover of a Cartan datum times a torus**, for a datum with nonsingular
Cartan matrix `A`: the product of the simply connected datum of `A` with the torus whose
cocharacters are the central coweights of `D`. -/
noncomputable def simplyConnectedProdTorus :
    CartanDatum ι (Dual ℤ (ι → ℤ) × Dual ℤ D.centralCoweights) ((ι → ℤ) × D.centralCoweights) :=
  (simplyConnected D.cartan D.symmetrizer D.cartan_apply_self (fun _ _ ↦ D.cartan_nonpos)
    D.symmetrizer_pos D.symmetrizer_mul_cartan hdet).prodTorus .id

@[simp]
lemma simplyConnectedProdTorus_pairing_apply (x : Dual ℤ (ι → ℤ) × Dual ℤ D.centralCoweights)
    (y : (ι → ℤ) × D.centralCoweights) :
    (D.simplyConnectedProdTorus hdet).pairing x y = x.1 y.1 + x.2 y.2 := by
  simp [simplyConnectedProdTorus]

@[simp]
lemma simplyConnectedProdTorus_root (j : ι) : (D.simplyConnectedProdTorus hdet).root j =
    (∑ i, D.cartan i j • LinearMap.proj i, 0) := by
  rw [simplyConnectedProdTorus, prodTorus_root]
  exact Prod.ext (LinearMap.ext fun y ↦ by simp) rfl

@[simp]
lemma simplyConnectedProdTorus_coroot (i : ι) :
    (D.simplyConnectedProdTorus hdet).coroot i = (Pi.single i 1, 0) := by
  simp [simplyConnectedProdTorus]

@[simp]
lemma simplyConnectedProdTorus_symmetrizer :
    (D.simplyConnectedProdTorus hdet).symmetrizer = D.symmetrizer := by
  simp [simplyConnectedProdTorus]

/-- The simply connected cover times a torus has the same Cartan matrix. -/
@[simp]
lemma cartan_simplyConnectedProdTorus : (D.simplyConnectedProdTorus hdet).cartan = D.cartan := by
  simp [simplyConnectedProdTorus]

/-- The central coweights of the simply connected cover times a torus are those of the torus. -/
theorem mem_centralCoweights_simplyConnectedProdTorus {y : (ι → ℤ) × D.centralCoweights} :
    y ∈ (D.simplyConnectedProdTorus hdet).centralCoweights ↔ y.1 = 0 := by
  rw [mem_centralCoweights]
  refine ⟨fun h ↦ ?_, fun h i ↦ by simp [h]⟩
  refine Matrix.eq_zero_of_mulVec_eq_zero (M := D.cartanᵀ) (by rwa [Matrix.det_transpose])
    (funext fun i ↦ ?_)
  simpa [Matrix.mulVec, dotProduct] using h i

/-- The **morphism from the simply connected cover times a torus** to a Cartan datum. On coweights
it is `(c, z) ↦ ∑ᵢ cᵢ hᵢ + z`. -/
noncomputable def simplyConnectedProdTorusHom : Hom (D.simplyConnectedProdTorus hdet) D where
  toLinearMap := (Fintype.linearCombination ℤ D.coroot).coprod D.centralCoweights.subtype
  map_coroot i := by simp [Fintype.linearCombination_apply_single]
  pairing_root_map i y := by
    simp [Fintype.linearCombination_apply, mul_comm, D.mem_centralCoweights.mp y.2.property i]
  symmetrizer_eq := by simp

@[simp]
lemma simplyConnectedProdTorusHom_apply (y : (ι → ℤ) × D.centralCoweights) :
    (D.simplyConnectedProdTorusHom hdet).toLinearMap y = ∑ i, y.1 i • D.coroot i + y.2 := by
  simp [simplyConnectedProdTorusHom, Fintype.linearCombination_apply]

/-- **The coordinates of a weight in the simply connected cover times a torus**: its pairings with
the simple coroots, and its restriction to the central coweights. -/
@[simp]
theorem weightMap_simplyConnectedProdTorusHom_apply (x : X) :
    (D.simplyConnectedProdTorusHom hdet).weightMap x =
      (D.pairing x ∘ₗ Fintype.linearCombination ℤ D.coroot, D.restrictCentral x) := by
  refine (LinearMap.congr_fun ((D.simplyConnectedProdTorusHom hdet).eq_weightMap (g :=
    LinearMap.prod ((Fintype.linearCombination ℤ D.coroot).dualMap ∘ₗ D.pairing)
      D.restrictCentral) fun x y ↦ ?_) x).symm
  simp [Fintype.linearCombination_apply]

/-- The morphism from the simply connected cover times a torus is injective on coweights. -/
theorem simplyConnectedProdTorusHom_injective :
    Injective (D.simplyConnectedProdTorusHom hdet).toLinearMap := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  rw [simplyConnectedProdTorusHom_apply, add_eq_zero_iff_eq_neg] at hy
  have h1 : y.1 = 0 := D.eq_zero_of_sum_smul_coroot_mem_centralCoweights hdet
    (hy ▸ neg_mem y.2.property)
  refine Prod.ext h1 (Subtype.ext ?_)
  simpa [h1] using hy

omit hdet in
/-- **The cokernel of the morphism on coweights is killed by `det A`.** -/
theorem det_smul_mem_range_simplyConnectedProdTorusHom (hdet : D.cartan.det ≠ 0) (y : Y) :
    D.cartan.det • y ∈ LinearMap.range (D.simplyConnectedProdTorusHom hdet).toLinearMap := by
  obtain ⟨c, z, hz, h⟩ := D.exists_det_smul_eq_sum_smul_coroot_add y
  exact ⟨(c, ⟨z, hz⟩), by simp [h]⟩

/-- **The weights embed in the weights of the simply connected cover times a torus**:
`X ⊆ P ⊕ Z^∨`. -/
theorem weightMap_simplyConnectedProdTorusHom_injective :
    Injective (D.simplyConnectedProdTorusHom hdet).weightMap := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  refine (LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext fun y ↦ ?_)
  obtain ⟨w, hw⟩ := D.det_smul_mem_range_simplyConnectedProdTorusHom hdet y
  have h := (D.simplyConnectedProdTorusHom hdet).pairing_weightMap x w
  rw [hx, hw] at h
  simpa [hdet] using h

/-- **`P` is the saturation of the root lattice in `P ⊕ Z^∨`**: a weight of the simply connected
cover times a torus has a nonzero multiple in the root lattice exactly when its component in `Z^∨`
vanishes. -/
theorem exists_smul_mem_span_root_simplyConnectedProdTorus_iff
    {x : Dual ℤ (ι → ℤ) × Dual ℤ D.centralCoweights} :
    (∃ m : ℤ, m ≠ 0 ∧ m • x ∈ Submodule.span ℤ (Set.range (D.simplyConnectedProdTorus hdet).root)) ↔
      x.2 = 0 := by
  rw [← (D.simplyConnectedProdTorus hdet).restrictCentral_eq_zero_iff]
  constructor
  · intro h
    ext z
    simpa using LinearMap.congr_fun h ⟨(0, z),
      (D.mem_centralCoweights_simplyConnectedProdTorus hdet).mpr rfl⟩
  · intro h
    ext y
    simp [h, (D.mem_centralCoweights_simplyConnectedProdTorus hdet).mp y.property]

end Fintype

/-! ### The case of `GL₂` -/

section GLTwo

/-- The central coweights of `GL₂` are the multiples of `e₁ + e₂`. -/
lemma mem_centralCoweights_glTwo {y : Fin 2 → ℤ} : y ∈ glTwo.centralCoweights ↔ y 0 = y 1 := by
  simp [sub_eq_zero]

/-- **The weights of `GL₂` in its simply connected cover times a torus**, `SL₂ × 𝔾ₘ`: in the
coordinates `n`, the value at the coroot, and `c`, the value at the central coweight `e₁ + e₂`, they
are the pairs with `n ≡ c mod 2`. The weight `(a, b)` of `GL₂` has `n = a - b` and `c = a + b`. -/
theorem mem_range_weightMap_simplyConnectedProdTorusHom_glTwo_iff
    {x : Dual ℤ (Unit → ℤ) × Dual ℤ glTwo.centralCoweights} :
    x ∈ LinearMap.range (glTwo.simplyConnectedProdTorusHom (by simp)).weightMap ↔
      x.1 1 ≡ x.2 ⟨1, mem_centralCoweights_glTwo.mpr rfl⟩ [ZMOD 2] := by
  have h1 : (1 : Fin 2 → ℤ) = Pi.single 0 1 + Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  constructor
  · rintro ⟨w, rfl⟩
    rw [weightMap_simplyConnectedProdTorusHom_apply]
    refine (Int.modEq_iff_dvd.mpr ⟨w (Pi.single 1 1), ?_⟩)
    simp only [restrictCentral_apply, glTwo_pairing_apply, LinearMap.comp_apply,
      Fintype.linearCombination_apply, Finset.univ_unique, Finset.sum_singleton, glTwo_coroot,
      Pi.one_apply, one_smul, h1, map_add, map_sub]
    ring
  · intro h
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
    -- the weight `(n + k, k)`, where `c = n + 2k`
    refine ⟨(x.1 1 + k) • LinearMap.proj 0 + k • LinearMap.proj 1, ?_⟩
    rw [weightMap_simplyConnectedProdTorusHom_apply]
    refine Prod.ext (LinearMap.ext fun c ↦ ?_) (LinearMap.ext fun z ↦ ?_)
    · have hc : c = c () • (1 : Unit → ℤ) := by ext; simp
      rw [hc, map_smul, map_smul]
      simp [Fintype.linearCombination_apply]
    · have hz : z = (z : Fin 2 → ℤ) 0 •
          (⟨1, mem_centralCoweights_glTwo.mpr rfl⟩ : glTwo.centralCoweights) := by
        have := mem_centralCoweights_glTwo.mp z.property
        ext i; fin_cases i <;> simp [this]
      rw [hz, map_smul, map_smul]
      congr 1
      simp only [restrictCentral_apply, glTwo_pairing_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, Pi.one_apply, smul_eq_mul]
      linarith

/-- The weight `(1, 0)` of `SL₂ × 𝔾ₘ` is not a weight of `GL₂`, although the two data have the same
simply connected cover times a torus. -/
example : (LinearMap.proj (), 0) ∉
    LinearMap.range (glTwo.simplyConnectedProdTorusHom (by simp)).weightMap := by
  rw [mem_range_weightMap_simplyConnectedProdTorusHom_glTwo_iff]
  simp [Int.modEq_iff_dvd]

end GLTwo

end TauCeti.CartanDatum
