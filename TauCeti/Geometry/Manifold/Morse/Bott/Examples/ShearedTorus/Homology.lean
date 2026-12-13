/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.ShearedTorus.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.Examples.Torus

/-!
# The homology of the sheared torus

The cellular Bott model of `cos θ` on the sheared torus,
`TauCeti.BottChainData.shearedTorusPolygonComplex R n k`, carries the cellular chains of the circle
with `n` vertices on both critical circles, `C₀` of rank `0` and `C₁` of rank `1`, and the
trajectory correspondence `F = (R_A)_* - id` from `C₁` to `C₀`, for the rotation `R_A` by `k` of
the `n` steps. Its differential is `D (x, y) = (∂ x + F y, -∂ y)`, where `F` is nonzero on chains
unless `k ≡ 0 (mod n)`. This file computes its homology for `n > 0`. It is that of the torus:
`H₀ = R`, `H₁ = R²`, `H₂ = R`, and zero in the other degrees.

**The symmetric model.** For the symmetric metric the correspondence vanishes, and the model
`TauCeti.BottChainData.symmetricTorusPolygonComplex R n` is the cellular complex of the circle on
`C₀` together with the same complex, shifted by one and with boundary `-∂`, on `C₁`. By the
cellular cycles and boundaries of the circle (`TauCeti.circlePolygonBoundary_eq_zero_iff`,
`TauCeti.mem_range_circlePolygonBoundary_iff`):

* `H₀ = R`, the class of a vertex chain of `C₀` being the sum of its coefficients;
* `H₁ = R²`, a cycle being a constant edge chain `x` of `C₀` together with any vertex chain `y` of
  `C₁`, with class the common coefficient of `x` and the sum of the coefficients of `y`;
* `H₂ = R`, a cycle being a constant edge chain of `C₁`, with class its common coefficient.

**The sheared model.** The shear `Φ (x, y) = (x + P y, y)` by the rotation prism `P` is an
isomorphism from the sheared model to the symmetric one
(`TauCeti.BottChainData.shearedTorusPolygonComplexIso`), so the homology of the sheared model is
computed by transporting the classes along `Φ`. A cycle `(x, y)` of total degree `1` goes to the
cycle `(x + P y, y)`, whose edge chain `x + P y` on `C₀` is constant: its class corresponds to the
coefficient `x₀ + y₀ + y₋₁ + ⋯ + y₋₍ₖ₋₁₎` of the edge `e₀` in `x + P y` and to the sum of the
coefficients of `y`
(`TauCeti.BottChainData.shearedTorusPolygonHomologyOneEquiv_moduleCatKerHomologyClass`). In
particular a vertex chain `y` of `C₁` lifts to the cycle `(-P y, y)` of the sheared model, of class
`(0, ∑ᵢ yᵢ)`: although `F ≠ 0` on chains, it induces zero on homology, because it is the boundary
`∂ P + P ∂` of the prism. In degrees `0` and `2` the shear changes nothing.

**The torus.** Through these computations the homology of the sheared model is isomorphic, degree
by degree, to that of the one-cell model of the symmetric torus
(`TauCeti.BottChainData.shearedTorusPolygonHomologyEquiv`), and so to the integral singular
homology of a torus `E ⧸ L` with an ordered basis `(b₀, b₁)` of the lattice
(`TauCeti.BottChainData.shearedTorusPolygonSingularHomologyEquiv`). A class of degree `1` goes to
the sum of the coefficients of `y` times the loop class of `b₀` plus the coefficient of `e₀` in
`x + P y` times that of `b₁`, and a class of degree `2` to its coefficient times the fundamental
class `b₀ ∧ b₁`. These isomorphisms are defined through the computations of both sides; they are
not induced by chain maps.

## Main definitions

* `TauCeti.BottChainData.symmetricTorusPolygonHomologyZeroEquiv`,
  `TauCeti.BottChainData.symmetricTorusPolygonHomologyOneEquiv`,
  `TauCeti.BottChainData.symmetricTorusPolygonHomologyTwoEquiv`: the homology of the symmetric
  model, `H₀ = R`, `H₁ = R²` and `H₂ = R`.
* `TauCeti.BottChainData.shearedTorusPolygonHomologyZeroEquiv`,
  `TauCeti.BottChainData.shearedTorusPolygonHomologyOneEquiv`,
  `TauCeti.BottChainData.shearedTorusPolygonHomologyTwoEquiv`: the homology of the sheared model.
* `TauCeti.BottChainData.shearedTorusPolygonHomologyEquiv`: its comparison with the one-cell model.
* `TauCeti.BottChainData.shearedTorusPolygonSingularHomologyEquiv`: its comparison with the
  singular homology of the torus.

## Main results

* `TauCeti.BottChainData.shearedTorusPolygonHomologyOneEquiv_moduleCatKerHomologyClass`: the class
  of a cycle `(x, y)` of degree `1` of the sheared model, read through `x + P y`.
* `TauCeti.BottChainData.isZero_homology_shearedTorusPolygonComplex`: the homology of the sheared
  model vanishes outside degrees `0`, `1` and `2`.
* `coe_orbitRelQuotientFirstHomologyEquiv_shearedTorusPolygonSingularHomologyEquiv_one`, in the
  namespace `TauCeti.BottChainData`, and
  `TauCeti.BottChainData.shearedTorusPolygonSingularHomologyEquiv_two`: the images in the homology
  of the torus in degrees `1` and `2`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex) and §6.2.5 (its invariance).
* A. Hatcher, *Algebraic Topology*, Theorem 2.10 (the prism operator of a homotopy) and Section 2.2
  (cellular homology).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace TauCeti

namespace BottChainData

/-! ### The chains of the symmetric model -/

section Chains

variable (R : Type*) [Ring R] (n : ℕ)

/-- The chains of total degree `j` of the cellular Bott model of the symmetric torus, a submodule
of `Fin 2 → (ZMod n → R) × (ZMod n → R)`. -/
abbrev symmetricTorusPolygonChains (j : ℤ) : Submodule R (Fin 2 → (ZMod n → R) × (ZMod n → R)) :=
  (shearedTorus (circlePolygonBoundary R n) (circlePolygonBoundary_comp_circlePolygonBoundary R n) 0
    (by simp)).totalDegree (fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1) j

variable {R n}

/-- A chain of the symmetric model has total degree `j` exactly when its vertex coefficients on
`C₀` vanish unless `j = 0` and its edge coefficients on `C₀` unless `j = 1`, and, shifted by the
rank `1`, its vertex coefficients on `C₁` vanish unless `j = 1` and its edge coefficients on `C₁`
unless `j = 2`. -/
theorem mem_symmetricTorusPolygonChains_iff {j : ℤ} {x : Fin 2 → (ZMod n → R) × (ZMod n → R)} :
    x ∈ symmetricTorusPolygonChains R n j ↔
      (j ≠ 0 → (x 0).1 = 0) ∧ (j ≠ 1 → (x 0).2 = 0) ∧ (j ≠ 1 → (x 1).1 = 0) ∧
        (j ≠ 2 → (x 1).2 = 0) := by
  rw [mem_totalDegree_shearedTorus_iff, mem_sphereCellGrading_iff, mem_sphereCellGrading_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨h₁, h₂, fun h ↦ h₃ (by omega), fun h ↦ h₄ (by omega)⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨h₁, h₂⟩, fun h ↦ h₃ (by omega), fun h ↦ h₄ (by omega)⟩

/-- A chain of the symmetric model of total degree `j` is determined by its four cellular
coefficients, of which only those in chain degree `j` can be nonzero. -/
private theorem eq_of_mem_symmetricTorusPolygonChains {j : ℤ}
    {x : Fin 2 → (ZMod n → R) × (ZMod n → R)} (hx : x ∈ symmetricTorusPolygonChains R n j) :
    x = ![(if j = 0 then (x 0).1 else 0, if j = 1 then (x 0).2 else 0),
      (if j = 1 then (x 1).1 else 0, if j = 2 then (x 1).2 else 0)] := by
  obtain ⟨ha, hb, hc, hd⟩ := mem_symmetricTorusPolygonChains_iff.1 hx
  funext C
  fin_cases C <;> refine Prod.ext ?_ ?_ <;> split_ifs <;> simp_all

/-- **The symmetric model vanishes in total degrees other than `0`, `1` and `2`.** -/
theorem isZero_X_symmetricTorusPolygonComplex {j : ℤ} (h0 : j ≠ 0) (h1 : j ≠ 1) (h2 : j ≠ 2) :
    IsZero ((symmetricTorusPolygonComplex R n).X j) :=
  have : Subsingleton (symmetricTorusPolygonChains R n j) :=
    ⟨fun x y ↦ Subtype.ext <| by
      rw [eq_of_mem_symmetricTorusPolygonChains x.property,
        eq_of_mem_symmetricTorusPolygonChains y.property]
      simp [h0, h1, h2]⟩
  ModuleCat.isZero_of_subsingleton (ModuleCat.of R _)

/-- The differential of the symmetric model is its Bott differential. -/
theorem symmetricTorusPolygonComplex_d_apply {i j : ℤ} (hij : i = j + 1)
    (x : (symmetricTorusPolygonComplex R n).X i) :
    (((symmetricTorusPolygonComplex R n).d i j).hom x : symmetricTorusPolygonChains R n j).val =
      (shearedTorus (circlePolygonBoundary R n)
        (circlePolygonBoundary_comp_circlePolygonBoundary R n) 0 (by simp)).differential
        (x : symmetricTorusPolygonChains R n i).val := by
  subst hij
  exact shearedTorusComplex_d_apply ..

/-! The term of degree `j` of `symmetricTorusPolygonComplex R n` is the module of chains
`symmetricTorusPolygonChains R n j` by definition (`TauCeti.BottChainData.shearedTorusComplex_X`),
so below its elements are viewed as total-degree chains by type ascription. -/

/-- **The chains of total degree `0` of the symmetric model** are the vertex chains of the minimum
circle `C₀`. -/
noncomputable def symmetricTorusPolygonDegreeZeroEquiv :
    (symmetricTorusPolygonComplex R n).X 0 ≃ₗ[R] (ZMod n → R) where
  toFun x := ((x : symmetricTorusPolygonChains R n 0).val 0).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := (⟨![(v, 0), 0], mem_symmetricTorusPolygonChains_iff.2 (by simp)⟩ :
    symmetricTorusPolygonChains R n 0)
  left_inv x := Subtype.ext <| by
    conv_rhs => rw [eq_of_mem_symmetricTorusPolygonChains
      (x : symmetricTorusPolygonChains R n 0).property]
    simp [← Prod.mk_zero_zero]
  right_inv _ := rfl

@[simp]
theorem symmetricTorusPolygonDegreeZeroEquiv_apply (x : (symmetricTorusPolygonComplex R n).X 0) :
    symmetricTorusPolygonDegreeZeroEquiv x = ((x : symmetricTorusPolygonChains R n 0).val 0).1 :=
  (rfl)

@[simp]
theorem coe_symmetricTorusPolygonDegreeZeroEquiv_symm_apply (v : ZMod n → R) :
    (symmetricTorusPolygonDegreeZeroEquiv.symm v : symmetricTorusPolygonChains R n 0).val =
      ![(v, 0), 0] :=
  (rfl)

/-- **The chains of total degree `1` of the symmetric model** are the pairs of an edge chain of
the minimum circle `C₀` and a vertex chain of the maximum circle `C₁`, in this order. -/
noncomputable def symmetricTorusPolygonDegreeOneEquiv :
    (symmetricTorusPolygonComplex R n).X 1 ≃ₗ[R] (ZMod n → R) × (ZMod n → R) where
  toFun x :=
    letI y := (x : symmetricTorusPolygonChains R n 1).val
    ((y 0).2, (y 1).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (⟨![(0, p.1), (p.2, 0)], mem_symmetricTorusPolygonChains_iff.2 (by simp)⟩ :
    symmetricTorusPolygonChains R n 1)
  left_inv x := Subtype.ext <| by
    conv_rhs => rw [eq_of_mem_symmetricTorusPolygonChains
      (x : symmetricTorusPolygonChains R n 1).property]
    simp
  right_inv _ := rfl

@[simp]
theorem symmetricTorusPolygonDegreeOneEquiv_apply (x : (symmetricTorusPolygonComplex R n).X 1) :
    symmetricTorusPolygonDegreeOneEquiv x =
      (((x : symmetricTorusPolygonChains R n 1).val 0).2,
        ((x : symmetricTorusPolygonChains R n 1).val 1).1) :=
  (rfl)

@[simp]
theorem coe_symmetricTorusPolygonDegreeOneEquiv_symm_apply (p : (ZMod n → R) × (ZMod n → R)) :
    (symmetricTorusPolygonDegreeOneEquiv.symm p : symmetricTorusPolygonChains R n 1).val =
      ![(0, p.1), (p.2, 0)] :=
  (rfl)

/-- **The chains of total degree `2` of the symmetric model** are the edge chains of the maximum
circle `C₁`. -/
noncomputable def symmetricTorusPolygonDegreeTwoEquiv :
    (symmetricTorusPolygonComplex R n).X 2 ≃ₗ[R] (ZMod n → R) where
  toFun x := ((x : symmetricTorusPolygonChains R n 2).val 1).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun e := (⟨![0, (0, e)], mem_symmetricTorusPolygonChains_iff.2 (by simp)⟩ :
    symmetricTorusPolygonChains R n 2)
  left_inv x := Subtype.ext <| by
    conv_rhs => rw [eq_of_mem_symmetricTorusPolygonChains
      (x : symmetricTorusPolygonChains R n 2).property]
    simp [← Prod.mk_zero_zero]
  right_inv _ := rfl

@[simp]
theorem symmetricTorusPolygonDegreeTwoEquiv_apply (x : (symmetricTorusPolygonComplex R n).X 2) :
    symmetricTorusPolygonDegreeTwoEquiv x = ((x : symmetricTorusPolygonChains R n 2).val 1).2 :=
  (rfl)

@[simp]
theorem coe_symmetricTorusPolygonDegreeTwoEquiv_symm_apply (e : ZMod n → R) :
    (symmetricTorusPolygonDegreeTwoEquiv.symm e : symmetricTorusPolygonChains R n 2).val =
      ![0, (0, e)] :=
  (rfl)

/-- **The differential `d₁` of the symmetric model** is the cellular boundary of the edge chain of
`C₀`: the vertex `v_i` of `C₀` receives `e_{i - 1} - e_i`. -/
theorem symmetricTorusPolygonDegreeZeroEquiv_d_one_zero
    (x : (symmetricTorusPolygonComplex R n).X 1) :
    symmetricTorusPolygonDegreeZeroEquiv (((symmetricTorusPolygonComplex R n).d 1 0).hom x) =
      fun i ↦ (symmetricTorusPolygonDegreeOneEquiv x).1 (i - 1) -
        (symmetricTorusPolygonDegreeOneEquiv x).1 i := by
  rw [symmetricTorusPolygonDegreeZeroEquiv_apply,
    symmetricTorusPolygonComplex_d_apply (by norm_num)]
  simp

/-- **The differential `d₂` of the symmetric model** is the shifted cellular boundary `-∂` of the
edge chain of `C₁`, with no component on `C₀`: the vertex `v_i` of `C₁` receives
`-(e_{i - 1} - e_i) = e_i - e_{i - 1}`. -/
theorem symmetricTorusPolygonDegreeOneEquiv_d_two_one
    (x : (symmetricTorusPolygonComplex R n).X 2) :
    symmetricTorusPolygonDegreeOneEquiv (((symmetricTorusPolygonComplex R n).d 2 1).hom x) =
      (0, fun i ↦ symmetricTorusPolygonDegreeTwoEquiv x i -
        symmetricTorusPolygonDegreeTwoEquiv x (i - 1)) := by
  rw [symmetricTorusPolygonDegreeOneEquiv_apply,
    symmetricTorusPolygonComplex_d_apply (by norm_num)]
  ext i <;> simp

end Chains

/-! ### The homology of the symmetric model -/

section SymmetricHomology

variable {R : Type*} [Ring R] {n : ℕ}

/-- The differential of the symmetric model out of total degree `0` vanishes: nothing has degree
`-1`. -/
private theorem symmetricTorusPolygonComplex_d_zero_neg_one :
    (symmetricTorusPolygonComplex R n).d 0 (-1) = 0 :=
  (isZero_X_symmetricTorusPolygonComplex (by norm_num) (by norm_num) (by norm_num)).eq_of_tgt _ _

/-- The differential of the symmetric model into total degree `2` vanishes: nothing has degree
`3`. -/
private theorem symmetricTorusPolygonComplex_d_three_two :
    (symmetricTorusPolygonComplex R n).d 3 2 = 0 :=
  (isZero_X_symmetricTorusPolygonComplex (by norm_num) (by norm_num) (by norm_num)).eq_of_src _ _

/-- **The cycles of total degree `1` of the symmetric model** are the chains whose edge chain on
`C₀` is constant; the vertex chain on `C₁` is arbitrary. -/
theorem mem_ker_symmetricTorusPolygonComplex_d_one_zero_iff
    (x : (symmetricTorusPolygonComplex R n).X 1) :
    x ∈ LinearMap.ker ((symmetricTorusPolygonComplex R n).d 1 0).hom ↔
      ∀ i, (symmetricTorusPolygonDegreeOneEquiv x).1 i =
        (symmetricTorusPolygonDegreeOneEquiv x).1 0 := by
  rw [LinearMap.mem_ker, ← symmetricTorusPolygonDegreeZeroEquiv.map_eq_zero_iff,
    symmetricTorusPolygonDegreeZeroEquiv_d_one_zero,
    ← circlePolygonBoundary_eq_zero_iff (x := (0, (symmetricTorusPolygonDegreeOneEquiv x).1))]
  simp

/-- **The cycles of total degree `2` of the symmetric model** are the constant edge chains of
`C₁`. -/
theorem mem_ker_symmetricTorusPolygonComplex_d_two_one_iff
    (x : (symmetricTorusPolygonComplex R n).X 2) :
    x ∈ LinearMap.ker ((symmetricTorusPolygonComplex R n).d 2 1).hom ↔
      ∀ i, symmetricTorusPolygonDegreeTwoEquiv x i = symmetricTorusPolygonDegreeTwoEquiv x 0 := by
  rw [LinearMap.mem_ker, ← symmetricTorusPolygonDegreeOneEquiv.map_eq_zero_iff,
    symmetricTorusPolygonDegreeOneEquiv_d_two_one,
    ← circlePolygonBoundary_eq_zero_iff (x := (0, symmetricTorusPolygonDegreeTwoEquiv x))]
  simp only [circlePolygonBoundary_apply, Prod.mk_eq_zero, true_and, and_true, funext_iff,
    Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

variable (R n) in
/-- **`H₀ = R` for the symmetric model**, for `n > 0`: the class of a chain of total degree `0`
corresponds to the sum of its vertex coefficients on `C₀`
(`TauCeti.BottChainData.symmetricTorusPolygonHomologyZeroEquiv_moduleCatKerHomologyClass`). The
boundaries are the vertex chains whose coefficients sum to zero. -/
noncomputable def symmetricTorusPolygonHomologyZeroEquiv [NeZero n] :
    (symmetricTorusPolygonComplex R n).homology 0 ≃ₗ[R] R :=
  (symmetricTorusPolygonComplex R n).homologyLinearEquivOfSurjective (m := -1) (by simp)
    (p := 1) (by simp)
    ((∑ i, LinearMap.proj i) ∘ₗ symmetricTorusPolygonDegreeZeroEquiv.toLinearMap ∘ₗ
      (LinearMap.ker ((symmetricTorusPolygonComplex R n).d 0 (-1)).hom).subtype)
    -- The ascription keeps `Function.Surjective` in the type of the abstracted proof, as in
    -- `TauCeti.BottChainData.circleMappingTorusHomologyZeroEquiv`, so that `simp` can apply the
    -- evaluation lemma below. The same holds for `H₁` and `H₂`.
    (show Function.Surjective _ from fun r ↦
      ⟨⟨symmetricTorusPolygonDegreeZeroEquiv.symm (Pi.single 0 r),
        by simp [symmetricTorusPolygonComplex_d_zero_neg_one]⟩, by simp⟩)
    (fun z ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_proj, Function.eval]
      constructor
      · intro h
        obtain ⟨y, hy⟩ := (mem_range_circlePolygonBoundary_iff
          (x := (symmetricTorusPolygonDegreeZeroEquiv (z : (symmetricTorusPolygonComplex R n).X 0),
            0))).2 ⟨h, rfl⟩
        refine ⟨symmetricTorusPolygonDegreeOneEquiv.symm (y.2, 0),
          symmetricTorusPolygonDegreeZeroEquiv.injective ?_⟩
        rw [symmetricTorusPolygonDegreeZeroEquiv_d_one_zero, LinearEquiv.apply_symm_apply]
        simpa using congrArg Prod.fst hy
      · rintro ⟨w, hw⟩
        rw [← hw, symmetricTorusPolygonDegreeZeroEquiv_d_one_zero]
        simpa using (mem_range_circlePolygonBoundary_iff.1
          ⟨(0, (symmetricTorusPolygonDegreeOneEquiv w).1), rfl⟩).1)

/-- The class of a cycle of total degree `0` in `H₀ = R` is the sum of its vertex coefficients on
the minimum circle. -/
@[simp]
theorem symmetricTorusPolygonHomologyZeroEquiv_moduleCatKerHomologyClass [NeZero n]
    (z : LinearMap.ker ((symmetricTorusPolygonComplex R n).d 0 (-1)).hom) :
    symmetricTorusPolygonHomologyZeroEquiv R n
        ((symmetricTorusPolygonComplex R n).moduleCatKerHomologyClass (by simp) z) =
      ∑ i, symmetricTorusPolygonDegreeZeroEquiv (z : (symmetricTorusPolygonComplex R n).X 0) i := by
  rw [symmetricTorusPolygonHomologyZeroEquiv]
  simp

variable (R n) in
/-- **`H₁ = R²` for the symmetric model**, for `n > 0`: the class of a cycle of total degree `1`
corresponds to the common value of the coefficients of its edge chain on `C₀` and the sum of the
coefficients of its vertex chain on `C₁`
(`TauCeti.BottChainData.symmetricTorusPolygonHomologyOneEquiv_moduleCatKerHomologyClass`). -/
noncomputable def symmetricTorusPolygonHomologyOneEquiv [NeZero n] :
    (symmetricTorusPolygonComplex R n).homology 1 ≃ₗ[R] R × R :=
  (symmetricTorusPolygonComplex R n).homologyLinearEquivOfSurjective (m := 0) (by simp)
    (p := 2) (by simp)
    (((LinearMap.proj 0).prodMap (∑ i, LinearMap.proj i)) ∘ₗ
      symmetricTorusPolygonDegreeOneEquiv.toLinearMap ∘ₗ
      (LinearMap.ker ((symmetricTorusPolygonComplex R n).d 1 0).hom).subtype)
    (show Function.Surjective _ by
      rintro ⟨c, a⟩
      refine ⟨⟨symmetricTorusPolygonDegreeOneEquiv.symm (fun _ ↦ c, Pi.single 0 a),
        (mem_ker_symmetricTorusPolygonComplex_d_one_zero_iff _).2 (by simp)⟩, ?_⟩
      simp)
    (fun z ↦ by
      have hz := (mem_ker_symmetricTorusPolygonComplex_d_one_zero_iff _).1 z.property
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        LinearMap.prodMap_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_proj,
        Function.eval, Prod.mk_eq_zero]
      constructor
      · rintro ⟨h₁, h₂⟩
        obtain ⟨y, hy⟩ := (mem_range_circlePolygonBoundary_iff
          (x := ((symmetricTorusPolygonDegreeOneEquiv
            (z : (symmetricTorusPolygonComplex R n).X 1)).2, 0))).2 ⟨h₂, rfl⟩
        refine ⟨symmetricTorusPolygonDegreeTwoEquiv.symm (-y.2),
          symmetricTorusPolygonDegreeOneEquiv.injective ?_⟩
        rw [symmetricTorusPolygonDegreeOneEquiv_d_two_one, LinearEquiv.apply_symm_apply]
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp only [Pi.zero_apply]
          rw [hz i, h₁]
        · have := congrFun (congrArg Prod.fst hy) i
          simp only [circlePolygonBoundary_apply] at this
          simp only [Pi.neg_apply]
          rw [← this]
          abel
      · rintro ⟨w, hw⟩
        rw [← hw, symmetricTorusPolygonDegreeOneEquiv_d_two_one]
        refine ⟨rfl, ?_⟩
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact ((Equiv.subRight (1 : ZMod n)).sum_comp _).symm)

/-- The class of a cycle of total degree `1` in `H₁ = R²` is the coefficient of the edge `e₀` in
its edge chain on the minimum circle, and the sum of the coefficients of its vertex chain on the
maximum circle. -/
@[simp]
theorem symmetricTorusPolygonHomologyOneEquiv_moduleCatKerHomologyClass [NeZero n]
    (z : LinearMap.ker ((symmetricTorusPolygonComplex R n).d 1 0).hom) :
    symmetricTorusPolygonHomologyOneEquiv R n
        ((symmetricTorusPolygonComplex R n).moduleCatKerHomologyClass (by simp) z) =
      ((symmetricTorusPolygonDegreeOneEquiv (z : (symmetricTorusPolygonComplex R n).X 1)).1 0,
        ∑ i, (symmetricTorusPolygonDegreeOneEquiv (z : (symmetricTorusPolygonComplex R n).X 1)).2
          i) := by
  rw [symmetricTorusPolygonHomologyOneEquiv]
  simp

variable (R n) in
/-- **`H₂ = R` for the symmetric model**: the class of a cycle of total degree `2`, a constant edge
chain on `C₁`, corresponds to the common value of its coefficients
(`TauCeti.BottChainData.symmetricTorusPolygonHomologyTwoEquiv_moduleCatKerHomologyClass`). -/
noncomputable def symmetricTorusPolygonHomologyTwoEquiv :
    (symmetricTorusPolygonComplex R n).homology 2 ≃ₗ[R] R :=
  (symmetricTorusPolygonComplex R n).homologyLinearEquivOfSurjective (m := 1) (by simp)
    (p := 3) (by simp)
    (LinearMap.proj 0 ∘ₗ symmetricTorusPolygonDegreeTwoEquiv.toLinearMap ∘ₗ
      (LinearMap.ker ((symmetricTorusPolygonComplex R n).d 2 1).hom).subtype)
    (show Function.Surjective _ from fun c ↦
      ⟨⟨symmetricTorusPolygonDegreeTwoEquiv.symm fun _ ↦ c,
        (mem_ker_symmetricTorusPolygonComplex_d_two_one_iff _).2 (by simp)⟩, by simp⟩)
    (fun z ↦ by
      have hz := (mem_ker_symmetricTorusPolygonComplex_d_two_one_iff _).1 z.property
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        LinearMap.coe_proj, Function.eval, symmetricTorusPolygonComplex_d_three_two,
        ModuleCat.hom_zero, LinearMap.range_zero, Submodule.mem_bot]
      refine ⟨fun h ↦ symmetricTorusPolygonDegreeTwoEquiv.injective ?_,
        fun h ↦ by rw [h, map_zero, Pi.zero_apply]⟩
      ext i
      rw [map_zero, Pi.zero_apply, hz i, h])

/-- The class of a cycle of total degree `2` in `H₂ = R` is the coefficient of the edge `e₀` in
its edge chain on the maximum circle. -/
@[simp]
theorem symmetricTorusPolygonHomologyTwoEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((symmetricTorusPolygonComplex R n).d 2 1).hom) :
    symmetricTorusPolygonHomologyTwoEquiv R n
        ((symmetricTorusPolygonComplex R n).moduleCatKerHomologyClass (by simp) z) =
      symmetricTorusPolygonDegreeTwoEquiv (z : (symmetricTorusPolygonComplex R n).X 2) 0 := by
  rw [symmetricTorusPolygonHomologyTwoEquiv]
  simp

/-- **The other homology groups of the symmetric model vanish.** -/
theorem isZero_homology_symmetricTorusPolygonComplex {j : ℤ} (h0 : j ≠ 0) (h1 : j ≠ 1)
    (h2 : j ≠ 2) : IsZero ((symmetricTorusPolygonComplex R n).homology j) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_X_symmetricTorusPolygonComplex h0 h1 h2)

end SymmetricHomology

/-! ### The homology of the sheared torus -/

section ShearedHomology

variable (R : Type*) [Ring R] (n k : ℕ)

/-- The chains of total degree `j` of the cellular Bott model of the sheared torus, for the rotation
by `k` of the `n` steps of the circle, a submodule of `Fin 2 → (ZMod n → R) × (ZMod n → R)`. -/
abbrev shearedTorusPolygonChains (j : ℤ) : Submodule R (Fin 2 → (ZMod n → R) × (ZMod n → R)) :=
  (shearedTorus (circlePolygonBoundary R n) (circlePolygonBoundary_comp_circlePolygonBoundary R n)
    (circlePolygonRotation R n k - LinearMap.id)
    (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k)).totalDegree
      (fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1) j

/-- **`H₀ = R` for the sheared torus**, for `n > 0`: the class of a chain of total degree `0`
corresponds to the sum of its vertex coefficients on the minimum circle `C₀`
(`TauCeti.BottChainData.shearedTorusPolygonHomologyZeroEquiv_moduleCatKerHomologyClass`). It is
the equivalence of the symmetric model through the shear `Φ`. -/
noncomputable def shearedTorusPolygonHomologyZeroEquiv [NeZero n] :
    (shearedTorusPolygonComplex R n k).homology 0 ≃ₗ[R] R :=
  (HomologicalComplex.homologyMapIso (shearedTorusPolygonComplexIso R n k) 0).toLinearEquiv ≪≫ₗ
    symmetricTorusPolygonHomologyZeroEquiv R n

/-- **`H₁ = R²` for the sheared torus**, for `n > 0`. A cycle `(x, y)` of total degree `1`, with
an edge chain `x` on `C₀` and a vertex chain `y` on `C₁`, satisfies `∂ x + (R_A)_* y - y = 0`, so
`x + P y` is a constant edge chain by the prism identity. Its class corresponds to the coefficient
of the edge `e₀` in `x + P y` and the sum of the coefficients of `y`
(`TauCeti.BottChainData.shearedTorusPolygonHomologyOneEquiv_moduleCatKerHomologyClass`). It is the
equivalence of the symmetric model through the shear `Φ`. -/
noncomputable def shearedTorusPolygonHomologyOneEquiv [NeZero n] :
    (shearedTorusPolygonComplex R n k).homology 1 ≃ₗ[R] R × R :=
  (HomologicalComplex.homologyMapIso (shearedTorusPolygonComplexIso R n k) 1).toLinearEquiv ≪≫ₗ
    symmetricTorusPolygonHomologyOneEquiv R n

/-- **`H₂ = R` for the sheared torus**: the cycles of total degree `2` are the constant edge chains
of the maximum circle `C₁`, and the class of a cycle corresponds to the common value of its
coefficients
(`TauCeti.BottChainData.shearedTorusPolygonHomologyTwoEquiv_moduleCatKerHomologyClass`). It is the
equivalence of the symmetric model through the shear `Φ`. -/
noncomputable def shearedTorusPolygonHomologyTwoEquiv :
    (shearedTorusPolygonComplex R n k).homology 2 ≃ₗ[R] R :=
  (HomologicalComplex.homologyMapIso (shearedTorusPolygonComplexIso R n k) 2).toLinearEquiv ≪≫ₗ
    symmetricTorusPolygonHomologyTwoEquiv R n

variable {R n k}

/-- The class of a cycle of total degree `0` of the sheared torus in `H₀ = R` is the sum of its
vertex coefficients on the minimum circle. -/
@[simp]
theorem shearedTorusPolygonHomologyZeroEquiv_moduleCatKerHomologyClass [NeZero n]
    (z : LinearMap.ker ((shearedTorusPolygonComplex R n k).d 0 (-1)).hom) :
    shearedTorusPolygonHomologyZeroEquiv R n k
        ((shearedTorusPolygonComplex R n k).moduleCatKerHomologyClass (by simp) z) =
      ∑ i, (((z : (shearedTorusPolygonComplex R n k).X 0) :
        shearedTorusPolygonChains R n k 0).val 0).1 i := by
  rw [shearedTorusPolygonHomologyZeroEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    symmetricTorusPolygonHomologyZeroEquiv_moduleCatKerHomologyClass]
  simp

/-- **The class of a cycle `(x, y)` of total degree `1` of the sheared torus** in `H₁ = R²` is the
coefficient of the edge `e₀` in the constant edge chain `x + P y`, namely
`x₀ + y₀ + y₋₁ + ⋯ + y₋₍ₖ₋₁₎`, and the sum of the coefficients of the vertex chain `y` on the
maximum circle. In particular the lift `(-P y, y)` of a vertex chain `y` of `C₁` has class
`(0, ∑ᵢ yᵢ)`, the class of `(0, y)` in the symmetric model. -/
@[simp]
theorem shearedTorusPolygonHomologyOneEquiv_moduleCatKerHomologyClass [NeZero n]
    (z : LinearMap.ker ((shearedTorusPolygonComplex R n k).d 1 0).hom) :
    shearedTorusPolygonHomologyOneEquiv R n k
        ((shearedTorusPolygonComplex R n k).moduleCatKerHomologyClass (by simp) z) =
      letI c :=
        ((z : (shearedTorusPolygonComplex R n k).X 1) : shearedTorusPolygonChains R n k 1).val
      ((c 0).2 0 + ∑ m ∈ Finset.range k, (c 1).1 (-m), ∑ i, (c 1).1 i) := by
  rw [shearedTorusPolygonHomologyOneEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    symmetricTorusPolygonHomologyOneEquiv_moduleCatKerHomologyClass]
  simp

/-- The class of a cycle of total degree `2` of the sheared torus in `H₂ = R` is the coefficient
of the edge `e₀` in its edge chain on the maximum circle. -/
@[simp]
theorem shearedTorusPolygonHomologyTwoEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker ((shearedTorusPolygonComplex R n k).d 2 1).hom) :
    shearedTorusPolygonHomologyTwoEquiv R n k
        ((shearedTorusPolygonComplex R n k).moduleCatKerHomologyClass (by simp) z) =
      (((z : (shearedTorusPolygonComplex R n k).X 2) :
        shearedTorusPolygonChains R n k 2).val 1).2 0 := by
  rw [shearedTorusPolygonHomologyTwoEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass,
    symmetricTorusPolygonHomologyTwoEquiv_moduleCatKerHomologyClass]
  simp

/-- **The other homology groups of the sheared torus vanish.** -/
theorem isZero_homology_shearedTorusPolygonComplex {j : ℤ} (h0 : j ≠ 0) (h1 : j ≠ 1)
    (h2 : j ≠ 2) : IsZero ((shearedTorusPolygonComplex R n k).homology j) :=
  (isZero_homology_symmetricTorusPolygonComplex h0 h1 h2).of_iso
    (HomologicalComplex.homologyMapIso (shearedTorusPolygonComplexIso R n k) j)

end ShearedHomology

/-! ### The comparison with the one-cell model and with the torus -/

section Comparison

variable (R : Type*) [Ring R] (n k : ℕ) [NeZero n]

/-- **The sheared torus has the homology of the symmetric one-cell model.** For `n > 0` and every
rotation `k`, the homology in degree `j` of the cellular Bott model of the sheared torus is
isomorphic to that of the one-cell model `TauCeti.BottChainData.circleMappingTorusComplex R 1` of
the symmetric metric: in degrees `0`, `1` and `2` through the computations
`shearedTorusPolygonHomologyZeroEquiv`, `shearedTorusPolygonHomologyOneEquiv` and
`shearedTorusPolygonHomologyTwoEquiv` and their one-cell counterparts, and above degree `2` both
sides vanish. The isomorphism is not induced by a chain map between the two models. -/
noncomputable def shearedTorusPolygonHomologyEquiv :
    (j : ℕ) → (shearedTorusPolygonComplex R n k).homology j ≃ₗ[R]
      (circleMappingTorusComplex R 1).homology j
  | 0 => shearedTorusPolygonHomologyZeroEquiv R n k ≪≫ₗ
      (circleMappingTorusHomologyZeroEquiv R 1).symm
  | 1 => shearedTorusPolygonHomologyOneEquiv R n k ≪≫ₗ
      (circleMappingTorusHomologyOneEquivOne R).symm
  | 2 => shearedTorusPolygonHomologyTwoEquiv R n k ≪≫ₗ
      (circleMappingTorusHomologyTwoEquivOne R).symm
  | j + 3 =>
    have := ModuleCat.subsingleton_of_isZero (isZero_homology_shearedTorusPolygonComplex
      (R := R) (n := n) (k := k) (j := ((j + 3 : ℕ) : ℤ)) (by omega) (by omega) (by omega))
    have := ModuleCat.subsingleton_of_isZero (isZero_homology_circleMappingTorusComplex
      (R := R) (u := 1) (k := ((j + 3 : ℕ) : ℤ)) (by omega) (by omega) (by omega))
    LinearEquiv.ofSubsingleton _ _

variable {R n k}

/-! The evaluation lemmas of the comparison are not `@[simp]`: the homology index of
`shearedTorusPolygonHomologyEquiv R n k j` is the cast `((j : ℕ) : ℤ)`, which `simp` normalizes in
their left-hand sides. -/

/-- In degree `0`, the comparison with the one-cell model matches the computations of `H₀ = R`. -/
theorem circleMappingTorusHomologyZeroEquiv_shearedTorusPolygonHomologyEquiv
    (x : (shearedTorusPolygonComplex R n k).homology 0) :
    circleMappingTorusHomologyZeroEquiv R 1 (shearedTorusPolygonHomologyEquiv R n k 0 x) =
      shearedTorusPolygonHomologyZeroEquiv R n k x := by
  rw [shearedTorusPolygonHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- In degree `1`, the comparison with the one-cell model matches the computations of `H₁ = R²`:
the edge `e₀` of `C₀` goes to the edge of `C₀`, and the vertices of `C₁` to the vertex of `C₁`. -/
theorem circleMappingTorusHomologyOneEquivOne_shearedTorusPolygonHomologyEquiv
    (x : (shearedTorusPolygonComplex R n k).homology 1) :
    circleMappingTorusHomologyOneEquivOne R (shearedTorusPolygonHomologyEquiv R n k 1 x) =
      shearedTorusPolygonHomologyOneEquiv R n k x := by
  rw [shearedTorusPolygonHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- In degree `2`, the comparison with the one-cell model matches the computations of `H₂ = R`:
the constant edge chain of `C₁` goes to the edge of `C₁`. -/
theorem circleMappingTorusHomologyTwoEquivOne_shearedTorusPolygonHomologyEquiv
    (x : (shearedTorusPolygonComplex R n k).homology 2) :
    circleMappingTorusHomologyTwoEquivOne R (shearedTorusPolygonHomologyEquiv R n k 2 x) =
      shearedTorusPolygonHomologyTwoEquiv R n k x := by
  rw [shearedTorusPolygonHomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] (b : Module.Basis (Fin 2) ℤ L)

variable (n k) in
/-- **The sheared torus has the integral homology of the torus.** For a full lattice `L` with an
ordered basis `(b₀, b₁)` in a real vector space `E`, the homology in degree `j` of the cellular
Bott model of the sheared torus is isomorphic to the singular homology `Hⱼ(E ⧸ L; ℤ)`, through the
one-cell model (`TauCeti.BottChainData.circleMappingTorusSingularHomologyEquivOne`). The vertex
chains of `C₁` go to multiples of the loop class of `b₀`, the constant edge chains `x + P y` of
`C₀` to multiples of that of `b₁`, and the constant edge chains of `C₁` to multiples of the
fundamental class. The isomorphisms are not induced by chain maps between the model and singular
chains. -/
noncomputable def shearedTorusPolygonSingularHomologyEquiv (j : ℕ) :
    (shearedTorusPolygonComplex ℤ n k).homology j ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology j :=
  shearedTorusPolygonHomologyEquiv ℤ n k j ≪≫ₗ circleMappingTorusSingularHomologyEquivOne b j

/-- **The first homology of the sheared torus.** Under the identification of `H₁(E ⧸ L; ℤ)` with
the lattice, a class of the sheared torus goes to its vertex component `a ∈ ℤ` in
`TauCeti.BottChainData.shearedTorusPolygonHomologyOneEquiv` times `b₀` plus its edge component
`c` times `b₁`. For a cycle `(x, y)`, `a` is the sum of the coefficients of `y` and `c` the
coefficient of `e₀` in `x + P y`
(`TauCeti.BottChainData.shearedTorusPolygonHomologyOneEquiv_moduleCatKerHomologyClass`). -/
theorem coe_orbitRelQuotientFirstHomologyEquiv_shearedTorusPolygonSingularHomologyEquiv_one
    (x : (shearedTorusPolygonComplex ℤ n k).homology 1) :
    (L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (shearedTorusPolygonSingularHomologyEquiv n k b 1 x) : E) =
      (shearedTorusPolygonHomologyOneEquiv ℤ n k x).2 • (b 0 : E) +
        (shearedTorusPolygonHomologyOneEquiv ℤ n k x).1 • (b 1 : E) := by
  obtain ⟨w, hw⟩ := (circleMappingTorusComplex ℤ 1).moduleCatKerHomologyClass_surjective
    (n := 1) (m := 0) (by simp) (shearedTorusPolygonHomologyEquiv ℤ n k 1 x)
  have hp : circleMappingTorusDegreeOneEquiv 1 (w : (circleMappingTorusComplex ℤ 1).X 1) =
      shearedTorusPolygonHomologyOneEquiv ℤ n k x := by
    rw [← circleMappingTorusHomologyOneEquivOne_moduleCatKerHomologyClass, hw,
      circleMappingTorusHomologyOneEquivOne_shearedTorusPolygonHomologyEquiv]
  rw [shearedTorusPolygonSingularHomologyEquiv, LinearEquiv.trans_apply, ← hw,
    coe_orbitRelQuotientFirstHomologyEquiv_circleMappingTorusSingularHomologyEquivOne_one, hp]

/-- **The fundamental class of the sheared torus.** A class of total degree `2` of the sheared
torus goes to its component `c ∈ ℤ` in `TauCeti.BottChainData.shearedTorusPolygonHomologyTwoEquiv`,
the common coefficient of a constant edge chain of `C₁`, times the class corresponding to
`b₀ ∧ b₁`, the Pontryagin product of the loop classes of `b₀` and `b₁`. -/
theorem shearedTorusPolygonSingularHomologyEquiv_two
    (x : (shearedTorusPolygonComplex ℤ n k).homology 2) :
    shearedTorusPolygonSingularHomologyEquiv n k b 2 x =
      shearedTorusPolygonHomologyTwoEquiv ℤ n k x •
        (L.orbitRelQuotientHomologyEquiv 2).symm (exteriorPower.ιMulti ℤ 2 ⇑b) := by
  obtain ⟨w, hw⟩ := (circleMappingTorusComplex ℤ 1).moduleCatKerHomologyClass_surjective
    (n := 2) (m := 1) (by simp) (shearedTorusPolygonHomologyEquiv ℤ n k 2 x)
  have hp : circleMappingTorusDegreeTwoEquiv 1 (w : (circleMappingTorusComplex ℤ 1).X 2) =
      shearedTorusPolygonHomologyTwoEquiv ℤ n k x := by
    rw [← circleMappingTorusHomologyTwoEquivOne_moduleCatKerHomologyClass, hw,
      circleMappingTorusHomologyTwoEquivOne_shearedTorusPolygonHomologyEquiv]
  rw [shearedTorusPolygonSingularHomologyEquiv, LinearEquiv.trans_apply, ← hw,
    circleMappingTorusSingularHomologyEquivOne_two, hp]

end Comparison

end BottChainData

end TauCeti
