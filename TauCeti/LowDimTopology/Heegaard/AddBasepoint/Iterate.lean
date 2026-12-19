/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sum.Iterated
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin
public import TauCeti.Logic.Equiv.Fin.Basic
public import TauCeti.LowDimTopology.Heegaard.StableInvariant
import TauCeti.LinearAlgebra.Pi

/-!
# Adding several basepoints: `\widetilde{HF}(D_k) ≅ \widetilde{HF}(D) ⊗ W^{⊗ k}`

Adding a basepoint to a Heegaard diagram in a region `r₀` that already contains one, the nice
stabilization of type `b` of Ozsváth, Stipsicz and Szabó
(`TauCeti.HeegaardRegionSystem.addBasepoint`), tensors the hat complex with the two-dimensional
space `W = 𝔽₂ × 𝔽₂` with zero differential
(`TauCeti.HeegaardRegionSystem.addBasepointProdEquiv_comp_hatDifferential`). This file adds `k`
basepoints, one after the other, each in the region `r₀` of the previous diagram
(`TauCeti.HeegaardRegionSystem.iterateAddBasepoint`), and keeps track of the `k` factors `W`
explicitly, in the tensor power `W^{⊗ k} = ⨂_{i : Fin k} W`:

* the hat chain group of the diagram `D_k` with `k` added basepoints is identified with
  `CF̂(D) ⊗ W^{⊗ k}` (`TauCeti.HeegaardRegionSystem.iterateAddBasepointProdEquiv`), the `i`-th
  factor `W` being spanned by the two intersection points of the `i`-th pair of new circles
  (`TauCeti.HeegaardRegionSystem.iterateAddBasepointProdEquiv_single`), and under this
  identification the hat differential of `D_k` is `∂ ⊗ 1`
  (`TauCeti.HeegaardRegionSystem.iterateAddBasepointProdEquiv_comp_hatDifferential`);
* hence `\widetilde{HF}(D_k) ≅ \widetilde{HF}(D) ⊗ W^{⊗ k}`
  (`TauCeti.HeegaardRegionSystem.hatHomologyIterateAddBasepointEquiv`), the isomorphism being
  induced by the chain-level identification
  (`TauCeti.HeegaardRegionSystem.hatHomologyIterateAddBasepointEquiv_symm_mk_tmul`);
* so the hat homology of `D_k` has `2 ^ k` times the dimension of that of `D`
  (`TauCeti.HeegaardRegionSystem.finrank_hatHomology_iterateAddBasepoint`), and since `D_k` has
  `k` more basepoints, the stable hat invariant `[\widetilde{HF}(D_k), b + k]` is that of `D`
  (`TauCeti.HeegaardRegionSystem.hatStableClass_iterateAddBasepoint`).

For a singly pointed diagram `D` of `Y`, the diagram `D_{b-1}` has `b` basepoints, and this is the
form `\widetilde{HF}(D_{b-1}) ≅ \widetilde{HF}(D) ⊗ W^{⊗ (b - 1)}` of the comparison of
Ozsváth–Stipsicz–Szabó, with the tensor factors and the number of basepoints recorded rather than
cancelled. The generators of `D_k` are the pairs `(x, ε)` of a generator `x` of `D` and a choice
`ε : Fin k → Fin 2` of one of the two new points on each new `α`-circle
(`TauCeti.HeegaardRegionSystem.iterateAddBasepointGeneratorEquiv`). The two new points of each
pair lie one degree apart: under the relative-grading normalization, `(x, ε)` and `(y, δ)` have
relative grading `gr(x, y) + ∑ᵢ (δ i - ε i)`
(`TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_iterateAddBasepoint`).

For the genus-one diagram of `S³` with `k + 1` basepoints this gives hat homology of dimension
`2 ^ k` (`TauCeti.HeegaardRegionSystem.finrank_hatHomology_iterateAddBasepoint_lensSpace`), one
factor `W` for each basepoint beyond the first, although `HF̂(S³)` has dimension one.

## Main definitions

* `TauCeti.HeegaardRegionSystem.iterateAddBasepoint`: the diagram with `k` added basepoints, with
  its region Euler characteristics `TauCeti.HeegaardRegionSystem.iterateAddBasepointEuler` and its
  generators `TauCeti.HeegaardRegionSystem.iterateAddBasepointGenerator`.
* `TauCeti.HeegaardRegionSystem.iterateAddBasepointGeneratorEquiv`: its generators are the pairs
  `(x, ε)`.
* `TauCeti.HeegaardRegionSystem.iterateAddBasepointProdEquiv`: the identification
  `CF̂(D_k) ≅ CF̂(D) ⊗ W^{⊗ k}`.
* `TauCeti.HeegaardRegionSystem.hatHomologyIterateAddBasepointEquiv`: the identification
  `\widetilde{HF}(D_k) ≅ \widetilde{HF}(D) ⊗ W^{⊗ k}`.
* `TauCeti.HeegaardRegionSystem.iterateAddBasepointPeriodicDomainsEquiv`: the periodic domains of
  `D_k` are those of `D` times `ℤᵏ`, the multiples of the sphere classes `C_α - C_β` of the added
  basepoints.

## Main results

* `TauCeti.HeegaardRegionSystem.iterateAddBasepointProdEquiv_single`: the generator `(x, ε)`
  corresponds to `x ⊗ w_{ε 0} ⊗ ⋯ ⊗ w_{ε (k - 1)}`.
* `TauCeti.HeegaardRegionSystem.iterateAddBasepointProdEquiv_comp_hatDifferential`: the hat
  differential of `D_k` is `∂ ⊗ 1` on `CF̂(D) ⊗ W^{⊗ k}`.
* `TauCeti.HeegaardRegionSystem.hatHomologyIterateAddBasepointEquiv_symm_mk_tmul`: the
  identification of homologies is induced by that of chains.
* `TauCeti.HeegaardRegionSystem.finrank_hatHomology_iterateAddBasepoint` and
  `TauCeti.HeegaardRegionSystem.hatStableClass_iterateAddBasepoint`: the dimension is multiplied by
  `2 ^ k` and the stable hat invariant is unchanged.
* `TauCeti.HeegaardRegionSystem.IsDomainBetween.coe_relativeGrading_iterateAddBasepoint` and
  `TauCeti.HeegaardRegionSystem.IsDomainBetween.relativeGrading_iterateAddBasepoint`: the relative
  grading of the generators `(x, ε)`.
* `HeegaardRegionSystem.eq_zero_of_isDomainBetween_of_maslovIndex_nonpos_iterateAddBasepoint`:
  if the zero domain is the only nonnegative domain of nonpositive Maslov index between two
  generators of `D` avoiding the basepoints, the same holds in `D_k`.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830)
  (multipointed nice diagrams, whose hat homology is that of a singly pointed diagram tensored
  with one two-dimensional factor for each additional basepoint; Definitions 1.1 and 6.13, the
  stable class).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

open scoped TensorProduct

section Iterate

/-- The diagram with `k` added basepoints: the basepoints are added one after the other, each in
the region `r₀` of the previous diagram (`TauCeti.HeegaardRegionSystem.addBasepoint`), which is
`TauCeti.IteratedSum.inl r₀ k`: the old region `r₀` with the discs enclosed by the new circles
removed.

Its body is exposed so that the generators of the diagram with `k + 1` added basepoints are
visibly those of the diagram with one basepoint added to the one with `k`, as
`iterateAddBasepointGenerator` requires. -/
@[expose] def iterateAddBasepoint (r₀ : Region) :
    ∀ k, HeegaardRegionSystem (n + k) (IteratedSum Point (Fin 2) k) (IteratedSum Region (Fin 3) k)
      (IteratedSum Basepoint Unit k)
  | 0 => H
  | k + 1 => (iterateAddBasepoint r₀ k).addBasepoint (IteratedSum.inl r₀ k)

/-- With no added basepoint, the diagram is the original one. -/
@[simp]
theorem iterateAddBasepoint_zero (r₀ : Region) : H.iterateAddBasepoint r₀ 0 = H :=
  (rfl)

/-- The diagram with `k + 1` added basepoints is the diagram with `k` added basepoints with one
more basepoint added. -/
theorem iterateAddBasepoint_succ (r₀ : Region) (k : ℕ) :
    H.iterateAddBasepoint r₀ (k + 1) =
      (H.iterateAddBasepoint r₀ k).addBasepoint (IteratedSum.inl r₀ k) :=
  (rfl)

/-- When the region `r₀` contains a basepoint of the original diagram, the region `r₀` of the
diagram with `k` added basepoints contains a basepoint, so that each further basepoint is added in
a region containing a basepoint. -/
theorem inl_mem_range_basepoint_iterateAddBasepoint {r₀ : Region}
    (hr₀ : r₀ ∈ Set.range H.basepoint) :
    ∀ k, IteratedSum.inl r₀ k ∈ Set.range (H.iterateAddBasepoint r₀ k).basepoint
  | 0 => by rw [IteratedSum.inl_zero]; exact hr₀
  | k + 1 => by
    obtain ⟨z, hz⟩ := inl_mem_range_basepoint_iterateAddBasepoint hr₀ k
    refine ⟨Sum.inl z, ?_⟩
    rw [iterateAddBasepoint_succ, addBasepoint_basepoint, IteratedSum.inl_succ]
    exact congrArg Sum.inl hz

variable (r₀ : Region)

/-- The generator `(x, ε)` of the diagram with `k` added basepoints: the generator `x` of the
original diagram, together with the new point `ε i` on the `α`-circle of the `i`-th added
basepoint. At each step the generator of the diagram with one added basepoint
(`TauCeti.HeegaardRegionSystem.addBasepointGenerator`) appends the last entry of `ε`
(`TauCeti.iterateProd`). -/
noncomputable def iterateAddBasepointGenerator (x : H.Generator) (k : ℕ) (ε : Fin k → Fin 2) :
    (H.iterateAddBasepoint r₀ k).Generator :=
  iterateProd (G := fun k => (H.iterateAddBasepoint r₀ k).Generator)
    (fun k c => (H.iterateAddBasepoint r₀ k).addBasepointGenerator (IteratedSum.inl r₀ k) c.1 c.2)
    k (x, ε)

/-- The generator `(x, ε)` of the diagram with no added basepoint is `x`. -/
@[simp]
theorem iterateAddBasepointGenerator_zero (x : H.Generator) (ε : Fin 0 → Fin 2) :
    H.iterateAddBasepointGenerator r₀ x 0 ε = x :=
  iterateProd_zero _ _

/-- The generator `(x, ε)` of the diagram with `k + 1` added basepoints is the generator
`((x, Fin.init ε), ε (Fin.last k))` of the diagram with one basepoint added to the one with `k`. -/
theorem iterateAddBasepointGenerator_succ (x : H.Generator) (k : ℕ) (ε : Fin (k + 1) → Fin 2) :
    H.iterateAddBasepointGenerator r₀ x (k + 1) ε =
      (H.iterateAddBasepoint r₀ k).addBasepointGenerator (IteratedSum.inl r₀ k)
        (H.iterateAddBasepointGenerator r₀ x k (Fin.init ε)) (ε (Fin.last k)) :=
  iterateProd_succ _ _ _

/-- The generators of the diagram with `k` added basepoints are the pairs `(x, ε)` of a generator
`x` of the original diagram and a choice `ε : Fin k → Fin 2` of a new point on each new
`α`-circle: iterate the generators of the diagram with one added basepoint
(`TauCeti.HeegaardRegionSystem.addBasepointGeneratorEquiv`), each step appending the last entry of
`ε` (`TauCeti.iterateProdEquiv`). -/
noncomputable def iterateAddBasepointGeneratorEquiv (k : ℕ) :
    H.Generator × (Fin k → Fin 2) ≃ (H.iterateAddBasepoint r₀ k).Generator :=
  iterateProdEquiv (G := fun k => (H.iterateAddBasepoint r₀ k).Generator)
    (fun k => (H.iterateAddBasepoint r₀ k).addBasepointGeneratorEquiv (IteratedSum.inl r₀ k)) k

/-- The equivalence sends `(x, ε)` to the generator `(x, ε)`. -/
@[simp]
theorem iterateAddBasepointGeneratorEquiv_apply (k : ℕ) (c : H.Generator × (Fin k → Fin 2)) :
    H.iterateAddBasepointGeneratorEquiv r₀ k c = H.iterateAddBasepointGenerator r₀ c.1 k c.2 :=
  -- Each step of the iterated equivalence is `addBasepointGenerator`.
  iterateProdEquiv_apply_of_eq (fun j d =>
    (H.iterateAddBasepoint r₀ j).addBasepointGeneratorEquiv_apply (IteratedSum.inl r₀ j) d) k c

/-- The inverse equivalence reads off the old generator `x` and the choice `ε`. -/
@[simp]
theorem iterateAddBasepointGeneratorEquiv_symm_apply (k : ℕ) (x : H.Generator)
    (ε : Fin k → Fin 2) :
    (H.iterateAddBasepointGeneratorEquiv r₀ k).symm (H.iterateAddBasepointGenerator r₀ x k ε) =
      (x, ε) :=
  (H.iterateAddBasepointGeneratorEquiv r₀ k).symm_apply_eq.mpr
    (H.iterateAddBasepointGeneratorEquiv_apply r₀ k (x, ε)).symm

variable [DecidableEq Region]

/-- The region Euler characteristics of the diagram with `k` added basepoints
(`TauCeti.HeegaardRegionSystem.addBasepointEuler` at each step). -/
def iterateAddBasepointEuler (χ : Region → ℤ) (r₀ : Region) :
    ∀ k, IteratedSum Region (Fin 3) k → ℤ
  | 0 => χ
  | k + 1 => addBasepointEuler (iterateAddBasepointEuler χ r₀ k) (IteratedSum.inl r₀ k)

/-- With no added basepoint, the region Euler characteristics are the original ones. -/
@[simp]
theorem iterateAddBasepointEuler_zero (χ : Region → ℤ) :
    iterateAddBasepointEuler χ r₀ 0 = χ :=
  (rfl)

/-- The region Euler characteristics of the diagram with `k + 1` added basepoints are those of the
diagram with one basepoint added to the one with `k`. -/
theorem iterateAddBasepointEuler_succ (χ : Region → ℤ) (k : ℕ) :
    iterateAddBasepointEuler χ r₀ (k + 1) =
      addBasepointEuler (iterateAddBasepointEuler χ r₀ k) (IteratedSum.inl r₀ k) :=
  (rfl)

end Iterate

/-! ### The hat complex -/

section Chain

variable (r₀ : Region)

/-- **The hat chain group of the diagram with `k` added basepoints** is `CF̂(D) ⊗ W^{⊗ k}` with
`W = 𝔽₂ × 𝔽₂`: at each step the hat chain group of the diagram with one more basepoint is
identified with the previous one tensored with `W`
(`TauCeti.HeegaardRegionSystem.addBasepointProdEquiv`), and the new factor `W` is appended as the
last factor of the tensor power. -/
noncomputable def iterateAddBasepointProdEquiv :
    ∀ k, ((H.iterateAddBasepoint r₀ k).Generator →₀ ZMod 2) ≃ₗ[ZMod 2]
      (H.Generator →₀ ZMod 2) ⊗[ZMod 2] (⨂[ZMod 2] _ : Fin k, ZMod 2 × ZMod 2)
  | 0 => (TensorProduct.rid (ZMod 2) _).symm.trans
      ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm.lTensor _)
  | k + 1 => ((H.iterateAddBasepoint r₀ k).addBasepointProdEquiv
      (IteratedSum.inl r₀ k)).trans
    (((iterateAddBasepointProdEquiv k).rTensor _).trans
      (PiTensorProduct.lTensorFinSnocEquiv (ZMod 2) _ fun _ : Fin (k + 1) => ZMod 2 × ZMod 2))

private theorem iterateAddBasepointProdEquiv_zero_symm (c : H.Generator →₀ ZMod 2)
    (t : ⨂[ZMod 2] _ : Fin 0, ZMod 2 × ZMod 2) :
    (H.iterateAddBasepointProdEquiv r₀ 0).symm (c ⊗ₜ t) =
      PiTensorProduct.isEmptyEquiv (Fin 0) t • c := by
  -- At `k = 0` the source of `iterateAddBasepointProdEquiv` is the chain group of `H` only up to
  -- unfolding `iterateAddBasepoint`, so `rw` cannot unfold it; state the unfolded goal instead.
  change (TensorProduct.rid (ZMod 2) (H.Generator →₀ ZMod 2))
    (((PiTensorProduct.isEmptyEquiv (Fin 0)).symm.lTensor (H.Generator →₀ ZMod 2)).symm
      (c ⊗ₜ t)) = _
  rw [LinearEquiv.symm_lTensor, LinearEquiv.lTensor_tmul, LinearEquiv.symm_symm,
    TensorProduct.rid_tmul]

/-- The inverse identification for `k + 1` added basepoints, on a pure tensor: split off the last
factor `w (Fin.last k)` of `W^{⊗ (k + 1)}`, apply the inverse identification for `k` added
basepoints and then the inverse of `TauCeti.HeegaardRegionSystem.addBasepointProdEquiv`. -/
theorem iterateAddBasepointProdEquiv_succ_symm_tmul_tprod (k : ℕ) (c : H.Generator →₀ ZMod 2)
    (w : Fin (k + 1) → ZMod 2 × ZMod 2) :
    (H.iterateAddBasepointProdEquiv r₀ (k + 1)).symm (c ⊗ₜ PiTensorProduct.tprod (ZMod 2) w) =
      ((H.iterateAddBasepoint r₀ k).addBasepointProdEquiv (IteratedSum.inl r₀ k)).symm
        ((H.iterateAddBasepointProdEquiv r₀ k).symm
          (c ⊗ₜ PiTensorProduct.tprod (ZMod 2) (Fin.init w)) ⊗ₜ w (Fin.last k)) := by
  -- At `k + 1` the source of `iterateAddBasepointProdEquiv` is the chain group of a diagram with
  -- one added basepoint only up to unfolding `iterateAddBasepoint`, so `rw` cannot unfold it;
  -- state the unfolded goal instead.
  change ((H.iterateAddBasepoint r₀ k).addBasepointProdEquiv (IteratedSum.inl r₀ k)).symm
    (((H.iterateAddBasepointProdEquiv r₀ k).rTensor (ZMod 2 × ZMod 2)).symm
      ((PiTensorProduct.lTensorFinSnocEquiv (ZMod 2) (H.Generator →₀ ZMod 2)
          fun _ : Fin (k + 1) => ZMod 2 × ZMod 2).symm
        (c ⊗ₜ PiTensorProduct.tprod (ZMod 2) w))) = _
  rw [PiTensorProduct.lTensorFinSnocEquiv_symm_tmul_tprod, LinearEquiv.symm_rTensor,
    LinearEquiv.rTensor_tmul]

/-- **The identification on generators**: the generator `(x, ε)` of the diagram with `k` added
basepoints corresponds to `x ⊗ w_{ε 0} ⊗ ⋯ ⊗ w_{ε (k - 1)}`, where `w₀ = (1, 0)` and
`w₁ = (0, 1)` are the two basis vectors of `W = 𝔽₂ × 𝔽₂`, standing for the two intersection points
of a pair of new circles. -/
@[simp]
theorem iterateAddBasepointProdEquiv_symm_single_tmul_tprod (x : H.Generator) :
    ∀ k (ε : Fin k → Fin 2),
      (H.iterateAddBasepointProdEquiv r₀ k).symm (Finsupp.single x 1 ⊗ₜ
          PiTensorProduct.tprod (ZMod 2) fun i => ![((1 : ZMod 2), (0 : ZMod 2)), (0, 1)] (ε i)) =
        Finsupp.single (H.iterateAddBasepointGenerator r₀ x k ε) 1
  | 0, ε => by
    rw [iterateAddBasepointProdEquiv_zero_symm, PiTensorProduct.isEmptyEquiv_apply_tprod,
      one_smul, iterateAddBasepointGenerator_zero]
    -- The two sides are chains of `H` and of the diagram with no added basepoint, which agree
    -- after unfolding `iterateAddBasepoint`.
    rfl
  | k + 1, ε => by
    rw [H.iterateAddBasepointProdEquiv_succ_symm_tmul_tprod r₀ k,
      iterateAddBasepointGenerator_succ]
    -- `Fin.init` of the tuple of basis vectors is the tuple of basis vectors of `Fin.init ε`.
    simp only [Fin.init_def]
    rw [iterateAddBasepointProdEquiv_symm_single_tmul_tprod x k, addBasepointProdEquiv_symm_tmul]
    have hw : Finsupp.single 0 (![((1 : ZMod 2), (0 : ZMod 2)), (0, 1)] (ε (Fin.last k))).1 +
        Finsupp.single 1 (![((1 : ZMod 2), (0 : ZMod 2)), (0, 1)] (ε (Fin.last k))).2 =
          Finsupp.single (ε (Fin.last k)) 1 := by
      generalize ε (Fin.last k) = j
      fin_cases j <;> simp
    rw [hw, addBasepointChainEquiv_single_tmul_single, mul_one]
    -- The two sides are chains of the diagram with `k + 1` added basepoints and of the diagram with
    -- one basepoint added to the one with `k`, which agree after unfolding `iterateAddBasepoint`.
    rfl

/-- The identification sends the generator `(x, ε)` to `x ⊗ w_{ε 0} ⊗ ⋯ ⊗ w_{ε (k - 1)}`, where
`w₀ = (1, 0)` and `w₁ = (0, 1)`. -/
@[simp]
theorem iterateAddBasepointProdEquiv_single (x : H.Generator) (k : ℕ) (ε : Fin k → Fin 2) :
    H.iterateAddBasepointProdEquiv r₀ k
        (Finsupp.single (H.iterateAddBasepointGenerator r₀ x k ε) 1) =
      Finsupp.single x 1 ⊗ₜ
        PiTensorProduct.tprod (ZMod 2) fun i => ![((1 : ZMod 2), (0 : ZMod 2)), (0, 1)] (ε i) := by
  rw [← H.iterateAddBasepointProdEquiv_symm_single_tmul_tprod r₀ x k ε,
    LinearEquiv.apply_symm_apply]

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {r₀}

/-- **The hat differential of the diagram with `k` added basepoints is `∂ ⊗ 1`** on
`CF̂(D) ⊗ W^{⊗ k}`, when the basepoints are added in a region containing a basepoint. -/
theorem iterateAddBasepointProdEquiv_comp_hatDifferential (hr₀ : r₀ ∈ Set.range H.basepoint) :
    ∀ k, (H.iterateAddBasepointProdEquiv r₀ k).toLinearMap ∘ₗ
        (H.iterateAddBasepoint r₀ k).hatDifferential (iterateAddBasepointEuler χ r₀ k) =
      (H.hatDifferential χ).rTensor _ ∘ₗ (H.iterateAddBasepointProdEquiv r₀ k).toLinearMap
  | 0 => LinearMap.ext fun (c : H.Generator →₀ ZMod 2) => by
    -- At `k = 0` the source of `iterateAddBasepointProdEquiv` is the chain group of `H` only up to
    -- unfolding `iterateAddBasepoint`, so `rw` cannot unfold it; state the unfolded goal instead.
    change ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm.lTensor (H.Generator →₀ ZMod 2))
        ((TensorProduct.rid (ZMod 2) (H.Generator →₀ ZMod 2)).symm (H.hatDifferential χ c)) =
      (H.hatDifferential χ).rTensor _
        (((PiTensorProduct.isEmptyEquiv (Fin 0)).symm.lTensor (H.Generator →₀ ZMod 2))
          ((TensorProduct.rid (ZMod 2) (H.Generator →₀ ZMod 2)).symm c))
    simp
  | k + 1 => LinearMap.ext fun (x : ((H.iterateAddBasepoint r₀ k).addBasepoint
      (IteratedSum.inl r₀ k)).Generator →₀ ZMod 2) => by
    let A := (H.iterateAddBasepoint r₀ k).addBasepointProdEquiv (IteratedSum.inl r₀ k)
    let e := H.iterateAddBasepointProdEquiv r₀ k
    have h₁ := LinearMap.congr_fun
      ((H.iterateAddBasepoint r₀ k).addBasepointProdEquiv_comp_hatDifferential
        (χ := iterateAddBasepointEuler χ r₀ k)
        (H.inl_mem_range_basepoint_iterateAddBasepoint hr₀ k)) x
    have h₂ := LinearMap.congr_fun (congrArg (LinearMap.rTensor (ZMod 2 × ZMod 2))
      (iterateAddBasepointProdEquiv_comp_hatDifferential hr₀ k)) (A x)
    have h₃ := LinearMap.congr_fun (PiTensorProduct.lTensorFinSnocEquiv_comp_rTensor_rTensor
      (ZMod 2) (fun _ : Fin (k + 1) => ZMod 2 × ZMod 2) (H.hatDifferential χ))
      (e.toLinearMap.rTensor (ZMod 2 × ZMod 2) (A x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.rTensor_comp_apply] at h₁ h₂ h₃
    -- At `k + 1` the source of `iterateAddBasepointProdEquiv` is the chain group of a diagram with
    -- one added basepoint only up to unfolding `iterateAddBasepoint`, so `rw` cannot unfold it;
    -- state the unfolded goal instead.
    change PiTensorProduct.lTensorFinSnocEquiv (ZMod 2) _ (fun _ : Fin (k + 1) => ZMod 2 × ZMod 2)
        (e.toLinearMap.rTensor (ZMod 2 × ZMod 2)
        (A (((H.iterateAddBasepoint r₀ k).addBasepoint
          (IteratedSum.inl r₀ k)).hatDifferential
            (addBasepointEuler (iterateAddBasepointEuler χ r₀ k) (IteratedSum.inl r₀ k))
            x))) =
      (H.hatDifferential χ).rTensor _
        (PiTensorProduct.lTensorFinSnocEquiv (ZMod 2) _ (fun _ : Fin (k + 1) => ZMod 2 × ZMod 2)
          (e.toLinearMap.rTensor (ZMod 2 × ZMod 2) (A x)))
    rw [h₁, h₂, h₃]

/-- The inverse identification carries `∂ ⊗ 1` on `CF̂(D) ⊗ W^{⊗ k}` to the hat differential of
the diagram with `k` added basepoints. -/
theorem hatDifferential_comp_iterateAddBasepointProdEquiv_symm
    (hr₀ : r₀ ∈ Set.range H.basepoint) (k : ℕ) :
    (H.iterateAddBasepoint r₀ k).hatDifferential (iterateAddBasepointEuler χ r₀ k) ∘ₗ
        (H.iterateAddBasepointProdEquiv r₀ k).symm.toLinearMap =
      (H.iterateAddBasepointProdEquiv r₀ k).symm.toLinearMap ∘ₗ
        (H.hatDifferential χ).rTensor _ := by
  rw [LinearEquiv.eq_toLinearMap_symm_comp, ← LinearMap.comp_assoc,
    H.iterateAddBasepointProdEquiv_comp_hatDifferential hr₀ k]
  exact (LinearEquiv.comp_toLinearMap_symm_eq _ _).mpr rfl

/-- The hat differential of the diagram with `k` added basepoints, each in a region containing a
basepoint, squares to zero when that of the original diagram does. -/
theorem hatDifferential_iterateAddBasepoint_comp_self_eq_zero (hr₀ : r₀ ∈ Set.range H.basepoint)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    ∀ k, (H.iterateAddBasepoint r₀ k).hatDifferential (iterateAddBasepointEuler χ r₀ k) ∘ₗ
      (H.iterateAddBasepoint r₀ k).hatDifferential (iterateAddBasepointEuler χ r₀ k) = 0
  | 0 => hd
  | k + 1 => hatDifferential_addBasepoint_comp_self_eq_zero
      (H.inl_mem_range_basepoint_iterateAddBasepoint hr₀ k)
      (hatDifferential_iterateAddBasepoint_comp_self_eq_zero hr₀ hd k)

end Chain

/-! ### Hat homology -/

section Homology

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {r₀ : Region}

/-- **Adding `k` basepoints tensors the hat homology with `W^{⊗ k}`.** For basepoints added one
after the other in a region containing a basepoint, the hat homology of the new diagram is
`\widetilde{HF}(D) ⊗ W^{⊗ k}` with `W = 𝔽₂ × 𝔽₂`. It is induced by the chain-level identification
`TauCeti.HeegaardRegionSystem.iterateAddBasepointProdEquiv`
(`TauCeti.HeegaardRegionSystem.hatHomologyIterateAddBasepointEquiv_symm_mk_tmul`), which carries
the hat differential to `∂ ⊗ 1`, followed by the identification of the homology of `∂ ⊗ 1` with
that of `∂` tensored with `W^{⊗ k}` (`LinearMap.homologyRTensorEquiv`). -/
noncomputable def hatHomologyIterateAddBasepointEquiv (hr₀ : r₀ ∈ Set.range H.basepoint)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (k : ℕ) :
    (H.iterateAddBasepoint r₀ k).hatHomology (iterateAddBasepointEuler χ r₀ k)
        (H.hatDifferential_iterateAddBasepoint_comp_self_eq_zero hr₀ hd k) ≃ₗ[ZMod 2]
      H.hatHomology χ hd ⊗[ZMod 2] (⨂[ZMod 2] _ : Fin k, ZMod 2 × ZMod 2) :=
  ((H.iterateAddBasepointProdEquiv r₀ k).homologyEquiv _ _
      (H.iterateAddBasepointProdEquiv_comp_hatDifferential hr₀ k)).trans
    ((H.hatDifferential χ).homologyRTensorEquiv _ hd)

/-- **The identification of hat homologies is induced by that of chains**: its inverse sends the
class of a cycle `z` of `D`, tensored with `t ∈ W^{⊗ k}`, to the class of the cycle of `D_k`
corresponding to `z ⊗ t` under `TauCeti.HeegaardRegionSystem.iterateAddBasepointProdEquiv`. -/
@[simp]
theorem hatHomologyIterateAddBasepointEquiv_symm_mk_tmul (hr₀ : r₀ ∈ Set.range H.basepoint)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (k : ℕ)
    (z : LinearMap.ker (H.hatDifferential χ)) (t : ⨂[ZMod 2] _ : Fin k, ZMod 2 × ZMod 2) :
    (H.hatHomologyIterateAddBasepointEquiv hr₀ hd k).symm (Submodule.Quotient.mk z ⊗ₜ t) =
      Submodule.Quotient.mk ⟨(H.iterateAddBasepointProdEquiv r₀ k).symm
          ((z : H.Generator →₀ ZMod 2) ⊗ₜ t),
        LinearMap.map_mem_ker_of_comp_eq (H.iterateAddBasepointProdEquiv r₀ k).symm.toLinearMap
          (H.hatDifferential_comp_iterateAddBasepointProdEquiv_symm hr₀ k).symm
          (LinearMap.tmul_mem_ker_rTensor z.property t)⟩ := by
  simp [hatHomologyIterateAddBasepointEquiv]

/-- **The hat homology of the diagram with `k` added basepoints**, each in a region containing a
basepoint, has `2 ^ k` times the dimension of that of the original diagram. -/
theorem finrank_hatHomology_iterateAddBasepoint (hr₀ : r₀ ∈ Set.range H.basepoint)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (k : ℕ) :
    Module.finrank (ZMod 2) ((H.iterateAddBasepoint r₀ k).hatHomology
        (iterateAddBasepointEuler χ r₀ k)
        (H.hatDifferential_iterateAddBasepoint_comp_self_eq_zero hr₀ hd k)) =
      2 ^ k * Module.finrank (ZMod 2) (H.hatHomology χ hd) := by
  rw [(H.hatHomologyIterateAddBasepointEquiv hr₀ hd k).finrank_eq,
    finrank_tensorProduct_piTensorProduct_prod, mul_comm]

/-- **The stable hat invariant is unchanged by adding `k` basepoints**, each in a region containing
a basepoint: the hat homology is tensored with `W^{⊗ k}` and the number of basepoints grows by
`k`. -/
@[simp]
theorem hatStableClass_iterateAddBasepoint [Fintype Basepoint] (hr₀ : r₀ ∈ Set.range H.basepoint)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) (k : ℕ) :
    (H.iterateAddBasepoint r₀ k).hatStableClass (iterateAddBasepointEuler χ r₀ k)
        (H.hatDifferential_iterateAddBasepoint_comp_self_eq_zero hr₀ hd k) =
      H.hatStableClass χ hd := by
  rw [hatStableClass_def, hatStableClass_def, IteratedSum.card_iteratedSum, Fintype.card_unit,
    mul_one,
    (H.hatHomologyIterateAddBasepointEquiv hr₀ hd k).stableClass_eq,
    stableClass_tensorProduct_piTensorProduct]

end Homology

/-! ### Relative gradings -/

section RelativeGrading

variable [Fintype Point] [DecidableEq Region] [Fintype Region] (r₀ : Region) (χ : Region → ℤ)

/-- Adding `k` basepoints does not change the periodic Maslov indices: those at `(x, ε)` are
those at `x`. -/
@[simp]
theorem periodicMaslovIndices_iterateAddBasepoint (x : H.Generator) :
    ∀ k (ε : Fin k → Fin 2),
      (H.iterateAddBasepoint r₀ k).periodicMaslovIndices (iterateAddBasepointEuler χ r₀ k)
          (H.iterateAddBasepointGenerator r₀ x k ε) =
        H.periodicMaslovIndices χ x :=
  periodicMaslovIndices_iterateProd (D := H.iterateAddBasepoint r₀)
    (g := fun k c =>
      (H.iterateAddBasepoint r₀ k).addBasepointGenerator (IteratedSum.inl r₀ k) c.1 c.2)
    (χ := iterateAddBasepointEuler χ r₀)
    (fun _ x i => periodicMaslovIndices_addBasepoint _ _ _ x i) x

/-- The grading normalization of the original diagram passes to the diagram with `k` added
basepoints (`maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_addBasepoint`). -/
theorem maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_iterateAddBasepoint
    [Fintype Basepoint]
    (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
      H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x) :
    ∀ k (x : (H.iterateAddBasepoint r₀ k).Generator) (E : IteratedSum Region (Fin 3) k → ℤ),
      (H.iterateAddBasepoint r₀ k).IsDomainBetween x x E →
        (H.iterateAddBasepoint r₀ k).maslovIndex (iterateAddBasepointEuler χ r₀ k) x x E -
            2 * ∑ z, (E ((H.iterateAddBasepoint r₀ k).basepoint z) : ℚ) ∈
          (H.iterateAddBasepoint r₀ k).periodicMaslovIndices (iterateAddBasepointEuler χ r₀ k) x
  | 0 => hself
  | k + 1 => maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_addBasepoint
      (H.iterateAddBasepoint r₀ k) _
      (maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_iterateAddBasepoint hself k)

variable {H r₀ χ}

omit [Fintype Point] [DecidableEq Region] [Fintype Region] in
/-- A domain from `x` to `y` gives a domain of the diagram with `k` added basepoints from `(x, ε)`
to `(y, δ)`, for all `ε` and `δ`. -/
theorem IsDomainBetween.exists_isDomainBetween_iterateAddBasepoint {x y : H.Generator}
    {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    ∀ k (ε δ : Fin k → Fin 2), ∃ E, (H.iterateAddBasepoint r₀ k).IsDomainBetween
      (H.iterateAddBasepointGenerator r₀ x k ε) (H.iterateAddBasepointGenerator r₀ y k δ) E :=
  hD.exists_isDomainBetween_iterateProd (D := H.iterateAddBasepoint r₀)
    (g := fun k c =>
      (H.iterateAddBasepoint r₀ k).addBasepointGenerator (IteratedSum.inl r₀ k) c.1 c.2)
    (fun _ _ _ _ hE i j => ⟨_, hE.addBasepoint i j⟩)

variable [Fintype Basepoint]
variable (hself : ∀ (x : H.Generator) (E : Region → ℤ), H.IsDomainBetween x x E →
  H.maslovIndex χ x x E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ x)

include hself

/-- **The relative grading of the diagram with `k` added basepoints**, modulo the periodic Maslov
indices: when the original diagram satisfies the relative-grading normalization `hself` and a
domain joins `x` to `y`, the generators `(x, ε)` and `(y, δ)` have relative grading
`gr(x, y) + ∑ᵢ (δ i - ε i)`. -/
theorem IsDomainBetween.coe_relativeGrading_iterateAddBasepoint {x y : H.Generator}
    {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    ∀ k (ε δ : Fin k → Fin 2),
      ((H.iterateAddBasepoint r₀ k).relativeGrading (iterateAddBasepointEuler χ r₀ k)
          (H.iterateAddBasepointGenerator r₀ x k ε)
          (H.iterateAddBasepointGenerator r₀ y k δ) : ℚ ⧸ H.periodicMaslovIndices χ x) =
        ((H.relativeGrading χ x y + ∑ i, ((δ i : ℚ) - ε i) : ℚ) :
          ℚ ⧸ H.periodicMaslovIndices χ x) :=
  hD.coe_relativeGrading_iterateProd (D := H.iterateAddBasepoint r₀)
    (g := fun k c =>
      (H.iterateAddBasepoint r₀ k).addBasepointGenerator (IteratedSum.inl r₀ k) c.1 c.2)
    (χ := iterateAddBasepointEuler χ r₀)
    (fun _ _ _ _ hE i j => ⟨_, hE.addBasepoint i j⟩)
    (fun _ x i => periodicMaslovIndices_addBasepoint _ _ _ x i)
    (fun k _ _ _ hE i j => hE.coe_relativeGrading_addBasepoint (IteratedSum.inl r₀ k)
      (H.maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_iterateAddBasepoint r₀ χ hself k)
      i j)

/-- **The relative grading of the diagram with `k` added basepoints**: when the original diagram
satisfies the relative-grading normalization `hself`, its periodic domains have Maslov index zero
at `x` and a domain joins `x` to `y`, the generators `(x, ε)` and `(y, δ)` have relative grading
`gr(x, y) + ∑ᵢ (δ i - ε i)`. -/
theorem IsDomainBetween.relativeGrading_iterateAddBasepoint {x y : H.Generator}
    {D : Region → ℤ} (hP : ∀ P ∈ H.periodicDomains, H.maslovIndex χ x x P = 0)
    (hD : H.IsDomainBetween x y D) (k : ℕ) (ε δ : Fin k → Fin 2) :
    (H.iterateAddBasepoint r₀ k).relativeGrading (iterateAddBasepointEuler χ r₀ k)
        (H.iterateAddBasepointGenerator r₀ x k ε) (H.iterateAddBasepointGenerator r₀ y k δ) =
      H.relativeGrading χ x y + ∑ i, ((δ i : ℚ) - ε i) := by
  have h := QuotientAddGroup.eq_iff_sub_mem.mp
    (hD.coe_relativeGrading_iterateAddBasepoint (r₀ := r₀) hself k ε δ)
  rwa [periodicMaslovIndices_eq_bot_iff.mpr hP, AddSubgroup.mem_bot, sub_eq_zero] at h

/-- The generators `(x, ε)` and `(x, δ)` of the diagram with `k` added basepoints have relative
grading `∑ᵢ (δ i - ε i)` when the original diagram satisfies the relative-grading normalization
`hself` and its periodic domains have Maslov index zero at `x`. -/
theorem relativeGrading_iterateAddBasepoint_self {x : H.Generator}
    (hP : ∀ P ∈ H.periodicDomains, H.maslovIndex χ x x P = 0) (k : ℕ) (ε δ : Fin k → Fin 2) :
    (H.iterateAddBasepoint r₀ k).relativeGrading (iterateAddBasepointEuler χ r₀ k)
        (H.iterateAddBasepointGenerator r₀ x k ε) (H.iterateAddBasepointGenerator r₀ x k δ) =
      ∑ i, ((δ i : ℚ) - ε i) := by
  rw [(isDomainBetween_zero x).relativeGrading_iterateAddBasepoint hself hP,
    relativeGrading_self hself hP, zero_add]

end RelativeGrading

section Domain

variable [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {r₀ : Region}

/-- **Adding several basepoints keeps nonnegative domains of nonpositive index trivial.** If `r₀`
contains a basepoint and the zero domain is the only nonnegative domain of nonpositive Maslov index
between two generators avoiding the basepoints, then the same holds in the diagram with `k` added
basepoints. -/
theorem eq_zero_of_isDomainBetween_of_maslovIndex_nonpos_iterateAddBasepoint
    (hr₀ : r₀ ∈ Set.range H.basepoint)
    (h : ∀ x y E, H.IsDomainBetween x y E → (∀ z, E (H.basepoint z) = 0) → 0 ≤ E →
      H.maslovIndex χ x y E ≤ 0 → E = 0) :
    ∀ k x y D, (H.iterateAddBasepoint r₀ k).IsDomainBetween x y D →
      (∀ z, D ((H.iterateAddBasepoint r₀ k).basepoint z) = 0) → 0 ≤ D →
        (H.iterateAddBasepoint r₀ k).maslovIndex (iterateAddBasepointEuler χ r₀ k) x y D ≤ 0 →
          D = 0
  | 0 => by
    rw [iterateAddBasepointEuler_zero]
    exact h
  | k + 1 => by
    rw [iterateAddBasepointEuler_succ]
    exact (H.iterateAddBasepoint r₀ k).eq_zero_of_isDomainBetween_of_maslovIndex_nonpos_addBasepoint
      (H.inl_mem_range_basepoint_iterateAddBasepoint hr₀ k)
      (eq_zero_of_isDomainBetween_of_maslovIndex_nonpos_iterateAddBasepoint hr₀ h k)

end Domain

section PeriodicDomain

variable (r₀ : Region)

/-- The periodic domains of the diagram with `k` added basepoints in `r₀` are those of the original
diagram times `ℤᵏ`: the pair `(Q, a)` goes to the extension of `Q` over the new regions of all the
added basepoints, plus `aᵢ` times the sphere class `C_α - C_β` of the `i`-th added basepoint. It
iterates `TauCeti.HeegaardRegionSystem.addBasepointPeriodicDomainsEquiv`, the last coordinate of
`ℤᵏ⁺¹` belonging to the last added basepoint. -/
noncomputable def iterateAddBasepointPeriodicDomainsEquiv :
    ∀ k, H.periodicDomains × (Fin k → ℤ) ≃+ (H.iterateAddBasepoint r₀ k).periodicDomains
  | 0 => AddEquiv.prodUnique
  | k + 1 => ((AddEquiv.prodCongr (AddEquiv.refl _)
      (LinearEquiv.piFinSnoc ℤ fun _ => ℤ).toAddEquiv).trans AddEquiv.prodAssoc.symm).trans
      ((AddEquiv.prodCongr (iterateAddBasepointPeriodicDomainsEquiv k)
        (AddEquiv.refl ℤ)).trans
        ((H.iterateAddBasepoint r₀ k).addBasepointPeriodicDomainsEquiv (IteratedSum.inl r₀ k)))

/-- The periodic domains of the diagram with no added basepoint are those of the original
diagram. -/
@[simp]
theorem iterateAddBasepointPeriodicDomainsEquiv_zero_apply
    (c : H.periodicDomains × (Fin 0 → ℤ)) :
    H.iterateAddBasepointPeriodicDomainsEquiv r₀ 0 c = c.1 :=
  AddEquiv.prodUnique_apply c

/-- The periodic domain of the diagram with `k + 1` added basepoints attached to `(Q, a)` is that
of the diagram with one basepoint added to the one with `k`, attached to the periodic domain given
by `(Q, Fin.init a)` and to the last coordinate of `a`. -/
theorem iterateAddBasepointPeriodicDomainsEquiv_succ_apply (k : ℕ)
    (c : H.periodicDomains × (Fin (k + 1) → ℤ)) :
    H.iterateAddBasepointPeriodicDomainsEquiv r₀ (k + 1) c =
      (H.iterateAddBasepoint r₀ k).addBasepointPeriodicDomainsEquiv (IteratedSum.inl r₀ k)
        (H.iterateAddBasepointPeriodicDomainsEquiv r₀ k (c.1, Fin.init c.2),
          c.2 (Fin.last k)) := by
  -- Unfold one step of the recursion; the result lands in the periodic domains of the diagram with
  -- one basepoint added to the one with `k`, which are those of the diagram with `k + 1` added
  -- basepoints only up to unfolding.
  have h : H.iterateAddBasepointPeriodicDomainsEquiv r₀ (k + 1) c =
      (H.iterateAddBasepoint r₀ k).addBasepointPeriodicDomainsEquiv (IteratedSum.inl r₀ k)
        (AddEquiv.prodCongr (H.iterateAddBasepointPeriodicDomainsEquiv r₀ k)
          (AddEquiv.refl ℤ) (AddEquiv.prodAssoc.symm (AddEquiv.prodCongr (AddEquiv.refl _)
            (LinearEquiv.piFinSnoc ℤ fun _ => ℤ).toAddEquiv c))) :=
    (rfl)
  rw [h]
  congr 1
  simp [AddEquiv.prodCongr]

/-- The periodic domain of the original diagram underlying a periodic domain `P` of the diagram
with `k + 1` added basepoints is that underlying the periodic domain of the diagram with `k` added
basepoints obtained by splitting off the multiple of the sphere class of the last one. -/
theorem iterateAddBasepointPeriodicDomainsEquiv_succ_symm_apply_fst (k : ℕ)
    (P : (H.iterateAddBasepoint r₀ (k + 1)).periodicDomains) :
    ((H.iterateAddBasepointPeriodicDomainsEquiv r₀ (k + 1)).symm P).1 =
      ((H.iterateAddBasepointPeriodicDomainsEquiv r₀ k).symm
        (((H.iterateAddBasepoint r₀ k).addBasepointPeriodicDomainsEquiv
          (IteratedSum.inl r₀ k)).symm P).1).1 := by
  obtain ⟨c, rfl⟩ := (H.iterateAddBasepointPeriodicDomainsEquiv r₀ (k + 1)).surjective P
  rw [AddEquiv.symm_apply_apply, iterateAddBasepointPeriodicDomainsEquiv_succ_apply,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end PeriodicDomain

/-! ### The diagrams of `S³` with several basepoints -/

section LensSpace

/-- The hat homology of the genus-one diagram of `S³`, the lens space diagram with `p = 1`, with
`k` added basepoints has dimension `2 ^ k`, although `HF̂(S³)` has dimension one: each basepoint
beyond the first contributes a factor `W`. -/
theorem finrank_hatHomology_iterateAddBasepoint_lensSpace (k : ℕ) :
    Module.finrank (ZMod 2) (((lensSpace 1 1 0).iterateAddBasepoint 0 k).hatHomology
        (iterateAddBasepointEuler 1 0 k)
        ((lensSpace 1 1 0).hatDifferential_iterateAddBasepoint_comp_self_eq_zero (r₀ := 0)
          ⟨(), lensSpace_basepoint ()⟩ (hatDifferential_lensSpace_comp_self_eq_zero 1 1 0) k)) =
      2 ^ k := by
  rw [finrank_hatHomology_iterateAddBasepoint _ ⟨(), lensSpace_basepoint ()⟩
    (hatDifferential_lensSpace_comp_self_eq_zero 1 1 0), finrank_hatHomology_lensSpace, mul_one]

/-- **The relative grading of `S³` with `k + 1` basepoints.** In the genus-one diagram of `S³`
with `k` added basepoints, the generators `ε` and `δ`, choices of a new point on each new
`α`-circle, have relative grading `∑ᵢ (δ i - ε i)`: the `2 ^ k` generators have the degrees of
`W^{⊗ k}`, whose generators lie one degree apart in each factor. -/
theorem relativeGrading_iterateAddBasepoint_lensSpace (k : ℕ) (ε δ : Fin k → Fin 2) :
    ((lensSpace 1 1 0).iterateAddBasepoint 0 k).relativeGrading (iterateAddBasepointEuler 1 0 k)
        ((lensSpace 1 1 0).iterateAddBasepointGenerator 0 (lensSpaceGenerator 1 1 0 0) k ε)
        ((lensSpace 1 1 0).iterateAddBasepointGenerator 0 (lensSpaceGenerator 1 1 0 0) k δ) =
      ∑ i, ((δ i : ℚ) - ε i) := by
  refine relativeGrading_iterateAddBasepoint_self
    (maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton () (by simp)) ?_ k ε δ
  intro P hP
  rw [periodicDomains_lensSpace, AddSubgroup.mem_bot] at hP
  rw [hP, map_zero]

end LensSpace

end HeegaardRegionSystem

end TauCeti
