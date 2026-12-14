/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.Topology.UniformSpace.UniformConvergence.LinearMap

import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Twisted models of equivariant forms and density of weights

Let `G` be a group with subgroups `Γ` and `K`, and let `ρ₁ : G →* GL ι₁ k` and
`ρ₂ : G →* GL ι₂ k` be matrix representations over a field `k`. For a `Γ`-equivariant function
`f : G → ι₁ × ι₂ → k` of the Kronecker product `ρ₁ ⊗ₖ ρ₂` and a coordinate matrix `M`, its
**twisted model** is
`MonoidHom.twistedModel ρ₁ ρ₂ M f (g, i) = (M *ᵥ ((ρ₁ g⁻¹ ⊗ₖ ρ₂ g⁻¹) *ᵥ f g)) i`.

Fix a character `θ : K →* k`, a double coset representative `c : G`, and a coordinate
`y : ι₁ × ι₂`. The **transporter operator** `Subgroup.transporterLinearMap Γ θ ρ₂ c y` sends a
function `ψ : K → k` to the sum over `γ ∈ Γ` with `k_γ = c⁻¹ * γ * g ∈ K` of the off-factor twist
`θ k_γ * (1 ⊗ₖ ρ₂ (c * k_γ)⁻¹) i y` times `ψ k_γ`. When `Γ \ G / K` is finite and every Mackey
stabilizer `mackeySubgroup (c q) K Γ` is finite with order invertible in `k`, summing over double
coset representatives expresses `ρ₁.twistedModel ρ₂ 1 f` as a finite stabilizer-weighted linear
combination of values of `Γ.transporterLinearMap` on the first-factor transforms
`u ↦ ((ρ₁ (c q * u)⁻¹ ⊗ₖ 1) *ᵥ (θ u⁻¹ • f (c q * u))) y`. When `k` is ultrametric and the
off-factor twist is bounded on `K`, the operator is bounded for the uniform norm with no
stabilizer-order factor, and it carries matrix coefficients pulled back along `u ↦ (c * u)⁻¹` of
any representation `σ : G →* GL ι' k` to twisted models of delta forms of level `(K, θ)` and weight
`σ ⊗ₖ ρ₂`. Consequently, if `D` is any set of functions `G × (ι₁ × ι₂) → k` whose linear span
contains the twisted models of all `(K, θ)`-forms of weight `σ a ⊗ₖ ρ₂` through coordinate maps
intertwining `ρ₁ ⊗ₖ ρ₂` and `σ a ⊗ₖ ρ₂` on `{g | ρ₁ g = 1 ∧ σ a g = 1}`, and on each double coset
representative `c q` the off-factor twist is uniformly bounded on `K` and each coordinate of the
first-factor transform of `θ u⁻¹ • f (c q * u)` lies in the uniform closure of the span of matrix
coefficients of the `σ a` pulled back along `u ↦ (c q * u)⁻¹`, then `ρ₁.twistedModel ρ₂ 1 f` lies
in the uniform closure of the linear span of `D`.

## Main definitions

* `MonoidHom.twistedModel`: the twisted model
  `(g, i) ↦ (M *ᵥ ((σ g⁻¹ ⊗ₖ ρ₂ g⁻¹) *ᵥ f g)) i`.
* `Subgroup.transporterLinearMap`: the linear operator sending `ψ : K → k` to
  `(g, i) ↦ ∑ γ, θ k_γ * (1 ⊗ₖ ρ₂ (c * k_γ)⁻¹) i y * ψ k_γ` along the double-coset transporter
  `{γ : Γ // c⁻¹ * γ * g ∈ K}`, where `k_γ = c⁻¹ * γ * g`.

## Main results

* `MonoidHom.twistedModel_mul_left`: left `Γ`-invariance of `twistedModel` on `Γ`-equivariant
  inputs.
* `MonoidHom.kronecker_mul_kronecker_one_mul_kronecker_eq_self`: verifies that `X ⊗ₖ 1` intertwines
  `ρ₁ ⊗ₖ ρ₂` and `σ ⊗ₖ ρ₂` whenever `ρ₁ g = 1` and `σ g = 1`.
* `Subgroup.transporterLinearMap_apply_eq_sum`: finite-sum evaluation of `transporterLinearMap`
  given a `Fintype` instance on `{γ : Γ // c⁻¹ * γ * g ∈ K}`.
* `Subgroup.twistedModel_eq_finsum_transporterLinearMap`: expresses `ρ₁.twistedModel ρ₂ 1 f` as a
  stabilizer-weighted sum over finite double cosets and coordinates of `transporterLinearMap`.
* `Subgroup.norm_transporterLinearMap_apply_le`: ultrametric uniform-norm bound on
  `transporterLinearMap`.
* `Subgroup.twistedModel_deltaForm_eq_transporterLinearMap`: `transporterLinearMap` sends a matrix
  coefficient pulled back along `u ↦ (c * u)⁻¹` to the twisted model of a `deltaForm` of level
  `(K, θ)` and weight `σ ⊗ₖ ρ₂` through the coordinate map `vecMulVec (Pi.single y.fst 1) β ⊗ₖ 1`.
* `Subgroup.ofFun_twistedModel_mem_closure_span`: for a `Γ`-equivariant `f` over an ultrametric
  field `k` with finite `Γ \ G / K` and Mackey stabilizers of order invertible in `k`, membership
  of `ρ₁.twistedModel ρ₂ 1 f` in the uniform closure of the linear span of `D` when `D` contains
  the twisted models of `(K, θ)`-forms of weights `σ a ⊗ₖ ρ₂` through intertwining coordinate maps
  and the first-factor transforms of `θ u⁻¹ • f (c q * u)` lie in the uniform closure of the span
  of matrix coefficients pulled back along `u ↦ (c q * u)⁻¹`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.transporterLinearMap`, `New.padicModel_eq_sum_transporterLinearMap`,
`New.exists_padicModel_eq_transporterLinearMap_weylRep_coeff`, and
`New.padicModel_mem_uniformClosure` in `src/Lib/GaloisRep/WeightCongruence.lean`.

The density method follows M. Emerton and V. Paškūnas, *On the density of supercuspidal points of
fixed regular weight* (2020), and J. Fintzen and S. W. Shin, *Congruences of algebraic automorphic
forms and supercuspidal representations* (2021).
-/

public section

open Matrix Finset TauCeti
open scoped Kronecker

namespace MonoidHom

variable {G k ι₁ ι₂ ι' : Type*} [Group G] [CommRing k] [Fintype ι₂] [DecidableEq ι₂]

/-- The twisted model of a function `f : G → ι' × ι₂ → k` for a Kronecker-product representation
`σ ⊗ₖ ρ₂` and a coordinate matrix `M : Matrix (ι₁ × ι₂) (ι' × ι₂) k`. -/
def twistedModel [Fintype ι'] [DecidableEq ι'] (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    (M : Matrix (ι₁ × ι₂) (ι' × ι₂) k) (f : G → ι' × ι₂ → k) :
    G × (ι₁ × ι₂) → k :=
  fun p ↦ (M *ᵥ (((σ p.fst⁻¹).val ⊗ₖ (ρ₂ p.fst⁻¹).val) *ᵥ f p.fst)) p.snd

@[simp]
theorem twistedModel_apply [Fintype ι'] [DecidableEq ι'] (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    (M : Matrix (ι₁ × ι₂) (ι' × ι₂) k) (f : G → ι' × ι₂ → k) (g : G) (i : ι₁ × ι₂) :
    σ.twistedModel ρ₂ M f (g, i) =
      (M *ᵥ (((σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) *ᵥ f g)) i := by
  simp only [twistedModel]

/-- For a `Γ`-equivariant function `f` of weight `σ ⊗ₖ ρ₂` and any coordinate matrix `M`, the
twisted model `σ.twistedModel ρ₂ M f` is left-invariant under `Γ`. -/
theorem twistedModel_mul_left [Fintype ι'] [DecidableEq ι'] (σ : G →* GL ι' k)
    (ρ₂ : G →* GL ι₂ k) (M : Matrix (ι₁ × ι₂) (ι' × ι₂) k) (f : G → ι' × ι₂ → k)
    {Γ : Subgroup G}
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((σ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g)
    (γ : Γ) (g : G) (i : ι₁ × ι₂) :
    σ.twistedModel ρ₂ M f ((γ : G) * g, i) = σ.twistedModel ρ₂ M f (g, i) := by
  simp only [twistedModel_apply, hf, mulVec_mulVec, ← mul_kronecker_mul, ← Units.val_mul,
    ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]

/-- Whenever `ρ₁ g = 1` and `σ g = 1`,
`((ρ₁ g).val ⊗ₖ (ρ₂ g).val) * (X ⊗ₖ 1) * ((σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) = X ⊗ₖ 1` for any matrix
`X : Matrix ι₁ ι' k`. This is the intertwining condition required by `hD` in
`Subgroup.ofFun_twistedModel_mem_closure_span`. -/
theorem kronecker_mul_kronecker_one_mul_kronecker_eq_self [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι'] [DecidableEq ι'] (ρ₁ : G →* GL ι₁ k) (σ : G →* GL ι' k)
    (ρ₂ : G →* GL ι₂ k) (X : Matrix ι₁ ι' k) {g : G} (h₁ : ρ₁ g = 1) (hσ : σ g = 1) :
    ((ρ₁ g).val ⊗ₖ (ρ₂ g).val) * (X ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *
      ((σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) =
      X ⊗ₖ (1 : Matrix ι₂ ι₂ k) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  simp [h₁, hσ]

end MonoidHom

namespace Subgroup

section Algebra

variable {G k ι₁ ι₂ ι' : Type*} [Group G] [CommRing k] [Fintype ι₂] [DecidableEq ι₂]

/-- The linear operator sending `ψ : K → k` to
`(g, i) ↦ ∑ γ, θ k_γ * (1 ⊗ₖ ρ₂ (c * k_γ)⁻¹) i y * ψ k_γ`, summed over the double-coset
transporter `{γ : Γ // c⁻¹ * γ * g ∈ K}`, where `k_γ = c⁻¹ * γ * g`. -/
noncomputable def transporterLinearMap [DecidableEq ι₁] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂) :
    (K → k) →ₗ[k] (G × (ι₁ × ι₂) → k) :=
  LinearMap.pi fun p ↦
    have := finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) p.fst
    let := Fintype.ofFinite {γ : Γ // c⁻¹ * γ * p.fst ∈ K}
    ∑ γ : {γ : Γ // c⁻¹ * γ * p.fst ∈ K},
      (if p.snd.fst = y.fst then
        θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * p.fst))⁻¹).val p.snd.snd y.snd
      else 0) • LinearMap.proj (R := k) (φ := fun _ : K ↦ k) ⟨_, γ.property⟩

@[simp]
theorem transporterLinearMap_apply [DecidableEq ι₁] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂)
    (ψ : K → k) (g : G) (i : ι₁ × ι₂) :
    Γ.transporterLinearMap θ ρ₂ c y ψ (g, i) =
      ∑ᶠ γ : {γ : Γ // c⁻¹ * γ * g ∈ K},
        (if i.fst = y.fst then
          θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * g))⁻¹).val i.snd y.snd
        else 0) * ψ ⟨_, γ.property⟩ := by
  have := finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) g
  let := Fintype.ofFinite {γ : Γ // c⁻¹ * γ * g ∈ K}
  rw [transporterLinearMap, LinearMap.pi_apply, LinearMap.sum_apply, finsum_eq_sum_of_fintype]
  simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- Finite-sum evaluation of `transporterLinearMap` given a `Fintype` instance on the double-coset
transporter `{γ : Γ // c⁻¹ * γ * g ∈ K}`. -/
theorem transporterLinearMap_apply_eq_sum [DecidableEq ι₁] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂)
    (ψ : K → k) (g : G) (i : ι₁ × ι₂) [Fintype {γ : Γ // c⁻¹ * γ * g ∈ K}] :
    Γ.transporterLinearMap θ ρ₂ c y ψ (g, i) =
      ∑ γ : {γ : Γ // c⁻¹ * γ * g ∈ K},
        (if i.fst = y.fst then
          θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * g))⁻¹).val i.snd y.snd
        else 0) * ψ ⟨_, γ.property⟩ := by
  rw [transporterLinearMap_apply, finsum_eq_sum_of_fintype]

/-- **Transporter image of a matrix coefficient.** Applying `transporterLinearMap` to a matrix
coefficient pulled back along `u ↦ (c * u)⁻¹` produces the twisted model of a `deltaForm` of
level `(K, θ)` and weight `σ ⊗ₖ ρ₂` through the coordinate map
`vecMulVec (Pi.single y.fst 1) β ⊗ₖ 1` (which intertwines on the common kernel by
`MonoidHom.kronecker_mul_kronecker_one_mul_kronecker_eq_self`). -/
theorem twistedModel_deltaForm_eq_transporterLinearMap [DecidableEq ι₁] [Fintype ι']
    [DecidableEq ι'] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂) (β ξ : ι' → k) :
    letI := Matrix.GeneralLinearGroup.kroneckerDistribMulAction (σ.comp Γ.subtype)
      (ρ₂.comp Γ.subtype)
    σ.twistedModel ρ₂ (vecMulVec (Pi.single y.fst 1) β ⊗ₖ (1 : Matrix ι₂ ι₂ k))
        (deltaForm Γ θ c (fun p ↦ ξ p.fst * Pi.single (M := fun _ : ι₂ ↦ k) y.snd 1 p.snd)) =
      Γ.transporterLinearMap θ ρ₂ c y
        (fun u ↦ β ⬝ᵥ ((σ (c * u)⁻¹).val *ᵥ ξ)) := by
  let := Matrix.GeneralLinearGroup.kroneckerDistribMulAction (σ.comp Γ.subtype)
    (ρ₂.comp Γ.subtype)
  funext ⟨g, i⟩
  have := finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) g
  let := Fintype.ofFinite {γ : Γ // c⁻¹ * γ * g ∈ K}
  simp only [MonoidHom.twistedModel_apply, transporterLinearMap_apply_eq_sum, deltaForm_def,
    finsum_eq_sum_of_fintype, mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hcg : c * (c⁻¹ * (γ : G) * g) = (γ : G) * g := by group
  simp only [hcg, Matrix.GeneralLinearGroup.kroneckerDistribMulAction_smul, mulVec_smul,
    Pi.smul_apply, smul_eq_mul, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_inv]
  rw [mulVec_mulVec (M := (σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val)]
  simp only [← mul_kronecker_mul, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev,
    Matrix.vecMulVec_kronecker_one_mulVec_kronecker_mulVec_single]
  split_ifs <;> simp [mul_assoc]

end Algebra

section Reconstruction

variable {G k ι₁ ι₂ : Type*} [Group G] [Field k]
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

private lemma sum_transporter_term_eq_twistedModel {Γ K : Subgroup G}
    (θ : K →* k) (ρ₁ : G →* GL ι₁ k) (ρ₂ : G →* GL ι₂ k)
    (f : G → ι₁ × ι₂ → k)
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((ρ₁ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g)
    (c g : G) (i : ι₁ × ι₂) (γ : {γ : Γ // c⁻¹ * γ * g ∈ K}) :
    ∑ y : ι₁ × ι₂,
      (if i.fst = y.fst then
        θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * g))⁻¹).val i.snd y.snd else 0) *
      (((ρ₁ (c * (c⁻¹ * γ * g))⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ
        (θ ⟨_, γ.property⟩⁻¹ • f (c * (c⁻¹ * γ * g)))) y =
    ρ₁.twistedModel ρ₂ 1 f (g, i) := by
  have hxg : c * (c⁻¹ * (γ : G) * g) = (γ : G) * g := by group
  have hθ (a : k) : θ ⟨_, γ.property⟩ * a * θ ⟨_, γ.property⟩⁻¹ = a := by
    rw [mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, hxg, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hθ]
  rw [← Matrix.one_kronecker_mulVec_apply]
  simp [MonoidHom.twistedModel_apply, hf γ g, mulVec_mulVec, ← mul_kronecker_mul,
    ← Units.val_mul, ← map_mul]

/-- **Double-coset decomposition of a twisted model.** Suppose `Γ \ G / K` is finite and every
Mackey stabilizer `mackeySubgroup (c q) K Γ` is finite with order invertible in `k`. For a
`Γ`-equivariant function `f` of weight `ρ₁ ⊗ₖ ρ₂`, its twisted model `ρ₁.twistedModel ρ₂ 1 f` is
the stabilizer-weighted sum over double cosets `Γ \ G / K` and coordinates `y` of
`Γ.transporterLinearMap` applied to the first-factor transforms of `θ u⁻¹ • f (c q * u)`. -/
theorem twistedModel_eq_finsum_transporterLinearMap (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₁ : G →* GL ι₁ k) (ρ₂ : G →* GL ι₂ k)
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (c : DoubleCoset.Quotient (Γ : Set G) K → G)
    [∀ q, Finite (mackeySubgroup (c q) K Γ)]
    (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
    (hcard : ∀ q, (Nat.card (mackeySubgroup (c q) K Γ) : k) ≠ 0)
    (f : G → ι₁ × ι₂ → k)
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((ρ₁ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g) :
    ρ₁.twistedModel ρ₂ 1 f =
      ∑ᶠ q, (Nat.card (mackeySubgroup (c q) K Γ) : k)⁻¹ •
        ∑ y : ι₁ × ι₂,
          Γ.transporterLinearMap θ ρ₂ (c q) y
            (fun u ↦ (((ρ₁ (c q * u)⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ
              (θ u⁻¹ • f (c q * u))) y) := by
  funext ⟨g, i⟩
  rw [finsum_apply (Set.toFinite _), finsum_eq_single _ (DoubleCoset.mk Γ K g) fun q hq ↦ by
    have : IsEmpty {γ : Γ // (c q)⁻¹ * γ * g ∈ K} :=
      DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne fun h ↦ hq ((hc q).symm.trans h.symm)
    simp [finsum_of_isEmpty]]
  set q₀ := DoubleCoset.mk Γ K g
  have hx : DoubleCoset.mk Γ K (c q₀) = q₀ := hc q₀
  have := finite_inv_mul_mul_mem (s := c q₀) (H := K) (K := Γ) g
  let := Fintype.ofFinite {γ : Γ // (c q₀)⁻¹ * γ * g ∈ K}
  simp only [Pi.smul_apply, Finset.sum_apply, transporterLinearMap_apply_eq_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [sum_transporter_term_eq_twistedModel θ ρ₁ ρ₂ f hf (c q₀) g i, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, natCard_inv_mul_mul_mem hx]
  rw [inv_mul_cancel_left₀ (hcard q₀)]

end Reconstruction

section UltrametricDensity

variable {G k ι₁ ι₂ : Type*} [Group G] [NormedField k] [IsUltrametricDist k]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **Ultrametric bound on `transporterLinearMap`.** If every entry
`θ u * (ρ₂ (c * u)⁻¹) i₂ y.snd` in column `y.snd` of the off-factor twist has norm at most `B`
for `u ∈ K`, then `transporterLinearMap` multiplies uniform bounds by at most `B`, with no
stabilizer-order factor. -/
theorem norm_transporterLinearMap_apply_le (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂)
    {B : ℝ} (hbound : ∀ (u : K) (i₂ : ι₂), ‖θ u * (ρ₂ (c * u)⁻¹).val i₂ y.snd‖ ≤ B)
    {ψ : K → k} {δ : ℝ} (hψ : ∀ u : K, ‖ψ u‖ ≤ δ) (p : G × (ι₁ × ι₂)) :
    ‖Γ.transporterLinearMap θ ρ₂ c y ψ p‖ ≤ B * δ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbound 1 y.snd)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hψ 1)
  have := finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) p.fst
  let := Fintype.ofFinite {γ : Γ // c⁻¹ * γ * p.fst ∈ K}
  rw [transporterLinearMap_apply_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB hδ) fun γ _ ↦ ?_
  rw [norm_mul]
  by_cases hi : p.snd.fst = y.fst
  · simp only [hi, ↓reduceIte]
    exact mul_le_mul (hbound ⟨_, γ.property⟩ p.snd.snd) (hψ _) (norm_nonneg _) hB
  · simp only [hi, ↓reduceIte, norm_zero, zero_mul]
    exact mul_nonneg hB hδ

/-- **Ultrametric density of twisted models of character-level forms.** Let `k` be an ultrametric
normed field, suppose `Γ \ G / K` is finite and each Mackey stabilizer `mackeySubgroup (c q) K Γ`
has order invertible in `k` (hence is finite), and let `f` be a `Γ`-equivariant function of weight
`ρ₁ ⊗ₖ ρ₂`. Let `D` be a set whose linear span contains the twisted models of all `(K, θ)`-forms of
weight `σ a ⊗ₖ ρ₂` through a coordinate map intertwining `ρ₁ ⊗ₖ ρ₂` and `σ a ⊗ₖ ρ₂` on
`{g | ρ₁ g = 1 ∧ σ a g = 1}`. If on each double coset representative `c q`, the off-factor twist is
uniformly bounded on `K` and each coordinate of the first-factor transform of
`θ u⁻¹ • f (c q * u)` lies in the uniform closure of the linear span of matrix coefficients of the
`σ a` pulled back along `u ↦ (c q * u)⁻¹`, then `ρ₁.twistedModel ρ₂ 1 f` lies in the uniform closure
of the linear span of `D`. -/
theorem ofFun_twistedModel_mem_closure_span [Fintype ι₁] (Γ : Subgroup G)
    {K : Subgroup G} (θ : K →* k) (ρ₁ : G →* GL ι₁ k) (ρ₂ : G →* GL ι₂ k)
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (c : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
    (hcard : ∀ q, (Nat.card (mackeySubgroup (c q) K Γ) : k) ≠ 0)
    (f : G → ι₁ × ι₂ → k)
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((ρ₁ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g)
    {α : Type*} {ι' : α → Type*} [∀ a, Fintype (ι' a)] [∀ a, DecidableEq (ι' a)]
    (σ : ∀ a, G →* GL (ι' a) k)
    {D : Set (G × (ι₁ × ι₂) → k)}
    (hD : ∀ (a : α) (φ : G → ι' a × ι₂ → k),
      (∀ (γ : Γ) (g : G) (u : K),
        φ ((γ : G) * g * u) = θ u • (((σ a γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ φ g)) →
      ∀ M : Matrix (ι₁ × ι₂) (ι' a × ι₂) k,
        (∀ g : G, ρ₁ g = 1 → σ a g = 1 →
          ((ρ₁ g).val ⊗ₖ (ρ₂ g).val) * M * ((σ a g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) = M) →
        (σ a).twistedModel ρ₂ M φ ∈ Submodule.span k D)
    (hbound : ∀ q, ∃ B : ℝ,
      ∀ (u : K) (i₂ y₂ : ι₂), ‖θ u * (ρ₂ (c q * u)⁻¹).val i₂ y₂‖ ≤ B)
    (happrox : ∀ q (y : ι₁ × ι₂),
      UniformFun.ofFun (fun u : K ↦
        (((ρ₁ (c q * u)⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ (θ u⁻¹ • f (c q * u))) y) ∈
        _root_.closure (UniformFun.ofFun '' (Submodule.span k
          {ψ : K → k | ∃ (a : α) (β ξ : ι' a → k),
            ψ = fun u : K ↦ β ⬝ᵥ ((σ a (c q * u)⁻¹).val *ᵥ ξ)} : Set (K → k)))) :
    UniformFun.ofFun (ρ₁.twistedModel ρ₂ 1 f) ∈
      _root_.closure (UniformFun.ofFun '' (Submodule.span k D : Set (G × (ι₁ × ι₂) → k))) := by
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  have : ∀ q, Finite (mackeySubgroup (c q) K Γ) :=
    fun q ↦ Nat.finite_of_card_ne_zero fun h ↦ hcard q (by rw [h, Nat.cast_zero])
  let e : (G × (ι₁ × ι₂) → k) →ₗ[k] UniformFun (G × (ι₁ × ι₂)) k :=
    { toFun := UniformFun.ofFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he : ⇑e = UniformFun.ofFun := rfl
  let C : Submodule k (UniformFun (G × (ι₁ × ι₂)) k) :=
    ((Submodule.span k D).map e).topologicalClosure
  have hC : (C : Set (UniformFun (G × (ι₁ × ι₂)) k)) =
      _root_.closure (UniformFun.ofFun '' (Submodule.span k D : Set (G × (ι₁ × ι₂) → k))) := by
    simp [C, he, Submodule.map_coe, Submodule.topologicalClosure_coe]
  rw [← hC, SetLike.mem_coe,
    Γ.twistedModel_eq_finsum_transporterLinearMap θ ρ₁ ρ₂ c hc hcard f hf,
    finsum_eq_sum_of_fintype, ← he, map_sum]
  refine Submodule.sum_mem C fun q _ ↦ ?_
  obtain ⟨B, hBq⟩ := hbound q
  rw [map_smul, map_sum]
  refine Submodule.smul_mem C _ (Submodule.sum_mem C fun y _ ↦ ?_)
  rw [← SetLike.mem_coe, hC]
  refine LinearMap.ofFun_mem_closure_span_of_bound (Γ.transporterLinearMap θ ρ₂ (c q) y) (C := B)
    (fun ψ δ _ hψ z ↦ Γ.norm_transporterLinearMap_apply_le θ ρ₂ (c q) y
      (fun u i₂ ↦ hBq u i₂ y.snd) hψ z) ?_ (happrox q y)
  rintro _ ⟨a, β, ξ, rfl⟩
  let := Matrix.GeneralLinearGroup.kroneckerDistribMulAction ((σ a).comp Γ.subtype)
    (ρ₂.comp Γ.subtype)
  have := Matrix.GeneralLinearGroup.kroneckerDistribMulAction_smulCommClass ((σ a).comp Γ.subtype)
    (ρ₂.comp Γ.subtype)
  rw [← Γ.twistedModel_deltaForm_eq_transporterLinearMap θ (σ a) ρ₂ (c q) y β ξ]
  refine hD a _ (fun γ g u ↦ ?_) _ (fun g h₁ hσ ↦
    ρ₁.kronecker_mul_kronecker_one_mul_kronecker_eq_self (σ a) ρ₂
      (vecMulVec (Pi.single y.fst 1) β) h₁ hσ)
  rw [deltaForm_mul_right (hk := fun _ ↦ Commute.all _ _), deltaForm_mul_left,
    Matrix.GeneralLinearGroup.kroneckerDistribMulAction_smul]
  simp

end UltrametricDensity

end Subgroup
