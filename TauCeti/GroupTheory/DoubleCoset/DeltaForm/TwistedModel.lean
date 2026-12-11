/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.GroupTheory.DoubleCoset.DeltaForm
public import TauCeti.Topology.UniformSpace.UniformConvergence.LinearMap

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Twisted models of equivariant forms and density of weights

Let `G` be a group with subgroups `Γ` and `K`, and let `ρ₁ : G →* GL ι₁ k` and
`ρ₂ : G →* GL ι₂ k` be matrix representations over a field `k`. For a `Γ`-equivariant function
`f : G → ι₁ × ι₂ → k` of the Kronecker product `ρ₁ ⊗ₖ ρ₂` and an intertwining matrix `M`, its
**twisted model** is `TauCeti.twistedModel ρ₁ ρ₂ M f (g, i) = (M *ᵥ ((ρ₁ g⁻¹ ⊗ₖ ρ₂ g⁻¹) *ᵥ f g)) i`.

Fix a character `θ : K →* k`, a double coset representative `c : G`, and a coordinate
`y : ι₁ × ι₂`. The **transporter operator** `TauCeti.transporterLinearMap Γ θ ρ₂ c y` sends a
function `ψ : K → k` to the sum over `γ ∈ Γ` with `k_γ = c⁻¹ * γ * g ∈ K` of the off-factor twist
`θ k_γ * (1 ⊗ₖ ρ₂ (c * k_γ)⁻¹) i y` times `ψ k_γ`. On a double coset, `twistedModel` splits into
this off-factor twist and a vector depending only on the `ρ₁`-factor and `f`; summing over double
coset representatives expresses `twistedModel ρ₁ ρ₂ 1 f` as a finite linear combination of values
of `transporterLinearMap`. When `k` is ultrametric and the off-factor twist is bounded on `K`, the
operator is bounded for the uniform norm with no stabilizer-order factor, and it carries matrix
coefficients of any representation `σ : G →* GL ι' k` to twisted models of delta forms of level
`(K, θ)` and weight `σ ⊗ₖ ρ₂`. Consequently, if the `ρ₁`-factor vectors lie in the uniform closure
of the span of matrix coefficients of a family of representations `σ α`, then the twisted model of
`f` lies in the uniform closure of the span of twisted models of `(K, θ)`-forms of weights
`σ α ⊗ₖ ρ₂`.

## Main definitions

* `TauCeti.twistedModel`: the twisted model `(g, i) ↦ (M *ᵥ ((σ g⁻¹ ⊗ₖ ρ₂ g⁻¹) *ᵥ f g)) i`.
* `TauCeti.transporterLinearMap`: the linear operator summing the off-factor twist along the
  double-coset transporter `{γ : Γ // c⁻¹ * γ * g ∈ K}`.

## Main results

* `TauCeti.kronecker_intertwine_vecMulVec`: verifies that `vecMulVec (Pi.single y₁ 1) β ⊗ₖ 1`
  intertwines `ρ₁ ⊗ₖ ρ₂` and `σ ⊗ₖ ρ₂` whenever `ρ₁ g = 1` and `σ g = 1`.
* `TauCeti.twistedModel_eq_finsum_transporterLinearMap`: expresses `twistedModel ρ₁ ρ₂ 1 f` as a
  stabilizer-weighted sum over double cosets and coordinates of `transporterLinearMap`.
* `TauCeti.norm_transporterLinearMap_apply_le`: ultrametric uniform-norm bound on
  `transporterLinearMap`.
* `TauCeti.ofFun_sum_mem_closure_span`: finite sums preserve the uniform closure of a span in
  `UniformFun`.
* `TauCeti.twistedModel_deltaForm_eq_transporterLinearMap`: `transporterLinearMap` sends a matrix
  coefficient `k ↦ β ⬝ᵥ (σ (c * k)⁻¹ *ᵥ ξ)` to the twisted model of a `deltaForm` of level
  `(K, θ)` and weight `σ ⊗ₖ ρ₂` through an explicit intertwining matrix.
* `TauCeti.ofFun_twistedModel_mem_closure_span`: density of twisted models of `(K, θ)`-forms
  whose first factor ranges over a family of representations whose matrix coefficients uniformly
  approximate the `ρ₁`-factor vectors of `f`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.transporterLinearMap`, `New.padicModel_eq_sum_transporterLinearMap`,
`New.exists_padicModel_eq_transporterLinearMap_weylRep_coeff`, and
`New.padicModel_mem_uniformClosure` in `src/Lib/GaloisRep/WeightCongruence.lean`.
-/

public section

namespace TauCeti

open Matrix Finset
open scoped Kronecker

section Algebra

variable {G k ι₁ ι₂ ι' : Type*} [Group G] [CommRing k] [Fintype ι₂] [DecidableEq ι₂]

/-- The twisted model of a function `f : G → ι' × ι₂ → k` for a Kronecker-product representation
`σ ⊗ₖ ρ₂` and an intertwining matrix `M : Matrix (ι₁ × ι₂) (ι' × ι₂) k`. -/
def twistedModel [Fintype ι'] [DecidableEq ι'] (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    (M : Matrix (ι₁ × ι₂) (ι' × ι₂) k) (f : G → ι' × ι₂ → k) :
    G × (ι₁ × ι₂) → k :=
  fun p ↦ (M *ᵥ (((σ p.fst⁻¹).val ⊗ₖ (ρ₂ p.fst⁻¹).val) *ᵥ f p.fst)) p.snd

theorem twistedModel_apply [Fintype ι'] [DecidableEq ι'] (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    (M : Matrix (ι₁ × ι₂) (ι' × ι₂) k) (f : G → ι' × ι₂ → k) (g : G) (i : ι₁ × ι₂) :
    twistedModel σ ρ₂ M f (g, i) =
      (M *ᵥ (((σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) *ᵥ f g)) i := by
  simp only [twistedModel]

/-- The linear operator summing the off-factor twist `θ k_γ * (1 ⊗ₖ ρ₂ (c * k_γ)⁻¹)` along the
double-coset transporter `{γ : Γ // c⁻¹ * γ * g ∈ K}`. -/
noncomputable def transporterLinearMap [DecidableEq ι₁] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂) :
    (K → k) →ₗ[k] (G × (ι₁ × ι₂) → k) :=
  LinearMap.pi fun p ↦
    { toFun := fun ψ ↦
        ∑ᶠ γ : {γ : Γ // c⁻¹ * γ * p.fst ∈ K},
          (if p.snd.fst = y.fst then
            θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * p.fst))⁻¹).val p.snd.snd y.snd
          else 0) * ψ ⟨_, γ.property⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        have := finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) p.fst
        simp only [Pi.add_apply, mul_add]
        exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
      map_smul' := fun a ψ ↦ by
        have := finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) p.fst
        let := Fintype.ofFinite {γ : Γ // c⁻¹ * γ * p.fst ∈ K}
        simp only [finsum_eq_sum_of_fintype, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ by ring }

theorem transporterLinearMap_apply [DecidableEq ι₁] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂)
    (ψ : K → k) (g : G) (i : ι₁ × ι₂) :
    transporterLinearMap Γ θ ρ₂ c y ψ (g, i) =
      ∑ᶠ γ : {γ : Γ // c⁻¹ * γ * g ∈ K},
        (if i.fst = y.fst then
          θ ⟨_, γ.property⟩ * (ρ₂ (c * (c⁻¹ * γ * g))⁻¹).val i.snd y.snd
        else 0) * ψ ⟨_, γ.property⟩ := by
  simp only [transporterLinearMap, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- The explicit intertwining matrix `vecMulVec (Pi.single y₁ 1) β ⊗ₖ 1` commutes with
`1 ⊗ₖ ρ₂ g` on the left and `1 ⊗ₖ ρ₂ g⁻¹` on the right. -/
theorem kronecker_intertwine_vecMulVec [Fintype ι₁] [DecidableEq ι₁] [Fintype ι'] [DecidableEq ι']
    (ρ₁ : G →* GL ι₁ k) (σ : G →* GL ι' k)
    (ρ₂ : G →* GL ι₂ k) (y₁ : ι₁) (β : ι' → k) {g : G} (h₁ : ρ₁ g = 1) (hσ : σ g = 1) :
    ((ρ₁ g).val ⊗ₖ (ρ₂ g).val) * (vecMulVec (Pi.single y₁ 1) β ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *
      ((σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) =
      vecMulVec (Pi.single y₁ 1) β ⊗ₖ (1 : Matrix ι₂ ι₂ k) := by
  have hρ₂ : (ρ₂ g).val * (ρ₂ g⁻¹).val = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₁, map_inv, hσ, inv_one,
    Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hρ₂]

/-- **Transporter image of a matrix coefficient.** Applying `transporterLinearMap` to a matrix
coefficient `k ↦ β ⬝ᵥ ((σ (c * k)⁻¹).val *ᵥ ξ)` produces the twisted model of a `deltaForm` of
level `(K, θ)` and weight `σ ⊗ₖ ρ₂` through the intertwining matrix
`vecMulVec (Pi.single y.fst 1) β ⊗ₖ 1`. -/
theorem twistedModel_deltaForm_eq_transporterLinearMap [DecidableEq ι₁] [Fintype ι']
    [DecidableEq ι'] (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (σ : G →* GL ι' k) (ρ₂ : G →* GL ι₂ k)
    [MulAction Γ (ι' × ι₂ → k)]
    (hact : ∀ (γ : Γ) (w : ι' × ι₂ → k), γ • w = ((σ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ w)
    (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂) (β ξ : ι' → k) :
    twistedModel σ ρ₂ (vecMulVec (Pi.single y.fst 1) β ⊗ₖ (1 : Matrix ι₂ ι₂ k))
        (deltaForm Γ θ c (fun p ↦ ξ p.fst * Pi.single (M := fun _ : ι₂ ↦ k) y.snd 1 p.snd)) =
      transporterLinearMap Γ θ ρ₂ c y
        (fun u ↦ β ⬝ᵥ ((σ (c * u)⁻¹).val *ᵥ ξ)) := by
  funext ⟨g, i⟩
  have hfin := finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) g
  rw [twistedModel_apply, transporterLinearMap_apply, deltaForm_def]
  let L : (ι' × ι₂ → k) →ₗ[k] k :=
    (LinearMap.proj i).comp
      ((vecMulVec (Pi.single y.fst 1) β ⊗ₖ (1 : Matrix ι₂ ι₂ k)).mulVecLin.comp
        (((σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val).mulVecLin))
  have hL_eval (w : ι' × ι₂ → k) :
      (vecMulVec (Pi.single y.fst 1) β ⊗ₖ (1 : Matrix ι₂ ι₂ k) *ᵥ
        (((σ g⁻¹).val ⊗ₖ (ρ₂ g⁻¹).val) *ᵥ w)) i = L w := rfl
  let := Fintype.ofFinite {γ : Γ // c⁻¹ * γ * g ∈ K}
  rw [hL_eval, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hcg : c * (c⁻¹ * (γ : G) * g) = (γ : G) * g := by group
  rw [map_smul, smul_eq_mul, hcg, ← hL_eval, hact γ⁻¹, Subgroup.coe_inv]
  rw [mulVec_mulVec, mulVec_mulVec, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc,
    Matrix.one_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, ← _root_.mul_inv_rev]
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply]
  by_cases hi : i.fst = y.fst
  · simp only [hi, ↓reduceIte, one_mul]
    calc θ ⟨_, γ.property⟩ *
          ∑ x : ι', ∑ x₂ : ι₂,
            ((∑ a : ι', β a * (σ ((γ : G) * g)⁻¹).val a x) *
              (ρ₂ ((γ : G) * g)⁻¹).val i.snd x₂) *
            (ξ x * if x₂ = y.snd then 1 else 0)
        = θ ⟨_, γ.property⟩ *
          ∑ x : ι', (∑ a : ι', β a * (σ ((γ : G) * g)⁻¹).val a x) *
            (ρ₂ ((γ : G) * g)⁻¹).val i.snd y.snd * ξ x := by
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = θ ⟨_, γ.property⟩ * (ρ₂ ((γ : G) * g)⁻¹).val i.snd y.snd *
          (β ⬝ᵥ ((σ ((γ : G) * g)⁻¹).val *ᵥ ξ)) := by
          simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          ring
  · simp only [hi, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]

end Algebra

section Reconstruction

variable {G k ι₁ ι₂ : Type*} [Group G] [Field k] [CharZero k]
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **Double-coset decomposition of a twisted model.** For a `Γ`-equivariant function `f` of
weight `ρ₁ ⊗ₖ ρ₂`, its twisted model `twistedModel ρ₁ ρ₂ 1 f` is the stabilizer-weighted sum over
double cosets `Γ \ G / K` and coordinates `y` of `transporterLinearMap` applied to the
`ρ₁`-factor vectors of `f`. -/
theorem twistedModel_eq_finsum_transporterLinearMap (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₁ : G →* GL ι₁ k) (ρ₂ : G →* GL ι₂ k)
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (hfin : ∀ g : G, Finite (mackeySubgroup g K Γ))
    (c : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
    (f : G → ι₁ × ι₂ → k)
    (hf : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = ((ρ₁ γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ f g) :
    twistedModel ρ₁ ρ₂ 1 f =
      ∑ᶠ q, (Nat.card (mackeySubgroup (c q) K Γ) : k)⁻¹ •
        ∑ y : ι₁ × ι₂,
          have := hfin (c q)
          transporterLinearMap Γ θ ρ₂ (c q) y
            (fun u ↦ (((ρ₁ (c q * u)⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ
              (θ u⁻¹ • f (c q * u))) y) := by
  funext ⟨g, i⟩
  rw [finsum_apply (Set.toFinite _), finsum_eq_single _ (DoubleCoset.mk Γ K g) fun q hq ↦ by
    have := hfin (c q)
    have : IsEmpty {γ : Γ // (c q)⁻¹ * γ * g ∈ K} :=
      DoubleCoset.isEmpty_inv_mul_mul_mem_of_mk_ne fun h ↦ hq ((hc q).symm.trans h.symm)
    simp [transporterLinearMap_apply, finsum_of_isEmpty]]
  set x := c (DoubleCoset.mk Γ K g)
  have hx : DoubleCoset.mk Γ K x = DoubleCoset.mk Γ K g := hc _
  have := hfin x; have := finite_inv_mul_mul_mem (s := x) (H := K) (K := Γ) g
  let := Fintype.ofFinite {γ : Γ // x⁻¹ * γ * g ∈ K}
  simp only [Pi.smul_apply, Finset.sum_apply, transporterLinearMap_apply,
    finsum_eq_sum_of_fintype, smul_eq_mul]
  rw [Finset.sum_comm]
  have hterm (γ : {γ : Γ // x⁻¹ * γ * g ∈ K}) :
      ∑ y : ι₁ × ι₂,
        (if i.fst = y.fst then
          θ ⟨_, γ.property⟩ * (ρ₂ (x * (x⁻¹ * γ * g))⁻¹).val i.snd y.snd else 0) *
        (((ρ₁ (x * (x⁻¹ * γ * g))⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ
          (θ ⟨_, γ.property⟩⁻¹ • f (x * (x⁻¹ * γ * g)))) y =
      twistedModel ρ₁ ρ₂ 1 f (g, i) := by
    have hxg : x * (x⁻¹ * (γ : G) * g) = (γ : G) * g := by group
    have hθ : θ ⟨_, γ.property⟩ * θ ⟨_, γ.property⟩⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, hxg, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    let w : ι₁ × ι₂ → k :=
      ((ρ₁ ((γ : G) * g)⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ f ((γ : G) * g)
    have hpull : ∑ y₂ : ι₂, θ ⟨_, γ.property⟩ * (ρ₂ ((γ : G) * g)⁻¹).val i.snd y₂ *
          (θ ⟨_, γ.property⟩⁻¹ * w (i.fst, y₂)) =
        (((1 : Matrix ι₁ ι₁ k) ⊗ₖ (ρ₂ ((γ : G) * g)⁻¹).val) *ᵥ w) i := by
      rw [mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [← mul_assoc, mul_right_comm (θ _), hθ, one_mul]
    rw [hpull]
    dsimp only [w]
    rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hf γ g,
      mulVec_mulVec, ← mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul,
      ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right, twistedModel_apply, Matrix.one_mulVec]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, natCard_inv_mul_mul_mem hx]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

end Reconstruction

section ClosureSum

/-- A finite sum of functions in the uniform closure of a span lies in that uniform closure. -/
theorem ofFun_sum_mem_closure_span {k X E ι : Type*} [Semiring k] [SeminormedAddCommGroup E]
    [Module k E] {D : Set (X → E)} (s : Finset ι) (F : ι → X → E)
    (hF : ∀ i ∈ s, UniformFun.ofFun (F i) ∈
      closure (UniformFun.ofFun '' (Submodule.span k D : Set (X → E)))) :
    UniformFun.ofFun (∑ i ∈ s, F i) ∈
      closure (UniformFun.ofFun '' (Submodule.span k D : Set (X → E))) := by
  classical
  induction s using Finset.induction with
  | empty => exact subset_closure ⟨0, Submodule.zero_mem _, rfl⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' := hF a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [mem_closure_iff_nhds_basis (UniformFun.hasBasis_nhds_of_basis _ _ _
      Metric.uniformity_basis_dist_le)] at ha' hs' ⊢
    intro ε hε
    obtain ⟨_, ⟨ψ₁, hψ₁, rfl⟩, h₁⟩ := ha' (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨ψ₂, hψ₂, rfl⟩, h₂⟩ := hs' (ε / 2) (half_pos hε)
    refine ⟨_, ⟨ψ₁ + ψ₂, Submodule.add_mem _ hψ₁ hψ₂, rfl⟩, fun x ↦ ?_⟩
    simp only [UniformFun.gen, Set.mem_ofPred_eq, UniformFun.toFun_ofFun, dist_eq_norm,
      Pi.add_apply] at h₁ h₂ ⊢
    calc ‖F a x + (∑ i ∈ s, F i) x - (ψ₁ x + ψ₂ x)‖
        = ‖(F a x - ψ₁ x) + ((∑ i ∈ s, F i) x - ψ₂ x)‖ := by abel_nf
      _ ≤ ‖F a x - ψ₁ x‖ + ‖(∑ i ∈ s, F i) x - ψ₂ x‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (h₁ x) (h₂ x)
      _ = ε := add_halves ε

end ClosureSum

section UltrametricDensity

variable {G k ι₁ ι₂ : Type*} [Group G] [NormedField k] [IsUltrametricDist k]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- **Ultrametric bound on `transporterLinearMap`.** If every entry of the off-factor twist
`θ u * (ρ₂ (c * u)⁻¹) i₂ y₂` has norm at most `B` for `u ∈ K`, then `transporterLinearMap`
multiplies uniform bounds by at most `B`, with no stabilizer-order factor. -/
theorem norm_transporterLinearMap_apply_le (Γ : Subgroup G) {K : Subgroup G}
    (θ : K →* k) (ρ₂ : G →* GL ι₂ k) (c : G) [Finite (mackeySubgroup c K Γ)] (y : ι₁ × ι₂)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (u : K) (i₂ : ι₂), ‖θ u * (ρ₂ (c * u)⁻¹).val i₂ y.snd‖ ≤ B)
    {ψ : K → k} {δ : ℝ} (hδ : 0 ≤ δ) (hψ : ∀ u : K, ‖ψ u‖ ≤ δ) (p : G × (ι₁ × ι₂)) :
    ‖transporterLinearMap Γ θ ρ₂ c y ψ p‖ ≤ B * δ := by
  have := finite_inv_mul_mul_mem (s := c) (H := K) (K := Γ) p.fst
  let := Fintype.ofFinite {γ : Γ // c⁻¹ * γ * p.fst ∈ K}
  rw [transporterLinearMap_apply, finsum_eq_sum_of_fintype]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hB hδ) fun γ _ ↦ ?_
  rw [norm_mul]
  by_cases hi : p.snd.fst = y.fst
  · simp only [hi, ↓reduceIte]
    exact mul_le_mul (hbound ⟨_, γ.property⟩ p.snd.snd) (hψ _) (norm_nonneg _) hB
  · simp only [hi, ↓reduceIte, norm_zero, zero_mul]
    exact mul_nonneg hB hδ

/-- **Density of twisted models of character-level forms.** Suppose `G` has finitely many
double cosets `Γ \ G / K` with finite stabilizers, `f` is a `Γ`-equivariant function of weight
`ρ₁ ⊗ₖ ρ₂`, and `D` is a set of functions whose `k`-span contains the twisted model of every
`(K, θ)`-form of weight `σ α ⊗ₖ ρ₂` (for an admissible family of representations `σ α`) through
every matrix intertwining `ρ₁ ⊗ₖ ρ₂` and `σ α ⊗ₖ ρ₂` on `{g | ρ₁ g = 1 ∧ σ α g = 1}`. If on
each double coset representative `c q`, the off-factor twist is uniformly bounded on `K` and each
coordinate of the `ρ₁`-factor vector of `f` lies in the uniform closure of the span of matrix
coefficients of the `σ α`, then `twistedModel ρ₁ ρ₂ 1 f` lies in the uniform closure of the span
of `D`. -/
theorem ofFun_twistedModel_mem_closure_span [Fintype ι₁] [CharZero k] (Γ : Subgroup G)
    {K : Subgroup G} (θ : K →* k) (ρ₁ : G →* GL ι₁ k) (ρ₂ : G →* GL ι₂ k)
    [Finite (DoubleCoset.Quotient (Γ : Set G) K)]
    (hfin : ∀ g : G, Finite (mackeySubgroup g K Γ))
    (c : DoubleCoset.Quotient (Γ : Set G) K → G)
    (hc : ∀ q, DoubleCoset.mk Γ K (c q) = q)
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
        twistedModel (σ a) ρ₂ M φ ∈ Submodule.span k D)
    (hbound : ∀ q, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : K) (i₂ y₂ : ι₂), ‖θ u * (ρ₂ (c q * u)⁻¹).val i₂ y₂‖ ≤ B)
    (happrox : ∀ q (y : ι₁ × ι₂),
      UniformFun.ofFun (fun u : K ↦
        (((ρ₁ (c q * u)⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ (θ u⁻¹ • f (c q * u))) y) ∈
        closure (UniformFun.ofFun '' (Submodule.span k
          {ψ : K → k | ∃ (a : α) (β ξ : ι' a → k),
            ψ = fun u : K ↦ β ⬝ᵥ ((σ a (c q * u)⁻¹).val *ᵥ ξ)} : Set (K → k)))) :
    UniformFun.ofFun (twistedModel ρ₁ ρ₂ 1 f) ∈
      closure (UniformFun.ofFun '' (Submodule.span k D : Set (G × (ι₁ × ι₂) → k))) := by
  let := Fintype.ofFinite (DoubleCoset.Quotient (Γ : Set G) K)
  rw [twistedModel_eq_finsum_transporterLinearMap Γ θ ρ₁ ρ₂ hfin c hc f hf,
    finsum_eq_sum_of_fintype]
  refine ofFun_sum_mem_closure_span univ _ fun q _ ↦ ?_
  have := hfin (c q)
  obtain ⟨B, hB, hBq⟩ := hbound q
  set r : k := (Nat.card (mackeySubgroup (c q) K Γ) : k)⁻¹
  have hsmul : UniformFun.ofFun ((r • LinearMap.id (R := k) (M := G × (ι₁ × ι₂) → k))
      (∑ y : ι₁ × ι₂, transporterLinearMap Γ θ ρ₂ (c q) y
        (fun u ↦ (((ρ₁ (c q * u)⁻¹).val ⊗ₖ (1 : Matrix ι₂ ι₂ k)) *ᵥ
          (θ u⁻¹ • f (c q * u))) y))) ∈
      closure (UniformFun.ofFun '' (Submodule.span k D : Set (G × (ι₁ × ι₂) → k))) := by
    refine LinearMap.ofFun_mem_closure_span_of_bound
      (r • LinearMap.id (R := k) (M := G × (ι₁ × ι₂) → k)) (C := ‖r‖)
      (fun φ δ _ hφ z ↦ by
        simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hφ z) (norm_nonneg _))
      (fun φ hφ ↦ by
        simp only [LinearMap.smul_apply, LinearMap.id_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hφ)) ?_
    refine ofFun_sum_mem_closure_span univ _ fun y _ ↦ ?_
    refine LinearMap.ofFun_mem_closure_span_of_bound
      (transporterLinearMap Γ θ ρ₂ (c q) y) (C := B)
      (fun ψ δ hδ hψ z ↦ norm_transporterLinearMap_apply_le Γ θ ρ₂ (c q) y hB
        (fun u i₂ ↦ hBq u i₂ y.snd) hδ.le hψ z)
      ?_ (happrox q y)
    rintro _ ⟨a, β, ξ, rfl⟩
    let : DistribMulAction Γ (ι' a × ι₂ → k) :=
      { smul := fun γ w ↦ ((σ a γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ w
        one_smul := fun w ↦ by
          simp only [HSMul.hSMul, SMul.smul, OneMemClass.coe_one, map_one, Units.val_one,
            one_kronecker_one, Matrix.one_mulVec]
        mul_smul := fun u v w ↦ by
          simp only [HSMul.hSMul, SMul.smul, Subgroup.coe_mul, map_mul, Units.val_mul,
            ← mul_kronecker_mul, mulVec_mulVec]
        smul_zero := fun γ ↦ mulVec_zero _
        smul_add := fun γ w₁ w₂ ↦ mulVec_add _ w₁ w₂ }
    have hact (γ : Γ) (w : ι' a × ι₂ → k) : γ • w = ((σ a γ).val ⊗ₖ (ρ₂ γ).val) *ᵥ w := rfl
    have : SMulCommClass k Γ (ι' a × ι₂ → k) :=
      ⟨fun s γ w ↦ by rw [hact, hact, mulVec_smul]⟩
    rw [← twistedModel_deltaForm_eq_transporterLinearMap Γ θ (σ a) ρ₂ hact (c q) y β ξ]
    refine hD a _ (fun γ g u ↦ ?_) _ (fun g h₁ hσ ↦
      kronecker_intertwine_vecMulVec ρ₁ (σ a) ρ₂ y.fst β h₁ hσ)
    rw [deltaForm_mul_right (hk := fun _ ↦ Commute.all _ _), deltaForm_mul_left, hact]
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using hsmul

end UltrametricDensity

end TauCeti
