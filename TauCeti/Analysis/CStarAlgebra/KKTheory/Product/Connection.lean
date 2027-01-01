/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Graded
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Multiplier
import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated.Frame
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Column
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Map

/-!
# Connections on interior tensor products

Let `E` be a graded right Hilbert `D`-module, `F` a Hilbert `A`-module with a left action `φ` of
`D`, and `F₂` an adjointable operator on `F`. Write `T_x : F → E ⊗_D F` for the creation operator
`y ↦ x ⊗ y`. An adjointable operator `G` on `E ⊗_D F` is an *`F₂`-connection* (Blackadar,
Definition 18.3.1) if for every homogeneous `x` of degree `∂x` both `T_x F₂ - (-1)^∂x G T_x` and
`F₂ T_x* - (-1)^∂x T_x* G` are module-compact (`isConnection_iff_even_odd`). Writing `S` for the
grading operator of `E`, the two conditions are stated for all `x` at once as compactness of
`T_x F₂ - G T_{S x}` and `F₂ T_x* - T_{S x}* G`.

Connections stand in for the operator `1 ⊗ F₂`, which is not defined on `E ⊗_D F` unless `F₂`
commutes with `φ`: `x ⊗ y ↦ x ⊗ F₂ y` does not respect the balancing `x d ⊗ y = x ⊗ φ(d) y`. An
`F₂`-connection agrees with `1 ⊗ F₂` on each `T_x` up to module-compact operators, and the
operator of a Kasparov product of two Kasparov modules over `E` and `F` is required to be an
`F₂`-connection.

Connections exist when `E` is countably generated and the graded commutators of `F₂` with `φ` are
module-compact. For a countable Parseval frame `ξ` of `E`, both
`G₀ = ∑ i, T_{ξ i} F₂ T_{S (ξ i)}*` and `G₁ = ∑ i, T_{S (ξ i)} F₂ T_{ξ i}*` are connections, and
so is their mean `(G₀ + G₁) / 2`. The mean is self-adjoint when `F₂` is, and it is odd when `F` is
graded, `φ` is graded and `F₂` is odd.

## Main declarations

* `TauCeti.InteriorTensorProduct.IsConnection`: connections, with `isConnection_iff_even_odd`
  (the conditions on homogeneous vectors), `IsConnection.add`, `IsConnection.smul`,
  `IsConnection.adjoint`, `IsConnection.of_sub_mem_compactOperator` (changing `G` by a
  module-compact operator) and `IsConnection.of_sub_mul_mem_of_mul_sub_mem` (changing `F₂` by an
  operator `K` with `K φ(d)` and `φ(d) K` module-compact for every `d`).
* `TauCeti.InteriorTensorProduct.exists_isConnection`: connections exist; they can be chosen
  self-adjoint when `F₂` is, and odd when `F₂` is odd for a grading of `F`.
* `IsConnection.rTensor_mul_sub_mul_rTensor_mem_compactOperator`: a connection graded commutes
  with `k ⊗ 1` modulo module-compact operators, for `k` module-compact.
* `IsConnection.isConnection_iff`: for complete `E` and an `F₂`-connection `G`, the
  `F₂`-connections are the operators `G'` for which `(G' - G) (k ⊗ 1)` and `(k ⊗ 1) (G' - G)` are
  module-compact for every module-compact `k` (`IsConnection.sub_mul_rTensor_mem_compactOperator`,
  `IsConnection.rTensor_mul_sub_mem_compactOperator` and
  `IsConnection.of_sub_mul_rTensor_mem_compactOperator`).

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Section 18.3.
-/

public section

open CStarModule MulOpposite Filter Topology TensorProduct
open TauCeti.AdjointableMap

namespace TauCeti.InteriorTensorProduct

variable {A D E F : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Dᵐᵒᵖ E] [CStarModule Dᵐᵒᵖ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]
  (φ : D →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-! ### Connections -/

variable {γD : StarGrading D} (S : CStarModuleGrading γD.op E)

/-- An adjointable operator `G` on `E ⊗_D F` is an **`F₂`-connection** (Blackadar, Definition
18.3.1) if `T_x F₂ - G T_{S x}` and `F₂ T_x* - T_{S x}* G` are module-compact for every `x : E`,
where `T_x` is the creation operator and `S` the grading operator of `E`. -/
structure IsConnection (F₂ : AdjointableMap A F F)
    (G : AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) : Prop where
  /-- `T_x F₂ - G T_{S x}` is module-compact. -/
  tmulLeft_comp_sub_mem_compactOperator : ∀ x : E,
    (tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x)) ∈
      compactOperator A F (InteriorTensorProduct E φ)
  /-- `F₂ T_x* - T_{S x}* G` is module-compact. -/
  comp_adjoint_tmulLeft_sub_mem_compactOperator : ∀ x : E,
    F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G ∈
      compactOperator A (InteriorTensorProduct E φ) F

variable {φ S} {F₂ F₂' : AdjointableMap A F F}
  {G G' : AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)}

/-- The conditions of Blackadar, Definition 18.3.1, on homogeneous vectors: `G` is an
`F₂`-connection if and only if `T_x F₂ - G T_x` and `F₂ T_x* - T_x* G` are module-compact for even
`x`, and `T_x F₂ + G T_x` and `F₂ T_x* + T_x* G` are module-compact for odd `x`. -/
theorem isConnection_iff_even_odd :
    IsConnection φ S F₂ G ↔
      (∀ x ∈ S.even, (tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ x) ∈
          compactOperator A F (InteriorTensorProduct E φ) ∧
        F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ x).adjoint.comp G ∈
          compactOperator A (InteriorTensorProduct E φ) F) ∧
      ∀ x ∈ S.odd, (tmulLeft φ x).comp F₂ + G.comp (tmulLeft φ x) ∈
          compactOperator A F (InteriorTensorProduct E φ) ∧
        F₂.comp (tmulLeft φ x).adjoint + (tmulLeft φ x).adjoint.comp G ∈
          compactOperator A (InteriorTensorProduct E φ) F := by
  refine ⟨fun hG ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨he, ho⟩ ↦ ?_⟩
  · have h₁ := hG.tmulLeft_comp_sub_mem_compactOperator x
    have h₂ := hG.comp_adjoint_tmulLeft_sub_mem_compactOperator x
    rw [CStarModuleGrading.mem_even.mp hx] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · have e₁ : (tmulLeft φ x).comp F₂ + G.comp (tmulLeft φ x) =
        (tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x)) :=
      AdjointableMap.ext fun y ↦ by simp [CStarModuleGrading.mem_odd.mp hx, tmulLeft_neg]
    have e₂ : F₂.comp (tmulLeft φ x).adjoint + (tmulLeft φ x).adjoint.comp G =
        F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G :=
      AdjointableMap.ext fun y ↦ by simp [CStarModuleGrading.mem_odd.mp hx, tmulLeft_neg]
    rw [e₁, e₂]
    exact ⟨hG.tmulLeft_comp_sub_mem_compactOperator x,
      hG.comp_adjoint_tmulLeft_sub_mem_compactOperator x⟩
  have hx (x : E) : tmulLeft φ x = tmulLeft φ (S.evenPart x) + tmulLeft φ (S.oddPart x) := by
    rw [← tmulLeft_add, S.evenPart_add_oddPart]
  have hSx (x : E) :
      tmulLeft φ (S x) = tmulLeft φ (S.evenPart x) - tmulLeft φ (S.oddPart x) := by
    conv_lhs => rw [← S.evenPart_add_oddPart x, map_add, S.map_evenPart, S.map_oddPart]
    rw [← tmulLeft_sub, sub_eq_add_neg]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · convert add_mem (he _ (S.evenPart_mem_even x)).1 (ho _ (S.oddPart_mem_odd x)).1 using 1
    rw [hx x, hSx x, AdjointableMap.add_comp, AdjointableMap.comp_sub]
    abel
  · convert add_mem (he _ (S.evenPart_mem_even x)).2 (ho _ (S.oddPart_mem_odd x)).2 using 1
    rw [hx x, hSx x, adjoint_add, adjoint_sub, AdjointableMap.comp_add,
      AdjointableMap.sub_comp]
    abel

namespace IsConnection

/-- A connection may be described by the two creation conditions for `(F₂, G)` and
`(F₂*, G*)`. -/
theorem of_tmulLeft_comp_sub_mem_compactOperator
    (h : ∀ x : E, (tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x)) ∈
      compactOperator A F (InteriorTensorProduct E φ))
    (h' : ∀ x : E, (tmulLeft φ x).comp F₂.adjoint - G.adjoint.comp (tmulLeft φ (S x)) ∈
      compactOperator A F (InteriorTensorProduct E φ)) :
    IsConnection φ S F₂ G :=
  ⟨h, fun x ↦ by
    simpa only [adjoint_sub, adjoint_comp, adjoint_adjoint] using
      adjoint_mem_compactOperator (h' x)⟩

/-- The adjoint of an `F₂`-connection is an `F₂*`-connection. -/
protected theorem adjoint (hG : IsConnection φ S F₂ G) :
    IsConnection φ S F₂.adjoint G.adjoint := by
  refine of_tmulLeft_comp_sub_mem_compactOperator (fun x ↦ ?_) fun x ↦ ?_
  · simpa only [adjoint_sub, adjoint_comp, adjoint_adjoint] using
      adjoint_mem_compactOperator (hG.comp_adjoint_tmulLeft_sub_mem_compactOperator x)
  · simpa only [adjoint_adjoint] using hG.tmulLeft_comp_sub_mem_compactOperator x

/-- The sum of an `F₂`-connection and an `F₂'`-connection is an `(F₂ + F₂')`-connection. -/
protected theorem add (hG : IsConnection φ S F₂ G) (hG' : IsConnection φ S F₂' G') :
    IsConnection φ S (F₂ + F₂') (G + G') := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [AdjointableMap.comp_add, AdjointableMap.add_comp, add_sub_add_comm]
    exact add_mem (hG.tmulLeft_comp_sub_mem_compactOperator x)
      (hG'.tmulLeft_comp_sub_mem_compactOperator x)
  · rw [AdjointableMap.add_comp, AdjointableMap.comp_add, add_sub_add_comm]
    exact add_mem (hG.comp_adjoint_tmulLeft_sub_mem_compactOperator x)
      (hG'.comp_adjoint_tmulLeft_sub_mem_compactOperator x)

/-- A multiple `c • G` of an `F₂`-connection is a `(c • F₂)`-connection. -/
protected theorem smul (c : ℂ) (hG : IsConnection φ S F₂ G) :
    IsConnection φ S (c • F₂) (c • G) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [AdjointableMap.comp_smul, AdjointableMap.smul_comp, ← smul_sub]
    exact Submodule.smul_mem _ c (hG.tmulLeft_comp_sub_mem_compactOperator x)
  · rw [AdjointableMap.smul_comp, AdjointableMap.comp_smul, ← smul_sub]
    exact Submodule.smul_mem _ c (hG.comp_adjoint_tmulLeft_sub_mem_compactOperator x)

/-- An operator differing from an `F₂`-connection by a module-compact operator is an
`F₂`-connection. -/
theorem of_sub_mem_compactOperator (hG : IsConnection φ S F₂ G)
    (h : G' - G ∈ compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) :
    IsConnection φ S F₂ G' := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have e : (tmulLeft φ x).comp F₂ - G'.comp (tmulLeft φ (S x)) =
        ((tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x))) -
          (G' - G).comp (tmulLeft φ (S x)) := by
      rw [AdjointableMap.sub_comp, sub_sub_sub_cancel_right]
    rw [e]
    exact sub_mem (hG.tmulLeft_comp_sub_mem_compactOperator x)
      (comp_mem_compactOperator_right h _)
  · have e : F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G' =
        (F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G) -
          (tmulLeft φ (S x)).adjoint.comp (G' - G) := by
      rw [AdjointableMap.comp_sub, sub_sub_sub_cancel_right]
    rw [e]
    exact sub_mem (hG.comp_adjoint_tmulLeft_sub_mem_compactOperator x)
      (comp_mem_compactOperator_left _ h)

/-- An `F₂`-connection is an `F₂'`-connection for every `F₂'` such that `(F₂' - F₂) φ(d)` and
`φ(d) (F₂' - F₂)` are module-compact for every `d`. -/
theorem of_sub_mul_mem_of_mul_sub_mem (hG : IsConnection φ S F₂ G)
    (h₁ : ∀ d, (F₂' - F₂) * φ d ∈ compactOperator A F F)
    (h₂ : ∀ d, φ d * (F₂' - F₂) ∈ compactOperator A F F) : IsConnection φ S F₂' G := by
  have key (x : E) : (tmulLeft φ x).comp (F₂' - F₂) ∈
      compactOperator A F (InteriorTensorProduct E φ) ∧
      (F₂' - F₂).comp (tmulLeft φ x).adjoint ∈
        compactOperator A (InteriorTensorProduct E φ) F := by
    have h₄ : (tmulLeft φ x).comp (F₂' - F₂).adjoint ∈
        compactOperator A F (InteriorTensorProduct E φ) := by
      refine tmulLeft_comp_mem_compactOperator x (F₂' - F₂).adjoint fun d ↦ ?_
      have e : (φ d).comp (F₂' - F₂).adjoint = ((F₂' - F₂) * φ (star d)).adjoint := by
        rw [← AdjointableMap.mul_def, ← star_eq_adjoint, ← star_eq_adjoint, star_mul,
          ← map_star φ, star_star]
      rw [e]
      exact adjoint_mem_compactOperator (h₁ (star d))
    refine ⟨tmulLeft_comp_mem_compactOperator x (F₂' - F₂) fun d ↦ ?_, ?_⟩
    · rw [← AdjointableMap.mul_def]
      exact h₂ d
    have h := adjoint_mem_compactOperator h₄
    rwa [adjoint_comp, adjoint_adjoint] at h
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have e : (tmulLeft φ x).comp F₂' - G.comp (tmulLeft φ (S x)) =
        ((tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x))) +
          (tmulLeft φ x).comp (F₂' - F₂) := by
      rw [AdjointableMap.comp_sub]
      abel
    rw [e]
    exact add_mem (hG.tmulLeft_comp_sub_mem_compactOperator x) (key x).1
  · have e : F₂'.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G =
        (F₂.comp (tmulLeft φ x).adjoint - (tmulLeft φ (S x)).adjoint.comp G) +
          (F₂' - F₂).comp (tmulLeft φ x).adjoint := by
      rw [AdjointableMap.sub_comp]
      abel
    rw [e]
    exact add_mem (hG.comp_adjoint_tmulLeft_sub_mem_compactOperator x) (key x).2

/-- A connection graded commutes with `k ⊗ 1` modulo module-compact operators, for every
module-compact `k`: `(k ⊗ 1) G - G (γ k ⊗ 1)` is module-compact. -/
theorem rTensor_mul_sub_mul_rTensor_mem_compactOperator [CompleteSpace E]
    (hG : IsConnection φ S F₂ G) {k : AdjointableMap Dᵐᵒᵖ E E} (hk : k ∈ compactOperator Dᵐᵒᵖ E E) :
    rTensor φ k * G - G * rTensor φ (S.operatorGrading k) ∈
      compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) := by
  let Φ : AdjointableMap Dᵐᵒᵖ E E →ₗ[ℂ]
      AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
    { toFun k := rTensor φ k * G - G * rTensor φ (S.operatorGrading k)
      map_add' k k' := by
        rw [map_add, rTensor_add, rTensor_add, add_mul, mul_add, add_sub_add_comm]
      map_smul' c k := by
        rw [map_smul, rTensor_smul, rTensor_smul, smul_mul_assoc, mul_smul_comm, smul_sub,
          RingHom.id_apply] }
  have hΦ : Continuous Φ := by
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact (continuous_rTensor.mul continuous_const).sub (continuous_const.mul
      (continuous_rTensor.comp (StarAlgEquiv.isometry S.operatorGrading).continuous))
  refine map_mem_compactOperator Φ hΦ (fun x y ↦ ?_) hk
  have h : Φ (rankOne Dᵐᵒᵖ x y) =
      (tmulLeft φ x).comp ((tmulLeft φ y).adjoint.comp G - F₂.comp (tmulLeft φ (S y)).adjoint) +
        ((tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x))).comp
          (tmulLeft φ (S y)).adjoint := by
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [CStarModuleGrading.operatorGrading_rankOne, rTensor_rankOne, rTensor_rankOne]
    refine AdjointableMap.ext fun z ↦ ?_
    simp only [sub_apply, mul_apply_eq_comp, comp_apply, add_apply, map_sub]
    abel
  rw [h]
  have h₂ := hG.comp_adjoint_tmulLeft_sub_mem_compactOperator (S y)
  rw [S.apply_apply] at h₂
  refine add_mem (comp_mem_compactOperator_left _ ?_)
    (comp_mem_compactOperator_right (hG.tmulLeft_comp_sub_mem_compactOperator x) _)
  rw [← neg_sub]
  exact neg_mem h₂

/-- Two `F₂`-connections differ by an operator which is compact after composition with `k ⊗ 1`,
for every module-compact `k`. -/
theorem sub_mul_rTensor_mem_compactOperator [CompleteSpace E] (hG : IsConnection φ S F₂ G)
    (hG' : IsConnection φ S F₂ G') {k : AdjointableMap Dᵐᵒᵖ E E}
    (hk : k ∈ compactOperator Dᵐᵒᵖ E E) :
    (G - G') * rTensor φ k ∈
      compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) := by
  let Φ : AdjointableMap Dᵐᵒᵖ E E →ₗ[ℂ]
      AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
    { toFun k := (G - G') * rTensor φ k
      map_add' k k' := by rw [rTensor_add, mul_add]
      map_smul' c k := by rw [rTensor_smul, mul_smul_comm, RingHom.id_apply] }
  have hΦ : Continuous Φ := by
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact continuous_const.mul continuous_rTensor
  refine map_mem_compactOperator Φ hΦ (fun x y ↦ ?_) hk
  have hx : (G - G').comp (tmulLeft φ x) ∈
      compactOperator A F (InteriorTensorProduct E φ) := by
    have h := sub_mem (hG'.tmulLeft_comp_sub_mem_compactOperator (S x))
      (hG.tmulLeft_comp_sub_mem_compactOperator (S x))
    rwa [S.apply_apply, sub_sub_sub_cancel_left, ← AdjointableMap.sub_comp] at h
  have e : Φ (rankOne Dᵐᵒᵖ x y) = ((G - G').comp (tmulLeft φ x)).comp
      (tmulLeft φ y).adjoint := by
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [rTensor_rankOne, AdjointableMap.mul_def, AdjointableMap.comp_assoc]
  rw [e]
  exact comp_mem_compactOperator_right hx _

/-- `(k ⊗ 1) (G - G')` is module-compact for two `F₂`-connections `G`, `G'` and every
module-compact `k`. -/
theorem rTensor_mul_sub_mem_compactOperator [CompleteSpace E] (hG : IsConnection φ S F₂ G)
    (hG' : IsConnection φ S F₂ G') {k : AdjointableMap Dᵐᵒᵖ E E}
    (hk : k ∈ compactOperator Dᵐᵒᵖ E E) :
    rTensor φ k * (G - G') ∈
      compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) := by
  have h := adjoint_mem_compactOperator
    (hG.adjoint.sub_mul_rTensor_mem_compactOperator hG'.adjoint (adjoint_mem_compactOperator hk))
  have e : rTensor φ k * (G - G') =
      ((G.adjoint - G'.adjoint) * rTensor φ k.adjoint).adjoint := by
    simp only [← star_eq_adjoint, ← rTensorStarAlgHom_apply, ← map_star, star_mul, star_sub,
      star_star]
  rw [e]
  exact h

/-- For complete `E`, an operator `H` with `H (k ⊗ 1)` module-compact for every module-compact `k`
is module-compact after composition with every `T_x`. -/
private theorem comp_tmulLeft_mem_compactOperator [CompleteSpace E]
    {H : AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)}
    (h : ∀ k ∈ compactOperator Dᵐᵒᵖ E E, H * rTensor φ k ∈
      compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ))
    (x : E) : H.comp (tmulLeft φ x) ∈ compactOperator A F (InteriorTensorProduct E φ) := by
  obtain ⟨u, rfl⟩ := exists_rankOne_self_apply_eq (A := Dᵐᵒᵖ) x
  rw [← rTensor_comp_tmulLeft (rankOne Dᵐᵒᵖ u u) u, ← AdjointableMap.comp_assoc,
    ← AdjointableMap.mul_def]
  exact comp_mem_compactOperator_right (h _ (rankOne_mem_compactOperator u u)) _

/-- Conversely, for complete `E`, an operator `G'` such that `(G' - G) (k ⊗ 1)` and
`(k ⊗ 1) (G' - G)` are module-compact for every module-compact `k` is an `F₂`-connection along
with `G`. -/
theorem of_sub_mul_rTensor_mem_compactOperator [CompleteSpace E] (hG : IsConnection φ S F₂ G)
    (h₁ : ∀ k ∈ compactOperator Dᵐᵒᵖ E E, (G' - G) * rTensor φ k ∈
      compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ))
    (h₂ : ∀ k ∈ compactOperator Dᵐᵒᵖ E E, rTensor φ k * (G' - G) ∈
      compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) :
    IsConnection φ S F₂ G' := by
  have h₂' : ∀ k ∈ compactOperator Dᵐᵒᵖ E E, (G'.adjoint - G.adjoint) * rTensor φ k ∈
      compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) := fun k hk ↦ by
    have h := adjoint_mem_compactOperator (h₂ _ (adjoint_mem_compactOperator hk))
    have e : (G'.adjoint - G.adjoint) * rTensor φ k =
        (rTensor φ k.adjoint * (G' - G)).adjoint := by
      simp only [← star_eq_adjoint, ← rTensorStarAlgHom_apply, ← map_star, star_mul, star_sub,
        star_star]
    rw [e]
    exact h
  refine of_tmulLeft_comp_sub_mem_compactOperator (fun x ↦ ?_) fun x ↦ ?_
  · have e : (tmulLeft φ x).comp F₂ - G'.comp (tmulLeft φ (S x)) =
        ((tmulLeft φ x).comp F₂ - G.comp (tmulLeft φ (S x))) -
          (G' - G).comp (tmulLeft φ (S x)) := by
      rw [AdjointableMap.sub_comp, sub_sub_sub_cancel_right]
    rw [e]
    exact sub_mem (hG.tmulLeft_comp_sub_mem_compactOperator x)
      (comp_tmulLeft_mem_compactOperator h₁ (S x))
  · have e : (tmulLeft φ x).comp F₂.adjoint - G'.adjoint.comp (tmulLeft φ (S x)) =
        ((tmulLeft φ x).comp F₂.adjoint - G.adjoint.comp (tmulLeft φ (S x))) -
          (G'.adjoint - G.adjoint).comp (tmulLeft φ (S x)) := by
      rw [AdjointableMap.sub_comp, sub_sub_sub_cancel_right]
    rw [e]
    exact sub_mem (hG.adjoint.tmulLeft_comp_sub_mem_compactOperator x)
      (comp_tmulLeft_mem_compactOperator h₂' (S x))

/-- For complete `E` and an `F₂`-connection `G`, an operator `G'` is an `F₂`-connection if and
only if `(G' - G) (k ⊗ 1)` and `(k ⊗ 1) (G' - G)` are module-compact for every module-compact
`k`. -/
theorem isConnection_iff [CompleteSpace E] (hG : IsConnection φ S F₂ G) :
    IsConnection φ S F₂ G' ↔
      (∀ k ∈ compactOperator Dᵐᵒᵖ E E, (G' - G) * rTensor φ k ∈
        compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ)) ∧
      ∀ k ∈ compactOperator Dᵐᵒᵖ E E, rTensor φ k * (G' - G) ∈
        compactOperator A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
  ⟨fun hG' ↦ ⟨fun _ hk ↦ hG'.sub_mul_rTensor_mem_compactOperator hG hk,
    fun _ hk ↦ hG'.rTensor_mul_sub_mem_compactOperator hG hk⟩,
    fun h ↦ hG.of_sub_mul_rTensor_mem_compactOperator h.1 h.2⟩

end IsConnection

/-! ### Existence of connections -/

variable (S) {ι : Type*} {ξ : ι → E}

/-- The operator `∑ i, T_i F₂ T'_i*` assembled from two families `T, T'` of adjointable maps
with `∑ i, T_i T_i* = 1`. -/
private noncomputable def frameSum (F₂ : AdjointableMap A F F)
    {T T' : ι → AdjointableMap A F (InteriorTensorProduct E φ)}
    (h : ∀ z, HasSum (fun i ↦ T i ((T i).adjoint z)) z)
    (h' : ∀ z, HasSum (fun i ↦ T' i ((T' i).adjoint z)) z) :
    AdjointableMap A (InteriorTensorProduct E φ) (InteriorTensorProduct E φ) :=
  (hilbertSum.column T h).adjoint.comp
    ((hilbertSum.ampliationStarAlgHom A ι F F₂).comp (hilbertSum.column T' h'))

omit [CompleteSpace F] in
/-- `frameSum` only depends on the two families. -/
private theorem frameSum_congr
    {T T' U U' : ι → AdjointableMap A F (InteriorTensorProduct E φ)}
    (hT : ∀ i, T i = U i) (hT' : ∀ i, T' i = U' i)
    (h : ∀ z, HasSum (fun i ↦ T i ((T i).adjoint z)) z)
    (h' : ∀ z, HasSum (fun i ↦ T' i ((T' i).adjoint z)) z)
    (k : ∀ z, HasSum (fun i ↦ U i ((U i).adjoint z)) z)
    (k' : ∀ z, HasSum (fun i ↦ U' i ((U' i).adjoint z)) z) :
    frameSum F₂ h h' = frameSum F₂ k k' := by
  obtain rfl := funext hT
  obtain rfl := funext hT'
  rfl

/-- The family `T_{S (S (ξ i))}` is the family `T_{ξ i}`. -/
private theorem hasSum_tmulLeft_grading_grading
    (h : ∀ z, HasSum (fun i ↦ (tmulLeft φ (ξ i)) ((tmulLeft φ (ξ i)).adjoint z)) z)
    (z : InteriorTensorProduct E φ) :
    HasSum (fun i ↦ (tmulLeft φ (S (S (ξ i)))) ((tmulLeft φ (S (S (ξ i)))).adjoint z)) z := by
  simpa only [S.apply_apply] using h z

/-- The coordinates of `T_{S x} y` in the column of the family `T_{S (ξ i)}`. -/
private theorem column_tmulLeft_apply
    (h : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z)
    (x : E) (y : F) (i : ι) :
    hilbertSum.column (fun i ↦ tmulLeft φ (S (ξ i))) h (tmulLeft φ (S x) y) i =
      φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x))) y := by
  rw [hilbertSum.column_apply, ← comp_apply, adjoint_tmulLeft_comp_tmulLeft, S.inner_map_map,
    StarGrading.op_apply, unop_op]

private theorem inner_sub_truncation_eq
    {V' : AdjointableMap A (InteriorTensorProduct E φ) (hilbertSum A fun _ : ι ↦ F)}
    (hcol' : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z)
    (hV' : V' = hilbertSum.column (fun i ↦ tmulLeft φ (S (ξ i))) hcol')
    (x : E) (y : F) (s : Finset ι) [DecidableEq ι]
    {w ws : hilbertSum A fun _ : ι ↦ F} (hw : w = V' (tmulLeft φ (S x) y))
    (hws : ws = ∑ i ∈ s, hilbertSum.single A (fun _ : ι ↦ F) i (w i)) :
    inner A (w - ws) (w - ws) = inner A y (φ (γD (unop (inner Dᵐᵒᵖ x
      (x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x)))) y) := by
  have hsq (d : D) : inner A (φ (γD d) y) (φ (γD d) y) =
      inner A y (φ (γD (star d * d)) y) := by
    rw [map_mul γD, map_star γD, map_mul φ, map_star φ, mul_apply_eq_comp, star_eq_adjoint,
      adjoint_inner_right]
  have hcoord (i : ι) : w i = φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x))) y := by
    rw [hw, hV', column_tmulLeft_apply]
  have hww : inner A w w = inner A y (φ (γD (unop (inner Dᵐᵒᵖ x x))) y) := by
    rw [hw, hV', hilbertSum.inner_column_column, tmulLeft_apply, inner_tmul_tmul,
      S.inner_map_map, StarGrading.op_apply, unop_op]
  have hd : unop (inner Dᵐᵒᵖ x (x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x)) =
      unop (inner Dᵐᵒᵖ x x) - ∑ i ∈ s,
        star (unop (inner Dᵐᵒᵖ (ξ i) x)) * unop (inner Dᵐᵒᵖ (ξ i) x) := by
    rw [CStarModule.inner_sub_right, inner_sum_right, unop_sub, Finset.unop_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [rankOne_apply, CStarModule.inner_smul_right, unop_mul, ← unop_star, star_inner]
  rw [hws, hilbertSum.inner_sub_sum_single_self, hww, hd]
  simp only [map_sub, map_sum, sub_apply, sum_apply, CStarModule.inner_sub_right,
    inner_sum_right]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [hcoord, hsq])

private theorem norm_sum_tmulLeft_le
    (hcol : ∀ z, HasSum (fun i ↦ (tmulLeft φ (ξ i)) ((tmulLeft φ (ξ i)).adjoint z)) z)
    (hcol' : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z)
    (x : E) (s : Finset ι) :
    ‖(frameSum F₂ hcol hcol').comp (tmulLeft φ (S x)) -
        ∑ i ∈ s, (tmulLeft φ (ξ i)).comp
          (F₂.comp (φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x)))))‖ ≤
      ‖F₂‖ * √(‖x‖ * ‖x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x‖) := by
  classical
  refine AdjointableMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  set V := hilbertSum.column (fun i ↦ tmulLeft φ (ξ i)) hcol with hV
  set V' := hilbertSum.column (fun i ↦ tmulLeft φ (S (ξ i))) hcol' with hV'
  set M := hilbertSum.ampliationStarAlgHom A ι F F₂ with hM
  set w := V' (tmulLeft φ (S x) y) with hw
  set ws := ∑ i ∈ s, hilbertSum.single A (fun _ : ι ↦ F) i (w i) with hws
  have hsplit : ((V.adjoint.comp (M.comp V')).comp (tmulLeft φ (S x)) -
        ∑ i ∈ s, (tmulLeft φ (ξ i)).comp
          (F₂.comp (φ (γD (unop (inner Dᵐᵒᵖ (ξ i) x)))))) y = V.adjoint (M (w - ws)) := by
    rw [map_sub, map_sub, hws, map_sum, map_sum, sub_apply, sum_apply]
    simp only [comp_apply, ← hw]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hM, hilbertSum.ampliationStarAlgHom_single, hV, hilbertSum.adjoint_column_single, hw,
      hV', column_tmulLeft_apply]
  have htail : ‖w - ws‖ ^ 2 ≤
      ‖x‖ * ‖x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x‖ * ‖y‖ ^ 2 := by
    set d := unop (inner Dᵐᵒᵖ x (x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x)) with hd
    have h : inner A (w - ws) (w - ws) = inner A y (φ (γD d) y) :=
      inner_sub_truncation_eq S hcol' hV' x y s hw hws
    rw [norm_sq_eq A (x := w - ws), h]
    have h₁ : ‖φ (γD d)‖ ≤ ‖x‖ * ‖x - ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x‖ := by
      refine (NonUnitalStarAlgHom.norm_apply_le φ _).trans ?_
      rw [← StarGrading.coe_toStarAlgEquiv, StarAlgEquiv.norm_map, hd, norm_unop]
      exact norm_inner_le (A := Dᵐᵒᵖ) E
    refine (norm_inner_le (A := A) F).trans ?_
    refine (mul_le_mul_of_nonneg_left (((φ (γD d)).toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
    ring
  rw [frameSum, ← hV, ← hV', ← hM, hsplit]
  refine (hilbertSum.norm_adjoint_column_apply_le _ hcol _).trans
    ((M.toContinuousLinearMap.le_opNorm _).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
  · rw [hM, hilbertSum.ampliationStarAlgHom_apply]
    exact hilbertSum.norm_map_le _ (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le htail

omit [CompleteSpace F] in
private theorem adjoint_frameSum
    {T T' : ι → AdjointableMap A F (InteriorTensorProduct E φ)}
    (h : ∀ z, HasSum (fun i ↦ T i ((T i).adjoint z)) z)
    (h' : ∀ z, HasSum (fun i ↦ T' i ((T' i).adjoint z)) z) :
    (frameSum F₂ h h').adjoint = frameSum F₂.adjoint h' h := by
  have hM := map_star (hilbertSum.ampliationStarAlgHom A ι F) F₂
  rw [star_eq_adjoint, star_eq_adjoint] at hM
  refine AdjointableMap.ext fun z ↦ ?_
  simp only [frameSum, adjoint_comp, adjoint_adjoint, comp_apply, hM]

omit [CompleteSpace F] in
private theorem hasSum_frameSum (F₂ : AdjointableMap A F F)
    {T T' : ι → AdjointableMap A F (InteriorTensorProduct E φ)}
    (h : ∀ z, HasSum (fun i ↦ T i ((T i).adjoint z)) z)
    (h' : ∀ z, HasSum (fun i ↦ T' i ((T' i).adjoint z)) z) (z : InteriorTensorProduct E φ) :
    HasSum (fun i ↦ T i (F₂ ((T' i).adjoint z))) (frameSum F₂ h h' z) := by
  rw [frameSum, comp_apply, comp_apply]
  refine (hilbertSum.hasSum_adjoint_column T h
    (hilbertSum.ampliationStarAlgHom A ι F F₂ (hilbertSum.column T' h' z))).congr_fun fun i ↦ ?_
  rw [hilbertSum.ampliationStarAlgHom_apply_apply, hilbertSum.column_apply]

private theorem tmulLeft_comp_sub_frameSum_mem
    (hF : ∀ d, F₂ * φ d - φ (γD d) * F₂ ∈ compactOperator A F F)
    (hsum : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (ξ i) (ξ i) x) x)
    (hcol : ∀ z, HasSum (fun i ↦ (tmulLeft φ (ξ i)) ((tmulLeft φ (ξ i)).adjoint z)) z)
    (hcol' : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z)
    (x : E) :
    (tmulLeft φ x).comp F₂ - (frameSum F₂ hcol hcol').comp (tmulLeft φ (S x)) ∈
      compactOperator A F (InteriorTensorProduct E φ) := by
  set a : ι → D := fun i ↦ unop (inner Dᵐᵒᵖ (ξ i) x) with ha
  set y : Finset ι → E := fun s ↦ ∑ i ∈ s, rankOne Dᵐᵒᵖ (ξ i) (ξ i) x with hy
  have hylim : Tendsto y atTop (𝓝 x) := by
    simpa only [HasSum, SummationFilter.unconditional_filter, hy] using hsum x
  set P : Finset ι → AdjointableMap A F (InteriorTensorProduct E φ) := fun s ↦
    ∑ i ∈ s, (tmulLeft φ (ξ i)).comp (φ (a i) * F₂ - F₂ * φ (γD (a i))) with hP
  set Q : Finset ι → AdjointableMap A F (InteriorTensorProduct E φ) := fun s ↦
    ∑ i ∈ s, (tmulLeft φ (ξ i)).comp (F₂.comp (φ (γD (a i)))) with hQ
  have hPmem (s : Finset ι) : P s ∈ compactOperator A F (InteriorTensorProduct E φ) := by
    refine sum_mem fun i _ ↦ comp_mem_compactOperator_left _ ?_
    have h := neg_mem (hF (γD (a i)))
    rwa [γD.apply_apply, neg_sub] at h
  have hPeq (s : Finset ι) : P s = (tmulLeft φ (y s)).comp F₂ - Q s := by
    have h : tmulLeft φ (y s) = ∑ i ∈ s, (tmulLeft φ (ξ i)).comp (φ (a i)) := by
      rw [hy]
      dsimp only
      rw [tmulLeft_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← tmulLeft_op_smul, ha, rankOne_apply]
      dsimp only
      rw [op_unop]
    refine AdjointableMap.ext fun z ↦ ?_
    simp only [hP, hQ, h, sum_apply, sub_apply, comp_apply, mul_apply_eq_comp, map_sub,
      Finset.sum_sub_distrib]
  have h₁ : Tendsto (fun s ↦ (tmulLeft φ (y s)).comp F₂) atTop (𝓝 ((tmulLeft φ x).comp F₂)) :=
    (((continuous_tmulLeft φ).adjointableMap_comp continuous_const).tendsto x).comp hylim
  have h₂ : Tendsto Q atTop (𝓝 ((frameSum F₂ hcol hcol').comp (tmulLeft φ (S x)))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun s ↦ ‖F₂‖ * √(‖x‖ * ‖x - y s‖)) (fun s ↦ ?_) ?_)
    · rw [norm_sub_rev]
      exact norm_sum_tmulLeft_le S hcol hcol' x s
    · have h : Tendsto (fun s ↦ ‖x - y s‖) atTop (𝓝 0) := by
        simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp hylim
      simpa using ((h.const_mul ‖x‖).sqrt).const_mul ‖F₂‖
  refine isClosed_compactOperator.mem_of_tendsto (h₁.sub h₂) (Eventually.of_forall fun s ↦ ?_)
  rw [← hPeq]
  exact hPmem s

omit [CompleteSpace F] in
private theorem adjoint_mul_sub_mem
    (hF : ∀ d, F₂ * φ d - φ (γD d) * F₂ ∈ compactOperator A F F) (d : D) :
    F₂.adjoint * φ d - φ (γD d) * F₂.adjoint ∈ compactOperator A F F := by
  have h := adjoint_mem_compactOperator (hF (γD (star d)))
  have h' : star (F₂ * φ (γD (star d)) - φ (γD (γD (star d))) * F₂) =
      -(F₂.adjoint * φ d - φ (γD d) * F₂.adjoint) := by
    rw [γD.apply_apply, star_sub, star_mul, star_mul, ← map_star φ, ← map_star φ,
      ← map_star γD, star_star, neg_sub, star_eq_adjoint]
  rw [← star_eq_adjoint, h'] at h
  simpa only [neg_neg] using neg_mem h

private theorem isConnection_frameSum
    (hF : ∀ d, F₂ * φ d - φ (γD d) * F₂ ∈ compactOperator A F F)
    (hsum : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (ξ i) (ξ i) x) x)
    (h₁ : ∀ z, HasSum (fun i ↦ (tmulLeft φ (ξ i)) ((tmulLeft φ (ξ i)).adjoint z)) z)
    (h₂ : ∀ z, HasSum (fun i ↦ (tmulLeft φ (S (ξ i))) ((tmulLeft φ (S (ξ i))).adjoint z)) z) :
    IsConnection φ S F₂ (frameSum F₂ h₁ h₂) := by
  refine IsConnection.of_tmulLeft_comp_sub_mem_compactOperator
    (fun x ↦ tmulLeft_comp_sub_frameSum_mem S hF hsum h₁ h₂ x) fun x ↦ ?_
  have h := tmulLeft_comp_sub_frameSum_mem (ξ := fun i ↦ S (ξ i)) S
    (adjoint_mul_sub_mem hF) (S.hasSum_rankOne_apply hsum) h₂
    (hasSum_tmulLeft_grading_grading S h₁) x
  have hG : frameSum F₂.adjoint h₂ (hasSum_tmulLeft_grading_grading S h₁) =
      frameSum F₂.adjoint h₂ h₁ :=
    frameSum_congr (fun _ ↦ rfl) (fun i ↦ by rw [S.apply_apply]) _ _ _ _
  rw [adjoint_frameSum, ← hG]
  exact h

private theorem grading_frameSum_grading {γA : StarGrading A} {SF : CStarModuleGrading γA F}
    (hφ' : ∀ d y, SF (φ d y) = φ (γD d) (SF y)) (hodd : F₂ ∈ SF.operatorGrading.odd)
    {η : ι → E}
    (h : ∀ z : InteriorTensorProduct E φ,
      HasSum (fun i ↦ (tmulLeft φ (η i)) ((tmulLeft φ (η i)).adjoint z)) z)
    (h' : ∀ z : InteriorTensorProduct E φ,
      HasSum (fun i ↦ (tmulLeft φ (S (η i))) ((tmulLeft φ (S (η i))).adjoint z)) z)
    (z : InteriorTensorProduct E φ) :
    grading S SF hφ' (frameSum F₂ h h' (grading S SF hφ' z)) = -frameSum F₂ h' h z := by
  have hFodd (y : F) : F₂ (SF y) = -SF (F₂ y) :=
    CStarModuleGrading.mem_odd_operatorGrading_iff.mp hodd y
  set T := grading S SF hφ'
  have h₃ := (hasSum_frameSum F₂ h h' (T z)).map T.toLinearIsometryEquiv
    T.toLinearIsometryEquiv.continuous
  rw [CStarModuleGrading.coe_toLinearIsometryEquiv] at h₃
  refine h₃.unique (((hasSum_frameSum F₂ h' h z).neg).congr_fun fun i ↦ ?_)
  rw [Function.comp_apply, adjoint_tmulLeft_grading, hFodd, map_neg, map_neg,
    tmulLeft_apply (η i), grading_tmul, ← tmulLeft_apply, SF.apply_apply, S.apply_apply]

/-- **Existence of connections.** Let `E` be a countably generated graded Hilbert module over a
graded C⋆-algebra `D`, let `φ` be a left action of `D` on a Hilbert module `F`, and let `F₂` be an
adjointable operator on `F` whose graded commutators with `φ` are module-compact. Then there is an
`F₂`-connection `G` on `E ⊗_D F`, which is self-adjoint when `F₂` is, and which is odd for the
grading of `E ⊗_D F` whenever `F` is graded, `φ` is graded and `F₂` is odd. -/
theorem exists_isConnection [CompleteSpace E] (hE : IsCountablyGenerated Dᵐᵒᵖ E)
    (hF : ∀ d, F₂ * φ d - φ (γD d) * F₂ ∈ compactOperator A F F) :
    ∃ G, IsConnection φ S F₂ G ∧ (IsSelfAdjoint F₂ → IsSelfAdjoint G) ∧
      ∀ {γA : StarGrading A} (SF : CStarModuleGrading γA F)
        (hφ' : ∀ d y, SF (φ d y) = φ (γD d) (SF y)),
        F₂ ∈ SF.operatorGrading.odd → G ∈ (grading S SF hφ').operatorGrading.odd := by
  obtain ⟨ξ, -, hsum⟩ := hE.exists_hasSum_rankOne_self
  have hsum' := S.hasSum_rankOne_apply hsum
  have hcol (η : ℕ → E)
      (hs : ∀ x, HasSum (fun i ↦ rankOne Dᵐᵒᵖ (η i) (η i) x) x)
      (z : InteriorTensorProduct E φ) :
      HasSum (fun i ↦ (tmulLeft φ (η i)) ((tmulLeft φ (η i)).adjoint z)) z :=
    (hasSum_rTensor_rankOne_apply hs z).congr_fun fun i ↦ by
      rw [rTensor_rankOne, comp_apply]
  have h₁ := hcol ξ hsum
  have h₂ := hcol (fun i ↦ S (ξ i)) hsum'
  have h₁' := hasSum_tmulLeft_grading_grading S h₁
  set G₀ := frameSum F₂ h₁ h₂ with hG₀
  set G₁ := frameSum F₂ h₂ h₁ with hG₁
  have hG₀' : frameSum F₂ h₁' h₂ = G₀ :=
    frameSum_congr (fun i ↦ by rw [S.apply_apply]) (fun _ ↦ rfl) _ _ _ _
  have hG₁' : frameSum F₂ h₂ h₁' = G₁ :=
    frameSum_congr (fun _ ↦ rfl) (fun i ↦ by rw [S.apply_apply]) _ _ _ _
  have hG₀c : IsConnection φ S F₂ G₀ := isConnection_frameSum S hF hsum h₁ h₂
  have hG₁c : IsConnection φ S F₂ G₁ := by
    rw [← hG₁']
    exact isConnection_frameSum (ξ := fun i ↦ S (ξ i)) S hF hsum' h₂ h₁'
  have hmean : IsConnection φ S F₂ ((2⁻¹ : ℂ) • (G₀ + G₁)) := by
    have h := (hG₀c.add hG₁c).smul (2⁻¹ : ℂ)
    rwa [← two_smul ℂ F₂, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      one_smul] at h
  refine ⟨(2⁻¹ : ℂ) • (G₀ + G₁), hmean, fun hsa ↦ ?_, fun SF hφ' hodd ↦ ?_⟩
  · have hsa' : F₂.adjoint = F₂ := by rw [← star_eq_adjoint, hsa.star_eq]
    have h : G₀.adjoint = G₁ := by rw [hG₀, hG₁, adjoint_frameSum, hsa']
    rw [isSelfAdjoint_iff, star_smul, star_add, star_eq_adjoint, star_eq_adjoint, ← h,
      adjoint_adjoint, add_comm]
    simp
  · have h₀ := grading_frameSum_grading S hφ' hodd h₁ h₂
    have h₀' := grading_frameSum_grading S hφ' hodd h₂ h₁'
    rw [hG₀', hG₁'] at h₀'
    refine CStarModuleGrading.mem_odd_operatorGrading_iff.mpr fun z ↦ ?_
    set T := grading S SF hφ'
    have e₀ : G₀ (T z) = -T (G₁ z) := by
      have h := congrArg T (h₀ z)
      rwa [T.apply_apply, map_neg] at h
    have e₁ : G₁ (T z) = -T (G₀ z) := by
      have h := congrArg T (h₀' z)
      rwa [T.apply_apply, map_neg] at h
    rw [smul_apply, smul_apply, add_apply, add_apply, e₀, e₁, map_smul, map_add]
    module

end TauCeti.InteriorTensorProduct
