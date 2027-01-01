/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.Picard
public import TauCeti.Analysis.Sobolev.DifferentialForm.Pullback
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Cube
import TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.Transport
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry
import TauCeti.Analysis.Normed.Module.DiamFrontier
import TauCeti.Analysis.Sobolev.DifferentialForm.Endpoints
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Reduction of Picard compactness to the cube

The relative Hodge inclusion on a bounded Lipschitz domain is compact if it is compact
on the open unit cube in the same degree. Only the intermediate degrees need a model
estimate. In degree zero the first component has zero boundary values and in top degree
the starred component is a scalar Sobolev function, so scalar Rellich compactness suffices.

Following R. Picard, *An elementary proof for a compact imbedding result in generalized
electromagnetic theory*, Math. Z. 187 (1984), Chapter 3, pp. 161–162, we use bi-Lipschitz
changes of variables on the patches. Pullback commutes with the minimal differential.
The change of inner product on the middle space of the complex introduces a weight in
the adjoint, handled by `LinearPMap.CompactProperty.of_intertwining`. This avoids any
regularity assumption on the derivative of a chart beyond the Lipschitz bounds.
-/

public section

open MeasureTheory TopologicalSpace TauCeti TauCeti.PDE
open scoped NNReal

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : OpenPartialHomeomorph E E)
  {K L : ℝ≥0} (he : LipschitzOnWith K e e.source) (hi : LipschitzOnWith L e.symm e.target)
  (k : ℕ)

include he hi

private theorem compactProperty_weakExtDerivPMap₀_of_target
    (h : LinearPMap.CompactProperty
      (weakExtDerivPMap₀ volume ⟨e.target, e.open_target⟩ 2 k)
      (weakExtDerivPMap₀ volume ⟨e.target, e.open_target⟩ 2 (k + 1))
      (ContinuousLinearMap.id ℝ _)) :
    LinearPMap.CompactProperty
      (weakExtDerivPMap₀ volume ⟨e.source, e.open_source⟩ 2 k)
      (weakExtDerivPMap₀ volume ⟨e.source, e.open_source⟩ 2 (k + 1))
      (ContinuousLinearMap.id ℝ _) := by
  refine h.of_intertwining (dense_domain_weakExtDerivPMap₀ (by simp))
    isClosed_weakExtDerivPMap₀ range_weakExtDerivPMap₀_le_ker
    (dense_domain_weakExtDerivPMap₀ (by simp)) (e.lpFormEquiv he hi 2 (k + 1))
    (e.lpFormEquiv he hi 2 k).toContinuousLinearMap
    (e.symm.lpFormEquiv hi he 2 (k + 2)).toContinuousLinearMap ?_ ?_
  · intro x
    exact (e.lpFormEquiv_mem_graph_weakExtDerivPMap₀_iff he hi (by simp)).mpr
      (LinearPMap.mem_graph _ x)
  · intro x
    rw [lpFormEquiv_symm]
    exact (e.symm.lpFormEquiv_mem_graph_weakExtDerivPMap₀_iff hi he (by simp)).mpr
      (LinearPMap.mem_graph _ x)

/-- The compactness property in degree `k + 1` of the minimal de Rham complex is invariant
under bi-Lipschitz changes of variables between open sets. -/
theorem compactProperty_weakExtDerivPMap₀_iff :
    LinearPMap.CompactProperty
      (weakExtDerivPMap₀ volume ⟨e.source, e.open_source⟩ 2 k)
      (weakExtDerivPMap₀ volume ⟨e.source, e.open_source⟩ 2 (k + 1))
      (ContinuousLinearMap.id ℝ _) ↔
    LinearPMap.CompactProperty
      (weakExtDerivPMap₀ volume ⟨e.target, e.open_target⟩ 2 k)
      (weakExtDerivPMap₀ volume ⟨e.target, e.open_target⟩ 2 (k + 1))
      (ContinuousLinearMap.id ℝ _) :=
  ⟨e.symm.compactProperty_weakExtDerivPMap₀_of_target hi he k,
    e.compactProperty_weakExtDerivPMap₀_of_target he hi k⟩

end OpenPartialHomeomorph

namespace Orientation

variable {n k l : ℕ} (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
  {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In degree zero the relative inclusion is compact on every bounded open set. -/
theorem isCompactOperator_relativeHodgeInclusion_zero
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (o.relativeHodgeInclusion Ω (Nat.zero_add n)) := by
  let P := (o.relativeHodgeSubmodule Ω (Nat.zero_add n)).toSubmodule
  let A := ContinuousLinearMap.fst ℝ (HForm0 volume Ω 0) (HForm volume Ω n) ∘L P.subtypeL
  let B := (W1p0.equivWpForm0 volume Ω 2).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := ((Covector.ofReal (EuclideanSpace ℝ (Fin n))).compLpₗᵢ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toContinuousLinearEquiv
  have h := ((W1p0.isCompactOperator_valueL (mu := volume) (p := 2) (by simp) hb).comp_clm
    (B ∘L A)).clm_comp C.toContinuousLinearMap
  have heq : ⇑(o.relativeHodgeInclusion Ω (Nat.zero_add n)) =
      C ∘ W1p0.valueL ∘ (B ∘L A) := by
    funext z
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, W1p0.valueL_apply,
      relativeHodgeInclusion_apply]
    simp only [B, C, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ← W1p.value_equivWpForm, ← W1p0.coe_equivWpForm0, LinearIsometryEquiv.apply_symm_apply]
    simp [A]
  rw [heq]
  exact h

/-- In top degree the Hodge star reduces the relative inclusion to scalar Rellich
compactness without a boundary condition. -/
theorem isCompactOperator_relativeHodgeInclusion_top
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsCompactOperator (o.relativeHodgeInclusion Ω (Nat.add_zero n)) := by
  let P := (o.relativeHodgeSubmodule Ω (Nat.add_zero n)).toSubmodule
  let A := ContinuousLinearMap.snd ℝ (HForm0 volume Ω n) (HForm volume Ω 0) ∘L P.subtypeL
  let B := (W1p.equivWpForm volume Ω 2).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := ((Covector.ofReal (EuclideanSpace ℝ (Fin n))).compLpₗᵢ 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toContinuousLinearEquiv
  let D := (o.lpFormHodgeStar (Ω := Ω) (p := 2) (Nat.add_zero n)).symm.toContinuousLinearEquiv
  have h := ((W1p.isCompactOperator_value_of_isLipschitzDomain (mu := volume) (p := 2)
    hΩ hb).comp_clm (B ∘L A)).clm_comp (D.toContinuousLinearMap ∘L C.toContinuousLinearMap)
  have heq : ⇑(o.relativeHodgeInclusion Ω (Nat.add_zero n)) =
      (D.toContinuousLinearMap ∘L C.toContinuousLinearMap) ∘ W1p.value ∘ (B ∘L A) := by
    funext z
    have hz := (o.mem_relativeHodgeSubmodule_iff (Nat.add_zero n)).mp z.property
    simp [A, B, C, D, ← LinearIsometryEquiv.compLpₗᵢ_symm, hz]
  rw [heq]
  exact h

/-- A bi-Lipschitz homeomorphism carrying one open set onto another preserves
compactness of the relative Hodge inclusion in every positive degree. -/
theorem isCompactOperator_relativeHodgeInclusion_iff_of_image_eq (hkl : k + 1 + l = n)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    {K L : ℝ≥0} (he : LipschitzOnWith K e Ω) (hi : LipschitzOnWith L e.symm U)
    (h : e '' (Ω : Set (EuclideanSpace ℝ (Fin n))) = U) :
    IsCompactOperator (o.relativeHodgeInclusion Ω hkl) ↔
      IsCompactOperator (o.relativeHodgeInclusion U hkl) := by
  rw [isCompactOperator_relativeHodgeInclusion_iff_compactProperty,
    isCompactOperator_relativeHodgeInclusion_iff_compactProperty]
  let f := e.toOpenPartialHomeomorphOfImageEq Ω Ω.isOpen U h
  exact f.compactProperty_weakExtDerivPMap₀_iff he hi k

variable (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)))
  {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **Reduction of Picard compactness to the cube.** For a bounded Lipschitz domain,
it suffices to prove compactness of the relative inclusion on the open unit cube in
the same dimension and degree. Only intermediate degrees require a cube estimate. -/
theorem isCompactOperator_relativeHodgeInclusion_of_cube (hkl : k + l = n + 1)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hQ : 0 < k → 0 < l → IsCompactOperator (o.relativeHodgeInclusion (boxDomain 0 1) hkl)) :
    IsCompactOperator (o.relativeHodgeInclusion Ω hkl) := by
  cases k with
  | zero =>
    rw [Nat.zero_add] at hkl
    subst l
    exact o.isCompactOperator_relativeHodgeInclusion_zero hb
  | succ k =>
    cases l with
    | zero =>
      rw [Nat.add_zero, Nat.succ.injEq] at hkl
      subst k
      exact o.isCompactOperator_relativeHodgeInclusion_top hΩ hb
    | succ l =>
      rcases (frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))).eq_empty_or_nonempty with
        hf | hf
      · apply o.isCompactOperator_relativeHodgeInclusion_of_cover hkl hb (fun _ : Empty ↦ ⊥)
        · simp [hb.eq_empty_of_frontier_eq_empty hf]
        · exact fun i ↦ i.elim
      obtain ⟨g, L, hL⟩ := hΩ.exists_isLipschitzDomainWith_image hb hf
      let _ : InnerProductSpace ℝ E := .ofLinearIsometry g.linearIsometryEquiv.symmInr
      have _ : FiniteDimensional ℝ E := g.linearIsometryEquiv.finiteDimensional_snd
      have hdim : Module.finrank ℝ E = n := by simp [g.linearIsometryEquiv.finrank_snd]
      let b := ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
      obtain ⟨t, U, hU, hc⟩ := hL.exists_finset_image_boxDomain_zero_one_cover
        (g.lipschitzWith.isBounded_image hb) g.symm b
      have hg : g.symm '' (g '' Ω) = (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
        g.toContinuousAffineEquiv.symm_image_image Ω
      rw [hg] at hc hU
      let V : t → Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
        fun x ↦ ⟨U x, (hU x x.property).2.1⟩
      refine o.isCompactOperator_relativeHodgeInclusion_of_cover hkl hb V ?_ fun x ↦ ?_
      · simpa only [Set.iUnion_subtype, V, Opens.coe_mk] using hc
      obtain ⟨-, -, -, -, Φ, r, -, hΦ, hi, heq⟩ := hU x x.property
      rw [Set.inter_comm] at heq
      exact (o.isCompactOperator_relativeHodgeInclusion_iff_of_image_eq hkl Φ
        hΦ.lipschitzOnWith hi.lipschitzOnWith heq).mp (hQ (by omega) (by omega))

end Orientation
