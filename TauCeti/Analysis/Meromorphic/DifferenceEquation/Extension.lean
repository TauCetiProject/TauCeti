/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.EndpointCharts
public import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
public import TauCeti.Data.Matrix.Basic
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Dilation
import TauCeti.Order.Filter.Germ.Matrix

/-!
# Meromorphic extension of local horizontal q-difference maps

For `0 < ‖q‖ < 1`, local germ solutions at `0` to `H₀(z) = L(z) H₀(qz) R(z)` extend uniquely to
meromorphic maps on `ℂ` (`existsUnique_map_germAtZero_eq_and_eq_mul_map_rescalePlane_mul`),
yielding unique extensions of
local horizontal maps from `0` to `ℂ` (`extendHorizontalFromZero`) and from `∞` to `ℙ¹ \ {0}`
(`extendHorizontalFromInfty`), compatibility with identities, compositions, inverses, and
rational specializations and rational gluing
(`existsUnique_ratFunc_of_extendHorizontal_restrict_eq`).

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. **16** (2007), §4, Lemma 4.2 and Theorem 4.3.
* J. Sauloy, *Galois theory of Fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Supér. **36**
  (2003), §§1.1–1.2.
-/

public noncomputable section

open Filter Matrix OnePoint Set Topology

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### Horizontal equations on germs and dilation -/

private theorem exists_germ_representative {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} (L : Matrix κ κ (MeromorphicFunction ℂ)) (R : Matrix ι ι (MeromorphicFunction ℂ))
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀ = L.map germAtZero * H₀.map (meromorphicGerms.rescale q) *
      R.map germAtZero) :
    ∃ (f₀ : ℂ → Matrix κ ι ℂ) (hf₀ : ∀ i j, _root_.MeromorphicAt (fun z ↦ f₀ z i j) 0),
      (∀ i j, meromorphicGerms.mk (fun z ↦ f₀ z i j) (hf₀ i j) = H₀ i j) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), ∀ i j, _root_.MeromorphicAt (fun w ↦ f₀ w i j) z) ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ),
        f₀ z = L.map (fun f ↦ f.finitePart z) * f₀ ((q : ℂ) * z) *
          R.map (fun f ↦ f.finitePart z)) := by
  -- Choose a meromorphic representative of each entry.
  let f₀ : ℂ → Matrix κ ι ℂ := fun z i j ↦ (meromorphicGerms.exists_mk (H₀ i j)).choose z
  have hf₀ : ∀ i j, _root_.MeromorphicAt (fun z ↦ f₀ z i j) 0 := fun i j ↦
    (meromorphicGerms.exists_mk (H₀ i j)).choose_spec.choose
  have hmk : ∀ i j, meromorphicGerms.mk (fun z ↦ f₀ z i j) (hf₀ i j) = H₀ i j := fun i j ↦
    (meromorphicGerms.exists_mk (H₀ i j)).choose_spec.choose_spec
  -- Transport the equation to germs of the products of representatives.
  let coeGerm := Germ.coeRingHom (𝓝[≠] (0 : ℂ)) (R := ℂ)
  let coeSub := (meromorphicGerms ℂ 0).subtype
  let l := L.map finitePart
  let r := R.map finitePart
  let f := Matrix.of fun i j z ↦ f₀ z i j
  let fq := Matrix.of fun i j z ↦ f₀ ((q : ℂ) * z) i j
  have hL : (L.map germAtZero).map coeSub = l.map coeGerm := by
    ext i j
    simp [l, coeSub, coeGerm, germAtZero_apply]
  have hR : (R.map germAtZero).map coeSub = r.map coeGerm := by
    ext i j
    simp [r, coeSub, coeGerm, germAtZero_apply]
  have hF : H₀.map coeSub = f.map coeGerm := by
    ext i j
    simp [f, coeSub, coeGerm, ← hmk i j]
  have hFq : (H₀.map (meromorphicGerms.rescale q)).map coeSub = fq.map coeGerm := by
    ext i j
    simp [fq, coeSub, coeGerm, ← hmk i j, meromorphicGerms.rescale_mk]
  have heq := congrArg (Matrix.map · coeSub) hH₀
  rw [Matrix.map_mul, Matrix.map_mul, hL, hR, hF, hFq, ← Matrix.map_mul, ← Matrix.map_mul] at heq
  -- Finiteness lets all entries share one punctured neighbourhood.
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun w ↦ f₀ w i j) z :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hf₀ i j).eventually_analyticAt
  refine ⟨f₀, hf₀, hmk, ?_, ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.1 hnear] with z hz i j
    rcases eq_or_ne z 0 with rfl | hz0
    exacts [hf₀ i j, (hz hz0 i j).meromorphicAt]
  · filter_upwards [Matrix.eventually_map_evalRingHom_eq_of_map_coeRingHom_eq f (l * fq * r) heq]
      with z hz
    rw [Matrix.map_mul, Matrix.map_mul] at hz
    exact hz

/-! ### Global meromorphic continuation on `ℂ` -/

/-- A local germ solution `H₀` at `0` to `H₀(z) = L(z) H₀(qz) R(z)` with `0 < ‖q‖ < 1` extends
uniquely to a matrix `H` of meromorphic functions on `ℂ` satisfying `H = L * (σ_q H) * R`. -/
theorem existsUnique_map_germAtZero_eq_and_eq_mul_map_rescalePlane_mul
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (L : Matrix κ κ (MeromorphicFunction ℂ)) (R : Matrix ι ι (MeromorphicFunction ℂ))
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀ = L.map germAtZero * H₀.map (meromorphicGerms.rescale q) * R.map germAtZero) :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧ H = L * H.map (rescalePlane q) * R := by
  obtain ⟨f₀, _, hmk, hf₀, heq⟩ := exists_germ_representative L R H₀ hH₀
  obtain ⟨f, hf, hf_mero⟩ :=
    exists_meromorphicAt_extension_of_eq_mul_comp_mul hq
    (fun z i j ↦ meromorphicAt_iff_meromorphicAt.1 ((L i j).meromorphicAt_finitePart z))
    (fun z i j ↦ meromorphicAt_iff_meromorphicAt.1 ((R i j).meromorphicAt_finitePart z)) hf₀ heq
  let H : Matrix κ ι (MeromorphicFunction ℂ) :=
    Matrix.of fun i j ↦ ofMeromorphic fun z ↦ meromorphicAt_iff_meromorphicAt.2 (hf_mero z i j)
  have hH_germ : H.map germAtZero = H₀ := Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, H, Matrix.of_apply]
    rw [germAtZero_ofMeromorphic (fun w ↦ f w i j) (fun z ↦ hf_mero z i j),
      ← hmk i j, meromorphicGerms.mk_eq_mk_iff]
    exact (hf.filter_mono nhdsWithin_le_nhds).mono fun _ hw ↦ congrArg (fun M ↦ M i j) hw
  have hH_eq : H = L * H.map (rescalePlane q) * R := by
    rw [← (Matrix.map_injective (f := germAtZero) germAtZero.toRingHom.injective).eq_iff,
      Matrix.map_mul, Matrix.map_mul, Matrix.map_comm H (germAtZero_rescalePlane q),
      hH_germ, ← hH₀]
  exact ⟨H, ⟨hH_germ, hH_eq⟩, fun H' ⟨hH'₀, _⟩ ↦
    Matrix.map_injective germAtZero.toRingHom.injective (hH'₀.trans hH_germ.symm)⟩

/-- Restricting rational coefficients to the plane preserves the horizontal equation at zero. -/
theorem map_rescale_mul_map_restrictRatFuncPlane_map_germAtZero_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} {A : Matrix ι ι (RatFunc ℂ)} {B : Matrix κ κ (RatFunc ℂ)}
    {H : Matrix κ ι (meromorphicGerms ℂ 0)}
    (h : H.map (meromorphicGerms.rescale q) * A.map (meromorphicGerms.ofRatFunc 0) =
      B.map (meromorphicGerms.ofRatFunc 0) * H) :
    H.map (meromorphicGerms.rescale q) * (A.map restrictRatFuncPlane).map germAtZero =
      (B.map restrictRatFuncPlane).map germAtZero * H := by
  rwa [Matrix.map_map, Matrix.map_map, ← AlgHom.coe_comp, germAtZero_comp_restrictRatFuncPlane]

/-- Restricting rational coefficients to the complement of zero preserves the horizontal equation
at infinity. -/
theorem map_rescale_mul_map_restrictRatFuncComplZero_map_germAtInfty_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} {A : Matrix ι ι (RatFunc ℂ)} {B : Matrix κ κ (RatFunc ℂ)}
    {H : Matrix κ ι (meromorphicGerms ℂ 0)}
    (h : H.map (meromorphicGerms.rescale q⁻¹) * A.map meromorphicGerms.ofRatFuncAtInfty =
      B.map meromorphicGerms.ofRatFuncAtInfty * H) :
    H.map (meromorphicGerms.rescale q⁻¹) * (A.map restrictRatFuncComplZero).map germAtInfty =
      (B.map restrictRatFuncComplZero).map germAtInfty * H := by
  rwa [Matrix.map_map, Matrix.map_map, ← AlgHom.coe_comp,
    germAtInfty_comp_restrictRatFuncComplZero]

/-! ### Horizontal extension from `0` to `ℂ` -/

section HorizontalPlane

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
include hq

section Core

variable [DecidableEq κ] (A : Matrix ι ι (MeromorphicFunction ℂ))
  (B : Matrix κ κ (MeromorphicFunction ℂ)) (hB : IsUnit B.det)
  (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
  (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀)
include hB hH₀

/-- A local horizontal meromorphic map at `0` from `A` to `B` (with `B` invertible over
`MeromorphicFunction ℂ`) extends uniquely to a meromorphic horizontal map on `ℂ`. -/
theorem existsUnique_horizontalOnPlane_of_map_germAtZero :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧ H.map (rescalePlane q) * A = B * H := by
  have hB₀ := (Matrix.isUnit_det_map_iff germAtZero B).2 hB
  have hH₀' : H₀ =
      B⁻¹.map germAtZero * H₀.map (meromorphicGerms.rescale q) * A.map germAtZero := by
    rw [Matrix.map_nonsing_inv, Matrix.mul_assoc, hH₀, Matrix.nonsing_inv_mul_cancel_left _ _ hB₀]
  obtain ⟨H, ⟨h1, h2⟩, huniq⟩ :=
    existsUnique_map_germAtZero_eq_and_eq_mul_map_rescalePlane_mul hq B⁻¹ A H₀ hH₀'
  refine ⟨H, ⟨h1, ?_⟩, fun H' ⟨h'1, h'2⟩ ↦ huniq H' ⟨h'1, ?_⟩⟩
  · conv_rhs => rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left B _ hB]
  · symm
    rw [Matrix.mul_assoc, h'2, Matrix.nonsing_inv_mul_cancel_left B _ hB]

/-- The unique meromorphic horizontal extension on `ℂ` of a local horizontal map `H₀` at `0`. -/
def extendHorizontalFromZero : Matrix κ ι (MeromorphicFunction ℂ) :=
  (existsUnique_horizontalOnPlane_of_map_germAtZero hq A B hB H₀ hH₀).exists.choose

@[simp]
theorem map_germAtZero_extendHorizontalFromZero :
    (extendHorizontalFromZero hq A B hB H₀ hH₀).map germAtZero = H₀ :=
  (existsUnique_horizontalOnPlane_of_map_germAtZero hq A B hB H₀ hH₀).exists.choose_spec.1

/-- The extension from zero satisfies the horizontal equation on the plane. -/
theorem map_rescalePlane_extendHorizontalFromZero_mul :
    (extendHorizontalFromZero hq A B hB H₀ hH₀).map (rescalePlane q) * A =
      B * extendHorizontalFromZero hq A B hB H₀ hH₀ :=
  (existsUnique_horizontalOnPlane_of_map_germAtZero hq A B hB H₀ hH₀).exists.choose_spec.2

/-- The extension satisfies `H(z) = B(z)⁻¹ H(qz) A(z)`, continuing it outward from zero. -/
theorem extendHorizontalFromZero_eq_inv_mul :
    extendHorizontalFromZero hq A B hB H₀ hH₀ =
      B⁻¹ * (extendHorizontalFromZero hq A B hB H₀ hH₀).map (rescalePlane q) * A := by
  rw [Matrix.mul_assoc, map_rescalePlane_extendHorizontalFromZero_mul,
    Matrix.nonsing_inv_mul_cancel_left B _ hB]

end Core

/-- Any matrix of meromorphic functions on `ℂ` with germ `H₀` at zero equals the horizontal
extension of `H₀`. -/
theorem eq_extendHorizontalFromZero_of_map_germAtZero [DecidableEq κ]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} {B : Matrix κ κ (MeromorphicFunction ℂ)}
    (hB : IsUnit B.det) {H₀ : Matrix κ ι (meromorphicGerms ℂ 0)}
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀)
    {H : Matrix κ ι (MeromorphicFunction ℂ)}
    (hH : H.map germAtZero = H₀) :
    H = extendHorizontalFromZero hq A B hB H₀ hH₀ :=
  Matrix.map_injective germAtZero.toRingHom.injective
    (hH.trans (map_germAtZero_extendHorizontalFromZero hq A B hB H₀ hH₀).symm)

/-- The meromorphic extension from zero of the identity horizontal map is the identity. -/
@[simp]
theorem extendHorizontalFromZero_one [DecidableEq ι]
    (A : Matrix ι ι (MeromorphicFunction ℂ)) (hA : IsUnit A.det) :
    extendHorizontalFromZero hq A A hA 1 (by simp [Matrix.map_one]) = 1 :=
  (eq_extendHorizontalFromZero_of_map_germAtZero hq hA (by simp [Matrix.map_one])
    (Matrix.map_one _ (map_zero _) (map_one _))).symm

/-- The extension from zero of a composite of horizontal maps is the composite of their
extensions. -/
theorem extendHorizontalFromZero_mul [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} {B : Matrix κ κ (MeromorphicFunction ℂ)}
    {C : Matrix μ μ (MeromorphicFunction ℂ)} (hB : IsUnit B.det) (hC : IsUnit C.det)
    {H₁ : Matrix κ ι (meromorphicGerms ℂ 0)} {H₂ : Matrix μ κ (meromorphicGerms ℂ 0)}
    (h₁ : H₁.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₁)
    (h₂ : H₂.map (meromorphicGerms.rescale q) * B.map germAtZero = C.map germAtZero * H₂) :
    extendHorizontalFromZero hq A C hC (H₂ * H₁)
        (Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq (meromorphicGerms.rescale q) h₁ h₂) =
      extendHorizontalFromZero hq B C hC H₂ h₂ * extendHorizontalFromZero hq A B hB H₁ h₁ :=
  (eq_extendHorizontalFromZero_of_map_germAtZero hq hC _
    (by rw [Matrix.map_mul, map_germAtZero_extendHorizontalFromZero,
      map_germAtZero_extendHorizontalFromZero])).symm

/-- The meromorphic extension from zero is invertible exactly when its germ there is invertible. -/
theorem isUnit_det_extendHorizontalFromZero_iff [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction ℂ)} (hB : IsUnit B.det)
    {H₀ : Matrix ι ι (meromorphicGerms ℂ 0)}
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀) :
    IsUnit (extendHorizontalFromZero hq A B hB H₀ hH₀).det ↔ IsUnit H₀.det := by
  rw [← Matrix.isUnit_det_map_iff germAtZero, map_germAtZero_extendHorizontalFromZero]

/-- For invertible systems and a horizontal germ at zero, extending the nonsingular inverse germ
gives the nonsingular inverse of the extension (both sides are `0` when singular). -/
theorem extendHorizontalFromZero_inv [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {H₀ : Matrix ι ι (meromorphicGerms ℂ 0)}
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀) :
    extendHorizontalFromZero hq B A hA H₀⁻¹
        (Matrix.map_nonsing_inv_mul_eq_of_map_mul_eq (meromorphicGerms.rescale q) hH₀) =
      (extendHorizontalFromZero hq A B hB H₀ hH₀)⁻¹ :=
  (eq_extendHorizontalFromZero_of_map_germAtZero hq hA _
    (by rw [Matrix.map_nonsing_inv, map_germAtZero_extendHorizontalFromZero])).symm

/-- Specialization of horizontal extension from `0` to `ℂ` for rational systems. -/
theorem existsUnique_horizontalOnPlane_of_ratFunc [DecidableEq κ]
    (A : Matrix ι ι (RatFunc ℂ)) (B : Matrix κ κ (RatFunc ℂ)) (hB : IsUnit B.det)
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map (meromorphicGerms.ofRatFunc 0) =
      B.map (meromorphicGerms.ofRatFunc 0) * H₀) :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧
      H.map (rescalePlane q) * A.map restrictRatFuncPlane =
        B.map restrictRatFuncPlane * H :=
  existsUnique_horizontalOnPlane_of_map_germAtZero hq
    (A.map restrictRatFuncPlane) (B.map restrictRatFuncPlane)
    ((Matrix.isUnit_det_map_iff restrictRatFuncPlane B).2 hB) H₀
    (map_rescale_mul_map_restrictRatFuncPlane_map_germAtZero_eq hH₀)

end HorizontalPlane

/-! ### Horizontal extension from `∞` to `ℙ¹ \ {0}` -/

section HorizontalComplZero

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
include hq

section Core

variable [DecidableEq ι] (A : Matrix ι ι (MeromorphicFunction (complZero ℂ))) (hA : IsUnit A.det)
  (B : Matrix κ κ (MeromorphicFunction (complZero ℂ))) (HInfty : Matrix κ ι (meromorphicGerms ℂ 0))
  (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
    B.map germAtInfty * HInfty)
include hA hH

/-- A local horizontal meromorphic map at `∞` from `A` to `B` (with `A` invertible over
`MeromorphicFunction (complZero ℂ)`) extends uniquely to a meromorphic horizontal map on
`ℙ¹ \ {0}` (`OnePoint.complZero ℂ`). -/
theorem existsUnique_horizontalOnComplZero_of_map_germAtInfty :
    ∃! H : Matrix κ ι (MeromorphicFunction (complZero ℂ)),
      H.map germAtInfty = HInfty ∧ H.map (rescaleComplZero q) * A = B * H := by
  let Ltilde := (B.map (rescaleComplZero q⁻¹)).map complZeroEquivPlane
  let Rtilde := (A⁻¹.map (rescaleComplZero q⁻¹)).map complZeroEquivPlane
  have hA_g := (Matrix.isUnit_det_map_iff germAtInfty A).2 hA
  have hH_germ : HInfty =
      Ltilde.map germAtZero * HInfty.map (meromorphicGerms.rescale q) * Rtilde.map germAtZero := by
    have h1 : HInfty.map (meromorphicGerms.rescale q⁻¹) =
        B.map germAtInfty * HInfty * A⁻¹.map germAtInfty := by
      rw [Matrix.map_nonsing_inv, ← hH, Matrix.mul_nonsing_inv_cancel_right _ _ hA_g]
    have hLHS : (HInfty.map (meromorphicGerms.rescale q⁻¹)).map (meromorphicGerms.rescale q) =
        HInfty := by ext i j; simp [← AlgEquiv.trans_apply]
    have hL : (B.map germAtInfty).map (meromorphicGerms.rescale q) = Ltilde.map germAtZero := by
      refine Matrix.ext fun i j ↦ ?_
      exact (germAtZero_complZeroEquivPlane_rescaleComplZero_inv q (B i j)).symm
    have hR : (A⁻¹.map germAtInfty).map (meromorphicGerms.rescale q) = Rtilde.map germAtZero := by
      refine Matrix.ext fun i j ↦ ?_
      exact (germAtZero_complZeroEquivPlane_rescaleComplZero_inv q (A⁻¹ i j)).symm
    have h2 := congrArg (Matrix.map · (meromorphicGerms.rescale q)) h1
    rwa [hLHS, Matrix.map_mul, Matrix.map_mul, hL, hR] at h2
  obtain ⟨Htilde, ⟨h1, _⟩, _⟩ :=
    existsUnique_map_germAtZero_eq_and_eq_mul_map_rescalePlane_mul hq Ltilde Rtilde HInfty hH_germ
  let H : Matrix κ ι (MeromorphicFunction (complZero ℂ)) := Htilde.map complZeroEquivPlane.symm
  have hH_germ' : H.map germAtInfty = HInfty := by ext i j; simp [H, germAtInfty_eq, ← h1]
  have hH_eq : H.map (rescaleComplZero q) * A = B * H := by
    rw [← (Matrix.map_injective (f := germAtInfty) germAtInfty.toRingHom.injective).eq_iff,
      Matrix.map_mul, Matrix.map_mul, Matrix.map_comm H (germAtInfty_rescaleComplZero q),
      hH_germ', hH]
  exact ⟨H, ⟨hH_germ', hH_eq⟩, fun H' ⟨h'1, _⟩ ↦
    Matrix.map_injective germAtInfty.toRingHom.injective (h'1.trans hH_germ'.symm)⟩

/-- The unique meromorphic horizontal extension on `ℙ¹ \ {0}` of a local horizontal map `HInfty`
at `∞`. -/
def extendHorizontalFromInfty : Matrix κ ι (MeromorphicFunction (complZero ℂ)) :=
  (existsUnique_horizontalOnComplZero_of_map_germAtInfty hq A hA B HInfty hH).exists.choose

@[simp]
theorem map_germAtInfty_extendHorizontalFromInfty :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map germAtInfty = HInfty :=
  (existsUnique_horizontalOnComplZero_of_map_germAtInfty hq A hA B HInfty hH).exists.choose_spec.1

/-- The extension from infinity satisfies the horizontal equation on the complement of zero. -/
theorem map_rescaleComplZero_extendHorizontalFromInfty_mul :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map (rescaleComplZero q) * A =
      B * extendHorizontalFromInfty hq A hA B HInfty hH :=
  (existsUnique_horizontalOnComplZero_of_map_germAtInfty hq A hA B HInfty hH).exists.choose_spec.2

/-- The shifted extension from infinity is obtained by multiplying by the target coefficient
on the left and the inverse of the source coefficient on the right. -/
theorem map_rescaleComplZero_extendHorizontalFromInfty_eq :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map (rescaleComplZero q) =
      B * extendHorizontalFromInfty hq A hA B HInfty hH * A⁻¹ := by
  rw [← map_rescaleComplZero_extendHorizontalFromInfty_mul,
    Matrix.mul_nonsing_inv_cancel_right A _ hA]

end Core

/-- Any matrix of meromorphic functions on `ℙ¹ \ {0}` with germ `HInfty` at infinity equals the
horizontal extension of `HInfty`. -/
theorem eq_extendHorizontalFromInfty_of_map_germAtInfty [DecidableEq ι]
    {A : Matrix ι ι (MeromorphicFunction (complZero ℂ))} (hA : IsUnit A.det)
    {B : Matrix κ κ (MeromorphicFunction (complZero ℂ))}
    {HInfty : Matrix κ ι (meromorphicGerms ℂ 0)}
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty)
    {H : Matrix κ ι (MeromorphicFunction (complZero ℂ))}
    (hH_germ : H.map germAtInfty = HInfty) :
    H = extendHorizontalFromInfty hq A hA B HInfty hH :=
  Matrix.map_injective germAtInfty.toRingHom.injective
    (hH_germ.trans (map_germAtInfty_extendHorizontalFromInfty hq A hA B HInfty hH).symm)

/-- The meromorphic extension from infinity of the identity horizontal map is the identity. -/
@[simp]
theorem extendHorizontalFromInfty_one [DecidableEq ι]
    (A : Matrix ι ι (MeromorphicFunction (complZero ℂ))) (hA : IsUnit A.det) :
    extendHorizontalFromInfty hq A hA A 1 (by simp [Matrix.map_one]) = 1 :=
  (eq_extendHorizontalFromInfty_of_map_germAtInfty hq hA (by simp [Matrix.map_one])
    (Matrix.map_one _ (map_zero _) (map_one _))).symm

/-- The extension from infinity of a composite of horizontal maps is the composite of their
extensions. -/
theorem extendHorizontalFromInfty_mul [Fintype μ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι (MeromorphicFunction (complZero ℂ))}
    {B : Matrix κ κ (MeromorphicFunction (complZero ℂ))}
    {C : Matrix μ μ (MeromorphicFunction (complZero ℂ))} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {H₁ : Matrix κ ι (meromorphicGerms ℂ 0)} {H₂ : Matrix μ κ (meromorphicGerms ℂ 0)}
    (h₁ : H₁.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty = B.map germAtInfty * H₁)
    (h₂ : H₂.map (meromorphicGerms.rescale q⁻¹) * B.map germAtInfty = C.map germAtInfty * H₂) :
    extendHorizontalFromInfty hq A hA C (H₂ * H₁)
        (Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq (meromorphicGerms.rescale q⁻¹) h₁ h₂) =
      extendHorizontalFromInfty hq B hB C H₂ h₂ * extendHorizontalFromInfty hq A hA B H₁ h₁ :=
  (eq_extendHorizontalFromInfty_of_map_germAtInfty hq hA _
    (by rw [Matrix.map_mul, map_germAtInfty_extendHorizontalFromInfty,
      map_germAtInfty_extendHorizontalFromInfty])).symm

/-- The meromorphic extension from infinity is invertible exactly when its germ there is
invertible. -/
theorem isUnit_det_extendHorizontalFromInfty_iff [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction (complZero ℂ))} (hA : IsUnit A.det)
    {HInfty : Matrix ι ι (meromorphicGerms ℂ 0)}
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty) :
    IsUnit (extendHorizontalFromInfty hq A hA B HInfty hH).det ↔ IsUnit HInfty.det := by
  rw [← Matrix.isUnit_det_map_iff germAtInfty, map_germAtInfty_extendHorizontalFromInfty]

/-- For invertible systems and a horizontal germ at infinity, extending the nonsingular inverse
germ gives the nonsingular inverse of the extension (both sides are `0` when singular). -/
theorem extendHorizontalFromInfty_inv [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction (complZero ℂ))} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {HInfty : Matrix ι ι (meromorphicGerms ℂ 0)}
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty) :
    extendHorizontalFromInfty hq B hB A HInfty⁻¹
        (Matrix.map_nonsing_inv_mul_eq_of_map_mul_eq (meromorphicGerms.rescale q⁻¹) hH) =
      (extendHorizontalFromInfty hq A hA B HInfty hH)⁻¹ :=
  (eq_extendHorizontalFromInfty_of_map_germAtInfty hq hB _
    (by rw [Matrix.map_nonsing_inv, map_germAtInfty_extendHorizontalFromInfty])).symm

/-- Specialization of horizontal extension from `∞` to `ℙ¹ \ {0}` for rational systems. -/
theorem existsUnique_horizontalOnComplZero_of_ratFunc [DecidableEq ι]
    (A : Matrix ι ι (RatFunc ℂ)) (hA : IsUnit A.det) (B : Matrix κ κ (RatFunc ℂ))
    (HInfty : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map meromorphicGerms.ofRatFuncAtInfty =
      B.map meromorphicGerms.ofRatFuncAtInfty * HInfty) :
    ∃! H : Matrix κ ι (MeromorphicFunction (complZero ℂ)),
      H.map germAtInfty = HInfty ∧
      H.map (rescaleComplZero q) * A.map restrictRatFuncComplZero =
        B.map restrictRatFuncComplZero * H :=
  existsUnique_horizontalOnComplZero_of_map_germAtInfty hq (A.map restrictRatFuncComplZero)
    ((Matrix.isUnit_det_map_iff restrictRatFuncComplZero A).2 hA)
    (B.map restrictRatFuncComplZero) HInfty
    (map_rescale_mul_map_restrictRatFuncComplZero_map_germAtInfty_eq hH)

end HorizontalComplZero

/-! ### Rational gluing over `ℂˣ` -/

/-- Two local horizontal meromorphic maps at `0` and `∞` between rational `q`-difference systems
whose extensions to `ℂ` and `ℙ¹ \ {0}` match on `ℂˣ` glue to a unique rational horizontal map. -/
theorem existsUnique_ratFunc_of_extendHorizontal_restrict_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (A : Matrix ι ι (RatFunc ℂ)) (hA : IsUnit A.det)
    (B : Matrix κ κ (RatFunc ℂ)) (hB : IsUnit B.det)
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map (meromorphicGerms.ofRatFunc 0) =
      B.map (meromorphicGerms.ofRatFunc 0) * H₀)
    (HInfty : Matrix κ ι (meromorphicGerms ℂ 0))
    (hHInfty : HInfty.map (meromorphicGerms.rescale q⁻¹) *
        A.map meromorphicGerms.ofRatFuncAtInfty =
      B.map meromorphicGerms.ofRatFuncAtInfty * HInfty) :
    let hBp := (Matrix.isUnit_det_map_iff restrictRatFuncPlane B).2 hB
    let hAc := (Matrix.isUnit_det_map_iff restrictRatFuncComplZero A).2 hA
    let hH₀' := map_rescale_mul_map_restrictRatFuncPlane_map_germAtZero_eq hH₀
    let hHInfty' := map_rescale_mul_map_restrictRatFuncComplZero_map_germAtInfty_eq hHInfty
    (hglue :
      (extendHorizontalFromZero hq (A.map restrictRatFuncPlane) (B.map restrictRatFuncPlane)
          hBp H₀ hH₀').map restrictPlaneToUnits =
        (extendHorizontalFromInfty hq (A.map restrictRatFuncComplZero)
          hAc (B.map restrictRatFuncComplZero) HInfty hHInfty').map restrictComplZeroToUnits) →
    ∃! H : Matrix κ ι (RatFunc ℂ),
      H.map (meromorphicGerms.ofRatFunc 0) = H₀ ∧
      H.map meromorphicGerms.ofRatFuncAtInfty = HInfty ∧
      H.map (RatFunc.rescale q) * A = B * H := by
  intro hBp hAc hH₀' hHInfty' hglue
  have hij : ∀ i j, ∃! r : RatFunc ℂ,
      restrictRatFuncPlane r = extendHorizontalFromZero hq (A.map restrictRatFuncPlane)
        (B.map restrictRatFuncPlane) hBp H₀ hH₀' i j ∧
      restrictRatFuncComplZero r = extendHorizontalFromInfty hq (A.map restrictRatFuncComplZero)
        hAc (B.map restrictRatFuncComplZero) HInfty hHInfty' i j :=
    fun i j ↦ existsUnique_ratFunc_of_restrict_eq (congrArg (fun M ↦ M i j) hglue)
  let H : Matrix κ ι (RatFunc ℂ) := Matrix.of fun i j ↦ (hij i j).exists.choose
  have hH₀_ext : H.map restrictRatFuncPlane = extendHorizontalFromZero hq
      (A.map restrictRatFuncPlane) (B.map restrictRatFuncPlane) hBp H₀ hH₀' :=
    Matrix.ext fun i j ↦ (hij i j).exists.choose_spec.1
  have hHInfty_ext : H.map restrictRatFuncComplZero = extendHorizontalFromInfty hq
      (A.map restrictRatFuncComplZero) hAc (B.map restrictRatFuncComplZero) HInfty hHInfty' :=
    Matrix.ext fun i j ↦ (hij i j).exists.choose_spec.2
  have hH_germ : H.map (meromorphicGerms.ofRatFunc 0) = H₀ := by
    rw [← germAtZero_comp_restrictRatFuncPlane, AlgHom.coe_comp, ← Matrix.map_map, hH₀_ext]
    exact map_germAtZero_extendHorizontalFromZero _ _ _ _ _ _
  refine ⟨H, ⟨hH_germ, ?_, Matrix.map_injective restrictRatFuncPlane.toRingHom.injective ?_⟩,
    fun H' ⟨h'0, _, _⟩ ↦
      Matrix.map_injective (meromorphicGerms.ofRatFunc (0 : ℂ)).toRingHom.injective
        (h'0.trans hH_germ.symm)⟩
  · rw [← germAtInfty_comp_restrictRatFuncComplZero, AlgHom.coe_comp, ← Matrix.map_map,
      hHInfty_ext]
    exact map_germAtInfty_extendHorizontalFromInfty _ _ _ _ _ _
  · have hmul := map_rescalePlane_extendHorizontalFromZero_mul hq (A.map restrictRatFuncPlane)
      (B.map restrictRatFuncPlane) hBp H₀ hH₀'
    have hmap : (H.map restrictRatFuncPlane).map (rescalePlane q) =
        (H.map (RatFunc.rescale q)).map restrictRatFuncPlane := by ext a b; simp
    rw [← hH₀_ext, hmap, ← Matrix.map_mul, ← Matrix.map_mul] at hmul
    exact hmul

end TauCeti.RiemannSurface.MeromorphicFunction
