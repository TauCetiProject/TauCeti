/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.EndpointCharts
import TauCeti.Analysis.Meromorphic.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Topology.Algebra.Module.DilationExtension

/-!
# Meromorphic extension of local horizontal q-difference maps

For `0 < ‖q‖ < 1`, local germ solutions at `0` to `H₀(z) = L(z) H₀(qz) R(z)` extend uniquely to
meromorphic maps on `ℂ` (`existsUnique_of_germ_zero_eq_mul_map_mul`), yielding unique extensions of
local horizontal maps from `0` to `ℂ` (`extendHorizontalFromZero`) and from `∞` to `ℙ¹ \ {0}`
(`extendHorizontalFromInfty`), compatibility with identities, compositions, inverses, and
rational specializations, including Laurent models, plus rational gluing
(`existsUnique_ratFunc_of_extendHorizontal_restrict_eq`).

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. **16** (2007), §4, Lemma 4.2 and Theorem 4.3.
* J. Sauloy, *Galois theory of Fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Supér. **36**
  (2003), §§1.1–1.2.
-/

public noncomputable section

open Filter Matrix Set Topology

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### Horizontal equations on germs and dilation -/

/-- The inverse of an invertible horizontal germ satisfies the horizontal equation with the
source and target systems exchanged. -/
theorem inv_map_mul_eq_of_map_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : meromorphicGerms ℂ 0 ≃ₐ[ℂ] meromorphicGerms ℂ 0)
    {A B H : Matrix ι ι (meromorphicGerms ℂ 0)} (hH : IsUnit H.det)
    (h : H.map σ * A = B * H) :
    H⁻¹.map σ * B = A * H⁻¹ := by
  have hres : IsUnit (H.map σ).det := by
    simpa only [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_map_iff] using hH
  calc
    H⁻¹.map σ * B = (H.map σ)⁻¹ * (B * H) * H⁻¹ := by
      rw [Matrix.map_nonsing_inv, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hH]
    _ = A * H⁻¹ := by rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hres, Matrix.one_mul]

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
  let f₀ : ℂ → Matrix κ ι ℂ := fun z i j ↦ (meromorphicGerms.exists_mk (H₀ i j)).choose z
  have hf₀ : ∀ i j, _root_.MeromorphicAt (fun z ↦ f₀ z i j) 0 := fun i j ↦
    (meromorphicGerms.exists_mk (H₀ i j)).choose_spec.choose
  have hmk : ∀ i j, meromorphicGerms.mk (fun z ↦ f₀ z i j) (hf₀ i j) = H₀ i j := fun i j ↦
    (meromorphicGerms.exists_mk (H₀ i j)).choose_spec.choose_spec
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
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun w ↦ f₀ w i j) z :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hf₀ i j).eventually_analyticAt
  refine ⟨f₀, hf₀, hmk, ?_, ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.1 hnear] with z hz i j
    rcases eq_or_ne z 0 with rfl | hz0
    exacts [hf₀ i j, (hz hz0 i j).meromorphicAt]
  · have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j, f i j z = (l * fq * r) i j z :=
      eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
        Germ.coe_eq.1 (congrArg (fun M ↦ M i j) heq)
    filter_upwards [hev] with z hz
    have hz' : f.map (Pi.evalRingHom _ z) = (l * fq * r).map (Pi.evalRingHom _ z) := Matrix.ext hz
    rw [Matrix.map_mul, Matrix.map_mul] at hz'
    -- Evaluating the matrix of representative functions recovers its original matrix at `z`.
    change f₀ z = L.map (fun g ↦ g.finitePart z) * f₀ ((q : ℂ) * z) *
      R.map (fun g ↦ g.finitePart z) at hz'
    exact hz'

private theorem exists_meromorphic_extension {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    {l : ℂ → Matrix κ κ ℂ} {r : ℂ → Matrix ι ι ℂ} {f₀ : ℂ → Matrix κ ι ℂ}
    (hl : ∀ z i j, _root_.MeromorphicAt (fun w ↦ l w i j) z)
    (hr : ∀ z i j, _root_.MeromorphicAt (fun w ↦ r w i j) z)
    (hf₀ : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i j, _root_.MeromorphicAt (fun w ↦ f₀ w i j) z)
    (heq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f₀ z = l z * f₀ ((q : ℂ) * z) * r z) :
    ∃ f : ℂ → Matrix κ ι ℂ, f =ᶠ[𝓝 (0 : ℂ)] f₀ ∧
      ∀ z i j, _root_.MeromorphicAt (fun w ↦ f w i j) z := by
  let a := (q : ℂ)⁻¹
  have ha : 1 < ‖a‖ := by
    simpa [a, norm_inv] using (one_lt_inv₀ (norm_pos_iff.2 q.ne_zero)).2 hq
  classical
  -- The germ equation is punctured. Assign its value at the fixed point separately.
  let Φ (z : ℂ) (M : Matrix κ ι ℂ) := if z = 0 then f₀ 0 else l (a • z) * M * r (a • z)
  have heq' : ∀ᶠ z in 𝓝 (0 : ℂ), f₀ (a • z) = Φ z (f₀ z) := by
    have ht : Tendsto (a • ·) (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using (continuous_const_smul a).continuousAt (x := (0 : ℂ)).tendsto
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.1 heq)] with z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [Φ]
    have hz' : a • z ≠ 0 := smul_ne_zero (inv_ne_zero q.ne_zero) hz0
    simpa [Φ, hz0, a, smul_eq_mul, ← mul_assoc, q.ne_zero] using hz hz'
  obtain ⟨f, hf, hstep⟩ := TauCeti.exists_forall_comp_smul_eq_of_eventually ha Φ heq'
  have hstep' (z : ℂ) (hz : z ≠ 0) : f z = l z * f ((q : ℂ) * z) * r z := by
    simpa [Φ, mul_ne_zero q.ne_zero hz, a, smul_eq_mul, ← mul_assoc, q.ne_zero] using
      hstep ((q : ℂ) * z)
  refine ⟨f, hf, TauCeti.forall_of_eventually_nhds_zero_of_forall_smul ha ?_ ?_⟩
  · filter_upwards [hf₀, hf.eventuallyEq_nhds] with z hz h i j
    exact (hz i j).congr (h.symm.filter_mono nhdsWithin_le_nhds |>.mono fun _ hw ↦
      congrArg (fun M ↦ M i j) hw)
  · intro z hz i j
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa using hz i j
    have hqz : (q : ℂ) * (a • z) = z := by simp [a, smul_eq_mul, q.ne_zero]
    have hcomp (k m) : _root_.MeromorphicAt (fun w ↦ f ((q : ℂ) * w) k m) (a • z) :=
      _root_.MeromorphicAt.comp_analyticAt (hqz.symm ▸ hz k m) (by fun_prop)
    have hprod := (_root_.MeromorphicAt.matrix_mul
      (_root_.MeromorphicAt.matrix_mul (hl (a • z)) hcomp) (hr (a • z))) i j
    refine hprod.congr ?_
    exact (eventually_ne_nhdsWithin (smul_ne_zero (inv_ne_zero q.ne_zero) hz0)).mono fun w hw ↦
      congrArg (fun M ↦ M i j) (hstep' w hw).symm

/-! ### Global meromorphic continuation on `ℂ` -/

/-- A local germ solution `H₀` at `0` to `H₀(z) = L(z) H₀(qz) R(z)` with `0 < ‖q‖ < 1` extends
uniquely to a matrix `H` of meromorphic functions on `ℂ` satisfying `H = L * (σ_q H) * R`. -/
theorem existsUnique_of_germ_zero_eq_mul_map_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
    (L : Matrix κ κ (MeromorphicFunction ℂ)) (R : Matrix ι ι (MeromorphicFunction ℂ))
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀ = L.map germAtZero * H₀.map (meromorphicGerms.rescale q) * R.map germAtZero) :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧ H = L * H.map (rescalePlane q) * R := by
  obtain ⟨f₀, _, hmk, hf₀, heq⟩ := exists_germ_representative L R H₀ hH₀
  obtain ⟨f, hf, hf_mero⟩ := exists_meromorphic_extension hq
    (fun z i j ↦ meromorphicAt_iff_meromorphicAt.1 ((L i j).meromorphicAt_finitePart z))
    (fun z i j ↦ meromorphicAt_iff_meromorphicAt.1 ((R i j).meromorphicAt_finitePart z)) hf₀ heq
  let H : Matrix κ ι (MeromorphicFunction ℂ) :=
    Matrix.of fun i j ↦ ofMeromorphic fun z ↦ meromorphicAt_iff_meromorphicAt.2 (hf_mero z i j)
  have hH_germ : H.map germAtZero = H₀ := Matrix.ext fun i j ↦ by
    -- Expose the entry defined by `Matrix.of` so the germ lemma can see `ofMeromorphic`.
    change germAtZero (ofMeromorphic fun z ↦ meromorphicAt_iff_meromorphicAt.2 (hf_mero z i j)) =
      H₀ i j
    rw [germAtZero_ofMeromorphic (fun w ↦ f w i j) (fun z ↦ hf_mero z i j),
      ← hmk i j, meromorphicGerms.mk_eq_mk_iff]
    exact (hf.filter_mono nhdsWithin_le_nhds).mono fun _ hw ↦ congrArg (fun M ↦ M i j) hw
  have hH_eq : H = L * H.map (rescalePlane q) * R := Matrix.ext fun i j ↦
    germAtZero.toRingHom.injective <| by
      have hc : germAtZero ∘ rescalePlane q = meromorphicGerms.rescale q ∘ germAtZero :=
        funext (germAtZero_rescalePlane q)
      have hmat : H.map germAtZero = (L * H.map (rescalePlane q) * R).map germAtZero := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, hc, ← Matrix.map_map, hH_germ, ← hH₀]
      simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
        congrArg (fun M ↦ M i j) hmat
  refine ⟨H, ⟨hH_germ, hH_eq⟩, fun H' ⟨hH'₀, _⟩ ↦
    Matrix.ext fun i j ↦ germAtZero.toRingHom.injective ?_⟩
  simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    congrArg (fun M ↦ M i j) (hH'₀.trans hH_germ.symm)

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
theorem existsUnique_horizontalOnPlane_of_germ_zero :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧ H.map (rescalePlane q) * A = B * H := by
  have hB₀ : IsUnit (B.map germAtZero).det := by
    simpa only [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_map_iff] using hB
  have hH₀' : H₀ =
      B⁻¹.map germAtZero * H₀.map (meromorphicGerms.rescale q) * A.map germAtZero := by
    rw [Matrix.map_nonsing_inv, Matrix.mul_assoc, hH₀, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hB₀, Matrix.one_mul]
  obtain ⟨H, ⟨h1, h2⟩, huniq⟩ := existsUnique_of_germ_zero_eq_mul_map_mul hq B⁻¹ A H₀ hH₀'
  refine ⟨H, ⟨h1, ?_⟩, fun H' ⟨h'1, h'2⟩ ↦ huniq H' ⟨h'1, ?_⟩⟩
  · conv_rhs => rw [h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB,
      Matrix.one_mul]
  · symm
    rw [Matrix.mul_assoc, h'2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.one_mul]

/-- The unique meromorphic horizontal extension on `ℂ` of a local horizontal map `H₀` at `0`. -/
def extendHorizontalFromZero : Matrix κ ι (MeromorphicFunction ℂ) :=
  (existsUnique_horizontalOnPlane_of_germ_zero hq A B hB H₀ hH₀).exists.choose

@[simp]
theorem map_germAtZero_extendHorizontalFromZero :
    (extendHorizontalFromZero hq A B hB H₀ hH₀).map germAtZero = H₀ :=
  (existsUnique_horizontalOnPlane_of_germ_zero hq A B hB H₀ hH₀).exists.choose_spec.1

theorem rescalePlane_extendHorizontalFromZero_mul :
    (extendHorizontalFromZero hq A B hB H₀ hH₀).map (rescalePlane q) * A =
      B * extendHorizontalFromZero hq A B hB H₀ hH₀ :=
  (existsUnique_horizontalOnPlane_of_germ_zero hq A B hB H₀ hH₀).exists.choose_spec.2

theorem extendHorizontalFromZero_eq_inv_mul :
    extendHorizontalFromZero hq A B hB H₀ hH₀ =
      B⁻¹ * (extendHorizontalFromZero hq A B hB H₀ hH₀).map (rescalePlane q) * A := by
  rw [Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul B hB, Matrix.one_mul]

end Core

/-- Any meromorphic horizontal map on `ℂ` with germ `H₀` at zero is its unique extension. -/
theorem eq_extendHorizontalFromZero_of_map_germAtZero [DecidableEq κ]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} {B : Matrix κ κ (MeromorphicFunction ℂ)}
    (hB : IsUnit B.det) {H₀ : Matrix κ ι (meromorphicGerms ℂ 0)}
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀)
    {H : Matrix κ ι (MeromorphicFunction ℂ)}
    (hH : H.map germAtZero = H₀) (hH_eq : H.map (rescalePlane q) * A = B * H) :
    H = extendHorizontalFromZero hq A B hB H₀ hH₀ :=
  (existsUnique_horizontalOnPlane_of_germ_zero hq A B hB H₀ hH₀).unique ⟨hH, hH_eq⟩
    ⟨map_germAtZero_extendHorizontalFromZero hq A B hB H₀ hH₀,
      rescalePlane_extendHorizontalFromZero_mul hq A B hB H₀ hH₀⟩

/-- The meromorphic extension from zero of the identity horizontal map is the identity. -/
@[simp]
theorem extendHorizontalFromZero_one [DecidableEq ι]
    (A : Matrix ι ι (MeromorphicFunction ℂ)) (hA : IsUnit A.det) :
    extendHorizontalFromZero hq A A hA 1 (by simp [Matrix.map_one]) = 1 :=
  (eq_extendHorizontalFromZero_of_map_germAtZero hq hA (by simp [Matrix.map_one])
    (Matrix.map_one _ (map_zero _) (map_one _)) (by simp [Matrix.map_one])).symm

/-- The extension from zero of a composite of horizontal maps is the composite of their
extensions. -/
theorem extendHorizontalFromZero_mul [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {A : Matrix ι ι (MeromorphicFunction ℂ)} {B : Matrix κ κ (MeromorphicFunction ℂ)}
    {C : Matrix μ μ (MeromorphicFunction ℂ)} (hB : IsUnit B.det) (hC : IsUnit C.det)
    {H₁ : Matrix κ ι (meromorphicGerms ℂ 0)} {H₂ : Matrix μ κ (meromorphicGerms ℂ 0)}
    (h₁ : H₁.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₁)
    (h₂ : H₂.map (meromorphicGerms.rescale q) * B.map germAtZero = C.map germAtZero * H₂) :
    extendHorizontalFromZero hq A C hC (H₂ * H₁)
        (by rw [Matrix.map_mul, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]) =
      extendHorizontalFromZero hq B C hC H₂ h₂ * extendHorizontalFromZero hq A B hB H₁ h₁ :=
  (eq_extendHorizontalFromZero_of_map_germAtZero hq hC _
    (by rw [Matrix.map_mul, map_germAtZero_extendHorizontalFromZero,
      map_germAtZero_extendHorizontalFromZero])
    (by rw [Matrix.map_mul, Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul,
      ← Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul, Matrix.mul_assoc])).symm

/-- The meromorphic extension from zero is invertible exactly when its germ there is invertible. -/
theorem isUnit_det_extendHorizontalFromZero_iff [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction ℂ)} (hB : IsUnit B.det)
    {H₀ : Matrix ι ι (meromorphicGerms ℂ 0)}
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀) :
    IsUnit (extendHorizontalFromZero hq A B hB H₀ hH₀).det ↔ IsUnit H₀.det := by
  have hdet : germAtZero (extendHorizontalFromZero hq A B hB H₀ hH₀).det = H₀.det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_germAtZero_extendHorizontalFromZero]
  exact ⟨fun h ↦ hdet ▸ h.map germAtZero,
    fun h ↦ isUnit_iff_ne_zero.2 fun h0 ↦ (hdet ▸ h).ne_zero (by rw [h0, map_zero])⟩

/-- For invertible systems and an invertible horizontal germ at zero, extending the inverse germ
gives the inverse of the extension. -/
theorem extendHorizontalFromZero_inv [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction ℂ)} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {H₀ : Matrix ι ι (meromorphicGerms ℂ 0)} (hH₀_unit : IsUnit H₀.det)
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map germAtZero = B.map germAtZero * H₀) :
    extendHorizontalFromZero hq B A hA H₀⁻¹
        (inv_map_mul_eq_of_map_mul_eq (meromorphicGerms.rescale q) hH₀_unit hH₀) =
      (extendHorizontalFromZero hq A B hB H₀ hH₀)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← extendHorizontalFromZero_one hq A hA]
  exact eq_extendHorizontalFromZero_of_map_germAtZero hq hA _
    (by rw [Matrix.map_mul, map_germAtZero_extendHorizontalFromZero,
      map_germAtZero_extendHorizontalFromZero, Matrix.nonsing_inv_mul H₀ hH₀_unit])
    (by rw [Matrix.map_mul, Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul,
      ← Matrix.mul_assoc, rescalePlane_extendHorizontalFromZero_mul, Matrix.mul_assoc])

/-- Specialization of horizontal extension from `0` to `ℂ` for rational systems,
including Laurent models via the embedding into rational functions. -/
theorem existsUnique_horizontalOnPlane_of_ratFunc [DecidableEq κ]
    (A : Matrix ι ι (RatFunc ℂ)) (B : Matrix κ κ (RatFunc ℂ)) (hB : IsUnit B.det)
    (H₀ : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH₀ : H₀.map (meromorphicGerms.rescale q) * A.map (meromorphicGerms.ofRatFunc 0) =
      B.map (meromorphicGerms.ofRatFunc 0) * H₀) :
    ∃! H : Matrix κ ι (MeromorphicFunction ℂ),
      H.map germAtZero = H₀ ∧
      H.map (rescalePlane q) * A.map restrictRatFuncPlane =
        B.map restrictRatFuncPlane * H := by
  refine existsUnique_horizontalOnPlane_of_germ_zero hq
    (A.map restrictRatFuncPlane) (B.map restrictRatFuncPlane)
    (by simpa only [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_map_iff] using hB) H₀ ?_
  simpa [Matrix.map_map, Function.comp_def] using hH₀

end HorizontalPlane

/-! ### Horizontal extension from `∞` to `ℙ¹ \ {0}` -/

section HorizontalComplZero

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1)
include hq

section Core

variable [DecidableEq ι] (A : Matrix ι ι (MeromorphicFunction complZero)) (hA : IsUnit A.det)
  (B : Matrix κ κ (MeromorphicFunction complZero)) (HInfty : Matrix κ ι (meromorphicGerms ℂ 0))
  (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
    B.map germAtInfty * HInfty)
include hA hH

/-- A local horizontal meromorphic map at `∞` from `A` to `B` (with `A` invertible over
`MeromorphicFunction complZero`) extends uniquely to a meromorphic horizontal map on
`ℙ¹ \ {0}` (`complZero`). -/
theorem existsUnique_horizontalOnComplZero_of_germ_infty :
    ∃! H : Matrix κ ι (MeromorphicFunction complZero),
      H.map germAtInfty = HInfty ∧ H.map (rescaleComplZero q) * A = B * H := by
  let Ltilde := (B.map (rescaleComplZero q⁻¹)).map complZeroEquivPlane
  let Rtilde := (A⁻¹.map (rescaleComplZero q⁻¹)).map complZeroEquivPlane
  have hA_g : IsUnit (A.map germAtInfty).det := by
    simpa only [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_map_iff] using hA
  have hH_germ : HInfty =
      Ltilde.map germAtZero * HInfty.map (meromorphicGerms.rescale q) * Rtilde.map germAtZero := by
    have h1 : HInfty.map (meromorphicGerms.rescale q⁻¹) =
        B.map germAtInfty * HInfty * A⁻¹.map germAtInfty := by
      rw [Matrix.map_nonsing_inv, ← hH, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hA_g, Matrix.mul_one]
    have hLHS : (HInfty.map (meromorphicGerms.rescale q⁻¹)).map (meromorphicGerms.rescale q) =
        HInfty := by ext i j; simp [← AlgEquiv.trans_apply]
    have hL : (B.map germAtInfty).map (meromorphicGerms.rescale q) = Ltilde.map germAtZero := by
      ext i j; simp only [Ltilde, Matrix.map_apply, germAtInfty_eq,
        complZeroEquivPlane_rescaleComplZero, inv_inv, germAtZero_rescalePlane]
    have hR : (A⁻¹.map germAtInfty).map (meromorphicGerms.rescale q) = Rtilde.map germAtZero := by
      ext i j; simp only [Rtilde, Matrix.map_apply, germAtInfty_eq,
        complZeroEquivPlane_rescaleComplZero, inv_inv, germAtZero_rescalePlane]
    have h2 := congrArg (Matrix.map · (meromorphicGerms.rescale q)) h1
    rwa [hLHS, Matrix.map_mul, Matrix.map_mul, hL, hR] at h2
  obtain ⟨Htilde, ⟨h1, _⟩, _⟩ :=
    existsUnique_of_germ_zero_eq_mul_map_mul hq Ltilde Rtilde HInfty hH_germ
  let H : Matrix κ ι (MeromorphicFunction complZero) := Htilde.map complZeroEquivPlane.symm
  have hH_germ' : H.map germAtInfty = HInfty := by ext i j; simp [H, germAtInfty_eq, ← h1]
  have hH_eq : H.map (rescaleComplZero q) * A = B * H := Matrix.ext fun i j ↦
    germAtInfty.toRingHom.injective <| by
      have hcomp : germAtInfty ∘ rescaleComplZero q =
          meromorphicGerms.rescale q⁻¹ ∘ germAtInfty := funext (germAtInfty_rescaleComplZero q)
      have hmat : (H.map (rescaleComplZero q) * A).map germAtInfty = (B * H).map germAtInfty := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, hcomp, ← Matrix.map_map, hH_germ', hH]
      simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
        congrArg (fun M ↦ M i j) hmat
  refine ⟨H, ⟨hH_germ', hH_eq⟩, fun H' ⟨h'1, _⟩ ↦
    Matrix.ext fun i j ↦ germAtInfty.toRingHom.injective ?_⟩
  simpa only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    congrArg (fun M ↦ M i j) (h'1.trans hH_germ'.symm)

/-- The unique meromorphic horizontal extension on `ℙ¹ \ {0}` of a local horizontal map `HInfty`
at `∞`. -/
def extendHorizontalFromInfty : Matrix κ ι (MeromorphicFunction complZero) :=
  (existsUnique_horizontalOnComplZero_of_germ_infty hq A hA B HInfty hH).exists.choose

@[simp]
theorem map_germAtInfty_extendHorizontalFromInfty :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map germAtInfty = HInfty :=
  (existsUnique_horizontalOnComplZero_of_germ_infty hq A hA B HInfty hH).exists.choose_spec.1

theorem rescaleComplZero_extendHorizontalFromInfty_mul :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map (rescaleComplZero q) * A =
      B * extendHorizontalFromInfty hq A hA B HInfty hH :=
  (existsUnique_horizontalOnComplZero_of_germ_infty hq A hA B HInfty hH).exists.choose_spec.2

theorem rescaleComplZero_extendHorizontalFromInfty_eq :
    (extendHorizontalFromInfty hq A hA B HInfty hH).map (rescaleComplZero q) =
      B * extendHorizontalFromInfty hq A hA B HInfty hH * A⁻¹ := by
  rw [← rescaleComplZero_extendHorizontalFromInfty_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv A hA, Matrix.mul_one]

end Core

/-- Any meromorphic horizontal map on `ℙ¹ \ {0}` with germ `HInfty` at infinity is its unique
extension. -/
theorem eq_extendHorizontalFromInfty_of_map_germAtInfty [DecidableEq ι]
    {A : Matrix ι ι (MeromorphicFunction complZero)} (hA : IsUnit A.det)
    {B : Matrix κ κ (MeromorphicFunction complZero)} {HInfty : Matrix κ ι (meromorphicGerms ℂ 0)}
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty)
    {H : Matrix κ ι (MeromorphicFunction complZero)}
    (hH_germ : H.map germAtInfty = HInfty) (hH_eq : H.map (rescaleComplZero q) * A = B * H) :
    H = extendHorizontalFromInfty hq A hA B HInfty hH :=
  (existsUnique_horizontalOnComplZero_of_germ_infty hq A hA B HInfty hH).unique ⟨hH_germ, hH_eq⟩
    ⟨map_germAtInfty_extendHorizontalFromInfty hq A hA B HInfty hH,
      rescaleComplZero_extendHorizontalFromInfty_mul hq A hA B HInfty hH⟩

/-- The meromorphic extension from infinity of the identity horizontal map is the identity. -/
@[simp]
theorem extendHorizontalFromInfty_one [DecidableEq ι]
    (A : Matrix ι ι (MeromorphicFunction complZero)) (hA : IsUnit A.det) :
    extendHorizontalFromInfty hq A hA A 1 (by simp [Matrix.map_one]) = 1 :=
  (eq_extendHorizontalFromInfty_of_map_germAtInfty hq hA (by simp [Matrix.map_one])
    (Matrix.map_one _ (map_zero _) (map_one _)) (by simp [Matrix.map_one])).symm

/-- The extension from infinity of a composite of horizontal maps is the composite of their
extensions. -/
theorem extendHorizontalFromInfty_mul [Fintype μ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι (MeromorphicFunction complZero)}
    {B : Matrix κ κ (MeromorphicFunction complZero)}
    {C : Matrix μ μ (MeromorphicFunction complZero)} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {H₁ : Matrix κ ι (meromorphicGerms ℂ 0)} {H₂ : Matrix μ κ (meromorphicGerms ℂ 0)}
    (h₁ : H₁.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty = B.map germAtInfty * H₁)
    (h₂ : H₂.map (meromorphicGerms.rescale q⁻¹) * B.map germAtInfty = C.map germAtInfty * H₂) :
    extendHorizontalFromInfty hq A hA C (H₂ * H₁)
        (by rw [Matrix.map_mul, Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]) =
      extendHorizontalFromInfty hq B hB C H₂ h₂ * extendHorizontalFromInfty hq A hA B H₁ h₁ :=
  (eq_extendHorizontalFromInfty_of_map_germAtInfty hq hA _
    (by rw [Matrix.map_mul, map_germAtInfty_extendHorizontalFromInfty,
      map_germAtInfty_extendHorizontalFromInfty])
    (by rw [Matrix.map_mul, Matrix.mul_assoc, rescaleComplZero_extendHorizontalFromInfty_mul,
      ← Matrix.mul_assoc, rescaleComplZero_extendHorizontalFromInfty_mul, Matrix.mul_assoc])).symm

/-- The meromorphic extension from infinity is invertible exactly when its germ there is
invertible. -/
theorem isUnit_det_extendHorizontalFromInfty_iff [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction complZero)} (hA : IsUnit A.det)
    {HInfty : Matrix ι ι (meromorphicGerms ℂ 0)}
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty) :
    IsUnit (extendHorizontalFromInfty hq A hA B HInfty hH).det ↔ IsUnit HInfty.det := by
  have hdet : germAtInfty (extendHorizontalFromInfty hq A hA B HInfty hH).det = HInfty.det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_germAtInfty_extendHorizontalFromInfty]
  exact ⟨fun h ↦ hdet ▸ h.map germAtInfty,
    fun h ↦ isUnit_iff_ne_zero.2 fun h0 ↦ (hdet ▸ h).ne_zero (by rw [h0, map_zero])⟩

/-- For invertible systems and an invertible horizontal germ at infinity, extending the inverse germ
gives the inverse of the extension. -/
theorem extendHorizontalFromInfty_inv [DecidableEq ι]
    {A B : Matrix ι ι (MeromorphicFunction complZero)} (hA : IsUnit A.det) (hB : IsUnit B.det)
    {HInfty : Matrix ι ι (meromorphicGerms ℂ 0)} (hH_unit : IsUnit HInfty.det)
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map germAtInfty =
      B.map germAtInfty * HInfty) :
    extendHorizontalFromInfty hq B hB A HInfty⁻¹
        (inv_map_mul_eq_of_map_mul_eq (meromorphicGerms.rescale q⁻¹) hH_unit hH) =
      (extendHorizontalFromInfty hq A hA B HInfty hH)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← extendHorizontalFromInfty_one hq A hA]
  exact eq_extendHorizontalFromInfty_of_map_germAtInfty hq hA _
    (by rw [Matrix.map_mul, map_germAtInfty_extendHorizontalFromInfty,
      map_germAtInfty_extendHorizontalFromInfty, Matrix.nonsing_inv_mul HInfty hH_unit])
    (by rw [Matrix.map_mul, Matrix.mul_assoc, rescaleComplZero_extendHorizontalFromInfty_mul,
      ← Matrix.mul_assoc, rescaleComplZero_extendHorizontalFromInfty_mul, Matrix.mul_assoc])

/-- Specialization of horizontal extension from `∞` to `ℙ¹ \ {0}` for rational systems,
including Laurent models via the embedding into rational functions. -/
theorem existsUnique_horizontalOnComplZero_of_ratFunc [DecidableEq ι]
    (A : Matrix ι ι (RatFunc ℂ)) (hA : IsUnit A.det) (B : Matrix κ κ (RatFunc ℂ))
    (HInfty : Matrix κ ι (meromorphicGerms ℂ 0))
    (hH : HInfty.map (meromorphicGerms.rescale q⁻¹) * A.map meromorphicGerms.ofRatFuncAtInfty =
      B.map meromorphicGerms.ofRatFuncAtInfty * HInfty) :
    ∃! H : Matrix κ ι (MeromorphicFunction complZero),
      H.map germAtInfty = HInfty ∧
      H.map (rescaleComplZero q) * A.map restrictRatFuncComplZero =
        B.map restrictRatFuncComplZero * H := by
  refine existsUnique_horizontalOnComplZero_of_germ_infty hq (A.map restrictRatFuncComplZero)
    (by simpa only [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_map_iff] using hA)
    (B.map restrictRatFuncComplZero) HInfty ?_
  simpa [Matrix.map_map, Function.comp_def] using hH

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
    let hBp : IsUnit (B.map restrictRatFuncPlane).det := by
      simpa only [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_map_iff] using hB
    let hAc : IsUnit (A.map restrictRatFuncComplZero).det := by
      simpa only [← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_map_iff] using hA
    let hH₀' : H₀.map (meromorphicGerms.rescale q) *
        (A.map restrictRatFuncPlane).map germAtZero =
        (B.map restrictRatFuncPlane).map germAtZero * H₀ := by
      simpa [Matrix.map_map, Function.comp_def] using hH₀
    let hHInfty' : HInfty.map (meromorphicGerms.rescale q⁻¹) *
        (A.map restrictRatFuncComplZero).map germAtInfty =
        (B.map restrictRatFuncComplZero).map germAtInfty * HInfty := by
      simpa [Matrix.map_map, Function.comp_def] using hHInfty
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
    have hc : germAtZero ∘ restrictRatFuncPlane = meromorphicGerms.ofRatFunc 0 :=
      funext germAtZero_restrictRatFuncPlane
    rw [← hc, ← Matrix.map_map, hH₀_ext]; exact map_germAtZero_extendHorizontalFromZero _ _ _ _ _ _
  refine ⟨H, ⟨hH_germ, ?_, Matrix.ext fun i j ↦ restrictRatFuncPlane.toRingHom.injective ?_⟩,
      fun H' ⟨h'0, _, _⟩ ↦ Matrix.ext fun i j ↦
        (meromorphicGerms.ofRatFunc (0 : ℂ)).toRingHom.injective
          (congrArg (fun M ↦ M i j) (h'0.trans hH_germ.symm))⟩
  · have hc : germAtInfty ∘ restrictRatFuncComplZero = meromorphicGerms.ofRatFuncAtInfty :=
      funext germAtInfty_restrictRatFuncComplZero
    rw [← hc, ← Matrix.map_map, hHInfty_ext]
    exact map_germAtInfty_extendHorizontalFromInfty _ _ _ _ _ _
  · have hmul := rescalePlane_extendHorizontalFromZero_mul hq (A.map restrictRatFuncPlane)
      (B.map restrictRatFuncPlane) hBp H₀ hH₀'
    have hmap : (H.map restrictRatFuncPlane).map (rescalePlane q) =
        (H.map (RatFunc.rescale q)).map restrictRatFuncPlane := by ext a b; simp
    rw [← hH₀_ext, hmap, ← Matrix.map_mul, ← Matrix.map_mul] at hmul
    exact congrArg (fun M ↦ M i j) hmul

end TauCeti.RiemannSurface.MeromorphicFunction
