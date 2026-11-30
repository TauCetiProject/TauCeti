/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.SplitComponent
public import TauCeti.Topology.Algebra.Group.PositiveCharacterKernel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Lie.CartanInvolution.Matrix
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Exponential.Trotter

/-!
# The positive character kernel of a closed self-adjoint linear group

Let `H` be a **self-adjoint closed linear group** (`Subgroup.IsSelfAdjointLinearGroup`), i.e., a
closed subgroup of `GL(n, 𝕜)` (for `𝕜 = ℝ` or `ℂ`) stable under the conjugate transpose `g ↦ gᴴ`
and having finitely many connected components. Using `Subgroup.splitComponentHom` from
`TauCeti.Analysis.Matrix.Cartan.Closed.SplitComponent`, this file identifies the positive character
kernel `⁰H` (`Subgroup.positiveCharacterKernel H`) and establishes its closure properties:

* `Subgroup.positiveCharacterKernel_eq_ker_splitComponentHom`: `⁰H = ker splitComponentHom`.
* `Subgroup.mem_ambientPositiveCharacterKernel_iff_splitCenterOrthogonal`: Cartan decomposition
  `⁰H = K_H · exp 𝔭₀` inside `GL(n, 𝕜)`.
* `Subgroup.positiveCharacterKernel_mul_exp`,
  `Subgroup.IsSelfAdjointLinearGroup.positiveCharacterKernel_mul_exp`: unique factorization
  `H = ⁰H · exp F`.
* `Subgroup.positiveCharacterKernelProdContinuousMulEquiv`: `H ≃ₜ* ⁰H × Multiplicative F`.
* `Subgroup.IsSelfAdjointLinearGroup.ambientPositiveCharacterKernel`: `⁰H` is itself a closed
  self-adjoint linear group, with trivial split component
  (`Subgroup.splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot`) and idempotence
  (`Subgroup.ambientPositiveCharacterKernel_ambientPositiveCharacterKernel`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VII, §2 (Proposition 7.19 / Theorem 7.21).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup NormedSpace Manifold

open scoped Manifold MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

section PositiveKernel

variable {H : Subgroup (GL n 𝕜)}

/-! ### Identification of the positive character kernel -/

/-- Auxiliary continuous real-valued character from `H` to `ℝ` obtained by pairing
`splitComponentHom` with a fixed `Z ∈ F`. -/
private def splitComponentPairingChar (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H))
    (Z : H.splitCenterLieSubmodule) :
    ContinuousMonoidHom H (Multiplicative ℝ) where
  toFun g := Multiplicative.ofAdd (TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜)
    ((Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g) :
      H.splitCenterLieSubmodule) : Matrix n n 𝕜))
  map_one' := by
    rw [map_one, toAdd_one, ZeroMemClass.coe_zero, map_zero, ofAdd_zero]
  map_mul' g₁ g₂ := by
    rw [map_mul, toAdd_mul, Submodule.coe_add, map_add, ofAdd_add]
  continuous_toFun := by
    refine continuous_ofAdd.comp ?_
    have hZ : Continuous (fun A : Matrix n n 𝕜 ↦ TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) A) :=
      LinearMap.continuous_of_finiteDimensional (TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜))
    exact hZ.comp (continuous_subtypeVal.comp
      (continuous_toAdd.comp (H.splitComponentHom hH hstar hfin).continuous))

private theorem expUnit_mem_of_mem_linearLieSubalgebra (hH : IsClosed (H : Set (GL n 𝕜)))
    {Y : Matrix n n 𝕜} (hY : Y ∈ H.linearLieSubalgebra) :
    TauCeti.expUnit Y ∈ H := by
  have := mem_linearLieAlgebra_iff.1 ((H.mem_linearLieSubalgebra_iff hH).1 hY) 1
  rwa [one_smul] at this

omit [DecidableEq n] in
private theorem reTraceForm_restrict_nondegenerate (S : Submodule ℝ (Matrix n n 𝕜)) :
    ((TauCeti.reTraceForm 𝕜 n n).restrict S).Nondegenerate := by
  rw [LinearMap.BilinForm.restrict_eq_compl₁₂]
  exact LinearMap.BilinForm.nondegenerate_of_anisotropic _
    ((TauCeti.reTraceForm 𝕜 n n).anisotropic_toQuadraticMap_compl₁₂
      (TauCeti.posDef_reTraceForm 𝕜 n n).anisotropic S.subtype S.injective_subtype)

/-- On `H.linearLieSubalgebra`, a continuous multiplicative-to-additive homomorphism `φ` on `H`
induces an `ℝ`-linear functional vanishing on `[𝔤, 𝔤]` and invariant under `Ad(H)`. -/
private theorem positiveCharacterKernel_aux_exp_eq_zero (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H))
    {X : Matrix n n 𝕜} (hX : X ∈ H.splitCenterOrthogonalLieSubmodule)
    (φ : H →* Multiplicative ℝ) (hφ : Continuous φ) :
    Multiplicative.toAdd (φ ⟨TauCeti.expUnit X, expUnit_mem_of_mem_linearLieSubalgebra hH
      (mem_hermitianLieSubmodule.1
        (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).2⟩) = 0 := by
  let ψ : H → ℝ := fun g ↦ Multiplicative.toAdd (φ g)
  have hψcont : Continuous ψ := continuous_toAdd.comp hφ
  have hψmul (g₁ g₂ : H) : ψ (g₁ * g₂) = ψ g₁ + ψ g₂ := by simp [ψ]
  have hψone : ψ 1 = 0 := by simp [ψ]
  have hψinv (g : H) : ψ g⁻¹ = -ψ g := by simp [ψ]
  let expH (Y : H.linearLieSubalgebra) : H :=
    ⟨TauCeti.expUnit (Y : Matrix n n 𝕜), expUnit_mem_of_mem_linearLieSubalgebra hH Y.property⟩
  let ℓFun (Y : H.linearLieSubalgebra) : ℝ := ψ (expH Y)
  have hℓsmul (Y : H.linearLieSubalgebra) (t : ℝ) : ℓFun (t • Y) = t * ℓFun Y := by
    let gY : ℝ →+ ℝ :=
      { toFun s := ℓFun (s • Y)
        map_zero' := by
          change ψ (expH ((0 : ℝ) • Y)) = 0
          have h0 : expH ((0 : ℝ) • Y) = 1 := Subtype.ext (by simp [expH])
          rw [h0, hψone]
        map_add' s u := by
          have hexp : expH ((s + u) • Y) = expH (s • Y) * expH (u • Y) := by
            apply Subtype.ext
            simpa [expH, add_smul] using TauCeti.expUnit_add_smul (Y : Matrix n n 𝕜) s u
          change ψ (expH ((s + u) • Y)) = ψ (expH (s • Y)) + ψ (expH (u • Y))
          rw [hexp, hψmul] }
    have hgYcont : Continuous gY := by
      refine hψcont.comp (Continuous.subtype_mk ?_ _)
      exact TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)
    have hsmul : (gY.toRealLinearMap hgYcont) (t • 1) = t • (gY.toRealLinearMap hgYcont) 1 :=
      map_smul _ t 1
    rw [AddMonoidHom.coe_toRealLinearMap, smul_eq_mul, mul_one, smul_eq_mul] at hsmul
    change ψ (expH (t • Y)) = t * ψ (expH ((1 : ℝ) • Y)) at hsmul
    rwa [one_smul] at hsmul
  have hℓadd (X₁ Y₁ : H.linearLieSubalgebra) : ℓFun (X₁ + Y₁) = ℓFun X₁ + ℓFun Y₁ := by
    let eLie := _root_.unitsLieAlgebraEquiv (R := Matrix n n 𝕜)
    have htrotter := _root_.tendsto_lieExp_smul_mul_lieExp_smul_pow
      (I := 𝓘(ℝ, Matrix n n 𝕜)) (G := GL n 𝕜) (eLie.symm (X₁ : Matrix n n 𝕜))
      (eLie.symm (Y₁ : Matrix n n 𝕜)) 1
    have htrotter_coe : Filter.Tendsto (fun m : ℕ ↦
        (TauCeti.expUnit ((1 / (m : ℝ)) • (X₁ : Matrix n n 𝕜)) *
          TauCeti.expUnit ((1 / (m : ℝ)) • (Y₁ : Matrix n n 𝕜))) ^ m)
        Filter.atTop (nhds (TauCeti.expUnit ((X₁ : Matrix n n 𝕜) + (Y₁ : Matrix n n 𝕜)))) := by
      simpa only [← map_smul, ← map_add, _root_.lieExp_eq_expUnit, eLie,
        LinearEquiv.apply_symm_apply, one_smul] using htrotter
    have hsub : Filter.Tendsto (fun m : ℕ ↦
        (expH ((1 / (m : ℝ)) • X₁) * expH ((1 / (m : ℝ)) • Y₁)) ^ m)
        Filter.atTop (nhds (expH (X₁ + Y₁))) :=
      tendsto_subtype_rng.2 (by simpa [expH] using htrotter_coe)
    have hψtendsto := (hψcont.tendsto _).comp hsub
    have hev : ∀ᶠ m : ℕ in Filter.atTop,
        ψ ((expH ((1 / (m : ℝ)) • X₁) * expH ((1 / (m : ℝ)) • Y₁)) ^ m) = ℓFun X₁ + ℓFun Y₁ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hpow : ψ ((expH ((1 / (m : ℝ)) • X₁) * expH ((1 / (m : ℝ)) • Y₁)) ^ m) =
          (m : ℝ) * (ℓFun ((1 / (m : ℝ)) • X₁) + ℓFun ((1 / (m : ℝ)) • Y₁)) := by
        simp [ψ, ℓFun, nsmul_eq_mul, ← mul_add]
      rw [hpow, hℓsmul X₁ (1 / (m : ℝ)), hℓsmul Y₁ (1 / (m : ℝ))]
      field_simp [hm0]
    exact tendsto_nhds_unique hψtendsto (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  let ℓ : H.linearLieSubalgebra →ₗ[ℝ] ℝ :=
    { toFun := ℓFun
      map_add' := hℓadd
      map_smul' c Y := hℓsmul Y c }
  -- Extend `ℓ` to `Matrix n n 𝕜` to differentiate along `s ↦ exp (s X₁) Y₁ exp (-s X₁)`.
  have hcompl𝔤 := (TauCeti.reTraceForm 𝕜 n n).isCompl_orthogonal_of_restrict_nondegenerate
    (TauCeti.isSymm_reTraceForm 𝕜 n n).isRefl
    (reTraceForm_restrict_nondegenerate H.linearLieSubalgebra.toSubmodule)
  let L : Matrix n n 𝕜 →ₗ[ℝ] ℝ :=
    ℓ.comp (H.linearLieSubalgebra.toSubmodule.projectionOnto _ hcompl𝔤)
  have hL_apply (Y : H.linearLieSubalgebra) : L Y = ℓ Y :=
    congrArg ℓ (Submodule.projectionOnto_apply_left hcompl𝔤 ⟨Y.val, Y.property⟩)
  have hℓconj (h : H) (Y : H.linearLieSubalgebra) :
      ℓ ⟨((h : GL n 𝕜) : Matrix n n 𝕜) * Y * (((h : GL n 𝕜)⁻¹ : GL n 𝕜) : Matrix n n 𝕜),
        H.conj_mem_linearLieSubalgebra h.property Y.property⟩ = ℓ Y := by
    change ψ (expH _) = ψ (expH Y)
    have hexp : expH ⟨((h : GL n 𝕜) : Matrix n n 𝕜) * Y *
          (((h : GL n 𝕜)⁻¹ : GL n 𝕜) : Matrix n n 𝕜),
        H.conj_mem_linearLieSubalgebra h.property Y.property⟩ = h * expH Y * h⁻¹ := by
      apply Subtype.ext
      exact TauCeti.expUnit_units_conj (h : GL n 𝕜) (Y : Matrix n n 𝕜)
    rw [hexp, hψmul, hψmul, hψinv]
    ring
  have hℓbracket (X₁ Y₁ : H.linearLieSubalgebra) : ℓ ⁅X₁, Y₁⁆ = 0 := by
    let γ : ℝ → Matrix n n 𝕜 := fun s ↦
      NormedSpace.exp (s • (X₁ : Matrix n n 𝕜)) * Y₁ * NormedSpace.exp (s • (-X₁ : Matrix n n 𝕜))
    have hγmem (s : ℝ) : γ s ∈ H.linearLieSubalgebra := by
      have h1 := H.conj_mem_linearLieSubalgebra (y := TauCeti.expUnit (s • (X₁ : Matrix n n 𝕜)))
        (expUnit_mem_of_mem_linearLieSubalgebra hH (H.linearLieSubalgebra.smul_mem s X₁.property))
        Y₁.property
      simpa only [γ, ← TauCeti.expUnit_neg, TauCeti.expUnit_coe, smul_neg] using h1
    have hconst (s : ℝ) : L (γ s) = ℓ Y₁ := by
      change L (⟨γ s, hγmem s⟩ : H.linearLieSubalgebra) = ℓ Y₁
      rw [hL_apply ⟨γ s, hγmem s⟩]
      have hs := hℓconj ⟨TauCeti.expUnit (s • (X₁ : Matrix n n 𝕜)),
        expUnit_mem_of_mem_linearLieSubalgebra hH (H.linearLieSubalgebra.smul_mem s X₁.property)⟩ Y₁
      simpa only [γ, ← TauCeti.expUnit_neg, TauCeti.expUnit_coe, smul_neg] using hs
    have hLderiv :
        HasDerivAt (fun s : ℝ ↦ L (γ s)) (L ((X₁ : Matrix n n 𝕜) * Y₁ - Y₁ * X₁)) 0 :=
      (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt 0
        (TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg (X₁ : Matrix n n 𝕜) (Y₁ : Matrix n n 𝕜))
    have h0deriv : HasDerivAt (fun s : ℝ ↦ L (γ s)) 0 0 := by
      have hc : (fun s : ℝ ↦ L (γ s)) = fun _ ↦ ℓ Y₁ := funext hconst
      rw [hc]
      exact hasDerivAt_const (0 : ℝ) (ℓ Y₁)
    have heq : L ((X₁ : Matrix n n 𝕜) * Y₁ - (Y₁ : Matrix n n 𝕜) * X₁) = 0 :=
      hLderiv.unique h0deriv
    rw [← Ring.lie_def, ← LieSubalgebra.coe_bracket, hL_apply ⁅X₁, Y₁⁆] at heq
    exact heq
  -- `ker ℓ` is an ideal containing `[𝔤, 𝔤]`.
  have hℓ_derived (d : H.linearLieSubalgebra)
      (hd : d ∈ LieAlgebra.derivedSeries ℝ H.linearLieSubalgebra 1) : ℓ d = 0 := by
    let I : LieIdeal ℝ H.linearLieSubalgebra :=
      { toSubmodule := LinearMap.ker ℓ
        lie_mem := fun {x y} _ ↦ by
          change ℓ ⁅x, y⁆ = 0
          exact hℓbracket x y }
    have hle : LieAlgebra.derivedSeries ℝ H.linearLieSubalgebra 1 ≤ I := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
      intro a _ b _
      change ℓ ⁅a, b⁆ = 0
      exact hℓbracket a b
    exact hle hd
  -- Use §7.1 to decompose `X = z + d` with `z ∈ Z(𝔤)` and `d ∈ [𝔤, 𝔤]` both Hermitian.
  have h𝔤star : ∀ Y ∈ H.linearLieSubalgebra, Yᴴ ∈ H.linearLieSubalgebra := by
    intro Y hY
    simpa only [← Matrix.star_eq_conjTranspose] using H.star_mem_linearLieSubalgebra hH hstar hY
  have hcomplZD := H.linearLieSubalgebra.isCompl_center_derivedSeries_of_conjTranspose_mem h𝔤star
  have hX𝔤 : X ∈ H.linearLieSubalgebra :=
    (mem_hermitianLieSubmodule.1 (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).2
  have hXsa : IsSelfAdjoint X :=
    (mem_hermitianLieSubmodule.1 (splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX)).1
  let X𝔤 : H.linearLieSubalgebra := ⟨X, hX𝔤⟩
  have hmemSup :
      X𝔤 ∈ (LieAlgebra.center ℝ H.linearLieSubalgebra).toSubmodule ⊔
        (LieAlgebra.derivedSeries ℝ H.linearLieSubalgebra 1).toSubmodule := by
    rw [(LieSubmodule.isCompl_toSubmodule.mpr hcomplZD).sup_eq_top]
    trivial
  obtain ⟨z, hz, d, hd, hzd⟩ := Submodule.mem_sup.1 hmemSup
  let θ := H.linearLieSubalgebra.restrictNegConjTranspose h𝔤star
  have hθX : θ X𝔤 = -X𝔤 := Subtype.ext <| by
    simp [θ, X𝔤, hXsa.isHermitian.eq]
  have hθz_mem : θ z ∈ LieAlgebra.center ℝ H.linearLieSubalgebra := θ.apply_mem_center_iff.2 hz
  have hθd_mem : θ d ∈ LieAlgebra.derivedSeries ℝ H.linearLieSubalgebra 1 :=
    (θ.apply_mem_derivedSeries_iff 1).2 hd
  have hθsum : (θ z : H.linearLieSubalgebra) + θ d = -z + -d := by
    rw [← map_add, hzd, hθX, ← hzd, neg_add]
  have hz_eq_neg : θ z = -z := by
    have huniq := (LieSubmodule.isCompl_toSubmodule.mpr hcomplZD).disjoint
    rw [Submodule.disjoint_def] at huniq
    have hdiff : (θ z - (-z) : H.linearLieSubalgebra) = (-d - θ d : H.linearLieSubalgebra) := by
      have := congrArg (· - (-z + θ d)) hθsum
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hmemZ : θ z - (-z) ∈ LieAlgebra.center ℝ H.linearLieSubalgebra :=
      (LieAlgebra.center ℝ H.linearLieSubalgebra).sub_mem hθz_mem (neg_mem hz)
    have hmemD : θ z - (-z) ∈ LieAlgebra.derivedSeries ℝ H.linearLieSubalgebra 1 := by
      rw [hdiff]
      exact (LieAlgebra.derivedSeries ℝ H.linearLieSubalgebra 1).sub_mem (neg_mem hd) hθd_mem
    exact sub_eq_zero.1 (huniq _ hmemZ hmemD)
  have hz_sa : IsSelfAdjoint (z : Matrix n n 𝕜) := by
    have h1 := congrArg (fun u : H.linearLieSubalgebra ↦ (u : Matrix n n 𝕜)) hz_eq_neg
    simp only [θ, LieSubalgebra.coe_restrictNegConjTranspose_apply, NegMemClass.coe_neg,
      neg_inj] at h1
    exact h1
  -- The space `V` of Hermitian elements of `Z(𝔤)`.
  let V : Submodule ℝ (Matrix n n 𝕜) :=
    (LieAlgebra.center ℝ H.linearLieSubalgebra).toSubmodule.map
        H.linearLieSubalgebra.incl.toLinearMap ⊓
      selfAdjoint.submodule ℝ (Matrix n n 𝕜)
  have hzV : (z : Matrix n n 𝕜) ∈ V := ⟨Submodule.mem_map.2 ⟨z, hz, rfl⟩, hz_sa⟩
  have hV𝔤 (v : V) : (v : Matrix n n 𝕜) ∈ H.linearLieSubalgebra := by
    obtain ⟨w, _, hw⟩ := Submodule.mem_map.1 v.property.1
    rw [← hw]
    exact w.property
  have hVz (v : V) : (⟨(v : Matrix n n 𝕜), hV𝔤 v⟩ : H.linearLieSubalgebra) ∈
      LieAlgebra.center ℝ H.linearLieSubalgebra := by
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.1 v.property.1
    have : (⟨(v : Matrix n n 𝕜), hV𝔤 v⟩ : H.linearLieSubalgebra) = w := Subtype.ext hweq.symm
    rwa [this]
  let hℓV : V →ₗ[ℝ] ℝ :=
    { toFun v := ℓ ⟨(v : Matrix n n 𝕜), hV𝔤 v⟩
      map_add' u v := by
        have := ℓ.map_add ⟨u.val, hV𝔤 u⟩ ⟨v.val, hV𝔤 v⟩
        simpa using this
      map_smul' c v := by
        have := ℓ.map_smul c ⟨v.val, hV𝔤 v⟩
        simpa using this }
  -- Represent `ℓ|_V` by `W ∈ V` using the nondegenerate trace pairing on `V`.
  let BV := (TauCeti.reTraceForm 𝕜 n n).restrict V
  have hBV : BV.Nondegenerate := reTraceForm_restrict_nondegenerate V
  let W : V := (BV.toDual hBV).symm hℓV
  have hW (v : V) : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) v = ℓ ⟨v.val, hV𝔤 v⟩ := by
    change BV W v = hℓV v
    exact LinearMap.BilinForm.apply_toDual_symm_apply hℓV v
  -- Show `W ∈ F` using `H`-invariance of `ℓ` and unitary invariance of `reTraceForm`.
  have hWF : (W : Matrix n n 𝕜) ∈ H.splitCenterLieSubmodule := by
    refine mem_splitCenterLieSubmodule.2
      ⟨mem_hermitianLieSubmodule.2 ⟨W.property.2, hV𝔤 W⟩, fun Y hY ↦ ?_, fun h hh ↦ ?_⟩
    · have hcomm := (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra
        H.linearLieSubalgebra _).1 (hVz W) ⟨Y, hY⟩
      have h0 : (⟨Y, hY⟩ : H.linearLieSubalgebra).val * (W : Matrix n n 𝕜) -
          (W : Matrix n n 𝕜) * Y = 0 := congrArg Subtype.val hcomm
      exact (sub_eq_zero.1 h0).symm
    · -- Factor `h = k * expUnit M` (`k ∈ K_H`, `M ∈ 𝔭_H`); `expUnit M` commutes with `V`.
      let p := (H.cartanHomeomorphOfIsClosed hH hstar hfin).symm ⟨h, hh⟩
      let kU : GL n 𝕜 := Unitary.toUnits (p.1 : unitaryGroup n 𝕜)
      have hkU_mem : kU ∈ H := mem_unitaryPart.1 p.1.property
      have hcomm_exp (v : V) :
          Commute (TauCeti.expUnit (p.2 : Matrix n n 𝕜) : Matrix n n 𝕜) (v : Matrix n n 𝕜) := by
        have hp2 : (p.2 : Matrix n n 𝕜) ∈ H.linearLieSubalgebra :=
          (mem_hermitianLieSubmodule.1 p.2.property).2
        have hc := (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra
          H.linearLieSubalgebra _).1 (hVz v) ⟨p.2, hp2⟩
        have hcp : Commute (p.2 : Matrix n n 𝕜) (v : Matrix n n 𝕜) :=
          sub_eq_zero.1 (congrArg Subtype.val hc)
        rw [TauCeti.expUnit_coe]
        exact hcp.exp_left
      have h_eq : (h : Matrix n n 𝕜) =
          (kU : Matrix n n 𝕜) * (TauCeti.expUnit (p.2 : Matrix n n 𝕜) : Matrix n n 𝕜) := by
        have hfactor := congrArg (fun x : H ↦ ((x : GL n 𝕜) : Matrix n n 𝕜))
          ((H.cartanHomeomorphOfIsClosed hH hstar hfin).apply_symm_apply ⟨h, hh⟩)
        rw [val_cartanHomeomorphOfIsClosed_apply] at hfactor
        simpa [p, kU, TauCeti.expUnit_coe] using hfactor.symm
      have hk_conj (u : GL n 𝕜) (hu : u ∈ H) (hustar : ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) =
            (u : Matrix n n 𝕜)ᴴ) (v : V) :
          (u : Matrix n n 𝕜) * (v : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) ∈ V := by
        have hconj_v : (u : Matrix n n 𝕜) * (v : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) ∈
            H.linearLieSubalgebra :=
          H.conj_mem_linearLieSubalgebra hu (hV𝔤 v)
        refine ⟨Submodule.mem_map.2 ⟨⟨_, hconj_v⟩, ?_, rfl⟩, ?_⟩
        · refine (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra
            H.linearLieSubalgebra _).2 fun Y ↦ Subtype.ext ?_
          have hinvY := H.conj_mem_linearLieSubalgebra (H.inv_mem hu) Y.property
          have hc := (LieModule.mem_maxTrivSubmodule ℝ H.linearLieSubalgebra
            H.linearLieSubalgebra _).1 (hVz v) ⟨_, hinvY⟩
          have hc0 : (((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜)) * v -
              v * (((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜)) = 0 :=
            congrArg Subtype.val hc
          have hcEq : (((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜)) * v =
              v * (((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜)) :=
            sub_eq_zero.1 hc0
          rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, Ring.lie_def, sub_eq_zero]
          have huu : (u : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          calc
            (Y : Matrix n n 𝕜) *
                ((u : Matrix n n 𝕜) * (v : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜))
              = (u : Matrix n n 𝕜) *
                  ((((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜)) * v) *
                  ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := by
                rw [← Matrix.mul_assoc (u : Matrix n n 𝕜) _ (v : Matrix n n 𝕜),
                  ← Matrix.mul_assoc (u : Matrix n n 𝕜) _ (u : Matrix n n 𝕜),
                  ← Matrix.mul_assoc (u : Matrix n n 𝕜) _ (Y : Matrix n n 𝕜),
                  huu, Matrix.one_mul]
                simp only [Matrix.mul_assoc]
            _ = (u : Matrix n n 𝕜) *
                  (v * (((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * Y * (u : Matrix n n 𝕜))) *
                  ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := by
                rw [hcEq]
            _ = ((u : Matrix n n 𝕜) * (v : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) *
                  Y := by
                simp only [Matrix.mul_assoc]
                rw [huu, Matrix.mul_one]
        · change star ((u : Matrix n n 𝕜) * (v : Matrix n n 𝕜) *
              ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) =
            (u : Matrix n n 𝕜) * (v : Matrix n n 𝕜) * ((u⁻¹ : GL n 𝕜) : Matrix n n 𝕜)
          rw [Matrix.star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
            ← hustar, hustar, conjTranspose_conjTranspose, v.property.2.isHermitian.eq,
            Matrix.mul_assoc]
      have hkstar : ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = (kU : Matrix n n 𝕜)ᴴ := by
        rw [← Matrix.star_eq_conjTranspose]
        exact (Units.mem_unitary_iff_star_eq_inv.1 (p.1 : unitaryGroup n 𝕜).property).symm
      have hk_sa (v : V) :
          (kU : Matrix n n 𝕜) * (v : Matrix n n 𝕜) * ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜) ∈ V :=
        hk_conj kU hkU_mem hkstar v
      have hkW_eq :
          (kU : Matrix n n 𝕜) * (W : Matrix n n 𝕜) * ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = W := by
        let kWk : V := ⟨(kU : Matrix n n 𝕜) * (W : Matrix n n 𝕜) *
          ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜), hk_sa W⟩
        let dW : V := kWk - W
        have hzero : TauCeti.reTraceForm 𝕜 n n (dW : Matrix n n 𝕜) (dW : Matrix n n 𝕜) = 0 := by
          have hkU' : (kU⁻¹ : GL n 𝕜) ∈ H := H.inv_mem hkU_mem
          have hkstar' :
              ((kU⁻¹⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ := by
            rw [inv_inv, hkstar, conjTranspose_conjTranspose]
          let v' : V := ⟨((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜) * (dW : Matrix n n 𝕜) *
              (kU : Matrix n n 𝕜), by
            simpa only [inv_inv] using hk_conj (kU⁻¹) hkU' hkstar' dW⟩
          have hW_v' : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) v' =
              TauCeti.reTraceForm 𝕜 n n (kWk : Matrix n n 𝕜) dW := by
            have hinvH : ((kU⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ = kU := by
              rw [hkstar, conjTranspose_conjTranspose]
            simp only [TauCeti.reTraceForm_apply, v', kWk, conjTranspose_mul, ← hkstar, hinvH]
            congr 1
            simp only [← Matrix.mul_assoc]
            rw [trace_mul_comm _ (kU : Matrix n n 𝕜)]
            simp only [← Matrix.mul_assoc]
          have hconj_ℓ : ℓ ⟨v'.val, hV𝔤 v'⟩ = ℓ ⟨dW.val, hV𝔤 dW⟩ := by
            simpa [v'] using hℓconj ⟨kU⁻¹, hkU'⟩ ⟨dW.val, hV𝔤 dW⟩
          have hsub0 : TauCeti.reTraceForm 𝕜 n n (kWk : Matrix n n 𝕜) dW -
              TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) dW = 0 := by
            rw [← hW_v', hW v', hW dW, hconj_ℓ, sub_self]
          change TauCeti.reTraceForm 𝕜 n n ((kWk : Matrix n n 𝕜) - W) dW = 0
          rw [map_sub, LinearMap.sub_apply, hsub0]
        have hdW0 : (dW : Matrix n n 𝕜) = 0 := by
          by_contra hne
          exact (TauCeti.posDef_reTraceForm 𝕜 n n (dW : Matrix n n 𝕜) hne).ne' hzero
        exact sub_eq_zero.1 hdW0
      have hcomm_kU : Commute (kU : Matrix n n 𝕜) (W : Matrix n n 𝕜) := by
        rw [Commute, SemiconjBy]
        have := congrArg (· * (kU : Matrix n n 𝕜)) hkW_eq
        simpa [Matrix.mul_assoc, ← Units.val_mul] using this
      rw [h_eq]
      exact hcomm_kU.mul_left (hcomm_exp W)
  -- Combine `ℓ X = ℓ z + ℓ d = ℓ z = reTraceForm W z = 0`.
  have hW_X : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) X = 0 :=
    (mem_splitCenterOrthogonalLieSubmodule.1 hX).2 W hWF
  have hW_d : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) d = 0 :=
    H.linearLieSubalgebra.reTraceForm_center_derivedSeries_eq_zero h𝔤star
      (mem_center_of_mem_splitCenterLieSubmodule hWF) hd
  have hW_z : TauCeti.reTraceForm 𝕜 n n (W : Matrix n n 𝕜) z = 0 := by
    have hX_eq : X = (z : Matrix n n 𝕜) + d := congrArg Subtype.val hzd.symm
    rw [hX_eq, map_add, hW_d, add_zero] at hW_X
    exact hW_X
  have hℓX : ℓ X𝔤 = 0 := by
    rw [← hzd, map_add, hℓ_derived d hd, add_zero, ← hW ⟨z, hzV⟩, hW_z]
  exact hℓX

/-- **Knapp, Proposition 7.19 / Theorem 7.21.** The positive character kernel `⁰H` of a closed
subgroup `H ≤ GL n 𝕜` stable under conjugate transpose with finitely many connected components is
the kernel of `H.splitComponentHom`: `⁰H = ker (splitComponentHom H)`. -/
theorem positiveCharacterKernel_eq_ker_splitComponentHom (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    Subgroup.positiveCharacterKernel H = (H.splitComponentHom hH hstar hfin).toMonoidHom.ker := by
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom]
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    apply Subtype.ext
    by_contra hne
    have hpos : 0 < TauCeti.reTraceForm 𝕜 n n
        ((Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g) :
          H.splitCenterLieSubmodule) : Matrix n n 𝕜)
        ((Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g) :
          H.splitCenterLieSubmodule) : Matrix n n 𝕜) :=
      TauCeti.posDef_reTraceForm 𝕜 n n _ hne
    let Z : H.splitCenterLieSubmodule :=
      Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g)
    let χ := splitComponentPairingChar hH hstar hfin Z
    have h1 := mem_positiveCharacterKernel.1 hg χ.toMonoidHom χ.continuous
    have h0 : Multiplicative.toAdd (χ g) = 0 := toAdd_eq_zero.2 h1
    have h0' : TauCeti.reTraceForm 𝕜 n n (Z : Matrix n n 𝕜) (Z : Matrix n n 𝕜) = 0 := by
      simpa only [χ, splitComponentPairingChar, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, toAdd_ofAdd] using h0
    exact hpos.ne' h0'
  · intro g hg
    rw [mem_ker_splitComponentHom_iff hH hstar hfin] at hg
    refine mem_positiveCharacterKernel.2 fun φ hφ ↦ ?_
    let p := (H.cartanHomeomorphOfIsClosed hH hstar hfin).symm g
    let kH : H := ⟨Unitary.toUnits (p.1 : unitaryGroup n 𝕜), mem_unitaryPart.1 p.1.property⟩
    let aH : H := ⟨TauCeti.expUnit (p.2 : Matrix n n 𝕜),
      expUnit_mem_of_mem_linearLieSubalgebra hH (mem_hermitianLieSubmodule.1 p.2.property).2⟩
    have hg_eq : g = kH * aH := Subtype.ext <| Units.ext <| by
      have h1 := congrArg (fun x : H ↦ ((x : GL n 𝕜) : Matrix n n 𝕜))
        ((H.cartanHomeomorphOfIsClosed hH hstar hfin).apply_symm_apply g)
      rw [val_cartanHomeomorphOfIsClosed_apply] at h1
      change ((g : GL n 𝕜) : Matrix n n 𝕜) =
        ((kH : GL n 𝕜) : Matrix n n 𝕜) * ((aH : GL n 𝕜) : Matrix n n 𝕜)
      rw [TauCeti.expUnit_coe]
      exact h1.symm
    have hk1 : φ kH = 1 := by
      have hk_comp :=
        (H.maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed hH hstar hfin).prop
      have hk_le := Subgroup.le_positiveCharacterKernel_of_isCompact hk_comp
      have hk_mem : kH ∈ (unitarySubgroup (GL n 𝕜)).subgroupOf H := by
        rw [Subgroup.mem_subgroupOf, _root_.mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff]
        exact (p.1 : unitaryGroup n 𝕜).property
      exact mem_positiveCharacterKernel.1 (hk_le hk_mem) φ hφ
    have ha0 := positiveCharacterKernel_aux_exp_eq_zero hH hstar hfin hg φ hφ
    have ha1 : φ aH = 1 :=
      Multiplicative.toAdd.injective (by rw [toAdd_one]; exact ha0)
    rw [hg_eq, map_mul, hk1, ha1, mul_one]

/-- Membership in the positive character kernel `⁰H`, viewed inside `GL n 𝕜`, is equivalent to
the Cartan Hermitian factor lying in `𝔭₀ = H.splitCenterOrthogonalLieSubmodule`. -/
theorem mem_ambientPositiveCharacterKernel_iff_splitCenterOrthogonal
    (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) {g : GL n 𝕜} :
    g ∈ H.ambientPositiveCharacterKernel ↔
      ∃ k ∈ H.unitaryPart, ∃ X ∈ H.splitCenterOrthogonalLieSubmodule,
        (g : Matrix n n 𝕜) = ((k : unitaryGroup n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp X := by
  constructor
  · intro hg
    obtain ⟨x, hx, rfl⟩ := mem_ambientPositiveCharacterKernel.1 hg
    rw [positiveCharacterKernel_eq_ker_splitComponentHom hH hstar hfin,
      mem_ker_splitComponentHom_iff hH hstar hfin] at hx
    let p := (H.cartanHomeomorphOfIsClosed hH hstar hfin).symm x
    refine ⟨p.1, p.1.property, p.2, hx, ?_⟩
    have h1 := congrArg (fun u : H ↦ ((u : GL n 𝕜) : Matrix n n 𝕜))
      ((H.cartanHomeomorphOfIsClosed hH hstar hfin).apply_symm_apply x)
    rw [val_cartanHomeomorphOfIsClosed_apply] at h1
    exact h1.symm
  · rintro ⟨k, hk, X, hX, hcoe⟩
    have hXp : X ∈ H.hermitianLieSubmodule :=
      splitCenterOrthogonalLieSubmodule_le_hermitianLieSubmodule hX
    let p : H.unitaryPart × H.hermitianLieSubmodule := (⟨k, hk⟩, ⟨X, hXp⟩)
    let x : H := H.cartanHomeomorphOfIsClosed hH hstar hfin p
    have hx_coe : (x : GL n 𝕜) = g := Units.ext <| by
      rw [val_cartanHomeomorphOfIsClosed_apply]
      exact hcoe.symm
    refine mem_ambientPositiveCharacterKernel.2 ⟨x, ?_, hx_coe⟩
    rw [positiveCharacterKernel_eq_ker_splitComponentHom hH hstar hfin,
      mem_ker_splitComponentHom_iff hH hstar hfin]
    have hsymm : (H.cartanHomeomorphOfIsClosed hH hstar hfin).symm x = p :=
      (H.cartanHomeomorphOfIsClosed hH hstar hfin).symm_apply_apply p
    rw [hsymm]
    exact hX

/-- **Product decomposition of a closed self-adjoint linear group `H = ⁰H · exp F`.** Every
element `g ∈ H` factors uniquely as `g = h₀ * exp Z` with `h₀ ∈ ⁰H` and `Z ∈ F`. -/
theorem positiveCharacterKernel_mul_exp (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {g : GL n 𝕜}
    (hg : g ∈ H) :
    ∃! p : H.ambientPositiveCharacterKernel × H.splitCenterLieSubmodule,
      (g : Matrix n n 𝕜) =
        ((p.1 : GL n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp (p.2 : Matrix n n 𝕜) := by
  let gH : H := ⟨g, hg⟩
  let Z : H.splitCenterLieSubmodule := Multiplicative.toAdd (H.splitComponentHom hH hstar hfin gH)
  let aH : H := ⟨TauCeti.expUnit (Z : Matrix n n 𝕜),
    expUnit_mem_of_mem_splitCenterLieSubmodule hH Z.property⟩
  let h₀H : H := gH * aH⁻¹
  have hh₀_ker : h₀H ∈ (H.splitComponentHom hH hstar hfin).toMonoidHom.ker := by
    rw [MonoidHom.mem_ker]
    change H.splitComponentHom hH hstar hfin (gH * aH⁻¹) = 1
    rw [map_mul, map_inv]
    have ha : H.splitComponentHom hH hstar hfin aH = Multiplicative.ofAdd Z :=
      splitComponentHom_expUnit_mem_splitCenter hH hstar hfin Z
    rw [ha, ofAdd_toAdd]
    exact mul_inv_cancel _
  have hh₀_amb : (h₀H : GL n 𝕜) ∈ H.ambientPositiveCharacterKernel :=
    mem_ambientPositiveCharacterKernel.2
      ⟨h₀H, (positiveCharacterKernel_eq_ker_splitComponentHom hH hstar hfin).ge hh₀_ker, rfl⟩
  refine ⟨(⟨h₀H, hh₀_amb⟩, Z), ?_, ?_⟩
  · have hmul : g = (h₀H : GL n 𝕜) * TauCeti.expUnit (Z : Matrix n n 𝕜) := by
      have : gH = h₀H * aH := (inv_mul_cancel_right gH aH).symm
      exact Units.ext <| congrArg (fun x : H ↦ ((x : GL n 𝕜) : Matrix n n 𝕜)) this
    rw [hmul, Units.val_mul, TauCeti.expUnit_coe]
  · rintro ⟨⟨h₀', hh₀'⟩, Z'⟩ heq
    obtain ⟨x₀, hx₀, rfl⟩ := mem_ambientPositiveCharacterKernel.1 hh₀'
    have hg'_eq : gH = x₀ * ⟨TauCeti.expUnit (Z' : Matrix n n 𝕜),
        expUnit_mem_of_mem_splitCenterLieSubmodule hH Z'.property⟩ :=
      Subtype.ext <| Units.ext <| by
        simpa [gH, TauCeti.expUnit_coe] using heq
    have hx₀_ker : x₀ ∈ (H.splitComponentHom hH hstar hfin).toMonoidHom.ker :=
      (positiveCharacterKernel_eq_ker_splitComponentHom hH hstar hfin).le hx₀
    have hZ'_eq : Z' = Z := by
      apply Multiplicative.ofAdd.injective
      have := congrArg (H.splitComponentHom hH hstar hfin) hg'_eq
      have hx₀1 : H.splitComponentHom hH hstar hfin x₀ = 1 := MonoidHom.mem_ker.1 hx₀_ker
      rw [map_mul, hx₀1, one_mul, splitComponentHom_expUnit_mem_splitCenter] at this
      exact this.symm
    subst hZ'_eq
    have hx₀_eq : x₀ = h₀H :=
      mul_right_cancel (hg'_eq.symm.trans (inv_mul_cancel_right gH aH).symm)
    subst hx₀_eq
    rfl

/-- **Product decomposition for a self-adjoint closed linear group:** `H = ⁰H · exp F`. -/
theorem IsSelfAdjointLinearGroup.positiveCharacterKernel_mul_exp
    (hH : H.IsSelfAdjointLinearGroup) {g : GL n 𝕜} (hg : g ∈ H) :
    ∃! p : H.ambientPositiveCharacterKernel × H.splitCenterLieSubmodule,
      (g : Matrix n n 𝕜) =
        ((p.1 : GL n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp (p.2 : Matrix n n 𝕜) :=
  Subgroup.positiveCharacterKernel_mul_exp hH.isClosed hH.star_mem hH.finite_connectedComponents hg

/-- **Topological group decomposition `H ≃ₜ* ⁰H × Multiplicative F`:** every closed self-adjoint
linear group splits as the direct product of its positive character kernel `⁰H` and the vector
group `exp F`. -/
def positiveCharacterKernelProdContinuousMulEquiv (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    H ≃ₜ* Subgroup.positiveCharacterKernel H × Multiplicative H.splitCenterLieSubmodule where
  toFun g :=
    (⟨g * ⟨(TauCeti.expUnit ((Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g) :
        H.splitCenterLieSubmodule) : Matrix n n 𝕜))⁻¹, H.inv_mem
          (expUnit_mem_of_mem_splitCenterLieSubmodule hH
            (Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g)).property)⟩, by
      rw [positiveCharacterKernel_eq_ker_splitComponentHom hH hstar hfin, MonoidHom.mem_ker]
      change H.splitComponentHom hH hstar hfin _ = 1
      rw [map_mul]
      have hinv : (⟨(TauCeti.expUnit ((Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g) :
          H.splitCenterLieSubmodule) : Matrix n n 𝕜))⁻¹, H.inv_mem
            (expUnit_mem_of_mem_splitCenterLieSubmodule hH
              (Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g)).property)⟩ : H) =
          (⟨TauCeti.expUnit ((Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g) :
            H.splitCenterLieSubmodule) : Matrix n n 𝕜),
            expUnit_mem_of_mem_splitCenterLieSubmodule hH
              (Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g)).property⟩ : H)⁻¹ :=
        Subtype.ext rfl
      rw [hinv, map_inv, splitComponentHom_expUnit_mem_splitCenter, ofAdd_toAdd]
      exact mul_inv_cancel _⟩, H.splitComponentHom hH hstar hfin g)
  invFun p := (p.1 : H) *
    ⟨TauCeti.expUnit ((Multiplicative.toAdd p.2 : H.splitCenterLieSubmodule) : Matrix n n 𝕜),
      expUnit_mem_of_mem_splitCenterLieSubmodule hH (Multiplicative.toAdd p.2).property⟩
  left_inv g := Subtype.ext <| Units.ext <| by
    dsimp only
    simp only [Subgroup.coe_mul, inv_mul_cancel_right]
  right_inv p := by
    ext1
    · apply Subtype.ext
      let a : H := ⟨TauCeti.expUnit
          ((Multiplicative.toAdd p.2 : H.splitCenterLieSubmodule) : Matrix n n 𝕜),
        expUnit_mem_of_mem_splitCenterLieSubmodule hH (Multiplicative.toAdd p.2).property⟩
      have hZ : H.splitComponentHom hH hstar hfin ((p.1 : H) * a) = p.2 := by
        rw [map_mul]
        have hp1 : (p.1 : H) ∈ (H.splitComponentHom hH hstar hfin).toMonoidHom.ker :=
          (positiveCharacterKernel_eq_ker_splitComponentHom hH hstar hfin).le p.1.property
        have hp1' : H.splitComponentHom hH hstar hfin (p.1 : H) = 1 := MonoidHom.mem_ker.1 hp1
        rw [hp1', one_mul]
        exact (splitComponentHom_expUnit_mem_splitCenter hH hstar hfin _).trans (ofAdd_toAdd p.2)
      have ha_inv : (⟨(TauCeti.expUnit ((Multiplicative.toAdd
          (H.splitComponentHom hH hstar hfin ((p.1 : H) * a)) :
          H.splitCenterLieSubmodule) : Matrix n n 𝕜))⁻¹,
          H.inv_mem (expUnit_mem_of_mem_splitCenterLieSubmodule hH
            (Multiplicative.toAdd (H.splitComponentHom hH hstar hfin ((p.1 : H) * a))).property)⟩ :
          H) = a⁻¹ := by
        apply Subtype.ext
        rw [hZ]
        rfl
      change ((p.1 : H) * a) * _ = (p.1 : H)
      rw [ha_inv, mul_inv_cancel_right]
    · have hp1 : (p.1 : H) ∈ (H.splitComponentHom hH hstar hfin).toMonoidHom.ker :=
        (positiveCharacterKernel_eq_ker_splitComponentHom hH hstar hfin).le p.1.property
      have hp1' : H.splitComponentHom hH hstar hfin (p.1 : H) = 1 := MonoidHom.mem_ker.1 hp1
      dsimp only
      rw [map_mul, hp1', one_mul, splitComponentHom_expUnit_mem_splitCenter, ofAdd_toAdd]
  map_mul' g₁ g₂ := by
    ext1
    · apply Subtype.ext
      let Z₁ := Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g₁)
      let Z₂ := Multiplicative.toAdd (H.splitComponentHom hH hstar hfin g₂)
      let a₁ : H := ⟨TauCeti.expUnit (Z₁ : Matrix n n 𝕜),
        expUnit_mem_of_mem_splitCenterLieSubmodule hH Z₁.property⟩
      let a₂ : H := ⟨TauCeti.expUnit (Z₂ : Matrix n n 𝕜),
        expUnit_mem_of_mem_splitCenterLieSubmodule hH Z₂.property⟩
      let a₁₂ : H := ⟨TauCeti.expUnit ((Z₁ + Z₂ : H.splitCenterLieSubmodule) : Matrix n n 𝕜),
        expUnit_mem_of_mem_splitCenterLieSubmodule hH (Z₁ + Z₂).property⟩
      have ha₁₂ : a₁₂ = a₁ * a₂ := Subtype.ext <| by
        simpa [a₁₂, a₁, a₂] using TauCeti.expUnit_add_of_commute
          ((mem_splitCenterLieSubmodule.1 Z₁.property).2.1 Z₂
            (mem_linearLieSubalgebra_of_mem_splitCenterLieSubmodule Z₂.property))
      have ha₁_center : a₁ ∈ Subgroup.center H :=
        expUnit_mem_center_of_mem_splitCenterLieSubmodule hH Z₁.property
      have ha₁_inv_center : a₁⁻¹ ∈ Subgroup.center H :=
        (Subgroup.center H).inv_mem ha₁_center
      have ha₁_inv_comm : Commute a₁⁻¹ g₂ :=
        (Subgroup.mem_center_iff.1 ha₁_inv_center g₂).symm
      have ha₁_inv_comm_a₂ : Commute a₁⁻¹ a₂⁻¹ :=
        (Subgroup.mem_center_iff.1 ha₁_inv_center a₂⁻¹).symm
      have hhom : Multiplicative.toAdd (H.splitComponentHom hH hstar hfin (g₁ * g₂)) = Z₁ + Z₂ := by
        simp [Z₁, Z₂]
      change g₁ * g₂ * ⟨(TauCeti.expUnit ((Multiplicative.toAdd
        (H.splitComponentHom hH hstar hfin (g₁ * g₂)) :
        H.splitCenterLieSubmodule) : Matrix n n 𝕜))⁻¹, _⟩ = (g₁ * a₁⁻¹) * (g₂ * a₂⁻¹)
      have ha₁₂_inv : (⟨(TauCeti.expUnit ((Multiplicative.toAdd
          (H.splitComponentHom hH hstar hfin (g₁ * g₂)) :
          H.splitCenterLieSubmodule) : Matrix n n 𝕜))⁻¹,
          H.inv_mem (expUnit_mem_of_mem_splitCenterLieSubmodule hH
            (Multiplicative.toAdd (H.splitComponentHom hH hstar hfin (g₁ * g₂))).property)⟩ : H) =
          a₁₂⁻¹ := by
        apply Subtype.ext
        rw [hhom]
        rfl
      rw [ha₁₂_inv, ha₁₂, _root_.mul_inv_rev]
      calc
        g₁ * g₂ * (a₂⁻¹ * a₁⁻¹) = g₁ * ((g₂ * a₂⁻¹) * a₁⁻¹) := by simp only [mul_assoc]
        _ = g₁ * (a₁⁻¹ * (g₂ * a₂⁻¹)) := by
          rw [(Commute.mul_right ha₁_inv_comm ha₁_inv_comm_a₂).symm.eq]
        _ = (g₁ * a₁⁻¹) * (g₂ * a₂⁻¹) := by simp only [mul_assoc]
    · exact map_mul _ g₁ g₂
  continuous_toFun := by
    refine Continuous.prodMk ?_ (H.splitComponentHom hH hstar hfin).continuous
    refine Continuous.subtype_mk ?_ _
    refine continuous_mul.comp (continuous_id.prodMk ?_)
    refine Continuous.subtype_mk ?_ _
    exact continuous_inv.comp (TauCeti.continuous_expUnit.comp
      (continuous_subtypeVal.comp (continuous_toAdd.comp
        (H.splitComponentHom hH hstar hfin).continuous)))
  continuous_invFun := by
    refine continuous_mul.comp (continuous_subtypeVal.comp continuous_fst |>.prodMk ?_)
    refine Continuous.subtype_mk ?_ _
    exact TauCeti.continuous_expUnit.comp
      (continuous_subtypeVal.comp (continuous_toAdd.comp continuous_snd))

end PositiveKernel

/-! ### Closure properties of `⁰H` (§7.4) -/

section Closure

variable {H : Subgroup (GL n 𝕜)}

/-- If `H` is a closed self-adjoint linear group, then its positive character kernel `⁰H` is
again a closed self-adjoint linear group. -/
theorem IsSelfAdjointLinearGroup.ambientPositiveCharacterKernel
    (hH : H.IsSelfAdjointLinearGroup) :
    H.ambientPositiveCharacterKernel.IsSelfAdjointLinearGroup where
  isClosed := isClosed_ambientPositiveCharacterKernel hH.isClosed
  star_mem g hg := by
    let θ : H →* H :=
      { toFun x := ⟨(star x.val)⁻¹, H.inv_mem (hH.star_mem _ x.property)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' x y := Subtype.ext (by simp [star_mul, _root_.mul_inv_rev]) }
    have hθ_star : Continuous fun x : GL n 𝕜 ↦ star x := by
      refine Units.continuous_iff.2 ⟨continuous_star.comp Units.continuous_val, ?_⟩
      refine (continuous_star.comp (Units.continuous_val.comp continuous_inv)).congr fun x ↦ ?_
      change star ((x⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = (((star x)⁻¹ : GL n 𝕜) : Matrix n n 𝕜)
      rw [← Units.coe_star, star_inv]
    have hθ_cont : Continuous θ :=
      Continuous.subtype_mk
        (continuous_inv.comp (hθ_star.comp continuous_subtypeVal)) _
    obtain ⟨x, hx, rfl⟩ := mem_ambientPositiveCharacterKernel.1 hg
    have hθx : θ x ∈ Subgroup.positiveCharacterKernel H :=
      map_positiveCharacterKernel_le hθ_cont ⟨x, hx, rfl⟩
    have hinv : (θ x : GL n 𝕜) ∈ H.ambientPositiveCharacterKernel :=
      mem_ambientPositiveCharacterKernel.2 ⟨θ x, hθx, rfl⟩
    simpa [θ] using H.ambientPositiveCharacterKernel.inv_mem hinv
  finite_connectedComponents := by
    have : Finite (ConnectedComponents H) := hH.finite_connectedComponents
    let e := positiveCharacterKernelProdContinuousMulEquiv
      hH.isClosed hH.star_mem hH.finite_connectedComponents
    let q : H → H.ambientPositiveCharacterKernel := fun g ↦
      ⟨((e g).1 : H), mem_ambientPositiveCharacterKernel.2 ⟨(e g).1, (e g).1.property, rfl⟩⟩
    have hq_cont : Continuous q :=
      Continuous.subtype_mk
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp (continuous_fst.comp e.continuous)))
        _
    have hq_surj : Function.Surjective q := by
      rintro ⟨g, hg⟩
      obtain ⟨x, hx, rfl⟩ := mem_ambientPositiveCharacterKernel.1 hg
      refine ⟨e.symm (⟨x, hx⟩, 1), Subtype.ext ?_⟩
      simp [q]
    exact Finite.of_surjective hq_cont.connectedComponentsMap
      (hq_cont.connectedComponentsMap_surjective hq_surj)

/-- For a closed subgroup `H ≤ GL n 𝕜` stable under conjugate transpose with finitely many
connected components, the positive character kernel `⁰H` has trivial split component:
`F(⁰H) = ⊥`. -/
theorem splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot
    (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) :
    H.ambientPositiveCharacterKernel.splitCenterLieSubmodule = ⊥ := by
  rw [eq_bot_iff]
  intro Z hZ
  have h0_closed : IsClosed (H.ambientPositiveCharacterKernel : Set (GL n 𝕜)) :=
    isClosed_ambientPositiveCharacterKernel hH
  have hZp0 : Z ∈ H.ambientPositiveCharacterKernel.hermitianLieSubmodule :=
    splitCenterLieSubmodule_le_hermitianLieSubmodule hZ
  have hZpH : Z ∈ H.hermitianLieSubmodule := by
    obtain ⟨hZh, hZexp⟩ := (mem_hermitianLieSubmodule_iff h0_closed).1 hZp0
    exact (mem_hermitianLieSubmodule_iff hH).2
      ⟨hZh, fun t ↦ let ⟨h, hh, hcoe⟩ := hZexp t; ⟨h, ambientPositiveCharacterKernel_le H hh, hcoe⟩⟩
  have hZ_H : Z ∈ H.splitCenterLieSubmodule := by
    refine (mem_splitCenterLieSubmodule_iff_commute_group hH).2 ⟨hZpH, fun g hg ↦ ?_⟩
    obtain ⟨⟨⟨h₀, hh₀⟩, W⟩, hdecomp, -⟩ := positiveCharacterKernel_mul_exp hH hstar hfin hg
    have hcomm0 : Commute (h₀ : Matrix n n 𝕜) Z :=
      commute_of_mem_splitCenterLieSubmodule hZ hh₀
    have hcommW : Commute (NormedSpace.exp (W : Matrix n n 𝕜)) Z :=
      ((mem_splitCenterLieSubmodule.1 W.property).2.1 Z
        (mem_hermitianLieSubmodule.1 hZpH).2).exp_left
    rw [hdecomp]
    exact hcomm0.mul_left hcommW
  have hexpZ0 : TauCeti.expUnit Z ∈ H.ambientPositiveCharacterKernel :=
    expUnit_mem_of_mem_splitCenterLieSubmodule h0_closed hZ
  obtain ⟨x, hx, hx_coe⟩ := mem_ambientPositiveCharacterKernel.1 hexpZ0
  have hx_eq : x = ⟨TauCeti.expUnit Z, expUnit_mem_of_mem_splitCenterLieSubmodule hH hZ_H⟩ :=
    Subtype.ext hx_coe
  have hx_ker : H.splitComponentHom hH hstar hfin x = 1 :=
    MonoidHom.mem_ker.1 ((positiveCharacterKernel_eq_ker_splitComponentHom hH hstar hfin).le hx)
  rw [hx_eq, splitComponentHom_expUnit_mem_splitCenter hH hstar hfin ⟨Z, hZ_H⟩] at hx_ker
  have hZ_sub : (⟨Z, hZ_H⟩ : H.splitCenterLieSubmodule) = 0 :=
    Multiplicative.ofAdd.injective hx_ker
  exact congrArg Subtype.val hZ_sub

/-- Dot-notation version of
`Subgroup.splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot`. -/
theorem IsSelfAdjointLinearGroup.splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot
    (hH : H.IsSelfAdjointLinearGroup) :
    H.ambientPositiveCharacterKernel.splitCenterLieSubmodule = ⊥ :=
  Subgroup.splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot
    hH.isClosed hH.star_mem hH.finite_connectedComponents

/-- Taking the positive character kernel of a closed self-adjoint linear group is idempotent:
`⁰(⁰H) = ⁰H`. -/
theorem ambientPositiveCharacterKernel_ambientPositiveCharacterKernel
    (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) :
    H.ambientPositiveCharacterKernel.ambientPositiveCharacterKernel =
      H.ambientPositiveCharacterKernel := by
  refine le_antisymm (ambientPositiveCharacterKernel_le _) fun g hg ↦ ?_
  have h0_sa : H.ambientPositiveCharacterKernel.IsSelfAdjointLinearGroup :=
    IsSelfAdjointLinearGroup.ambientPositiveCharacterKernel ⟨hH, hstar, hfin⟩
  obtain ⟨⟨p, Z⟩, hp, -⟩ := h0_sa.positiveCharacterKernel_mul_exp hg
  have hZ0 : (Z : Matrix n n 𝕜) = 0 := by
    have hbot := splitCenterLieSubmodule_ambientPositiveCharacterKernel_eq_bot hH hstar hfin
    have hmem : (Z : Matrix n n 𝕜) ∈ (⊥ : Submodule ℝ (Matrix n n 𝕜)) := by
      rw [← hbot]
      exact Z.property
    exact (Submodule.mem_bot ℝ).1 hmem
  have hg_eq : g = (p : GL n 𝕜) := Units.ext <| by
    rw [hp, hZ0, NormedSpace.exp_zero, Matrix.mul_one]
  exact hg_eq ▸ p.property

/-- Dot-notation version of
`Subgroup.ambientPositiveCharacterKernel_ambientPositiveCharacterKernel`. -/
theorem IsSelfAdjointLinearGroup.ambientPositiveCharacterKernel_ambientPositiveCharacterKernel
    (hH : H.IsSelfAdjointLinearGroup) :
    H.ambientPositiveCharacterKernel.ambientPositiveCharacterKernel =
      H.ambientPositiveCharacterKernel :=
  Subgroup.ambientPositiveCharacterKernel_ambientPositiveCharacterKernel
    hH.isClosed hH.star_mem hH.finite_connectedComponents

end Closure

end Subgroup
