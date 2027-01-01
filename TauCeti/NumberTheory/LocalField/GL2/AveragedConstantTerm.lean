/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.MeasureTheory.Measure.Haar.Matrix.UpperUnitriangular
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.LocalField.Haar.Character
public import TauCeti.NumberTheory.LocalField.TateZeta.Basic
public import TauCeti.NumberTheory.LocalField.Units.FormMeasure
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.MeasureTheory.Group.ModularCharacter.GeneralLinearGroup
import TauCeti.MeasureTheory.Group.OrbitCutoff.Iwasawa
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.Valuation.ValuativeRel.ResidueCard
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.FinTwo
import TauCeti.Topology.Instances.Matrix

/-!
# Split orbital integrals and the unipotent integral on `GL₂` of a local field

Let `F` be a nonarchimedean local field, `T` the diagonal torus of `GL₂(F)`, `N` the group of the
matrices `n(x) = !![1, x; 0, 1]` and `K = GL₂(𝒪)`. For a continuous function `f` on `GL₂(F)` that is
compactly supported modulo the centre, let

`F_f(a) = ∫_K ∫_F f(k⁻¹ a n(x) k) dx dk`

be its averaged constant term. This file expresses two families of terms of the trace formula for
`GL₂` through values of `F_f`:

* the orbital integral of `f` at `γ = diag(t₀, t₁)` with `t₀ ≠ t₁` is a positive multiple of
  `|1 - t₁ / t₀|⁻¹ F_f(γ)`;
* the unipotent integral
  `θ(s, f) = (1 - q^{-(1 + s)}) ∫_{Fˣ} ∫_K f(k⁻¹ n(x) k) |x|^{1 + s} dk d^×x` has the value `F_f(1)`
  at `s = 0`, if `𝒪` has volume one for `dx`.

Hence all of them vanish if `F_f` vanishes on `T`, in particular if `f` is strongly cuspidal.
Conversely, `F_f` is continuous on `T`, so it vanishes on `T` if the orbital integrals at the
regular elements of `T` do.

## Main definitions

* `TauCeti.GL2.unipotentIntegral`: the unipotent integral `θ(s, f)`.

## Main results

* `TauCeti.GL2.lintegral_iwasawa`: integration over `GL₂(F)` in the coordinates `T N K`.
* `TauCeti.GL2.integral_orbitalMeasure_diagonal`: orbital integrals at regular diagonal elements.
* `TauCeti.GL2.continuous_averagedConstantTerm_diagonal`: continuity of `F_f` on `T`.
* `TauCeti.GL2.forall_averagedConstantTerm_diagonal_eq_zero_iff`: the averaged constant term
  vanishes on `T` if and only if these orbital integrals do.
* `TauCeti.GL2.averagedConstantTerm_smul_of_charpoly`: the averaged constant term of the product
  with a function of the characteristic polynomial.
* `TauCeti.GL2.unipotentIntegral_const_smul`, `TauCeti.GL2.unipotentIntegral_add`: linearity of
  `θ(s, f)` in `f`.
* `TauCeti.GL2.unipotentIntegral_mul_of_charpoly`: the unipotent integral of the product with a
  function of the characteristic polynomial.
* `TauCeti.GL2.unipotentIntegral_apply_zero`: the value `θ(0, f)`.
* `TauCeti.GL2.integral_orbitalMeasure_diagonal_eq_zero_iff`: the orbital integral at a regular
  diagonal element vanishes if and only if the averaged constant term does.
* `TauCeti.GL2.integral_orbitalMeasure_diagonal_eq_zero`,
  `TauCeti.GL2.unipotentIntegral_apply_zero_eq_zero`: vanishing for functions whose
  averaged constant term vanishes.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
* R. P. Langlands, *Base Change for GL(2)*, Annals of Mathematics Studies 96, Princeton University
  Press (1980), §10.
-/

public section

open HeckeRing.GLn MeasureTheory Measure Set Matrix ValuativeRel
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped ENNReal NNReal Pointwise Topology

namespace TauCeti

namespace GL2

open UpperUnitriangularGroup

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

/-! ### Integration in Iwasawa coordinates -/

section Iwasawa

variable (μ : Measure F) [μ.IsAddHaarMeasure]

/-- Conjugation by `diag(t₀, t₁)` multiplies integrals over `N` by `|t₁ / t₀|`. -/
theorem lintegral_finTwoMeasure_diagonal_conj (t : Fin 2 → Fˣ) (f : GL (Fin 2) F → ℝ≥0∞) :
    ∫⁻ n, f (GeneralLinearGroup.diagonal t * n * (GeneralLinearGroup.diagonal t)⁻¹)
        ∂finTwoMeasure μ =
      ((normalizedAbsoluteValue F ((t 1 / t 0 : Fˣ) : F) : ℝ≥0) : ℝ≥0∞) *
        ∫⁻ n, f n ∂finTwoMeasure μ := by
  have h (x : F) : GeneralLinearGroup.diagonal t * upperRightHom x *
      (GeneralLinearGroup.diagonal t)⁻¹ = upperRightHom (((t 0 / t 1 : Fˣ) : F) * x) := by
    rw [GeneralLinearGroup.upperRightHom_conj_of_upperTriangular (by simp)]
    simp
  rw [lintegral_finTwoMeasure_coe μ f, lintegral_finTwoMeasure_coe μ fun g ↦
    f (GeneralLinearGroup.diagonal t * g * (GeneralLinearGroup.diagonal t)⁻¹)]
  simp only [h]
  rw [lintegral_comp_mul_left_addHaar μ (Units.ne_zero _) fun x ↦ f (upperRightHom x),
    ← inv_div (t 1) (t 0), Units.val_inv_eq_inv_val, map_inv₀, NNRat.cast_inv,
    ENNReal.coe_inv (coe_normalizedAbsoluteValue_ne_zero (Units.ne_zero _)), inv_inv]

/-- For `γ = diag(t₀, t₁)` with `t₀ ≠ t₁`, the substitution `n⁻¹ γ n = γ n'` multiplies integrals
over `N` by `|1 - t₁ / t₀|⁻¹`. -/
theorem lintegral_finTwoMeasure_inv_mul_diagonal_mul {t : Fin 2 → Fˣ} (ht : t 0 ≠ t 1)
    (f : GL (Fin 2) F → ℝ≥0∞) :
    ∫⁻ n, f ((n : GL (Fin 2) F)⁻¹ * GeneralLinearGroup.diagonal t * n) ∂finTwoMeasure μ =
      ((normalizedAbsoluteValue F (1 - ((t 1 / t 0 : Fˣ) : F)) : ℝ≥0) : ℝ≥0∞)⁻¹ *
        ∫⁻ n, f (GeneralLinearGroup.diagonal t * n) ∂finTwoMeasure μ := by
  have h₀ : 1 - ((t 1 / t 0 : Fˣ) : F) ≠ 0 := by
    rw [sub_ne_zero, ← Units.val_one, Units.val_injective.ne_iff, ne_comm, Ne, div_eq_one]
    exact ht.symm
  rw [lintegral_finTwoMeasure_coe μ fun g ↦ f (g⁻¹ * GeneralLinearGroup.diagonal t * g),
    lintegral_finTwoMeasure_coe μ fun g ↦ f (GeneralLinearGroup.diagonal t * g)]
  simp only [upperRightHom_inv_mul_diagonal_mul]
  exact lintegral_comp_mul_left_addHaar μ h₀ fun x ↦
    f (GeneralLinearGroup.diagonal t * upperRightHom x)

variable (κ : Measure (integralGL 𝒪[F] F (Fin 2))) [κ.IsHaarMeasure]
  (ν : Measure (diagonalTorus F 2)) [ν.IsHaarMeasure]
  (η : Measure (GL (Fin 2) F)) [η.IsHaarMeasure]

/-- **The Iwasawa integration formula for `GL₂(F)`**, with its constant: in the coordinates
`g = t n k`, the product of Haar measures `dt dn dk` is the Haar measure `η` times
`κ(K) ν(T ∩ K) μ(𝒪) / η(K)`. -/
theorem lintegral_iwasawa {f : GL (Fin 2) F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ k, ∫⁻ t, ∫⁻ n, f (t * n * k) ∂finTwoMeasure μ ∂ν ∂κ =
      κ univ * ν ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (diagonalTorus F 2)) * μ 𝒪[F] /
        η (integralGL 𝒪[F] F (Fin 2)) * ∫⁻ g, f g ∂η := by
  have := (modularCharacter_eq_one_iff_isMulRightInvariant η).1
    GeneralLinearGroup.modularCharacter_eq_one
  have := (modularCharacter_eq_one_iff_isMulRightInvariant (finTwoMeasure μ)).1
    UpperUnitriangularGroup.modularCharacter_eq_one
  have : LocallyCompactSpace (diagonalTorus F 2) :=
    (isClosed_diagonalTorus (k := F) (n := 2)).locallyCompactSpace
  have : ν.IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  have hT (t : diagonalTorus F 2) :
      ∃ s : Fin 2 → Fˣ, GeneralLinearGroup.diagonal s = (t : GL (Fin 2) F) :=
    mem_diagonalTorus_iff_exists_diagGL.1 t.property
  choose s hs using hT
  have hO : finTwoMeasure μ ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (upperUnitriangularGroup _ F)) =
      μ 𝒪[F] := by
    rw [finTwoMeasure_apply]
    congr 1
    ext x
    rw [mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_subgroupOf, coe_finTwoContinuousMulEquiv_apply,
      mem_integralGL_integer_iff, ← AddChar.map_neg_eq_inv]
    simp [Fin.forall_fin_two]
  rw [← hO]
  refine lintegral_iwasawa_eq_of_isOpen (i := (diagonalTorus F 2).subtype)
    (w := fun t ↦ normalizedAbsoluteValue F ((s t 1 / s t 0 : Fˣ) : F)) η
    (isClosed_upperUnitriangularGroup _ _) (isOpen_integralGL_integer F (Fin 2))
    continuous_subtypeVal (fun g ↦ ?_) (fun t f _ ↦ ?_) (fun t n h ↦ ?_) hf
  · obtain ⟨u, hu, t, k, hk, rfl⟩ := (valuation F).exists_eq_mul_diagGL_mul_mem_integralGL g
    exact ⟨⟨u, hu⟩, ⟨_, mem_diagonalTorus_iff_exists_diagGL.2 ⟨t, rfl⟩⟩, ⟨k, hk⟩, rfl⟩
  · simp only [Subgroup.subtype_apply, ← hs t]
    rw [lintegral_finTwoMeasure_diagonal_conj]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := normalizedAbsoluteValue F _)).symm.trans (by norm_cast)
  · simp only [Subgroup.subtype_apply, ← hs t] at h ⊢
    exact diagonal_mem_integralGL_of_mul_mem n.property h

end Iwasawa

/-! ### Compactness -/

section Compact

variable (μ : Measure F) [μ.IsAddHaarMeasure] (κ : Measure (integralGL 𝒪[F] F (Fin 2)))
  [IsFiniteMeasure κ] {E : Type*} [NormedAddCommGroup E]

omit [BorelSpace F] [MeasurableSpace F] [MeasurableSpace (GL (Fin 2) F)]
  [BorelSpace (GL (Fin 2) F)] in
/-- If the support of `f` is compact modulo the centre, the function `n ↦ f(k⁻¹ a n k)` vanishes
outside a compact set that depends neither on the diagonal matrix `a` nor on `k ∈ GL₂(𝒪)`. -/
private theorem exists_isCompact_forall_inv_mul_diagonal_mul_mul_ne_zero {f : GL (Fin 2) F → E}
    {C : Set (GL (Fin 2) F)} (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F))) :
    ∃ Y : Set (upperUnitriangularGroup (Fin 2) F), IsCompact Y ∧
      ∀ (t : Fin 2 → Fˣ) (n : upperUnitriangularGroup (Fin 2) F) (k : integralGL 𝒪[F] F (Fin 2)),
        f ((k : GL (Fin 2) F)⁻¹ * (GeneralLinearGroup.diagonal t * n) * k) ≠ 0 → n ∈ Y := by
  have hK := isCompact_integralGL_integer F (Fin 2)
  obtain ⟨X, hX, h⟩ := exists_isCompact_forall_diagonal_mul_upperRightHom_mem
    ((hK.mul hC).mul hK)
  refine ⟨(fun x : F ↦ (finTwoContinuousMulEquiv (Multiplicative.ofAdd x) :
      upperUnitriangularGroup (Fin 2) F)) '' X,
    hX.image (finTwoContinuousMulEquiv.continuous.comp continuous_ofAdd), fun t n k hne ↦ ?_⟩
  refine ⟨(finTwoCoord n).toAdd, h t _ ?_, ?_⟩
  · obtain ⟨c, hc, z, hz, hcz⟩ := hfC hne
    rw [upperRightHom_toAdd_finTwoCoord]
    refine ⟨k * c * (k : GL (Fin 2) F)⁻¹,
      mul_mem_mul (mul_mem_mul k.property hc) (inv_mem k.property), z, hz, ?_⟩
    have hz' := Subgroup.mem_center_iff.1 hz (k : GL (Fin 2) F)⁻¹
    calc k * c * (k : GL (Fin 2) F)⁻¹ * z = k * (c * z) * (k : GL (Fin 2) F)⁻¹ := by
          rw [mul_assoc, hz']; simp only [mul_assoc]
      _ = _ := by rw [show c * z = _ from hcz]; group
  · exact Subtype.ext <| (coe_finTwoContinuousMulEquiv_apply _).trans
      (upperRightHom_toAdd_finTwoCoord n)

/-- For a continuous function `f` on `GL₂(F)` that is compactly supported modulo the centre and a
diagonal matrix `a`, the function `(n, k) ↦ f(k⁻¹ a n k)` is integrable on `N × K`. -/
theorem integrable_inv_mul_diagonal_mul_mul {f : GL (Fin 2) F → E} (hf : Continuous f)
    {C : Set (GL (Fin 2) F)} (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)))
    (t : Fin 2 → Fˣ) :
    Integrable (fun p : upperUnitriangularGroup (Fin 2) F × integralGL 𝒪[F] F (Fin 2) ↦
      f ((p.2 : GL (Fin 2) F)⁻¹ * (GeneralLinearGroup.diagonal t * p.1) * p.2))
        ((finTwoMeasure μ).prod κ) := by
  obtain ⟨Y, hY, h⟩ := exists_isCompact_forall_inv_mul_diagonal_mul_mul_ne_zero hC hfC
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (.intro (hY.prod isCompact_univ) fun p hp ↦ ?_)
  by_contra hne
  exact hp ⟨h t _ _ hne, mem_univ _⟩

/-- **The averaged constant term is continuous on the diagonal torus**, for a continuous function
that is compactly supported modulo the centre. -/
theorem continuous_averagedConstantTerm_diagonal [NormedSpace ℝ E] {f : GL (Fin 2) F → E}
    (hf : Continuous f) {C : Set (GL (Fin 2) F)} (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F))) :
    Continuous fun t ↦
      (finTwoMeasure μ).averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) := by
  obtain ⟨Y, hY, h⟩ := exists_isCompact_forall_inv_mul_diagonal_mul_mul_ne_zero hC hfC
  have heq (t : Fin 2 → Fˣ) :
      (finTwoMeasure μ).averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) =
        ∫ p in Y ×ˢ (univ : Set (integralGL 𝒪[F] F (Fin 2))),
          f ((p.2 : GL (Fin 2) F)⁻¹ * (GeneralLinearGroup.diagonal t * p.1) * p.2)
            ∂(finTwoMeasure μ).prod κ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        by_contra hne
        exact hp ⟨h t _ _ hne, mem_univ _⟩,
      averagedConstantTerm_def, ← integral_prod_symm _
        (integrable_inv_mul_diagonal_mul_mul μ κ hf hC hfC t)]
  simp only [heq]
  have : IsLocallyFiniteMeasure ((finTwoMeasure μ).prod κ) :=
    isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  refine continuous_parametric_integral_of_continuous ?_ (hY.prod isCompact_univ)
  have := continuous_diagGL (ι := Fin 2) (k := F)
  fun_prop

end Compact

/-! ### Split orbital integrals -/

section Orbital

variable (μ : Measure F) [μ.IsAddHaarMeasure] (κ : Measure (integralGL 𝒪[F] F (Fin 2)))
  [κ.IsHaarMeasure] (ν : Measure (diagonalTorus F 2)) [ν.IsHaarMeasure]
  (η : Measure (GL (Fin 2) F)) [η.IsHaarMeasure] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : GL (Fin 2) F → E} {C : Set (GL (Fin 2) F)} {t : Fin 2 → Fˣ}

omit [BorelSpace F] [BorelSpace (GL (Fin 2) F)] in
/-- The constant of `TauCeti.GL2.lintegral_iwasawa` is neither zero nor infinite. -/
private theorem iwasawaConstant_ne_zero_and_ne_top :
    κ univ * ν ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (diagonalTorus F 2)) * μ 𝒪[F] /
        η (integralGL 𝒪[F] F (Fin 2)) ≠ 0 ∧
      κ univ * ν ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (diagonalTorus F 2)) * μ 𝒪[F] /
        η (integralGL 𝒪[F] F (Fin 2)) ≠ ∞ := by
  have hK : IsOpen (integralGL 𝒪[F] F (Fin 2) : Set (GL (Fin 2) F)) :=
    isOpen_integralGL_integer F (Fin 2)
  have hK' := isCompact_integralGL_integer F (Fin 2)
  have hT : IsOpen ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (diagonalTorus F 2) :
      Set (diagonalTorus F 2)) := hK.preimage continuous_subtypeVal
  have hT' : IsCompact ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (diagonalTorus F 2) :
      Set (diagonalTorus F 2)) :=
    (isClosed_diagonalTorus (k := F) (n := 2)).isClosedEmbedding_subtypeVal.isCompact_preimage hK'
  exact ⟨ENNReal.div_ne_zero.2 ⟨mul_ne_zero
      (mul_ne_zero (NeZero.ne _) (hT.measure_pos ν ⟨1, one_mem _⟩).ne')
      (measure_integer_ne_zero μ), hK'.measure_lt_top.ne⟩,
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _)
      hT'.measure_lt_top.ne) (measure_integer_ne_top μ))
        (hK.measure_pos η ⟨1, one_mem _⟩).ne'⟩

/-- **Orbital integrals at regular diagonal elements.** Let `f` be continuous and compactly
supported modulo the centre, and let `γ = diag(t₀, t₁)` with `t₀ ≠ t₁`. The integral of
`f(g⁻¹ γ g)` over `T \ GL₂(F)`, for the quotient of the Haar measures `η` and `ν`, is
`|1 - t₁ / t₀|⁻¹ F_f(γ)` divided by the constant `κ(K) ν(T ∩ K) μ(𝒪) / η(K)` of
`TauCeti.GL2.lintegral_iwasawa`. -/
theorem integral_orbitalMeasure_diagonal (hf : Continuous f) (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)))
    (ht : Function.Injective t) :
    ∫ g, f g ∂η.orbitalMeasure ν (centralizer_diagGL_of_injective ht).ge =
      ((normalizedAbsoluteValue F (1 - ((t 1 / t 0 : Fˣ) : F)) : ℝ)⁻¹ /
        (κ univ * ν ((integralGL 𝒪[F] F (Fin 2)).subgroupOf (diagonalTorus F 2)) * μ 𝒪[F] /
          η (integralGL 𝒪[F] F (Fin 2))).toReal) •
        (finTwoMeasure μ).averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) := by
  have h01 : t 0 ≠ t 1 := ht.ne zero_ne_one
  have : SigmaCompactSpace (diagonalTorus F 2) :=
    (isClosed_diagonalTorus (k := F) (n := 2)).isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have : ν.IsMulRightInvariant := by open scoped IsMulCommutative in infer_instance
  have : HasOrbitCutoff ν (GL (Fin 2) F) := MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed ν
  obtain ⟨hc₀, hc⟩ := iwasawaConstant_ne_zero_and_ne_top μ κ ν η
  rw [integral_orbitalMeasure_eq_smul_averagedConstantTerm (lam := finTwoMeasure μ) (κ := κ) _
    hc₀ hc (fun g hg ↦ lintegral_iwasawa μ κ ν η hg)
    (fun g _ ↦ lintegral_finTwoMeasure_inv_mul_diagonal_mul μ h01 g)
    hf.aestronglyMeasurable (integrable_inv_mul_diagonal_mul_mul μ κ hf hC hfC t),
    ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.coe_toReal]
  norm_cast

/-- The orbital integral at a regular diagonal element `γ` vanishes if and only if the averaged
constant term vanishes at `γ`. -/
theorem integral_orbitalMeasure_diagonal_eq_zero_iff (hf : Continuous f) (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)))
    (ht : Function.Injective t) :
    ∫ g, f g ∂η.orbitalMeasure ν (centralizer_diagGL_of_injective ht).ge = 0 ↔
      (finTwoMeasure μ).averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) = 0 := by
  rw [integral_orbitalMeasure_diagonal μ κ ν η hf hC hfC ht, smul_eq_zero_iff_right]
  refine div_ne_zero (inv_ne_zero ?_)
    (ENNReal.toReal_ne_zero.2 (iwasawaConstant_ne_zero_and_ne_top μ κ ν η))
  simpa [sub_eq_zero, eq_div_iff] using Units.val_injective.ne (ht.ne zero_ne_one : t 0 ≠ t 1)

/-- The orbital integral at a regular diagonal element `γ` vanishes if the averaged constant term
vanishes at `γ`. -/
theorem integral_orbitalMeasure_diagonal_eq_zero (hf : Continuous f) (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)))
    (ht : Function.Injective t)
    (h : (finTwoMeasure μ).averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) = 0) :
    ∫ g, f g ∂η.orbitalMeasure ν (centralizer_diagGL_of_injective ht).ge = 0 :=
  (integral_orbitalMeasure_diagonal_eq_zero_iff μ κ ν η hf hC hfC ht).2 h

/-- **The averaged constant term vanishes if and only if the split orbital integrals do**, for
continuous functions which are compactly supported modulo the centre. The orbital integrals are
those at the regular elements of the diagonal torus; the value at a scalar matrix is a limit of
values at regular elements. -/
theorem forall_averagedConstantTerm_diagonal_eq_zero_iff (hf : Continuous f) (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F))) :
    (∀ t, (finTwoMeasure μ).averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) = 0) ↔
      ∀ (t : Fin 2 → Fˣ) (ht : Function.Injective t),
        ∫ g, f g ∂η.orbitalMeasure ν (centralizer_diagGL_of_injective ht).ge = 0 := by
  refine ⟨fun h t ht ↦ integral_orbitalMeasure_diagonal_eq_zero μ κ ν η hf hC hfC ht (h t),
    fun h t ↦ ?_⟩
  replace h {s : Fin 2 → Fˣ} (hs : s 0 ≠ s 1) :=
    have hs' : Function.Injective s := by
      simpa [Function.Injective, Fin.forall_fin_two, eq_comm] using hs
    (integral_orbitalMeasure_diagonal_eq_zero_iff μ κ ν η hf hC hfC hs').1 (h s hs')
  by_cases ht : t 0 = t 1
  swap
  · exact h ht
  -- The matrices `diag(t₀, t₁ c)` with `c ≠ 1` are regular, and they tend to `diag(t₀, t₁)`.
  have hcont := (continuous_averagedConstantTerm_diagonal μ κ hf hC hfC).comp
    (continuous_const.mul (continuous_mulSingle (A := fun _ : Fin 2 ↦ Fˣ) 1) :
      Continuous fun c : Fˣ ↦ t * Pi.mulSingle 1 c)
  have hdense := (dense_compl_singleton (1 : F)).preimage
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).isOpenMap
  have := hcont.ext_on hdense continuous_const (g := fun _ ↦ 0)
    fun c hc ↦ h (by simpa [ht] using hc)
  simpa using congrFun this 1

end Orbital

/-! ### Products with functions of the characteristic polynomial -/

/-- If `Φ g` depends only on the characteristic polynomial of `g`, multiplication by `Φ` multiplies
the averaged constant term at a diagonal matrix by the value of `Φ` there. Here the average can be
over any subgroup `K`. -/
theorem averagedConstantTerm_smul_of_charpoly {k : Type*} [CommRing k]
    [MeasurableSpace (GL (Fin 2) k)] {K : Subgroup (GL (Fin 2) k)} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [CompleteSpace E] (lam : Measure (upperUnitriangularGroup (Fin 2) k)) (κ : Measure K)
    (f : GL (Fin 2) k → 𝕜) {Φ : GL (Fin 2) k → E}
    (hΦ : ∀ g h : GL (Fin 2) k, g.val.charpoly = h.val.charpoly → Φ g = Φ h) (t : Fin 2 → kˣ) :
    lam.averagedConstantTerm κ (fun g ↦ f g • Φ g) (GeneralLinearGroup.diagonal t) =
      lam.averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) •
        Φ (GeneralLinearGroup.diagonal t) := by
  refine averagedConstantTerm_smul_of_forall lam κ f fun k n ↦ hΦ _ _ ?_
  rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj', Units.val_mul,
    GeneralLinearGroup.coe_diagonal_apply]
  exact (UpperUnitriangularGroup.mem_iff.1 n.property).charpoly_diagonal_mul _

/-! ### The unipotent integral -/

section Unipotent

variable (κ : Measure (integralGL 𝒪[F] F (Fin 2)))

/-- The **unipotent integral**
`θ(s, f) = (1 - q^{-(1 + s)}) ∫_{Fˣ} ∫_K f(k⁻¹ n(x) k) |x|^{1 + s} dk d^×x` of a function `f` on
`GL₂(F)`, for `n(x) = !![1, x; 0, 1]` and the Haar measure `d^×x` that gives `𝒪ˣ` volume one. It is
the Tate integral of `x ↦ ∫_K f(k⁻¹ n(x) k) dk` at `1 + s` divided by the local zeta factor. -/
noncomputable def unipotentIntegral (f : GL (Fin 2) F → ℂ) (s : ℂ) : ℂ :=
  (1 - (Nat.card 𝓀[F] : ℂ) ^ (-(1 + s))) *
    TateZeta.localZetaIntegral (unitsHaar F) (fun x ↦ (normalizedAbsoluteValue F x : ℝ)) 1
      (fun x ↦ ∫ k, f ((k : GL (Fin 2) F)⁻¹ * upperRightHom x * k) ∂κ) (1 + s)

omit [BorelSpace (GL (Fin 2) F)] in
theorem unipotentIntegral_def (f : GL (Fin 2) F → ℂ) (s : ℂ) :
    unipotentIntegral κ f s = (1 - (Nat.card 𝓀[F] : ℂ) ^ (-(1 + s))) *
      TateZeta.localZetaIntegral (unitsHaar F) (fun x ↦ (normalizedAbsoluteValue F x : ℝ)) 1
        (fun x ↦ ∫ k, f ((k : GL (Fin 2) F)⁻¹ * upperRightHom x * k) ∂κ) (1 + s) :=
  (rfl)

omit [BorelSpace (GL (Fin 2) F)] in
@[simp]
theorem unipotentIntegral_zero : unipotentIntegral κ (0 : GL (Fin 2) F → ℂ) = 0 := by
  ext s
  simp [unipotentIntegral_def, TateZeta.localZetaIntegral_def]

omit [BorelSpace (GL (Fin 2) F)] in
@[simp]
theorem unipotentIntegral_const_smul (c : ℂ) (f : GL (Fin 2) F → ℂ) :
    unipotentIntegral κ (c • f) = c • unipotentIntegral κ f := by
  ext s
  simp only [unipotentIntegral_def, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    TateZeta.localZetaIntegral_const_mul]
  ring

omit [BorelSpace (GL (Fin 2) F)] in
/-- If `Φ g` depends only on the characteristic polynomial of `g`, multiplication by `Φ` multiplies
the unipotent integral by `Φ 1`. -/
theorem unipotentIntegral_mul_of_charpoly (f : GL (Fin 2) F → ℂ) {Φ : GL (Fin 2) F → ℂ}
    (hΦ : ∀ g h : GL (Fin 2) F, g.val.charpoly = h.val.charpoly → Φ g = Φ h) (s : ℂ) :
    unipotentIntegral κ (fun g ↦ f g * Φ g) s = unipotentIntegral κ f s * Φ 1 := by
  have h (x : F) (k : integralGL 𝒪[F] F (Fin 2)) :
      Φ ((k : GL (Fin 2) F)⁻¹ * upperRightHom x * k) = Φ 1 := hΦ _ _ <| by
    rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj']
    simp [charpoly_fin_two, one_add_one_eq_two]
  have hsmul : unipotentIntegral κ (fun g ↦ f g * Φ g) s = unipotentIntegral κ (Φ 1 • f) s := by
    simp only [unipotentIntegral_def, h, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hsmul, unipotentIntegral_const_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [BorelSpace (GL (Fin 2) F)] in
/-- The unipotent integral is additive at `s`, for functions for which the integrals over `K` and
`Fˣ` converge absolutely. -/
theorem unipotentIntegral_add {f g : GL (Fin 2) F → ℂ} {s : ℂ}
    (hf : ∀ x : Fˣ, Integrable (fun k : integralGL 𝒪[F] F (Fin 2) ↦
      f ((k : GL (Fin 2) F)⁻¹ * upperRightHom (x : F) * k)) κ)
    (hg : ∀ x : Fˣ, Integrable (fun k : integralGL 𝒪[F] F (Fin 2) ↦
      g ((k : GL (Fin 2) F)⁻¹ * upperRightHom (x : F) * k)) κ)
    (hf' : Integrable (fun x : Fˣ ↦
      (∫ k, f ((k : GL (Fin 2) F)⁻¹ * upperRightHom (x : F) * k) ∂κ) *
        ((normalizedAbsoluteValue F x : ℝ) : ℂ) ^ (1 + s)) (unitsHaar F))
    (hg' : Integrable (fun x : Fˣ ↦
      (∫ k, g ((k : GL (Fin 2) F)⁻¹ * upperRightHom (x : F) * k) ∂κ) *
        ((normalizedAbsoluteValue F x : ℝ) : ℂ) ^ (1 + s)) (unitsHaar F)) :
    unipotentIntegral κ (f + g) s = unipotentIntegral κ f s + unipotentIntegral κ g s := by
  have h (φ : GL (Fin 2) F → ℂ) : unipotentIntegral κ φ s =
      (1 - (Nat.card 𝓀[F] : ℂ) ^ (-(1 + s))) *
        ∫ x : Fˣ, (∫ k, φ ((k : GL (Fin 2) F)⁻¹ * upperRightHom (x : F) * k) ∂κ) *
          ((normalizedAbsoluteValue F x : ℝ) : ℂ) ^ (1 + s) ∂unitsHaar F := by
    simp [unipotentIntegral_def, TateZeta.localZetaIntegral_def]
  rw [h, h, h, ← mul_add, ← integral_add hf' hg']
  simp only [Pi.add_apply, integral_add (hf _) (hg _), add_mul]

variable (μ : Measure F) [μ.IsAddHaarMeasure] [IsFiniteMeasure κ] {f : GL (Fin 2) F → ℂ}
  {C : Set (GL (Fin 2) F)}

/-- **The unipotent integral at `s = 0`** is the value at `1` of the averaged constant term, divided
by the volume of `𝒪`, for `f` continuous and compactly supported modulo the centre. -/
theorem unipotentIntegral_apply_zero (hf : Continuous f) (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F))) :
    unipotentIntegral κ f 0 =
      (μ 𝒪[F]).toReal⁻¹ • (finTwoMeasure μ).averagedConstantTerm κ f 1 := by
  have hi := integrable_inv_mul_diagonal_mul_mul μ κ hf hC hfC 1
  have h_swap : (finTwoMeasure μ).averagedConstantTerm κ f 1 =
      ∫ x, ∫ k, f ((k : GL (Fin 2) F)⁻¹ * upperRightHom x * k) ∂κ ∂μ := by
    rw [averagedConstantTerm_def,
      ← integral_finTwoMeasure_coe μ fun g ↦ ∫ k, f ((k : GL (Fin 2) F)⁻¹ * g * k) ∂κ]
    simp only [map_one, one_mul] at hi
    simpa only [one_mul] using (integral_integral_swap hi).symm
  have h_form := integral_unitsFormMeasure μ fun x ↦
    ∫ k, f ((k : GL (Fin 2) F)⁻¹ * upperRightHom x * k) ∂κ
  rw [unitsFormMeasure_eq_smul_unitsHaar, integral_smul_measure] at h_form
  rw [h_swap, ← h_form, unipotentIntegral_def, TateZeta.localZetaIntegral_def]
  have hq : (1 - (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹).toReal = 1 - (Nat.card 𝓀[F] : ℝ)⁻¹ := by
    rw [one_sub_inv_natCard_residueField_eq_ofReal,
      ENNReal.toReal_ofReal one_sub_inv_natCard_residueField_pos.le]
  have hO : (μ 𝒪[F]).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨measure_integer_ne_zero μ, measure_integer_ne_top μ⟩
  rw [ENNReal.toReal_mul, hq, mul_comm _ (μ 𝒪[F]).toReal, mul_smul, inv_smul_smul₀ hO]
  simp [Complex.cpow_neg_one]

/-- The value `θ(0, f)` of the unipotent integral vanishes if the averaged constant term vanishes at
`1`. -/
theorem unipotentIntegral_apply_zero_eq_zero (hf : Continuous f) (hC : IsCompact C)
    (hfC : Function.support f ⊆ C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)))
    (h : (finTwoMeasure μ).averagedConstantTerm κ f 1 = 0) : unipotentIntegral κ f 0 = 0 := by
  rw [unipotentIntegral_apply_zero κ μ hf hC hfC, h, smul_zero]

end Unipotent

end GL2

end TauCeti
