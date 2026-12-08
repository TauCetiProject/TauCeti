/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.ArtinSchreier.Lang

import Mathlib.FieldTheory.KrullTopology
import TauCeti.Analysis.Normed.Field.IsAlgClosed
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Galois
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Perfectoid.PreTilt.FrobeniusResidue

/-!
# Unramified period units for continuous `ℚ̄_p`-valued characters

Let `Γ` be a topological group equipped with an open embedding `j : Γ →* Gal(ℚ̄_p / ℚ_p)` and let
`ν : Γ →* ℚ̄_pˣ` be a continuous character that is trivial on inertia near `1`. Using Lang's
equation over `A_inf = W(PreTilt 𝓞_ℂ_[p] p)` (`TauCeti.WittVector.exists_unramified_period`), we
construct a coefficient ring `O : PadicAlgCl.CoeffRing p` (the ring of integers of a finite Galois
extension of `ℚ_p` in `ℚ̄_p`) and a unit `y ∈ (A_inf ⊗[ℤ_p] O)ˣ` such that:

* every Weil pair `(s, k)` (meaning `s⁻¹` is a Frobenius for `p ^ k` on `𝒪[ℚ̄_p]`) satisfies
  `φ ^ k (s • y) = y`, and
* for `g` near `1` in `Γ`, `j g` multiplies `y` by `1 ⊗ ν g⁻¹`.

## Main results

* `TauCeti.PadicAlgCl.exists_fixingSubgroup_of_isOpenEmbedding`: shrinks the domain of a continuous
  character trivial on inertia near `1` to `K.fixingSubgroup` for a finite extension `K / ℚ_p`.
* `TauCeti.PadicComplexInt.exists_unramified_period_coeffRing`: specialization of Lang's equation
  to `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_p] O`.
* `TauCeti.PadicComplexInt.fontaineThetaTensor`: the specialization ring homomorphism
  `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_p] O →+* ℂ_p`, with `fontaineThetaTensor_tmul`,
  `fontaineThetaTensor_one_tmul`, `fontaineThetaTensor_mapTensor_tmul`, and
  `continuous_fontaineThetaTensor_mapTensor`.
* `TauCeti.PadicComplexInt.exists_period_of_character`: existence of the coefficient ring `O` and
  unit period `y ∈ A_inf ⊗[ℤ_p] O` for a continuous character `ν : Γ →* ℚ̄_pˣ` trivial on inertia
  near `1`.

## Provenance

Adapted from `New.Period.exists_root_near_one`, `New.Period.exists_isFrob_and_dense`, and
`New.Period.exists_period_of_character` in `src/Lib/PadicHodge/Characters.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* B. Conrad, *Lifting global representations with local properties* (preprint, 2011), Appendix B.
* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968), III, Appendix.
-/

public section

open Filter Topology TensorProduct
open scoped TensorProduct WittVector

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- For an open embedding `j : Γ →* Gal(ℚ̄_p / ℚ_p)` and a continuous character `ν : Γ →* ℚ̄_pˣ`
trivial on inertia near `1`, there is a finite extension `K / ℚ_p` in `ℚ̄_p` whose fixing subgroup
lies in `Set.range j` and on which `ν` is trivial on inertia and satisfies `‖1 - ν g‖ < 1`. -/
theorem exists_fixingSubgroup_of_isOpenEmbedding
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) :
    ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧
      ∀ s ∈ K.fixingSubgroup, s ∈ Set.range j ∧ ∀ g : Γ, j g = s →
        ((PadicAlgCl.integerValuationSubring p).IsFrob
            (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) ∧
          ‖1 - (ν g : PadicAlgCl p)‖ < 1 := by
  have hclose : ∀ᶠ g : Γ in 𝓝 1, ‖1 - (ν g : PadicAlgCl p)‖ < 1 := by
    simpa [dist_eq_norm'] using Metric.continuous_iff'.mp (Units.continuous_val.comp hν) 1 1 one_pos
  have hnhds : Filter.comap j (𝓝 1) = 𝓝 (1 : Γ) := by
    simpa [map_one] using (hj.nhds_eq_comap 1).symm
  have h2 : {g : Γ | ((PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) ∧
      ‖1 - (ν g : PadicAlgCl p)‖ < 1} ∈ Filter.comap j (𝓝 1) := by
    rw [hnhds]; exact hν_inertia.and hclose
  rcases Filter.mem_comap.mp h2 with ⟨V, hV, hVj⟩
  have hmem : {s | s ∈ Set.range j ∧ ∀ g : Γ, j g = s →
      ((PadicAlgCl.integerValuationSubring p).IsFrob
          (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) ∧
        ‖1 - (ν g : PadicAlgCl p)‖ < 1} ∈ 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) := by
    refine Filter.mem_of_superset (Filter.inter_mem (hj.isOpen_range.mem_nhds ⟨1, map_one j⟩) hV) ?_
    rintro s ⟨hs_range, hsV⟩
    exact ⟨hs_range, fun g hgs ↦ hVj (by simpa [hgs] using hsV)⟩
  obtain ⟨K, hKfin, hKsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).mp hmem
  exact ⟨K, hKfin, fun s hs ↦ hKsub hs⟩

end TauCeti.PadicAlgCl

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- Specialization of `TauCeti.WittVector.exists_unramified_period` to
`A_inf = W(PreTilt 𝓞_ℂ_[p] p)` and a coefficient ring `O : PadicAlgCl.CoeffRing p`. -/
theorem exists_unramified_period_coeffRing
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {O : PadicAlgCl.CoeffRing p} (a₀ : O.val) (hnilp : ∃ e : ℕ, (p : O.val) ∣ (1 - a₀) ^ e) :
    ∃ y : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val,
      IsUnit y ∧
      (∀ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∃ o : O.val,
        TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) y =
          (1 ⊗ₜ[ℤ_[p]] o) * y) ∧
      (∀ (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (k : ℕ),
        (PadicAlgCl.integerValuationSubring p).IsFrob
          (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) s⁻¹ →
        (TauCeti.WittVector.frobeniusTensor p (PreTilt 𝓞_ℂ_[p] p) O.val ^ k)
          (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) y) = y ∧
        TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) y =
          (1 ⊗ₜ[ℤ_[p]] (a₀ ^ k)) * y) := by
  let _ := galoisPreTiltAction (p := p) (K := ℚ_[p])
  obtain ⟨y, hy, -, hline, hweil⟩ := TauCeti.WittVector.exists_unramified_period
    (p := p) (k := PreTilt 𝓞_ℂ_[p] p) (T := O.val) a₀ hnilp
    (G := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (PreTilt.residue 𝓞_ℂ_[p] p)
  have htoHom : ∀ s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (PreTilt 𝓞_ℂ_[p] p) s =
        PreTilt.map p (galoisEquiv s).toRingHom := fun s ↦
    RingHom.ext fun x ↦ galoisPreTiltAction_smul_def (K := ℚ_[p]) s x
  refine ⟨y, hy, fun s ↦ ?_, fun s k hs ↦ ?_⟩
  · obtain ⟨o, ho⟩ := hline 0 s
    exact ⟨o, by simpa only [pow_zero, AlgHom.one_apply, htoHom] using ho⟩
  · have hs' : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) s⁻¹ :=
      PadicAlgCl.integerValuationSubring_eq_normedField_valuationSubring (p := p) ▸ hs
    simpa only [htoHom] using hweil s k fun x ↦ by
      have hsmul : s • x = PreTilt.map p (galoisEquiv s).toRingHom x :=
        galoisPreTiltAction_smul_def (K := ℚ_[p]) s x
      rw [hsmul]
      exact PreTilt.residue_map_pow_prime_pow (fun b ↦ by
        simpa only [RingEquiv.symm_apply_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe] using galoisEquiv_symm_sub_pow_mem_maximalIdeal hs' (galoisEquiv s b)) x

/-- The ring homomorphism `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O →+* ℂ_[p]` induced by Fontaine's
map `θ` and the inclusion `O ⊆ PadicAlgCl p ↪ ℂ_[p]`. -/
noncomputable def fontaineThetaTensor
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) :
    WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val →+* ℂ_[p] :=
  let _ : Algebra ℤ_[p] ℂ_[p] :=
    ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let θ_hom : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] ℂ_[p] :=
    { (𝓞_ℂ_[p].subtype.comp (WittVector.fontaineTheta 𝓞_ℂ_[p] p)) with
      commutes' := fun r ↦ by
        have h1 := DFunLike.congr_fun
          (PadicInt.ringHom_eq_of_isHausdorff
            ((WittVector.fontaineTheta 𝓞_ℂ_[p] p).comp
              (algebraMap ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))))
            (PadicComplex.integralCoefficientMap p)) r
        exact (congrArg (fun a : 𝓞_ℂ_[p] ↦ (a : ℂ_[p])) h1).trans
          (PadicComplex.integralCoefficientMap_coe p r) }
  let ιO : O.val →ₐ[ℤ_[p]] ℂ_[p] :=
    { ((algebraMap (PadicAlgCl p) ℂ_[p]).comp O.val.val.toRingHom) with
      commutes' := fun r ↦ by
        simp [RingHom.algebraMap_toAlgebra,
          IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
          ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]] }
  (Algebra.TensorProduct.lift θ_hom ιO (fun _ _ ↦ mul_comm _ _)).toRingHom

/-- On pure tensors, `fontaineThetaTensor` multiplies Fontaine's `θ` by the inclusion of `O`. -/
@[simp]
theorem fontaineThetaTensor_tmul
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (o : O.val) :
    fontaineThetaTensor O (w ⊗ₜ[ℤ_[p]] o) =
      (WittVector.fontaineTheta 𝓞_ℂ_[p] p w : ℂ_[p]) *
        algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p) := by
  let _ : Algebra ℤ_[p] ℂ_[p] :=
    ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  dsimp only [fontaineThetaTensor]
  exact Algebra.TensorProduct.lift_tmul _ _ _ w o

/-- On `1 ⊗ₜ o`, `fontaineThetaTensor` is the canonical inclusion `O → ℂ_[p]`. -/
@[simp]
theorem fontaineThetaTensor_one_tmul
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (o : O.val) :
    fontaineThetaTensor O (1 ⊗ₜ[ℤ_[p]] o) =
      algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p) := by
  simp [fontaineThetaTensor_tmul]

/-- Galois naturality of `fontaineThetaTensor` on pure tensors. -/
theorem fontaineThetaTensor_mapTensor_tmul
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (o : O.val) :
    fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom)
          (w ⊗ₜ[ℤ_[p]] o)) =
      s • ((WittVector.fontaineTheta 𝓞_ℂ_[p] p w : 𝓞_ℂ_[p]) : ℂ_[p]) *
        algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p) := by
  rw [TauCeti.WittVector.mapTensor_tmul, fontaineThetaTensor_tmul, WittVector.theta_natural]
  exact congrArg (· * algebraMap (PadicAlgCl p) ℂ_[p] (o : PadicAlgCl p))
    (galoisEquiv_apply_coe s (WittVector.fontaineTheta 𝓞_ℂ_[p] p w))

/-- For any `z ∈ W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O`, the Galois orbit
`s ↦ fontaineThetaTensor O (s • z)` is continuous on `Gal(PadicAlgCl p / ℚ_[p])`. -/
theorem continuous_fontaineThetaTensor_mapTensor
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : PadicAlgCl.CoeffRing p) (z : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val) :
    Continuous fun s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      fontaineThetaTensor O
        (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul w o =>
    simp_rw [fontaineThetaTensor_mapTensor_tmul]
    fun_prop
  | add x y hx hy =>
    simp_rw [map_add]
    exact hx.add hy

/-- **Existence of an unramified period unit for a continuous character trivial on inertia near
`1`.** Let `Γ` be a topological group with an open embedding `j : Γ →* Gal(ℚ̄_p / ℚ_p)`, and let
`ν : Γ →* ℚ̄_pˣ` be a continuous character such that `ν g = 1` for `g` near `1` with `(j g)⁻¹` in
inertia. Then there exist a coefficient ring `O : PadicAlgCl.CoeffRing p` and a unit
`y : W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O` such that every Weil pair `(s, k)` satisfies
`φ ^ k (s • y) = y`, and for `g` near `1` in `Γ`, `j g` multiplies `y` by `1 ⊗ ν g⁻¹`. -/
theorem exists_period_of_character
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : IsOpenEmbedding j)
    {ν : Γ →* (PadicAlgCl p)ˣ} (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1) :
    ∃ (O : PadicAlgCl.CoeffRing p) (y : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val),
      IsUnit y ∧
      (∀ (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (k : ℕ),
        (PadicAlgCl.integerValuationSubring p).IsFrob
          (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) s⁻¹ →
        (TauCeti.WittVector.frobeniusTensor p (PreTilt 𝓞_ℂ_[p] p) O.val ^ k)
          (TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv s).toRingHom) y) = y) ∧
      ∀ᶠ g : Γ in Filter.comap j (𝓝 1), ∃ o : O.val,
        TauCeti.WittVector.mapTensor p O.val (PreTilt.map p (galoisEquiv (j g)).toRingHom) y =
          (1 ⊗ₜ[ℤ_[p]] o) * y ∧ (o : PadicAlgCl p) = (ν g⁻¹ : PadicAlgCl p) := by
  obtain ⟨K, hKfin, hKsub⟩ := PadicAlgCl.exists_fixingSubgroup_of_isOpenEmbedding hj hν hν_inertia
  have : FiniteDimensional ℚ_[p] K := hKfin
  obtain ⟨f, φ, hf, hφK, hφ_frob, hdense⟩ := PadicAlgCl.exists_isFrob_and_dense_fixingSubgroup K
  obtain ⟨γ, hγ⟩ := (hKsub φ hφK).left
  obtain ⟨a, ha_pow, ha_near⟩ :=
    IsAlgClosed.exists_root_norm_sub_lt_one hf ((hKsub φ hφK).right γ hγ).right
  obtain ⟨O, hO⟩ := (PadicAlgCl.CoeffRing.eventually_mem ha_near.le).exists
  let a₀ : O.val := 1 - ⟨1 - a, hO⟩
  have ha₀_coe : (a₀ : PadicAlgCl p) = a := by simp [a₀]
  obtain ⟨y, hy, hline, hweil⟩ := exists_unramified_period_coeffRing a₀
    (PadicAlgCl.CoeffRing.exists_dvd_pow_of_norm_lt_one (x := 1 - a₀)
      (by simpa [ha₀_coe] using ha_near))
  refine ⟨O, y, hy, fun s k hs ↦ (hweil s k hs).left, Filter.mem_of_superset
    (Filter.preimage_mem_comap ((IntermediateField.fixingSubgroup_isOpen K).mem_nhds
      K.fixingSubgroup.one_mem)) fun g hg ↦ ?_⟩
  obtain ⟨o, ho⟩ := hline (j g); refine ⟨o, ho, ?_⟩
  let S : Set Γ := {u : Γ | fontaineThetaTensor O (TauCeti.WittVector.mapTensor p O.val
      (PreTilt.map p (galoisEquiv (j u⁻¹)).toRingHom) y) =
    algebraMap (PadicAlgCl p) ℂ_[p] (ν u : PadicAlgCl p) * fontaineThetaTensor O y}
  have hS_closed : IsClosed S := isClosed_eq
    ((continuous_fontaineThetaTensor_mapTensor O y).comp (hj.continuous.comp continuous_inv))
    (((UniformSpace.Completion.continuous_coe (PadicAlgCl p)).comp
      (Units.continuous_val.comp hν)).mul continuous_const)
  have hS_frob : ∀ (k : ℕ) (i : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), i ∈ K.fixingSubgroup →
      i ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → φ ^ k * i ∈ j '' S := fun k i hiK hiI ↦ by
    obtain ⟨u, hu⟩ := (hKsub i hiK).left
    refine ⟨γ ^ k * u, ?_, by simp [hγ, hu]⟩
    have hpair : (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ (f * k)) (j (γ ^ k * u)⁻¹)⁻¹ := by
      rw [map_inv, inv_inv, map_mul, map_pow, hγ, hu, pow_mul]
      simpa only [mul_one] using (hφ_frob.pow k).mul_iff.mpr
        ((ValuationSubring.mem_inertiaGroup_iff _ _).mp hiI)
    have hνu : ν u = 1 := ((hKsub i hiK).right u hu).left (by
      rw [hu, ← ValuationSubring.mem_inertiaGroup_iff]; exact Subgroup.inv_mem _ hiI)
    simp only [S, Set.mem_ofPred_eq, (hweil (j (γ ^ k * u)⁻¹) (f * k) hpair).right, map_mul,
      fontaineThetaTensor_one_tmul]
    simp [ha₀_coe, pow_mul, ha_pow, hνu]
  have happly := hj.isClosed_iff'.mp hS_closed g⁻¹ (closure_mono
    (by rintro _ ⟨k, i, hiK, hiI, rfl⟩; exact hS_frob k i hiK hiI)
    (hdense (by simpa [map_inv] using K.fixingSubgroup.inv_mem hg)))
  simp only [S, Set.mem_ofPred_eq, inv_inv, ho, map_mul, fontaineThetaTensor_one_tmul] at happly
  exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective
    (mul_right_cancel₀ (hy.map (fontaineThetaTensor O)).ne_zero happly)

end TauCeti.PadicComplexInt
