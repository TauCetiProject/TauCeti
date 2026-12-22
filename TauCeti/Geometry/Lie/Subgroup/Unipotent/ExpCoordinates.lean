/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Word.PowerFactors
public import TauCeti.Geometry.Lie.Subgroup.Unipotent.Logarithm
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# Logarithmic coordinates of a unipotent group

An analytic path in the group joins the identity to any point. The finite logarithm
on this path is analytic and takes values in the Lie algebra near zero. Analytic
continuation gives this property along the entire path. This gives global exponential
coordinates for products of powers.
-/

public section

open Set Topology Filter
open scoped Matrix.Norms.Operator

open Subgroup IsNilpotent TauCeti

namespace TauCeti.ExpWord

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

section Paths

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} [hconn : ConnectedSpace K]

local instance : CompleteSpace R := FiniteDimensional.completeSpace ℝ R

private theorem exists_analytic_path (hk : IsClosed (K : Set Rˣ)) (u : K) :
    ∃ f : ℝ → K, Continuous f ∧ f 0 = 1 ∧ f 1 = u ∧
      AnalyticOnNhd ℝ (fun t ↦ (f t).val.val) univ := by
  let S : Submonoid K := {
    carrier := {a | ∃ f : ℝ → K, Continuous f ∧ f 0 = 1 ∧ f 1 = a ∧
      AnalyticOnNhd ℝ (fun t ↦ (f t).val.val) univ}
    one_mem' := ⟨fun _ ↦ 1, continuous_const, rfl, rfl, analyticOnNhd_const⟩
    mul_mem' := by
      rintro _ _ ⟨f, hf, hf₀, hf₁, hp⟩ ⟨g, hg, hg₀, hg₁, hq⟩
      exact ⟨fun t ↦ f t * g t, hf.mul hg, by simp only [hf₀, hg₀, one_mul],
        by simp only [hf₁, hg₁], hp.mul hq⟩ }
  suffices S = ⊤ from show u ∈ S by rw [this]; exact Submonoid.mem_top _
  apply Submonoid.eq_top_of_mem_nhds_one
  filter_upwards [K.eventually_exists_expUnit_of_isClosed hk] with a ha
  obtain ⟨X, hx, he⟩ := ha
  let f : ℝ → K := fun t ↦ ⟨TauCeti.expUnit (t • X), Subgroup.mem_linearLieAlgebra_iff.mp hx t⟩
  have hf : Continuous f :=
    (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)).subtype_mk _
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · apply Subtype.ext
    simp only [f, OneMemClass.coe_one, zero_smul, TauCeti.expUnit_zero]
  · apply Subtype.ext
    simp only [f, one_smul, he]
  intro t _
  have h : AnalyticAt ℝ (fun s : ℝ ↦ s • X) t := by fun_prop
  simp only [f, TauCeti.expUnit_coe]
  exact AnalyticAt.comp (f := fun s : ℝ ↦ s • X) (NormedSpace.exp_analytic (𝕂 := ℝ) (t • X)) h

private theorem log_mem_of_connected (hk : IsClosed (K : Set Rˣ)) {n : ℕ}
    (hn : ∀ u ∈ K, (u.val - 1) ^ n = 0) (u : K) :
    IsNilpotent.log u.val.val ∈ K.linearLieSubalgebra.toSubmodule := by
  obtain ⟨f, hf, hf₀, hf₁, hp⟩ := exists_analytic_path hk u
  let A := K.linearLieSubalgebra.toSubmodule
  have : IsClosed (A : Set R) := A.isClosed_of_finiteDimensional
  let : Fact (IsClosed (A : Set R)) := ⟨this⟩
  let L := fun t ↦ IsNilpotent.log (f t).val.val
  have hl : AnalyticOnNhd ℝ L univ := analyticOn_univ.mp
    ((IsNilpotent.analyticOn_log n).comp hp.analyticOn fun t _ ↦ hn _ (f t).property)
  have hq : AnalyticOnNhd ℝ (A.mkQL ∘ L) univ :=
    fun t ht ↦ (A.mkQL.analyticAt _).comp (hl t ht)
  have ht : Tendsto f (𝓝 0) (𝓝 1) := hf₀ ▸ hf.continuousAt (x := 0)
  have he : A.mkQL ∘ L =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [ht.eventually (K.eventually_log_mem_linearLieAlgebra hk
      (fun v hv ↦ ⟨n, hn v hv⟩))] with t h
    exact Submodule.Quotient.mk_eq_zero A |>.mpr ((Subgroup.mem_linearLieSubalgebra_iff hk).mpr h)
  have h := hq.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ 0) he (mem_univ 1)
  have hm : L 1 ∈ A := (Submodule.Quotient.mk_eq_zero A).mp h
  simpa only [L, hf₁] using hm

end Paths

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* Matrix.GeneralLinearGroup ι ℝ} {U : Subgroup G}

private theorem pow_eq_zero_of_unipotent {A : Matrix ι ι ℝ} (h : IsNilpotent A) :
    A ^ Fintype.card ι = 0 :=
  Matrix.pow_eq_zero_of_charpoly_eq_X_pow
    (sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero)

/-- A connected closed unipotent subgroup has exponential coordinates
with a common degree bound on its polynomial words. -/
theorem nonempty_expCoordinates [ConnectedSpace U] (hρ : IsClosedEmbedding ρ)
    (hU : IsClosed (U : Set G)) (hn : ∀ u ∈ U, IsNilpotent ((ρ u).val - 1)) :
    Nonempty (ExpCoordinates U (Matrix ι ι ℝ)) := by
  let K := U.map ρ
  have hc : IsConnected (U : Set G) := isConnected_iff_connectedSpace.mpr inferInstance
  have hcK : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (hc.image ρ hρ.continuous.continuousOn)
  have hk : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)) := hρ.isClosedMap _ hU
  have hn' : ∀ a ∈ K, IsNilpotent (a.val - 1) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hn _ hu
  let A := K.linearLieSubalgebra.toSubmodule
  have hA : ∀ x ∈ A, IsNilpotent x :=
    fun _ hx ↦ isNilpotent_of_mem_linearLieAlgebra hn'
      ((Subgroup.mem_linearLieSubalgebra_iff hk).mp hx)
  let r : U →* Matrix ι ι ℝ := (Units.coeHom _).comp (ρ.comp U.subtype)
  have hr : Function.Injective r :=
    Units.val_injective.comp (hρ.injective.comp Subtype.val_injective)
  have hl (u : U) : IsNilpotent.log (r u) ∈ A := by
    have ha : ρ u.val ∈ (K : Set (Matrix.GeneralLinearGroup ι ℝ)) := ⟨_, u.property, rfl⟩
    exact log_mem_of_connected (K := K) (hconn := hcK) hk
      (fun v hv ↦ pow_eq_zero_of_unipotent (hn' v hv)) ⟨_, ha⟩
  let L : U → A := fun u ↦ ⟨_, hl u⟩
  have he (x : A) : ∃ u : U, ρ u.val = TauCeti.expUnit x.val := by
    have h := Subgroup.mem_linearLieAlgebra_iff.mp
      ((Subgroup.mem_linearLieSubalgebra_iff hk).mp x.property) 1
    rw [one_smul] at h
    obtain ⟨u, hu, he⟩ := h
    exact ⟨⟨u, hu⟩, he⟩
  choose E hE using he
  have hre (x : A) : r (E x) = IsNilpotent.exp x.val := by
    change (ρ (E x).val).val = _
    rw [hE, TauCeti.expUnit_coe]
    exact (hA x.val x.property).normedSpace_exp_eq_exp
  refine ⟨⟨K.linearLieSubalgebra, hA, ?_, r, hr, E, ?_, hre, L, ?_, ?_⟩⟩
  · cases isEmpty_or_nonempty ι with
    | inl h => rw [Subsingleton.elim (1 : Matrix ι ι ℝ) 0, norm_zero]; norm_num
    | inr h => rw [norm_one]
  · apply continuous_induced_rng.mpr
    apply hρ.isEmbedding.continuous_iff.mpr
    exact (TauCeti.continuous_expUnit.comp continuous_subtypeVal).congr fun x ↦ (hE x).symm
  · have hrc : Continuous r := Units.continuous_val.comp (hρ.continuous.comp continuous_subtypeVal)
    have hlog : Continuous (IsNilpotent.log ∘ r) :=
      (IsNilpotent.continuousOn_log (Fintype.card ι)).comp_continuous hrc
        (fun u ↦ pow_eq_zero_of_unipotent (hn _ u.property))
    exact hlog.subtype_mk hl
  · intro u
    apply hr
    rw [hre]
    exact (hn _ u.property).exp_log

end TauCeti.ExpWord
