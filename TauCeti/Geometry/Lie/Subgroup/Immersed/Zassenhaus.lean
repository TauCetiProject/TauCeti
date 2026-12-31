/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Immersed.Nilpotent
import Mathlib.Algebra.Lie.Engel
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.PowerMap
import TauCeti.Geometry.Lie.Zassenhaus
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Invariants.NilpotentGroup

/-!
# Nilpotent envelopes of small elements of discrete subgroups

Let `G` be a real Lie group. Its identity has a neighbourhood `U` such that for every discrete
subgroup `Γ` of `G` the elements of `Γ` lying in `U` are contained in a connected nilpotent
immersed Lie subgroup of `G`
(`TauCeti.Lie.exists_mem_nhds_one_forall_inter_subset_isNilpotent`). This strengthens the theorem of
Zassenhaus that these elements generate a nilpotent group
(`ModelWithCorners.exists_mem_nhds_one_isNilpotent_closure_of_lieGroup`), from which it is deduced.

Discreteness is used only through that theorem: if a subset `S` of a small neighbourhood of `1` is
closed under commutators and generates a nilpotent group `D`, then the logarithms of the elements of
`S` lie in a nilpotent Lie subalgebra
(`TauCeti.Lie.exists_mem_nhds_one_forall_subset_image_lieExp_isNilpotent`), and the connected
immersed subgroup of this subalgebra is nilpotent
(`LieSubalgebra.isNilpotent_integralLeafSubgroup`).

For the statement about logarithms, let `D` act on `End 𝔤` by conjugation with the operators
`Ad d`. By `Representation.genInvariants_comp_commutator_eq_top` and
`Representation.apply_mem_genInvariants_linHom`, the operators `Ad d` lie in the last step `F N` of
the filtration `F` of the generalized invariants of this action. For `X = log s` with `s ∈ S`, the
operator `ad X = log (Ad s)` then lies in `F N` as well. Conjugation by `Ad s` is the
exponential of the bracket with `ad X`, so the bracket with `ad X` lowers `F` by one step. The
elements `X` of `𝔤` with these two properties form a Lie subalgebra, whose elements act nilpotently
on it, so that it is nilpotent by Engel's theorem.

## Main results

* `TauCeti.Lie.exists_mem_nhds_one_forall_subset_image_lieExp_isNilpotent`: small sets closed under
  commutators that generate a nilpotent group have logarithms in a nilpotent Lie subalgebra.
* `TauCeti.Lie.exists_mem_nhds_one_forall_inter_subset_isNilpotent`: the small elements of a
  discrete subgroup lie in a connected nilpotent immersed Lie subgroup.

## References

* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik 68, Springer,
  1972, Chapter VIII.
-/

noncomputable section

open Filter Manifold Module Set TauCeti TauCeti.Lie Topology
open scoped commutatorElement ContDiff

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The elements `X` of `L` such that `ad X` lies in one of the submodules `F n` of `End L` and
the bracket with `ad X` maps `F (n + 1)` into `F n`. -/
private def loweringSubalgebra (F : ℕ → Submodule R (End R L)) (hF : Monotone F) :
    LieSubalgebra R L where
  carrier := {X | (∃ n, ad R L X ∈ F n) ∧ ∀ n, ∀ T ∈ F (n + 1), ⁅ad R L X, T⁆ ∈ F n}
  zero_mem' := ⟨⟨0, by simp⟩, fun n T _ ↦ by simp⟩
  add_mem' := by
    rintro X Y ⟨⟨m, hm⟩, hX⟩ ⟨⟨n, hn⟩, hY⟩
    refine ⟨⟨max m n, ?_⟩, fun n T hT ↦ ?_⟩
    · rw [map_add]
      exact add_mem (hF (le_max_left m n) hm) (hF (le_max_right m n) hn)
    · rw [map_add, add_lie]
      exact add_mem (hX n T hT) (hY n T hT)
  smul_mem' := by
    rintro c X ⟨⟨m, hm⟩, hX⟩
    refine ⟨⟨m, ?_⟩, fun n T hT ↦ ?_⟩
    · rw [map_smul]
      exact (F m).smul_mem c hm
    · rw [map_smul, smul_lie]
      exact (F n).smul_mem c (hX n T hT)
  lie_mem' := by
    rintro X Y ⟨-, hX⟩ ⟨⟨n, hn⟩, hY⟩
    refine ⟨⟨n, ?_⟩, fun n T hT ↦ ?_⟩
    · rw [LieHom.map_lie]
      exact hX n _ (hF n.le_succ hn)
    · rw [LieHom.map_lie, lie_lie]
      exact sub_mem (hX n _ (hF n.le_succ (hY n T hT))) (hY n _ (hF n.le_succ (hX n T hT)))

private theorem isNilpotent_loweringSubalgebra [IsNoetherian R L]
    {F : ℕ → Submodule R (End R L)} (hF : Monotone F) (hF0 : F 0 = ⊥) {N : ℕ}
    (hN : ∀ n, F n ≤ F N) : LieRing.IsNilpotent (loweringSubalgebra F hF) := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := R)]
  refine fun X ↦ ⟨N + 1, LinearMap.ext fun Y ↦ Subtype.ext ?_⟩
  -- `ad ((ad X) ^ k Y)` lies in `F (N - k)`
  have key (k j : ℕ) (hkj : k + j = N) :
      ad R L (((ad R (loweringSubalgebra F hF) X ^ k) Y : loweringSubalgebra F hF) : L) ∈ F j := by
    induction k generalizing j with
    | zero =>
      obtain rfl : j = N := by omega
      obtain ⟨n, hn⟩ := Y.property.1
      exact hN n hn
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ad_apply, LieSubalgebra.coe_bracket, LieHom.map_lie]
      exact X.property.2 j _ (ih (j + 1) (by omega))
  have h0 := key N 0 (by omega)
  rw [hF0, Submodule.mem_bot] at h0
  rw [pow_succ', mul_apply_eq_comp, ad_apply, LieSubalgebra.coe_bracket, ← lie_skew, ← ad_apply R,
    h0]
  simp

end LieAlgebra

namespace TauCeti.Lie

section Operator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A bounded operator `A` is *log-regular* if it is the logarithm of `exp A` and the commutator
with `A` lowers every pair of subspaces that conjugation by `exp A` lowers. -/
private structure IsLogRegular (A : V →L[ℝ] V) : Prop where
  log_exp : NormedSpace.log (NormedSpace.exp A) = A
  sub_mem (S T : Submodule ℝ (V →L[ℝ] V)) : T ≤ S →
    (∀ B ∈ S, NormedSpace.exp A * B * NormedSpace.exp (-A) - B ∈ T) →
      ∀ B ∈ S, A * B - B * A ∈ T

/-- Bounded operators near `0` are log-regular. -/
private theorem eventually_isLogRegular : ∀ᶠ A : V →L[ℝ] V in 𝓝 0, IsLogRegular A := by
  let _ : NormedAlgebra ℚ (V →L[ℝ] V) := normedAlgebraRatOfReal
  filter_upwards [NormedSpace.eventually_log_exp (V →L[ℝ] V),
    eventually_forall_mul_sub_mul_mem_of_exp_mul_mul_exp_neg_sub_mem (V →L[ℝ] V)] with A h1 h2
  exact ⟨h1, fun S T ↦ h2 S T T.isClosed_of_finiteDimensional⟩

variable {D : Type*} [Group D] {ρ : Representation ℝ D V} {A : V →L[ℝ] V} {d : D}

/-- If the operators `ρ g` are generalized invariants of the conjugation action, so is the
logarithm of `ρ d`. -/
private theorem IsLogRegular.mem_genInvariants (hA : IsLogRegular A)
    (hd : ρ d = (NormedSpace.exp A : V →L[ℝ] V)) (hρ : ∀ g : D, ρ g ∈ (ρ.linHom ρ).genInvariants) :
    (A : V →ₗ[ℝ] V) ∈ (ρ.linHom ρ).genInvariants := by
  let _ : Algebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  let P : Submodule ℝ (V →L[ℝ] V) :=
    (ρ.linHom ρ).genInvariants.comap (ContinuousLinearMap.coeLM ℝ)
  have hP (B : V →L[ℝ] V) : B ∈ P ↔ (B : V →ₗ[ℝ] V) ∈ (ρ.linHom ρ).genInvariants := by
    rw [Submodule.mem_comap, ContinuousLinearMap.coeLM_apply]
  let W : Subalgebra ℝ (V →L[ℝ] V) := P.toSubalgebra
    ((hP 1).2 (by simpa only [map_one, ContinuousLinearMap.toLinearMap_one] using hρ 1))
    fun B C hB hC ↦ (hP _).2 (by
      rw [ContinuousLinearMap.toLinearMap_mul, End.mul_eq_comp]
      exact Representation.comp_mem_genInvariants_linHom ((hP B).1 hB) ((hP C).1 hC))
  have hW : IsClosed (W : Set (V →L[ℝ] V)) := by
    rw [Submodule.coe_toSubalgebra]
    exact P.isClosed_of_finiteDimensional
  have h := NormedSpace.log_mem (R := ℝ) hW (Submodule.mem_toSubalgebra.2 ((hP _).2 (hd ▸ hρ d)))
  rwa [hA.log_exp, Submodule.mem_toSubalgebra, hP] at h

/-- The commutator with the logarithm of `ρ d` lowers the filtration of the generalized invariants
of the conjugation action. -/
private theorem IsLogRegular.comp_sub_comp_mem_genInvariantsFiltration (hA : IsLogRegular A)
    (hd : ρ d = (NormedSpace.exp A : V →L[ℝ] V)) {n : ℕ} {T : End ℝ V}
    (hT : T ∈ (ρ.linHom ρ).genInvariantsFiltration (n + 1)) :
    (A : V →ₗ[ℝ] V) ∘ₗ T - T ∘ₗ (A : V →ₗ[ℝ] V) ∈ (ρ.linHom ρ).genInvariantsFiltration n := by
  let _ : NormedAlgebra ℚ (V →L[ℝ] V) := normedAlgebraRatOfReal
  have hneg : ρ d⁻¹ = (NormedSpace.exp (-A) : V →L[ℝ] V) := by
    refine left_inv_eq_right_inv (a := ρ d) (by rw [← map_mul, inv_mul_cancel, map_one]) ?_
    rw [hd, ← ContinuousLinearMap.toLinearMap_mul,
      ← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right, add_neg_cancel,
      NormedSpace.exp_zero, ContinuousLinearMap.toLinearMap_one]
  have h := hA.sub_mem
    (((ρ.linHom ρ).genInvariantsFiltration (n + 1)).comap (ContinuousLinearMap.coeLM ℝ))
    (((ρ.linHom ρ).genInvariantsFiltration n).comap (ContinuousLinearMap.coeLM ℝ))
    (Submodule.comap_mono ((ρ.linHom ρ).monotone_genInvariantsFiltration n.le_succ))
    (fun B hB ↦ ?_) (LinearMap.toContinuousLinearMap T)
    (by rwa [Submodule.mem_comap, ContinuousLinearMap.coeLM_apply,
      LinearMap.coe_toContinuousLinearMap])
  · simpa only [Submodule.mem_comap, ContinuousLinearMap.coeLM_apply,
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_mul,
      LinearMap.coe_toContinuousLinearMap, End.mul_eq_comp] using h
  rw [Submodule.mem_comap, ContinuousLinearMap.coeLM_apply] at hB
  have h := (ρ.linHom ρ).mem_genInvariantsFiltration_succ_iff.1 hB d
  rw [Representation.linHom_apply, hneg, hd] at h
  simpa only [Submodule.mem_comap, ContinuousLinearMap.coeLM_apply,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_mul, End.mul_eq_comp,
    LinearMap.comp_assoc] using h

end Operator

section Logarithm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] ContMDiffMul.boundarylessManifold

local notation "𝔤" => LeftInvariantDerivation I G

/-- The adjoint representation of `G` as a representation by linear maps. -/
private abbrev adRep : Representation ℝ G 𝔤 :=
  ContRepresentation.toRepresentation ℝ G _ (continuousAdjointRepresentation (I := I))

private instance finiteDimensional_lieAlgebra : FiniteDimensional ℝ 𝔤 :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-- The bounded operator `ad X` on the Lie algebra of `G`. -/
private def adCLM (X : 𝔤) : 𝔤 →L[ℝ] 𝔤 := LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ 𝔤 X)

private theorem coe_adCLM (X : 𝔤) : (adCLM I G X : 𝔤 →ₗ[ℝ] 𝔤) = LieAlgebra.ad ℝ 𝔤 X :=
  LinearMap.coe_toContinuousLinearMap _

private theorem coe_exp_adCLM (X : 𝔤) :
    ((NormedSpace.exp (adCLM I G X) : 𝔤 →L[ℝ] 𝔤) : 𝔤 →ₗ[ℝ] 𝔤) = adRep I G (lieExp X) := by
  ext Y : 1
  rw [ContRepresentation.toRepresentation_apply, continuousAdjointRepresentation_apply, adCLM]
  exact (X.Ad_lieExp_apply Y).symm

/-- For `g` near `1`, the operators `∑ i < j, Ad g ^ i` with `1 ≤ j ≤ dim G` are injective. -/
private theorem eventually_injective_geomSum :
    ∀ᶠ g : G in 𝓝 1, ∀ j ≠ 0, j ≤ finrank ℝ 𝔤 →
      Function.Injective (∑ i ∈ Finset.range j, adRep I G g ^ i : End ℝ 𝔤) := by
  have hc : Continuous (continuousAdjointRepresentation (I := I) (G := G)) :=
    contMDiff_continuousAdjointRepresentation.continuous
  have h (j : ℕ) (hj : j ≠ 0) : ∀ᶠ g : G in 𝓝 1,
      IsUnit (∑ i ∈ Finset.range j, continuousAdjointRepresentation (I := I) g ^ i) := by
    refine (continuous_finsetSum _ fun i _ ↦ hc.pow i).continuousAt.eventually_mem
      (Units.isOpen.mem_nhds ?_)
    have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj
    simpa using (IsUnit.mk0 _ this).map (algebraMap ℝ (𝔤 →L[ℝ] 𝔤))
  filter_upwards [(finite_Iic (finrank ℝ 𝔤)).eventually_all.2 fun j _ ↦
    eventually_imp_distrib_left.2 (h j)] with g hg j hj hjd
  have hu := (hg j hjd hj).map ContinuousLinearMap.toLinearMapRingHom
  rw [map_sum] at hu
  simp only [map_pow] at hu
  exact ((End.isUnit_iff _).1 hu).injective

/-- The elements near `1` are exponentials of elements `X` with `ad X` log-regular. -/
private theorem eventually_exists_lieExp_eq :
    ∀ᶠ g : G in 𝓝 1, ∃ X : 𝔤, lieExp X = g ∧ IsLogRegular (adCLM I G X) := by
  have hlog : Tendsto (fun g : G ↦ adCLM I G (lieLog g)) (𝓝 1) (𝓝 0) := by
    have h : Continuous (adCLM I G) := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (LieAlgebra.ad ℝ 𝔤).toLinearMap).continuous_of_finiteDimensional
    have h1 := (h.continuousAt (x := lieLog (1 : G))).comp
      (contMDiffAt_lieLog_one (I := I) (G := G)).continuousAt
    have h0 : adCLM I G (lieLog (1 : G)) = 0 := by
      ext Y : 1
      simp [adCLM, lieLog_one]
    simpa only [ContinuousAt, Function.comp_def, h0] using h1
  filter_upwards [eventually_lieExp_lieLog (I := I) (G := G),
    hlog.eventually eventually_isLogRegular] with g hg h
  exact ⟨lieLog g, hg, h⟩

/-- **Small sets generating nilpotent groups have logarithms in a nilpotent Lie algebra.** The
identity of a real Lie group `G` has a neighbourhood `U` such that for every subset `S` of `U` that
is closed under commutators and generates a nilpotent subgroup of `G`, there is a nilpotent
subalgebra of the Lie algebra whose exponential image contains `S`. -/
public theorem exists_mem_nhds_one_forall_subset_image_lieExp_isNilpotent :
    ∃ U ∈ 𝓝 (1 : G), ∀ S ⊆ U, (∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ ∈ S) →
      Group.IsNilpotent (Subgroup.closure S) →
        ∃ 𝔫 : LieSubalgebra ℝ (LeftInvariantDerivation I G),
          LieRing.IsNilpotent 𝔫 ∧ S ⊆ lieExp '' (𝔫 : Set (LeftInvariantDerivation I G)) := by
  refine ⟨_, inter_mem (eventually_injective_geomSum I G) (eventually_exists_lieExp_eq I G),
    fun S hSU hS _ ↦ ?_⟩
  let ρ : Representation ℝ (Subgroup.closure S) 𝔤 :=
    (adRep I G).comp (Subgroup.closure S).subtype
  have hρ_apply (g : Subgroup.closure S) : ρ g = adRep I G g := by
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype]
  have hρ (g : Subgroup.closure S) : ρ g ∈ (ρ.linHom ρ).genInvariants := by
    exact Representation.apply_mem_genInvariants_linHom
      (Representation.genInvariants_comp_commutator_eq_top (S := Subtype.val ⁻¹' S)
        Subgroup.closure_closure_coe_preimage
        (fun x hx y hy ↦ by
          simpa only [mem_preimage, commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
            using hS x hx y hy)
        fun s hs ↦ by simpa only [hρ_apply, mem_ofPred_eq] using (hSU hs).1) g
  let F := (ρ.linHom ρ).genInvariantsFiltration
  have hF : Monotone F := (ρ.linHom ρ).monotone_genInvariantsFiltration
  obtain ⟨N, hN⟩ := (ρ.linHom ρ).exists_genInvariantsFiltration_eq_genInvariants
  have hFN (n : ℕ) : F n ≤ F N := fun T hT ↦
    hN.ge ((ρ.linHom ρ).mem_genInvariants_iff.2 ⟨n, hT⟩)
  refine ⟨LieAlgebra.loweringSubalgebra F hF, LieAlgebra.isNilpotent_loweringSubalgebra hF
    (Representation.genInvariantsFiltration_zero _) hFN, fun s hs ↦ ?_⟩
  obtain ⟨X, rfl, hX⟩ := (hSU hs).2
  have hd : ρ ⟨lieExp X, Subgroup.subset_closure hs⟩ =
      (NormedSpace.exp (adCLM I G X) : 𝔤 →L[ℝ] 𝔤) := by
    rw [hρ_apply, coe_exp_adCLM]
  refine ⟨X, ⟨(ρ.linHom ρ).mem_genInvariants_iff.1 ?_, fun n T hT ↦ ?_⟩, rfl⟩
  · exact coe_adCLM I G X ▸ hX.mem_genInvariants hd hρ
  · rw [LieRing.of_associative_ring_bracket, End.mul_eq_comp, End.mul_eq_comp, ← coe_adCLM]
    exact hX.comp_sub_comp_mem_genInvariantsFiltration hd hT

end Logarithm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G]

/-- **Zassenhaus's theorem, with a nilpotent envelope.** The identity of a real Lie group `G` has a
neighbourhood `U` such that for every discrete subgroup `Γ` of `G`, the elements of `Γ` lying in `U`
are contained in a connected nilpotent immersed Lie subgroup of `G`. -/
public theorem exists_mem_nhds_one_forall_inter_subset_isNilpotent :
    ∃ U ∈ 𝓝 (1 : G), ∀ Γ : Subgroup G, DiscreteTopology Γ →
      ∃ N : Subgroup G, IsImmersedLieSubgroup (I := I) N ∧ Group.IsNilpotent N ∧
        (Γ : Set G) ∩ U ⊆ N := by
  have _ : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨U₁, hU₁, h₁⟩ :=
    ModelWithCorners.exists_mem_nhds_one_isNilpotent_closure_of_lieGroup I (G := G) (n := ∞)
      (by simp)
  obtain ⟨U₂, hU₂, h₂⟩ := exists_mem_nhds_one_forall_subset_image_lieExp_isNilpotent I G
  obtain ⟨V, hV, hVU, hVcomm⟩ :=
    ModelWithCorners.exists_mem_nhds_one_forall_commutatorElement_mem I G (n := ∞) (by simp)
      (inter_mem hU₁ hU₂)
  refine ⟨V, hV, fun Γ hΓ ↦ ?_⟩
  have _ := h₁ Γ hΓ
  have hle : Subgroup.closure ((Γ : Set G) ∩ V) ≤ Subgroup.closure ((Γ : Set G) ∩ U₁) :=
    Subgroup.closure_mono (inter_subset_inter_right _ fun x hx ↦ (hVU hx).1)
  obtain ⟨𝔫, h𝔫, hsub⟩ := h₂ ((Γ : Set G) ∩ V) (fun x hx ↦ (hVU hx.2).2)
    (fun x hx y hy ↦ ⟨Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hx.1 hy.1) (Γ.inv_mem hx.1))
      (Γ.inv_mem hy.1), hVcomm x hx.2 y hy.2⟩)
    (Subgroup.isNilpotent_of_ker_le_center (Subgroup.inclusion hle)
      (by simp [(MonoidHom.ker_eq_bot_iff _).2 (Subgroup.inclusion_injective hle)]))
  refine ⟨𝔫.integralLeafSubgroup (I := I), 𝔫.isImmersedLieSubgroup_integralLeafSubgroup,
    𝔫.isNilpotent_integralLeafSubgroup, fun x hx ↦ ?_⟩
  obtain ⟨X, hX, rfl⟩ := hsub hx
  exact 𝔫.lieExp_mem_integralLeafSubgroup hX

end TauCeti.Lie
