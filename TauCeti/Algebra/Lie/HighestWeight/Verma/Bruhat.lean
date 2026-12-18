/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Verma.PositiveRoot
public import TauCeti.Algebra.Lie.HighestWeight.Verma.Uniqueness
public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
import TauCeti.Algebra.Lie.HighestWeight.Weight.Lattice
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Verma embeddings along the Bruhat order

Let `lam` be a dominant integral weight, and write `w·lam = w(lam + ρ) - ρ` for the dot action of
the Weyl group. If `u ≤ v` in the Bruhat order, the Verma module `M(v·lam)` embeds in `M(u·lam)`.
Along an edge `v = s_β u` of the Bruhat graph, for a positive root `β`, the coroot of `β` takes a
natural number value on `u·lam + ρ`, and the embedding is Verma's embedding of `M(s_β·mu)` in
`M(mu)` for `mu = u·lam`.

Nonzero homomorphisms between Verma modules are injective and unique up to a scalar. So, after an
embedding `TauCeti.VermaModule.dotEmbedding` of each `M(w·lam)` in `M(lam)` is chosen, the
embedding of `M(v·lam)` factors through that of `M(u·lam)` by a unique map
`TauCeti.VermaModule.dotTransition`, and these maps compose along the Bruhat order. They are the
components of the Bernstein–Gelfand–Gelfand resolution.

## Main definitions

* `TauCeti.VermaModule.dotEmbedding`: a chosen embedding of `M(w·lam)` in `M(lam)`.
* `TauCeti.VermaModule.dotTransition`: the map `M(v·lam) → M(u·lam)` through which the chosen
  embeddings factor.

## Main results

* `TauCeti.IsDominantIntegral.exists_injective_of_bruhatLE`: **Verma embeddings along the Bruhat
  order**.
* `TauCeti.IsDominantIntegral.dotEmbedding_comp_dotTransition`: the chosen embeddings factor
  through the transition maps.
* `TauCeti.IsDominantIntegral.dotTransition_comp_dotTransition` and
  `TauCeti.IsDominantIntegral.injective_dotTransition`: the transition maps compose, and are
  injective.
* `TauCeti.VermaModule.bijective_dotEmbedding_one` and
  `TauCeti.VermaModule.dotEmbedding_one_comp_dotTransition`: the chosen embedding of `M(1·lam)` in
  `M(lam)` is bijective, so every chosen embedding factors through it.

## References

* J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category `O`*, GSM 94,
  Theorem 4.2, Theorem 4.6 and §6.3.
-/

public section

namespace TauCeti

open LieAlgebra _root_.LieModule Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {lam : Dual K H}

/-- The dot translates of a dominant integral weight are integral. -/
theorem IsDominantIntegral.isIntegralWeight_dotAction (hlam : IsDominantIntegral b lam)
    (w : (IsKilling.rootSystem H).weylGroup) :
    IsIntegralWeight (dotAction (IsKilling.rootSystem H) b w lam) := by
  -- `lam - w·lam` lies in the positive root cone, so it is integral.
  have hsub := isIntegralWeight_of_mem_posRootCone <|
    sub_dotAction_mem_posRootCone_of_dominantIntegral
      (isDominantIntegral_iff_forall_coroot'.mp hlam) w
  simpa using hlam.isIntegralWeight.sub hsub

/-- Let `β` be a positive root that `v⁻¹` makes negative. Then the coroot of `β` takes a natural
number value on `(s_β v)·lam + ρ`. -/
theorem IsDominantIntegral.exists_coroot'_dotAction_add_weylVector_eq
    (hlam : IsDominantIntegral b lam) {β : H.root} {v : (IsKilling.rootSystem H).weylGroup}
    (hv : β ∈ inversions (IsKilling.rootSystem H) b v⁻¹) :
    ∃ n : ℕ, (IsKilling.rootSystem H).coroot' β
      (dotAction (IsKilling.rootSystem H) b (RootPairing.weylGroup.ofIdx _ β * v) lam +
        weylVector (IsKilling.rootSystem H) b) = (n : K) := by
  let := (IsKilling.rootSystem H).indexNeg
  have hx : ∀ i ∈ b.support, ∃ n : ℕ, (IsKilling.rootSystem H).coroot' i
      (lam + weylVector (IsKilling.rootSystem H) b) = (n : K) + 1 := fun i hi ↦ by
    obtain ⟨n, hn⟩ := isDominantIntegral_iff_forall_coroot'.mp hlam i hi
    exact ⟨n, by rw [coroot'_add_weylVector _ b hi, hn]⟩
  -- `v⁻¹ β` is a negative root, so `-v⁻¹ β` is positive.
  have hneg : -(IsKilling.rootSystem H).weylGroupToPerm v⁻¹ β ∈ posRoots _ b := by
    rw [mem_posRoots, RootPairing.Base.IsPos.neg_iff_not]
    exact ((mem_inversions _ b _ β).mp hv).2
  obtain ⟨n, hn⟩ := exists_coroot'_eq_natCast_add_one_of_mem_posRoots hx hneg
  refine ⟨n + 1, ?_⟩
  have hv' : (IsKilling.rootSystem H).coroot' β (v • (lam + weylVector _ b)) =
      (IsKilling.rootSystem H).coroot' ((IsKilling.rootSystem H).weylGroupToPerm v⁻¹ β)
        (lam + weylVector _ b) := by
    have h := RootPairing.coroot'_weylGroupToPerm_smul (IsKilling.rootSystem H) v
      ((IsKilling.rootSystem H).weylGroupToPerm v⁻¹ β) (lam + weylVector _ b)
    rwa [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at h
  rw [RootPairing.indexNeg_neg, RootPairing.coroot'_reflectionPerm_self, LinearMap.neg_apply] at hn
  rw [dotAction_add_weylVector, mul_smul, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, RootPairing.coroot'_reflection_self, hv', hn,
    Nat.cast_succ]

/-- **Verma embeddings along a step of the Bruhat order**: if `u < v` is a step of the Bruhat order
of the Weyl group, `M(v·lam)` embeds in `M(u·lam)`. -/
theorem IsDominantIntegral.exists_injective_of_bruhatStep (hlam : IsDominantIntegral b lam)
    {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatStep u v) :
    ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b v lam) →ₗ⁅K,L⁆
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam), Function.Injective φ := by
  obtain ⟨β, hβ, hv, -⟩ := (RootPairing.bruhatStep_iff_exists_isPos _ b).mp h
  have hu : u = RootPairing.weylGroup.ofIdx _ β * v := by
    rw [hv, ← mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, one_mul]
  have hinv : β ∈ inversions (IsKilling.rootSystem H) b v⁻¹ :=
    (RootPairing.bruhatStep_ofIdx_mul_iff_mem_inversions _ b v hβ).mp (hu ▸ h)
  obtain ⟨n, hn⟩ := hlam.exists_coroot'_dotAction_add_weylVector_eq hinv
  rw [← hu] at hn
  rw [hv, dotAction_mul]
  exact exists_injective_vermaModuleHom_dotAction_ofIdx (hlam.isIntegralWeight_dotAction u)
    (by rwa [mem_posRoots]) hn

/-- **Verma embeddings along the Bruhat order**: if `u ≤ v` in the Bruhat order of the Weyl group,
`M(v·lam)` embeds in `M(u·lam)`. -/
theorem IsDominantIntegral.exists_injective_of_bruhatLE (hlam : IsDominantIntegral b lam)
    {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v) :
    ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b v lam) →ₗ⁅K,L⁆
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam), Function.Injective φ := by
  induction (CoxeterSystem.bruhatLE_iff_reflTransGen _).mp h with
  | refl => exact ⟨LieModuleHom.id, Function.injective_id⟩
  | tail _ hs ih =>
    obtain ⟨φ, hφ⟩ := ih (CoxeterSystem.bruhatLE_iff_reflTransGen _ |>.mpr ‹_›)
    obtain ⟨ψ, hψ⟩ := hlam.exists_injective_of_bruhatStep hs
    exact ⟨φ.comp ψ, hφ.comp hψ⟩

/-- An injective homomorphism out of a Verma module is nonzero. -/
theorem VermaModule.ne_zero_of_injective {mu : Dual K H} {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule L N] [LieModule K L N] {φ : VermaModule b mu →ₗ⁅K,L⁆ N}
    (hφ : Function.Injective φ) : φ ≠ 0 := by
  rintro rfl
  exact (isHighestWeightVector_vermaGenerator b mu).ne_zero (hφ (by simp))

namespace VermaModule

variable (b lam)

open scoped Classical in
/-- A chosen embedding of `M(w·lam)` in `M(lam)`, and `0` if there is none. When `lam` is dominant
integral there is one for every `w` (`TauCeti.IsDominantIntegral.injective_dotEmbedding`). -/
noncomputable def dotEmbedding (w : (IsKilling.rootSystem H).weylGroup) :
    VermaModule b (dotAction (IsKilling.rootSystem H) b w lam) →ₗ⁅K,L⁆ VermaModule b lam :=
  if h : ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam) →ₗ⁅K,L⁆
      VermaModule b lam, Function.Injective φ then h.choose else 0

open scoped Classical in
/-- The map `M(v·lam) → M(u·lam)` through which the chosen embedding of `M(v·lam)` in `M(lam)`
factors through that of `M(u·lam)`, and `0` if there is none. When `lam` is dominant integral and
`u ≤ v` in the Bruhat order, it is injective and these maps compose
(`TauCeti.IsDominantIntegral.dotTransition_comp_dotTransition`). -/
noncomputable def dotTransition (u v : (IsKilling.rootSystem H).weylGroup) :
    VermaModule b (dotAction (IsKilling.rootSystem H) b v lam) →ₗ⁅K,L⁆
      VermaModule b (dotAction (IsKilling.rootSystem H) b u lam) :=
  if h : ∃ φ, (dotEmbedding b lam u).comp φ = dotEmbedding b lam v then h.choose else 0

variable {b lam}

/-- If `M(w·lam)` embeds in `M(lam)`, the chosen embedding is injective. -/
theorem injective_dotEmbedding_of_exists {w : (IsKilling.rootSystem H).weylGroup}
    (h : ∃ φ : VermaModule b (dotAction (IsKilling.rootSystem H) b w lam) →ₗ⁅K,L⁆
      VermaModule b lam, Function.Injective φ) :
    Function.Injective (dotEmbedding b lam w) := by
  classical
  rw [dotEmbedding, dite_eq_left h]
  exact h.choose_spec

/-- If the chosen embedding of `M(v·lam)` in `M(lam)` factors through that of `M(u·lam)`, the
transition map is such a factorisation. -/
theorem dotEmbedding_comp_dotTransition_of_exists {u v : (IsKilling.rootSystem H).weylGroup}
    (h : ∃ φ, (dotEmbedding b lam u).comp φ = dotEmbedding b lam v) :
    (dotEmbedding b lam u).comp (dotTransition b lam u v) = dotEmbedding b lam v := by
  classical
  rw [dotTransition, dite_eq_left h]
  exact h.choose_spec

variable (b lam)

/-- The chosen embedding of `M(1·lam)` in `M(lam)` is injective. -/
theorem injective_dotEmbedding_one : Function.Injective (dotEmbedding b lam 1) := by
  refine injective_dotEmbedding_of_exists ?_
  -- `M(1·lam)` is `M(lam)`, as `1·lam = lam`.
  have h : ∀ mu, dotAction (IsKilling.rootSystem H) b 1 lam = mu → ∃ φ : VermaModule b
      (dotAction (IsKilling.rootSystem H) b 1 lam) →ₗ⁅K,L⁆ VermaModule b mu,
      Function.Injective φ := by
    rintro mu rfl
    exact ⟨LieModuleHom.id, Function.injective_id⟩
  exact h lam (dotAction_one _ b lam)

/-- The chosen embedding of `M(1·lam)` in `M(lam)` sends the generator to a nonzero multiple of the
generator. -/
theorem exists_dotEmbedding_one_vermaGenerator_eq_smul :
    ∃ c : K, c ≠ 0 ∧ dotEmbedding b lam 1 (vermaGenerator b _) = c • vermaGenerator b lam := by
  -- The image of the generator is a highest weight vector of weight `1·lam = lam`.
  have hv : IsHighestWeightVector b lam (dotEmbedding b lam 1 (vermaGenerator b _)) := by
    convert (isHighestWeightVector_vermaGenerator b _).map (dotEmbedding b lam 1)
      ((map_ne_zero_iff _ (injective_dotEmbedding_one b lam)).mpr (vermaGenerator_ne_zero b _))
      using 1
    exact (dotAction_one _ b lam).symm
  exact exists_eq_smul_of_isHighestWeightVector (isHighestWeightVector_vermaGenerator b lam) hv

/-- The chosen embedding of `M(1·lam)` in `M(lam)` is bijective. -/
theorem bijective_dotEmbedding_one : Function.Bijective (dotEmbedding b lam 1) := by
  refine ⟨injective_dotEmbedding_one b lam,
    (LieModuleHom.range_eq_top _).mp (top_le_iff.mp ?_)⟩
  obtain ⟨c, hc, hgen⟩ := exists_dotEmbedding_one_vermaGenerator_eq_smul b lam
  rw [← UniversalEnvelopingAlgebra.lieSpan_cyclicGenerator_eq_top (vermaIdeal b lam),
    LieSubmodule.lieSpan_le, Set.singleton_subset_iff]
  exact ⟨c⁻¹ • vermaGenerator b _, by rw [map_smul, hgen, inv_smul_smul₀ hc]⟩

/-- The chosen embedding of `M(v·lam)` in `M(lam)` factors through that of `M(1·lam)` by the
transition map. -/
theorem dotEmbedding_one_comp_dotTransition (v : (IsKilling.rootSystem H).weylGroup) :
    (dotEmbedding b lam 1).comp (dotTransition b lam 1 v) = dotEmbedding b lam v := by
  refine dotEmbedding_comp_dotTransition_of_exists ?_
  by_cases hv : dotEmbedding b lam v = 0
  · exact ⟨0, LieModuleHom.ext fun x ↦ by rw [hv, LieModuleHom.comp_apply, zero_apply,
      zero_apply, map_zero]⟩
  -- As `1·lam = lam`, the chosen embedding of `M(v·lam)` is a nonzero map into `M(1·lam)`.
  have h : ∀ mu, dotAction (IsKilling.rootSystem H) b 1 lam = mu →
      ∀ χ : VermaModule b (dotAction (IsKilling.rootSystem H) b v lam) →ₗ⁅K,L⁆ VermaModule b mu,
        χ ≠ 0 → ∃ χ' : VermaModule b (dotAction (IsKilling.rootSystem H) b v lam) →ₗ⁅K,L⁆
          VermaModule b (dotAction (IsKilling.rootSystem H) b 1 lam), χ' ≠ 0 := by
    rintro mu rfl χ hχ
    exact ⟨χ, hχ⟩
  obtain ⟨χ', hχ'⟩ := h lam (dotAction_one _ b lam) _ hv
  exact exists_comp_eq_of_ne_zero hχ' (ne_zero_of_injective (injective_dotEmbedding_one b lam)) _

/-- The pointwise form of `TauCeti.VermaModule.dotEmbedding_one_comp_dotTransition`. -/
@[simp]
theorem dotEmbedding_one_dotTransition_apply (v : (IsKilling.rootSystem H).weylGroup)
    (x : VermaModule b (dotAction (IsKilling.rootSystem H) b v lam)) :
    dotEmbedding b lam 1 (dotTransition b lam 1 v x) = dotEmbedding b lam v x :=
  DFunLike.congr_fun (dotEmbedding_one_comp_dotTransition b lam v) x

end VermaModule

open VermaModule

namespace IsDominantIntegral

variable (hlam : IsDominantIntegral b lam)
include hlam

/-- For `lam` dominant integral, the chosen embedding of `M(w·lam)` in `M(lam)` is injective. -/
theorem injective_dotEmbedding (w : (IsKilling.rootSystem H).weylGroup) :
    Function.Injective (dotEmbedding b lam w) := by
  obtain ⟨φ, hφ⟩ := hlam.exists_injective_of_bruhatLE (CoxeterSystem.one_bruhatLE _ w)
  exact injective_dotEmbedding_of_exists
    ⟨(dotEmbedding b lam 1).comp φ, (injective_dotEmbedding_one b lam).comp hφ⟩

/-- For `lam` dominant integral and `u ≤ v` in the Bruhat order, the embedding of `M(v·lam)` in
`M(lam)` is that of `M(u·lam)` composed with the transition map. -/
theorem dotEmbedding_comp_dotTransition {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v) :
    (dotEmbedding b lam u).comp (dotTransition b lam u v) = dotEmbedding b lam v := by
  obtain ⟨ψ, hψ⟩ := hlam.exists_injective_of_bruhatLE h
  exact dotEmbedding_comp_dotTransition_of_exists (exists_comp_eq_of_ne_zero
    (ne_zero_of_injective hψ) (ne_zero_of_injective (hlam.injective_dotEmbedding u)) _)

/-- For `lam` dominant integral and `u ≤ v` in the Bruhat order, the embedding of `M(u·lam)` in
`M(lam)` takes the image of `x` under the transition map to the image of `x` under the embedding
of `M(v·lam)`. -/
theorem dotEmbedding_dotTransition_apply {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v) (x) :
    dotEmbedding b lam u (dotTransition b lam u v x) = dotEmbedding b lam v x :=
  DFunLike.congr_fun (hlam.dotEmbedding_comp_dotTransition h) x

/-- **The transition maps compose**: for `lam` dominant integral and `u ≤ v ≤ w` in the Bruhat
order, the transition `M(w·lam) → M(u·lam)` is the composite of those through `M(v·lam)`. -/
theorem dotTransition_comp_dotTransition {u v w : (IsKilling.rootSystem H).weylGroup}
    (huv : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v)
    (hvw : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE v w) :
    (dotTransition b lam u v).comp (dotTransition b lam v w) = dotTransition b lam u w :=
  LieModuleHom.ext fun x ↦ hlam.injective_dotEmbedding u <| by
    rw [LieModuleHom.comp_apply, hlam.dotEmbedding_dotTransition_apply huv,
      hlam.dotEmbedding_dotTransition_apply hvw,
      hlam.dotEmbedding_dotTransition_apply (huv.trans hvw)]

/-- For `lam` dominant integral and `u ≤ v` in the Bruhat order, the transition map
`M(v·lam) → M(u·lam)` is injective. -/
theorem injective_dotTransition {u v : (IsKilling.rootSystem H).weylGroup}
    (h : (weylCoxeterSystem (IsKilling.rootSystem H) b).BruhatLE u v) :
    Function.Injective (dotTransition b lam u v) := by
  have hv := hlam.injective_dotEmbedding v
  rw [← hlam.dotEmbedding_comp_dotTransition h, LieModuleHom.coe_comp] at hv
  exact hv.of_comp

/-- For `lam` dominant integral, the transition map from `M(u·lam)` to itself is the identity. -/
theorem dotTransition_self (u : (IsKilling.rootSystem H).weylGroup) :
    dotTransition b lam u u = LieModuleHom.id :=
  LieModuleHom.ext fun x ↦ hlam.injective_dotEmbedding u <|
    hlam.dotEmbedding_dotTransition_apply (CoxeterSystem.bruhatLE_refl _ u) x

end IsDominantIntegral

end TauCeti
