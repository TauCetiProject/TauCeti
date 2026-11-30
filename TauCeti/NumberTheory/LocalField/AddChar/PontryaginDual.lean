/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure
public import TauCeti.Topology.Algebra.PontryaginDual.Pairing
public import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.AddChar

/-!
# Pontryagin self-duality of a nonarchimedean local field

Let `K` be a nonarchimedean local field and `ψ` a nontrivial continuous additive character of `K`
with values in the unit circle. This file proves that every continuous additive character `χ` of
`K` is `x ↦ ψ (a x)` for exactly one `a ∈ K` (`AddChar.existsUnique_eq_mulShift`), and that
`a ↦ ψ (a ·)` is an isomorphism of topological groups from `K` onto its Pontryagin dual
(`AddChar.localFieldContinuousMulEquiv`). More generally, for a finite-dimensional `K`-vector
space `V` with its module topology and a nondegenerate bilinear pairing `B`,
`y ↦ ψ (B (·, y))` is a topological isomorphism of `V` onto its Pontryagin dual
(`AddChar.localFieldPairingContinuousMulEquiv`). This is the first clause of
AnalyticNumberTheoryPartII §5.3g at the finite places.

The proof that `χ` has the form `ψ (a ·)` uses Fourier inversion
(`AddChar.fourierIntegral_fourierIntegral_selfDualMeasure`). The character `χ` is trivial on
some `P ^ n`. On a fractional ideal `H = P ^ (-m)` the function `f = χ · 1_H` is locally constant
with compact support, and `f (0) = 1`, so by inversion its transform `𝓕 f` does not vanish at some
`y`. Translating by `u ∈ H` multiplies `f` by `χ (u)` and `𝓕 f (y)` by `ψ (u y)`, so
`χ = ψ (· y)` on `H`. Such `y` lie in the annihilator of `P ^ n`, which is compact, and they form
a decreasing family of closed sets as `m` grows; a point in the intersection works on all of `K`.

## Main results

* `AddChar.exists_forall_mem_eq_mul_of_continuous`: on each fractional ideal, `χ` agrees with
  some `ψ (· y)`.
* `AddChar.exists_eq_mulShift_of_continuous`, `AddChar.existsUnique_eq_mulShift`: every
  continuous character is `ψ (a ·)` for exactly one `a`.
* `AddChar.localFieldContinuousMulEquiv`: `K` is topologically isomorphic to its Pontryagin dual
  through `a ↦ ψ (a ·)`.
* `AddChar.localFieldPairingContinuousMulEquiv`: the same for `(V, B)`.

## References

The Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo) proves the case
`K = ℚ_p` with its standard character (`exists_padicPontryaginDualEquiv` in
`RiemannMasullo/AppA_AlgebraicNT/Sec3.lean`) from Pontryagin biduality; the proof here uses
Fourier inversion on the locally constant compactly supported functions instead.

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §2.2, Lemma 2.2.1.
* A. Weil, *Basic Number Theory*, Chapter II, §5, Theorem 3.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology ValuativeRel TauCeti

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ψ : AddChar K Circle}

/-- The fractional ideals `P ^ m` decrease as `m` increases. -/
private theorem leAddSubgroup_uniformizer_zpow_anti {m n : ℤ} (h : m ≤ n) :
    ((valuation K).leAddSubgroup (uniformizer K ^ n) : Set K) ⊆
      (valuation K).leAddSubgroup (uniformizer K ^ m) :=
  SetLike.coe_subset_coe.2 <| (valuation K).leAddSubgroup_monotone <|
    zpow_le_zpow_right_of_le_one₀ uniformizer_pos uniformizer_lt_one.le h

/-- A continuous character of `K` is trivial on some fractional ideal `P ^ n` with `n ≥ k`. -/
private theorem exists_forall_eq_one_of_continuous {χ : AddChar K Circle} (hχ : Continuous χ)
    (k : ℤ) : ∃ n, k ≤ n ∧ ∀ x ∈ (valuation K).leAddSubgroup (uniformizer K ^ n), χ x = 1 := by
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_iff.1
    (setOf_eq_one_mem_nhds_zero hχ)
  exact ⟨max n k, le_max_right _ _, fun x hx ↦
    hn (leAddSubgroup_uniformizer_zpow_anti (le_max_left n k) hx)⟩

/-- **Local form of the duality.** Let `ψ` be a nontrivial continuous character and `χ` a
continuous character of `K`. On every fractional ideal `H = P ^ k`, `χ` agrees with `ψ (· y)` for
some `y`. The function `χ · 1_H` has a nonzero Fourier transform by inversion, and its transform
can be nonzero at `y` only if `χ = ψ (· y)` on `H`. -/
theorem exists_forall_mem_eq_mul_of_continuous (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {χ : AddChar K Circle} (hχ : Continuous χ) (k : ℤ) :
    ∃ y, ∀ x ∈ (valuation K).leAddSubgroup (uniformizer K ^ k), χ x = ψ (x * y) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  set H := (valuation K).leAddSubgroup (uniformizer K ^ k)
  obtain ⟨n, hkn, hn⟩ := exists_forall_eq_one_of_continuous hχ k
  set f : K → ℂ := (H : Set K).indicator fun x ↦ (χ x : ℂ)
  -- Translation by `u ∈ H` multiplies `f` by `χ u`.
  have htrans (u : K) (hu : u ∈ H) (x : K) : f (x + u) = (χ u : ℂ) * f x := by
    simp only [f]
    by_cases hx : x ∈ H
    · rw [indicator_of_mem (H.add_mem hx hu), indicator_of_mem hx, AddChar.map_add_eq_mul,
        Circle.coe_mul, mul_comm]
    · have hxu : x + u ∉ H := fun h ↦ hx (by simpa using H.sub_mem h hu)
      rw [indicator_of_notMem hxu, indicator_of_notMem hx, mul_zero]
  have hlc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun x ↦ ?_
    have hmem : ∀ᶠ z in 𝓝 x, z - x ∈ (valuation K).leAddSubgroup (uniformizer K ^ n) :=
      ((continuous_sub_right x).tendsto' x 0 (sub_self x)).eventually
        ((hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem (i := n) trivial)
    filter_upwards [hmem] with z hz
    have hu : z - x ∈ H := leAddSubgroup_uniformizer_zpow_anti hkn hz
    rw [show z = x + (z - x) by abel, htrans _ hu, hn _ hz, Circle.coe_one, one_mul]
  have hcs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_leAddSubgroup K _) fun x hx ↦ indicator_of_notMem hx _
  -- By Fourier inversion at `0`, the transform of `f` does not vanish identically.
  obtain ⟨y, hy⟩ : ∃ y, Fourier.fourierIntegral ψ ψ.selfDualMeasure f y ≠ 0 := by
    by_contra! h
    have hinv := fourierIntegral_fourierIntegral_selfDualMeasure hψ h1 hlc hcs 0
    have hf0 : f 0 = 1 := by simp [f]
    rw [show Fourier.fourierIntegral ψ ψ.selfDualMeasure f = 0 from funext h, neg_zero,
      hf0] at hinv
    simp [Fourier.fourierIntegral, VectorFourier.fourierIntegral] at hinv
  refine ⟨y, fun u hu ↦ ?_⟩
  have h := congrFun (Fourier.fourierIntegral_comp_add_right ψ ψ.selfDualMeasure f u) y
  have hfu : (f ∘ fun v ↦ v + u) = (χ u : ℂ) • f := funext fun x ↦ htrans u hu x
  rw [hfu, Fourier.fourierIntegral_const_smul, Pi.smul_apply, Circle.smul_def] at h
  rw [smul_eq_mul, smul_eq_mul] at h
  have h' : ((χ u : ℂ) - ψ (u * y)) * Fourier.fourierIntegral ψ ψ.selfDualMeasure f y = 0 := by
    linear_combination h
  exact Circle.ext (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hy))

/-- **Every continuous additive character of a nonarchimedean local field is `ψ (a ·)`**, for a
nontrivial continuous character `ψ`. -/
theorem exists_eq_mulShift_of_continuous (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    {χ : AddChar K Circle} (hχ : Continuous χ) : ∃ a, χ = ψ.mulShift a := by
  obtain ⟨n, hn0, hn⟩ := exists_forall_eq_one_of_continuous hχ 0
  set P : ℤ → Set K := fun m ↦ (valuation K).leAddSubgroup (uniformizer K ^ m)
  -- Candidates working on `P ^ (-m)`, inside the compact annihilator of `P ^ n`.
  let C : ℕ → Set K := fun m ↦ P (-ψ.conductorExponent - n) ∩
    ⋂ x ∈ P (-(m : ℤ)), {y | χ x = ψ (x * y)}
  have hPn (m : ℕ) : P n ⊆ P (-(m : ℤ)) := leAddSubgroup_uniformizer_zpow_anti (by omega)
  have hann (m : ℕ) {y : K} (hy : ∀ x ∈ P (-(m : ℤ)), χ x = ψ (x * y)) :
      y ∈ P (-ψ.conductorExponent - n) := by
    have h := characterAnnihilator_leAddSubgroup (setOf_eq_one_mem_nhds_zero hψ) h1 n
    simp only [P]
    rw [SetLike.mem_coe, ← h, AddSubgroup.mem_characterAnnihilator]
    intro x hx
    rw [LinearMap.mul_apply', ← hy x (hPn m hx), hn x hx]
  have hne (m : ℕ) : (C m).Nonempty := by
    obtain ⟨y, hy⟩ := exists_forall_mem_eq_mul_of_continuous hψ h1 hχ (-(m : ℤ))
    exact ⟨y, hann m hy, mem_iInter₂.2 hy⟩
  have hcl' (m : ℕ) : IsClosed (⋂ x ∈ P (-(m : ℤ)), {y | χ x = ψ (x * y)}) :=
    isClosed_biInter fun x _ ↦ isClosed_eq continuous_const (hψ.comp (by fun_prop))
  have hcl (m : ℕ) : IsClosed (C m) := (isCompact_leAddSubgroup K _).isClosed.inter (hcl' m)
  have hdec (m : ℕ) : C (m + 1) ⊆ C m := fun y hy ↦ ⟨hy.1, mem_iInter₂.2 fun x hx ↦
    mem_iInter₂.1 hy.2 x (leAddSubgroup_uniformizer_zpow_anti (by omega) hx)⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hdec hne
    ((isCompact_leAddSubgroup K _).inter_right (hcl' 0)) hcl
  refine ⟨a, DFunLike.ext _ _ fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := (isCompact_singleton (x := x)).exists_subset_setOf_valuation_le_uniformizer_zpow
  have hx : x ∈ P (-((-k).toNat : ℤ)) :=
    leAddSubgroup_uniformizer_zpow_anti (by omega) (hk rfl)
  rw [mulShift_apply, mul_comm]
  exact mem_iInter₂.1 (mem_iInter.1 ha (-k).toNat).2 x hx

/-- **Pontryagin duality of a nonarchimedean local field, as a statement about characters**: for a
nontrivial continuous character `ψ`, every continuous additive character of `K` is `ψ (a ·)` for
exactly one `a`. -/
theorem existsUnique_eq_mulShift (hψ : Continuous ψ) (h1 : ψ ≠ 1) {χ : AddChar K Circle}
    (hχ : Continuous χ) : ∃! a, χ = ψ.mulShift a := by
  obtain ⟨a, rfl⟩ := exists_eq_mulShift_of_continuous hψ h1 hχ
  exact ⟨a, rfl, fun b hb ↦ (to_mulShift_inj_of_isPrimitive (IsPrimitive.of_ne_one h1) hb).symm⟩

variable (ψ) in
/-- **Pontryagin self-duality of a nonarchimedean local field.** For a nontrivial continuous
additive character `ψ` of `K`, `a ↦ ψ (· a)` is an isomorphism of topological groups from `K`
onto its Pontryagin dual. -/
def localFieldContinuousMulEquiv (hψ : Continuous ψ) (h1 : ψ ≠ 1) :
    Multiplicative K ≃ₜ* PontryaginDual (Multiplicative K) :=
  pairingContinuousMulEquiv ψ (LinearMap.mul K K) hψ (by fun_prop) h1
    (fun _ ↦ exists_eq_mulShift_of_continuous hψ h1) bijective_flip_mul

@[simp]
theorem localFieldContinuousMulEquiv_apply_apply (hψ : Continuous ψ) (h1 : ψ ≠ 1) (a x : K) :
    localFieldContinuousMulEquiv ψ hψ h1 (.ofAdd a) (.ofAdd x) = ψ (x * a) :=
  rfl

variable {V : Type*} [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsModuleTopology K V]
  [FiniteDimensional K V]

variable (ψ) in
/-- **Pontryagin self-duality of a vector space over a nonarchimedean local field.** For a
finite-dimensional `K`-vector space `V` with its module topology, a nontrivial continuous additive
character `ψ` of `K` and a bilinear pairing `B` for which `y ↦ B (·, y)` is a bijection onto the
dual space, `y ↦ ψ (B (·, y))` is an isomorphism of topological groups from `V` onto its
Pontryagin dual. -/
def localFieldPairingContinuousMulEquiv (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (B : V →ₗ[K] V →ₗ[K] K) (hB : Bijective B.flip) :
    Multiplicative V ≃ₜ* PontryaginDual (Multiplicative V) :=
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup K V
  let e := (Module.finBasis K V).equivFun
  let h : V ≃ₜ (Fin (Module.finrank K V) → K) :=
    { e.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  have : LocallyCompactSpace V := h.locallyCompactSpace_iff.2 inferInstance
  have : SigmaCompactSpace V := h.isClosedEmbedding.sigmaCompactSpace
  pairingContinuousMulEquiv ψ B hψ (IsModuleTopology.continuous_bilinear_of_finite_left B) h1
    (fun _ ↦ exists_eq_mulShift_of_continuous hψ h1) hB

end AddChar
