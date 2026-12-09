/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.NumberTheory.ModularForms.Integral.Diamond
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GaloisConjugate
import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.RepresentationTheory.GaloisDescent.Coordinatewise

/-!
# Cusp forms on `Γ₁(N)` defined over a subfield of `ℂ`

For a subfield `K` of `ℂ`, the cusp forms on `Γ₁(N)` whose `q`-expansion coefficients at `∞` lie
in `K` form a `K`-subspace `TauCeti.CuspForm.definedOver K N k` of `S_k(Γ₁(N))`. This file proves
that these subspaces are a rational structure on `S_k(Γ₁(N))`, compatible with the diamond and
Hecke operators, in every weight: Deligne–Serre's rational descent (§2.6), here without
arithmetic models.

Everything rests on the Galois conjugates of cusp forms on `Γ₁(N)`: for every automorphism `τ`
of `ℂ`, applying `τ` to the coefficients of all diamond translates of a cusp form gives those of
another cusp form (`CuspForm.exists_qExpansion_diamondOpCusp_eq_map`), obtained through the
function field of `X(N)` rather than by applying the discontinuous `τ` to a holomorphic function.

* **Diamond stability.** If `f` is defined over `K` and `τ` fixes `K`, the conjugate of `f` by `τ`
  has the `q`-expansion of `f`, so it is `f`; hence `τ` fixes the coefficients of every diamond
  translate `⟨d⟩ f`, and these lie in `K` since `K` is the fixed field of its automorphism group
  in `ℂ`. So the condition at `∞` is also a condition on all diamond translates
  (`TauCeti.CuspForm.mem_definedOver_iff_mem_diamondIntegral`), and the Hecke recurrence then
  gives stability under `Tₚ` at every prime `p`, including `Uₚ` for `p ∣ N`.
* **A rational basis.** The conjugates make the space of `q`-expansions stable under the
  coefficientwise action of `Aut(ℂ)`, so `S_k(Γ₁(N))` has a basis of forms with rational
  coefficients (`TauCeti.CuspForm.exists_basis_mem_definedOver_bot`).
* **Descent.** In such a basis a form defined over `K` has coordinates in `K`: conjugating the
  coordinates by `τ` fixing `K` conjugates the `q`-expansion, which is fixed. So the rational basis
  is a `K`-basis of the forms defined over `K` (`TauCeti.CuspForm.basisDefinedOver`). For `K ⊆ L`
  the forms defined over `K` span those defined over `L`
  (`TauCeti.CuspForm.span_definedOver_of_le`). They form a full `K`-lattice in `S_k(Γ₁(N))`, so
  `K`-linearly independent forms defined over `K` stay linearly independent over `ℂ`, and the
  inclusion is the base change `ℂ ⊗_K S_k(Γ₁(N); K) ≅ S_k(Γ₁(N))`
  (`TauCeti.CuspForm.isBaseChange_definedOver`). For `K = ℚ` this says that the cusp forms with
  rational coefficients span `S_k(Γ₁(N))`
  (`TauCeti.CuspForm.span_setOf_forall_exists_ratCast_eq_eq_top`).

## Main definitions

* `TauCeti.CuspForm.definedOver K N k`: the cusp forms on `Γ₁(N)` of weight `k` with
  `q`-expansion coefficients at `∞` in `K`, as a `K`-subspace of `S_k(Γ₁(N))`.
* `TauCeti.CuspForm.basisDefinedOver K b hb`: a basis `b` of `S_k(Γ₁(N))` made of forms with
  rational coefficients, as a `K`-basis of `definedOver K N k`, with the coordinates of `b`
  (`TauCeti.CuspForm.basisDefinedOver_repr_apply`).

## Main results

* `TauCeti.CuspForm.diamondOpCusp_mem_definedOver`,
  `TauCeti.CuspForm.heckeTCuspNat_mem_definedOver`: stability under the diamond operators and
  under `Tₚ` at every prime `p`.
* `TauCeti.CuspForm.mem_definedOver_iff_mem_diamondIntegral`: a form is defined over `K` if and
  only if all its diamond translates are.
* `TauCeti.CuspForm.exists_basis_mem_definedOver_bot`: a basis of forms with rational
  coefficients.
* `TauCeti.CuspForm.repr_mem_of_mem_definedOver`, `TauCeti.CuspForm.definedOver_eq_span`: in such
  a basis, the forms defined over `K` are those with coordinates in `K`.
* `TauCeti.CuspForm.span_definedOver_of_le`: for `K ⊆ L`, the forms defined over `K` span those
  defined over `L` over `L`.
* `TauCeti.CuspForm.instIsFullLatticeDefinedOver`,
  `TauCeti.CuspForm.isBaseChange_definedOver`, `TauCeti.CuspForm.finrank_definedOver`: the forms
  defined over `K` are a `K`-structure on `S_k(Γ₁(N))`.
* `TauCeti.CuspForm.span_setOf_forall_exists_ratCast_eq_eq_top`: the cusp forms with rational
  `q`-expansion span `S_k(Γ₁(N))` over `ℂ`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §2.6.
* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §6.2, for the action of `Aut(ℂ)` on modular forms through their
  `q`-expansions.
-/

public section

open Module Matrix.SpecialLinearGroup CongruenceSubgroup ModularForm HeckeRing.GL2 UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.CuspForm

variable (K : IntermediateField ℚ ℂ) (N : ℕ) (k : ℤ)

/-- The cusp forms on `Γ₁(N)` of weight `k` whose `q`-expansion coefficients at `∞` all lie in the
subfield `K` of `ℂ`: the cusp forms defined over `K`, as a `K`-subspace of `S_k(Γ₁(N))`. -/
noncomputable def definedOver : Submodule K (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) where
  carrier := {f | ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ K}
  add_mem' {f g} hf hg n := by
    have h := CuspForm.qExpansionCoeffₗ_apply (k := k) one_pos
      (one_mem_strictPeriods_Gamma1_map N) n
    rw [← h, map_add, h, h]
    exact add_mem (hf n) (hg n)
  zero_mem' n := by
    rw [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N), map_zero]
    exact zero_mem K
  smul_mem' c f hf n := by
    rw [algebra_compatible_smul ℂ c f,
      ← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N), map_smul,
      CuspForm.qExpansionCoeffₗ_apply, smul_eq_mul, IntermediateField.algebraMap_apply]
    exact mul_mem c.property (hf n)

variable {K N k}

/-- Membership in `definedOver`: every coefficient at `∞` lies in `K`. -/
@[simp]
theorem mem_definedOver_iff {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} :
    f ∈ definedOver K N k ↔ ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ K :=
  Iff.rfl

/-- A form defined over `K` is defined over every larger field. -/
theorem mem_definedOver_of_le {L : IntermediateField ℚ ℂ} (h : K ≤ L)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ definedOver K N k) :
    f ∈ definedOver L N k :=
  fun n ↦ h (hf n)

/-- **Diamond stability.** The diamond translates of a cusp form defined over `K` are defined over
`K`. At level `0` the diamond operators are `⟨1⟩ = 1` and `⟨-1⟩ = (-1) ^ k`. -/
theorem diamondOpCusp_mem_definedOver (d : (ZMod N)ˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ definedOver K N k) : diamondOpCusp k d f ∈ definedOver K N k := by
  rcases eq_zero_or_neZero N with rfl | _
  · obtain rfl | rfl : d = 1 ∨ d = -1 := Int.units_eq_one_or d
    · simpa using hf
    · rw [diamondOpCusp_neg_one]
      exact (definedOver K 0 k).smul_mem (⟨(-1) ^ k, zpow_mem (neg_mem (one_mem K)) k⟩ : K) hf
  -- an automorphism `τ` of `ℂ` fixing `K` sends `f` to a conjugate with the `q`-expansion of `f`,
  -- hence to `f`, so it fixes the coefficients of every diamond translate of `f`
  intro n
  suffices h : (qExpansion 1 (diamondOpCusp k d f)).coeff n ∈ Set.range (algebraMap K ℂ) by
    simpa using h
  refine (IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
  obtain ⟨g, hg⟩ := CuspForm.exists_qExpansion_diamondOpCusp_eq_map f τ.toRingEquiv
  obtain rfl : g = f := CuspForm.qExpansion_injective one_pos
    (one_mem_strictPeriods_Gamma1_map N) <| by
      refine (qExpansion_eq_map_of_diamondOpCusp_eq_map hg).trans (PowerSeries.ext fun m ↦ ?_)
      rw [PowerSeries.coeff_map]
      exact τ.commutes ⟨_, hf m⟩
  simpa using congrArg (PowerSeries.coeff n) (hg d).symm

/-- A cusp form is defined over `K` if and only if all its diamond translates have their
coefficients at `∞` in `K`. -/
theorem mem_definedOver_iff_mem_diamondIntegral {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} :
    f ∈ definedOver K N k ↔ f ∈ diamondIntegral K.toSubfield.toSubring N k :=
  ⟨fun hf ↦ mem_diamondIntegral_iff.mpr fun d n ↦ diamondOpCusp_mem_definedOver d hf n,
    fun hf n ↦ qExpansion_coeff_mem_of_mem_diamondIntegral hf n⟩

/-- **Descent of coordinates.** In a basis `b` of `S_k(Γ₁(N))` made of forms with rational
coefficients, a cusp form defined over `K` has all its coordinates in `K`. -/
theorem repr_mem_of_mem_definedOver {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver ⊥ N k)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ definedOver K N k) (i : ι) :
    b.repr f i ∈ K := by
  -- an automorphism `τ` of `ℂ` fixing `K` fixes the coordinates of `f`: conjugating them by `τ`
  -- gives a form with the `q`-expansion of `f` conjugated by `τ`, which is that of `f`
  suffices h : b.repr f i ∈ Set.range (algebraMap K ℂ) by simpa using h
  refine (IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr fun τ ↦ ?_
  have hc (n : ℕ) (v : ι →₀ ℂ) : (qExpansion 1 (b.repr.symm v)).coeff n =
      v.sum fun j a ↦ a * (qExpansion 1 (b j)).coeff n := by
    simp only [← CuspForm.qExpansionCoeffₗ_apply one_pos (one_mem_strictPeriods_Gamma1_map N),
      Basis.repr_symm_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_smul,
      smul_eq_mul]
  have hg : b.repr.symm ((b.repr f).mapRange τ τ.map_zero) = f :=
    CuspForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N) <|
      PowerSeries.ext fun n ↦ by
        have hτf : τ ((qExpansion 1 f).coeff n) = (qExpansion 1 f).coeff n := by
          simpa using τ.commutes ⟨_, hf n⟩
        have hf' := hc n (b.repr f)
        rw [LinearEquiv.symm_apply_apply] at hf'
        rw [hc, Finsupp.sum_mapRange_index (by simp), ← hτf, hf', map_finsuppSum]
        refine Finsupp.sum_congr fun j _ ↦ ?_
        rw [map_mul, show τ ((qExpansion 1 (b j)).coeff n) = (qExpansion 1 (b j)).coeff n by
          simpa using τ.commutes ⟨_, mem_definedOver_of_le bot_le (hb j) n⟩]
  simpa using DFunLike.congr_fun (congrArg b.repr hg) i

/-- **Rational descent.** For a basis `b` of `S_k(Γ₁(N))` made of forms with rational
coefficients, the cusp forms defined over `K` are exactly the `K`-linear combinations of the
`b i`. -/
theorem definedOver_eq_span {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver ⊥ N k) :
    definedOver K N k = Submodule.span K (Set.range b) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦ Submodule.smul_mem _
      (⟨_, repr_mem_of_mem_definedOver b hb hf i⟩ : K) (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact mem_definedOver_of_le bot_le (hb i)

variable (K) in
/-- A basis of `S_k(Γ₁(N))` made of forms with rational coefficients, as a `K`-basis of the cusp
forms defined over `K`. -/
noncomputable def basisDefinedOver {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver ⊥ N k) :
    Basis ι K (definedOver K N k) :=
  (Basis.span (b.linearIndependent.restrict_scalars' K)).map
    (LinearEquiv.ofEq _ _ (definedOver_eq_span b hb).symm)

/-- The vectors of `basisDefinedOver K b hb` are those of `b`. -/
@[simp]
theorem coe_basisDefinedOver_apply {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver ⊥ N k)
    (i : ι) : (basisDefinedOver K b hb i : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) = b i := by
  simp [basisDefinedOver]

/-- The coordinates of a form defined over `K` in `basisDefinedOver K b hb` are its coordinates
in `b`. -/
@[simp]
theorem basisDefinedOver_repr_apply {ι : Type*}
    (b : Basis ι ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) (hb : ∀ i, b i ∈ definedOver ⊥ N k)
    (f : definedOver K N k) (i : ι) : ((basisDefinedOver K b hb).repr f i : ℂ) = b.repr f i := by
  have : (Finsupp.mapRange.linearMap (Algebra.linearMap K ℂ)).comp
      (basisDefinedOver K b hb).repr.toLinearMap =
      (b.repr.toLinearMap.restrictScalars K).comp (definedOver K N k).subtype :=
    (basisDefinedOver K b hb).ext fun j ↦ by simp
  simpa using DFunLike.congr_fun (LinearMap.congr_fun this f) i

variable [NeZero N]

/-- **Hecke stability.** For a prime `p`, the Hecke operator `Tₚ` maps the cusp forms defined over
`K` into themselves; when `p ∣ N` it is `Uₚ`. There is no condition on the weight: the factor
`p ^ (k - 1)` of the recurrence for the coefficients of `Tₚ f` is rational for every integer `k`. -/
theorem heckeTCuspNat_mem_definedOver {p : ℕ} (hp : p.Prime)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ definedOver K N k) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f ∈ definedOver K N k := fun n ↦ by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [heckeTCuspNat_def, qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp]
  refine add_mem (hf _) ?_
  split_ifs
  · refine mul_mem (zpow_mem (natCast_mem K p) _) ?_
    by_cases h : p.Coprime N
    · rw [diamondOpCuspNat_of_coprime k h]
      exact diamondOpCusp_mem_definedOver _ hf _
    · rw [diamondOpCuspNat_of_not_coprime k h, LinearMap.zero_apply]
      exact (definedOver K N k).zero_mem _
  · exact zero_mem K

variable (N k) in
/-- **A rational basis.** `S_k(Γ₁(N))` has a basis, indexed by `Fin (finrank ℂ S_k(Γ₁(N)))`, of
cusp forms with rational `q`-expansion coefficients at `∞`. -/
theorem exists_basis_mem_definedOver_bot :
    ∃ b : Basis (Fin (finrank ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k))) ℂ
      (CuspForm ((Gamma1 N).map (mapGL ℝ)) k), ∀ i, b i ∈ definedOver ⊥ N k := by
  -- the `q`-expansion coefficients are coordinates whose image is stable under every
  -- automorphism of `ℂ` acting coefficientwise
  let φ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ℕ → ℂ :=
    LinearMap.pi fun n ↦ CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map N) k n
  obtain ⟨b, hb⟩ := φ.exists_basis_apply_mem_range_algebraMap (K := ℚ) fun τ f ↦ by
    obtain ⟨g, hg⟩ := CuspForm.exists_qExpansion_diamondOpCusp_eq_map f τ.toRingEquiv
    exact ⟨g, funext fun n ↦ by simp [φ, qExpansion_eq_map_of_diamondOpCusp_eq_map hg]⟩
  exact ⟨b, fun i n ↦ IntermediateField.mem_bot.mpr (by simpa [φ] using hb i n)⟩

/-- **Descent along an extension.** For subfields `K ⊆ L` of `ℂ`, the cusp forms defined over `L`
are the `L`-linear combinations of those defined over `K`. -/
theorem span_definedOver_of_le {L : IntermediateField ℚ ℂ} (h : K ≤ L) :
    Submodule.span L (definedOver K N k : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) =
      definedOver L N k := by
  obtain ⟨b, hb⟩ := exists_basis_mem_definedOver_bot N k
  refine le_antisymm (Submodule.span_le.mpr fun f hf ↦ mem_definedOver_of_le h hf) ?_
  rw [definedOver_eq_span b hb]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ mem_definedOver_of_le bot_le (hb i))

/-- **The `K`-structure.** The cusp forms defined over `K` are a full `K`-lattice in
`S_k(Γ₁(N))`: a finite-dimensional `K`-subspace spanning `S_k(Γ₁(N))` over `ℂ` whose
`K`-linearly independent families are linearly independent over `ℂ`. -/
instance instIsFullLatticeDefinedOver : (definedOver K N k).IsFullLattice ℂ := by
  obtain ⟨b, hb⟩ := exists_basis_mem_definedOver_bot N k
  rw [definedOver_eq_span b hb]
  infer_instance

/-- **Base change.** The inclusion of the cusp forms defined over `K` exhibits `S_k(Γ₁(N))` as
their base change to `ℂ`: `ℂ ⊗_K S_k(Γ₁(N); K) ≅ S_k(Γ₁(N))`. -/
theorem isBaseChange_definedOver : IsBaseChange ℂ (definedOver K N k).subtype :=
  Submodule.isBaseChange_subtype _

/-- The cusp forms defined over `K` have dimension over `K` the dimension of `S_k(Γ₁(N))`. -/
theorem finrank_definedOver :
    finrank K (definedOver K N k) = finrank ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  Submodule.IsFullLattice.finrank_eq ℂ _

/-- The cusp forms defined over `K` span `S_k(Γ₁(N))` over `ℂ`. -/
theorem span_definedOver_eq_top :
    Submodule.span ℂ (definedOver K N k : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) = ⊤ :=
  Submodule.IsFullLattice.span_eq_top

variable (N k) in
/-- **Rational spanning.** The cusp forms on `Γ₁(N)` with rational `q`-expansion coefficients at
`∞` span `S_k(Γ₁(N))` over `ℂ`. -/
theorem span_setOf_forall_exists_ratCast_eq_eq_top :
    Submodule.span ℂ {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k |
      ∀ n : ℕ, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff n} = ⊤ := by
  convert span_definedOver_eq_top (K := ⊥) (N := N) (k := k) using 2
  ext f
  simp [IntermediateField.mem_bot]

end TauCeti.CuspForm
