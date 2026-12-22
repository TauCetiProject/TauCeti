/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.MultiplicativeTheta
public import TauCeti.LinearAlgebra.Matrix.Resonance
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import TauCeti.Topology.Separation.Hausdorff

/-!
# Admissible directions and admissible domains for q-difference summation

For a field `K`, a unit `q : Kˣ`, integral slopes `μ : ι → ℤ`, and constant matrices `C i`, a
direction `c : Kˣ` is *admissible* (`TauCeti.IsAdmissibleDirection`) when
`c^(μ j - μ i) * α ∉ q^ℤ * β` for all `i, j` with `μ i < μ j`, `α ∈ σ(C i)`, and `β ∈ σ(C j)`.
Over an algebraically closed field `K`, admissibility is equivalent to bijectivity of every
shifted coefficient operator `-Matrix.sylvesterMap ((c : K)^(μ j - μ i) • C i) ((q : K)^k • C j)`
(`TauCeti.isAdmissibleDirection_iff_forall_bijective_neg_sylvesterMap`). When `ι` is finite and
every `C i` is invertible, the non-admissible classes form a finite subset `forbiddenDirections`
of `Kˣ / q^ℤ` (`TauCeti.finite_forbiddenDirections`).
The same finiteness result for a Levi matrix is
`TauCeti.finite_forbiddenDirections_of_mem_leviSubgroup`.

Over a normed field `𝕜`, `TauCeti.admissibleDomain q c` is `{z : 𝕜 | z ≠ 0 ∧ Θ_q(z / c) ≠ 0}`.
When `𝕜` is complete, `‖q‖ < 1`, and `c ≠ 0`, this is `𝕜ˣ \ (-c * q^ℤ)`, equivalently the
preimage of `𝕜ˣ / q^ℤ \ {[-c]}`. For `q ≠ 0` and `c ≠ 0` it is `q`-invariant and depends only on
the class of `c` modulo `q^ℤ`; over `ℂ` with `‖q‖ < 1` and `c ≠ 0`, it is open and contains a
punctured neighborhood of every nonzero point.

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), Theorem 3.1 and Lemma 3.2.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), Chapters 5–6.
-/

public noncomputable section

open Filter Set Topology

namespace TauCeti

/-! ### Admissible and forbidden directions -/

section Admissible

variable {K ι : Type*} [Field K] {r : ι → Type*}

/-- A direction `c : Kˣ` is admissible for `(q, μ, C)` if `c^(μ j - μ i) * α ∉ q^ℤ * β`
whenever `μ i < μ j`, `α ∈ σ(C i)`, and `β ∈ σ(C j)`. -/
def IsAdmissibleDirection [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : Kˣ) (μ : ι → ℤ) (C : ∀ i, Matrix (r i) (r i) K) (c : Kˣ) : Prop :=
  ∀ i j, μ i < μ j → ∀ α ∈ spectrum K (C i), ∀ β ∈ spectrum K (C j), ∀ k : ℤ,
    (c : K) ^ (μ j - μ i) * α ≠ (q : K) ^ k * β

/-- Unfolding characterization of `IsAdmissibleDirection`. -/
theorem isAdmissibleDirection_iff [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : Kˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) K} {c : Kˣ} :
    IsAdmissibleDirection q μ C c ↔
      ∀ i j, μ i < μ j → ∀ α ∈ spectrum K (C i), ∀ β ∈ spectrum K (C j), ∀ k : ℤ,
        (c : K) ^ (μ j - μ i) * α ≠ (q : K) ^ k * β :=
  Iff.rfl

/-- Admissibility of a direction `c : Kˣ` depends only on its class in `Kˣ ⧸ Subgroup.zpowers q`. -/
theorem isAdmissibleDirection_iff_of_quotientGroup_mk_eq
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : Kˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) K} {c₁ c₂ : Kˣ}
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂) :
    IsAdmissibleDirection q μ C c₁ ↔ IsAdmissibleDirection q μ C c₂ := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_eq_mk_zpowers_iff.mp hmk
  have hshift (k : ℤ) (i j : ι) (α β : K) :
      ((q ^ m * c₂ : Kˣ) : K) ^ (μ j - μ i) * α = (q : K) ^ k * β ↔
        (c₂ : K) ^ (μ j - μ i) * α = (q : K) ^ (k - m * (μ j - μ i)) * β := by
    have hqpow : (q : K) ^ (m * (μ j - μ i)) ≠ 0 := zpow_ne_zero _ (Units.ne_zero q)
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, mul_zpow, ← _root_.zpow_mul,
      zpow_sub₀ (Units.ne_zero q)]
    field_simp [hqpow]
  simp only [isAdmissibleDirection_iff, ne_eq]
  exact ⟨fun h i j hij α hα β hβ k heq ↦
      h i j hij α hα β hβ _ ((hshift (k + m * (μ j - μ i)) i j α β).mpr (by
        simpa [add_sub_cancel_right] using heq)),
    fun h i j hij α hα β hβ k heq ↦
      h i j hij α hα β hβ _ ((hshift k i j α β).mp heq)⟩

open scoped Pointwise in
private theorem isAdmissibleDirection_iff_forall_nonresonant
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : Kˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) K} {c : Kˣ} :
    IsAdmissibleDirection q μ C c ↔
      ∀ i j, μ i < μ j → ∀ α ∈ spectrum K ((c : K) ^ (μ j - μ i) • C i),
        ∀ β ∈ spectrum K (C j), ∀ k : ℤ, (q : K) ^ k * β ≠ α := by
  have hspec (i j : ι) :
      spectrum K ((c : K) ^ (μ j - μ i) • C i) = (c ^ (μ j - μ i) : Kˣ) • spectrum K (C i) := by
    rw [← Units.val_zpow_eq_zpow_val, ← Units.smul_def, spectrum.unit_smul_eq_smul]
  simp only [isAdmissibleDirection_iff, hspec, Set.mem_smul_set, Units.smul_def,
    Units.val_zpow_eq_zpow_val, smul_eq_mul, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ne_comm]

/-- An admissible direction yields spectral nonresonance between `(c^(μ j - μ i) • C i)` and
`C j` at every positive slope gap `μ i < μ j`. -/
theorem IsAdmissibleDirection.nonresonant [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : Kˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) K} {c : Kˣ}
    (hc : IsAdmissibleDirection q μ C c) {i j : ι} (hij : μ i < μ j) :
    ∀ α ∈ spectrum K ((c : K) ^ (μ j - μ i) • C i), ∀ β ∈ spectrum K (C j), ∀ k : ℤ,
      (q : K) ^ k * β ≠ α :=
  isAdmissibleDirection_iff_forall_nonresonant.mp hc i j hij

/-- Over an algebraically closed field, a direction `c : Kˣ` is admissible if and only if for
every positive slope gap `μ i < μ j` and every `k : ℤ`, the shifted block operator
`-Matrix.sylvesterMap ((c : K)^(μ j - μ i) • C i) ((q : K)^k • C j)` is bijective. -/
theorem isAdmissibleDirection_iff_forall_bijective_neg_sylvesterMap
    [IsAlgClosed K] [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : Kˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) K} {c : Kˣ} :
    IsAdmissibleDirection q μ C c ↔
      ∀ i j, μ i < μ j → ∀ k : ℤ,
        Function.Bijective
          (-Matrix.sylvesterMap ((c : K) ^ (μ j - μ i) • C i) ((q : K) ^ k • C j)) := by
  rw [isAdmissibleDirection_iff_forall_nonresonant]
  simp_rw [← Units.val_zpow_eq_zpow_val q, Matrix.bijective_neg_sylvesterMap_smul_iff,
    Units.val_zpow_eq_zpow_val]
  exact ⟨fun h i j hij k α hα β hβ ↦ h i j hij α hα β hβ k,
    fun h i j hij α hα β hβ k ↦ h i j hij k α hα β hβ⟩

/-- The set of non-admissible directions in the quotient `Kˣ / q^ℤ` (the elliptic quotient when
`K = ℂ` and `0 < ‖q‖ < 1`). -/
def forbiddenDirections [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : Kˣ) (μ : ι → ℤ) (C : ∀ i, Matrix (r i) (r i) K) :
    Set (Kˣ ⧸ Subgroup.zpowers q) :=
  {x | ∃ c : Kˣ, QuotientGroup.mk c = x ∧ ¬ IsAdmissibleDirection q μ C c}

/-- A direction class `[c]` lies in `forbiddenDirections q μ C` if and only if `c` is not
admissible. -/
@[simp]
theorem mk_mem_forbiddenDirections_iff [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : Kˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) K} {c : Kˣ} :
    QuotientGroup.mk (s := Subgroup.zpowers q) c ∈ forbiddenDirections q μ C ↔
      ¬ IsAdmissibleDirection q μ C c :=
  ⟨fun ⟨_, hmk, hc'⟩ ↦ mt (isAdmissibleDirection_iff_of_quotientGroup_mk_eq hmk).mpr hc',
    fun hc ↦ ⟨c, rfl, hc⟩⟩

/-- A direction class `[c]` avoids `forbiddenDirections q μ C` if and only if `c` is admissible. -/
theorem mk_notMem_forbiddenDirections_iff [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    {q : Kˣ} {μ : ι → ℤ} {C : ∀ i, Matrix (r i) (r i) K} {c : Kˣ} :
    QuotientGroup.mk (s := Subgroup.zpowers q) c ∉ forbiddenDirections q μ C ↔
      IsAdmissibleDirection q μ C c := by
  rw [mk_mem_forbiddenDirections_iff, not_not]

private theorem finite_pair_forbidden [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : Kˣ) (μ : ι → ℤ) {C : ∀ i, Matrix (r i) (r i) K} (hC : ∀ i, IsUnit (C i))
    {i j : ι} (hij : μ i < μ j) :
    {x : Kˣ ⧸ Subgroup.zpowers q | ∃ c : Kˣ, QuotientGroup.mk c = x ∧
      ∃ α ∈ spectrum K (C i), ∃ β ∈ spectrum K (C j), ∃ k : ℤ,
        (c : K) ^ (μ j - μ i) * α = (q : K) ^ k * β}.Finite := by
  let d : ℕ := (μ j - μ i).toNat
  have hd : d ≠ 0 := by omega
  have hdz : (d : ℤ) = μ j - μ i := Int.toNat_of_nonneg (by omega)
  have hroot : {u : Kˣ | u ^ d = 1}.Finite := by
    have := NeZero.mk hd
    have hset : {u : Kˣ | u ^ d = 1} = (rootsOfUnity d K : Set Kˣ) := by
      ext u
      simp [mem_rootsOfUnity]
    rw [hset]
    exact Set.finite_coe_iff.mpr (inferInstance : Finite (rootsOfUnity d K))
  have hfib (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0) :
      {x : Kˣ ⧸ Subgroup.zpowers q | ∃ c : Kˣ, QuotientGroup.mk c = x ∧
        ∃ k : ℤ, (c : K) ^ (μ j - μ i) * α = (q : K) ^ k * β}.Finite := by
    refine (QuotientGroup.finite_preimage_powMonoidHom_quotient_zpowers q hroot
      (QuotientGroup.mk (Units.mk0 (β / α) (div_ne_zero hβ hα)))).subset ?_
    rintro x ⟨c, rfl, k, hk⟩
    rw [Set.mem_ofPred_eq, ← QuotientGroup.mk_pow, QuotientGroup.mk_eq_mk_zpowers_iff]
    refine ⟨k, Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_mk0]
    rw [← zpow_natCast, hdz, mul_div_assoc', ← hk, mul_div_cancel_right₀ _ hα]
  refine (((Matrix.finite_spectrum (C i)).biUnion fun α hα ↦
    (Matrix.finite_spectrum (C j)).biUnion fun β hβ ↦
      hfib α β (fun h0 ↦ spectrum.zero_notMem K (hC i) (h0 ▸ hα))
        (fun h0 ↦ spectrum.zero_notMem K (hC j) (h0 ▸ hβ)))).subset ?_
  rintro x ⟨c, rfl, α, hα, β, hβ, k, hk⟩
  exact Set.mem_biUnion hα (Set.mem_biUnion hβ ⟨c, rfl, k, hk⟩)

private theorem forbiddenDirections_subset_biUnion [∀ i, Fintype (r i)]
    [∀ i, DecidableEq (r i)] (q : Kˣ) (μ : ι → ℤ) (C : ∀ i, Matrix (r i) (r i) K) :
    forbiddenDirections q μ C ⊆ ⋃ i ∈ Set.univ, ⋃ j ∈ {j | μ i < μ j},
      {x : Kˣ ⧸ Subgroup.zpowers q | ∃ c : Kˣ, QuotientGroup.mk c = x ∧
        ∃ α ∈ spectrum K (C i), ∃ β ∈ spectrum K (C j), ∃ k : ℤ,
          (c : K) ^ (μ j - μ i) * α = (q : K) ^ k * β} := by
  rintro x ⟨c, rfl, hc⟩
  simp only [isAdmissibleDirection_iff, not_forall, not_ne_iff] at hc
  obtain ⟨i, j, hij, α, hα, β, hβ, k, hk⟩ := hc
  exact Set.mem_biUnion (Set.mem_univ i)
    (Set.mem_biUnion hij ⟨c, rfl, α, hα, β, hβ, k, hk⟩)

/-- When every `C i` is invertible and `ι` is finite, there are only finitely many forbidden
directions in `Kˣ ⧸ Subgroup.zpowers q`. -/
theorem finite_forbiddenDirections [Finite ι] [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : Kˣ) (μ : ι → ℤ) {C : ∀ i, Matrix (r i) (r i) K} (hC : ∀ i, IsUnit (C i)) :
    (forbiddenDirections q μ C).Finite :=
  ((Set.finite_univ.biUnion fun i _ ↦
    (Set.toFinite {j : ι | μ i < μ j}).biUnion fun _ hij ↦
      finite_pair_forbidden q μ hC hij)).subset (forbiddenDirections_subset_biUnion q μ C)

/-- Countably many invertible blocks exclude at most countably many directions. -/
theorem _root_.Units.countable_forbiddenDirections [Countable ι]
    [∀ i, Fintype (r i)] [∀ i, DecidableEq (r i)]
    (q : Kˣ) (μ : ι → ℤ) {C : ∀ i, Matrix (r i) (r i) K} (hC : ∀ i, IsUnit (C i)) :
    (forbiddenDirections q μ C).Countable :=
  ((Set.countable_univ.biUnion fun i _ ↦
    (Set.to_countable {j : ι | μ i < μ j}).biUnion fun _ hij ↦
      (finite_pair_forbidden q μ hC hij).countable)).mono
        (forbiddenDirections_subset_biUnion q μ C)

end Admissible

/-! ### Finiteness of forbidden directions for a Levi matrix -/

section LeviAdmissible

open Matrix TauCeti.BlockTriangularGroup

variable {K m : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- The forbidden directions of a finite-rank Levi matrix `C ∈ leviSubgroup μ K` form a finite
subset of `Kˣ ⧸ Subgroup.zpowers q`. -/
theorem finite_forbiddenDirections_of_mem_leviSubgroup (q : Kˣ) (μ : m → ℤ) {C : GL m K}
    (hC : C ∈ leviSubgroup μ K) :
    (forbiddenDirections q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val)).Finite := by
  classical
  let s := Finset.univ.image μ
  have hmem (i : ℤ) {α : K} (hα : α ∈ spectrum K (leviDiagBlock hC i).val) : i ∈ s := by
    by_contra hns
    have : IsEmpty {x : m // μ x = i} :=
      ⟨fun ⟨x, hx⟩ ↦ hns (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)⟩
    exact spectrum.mem_iff.mp hα (isUnit_of_subsingleton _)
  have hsub : forbiddenDirections q (id : ℤ → ℤ) (fun a ↦ (leviDiagBlock hC a).val) ⊆
      forbiddenDirections q (Subtype.val : s → ℤ) (fun a ↦ (leviDiagBlock hC a.val).val) := by
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H c =>
      rw [mk_mem_forbiddenDirections_iff] at hx ⊢
      exact fun h ↦ hx (isAdmissibleDirection_iff.mpr fun i j hij α hα β hβ k ↦
        isAdmissibleDirection_iff.mp h ⟨i, hmem i hα⟩ ⟨j, hmem j hβ⟩ hij α hα β hβ k)
  exact (finite_forbiddenDirections q (Subtype.val : s → ℤ)
    (fun a ↦ (leviDiagBlock hC a.val).isUnit)).subset hsub

end LeviAdmissible

/-! ### Admissible domains -/

section AdmissibleDomain

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The set of nonzero points `z` where `Θ_q(z / c) ≠ 0`. When `𝕜` is complete with `‖q‖ < 1`
and `c ≠ 0`, this is `𝕜ˣ \ (-c * q^ℤ)`; for `q ≠ 0` and `c ≠ 0` it is `q`-invariant, and over
`ℂ` it is open. -/
def admissibleDomain (q c : 𝕜) : Set 𝕜 :=
  {z : 𝕜 | z ≠ 0 ∧ multTheta q (z / c) ≠ 0}

/-- Membership in `admissibleDomain q c` means `z ≠ 0` and `Θ_q(z / c) ≠ 0`. -/
@[simp]
theorem mem_admissibleDomain_iff (q c z : 𝕜) :
    z ∈ admissibleDomain q c ↔ z ≠ 0 ∧ multTheta q (z / c) ≠ 0 :=
  Iff.rfl

/-- Every point of `admissibleDomain q c` avoids the zeros of `z ↦ Θ_q(z / c)`. -/
theorem multTheta_div_ne_zero_of_mem_admissibleDomain {q c z : 𝕜}
    (hz : z ∈ admissibleDomain q c) : multTheta q (z / c) ≠ 0 :=
  ((mem_admissibleDomain_iff q c z).mp hz).2

/-- Multiplication by `q` preserves `admissibleDomain q c` whenever `q ≠ 0` and `c ≠ 0`. -/
@[simp high]
theorem mul_mem_admissibleDomain_iff {q c z : 𝕜} (hq₀ : q ≠ 0) (hc : c ≠ 0) :
    q * z ∈ admissibleDomain q c ↔ z ∈ admissibleDomain q c := by
  simp only [mem_admissibleDomain_iff, mul_ne_zero_iff]
  refine ⟨fun ⟨hqz, hθ⟩ ↦ ⟨hqz.2, ?_⟩, fun ⟨hz, hθ⟩ ↦ ⟨⟨hq₀, hz⟩, ?_⟩⟩
  · rw [mul_div_assoc, multTheta_mul_left hq₀ (div_ne_zero hqz.2 hc), mul_ne_zero_iff] at hθ
    exact hθ.2
  · rw [mul_div_assoc, multTheta_mul_left hq₀ (div_ne_zero hz hc), mul_ne_zero_iff]
    exact ⟨inv_ne_zero (div_ne_zero hz hc), hθ⟩

/-- The admissible domain excludes zero. -/
theorem ne_zero_of_mem_admissibleDomain {q c z : 𝕜} (hz : z ∈ admissibleDomain q c) : z ≠ 0 :=
  ((mem_admissibleDomain_iff q c z).mp hz).1

/-- Multiplication by `q` preserves `admissibleDomain q c` for units `q` and `c`. -/
theorem mul_mem_admissibleDomain {q c : 𝕜ˣ} {z : 𝕜}
    (hz : z ∈ admissibleDomain (q : 𝕜) (c : 𝕜)) : (q : 𝕜) * z ∈ admissibleDomain (q : 𝕜) (c : 𝕜) :=
  (mul_mem_admissibleDomain_iff q.ne_zero c.ne_zero).mpr hz

/-- The domain `admissibleDomain q c` depends only on the class of `c` in
`𝕜ˣ ⧸ Subgroup.zpowers q`. -/
theorem admissibleDomain_eq_of_quotientGroup_mk_eq {q : 𝕜ˣ} {c₁ c₂ : 𝕜ˣ}
    (hmk : QuotientGroup.mk (s := Subgroup.zpowers q) c₁ = QuotientGroup.mk c₂) :
    admissibleDomain (q : 𝕜) (c₁ : 𝕜) = admissibleDomain (q : 𝕜) (c₂ : 𝕜) := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_eq_mk_zpowers_iff.mp hmk.symm
  ext z
  simp only [mem_admissibleDomain_iff, and_congr_right_iff]
  intro hz
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val,
    multTheta_div_zpow_mul (Units.ne_zero q) (Units.ne_zero c₁) hz m,
    mul_ne_zero_iff, mul_ne_zero_iff]
  simp [zpow_ne_zero _ (Units.ne_zero q), zpow_ne_zero m (div_ne_zero hz (Units.ne_zero c₁))]

section CompleteSpace

variable [CompleteSpace 𝕜]

/-- For `‖q‖ < 1` and `c ≠ 0` in a complete normed field, `admissibleDomain q c` is
`𝕜ˣ \ (-c * q^ℤ)`. -/
theorem mem_admissibleDomain_iff_forall_ne {q c z : 𝕜} (hq : ‖q‖ < 1) (hc : c ≠ 0) :
    z ∈ admissibleDomain q c ↔ z ≠ 0 ∧ ∀ k : ℤ, z ≠ -(c * q ^ k) := by
  rw [mem_admissibleDomain_iff]
  refine and_congr_right fun hz ↦ ?_
  rw [ne_eq, multTheta_eq_zero_iff hq (div_ne_zero hz hc)]
  push Not
  exact forall_congr' fun k ↦ not_congr <| by
    rw [div_eq_iff hc, neg_mul, mul_comm (q ^ k) c, eq_comm]

/-- For `‖q‖ < 1` in a complete normed field and units `c, z : 𝕜ˣ`, `(z : 𝕜)` belongs to
`admissibleDomain q c` if and only if `[z] ≠ [-c]` in `𝕜ˣ ⧸ Subgroup.zpowers q`. -/
theorem val_mem_admissibleDomain_iff_mk_ne_mk_neg {q c z : 𝕜ˣ} (hq : ‖(q : 𝕜)‖ < 1) :
    (z : 𝕜) ∈ admissibleDomain (q : 𝕜) (c : 𝕜) ↔
      QuotientGroup.mk (s := Subgroup.zpowers q) z ≠ QuotientGroup.mk (-c) := by
  rw [mem_admissibleDomain_iff_forall_ne hq (Units.ne_zero c), and_iff_right (Units.ne_zero z),
    ne_eq, QuotientGroup.mk_eq_mk_zpowers_iff]
  push Not
  refine forall_congr' fun k ↦ not_congr ?_
  simp only [Units.ext_iff, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_neg, mul_neg,
    mul_comm ((q : 𝕜) ^ k) (c : 𝕜)]

end CompleteSpace

end NormedField

section Complex

/-- For `‖q‖ < 1` and `c ≠ 0` over `ℂ`, `admissibleDomain q c` is open. -/
theorem isOpen_admissibleDomain {q c : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0) :
    IsOpen (admissibleDomain q c) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  have hne : ∀ᶠ w in 𝓝 z, multTheta q (w / c) ≠ 0 :=
    (analyticAt_multTheta_div hq hc hz.1).continuousAt.eventually_ne hz.2
  filter_upwards [isOpen_compl_singleton.mem_nhds hz.1, hne] with w hw1 hw2
  exact ⟨hw1, hw2⟩

/-- For `‖q‖ < 1` and `c ≠ 0` over `ℂ`, `admissibleDomain q c` belongs to the punctured
neighborhood filter `𝓝[≠] z₀` of every nonzero point `z₀`. -/
theorem admissibleDomain_mem_nhdsNE {q : ℂ} (hq : ‖q‖ < 1) {c : ℂ} (hc : c ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    admissibleDomain q c ∈ 𝓝[≠] z₀ := by
  have hg_ana := analyticAt_multTheta_div hq hc hz₀
  have hg_ord : meromorphicOrderAt (fun w ↦ multTheta q (w / c)) z₀ ≠ ⊤ := by
    rw [meromorphicOrderAt_multTheta_div hq hc hz₀]
    split_ifs <;> exact WithTop.coe_ne_top
  filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hz₀),
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hg_ana.meromorphicAt).mp hg_ord]
    with z hz₁ hz₂
  exact ⟨hz₁, hz₂⟩

/-- Continuous maps to a Hausdorff space agreeing on the admissible domain agree
on the entire punctured plane. -/
theorem eqOn_of_eqOn_admissibleDomain {q c : ℂ} (hq : ‖q‖ < 1) (hc : c ≠ 0)
    {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℂ → X}
    (hf : ContinuousOn f {0}ᶜ) (hg : ContinuousOn g {0}ᶜ)
    (h : EqOn f g (admissibleDomain q c)) : EqOn f g {0}ᶜ := by
  intro z hz
  have hn := isOpen_compl_singleton.mem_nhds hz
  exact (hf.continuousAt hn).eq_of_eventuallyEq_nhdsNE (hg.continuousAt hn)
    (Filter.mem_of_superset (admissibleDomain_mem_nhdsNE hq hc hz) h)

end Complex

end AdmissibleDomain

end TauCeti
