/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

/-!
# Coordinates on a completion along a decreasing filtration

Linear coefficients on a module identify its completion with a product when the restriction
of each coefficient to its own filtration step is surjective with kernel the next step.
This does not require the original module to be separated or the steps to split.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {F : ℕ → Submodule R M} (hF : Antitone F) (C : ∀ i, M →ₗ[R] N i)
variable (hk : ∀ i, ∀ x ∈ F i, C i x = 0 ↔ x ∈ F (i + 1))

include hF hk in
/-- The first `n` coefficients detect membership in filtration step `n`. -/
theorem mem_iff_coefficients_eq_zero (h0 : F 0 = ⊤) (x : M) (n : ℕ) :
    x ∈ F n ↔ ∀ i < n, C i x = 0 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Nat.forall_lt_succ_right, ← ih]
    exact ⟨fun h ↦ ⟨hF (Nat.le_succ n) h, (hk n x (hF (Nat.le_succ n) h)).mpr h⟩,
      fun h ↦ (hk n x h.1).mp h.2⟩

/-- Read coefficient `i` from the class at level `i + 1`. -/
def limQuotientsCoefficients (hk : ∀ i, ∀ x ∈ F i, C i x = 0 ↔ x ∈ F (i + 1)) :
    (quotients F hF).lim →ₗ[R] ∀ i, N i :=
  LinearMap.pi fun i ↦ quotientsLift F hF (i + 1) (C i)
    (fun y hy ↦ (hk i y (hF (Nat.le_succ i) hy)).mpr hy) ∘ₗ (quotients F hF).limπ (i + 1)

/-- Any representative at higher precision computes the same coefficient. -/
theorem limQuotientsCoefficients_apply {x : (quotients F hF).lim} {n i : ℕ} (hi : i < n)
    {y : M} (hy : quotientsπ F hF n y = (quotients F hF).limπ n x) :
    limQuotientsCoefficients hF C hk x i = C i y := by
  simp only [limQuotientsCoefficients, LinearMap.pi_apply, LinearMap.comp_apply,
    ← quotientsπ_eq_limπ_of_le (show i + 1 ≤ n from hi) hy]
  exact quotientsLift_quotientsπ F hF _ _ _ _

variable (h0 : F 0 = ⊤) (hs : ∀ i, ∀ z, ∃ x ∈ F i, C i x = z)

include h0 hs hk hF in
/-- Every finite list of coefficients admits a simultaneous representative. -/
theorem exists_coefficients_eq (z : ∀ i, N i) (n : ℕ) :
    ∃ x, ∀ i < n, C i x = z i := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy, he⟩ := hs n (z n - C n x)
    refine ⟨x + y, ?_⟩
    rw [Nat.forall_lt_succ_right]
    refine ⟨fun i hi ↦ ?_, by rw [map_add, he, add_sub_cancel]⟩
    rw [map_add, hx i hi, (mem_iff_coefficients_eq_zero hF C hk h0 y n).mp hy i hi, add_zero]

include h0 in
/-- Vanishing of a finite prefix is equivalent to vanishing in the corresponding quotient. -/
theorem limπ_eq_zero_iff_coefficients (x : (quotients F hF).lim) (n : ℕ) :
    (quotients F hF).limπ n x = 0 ↔ ∀ i < n, limQuotientsCoefficients hF C hk x i = 0 := by
  obtain ⟨y, hy⟩ := quotientsπ_surjective F hF n ((quotients F hF).limπ n x)
  rw [← hy, quotientsπ_eq_zero_iff, mem_iff_coefficients_eq_zero hF C hk h0]
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
    rw [limQuotientsCoefficients_apply hF C hk hi hy]

include h0 hs in
/-- The completion is the product of the coefficient modules. -/
theorem bijective_limQuotientsCoefficients :
    Function.Bijective (limQuotientsCoefficients hF C hk) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply (quotients F hF).lim_ext
    intro n
    rw [map_zero, limπ_eq_zero_iff_coefficients hF C hk h0]
    simp [hx]
  intro z
  choose y hy using exists_coefficients_eq hF C hk h0 hs z
  let x : (quotients F hF).Product := fun n ↦ quotientsπ F hF n (y n)
  have hx : x ∈ (quotients F hF).lim := by
    rw [mem_lim]
    intro n
    dsimp only [x]
    rw [transition_quotientsπ, quotientsπ_eq_quotientsπ_iff,
      mem_iff_coefficients_eq_zero hF C hk h0]
    intro i hi
    rw [map_sub, hy n i hi, hy (n + 1) i (Nat.lt_succ_of_lt hi), sub_self]
  refine ⟨⟨x, hx⟩, ?_⟩
  funext i
  exact (limQuotientsCoefficients_apply hF C hk (Nat.lt_succ_self i)
    (y := y (i + 1)) (by rw [limπ_apply])).trans (hy _ _ (Nat.lt_succ_self i))

/-- The expansion in coefficients, with no choice of splitting of the filtration. -/
def limQuotientsCoefficientsEquiv (h0 : F 0 = ⊤) (hs : ∀ i, ∀ z, ∃ x ∈ F i, C i x = z)
    (hk : ∀ i, ∀ x ∈ F i, C i x = 0 ↔ x ∈ F (i + 1)) :
    (quotients F hF).lim ≃ₗ[R] ∀ i, N i :=
  LinearEquiv.ofBijective _ (bijective_limQuotientsCoefficients hF C hk h0 hs)

/-- Evaluation of the coefficient equivalence uses the finite quotient projections. -/
@[simp]
theorem limQuotientsCoefficientsEquiv_apply (x : (quotients F hF).lim) :
    limQuotientsCoefficientsEquiv hF C h0 hs hk x = limQuotientsCoefficients hF C hk x :=
  (rfl)

/-- The expansion extends the given coefficients on the original module. -/
@[simp]
theorem limQuotientsCoefficients_toLimQuotients (x : M) (i : ℕ) :
    limQuotientsCoefficients hF C hk (toLimQuotients F hF x) i = C i x :=
  limQuotientsCoefficients_apply hF C hk (Nat.lt_succ_self i)
    (by rw [limπ_apply, coe_toLimQuotients_apply])

/-- An identity between two coefficients induced by a continuous semilinear map persists
on the completions. The two indices may differ, as for maps shifting the grading. -/
theorem limQuotientsCoefficients_map {S P : Type*} [Ring S] [AddCommGroup P] [Module S P]
    {τ : R →+* S} {G : ℕ → Submodule S P} (hG : Antitone G)
    {Q : ℕ → Type*} [∀ j, AddCommGroup (Q j)] [∀ j, Module S (Q j)]
    (D : ∀ j, P →ₗ[S] Q j) (hd : ∀ j, ∀ y ∈ G j, D j y = 0 ↔ y ∈ G (j + 1))
    (f : M →ₛₗ[τ] P) (hf : ∀ n, ∃ m, F m ≤ (G n).comap f)
    {i j : ℕ} (g : N i →ₛₗ[τ] Q j) (hg : ∀ y, D j (f y) = g (C i y))
    (x : (quotients F hF).lim) :
    limQuotientsCoefficients hG D hd (limQuotientsMap hF hG f hf x) j =
      g (limQuotientsCoefficients hF C hk x i) := by
  obtain ⟨m, hm⟩ := hf (j + 1)
  obtain ⟨y, hy⟩ := quotientsπ_surjective F hF (max m (i + 1))
    ((quotients F hF).limπ _ x)
  have he := limπ_limQuotientsMap hF hG f hf ((hF (le_max_left m (i + 1))).trans hm) hy
  rw [limQuotientsCoefficients_apply hG D hd (Nat.lt_succ_self j) he.symm,
    limQuotientsCoefficients_apply hF C hk (lt_of_lt_of_le (Nat.lt_succ_self i)
      (le_max_right m (i + 1))) hy, hg]

end TauCeti.ModuleTower
