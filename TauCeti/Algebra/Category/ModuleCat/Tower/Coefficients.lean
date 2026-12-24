/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Coefficients
public import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient

/-!
# Coordinates on a completion along a decreasing filtration

Linear coefficients on a module identify its completion with a product when `F 0 = ⊤` and
each coefficient restricted to its own filtration step is surjective with kernel the next step.
This does not require the original module to be separated or the steps to split.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {F : ℕ → Submodule R M} (hF : Antitone F) (C : ∀ i, M →ₗ[R] N i)
variable (hk : ∀ i, ∀ x ∈ F i, C i x = 0 ↔ x ∈ F (i + 1))

variable (hv : ∀ i, F (i + 1) ≤ LinearMap.ker (C i))

/-- Read coefficient `i` from the class at level `i + 1`. -/
def limQuotientsCoefficients (hv : ∀ i, F (i + 1) ≤ LinearMap.ker (C i)) :
    (quotients F hF).lim →ₗ[R] ∀ i, N i :=
  LinearMap.pi fun i ↦ quotientsLift F hF (i + 1) (C i)
    (hv i) ∘ₗ (quotients F hF).limπ (i + 1)

/-- Any representative at higher precision computes the same coefficient. -/
theorem limQuotientsCoefficients_apply {x : (quotients F hF).lim} {n i : ℕ} (hi : i < n)
    {y : M} (hy : quotientsπ F hF n y = (quotients F hF).limπ n x) :
    limQuotientsCoefficients hF C hv x i = C i y := by
  simp only [limQuotientsCoefficients, LinearMap.pi_apply, LinearMap.comp_apply,
    ← quotientsπ_eq_limπ_of_le (show i + 1 ≤ n from hi) hy]
  exact quotientsLift_quotientsπ F hF _ _ _ _

variable (h0 : F 0 = ⊤) (hs : ∀ i, ∀ z, ∃ x ∈ F i, C i x = z)

include h0 in
/-- Vanishing of a finite prefix is equivalent to vanishing in the corresponding quotient. -/
theorem limπ_eq_zero_iff_coefficients (x : (quotients F hF).lim) (n : ℕ) :
    (quotients F hF).limπ n x = 0 ↔
      ∀ i < n,
        limQuotientsCoefficients hF C (succ_le_ker_of_forall_eq_zero_iff hF C hk) x i = 0 := by
  obtain ⟨y, hy⟩ := quotientsπ_surjective F hF n ((quotients F hF).limπ n x)
  rw [← hy, quotientsπ_eq_zero_iff, mem_iff_coefficients_eq_zero hF C hk h0]
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
    rw [limQuotientsCoefficients_apply hF C (succ_le_ker_of_forall_eq_zero_iff hF C hk) hi hy]

include h0 hs in
/-- The completion is the product of the coefficient modules. -/
theorem limQuotientsCoefficients_bijective :
    Function.Bijective
      (limQuotientsCoefficients hF C (succ_le_ker_of_forall_eq_zero_iff hF C hk)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply (quotients F hF).lim_ext
    intro n
    rw [map_zero, limπ_eq_zero_iff_coefficients hF C hk h0]
    simp [hx]
  intro z
  choose y hy using exists_coefficients_eq hF C (succ_le_ker_of_forall_eq_zero_iff hF C hk) hs z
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
  exact (limQuotientsCoefficients_apply hF C (succ_le_ker_of_forall_eq_zero_iff hF C hk)
    (Nat.lt_succ_self i)
    (y := y (i + 1)) (by rw [limπ_apply])).trans (hy _ _ (Nat.lt_succ_self i))

/-- The expansion in coefficients, with no choice of splitting of the filtration. -/
def limQuotientsCoefficientsEquiv (h0 : F 0 = ⊤) (hs : ∀ i, ∀ z, ∃ x ∈ F i, C i x = z)
    (hk : ∀ i, ∀ x ∈ F i, C i x = 0 ↔ x ∈ F (i + 1)) :
    (quotients F hF).lim ≃ₗ[R] ∀ i, N i :=
  LinearEquiv.ofBijective _ (limQuotientsCoefficients_bijective hF C hk h0 hs)

/-- Evaluation of the coefficient equivalence uses the finite quotient projections. -/
@[simp]
theorem limQuotientsCoefficientsEquiv_apply (x : (quotients F hF).lim) :
    limQuotientsCoefficientsEquiv hF C h0 hs hk x =
      limQuotientsCoefficients hF C (succ_le_ker_of_forall_eq_zero_iff hF C hk) x :=
  (rfl)

@[simp]
theorem limQuotientsCoefficients_limQuotientsCoefficientsEquiv_symm (z : ∀ i, N i) :
    limQuotientsCoefficients hF C (succ_le_ker_of_forall_eq_zero_iff hF C hk)
      ((limQuotientsCoefficientsEquiv hF C h0 hs hk).symm z) = z :=
  (limQuotientsCoefficientsEquiv hF C h0 hs hk).apply_symm_apply z

@[simp]
theorem limQuotientsCoefficientsEquiv_symm_limQuotientsCoefficients (x : (quotients F hF).lim) :
    (limQuotientsCoefficientsEquiv hF C h0 hs hk).symm
      (limQuotientsCoefficients hF C (succ_le_ker_of_forall_eq_zero_iff hF C hk) x) = x :=
  (limQuotientsCoefficientsEquiv hF C h0 hs hk).symm_apply_apply x

/-- The expansion extends the given coefficients on the original module. -/
@[simp]
theorem limQuotientsCoefficients_toLimQuotients (x : M) (i : ℕ) :
    limQuotientsCoefficients hF C hv (toLimQuotients F hF x) i = C i x :=
  limQuotientsCoefficients_apply hF C hv (Nat.lt_succ_self i)
    (by rw [limπ_apply, coe_toLimQuotients_apply])

/-- An identity between two coefficients induced by a continuous semilinear map persists
on the completions. The two indices may differ, as for maps shifting the grading. -/
theorem limQuotientsCoefficients_map {S P : Type*} [Ring S] [AddCommGroup P] [Module S P]
    {τ : R →+* S} {G : ℕ → Submodule S P} (hG : Antitone G)
    {Q : ℕ → Type*} [∀ j, AddCommGroup (Q j)] [∀ j, Module S (Q j)]
    (D : ∀ j, P →ₗ[S] Q j) (hd : ∀ j, G (j + 1) ≤ LinearMap.ker (D j))
    (f : M →ₛₗ[τ] P) (hf : ∀ n, ∃ m, F m ≤ (G n).comap f)
    {i j : ℕ} (g : N i →ₛₗ[τ] Q j) (hg : ∀ y, D j (f y) = g (C i y))
    (x : (quotients F hF).lim) :
    limQuotientsCoefficients hG D hd (limQuotientsMap hF hG f hf x) j =
      g (limQuotientsCoefficients hF C hv x i) := by
  obtain ⟨m, hm⟩ := hf (j + 1)
  obtain ⟨y, hy⟩ := quotientsπ_surjective F hF (max m (i + 1))
    ((quotients F hF).limπ _ x)
  have he := limπ_limQuotientsMap hF hG f hf ((hF (le_max_left m (i + 1))).trans hm) hy
  rw [limQuotientsCoefficients_apply hG D hd (Nat.lt_succ_self j) he.symm,
    limQuotientsCoefficients_apply hF C hv (lt_of_lt_of_le (Nat.lt_succ_self i)
      (le_max_right m (i + 1))) hy, hg]

end TauCeti.ModuleTower
