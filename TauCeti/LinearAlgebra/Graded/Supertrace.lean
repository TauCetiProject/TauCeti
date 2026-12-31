/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache 2.0 license; see the LICENSE file.
Authors: Fedor K. Popov
-/
module

public import TauCeti.Algebra.Module.GradedModule.Finite.Rank
public import TauCeti.Algebra.Module.GradedModule.SignOperator
public import TauCeti.LinearAlgebra.Trace.Submodule

/-!
# Supertraces of internally graded modules

The supertrace is the ordinary trace after multiplying by the sign operator of an internal
grading. Its cyclicity has the Koszul sign dictated by the degree of the right factor. Notably,
the left factor need not be homogeneous, and no characteristic assumption is needed for
cyclicity. Only the deduction that an odd supertrace vanishes requires multiplication by `2` to
be injective.

This generalizes the basis-independent supertrace in Fedor K. Popov's Lean VOA development from
complex `ZMod 2`-graded spaces to finite free modules and arbitrary bilinear sign pairings. We
thank Fedor K. Popov and Leonardo Rastelli for the original port and its mathematics.
-/

public section

noncomputable section

namespace TauCeti.InternalGrading

variable {R M X Y : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]

/-- The supertrace associated to a sign pairing, as an `R`-linear functional on endomorphisms. -/
def supertrace (G : InternalGrading R M X) (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) :
    Module.End R M →ₗ[R] R :=
  LinearMap.trace R M ∘ₗ LinearMap.mulLeft R (G.signOperator B (.ofAdd y))

/-- Unfolding the bundled supertrace gives the trace after the sign operator. -/
@[simp]
theorem supertrace_apply (G : InternalGrading R M X) (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y)
    (T : Module.End R M) :
    G.supertrace B y T = LinearMap.trace R M (G.signOperator B (.ofAdd y) * T) :=
  by simp [supertrace]

/-- **Koszul cyclicity.** A homogeneous right factor can be moved around the supertrace with its
sign. There is no homogeneity hypothesis on the left factor and no characteristic hypothesis. -/
theorem supertrace_mul_swap_right_degree (G : InternalGrading R M X)
    (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) (T : Module.End R M) {v : X}
    {S : Module.End R M} (hS : LinearMap.IsHomogeneous S G.piece G.piece v) :
    G.supertrace B y (T * S) =
      ((B v y).negOnePow : ℤ) • G.supertrace B y (S * T) := by
  let E := G.signOperator B (.ofAdd y)
  let ε : ℤ := (B v y).negOnePow
  have hmove : E * S = ε • (S * E) := hS.signOperator_mul B y
  have hε : ε * ε = 1 := by simp [ε]
  have hmove' : S * E = ε • (E * S) := by
    have h := congrArg (fun U : Module.End R M ↦ ε • U) hmove
    simpa only [smul_smul, hε, one_smul] using h.symm
  calc
    G.supertrace B y (T * S) = LinearMap.trace R M (E * T * S) := by
      rw [supertrace_apply, mul_assoc]
    _ = LinearMap.trace R M (S * E * T) := LinearMap.trace_mul_cycle (R := R) E T S
    _ = LinearMap.trace R M ((ε • (E * S)) * T) := by rw [hmove']
    _ = ε • LinearMap.trace R M (E * (S * T)) := by
      rw [smul_mul_assoc, map_zsmul, mul_assoc]
    _ = ε • G.supertrace B y (S * T) := by rw [supertrace_apply]

/-- The symmetric cyclicity formula uses the degree of the left factor. -/
theorem supertrace_mul_eq_negOnePow_left_smul (G : InternalGrading R M X)
    (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) {u : X} {T S : Module.End R M}
    (hT : LinearMap.IsHomogeneous T G.piece G.piece u) :
    G.supertrace B y (T * S) =
      ((B u y).negOnePow : ℤ) • G.supertrace B y (S * T) := by
  have h := G.supertrace_mul_swap_right_degree B y S hT
  let ε : ℤ := (B u y).negOnePow
  have hε : ε * ε = 1 := by simp [ε]
  change G.supertrace B y (T * S) = ε • G.supertrace B y (S * T)
  calc
    G.supertrace B y (T * S) = (ε * ε) • G.supertrace B y (T * S) := by rw [hε, one_smul]
    _ = ε • (ε • G.supertrace B y (T * S)) := by rw [smul_smul]
    _ = ε • G.supertrace B y (S * T) := by rw [← h]

/-- For two homogeneous factors, Koszul cyclicity can be written using either degree. -/
theorem supertrace_mul_of_isHomogeneous (G : InternalGrading R M X)
    (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) {u v : X} {T S : Module.End R M}
    (hT : LinearMap.IsHomogeneous T G.piece G.piece u)
    (hS : LinearMap.IsHomogeneous S G.piece G.piece v) :
    (G.supertrace B y (T * S) =
        ((B v y).negOnePow : ℤ) • G.supertrace B y (S * T)) ∧
      (G.supertrace B y (T * S) =
        ((B u y).negOnePow : ℤ) • G.supertrace B y (S * T)) :=
  ⟨G.supertrace_mul_swap_right_degree B y T hS,
    G.supertrace_mul_eq_negOnePow_left_smul B y hT⟩

/-- An odd homogeneous endomorphism has supertrace killed by `2`. -/
theorem two_mul_supertrace_eq_zero (G : InternalGrading R M X)
    (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) {v : X} {T : Module.End R M}
    (hT : LinearMap.IsHomogeneous T G.piece G.piece v)
    (hv : (B v y).negOnePow = -1) :
    (2 : R) * G.supertrace B y T = 0 := by
  have h := G.supertrace_mul_swap_right_degree B y (1 : Module.End R M) hT
  have hneg : G.supertrace B y T = -G.supertrace B y T := by
    simpa [hv] using h
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp hneg

/-- If multiplication by `2` is injective, every odd homogeneous endomorphism has zero
supertrace. -/
theorem supertrace_eq_zero_of_isHomogeneous (G : InternalGrading R M X)
    (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) (h2 : IsLeftRegular (2 : R)) {v : X}
    {T : Module.End R M} (hT : LinearMap.IsHomogeneous T G.piece G.piece v)
    (hv : (B v y).negOnePow = -1) : G.supertrace B y T = 0 := by
  apply h2
  simpa using G.two_mul_supertrace_eq_zero B y hT hv

/-- Over a field of characteristic different from `2`, every odd homogeneous endomorphism has
zero supertrace. -/
theorem supertrace_eq_zero_of_isHomogeneous_of_two_ne_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] (G : InternalGrading K V X) (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y)
    (h2 : (2 : K) ≠ 0) {v : X} {T : Module.End K V}
    (hT : LinearMap.IsHomogeneous T G.piece G.piece v)
    (hv : (B v y).negOnePow = -1) : G.supertrace B y T = 0 :=
  G.supertrace_eq_zero_of_isHomogeneous B y (IsRegular.of_ne_zero h2).left hT hv

/-- If the total degree is odd and `2` is regular, both cyclic products have zero supertrace. -/
theorem supertrace_mul_eq_zero_of_add_degree_odd (G : InternalGrading R M X)
    (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) (h2 : IsLeftRegular (2 : R))
    {u v : X} {T S : Module.End R M} (hT : LinearMap.IsHomogeneous T G.piece G.piece u)
    (hS : LinearMap.IsHomogeneous S G.piece G.piece v)
    (huv : (B (u + v) y).negOnePow = -1) :
    G.supertrace B y (T * S) = 0 ∧ G.supertrace B y (S * T) = 0 := by
  have hvu : (B (v + u) y).negOnePow = -1 := by simpa [add_comm] using huv
  exact ⟨G.supertrace_eq_zero_of_isHomogeneous B y h2 (hT.comp hS) hvu,
    G.supertrace_eq_zero_of_isHomogeneous B y h2 (hS.comp hT) huv⟩

/-- At the zero sign parameter, the supertrace is the ordinary trace. -/
theorem supertrace_zero (G : InternalGrading R M X) (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    (T : Module.End R M) : G.supertrace B 0 T = LinearMap.trace R M T := by
  simp [supertrace]

/-- If the pairing with `y` is supported only in zero homogeneous pieces, the supertrace is the
ordinary trace. -/
theorem supertrace_eq_trace_of_piece_eq_bot (G : InternalGrading R M X)
    (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y)
    (h : ∀ μ, B μ y ≠ 0 → G.piece μ = ⊥) (T : Module.End R M) :
    G.supertrace B y T = LinearMap.trace R M T := by
  have hE : G.signOperator B (.ofAdd y) = 1 := by
    apply G.linearMap_ext
    intro μ m hm
    rw [signOperator_apply_of_mem G B hm]
    by_cases hμ : B μ y = 0
    · simp [hμ]
    · have : m = 0 := by simpa [h μ hμ] using hm
      simp [this]
  rw [supertrace_apply, hE, one_mul]

/-- The supertrace of the identity is the ordinary trace of the sign operator. -/
theorem supertrace_one (G : InternalGrading R M X) (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) :
    G.supertrace B y 1 = LinearMap.trace R M (G.signOperator B (.ofAdd y)) := by
  rw [supertrace_apply, mul_one]

/-- The supertrace of the identity is the signed sum of the ranks of the homogeneous pieces. -/
theorem supertrace_one_eq_sum_finrank_mul_negOnePow (G : InternalGrading R M X)
    [Module.Finite R M]
    [∀ μ, Module.Free R (G.piece μ)]
    (B : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (y : Y) (s : Finset X)
    (hs : ∀ μ, G.piece μ ≠ ⊥ → μ ∈ s) :
    G.supertrace B y 1 =
      ∑ μ ∈ s, (Module.finrank R (G.piece μ) : R) * (((B μ y).negOnePow : ℤ) : R) := by
  let _ (μ : X) : Module.Finite R (G.piece μ) := G.moduleFinite_piece μ
  rw [G.supertrace_one B y]
  apply LinearMap.trace_eq_sum_finrank_mul_of_isInternal G.isInternal G.finite_piece_ne_bot
  · intro μ m hm
    rw [signOperator_apply_of_mem G B hm, Int.cast_smul_eq_zsmul]
  · intro μ hμ _
    exact hs μ hμ


section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For a finite-dimensional integer grading, the supertrace of the identity is the alternating
sum of the dimensions of the pieces. -/
theorem supertrace_one_int_eq_sum (G : InternalGrading K V ℤ) (s : Finset ℤ)
    (hs : ∀ μ, G.piece μ ≠ ⊥ → μ ∈ s) :
    G.supertrace (LinearMap.mul ℤ ℤ) 1 1 =
      ∑ μ ∈ s, (Module.finrank K (G.piece μ) : K) * ((μ.negOnePow : ℤ) : K) := by
  let _ (μ : ℤ) : Module.Finite K (G.piece μ) := G.moduleFinite_piece μ
  simpa using G.supertrace_one_eq_sum_finrank_mul_negOnePow (LinearMap.mul ℤ ℤ) 1 s hs

end Field

end TauCeti.InternalGrading
