/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Semilinear maps preserving closed hyperplanes

The closed hyperplanes of a normed space `X` are the kernels of its nonzero continuous linear
functionals. This file proves the automatic continuity of semilinear bijections of
infinite-dimensional complex Banach spaces that carry closed hyperplanes onto closed hyperplanes:
for such an `E : X ≃ₛₗ[σ] Y`, the ring endomorphism `σ` of `ℂ` is the identity or complex
conjugation, and `E` and `E.symm` are continuous
(`LinearEquiv.ringHom_eq_id_or_conj_and_continuous_and_continuous_symm`). Infinite dimension is
essential: a discontinuous automorphism `τ` of `ℂ` applied to the coordinates of `ℂⁿ` maps
hyperplanes onto hyperplanes.

The hypothesis is used through an equivalent form: for a continuous functional `f` on `X`, some
continuous functional `g` on `Y` has `g (E x) = 0 ↔ f x = 0` for all `x` exactly when some
continuous functional `g'` has `g' (E x) = σ (f x)` for all `x`
(`LinearMap.exists_strongDual_apply_eq_iff_exists_apply_eq_zero_iff`). Under this transport of
functionals,

* `σ` is continuous as soon as `X` is complete and infinite-dimensional
  (`LinearMap.continuous_ringHom_of_forall_exists_strongDual_apply_eq`). The proof uses a
  triangular system of functionals and vectors (`TauCeti.exists_strongDual_apply_eq_ite_of_le`),
  along which a discontinuous `σ` would produce a vector `x` with `‖σ (fₙ x)‖ > n * (‖gₙ‖ + 1)`
  for all `n`, contradicting `‖gₙ (E x)‖ ≤ ‖gₙ‖ * ‖E x‖`;
* for complex Banach spaces and continuous `σ`, a surjective `E` is continuous and open
  (`LinearMap.continuous_of_forall_exists_strongDual_apply_eq`,
  `LinearMap.isOpenMap_of_forall_exists_strongDual_apply_eq`): `E` is real-linear, so the closed
  graph and open mapping theorems apply.

These continuity statements turn a semilinear bijection `B → B*` that induces an
orthocomplementation of the closed subspaces of a Banach space `B` into a bounded sesquilinear
form, as in the Kakutani–Mackey characterization of Hilbert spaces.

## References

* S. Kakutani, G. W. Mackey, *Ring and lattice characterizations of complex Hilbert space*,
  Bull. Amer. Math. Soc. 52 (1946), 727–733.
* M. Pankov, *Wigner-type theorems for Hilbert Grassmannians*, London Mathematical Society
  Lecture Note Series 460, Cambridge University Press, 2020 (the Kakutani–Mackey theorem,
  Theorem 3.16).
-/

public section

open Filter Topology Bornology Metric

namespace TauCeti

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- An infinite-dimensional normed space carries a **triangular system**: continuous functionals
`f n` and vectors `v m` with `f n (v n) = 1` and `f n (v m) = 0` for `n < m`. -/
theorem exists_strongDual_apply_eq_ite_of_le (hX : ¬FiniteDimensional 𝕜 X) :
    ∃ (f : ℕ → StrongDual 𝕜 X) (v : ℕ → X),
      ∀ ⦃n m : ℕ⦄, n ≤ m → f n (v m) = if n = m then 1 else 0 := by
  -- The dual is infinite-dimensional, so it contains a linearly independent sequence.
  have hD : ¬FiniteDimensional 𝕜 (StrongDual 𝕜 X) :=
    fun h ↦ hX (NormedSpace.finiteDimensional_strongDual_iff.1 h)
  let b := Module.Basis.ofVectorSpace 𝕜 (StrongDual 𝕜 X)
  have : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 (StrongDual 𝕜 X)) :=
    not_finite_iff_infinite.1 fun _ ↦ hD (.of_basis b)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → StrongDual 𝕜 X, LinearIndependent 𝕜 f :=
    ⟨_, b.linearIndependent.comp _ (Infinite.natEmbedding _).injective⟩
  have hf' : LinearIndependent 𝕜 fun n ↦ (f n : Module.Dual 𝕜 X) :=
    hf.map' (ContinuousLinearMap.coeLM 𝕜)
      (LinearMap.ker_eq_bot.2 ContinuousLinearMap.coe_injective)
  -- The first `m + 1` functionals take independent values, so `v m` can be chosen for each `m`.
  have key (m : ℕ) : ∃ v : X, ∀ i : Fin (m + 1), f i v = if (i : ℕ) = m then 1 else 0 := by
    obtain ⟨v, hv⟩ := (hf'.comp (Fin.val : Fin (m + 1) → ℕ) Fin.val_injective).pi_surjective
      fun i ↦ if (i : ℕ) = m then 1 else 0
    exact ⟨v, fun i ↦ by simpa using congrFun hv i⟩
  choose v hv using key
  exact ⟨f, v, fun n m hnm ↦ hv m ⟨n, Nat.lt_succ_of_le hnm⟩⟩

end TauCeti

namespace LinearMap

section Transport

variable {𝕜 𝕜₂ X Y : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]
  {σ : 𝕜 →+* 𝕜₂}

/-- For a semilinear map `E` and a continuous functional `f`, some continuous functional `g`
pulls back along `E` to a functional with the kernel of `f` (`g (E x) = 0 ↔ f x = 0`) exactly
when some continuous functional transports `f` along `E`: `g (E x) = σ (f x)` for all `x`. -/
theorem exists_strongDual_apply_eq_iff_exists_apply_eq_zero_iff (E : X →ₛₗ[σ] Y)
    (f : StrongDual 𝕜 X) :
    (∃ g : StrongDual 𝕜₂ Y, ∀ x, g (E x) = σ (f x)) ↔
      ∃ g : StrongDual 𝕜₂ Y, ∀ x, g (E x) = 0 ↔ f x = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, fun x ↦ by rw [hg, map_eq_zero]⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  by_cases hf : f = 0
  · exact ⟨0, fun x ↦ by simp [hf]⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
    by_contra! h
    exact hf (ContinuousLinearMap.ext h)
  have hc : g (E x₀) ≠ 0 := fun h ↦ hx₀ ((hg x₀).1 h)
  refine ⟨(σ (f x₀) / g (E x₀)) • g, fun x ↦ ?_⟩
  -- `f x₀ • x - f x • x₀` lies in `ker f`, so `E` maps it into `ker g`.
  have h := (hg (f x₀ • x - f x • x₀)).2 (by simp [mul_comm])
  simp only [map_sub, map_smulₛₗ, smul_eq_mul, RingHom.id_apply] at h
  simp only [smul_apply, smul_eq_mul]
  field_simp
  linear_combination h

end Transport

section ContinuousRingHom

variable {𝕜 𝕜₂ X Y : Type*} [RCLike 𝕜] [RCLike 𝕜₂]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]
  {σ : 𝕜 →+* 𝕜₂}

/-- A discontinuous ring homomorphism between `RCLike` fields takes arbitrarily large values on
every ball around `0`. -/
private theorem exists_norm_lt_lt_norm_of_not_continuous (hσ : ¬Continuous σ) {δ : ℝ}
    (hδ : 0 < δ) (M : ℝ) : ∃ z : 𝕜, ‖z‖ < δ ∧ M < ‖σ z‖ := by
  by_contra! h
  refine hσ (σ.toAddMonoidHom.continuous_of_isBounded_nhds_zero (ball_mem_nhds 0 hδ)
    (isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩))
  rintro _ ⟨z, hz, rfl⟩
  exact h z (mem_ball_zero_iff.1 hz)

/-- Along a triangular system `f n (v m) = if n = m then 1 else 0` (`n ≤ m`) in a Banach space,
a discontinuous `σ` lets one choose a convergent series `x = ∑ μₙ vₙ` whose coordinates have
`σ (f n x)` beyond any prescribed bounds `M n`. -/
private theorem exists_forall_lt_norm_map_apply [CompleteSpace X] (hσ : ¬Continuous σ)
    {f : ℕ → StrongDual 𝕜 X} {v : ℕ → X}
    (hfv : ∀ ⦃n m : ℕ⦄, n ≤ m → f n (v m) = if n = m then 1 else 0) (M : ℕ → ℝ) :
    ∃ x : X, ∀ n, M n < ‖σ (f n x)‖ := by
  have hv : ∀ n, 0 < ‖v n‖ := fun n ↦ norm_pos_iff.2 fun h ↦ by
    simpa [h] using hfv (le_refl n)
  -- Given the partial sum `s`, the next coefficient `μ` is small but `σ (f n s + μ)` is large.
  have step (n : ℕ) (s : X) :
      ∃ μ : 𝕜, ‖μ‖ * ‖v n‖ ≤ (1 / 2) ^ n ∧ M n < ‖σ (f n s + μ)‖ := by
    obtain ⟨z, hz, hσz⟩ := exists_norm_lt_lt_norm_of_not_continuous hσ
      (div_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) (hv n)) (M n + ‖σ (f n s)‖)
    refine ⟨z, ((lt_div_iff₀ (hv n)).1 hz).le, ?_⟩
    rw [map_add]
    have := norm_sub_norm_le (σ z) (-σ (f n s))
    rw [norm_neg, sub_neg_eq_add, add_comm] at this
    linarith
  choose μ hμ using step
  let s : ℕ → X := fun n ↦ Nat.rec 0 (fun k sk ↦ sk + μ k sk • v k) n
  have hs (n : ℕ) : s (n + 1) = s n + μ n (s n) • v n := rfl
  -- The partial sums converge, since the increments are bounded by `(1 / 2) ^ n`.
  have hcauchy : CauchySeq s := cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun n ↦ by
    rw [dist_eq_norm, hs, sub_add_cancel_left, norm_neg, norm_smul, one_mul]
    exact (hμ n (s n)).1
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, fun n ↦ ?_⟩
  -- Later terms lie in `ker (f n)`, so `f n x = f n (s (n + 1)) = f n (s n) + μ n (s n)`.
  have hconst : ∀ m, n + 1 ≤ m → f n (s m) = f n (s (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      simp [hs, hfv (show n ≤ m by omega), show n ≠ m by omega, ih]
  have hfx : f n x = f n (s (n + 1)) :=
    tendsto_nhds_unique ((f n).continuous.tendsto x |>.comp hx) <|
      tendsto_const_nhds.congr' <| (eventually_ge_atTop (n + 1)).mono fun m hm ↦
        (hconst m hm).symm
  rw [hfx, hs, map_add, map_smul, hfv le_rfl]
  simpa using (hμ n (s n)).2

/-- **Automatic continuity of the scalar map.** Let `E : X →ₛₗ[σ] Y` be semilinear from an
infinite-dimensional Banach space, and suppose every continuous functional `f` on `X` is
transported to a continuous functional `g` on `Y` with `g (E x) = σ (f x)`. Then `σ` is
continuous. -/
theorem continuous_ringHom_of_forall_exists_strongDual_apply_eq [CompleteSpace X]
    (E : X →ₛₗ[σ] Y) (hX : ¬FiniteDimensional 𝕜 X)
    (hE : ∀ f : StrongDual 𝕜 X, ∃ g : StrongDual 𝕜₂ Y, ∀ x, g (E x) = σ (f x)) :
    Continuous σ := by
  by_contra hσ
  obtain ⟨f, v, hfv⟩ := TauCeti.exists_strongDual_apply_eq_ite_of_le 𝕜 X hX
  choose g hg using fun n ↦ hE (f n)
  obtain ⟨x, hx⟩ := exists_forall_lt_norm_map_apply hσ hfv fun n ↦ n * (‖g n‖ + 1)
  -- `‖σ (f n x)‖ = ‖g n (E x)‖ ≤ ‖g n‖ * ‖E x‖`, which is too small for `n ≥ ‖E x‖`.
  set n := ⌈‖E x‖⌉₊
  have h₁ := hx n
  rw [← hg] at h₁
  have h₂ := (g n).le_opNorm (E x)
  have h₃ := Nat.le_ceil ‖E x‖
  nlinarith [norm_nonneg (g n), norm_nonneg (E x)]

end ContinuousRingHom

section Complex

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {σ : ℂ →+* ℂ}

/-- A semilinear map over a continuous ring endomorphism of `ℂ` is real-linear. -/
private def toRealLinearMap (E : X →ₛₗ[σ] Y) (hσ : Continuous σ) : X →ₗ[ℝ] Y where
  toFun := E
  map_add' := E.map_add
  map_smul' r x := by
    rw [← Complex.coe_smul, map_smulₛₗ, RingHom.id_apply, ← Complex.coe_smul]
    congr 1
    exact congr($(Complex.ringHom_eq_ofReal_of_continuous
      (f := σ.comp Complex.ofRealHom) (hσ.comp Complex.continuous_ofReal)) r)

variable [CompleteSpace X] [CompleteSpace Y]

/-- **Automatic continuity.** Let `E : X →ₛₗ[σ] Y` be a surjective semilinear map of complex
Banach spaces over a continuous `σ`, such that every continuous functional `f` on `X` is
transported to a continuous functional `g` on `Y` with `g (E x) = σ (f x)`. Then `E` is
continuous. -/
theorem continuous_of_forall_exists_strongDual_apply_eq (E : X →ₛₗ[σ] Y) (hσ : Continuous σ)
    (hsurj : Function.Surjective E)
    (hE : ∀ f : StrongDual ℂ X, ∃ g : StrongDual ℂ Y, ∀ x, g (E x) = σ (f x)) :
    Continuous E := by
  refine (toRealLinearMap E hσ).continuous_of_seq_closed_graph fun u x y hux huy ↦ ?_
  -- Every transported functional takes the same value at `y` and at `E x`.
  obtain ⟨z, hz⟩ := hsurj (y - E x)
  suffices z = 0 by rwa [this, map_zero, eq_comm, sub_eq_zero] at hz
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun f ↦ ?_
  obtain ⟨g, hg⟩ := hE f
  have hlim : Tendsto (fun n ↦ g (E (u n))) atTop (𝓝 (g y)) := (g.continuous.tendsto y).comp huy
  simp_rw [hg] at hlim
  have hgy : g y = g (E x) := by
    rw [hg]
    exact tendsto_nhds_unique hlim
      ((hσ.tendsto _).comp ((f.continuous.tendsto x).comp hux))
  rw [← map_eq_zero σ, ← hg, hz, map_sub, hgy, sub_self]

/-- **Automatic openness.** Under the hypotheses of
`LinearMap.continuous_of_forall_exists_strongDual_apply_eq`, `E` is an open map. -/
theorem isOpenMap_of_forall_exists_strongDual_apply_eq (E : X →ₛₗ[σ] Y) (hσ : Continuous σ)
    (hsurj : Function.Surjective E)
    (hE : ∀ f : StrongDual ℂ X, ∃ g : StrongDual ℂ Y, ∀ x, g (E x) = σ (f x)) :
    IsOpenMap E :=
  ContinuousLinearMap.isOpenMap
    ⟨toRealLinearMap E hσ, continuous_of_forall_exists_strongDual_apply_eq E hσ hsurj hE⟩ hsurj

end Complex

end LinearMap

namespace LinearEquiv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {σ σ' : ℂ →+* ℂ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- **Closed hyperplanes force continuity.** Let `E : X ≃ₛₗ[σ] Y` be a semilinear bijection
of complex Banach spaces with `X` infinite-dimensional, carrying every closed hyperplane
`ker f` of `X` (for `f ≠ 0` a continuous functional) onto a closed hyperplane `ker g` of `Y`.
Then `σ` is the identity or complex conjugation, and `E` and its inverse are continuous. -/
theorem ringHom_eq_id_or_conj_and_continuous_and_continuous_symm (E : X ≃ₛₗ[σ] Y)
    (hX : ¬FiniteDimensional ℂ X)
    (hE : ∀ f : StrongDual ℂ X, f ≠ 0 →
      ∃ g : StrongDual ℂ Y, E '' f.ker = g.ker) :
    (σ = RingHom.id ℂ ∨ σ = starRingEnd ℂ) ∧ Continuous E ∧ Continuous E.symm := by
  -- Rewrite the hypothesis as a transport of continuous functionals along `E`.
  have hE' (f : StrongDual ℂ X) :
      ∃ g : StrongDual ℂ Y, ∀ x, g ((E : X →ₛₗ[σ] Y) x) = σ (f x) := by
    refine (LinearMap.exists_strongDual_apply_eq_iff_exists_apply_eq_zero_iff _ f).2 ?_
    by_cases hf : f = 0
    · exact ⟨0, fun x ↦ by simp [hf]⟩
    obtain ⟨g, hg⟩ := hE f hf
    refine ⟨g, fun x ↦ ?_⟩
    rw [LinearEquiv.coe_toLinearMap]
    simpa [E.injective.mem_set_image] using (Set.ext_iff.1 hg (E x)).symm
  have hσ := LinearMap.continuous_ringHom_of_forall_exists_strongDual_apply_eq _ hX hE'
  refine ⟨Complex.ringHom_eq_id_or_conj_of_continuous hσ,
    LinearMap.continuous_of_forall_exists_strongDual_apply_eq _ hσ E.surjective hE',
    continuous_def.2 fun U hU ↦ ?_⟩
  rw [← E.image_eq_preimage_symm]
  exact LinearMap.isOpenMap_of_forall_exists_strongDual_apply_eq _ hσ E.surjective hE' U hU

end LinearEquiv
