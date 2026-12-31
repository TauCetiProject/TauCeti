/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Normed.Module.Dual.TriangularSystem
import TauCeti.Analysis.RCLike.SemilinearMap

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
(`LinearMap.exists_strongDual_apply_eq_iff_exists_apply_eq_zero_iff`,
`LinearMap.exists_strongDual_apply_eq_of_image_ker`). Under this transport of
functionals,

* `σ` is continuous as soon as `X` is complete and infinite-dimensional
  (`LinearMap.continuous_ringHom_of_forall_exists_strongDual_apply_eq`). The proof uses a
  triangular system of functionals and vectors (`TauCeti.exists_strongDual_apply_eq_ite_of_le`),
  along which a discontinuous `σ` would produce a vector `x` with `‖σ (fₙ x)‖ > n * (‖gₙ‖ + 1)`
  for all `n` (`AddMonoidHom.exists_forall_lt_norm_apply_of_not_continuous`), contradicting
  `‖gₙ (E x)‖ ≤ ‖gₙ‖ * ‖E x‖`;
* for Banach spaces over `RCLike` fields and continuous `σ`, a surjective `E` is continuous and
  open (`LinearMap.continuous_of_forall_exists_strongDual_apply_eq`,
  `LinearMap.isOpenMap_of_forall_exists_strongDual_apply_eq`,
  `LinearEquiv.continuous_and_continuous_symm_of_image_ker`): `E` is real-linear
  (`LinearMap.toRealLinearMap`), so the closed graph and open mapping theorems apply.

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

open Filter Topology

namespace LinearMap

section Transport

variable {𝕜 𝕜₂ X Y : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [Field 𝕜₂] [TopologicalSpace 𝕜₂]
  [IsTopologicalRing 𝕜₂] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X] [AddCommGroup Y]
  [TopologicalSpace Y] [Module 𝕜₂ Y] {σ : 𝕜 →+* 𝕜₂}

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
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hf
  have hc : g (E x₀) ≠ 0 := fun h ↦ hx₀ ((hg x₀).1 h)
  refine ⟨(σ (f x₀) / g (E x₀)) • g, fun x ↦ ?_⟩
  -- `f x₀ • x - f x • x₀` lies in `ker f`, so `E` maps it into `ker g`.
  have h := (hg (f x₀ • x - f x • x₀)).2 (by simp [mul_comm])
  simp only [map_sub, map_smulₛₗ, smul_eq_mul, RingHom.id_apply] at h
  simp only [smul_apply, smul_eq_mul]
  field_simp
  linear_combination h

/-- If a semilinear map `E` with `E.ker ≤ f.ker` sends the kernel of a nonzero continuous
functional `f` onto the kernel of some continuous functional `g`, then `f` is transported along
`E`: there exists `g` with `g (E x) = σ (f x)` for all `x`. -/
theorem exists_strongDual_apply_eq_of_image_ker (E : X →ₛₗ[σ] Y) (f : StrongDual 𝕜 X)
    (hker : E.ker ≤ f.ker)
    (hE : f ≠ 0 → ∃ g : StrongDual 𝕜₂ Y, E '' f.ker = g.ker) :
    ∃ g : StrongDual 𝕜₂ Y, ∀ x, g (E x) = σ (f x) := by
  refine (E.exists_strongDual_apply_eq_iff_exists_apply_eq_zero_iff f).2 ?_
  by_cases hf : f = 0
  · exact ⟨0, fun x ↦ by simp [hf]⟩
  obtain ⟨g, hg⟩ := hE hf
  refine ⟨g, fun x ↦ ?_⟩
  have hxmem : E x ∈ E '' (f.ker : Set X) ↔ x ∈ (f.ker : Set X) := by
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hsub : x - z ∈ E.ker := by rw [LinearMap.mem_ker, map_sub, hzx, sub_self]
    simpa [sub_add_cancel] using Submodule.add_mem f.ker (hker hsub) hz
  simpa [LinearMap.mem_ker, hxmem] using (Set.ext_iff.1 hg (E x)).symm

end Transport

section ContinuousRingHom

variable {𝕜 𝕜₂ X Y : Type*} [RCLike 𝕜] [RCLike 𝕜₂]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]
  {σ : 𝕜 →+* 𝕜₂}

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
  obtain ⟨x, hx⟩ := (σ : 𝕜 →+ 𝕜₂).exists_forall_lt_norm_apply_of_not_continuous (by simpa using hσ)
    hfv fun n ↦ n * (‖g n‖ + 1)
  -- `‖σ (f n x)‖ = ‖g n (E x)‖ ≤ ‖g n‖ * ‖E x‖`, which is too small for `n ≥ ‖E x‖`.
  set n := ⌈‖E x‖⌉₊
  have h₁ := hx n
  rw [AddMonoidHom.coe_ofClass, ← hg] at h₁
  have h₂ := (g n).le_opNorm (E x)
  have h₃ := Nat.le_ceil ‖E x‖
  nlinarith [norm_nonneg (g n), norm_nonneg (E x)]

end ContinuousRingHom

section Continuous

variable {𝕜 𝕜₂ X Y : Type*} [RCLike 𝕜] [RCLike 𝕜₂]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y]
  {σ : 𝕜 →+* 𝕜₂} [CompleteSpace X] [CompleteSpace Y]

/-- **Automatic continuity.** Let `E : X →ₛₗ[σ] Y` be a surjective semilinear map of Banach
spaces over `RCLike` fields, with `σ` continuous, such that every continuous functional `f` on
`X` is transported to a continuous functional `g` on `Y` with `g (E x) = σ (f x)`. Then `E` is
continuous. -/
theorem continuous_of_forall_exists_strongDual_apply_eq (E : X →ₛₗ[σ] Y) (hσ : Continuous σ)
    (hsurj : Function.Surjective E)
    (hE : ∀ f : StrongDual 𝕜 X, ∃ g : StrongDual 𝕜₂ Y, ∀ x, g (E x) = σ (f x)) :
    Continuous E := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ Y := .restrictScalars ℝ 𝕜₂ Y
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜₂ Y := .restrictScalars ℝ 𝕜₂ Y
  rw [← E.coe_toRealLinearMap hσ]
  refine (E.toRealLinearMap hσ).continuous_of_seq_closed_graph fun u x y hux huy ↦ ?_
  rw [coe_toRealLinearMap] at huy ⊢
  -- Every transported functional takes the same value at `y` and at `E x`.
  obtain ⟨z, hz⟩ := hsurj (y - E x)
  suffices z = 0 by rwa [this, map_zero, eq_comm, sub_eq_zero] at hz
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun f ↦ ?_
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
    (hE : ∀ f : StrongDual 𝕜 X, ∃ g : StrongDual 𝕜₂ Y, ∀ x, g (E x) = σ (f x)) :
    IsOpenMap E := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  let : NormedSpace ℝ Y := .restrictScalars ℝ 𝕜₂ Y
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜₂ Y := .restrictScalars ℝ 𝕜₂ Y
  have hcont := continuous_of_forall_exists_strongDual_apply_eq E hσ hsurj hE
  rw [← E.coe_toRealLinearMap hσ] at hcont hsurj ⊢
  exact ContinuousLinearMap.isOpenMap ⟨E.toRealLinearMap hσ, hcont⟩ hsurj

end Continuous

end LinearMap

namespace LinearEquiv

section Continuous

variable {𝕜 𝕜₂ X Y : Type*} [RCLike 𝕜] [RCLike 𝕜₂]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜₂ Y] [CompleteSpace Y]
  {σ : 𝕜 →+* 𝕜₂} {σ' : 𝕜₂ →+* 𝕜} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- A semilinear bijection of Banach spaces over `RCLike` fields with continuous scalar map `σ`
that carries every closed hyperplane `ker f` onto a closed hyperplane `ker g` is continuous with
continuous inverse. -/
theorem continuous_and_continuous_symm_of_image_ker (E : X ≃ₛₗ[σ] Y) (hσ : Continuous σ)
    (hE : ∀ f : StrongDual 𝕜 X, f ≠ 0 → ∃ g : StrongDual 𝕜₂ Y, E '' f.ker = g.ker) :
    Continuous E ∧ Continuous E.symm := by
  have hE' f := (E : X →ₛₗ[σ] Y).exists_strongDual_apply_eq_of_image_ker f
    (by simp [LinearMap.ker_eq_bot.mpr E.injective]) (hE f)
  exact ⟨LinearMap.continuous_of_forall_exists_strongDual_apply_eq _ hσ E.surjective hE',
    E.toEquiv.continuous_symm_iff.mpr
      (LinearMap.isOpenMap_of_forall_exists_strongDual_apply_eq _ hσ E.surjective hE')⟩

end Continuous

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
  have hE' f := (E : X →ₛₗ[σ] Y).exists_strongDual_apply_eq_of_image_ker f
    (by simp [LinearMap.ker_eq_bot.mpr E.injective]) (hE f)
  have hσ := LinearMap.continuous_ringHom_of_forall_exists_strongDual_apply_eq _ hX hE'
  exact ⟨Complex.ringHom_eq_id_or_conj_of_continuous hσ,
    E.continuous_and_continuous_symm_of_image_ker hσ hE⟩

end LinearEquiv
