/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Auerbach's lemma for a compact family of linear forms

Let `U` be a finite-dimensional vector space over a field `K`, `𝒜` a compact topological space,
`(ℓ_a)_{a ∈ 𝒜}` a family of linear forms on `U` whose only common zero is `0`, and `φ : K →+* L`
a ring homomorphism into a normed field `L` such that `a ↦ φ (ℓ a v)` is continuous for every
`v : U`. Then there exist `a : Fin (finrank K U) → 𝒜` and a basis
`z : Module.Basis (Fin (finrank K U)) K U` such that `ℓ (a i) (z j) = δ_{ij}` and
`‖φ (ℓ x (z k))‖ ≤ 1` for all `x : 𝒜` and all `k`.

For `K = L = ℝ` or `ℂ` and the closed unit ball of the dual of a normed space, this recovers the
classical Auerbach basis.

## Main statements

* `RingHom.exists_auerbachBasis`: existence of an Auerbach basis for a compact separating family
  of linear forms measured through a ring homomorphism into a normed field.
* `TauCeti.exists_basis_norm_eq_one_and_norm_coord_eq_one`: Auerbach's lemma for a
  finite-dimensional normed space over `ℝ` or `ℂ`.
* `TauCeti.exists_continuousLinearEquiv_pi_norm_le_one_and_norm_symm_le`: Auerbach coordinates
  identify an `n`-dimensional normed space with `𝕜ⁿ` under the sup norm, with `‖e‖ ≤ 1` and
  `‖e⁻¹‖ ≤ n`.
* `MonoidHom.exists_norm_conj_apply_le_one`: a continuous representation of a compact monoid by
  matrices over a normed field is conjugate to one whose entries have norm at most `1`.

## References

* A. E. Taylor, *A geometric theorem and its application to biorthogonal systems*,
  Bull. Amer. Math. Soc. 53 (1947), 614--616 (the maximal-determinant proof).
* S. Banach, *Théorie des opérations linéaires*, Monografie Matematyczne 1, Warszawa, 1932
  (where the lemma is attributed to H. Auerbach, c. 1930).
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977, Prop. 1.c.3.
* L. Alpöge, Lean formalization of the Riemann hypothesis for Dirichlet `L`-functions,
  `New.exists_auerbach` in `src/Lib/General/LinearAlgebra/MatrixNormBounds.lean`,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7>.
  `RingHom.exists_auerbachBasis` generalizes that lemma.
* L. Sernau, grh-lean, <https://github.com/lsernau/grh-lean> at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0): `MonoidHom.exists_norm_conj_apply_le_one`
  isolates a step of the proof of `New.eventually_exists_isLatticeIn` in
  `grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean`.
-/

public section

namespace TauCeti

variable {K U 𝒜 : Type*} [Field K] [AddCommGroup U] [Module K U] {n : ℕ}

/-- The matrix `(ℓ (f i) (b j))_{i,j}` of the forms `ℓ ∘ f` evaluated at the vectors `b`. -/
private def evalMatrix (ℓ : 𝒜 → Module.Dual K U) (b : Fin n → U) (f : Fin n → 𝒜) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ℓ (f i) (b j)

@[simp]
private lemma evalMatrix_apply (ℓ : 𝒜 → Module.Dual K U) (b : Fin n → U) (f : Fin n → 𝒜)
    (i j : Fin n) : evalMatrix ℓ b f i j = ℓ (f i) (b j) :=
  rfl

/-- Right multiplication by `N` replaces the vectors `b` by the combinations `∑ j, N j k • b j`. -/
private lemma evalMatrix_mul (ℓ : 𝒜 → Module.Dual K U) (b : Fin n → U) (f : Fin n → 𝒜)
    (N : Matrix (Fin n) (Fin n) K) :
    evalMatrix ℓ b f * N = evalMatrix ℓ (fun k => ∑ j, N j k • b j) f := by
  ext i k
  simp [Matrix.mul_apply, map_sum, mul_comm]

/-- If `evalMatrix ℓ b a` is invertible, the vectors `∑ j, (evalMatrix ℓ b a)⁻¹ j k • b j` are
dual to the forms `ℓ ∘ a`. -/
private lemma evalMatrix_inv_eq_one (ℓ : 𝒜 → Module.Dual K U) (b : Fin n → U) (a : Fin n → 𝒜)
    (ha : (evalMatrix ℓ b a).det ≠ 0) :
    evalMatrix ℓ (fun k => ∑ j, (evalMatrix ℓ b a)⁻¹ j k • b j) a = 1 := by
  rw [← evalMatrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha)]

/-- Replacing the form in row `k` by `ℓ x` replaces row `k` of the evaluation matrix. -/
private lemma evalMatrix_update (ℓ : 𝒜 → Module.Dual K U) (b : Fin n → U) (a : Fin n → 𝒜)
    (k : Fin n) (x : 𝒜) :
    evalMatrix ℓ b (Function.update a k x) =
      (evalMatrix ℓ b a).updateRow k fun j => ℓ x (b j) := by
  ext i j
  by_cases hik : i = k
  · subst hik
    simp
  · simp [hik]

private lemma exists_evalMatrix_det_ne_zero [FiniteDimensional K U] (ℓ : 𝒜 → Module.Dual K U)
    (hsep : ∀ v : U, (∀ a : 𝒜, ℓ a v = 0) → v = 0) :
    ∃ f : Fin (Module.finrank K U) → 𝒜, (evalMatrix ℓ (Module.finBasis K U) f).det ≠ 0 := by
  have hker : ⨅ a : 𝒜, LinearMap.ker (ℓ a) = ⊥ :=
    eq_bot_iff.2 fun v hv => hsep v fun a => (Submodule.mem_iInf _).1 hv a
  obtain ⟨f, hf⟩ := Module.Dual.exists_bijective_pi_of_iInf_ker_eq_bot ℓ hker
  have hunit := LinearEquiv.isUnit_det (LinearEquiv.ofBijective (LinearMap.pi (ℓ ∘ f)) hf)
    (Module.finBasis K U) (Pi.basisFun K (Fin (Module.finrank K U)))
  have hmat : LinearMap.toMatrix (Module.finBasis K U) (Pi.basisFun K (Fin (Module.finrank K U)))
      (LinearEquiv.ofBijective (LinearMap.pi (ℓ ∘ f)) hf) =
      evalMatrix ℓ (Module.finBasis K U) f := by
    ext i j
    simp [LinearMap.toMatrix_apply]
  rw [hmat] at hunit
  exact ⟨f, hunit.ne_zero⟩

/-- If `a` maximizes `‖φ (det (evalMatrix ℓ b ·))‖`, then every `ℓ x` has image norm at most `1`
on the vectors `∑ j, (evalMatrix ℓ b a)⁻¹ j k • b j`. -/
private lemma _root_.RingHom.norm_eval_le_one_of_isMaxOn {L : Type*} [NormedField L] (φ : K →+* L)
    (ℓ : 𝒜 → Module.Dual K U) (b : Fin n → U) (a : Fin n → 𝒜)
    (ha_max : ∀ f : Fin n → 𝒜, ‖φ (evalMatrix ℓ b f).det‖ ≤ ‖φ (evalMatrix ℓ b a).det‖)
    (x : 𝒜) (k : Fin n) :
    ‖φ (ℓ x (∑ j, (evalMatrix ℓ b a)⁻¹ j k • b j))‖ ≤ 1 := by
  by_cases ha : (evalMatrix ℓ b a).det = 0
  · simp [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [ha] : ¬IsUnit (evalMatrix ℓ b a).det)]
  set z : Fin n → U := fun k => ∑ j, (evalMatrix ℓ b a)⁻¹ j k • b j
  -- `evalMatrix ℓ b (update a k x) * (evalMatrix ℓ b a)⁻¹` is the identity matrix with row `k`
  -- replaced by `ℓ x ∘ z`, so Cramer's rule computes `ℓ x (z k)` as a ratio of determinants.
  have hdet : ℓ x (z k) =
      (evalMatrix ℓ b (Function.update a k x)).det / (evalMatrix ℓ b a).det := by
    rw [← Matrix.det_updateRow_one k fun j => ℓ x (z j), ← evalMatrix_inv_eq_one ℓ b a ha,
      ← evalMatrix_update, ← evalMatrix_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', div_eq_mul_inv]
  rw [hdet, map_div₀, norm_div]
  exact div_le_one_of_le₀ (ha_max _) (norm_nonneg _)

/-- **Auerbach's lemma for a compact family of linear forms.**
Let `U` be a finite-dimensional vector space over a field `K`, `𝒜` a compact topological space,
`(ℓ_a)_{a ∈ 𝒜}` a family of linear forms on `U` whose only common zero is `0`, and `φ : K →+* L`
a ring homomorphism into a normed field `L` such that `a ↦ φ (ℓ a v)` is continuous for every
`v : U`. Then there exist `a : Fin (finrank K U) → 𝒜` and a basis
`z : Module.Basis (Fin (finrank K U)) K U` such that `ℓ (a i) (z j) = if i = j then 1 else 0`
and `‖φ (ℓ x (z k))‖ ≤ 1` for all `x : 𝒜` and all `k`. -/
theorem _root_.RingHom.exists_auerbachBasis {L : Type*} [FiniteDimensional K U] [TopologicalSpace 𝒜]
    [CompactSpace 𝒜] [NormedField L] (φ : K →+* L) (ℓ : 𝒜 → Module.Dual K U)
    (hcont : ∀ v : U, Continuous fun a : 𝒜 => φ (ℓ a v))
    (hsep : ∀ v : U, (∀ a : 𝒜, ℓ a v = 0) → v = 0) :
    ∃ (a : Fin (Module.finrank K U) → 𝒜) (z : Module.Basis (Fin (Module.finrank K U)) K U),
      (∀ i j, ℓ (a i) (z j) = if i = j then 1 else 0) ∧
      ∀ (x : 𝒜) (k : Fin (Module.finrank K U)), ‖φ (ℓ x (z k))‖ ≤ 1 := by
  set n := Module.finrank K U
  let b := Module.finBasis K U
  by_cases hn0 : n = 0
  · have : IsEmpty (Fin n) := by rw [hn0]; infer_instance
    exact ⟨isEmptyElim, b, fun i => isEmptyElim i, fun _ k => isEmptyElim k⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  obtain ⟨f₀, hf₀⟩ := exists_evalMatrix_det_ne_zero ℓ hsep
  have : Nonempty (Fin n → 𝒜) := ⟨f₀⟩
  have hM_cont : Continuous fun f : Fin n → 𝒜 => ‖φ (evalMatrix ℓ b f).det‖ := by
    simp_rw [RingHom.map_det]
    refine continuous_norm.comp (Continuous.matrix_det ?_)
    exact continuous_pi fun i => continuous_pi fun j => (hcont (b j)).comp (continuous_apply i)
  obtain ⟨a, -, ha_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hM_cont.continuousOn
  have ha_det : (evalMatrix ℓ b a).det ≠ 0 := by
    intro h0
    have hle : ‖φ (evalMatrix ℓ b f₀).det‖ ≤ ‖φ (evalMatrix ℓ b a).det‖ := ha_max (Set.mem_univ f₀)
    rw [h0, map_zero, norm_zero] at hle
    exact (norm_pos_iff.mpr ((map_ne_zero φ).mpr hf₀)).not_ge hle
  let zvec : Fin n → U := fun k => ∑ j, (evalMatrix ℓ b a)⁻¹ j k • b j
  have hdual (i k : Fin n) : ℓ (a i) (zvec k) = if i = k then 1 else 0 := by
    have h := congrFun (congrFun (evalMatrix_inv_eq_one ℓ b a ha_det) i) k
    rwa [evalMatrix_apply, Matrix.one_apply] at h
  have hz_li : LinearIndependent K zvec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [map_sum, hdual] using congrArg (ℓ (a i)) hc
  let z : Module.Basis (Fin n) K U :=
    basisOfLinearIndependentOfCardEqFinrank' zvec hz_li (Fintype.card_fin n)
  have hz_apply (k : Fin n) : z k = zvec k := by
    simp [z, coe_basisOfLinearIndependentOfCardEqFinrank']
  refine ⟨a, z, fun i j => by rw [hz_apply]; exact hdual i j, fun x k => ?_⟩
  rw [hz_apply]
  exact φ.norm_eval_le_one_of_isMaxOn ℓ b a (fun f => ha_max (Set.mem_univ f)) x k

/-- **Auerbach's lemma.** A finite-dimensional normed space over `ℝ` or `ℂ` has a basis of unit
vectors whose coordinate functionals have operator norm one. -/
theorem exists_basis_norm_eq_one_and_norm_coord_eq_one {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (hι : Fintype.card ι = Module.finrank 𝕜 E) :
    ∃ z : Module.Basis ι 𝕜 E,
      ∀ k, ‖z k‖ = 1 ∧ ‖LinearMap.toContinuousLinearMap (z.coord k)‖ = 1 := by
  classical
  -- Apply `RingHom.exists_auerbachBasis` to the closed unit ball of the dual space.
  have := FiniteDimensional.proper_rclike 𝕜 (StrongDual 𝕜 E)
  have : CompactSpace (Metric.closedBall (0 : StrongDual 𝕜 E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hball (f : Metric.closedBall (0 : StrongDual 𝕜 E) 1) : ‖(f : StrongDual 𝕜 E)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 f.property
  -- Every vector is normed by some form of the unit ball.
  have hnorm (v : E) :
      ∃ f : Metric.closedBall (0 : StrongDual 𝕜 E) 1, ‖(f : StrongDual 𝕜 E) v‖ = ‖v‖ := by
    obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' 𝕜 v
    exact ⟨⟨g, by simpa using hg⟩, by simp [hgv]⟩
  obtain ⟨a₀, z₀, hdual₀, hle₀⟩ := (RingHom.id 𝕜).exists_auerbachBasis
    (fun f : Metric.closedBall (0 : StrongDual 𝕜 E) 1 => (f : StrongDual 𝕜 E).toLinearMap)
    (fun v => (ContinuousLinearMap.apply 𝕜 𝕜 v).continuous.comp continuous_subtypeVal)
    (fun v hv => by
      obtain ⟨f, hf⟩ := hnorm v
      exact norm_eq_zero.1 (by rw [← hf]; simpa using hv f))
  -- Reindex the basis and the chosen forms by `ι`.
  let e := Fintype.equivFinOfCardEq hι
  set z : Module.Basis ι 𝕜 E := z₀.reindex e.symm
  set a : ι → Metric.closedBall (0 : StrongDual 𝕜 E) 1 := a₀ ∘ e
  have hdual (i j : ι) : (a i : StrongDual 𝕜 E) (z j) = if i = j then 1 else 0 := by
    simpa [z, a, e.injective.eq_iff] using hdual₀ (e i) (e j)
  have hle (x : Metric.closedBall (0 : StrongDual 𝕜 E) 1) (k : ι) :
      ‖(x : StrongDual 𝕜 E) (z k)‖ ≤ 1 := by
    simpa [z] using hle₀ x (e k)
  -- The coordinate functional `z.coord k` is the form `a k` of the unit ball.
  have hak : ∀ k, LinearMap.toContinuousLinearMap (z.coord k) = a k := fun k =>
    ContinuousLinearMap.coe_injective <| z.ext fun j => by
      simp [hdual, Finsupp.single_apply, eq_comm]
  have hone : ∀ k, (a k : StrongDual 𝕜 E) (z k) = 1 := fun k => by simp [hdual]
  -- `1 = ‖(a k) (z k)‖ ≤ ‖a k‖ * ‖z k‖`, and both factors are at most `1`.
  have hz : ∀ k, ‖z k‖ ≤ 1 := fun k => by
    obtain ⟨f, hf⟩ := hnorm (z k)
    simpa [hf] using hle f k
  have hmul : ∀ k, 1 ≤ ‖(a k : StrongDual 𝕜 E)‖ * ‖z k‖ := fun k => by
    simpa [hone] using (a k : StrongDual 𝕜 E).le_opNorm (z k)
  refine ⟨z, fun k => ⟨le_antisymm (hz k) ?_, ?_⟩⟩
  · nlinarith [hmul k, hball (a k), norm_nonneg (z k)]
  · rw [hak k]
    exact le_antisymm (hball _) (by nlinarith [hmul k, hz k, norm_nonneg (a k : StrongDual 𝕜 E)])

/-- **Auerbach coordinates.** An `n`-dimensional normed space `E` over `ℝ` or `ℂ` is isomorphic to
`ι → 𝕜` with the sup norm, for any `ι` with `n` elements, by a continuous linear equivalence `e`
with `‖e‖ ≤ 1` and `‖e⁻¹‖ ≤ n`; so the Banach–Mazur distance from `E` to `ℓ^∞` in dimension `n` is
at most `n`. The map `e` takes coordinates in an Auerbach basis
(`TauCeti.exists_basis_norm_eq_one_and_norm_coord_eq_one`): each coordinate functional has norm
one, and `e⁻¹ c = ∑ₖ cₖ zₖ` is a sum of `n` terms of norm at most `‖c‖`. -/
theorem exists_continuousLinearEquiv_pi_norm_le_one_and_norm_symm_le {ι 𝕜 E : Type*} [Fintype ι]
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (hι : Fintype.card ι = Module.finrank 𝕜 E) :
    ∃ e : E ≃L[𝕜] (ι → 𝕜), ‖(e : E →L[𝕜] ι → 𝕜)‖ ≤ 1 ∧
      ‖(e.symm : (ι → 𝕜) →L[𝕜] E)‖ ≤ Fintype.card ι := by
  obtain ⟨z, hz⟩ := exists_basis_norm_eq_one_and_norm_coord_eq_one (𝕜 := 𝕜) (E := E) hι
  refine ⟨z.equivFun.toContinuousLinearEquiv, ?_, ?_⟩
  · have he : (z.equivFun.toContinuousLinearEquiv : E →L[𝕜] ι → 𝕜) =
        ContinuousLinearMap.pi fun k => LinearMap.toContinuousLinearMap (z.coord k) := by
      ext v k
      simp
    rw [he]
    exact ContinuousLinearMap.norm_pi_le_of_le (fun k => (hz k).2.le) zero_le_one
  · refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun c => ?_
    calc ‖z.equivFun.symm c‖ = ‖∑ k, c k • z k‖ := by rw [z.equivFun_symm_apply]
      _ ≤ ∑ k, ‖c k‖ := (norm_sum_le _ _).trans_eq (by simp [norm_smul, (hz _).1])
      _ ≤ ∑ _k : ι, ‖c‖ := Finset.sum_le_sum fun k _ => norm_le_pi_norm c k
      _ = Fintype.card ι * ‖c‖ := by simp

open Matrix in
/-- **Auerbach's lemma for representations.** A continuous representation `r` of a compact monoid
by matrices over a normed field is conjugate to a representation whose entries all have norm at
most `1`. -/
theorem _root_.MonoidHom.exists_norm_conj_apply_le_one {G n K : Type*} [Monoid G]
    [TopologicalSpace G] [CompactSpace G] [Fintype n] [DecidableEq n] [NormedField K]
    (r : G →* Matrix n n K) (hr : Continuous r) :
    ∃ P : GL n K, ∀ g i j, ‖((P⁻¹).val * r g * P.val) i j‖ ≤ 1 := by
  -- The forms `v ↦ (r g *ᵥ v) i`, indexed by the compact space `Σ _ : n, G`, separate points.
  let ℓ (x : Σ _ : n, G) : Module.Dual K (n → K) := LinearMap.proj x.fst ∘ₗ (r x.snd).mulVecLin
  have hℓ (x : Σ _ : n, G) (v : n → K) : ℓ x v = (r x.snd *ᵥ v) x.fst := by simp [ℓ]
  obtain ⟨c, z, hdual, hle⟩ := (RingHom.id K).exists_auerbachBasis ℓ
    (fun v ↦ continuous_sigma fun i ↦ by simp only [hℓ, RingHom.id_apply]; fun_prop)
    (fun v hv ↦ funext fun i ↦ by simpa [hℓ] using hv ⟨i, 1⟩)
  let e : Fin (Module.finrank K (n → K)) ≃ n := Fintype.equivOfCardEq (by simp)
  let b := z.reindex e
  let b₀ := Pi.basisFun K n
  -- The forms `ℓ (c k)` are the coordinate forms of `b`.
  have hcoord (k : n) : ℓ (c (e.symm k)) = b.coord k := b.ext fun j ↦ by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Module.Basis.reindex_apply, hdual]
    exact if_congr (e.symm.injective.eq_iff.trans eq_comm) rfl rfl
  -- `b.toMatrix b₀` sends a vector to its coordinates in `b`.
  have hrepr (v : n → K) : b.toMatrix b₀ *ᵥ v = b.repr v := by
    rw [← Module.Basis.toMatrix_mulVec_repr b₀ b]
    exact congrArg _ (funext fun i ↦ by simp [b₀]).symm
  -- The columns of `b₀.toMatrix b` are the vectors of `b`.
  have hcol (j : n) : b₀.toMatrix b *ᵥ Pi.single j 1 = z (e.symm j) := by
    ext i
    simp [b₀, b, Module.Basis.toMatrix_apply]
  let := b₀.invertibleToMatrix b
  refine ⟨unitOfInvertible (b₀.toMatrix b), fun g k j ↦ ?_⟩
  -- The entry `(k, j)` is the form `ℓ ((c k).1, (c k).2 * g)` at `z j`.
  convert hle ⟨(c (e.symm k)).fst, (c (e.symm k)).snd * g⟩ (e.symm j) using 2
  rw [RingHom.id_apply, hℓ, map_mul, ← mulVec_mulVec, ← hℓ, hcoord, Module.Basis.coord_apply,
    ← hrepr, mulVec_mulVec, ← hcol, mulVec_mulVec, mulVec_single_one]
  -- The inverse of `unitOfInvertible (b₀.toMatrix b)` is its right inverse `b.toMatrix b₀`.
  rw [val_inv_unitOfInvertible, invOf_eq_right_inv (b₀.toMatrix_mul_toMatrix_flip b),
    val_unitOfInvertible, col_apply]

end TauCeti
