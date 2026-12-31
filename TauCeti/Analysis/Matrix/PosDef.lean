/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SesquilinearForm.Star
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.Topology.Instances.Matrix

/-!
# The positive-definite cone in the space of all square matrices

Let `𝕜` be a star-ordered commutative semiring and `R` a partially ordered star ring with monotone
addition that is a `𝕜`-algebra with a star-compatible scalar action. Then the positive-definite cone
of matrices over `R` is convex over `𝕜`; in particular, the cone of real or complex matrices is
convex over `ℝ`.

Positivity of the real part of `star x ⬝ᵥ M *ᵥ x` on nonzero vectors cuts out an open set
of real or complex square matrices, Hermitian or not, and so does positivity on the nonzero vectors
of a fixed subspace. Hence it survives a small multiple of a converging perturbation, eventually
along any filter. A sesquilinear form has this positivity
exactly when its Gram matrix in a finite basis does, and then the Gram matrix of a Hermitian form
is positive definite.

The positive-definite cone itself is not open in the space of all square matrices — the
Hermitian condition cuts out a proper subspace once there are at least two rows. On the
Hermitian subspace over either `ℝ` or `ℂ`, the cone is open: positivity is uniform on the compact
unit sphere and persists under small perturbations.
For real matrices the cone is measurable ambiently, being the intersection of the closed
Hermitian condition with the open set of `isOpen_setOfPred_re_dotProduct_pos`.

Inverse segments between continuously varying positive-definite endpoints depend continuously
on the endpoints and the segment parameter. On a compact family, their entries have a common
bound. These inverse-segment arguments are adapted from the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/tree/e60bc39b18ef691263c66e2dba8d64726f18060d/formalization/FunctionalInequalities/Analysis/Matrix).

## Main declarations

* `TauCeti.convex_setOfPred_posDef` — the positive-definite matrices form a convex set;
* `TauCeti.isOpen_setOfPred_re_dotProduct_pos` — positivity of the quadratic form on nonzero
  vectors is an open condition on real or complex square matrices;
* `Filter.Tendsto.eventually_forall_mem_re_dotProduct_pos` — positivity of the quadratic form on
  a subspace passes from a limit of matrices to the matrices, eventually, and
  `Filter.Tendsto.eventually_forall_re_dotProduct_pos_of_diagonal` — the case of a diagonal limit
  and a coordinate subspace;
* `TauCeti.exists_pos_eventually_re_add_smul_pos` — this positivity persists, eventually, under
  a small fixed multiple of a converging perturbation;
* `LinearMap.forall_re_pos_iff_toMatrix₂` — a sesquilinear form has this positivity exactly when
  its Gram matrix in a finite basis does;
* `Module.Basis.posDef_toMatrix₂` — the Gram matrix of a Hermitian form with this positivity is
  positive definite;
* `TauCeti.measurableSet_setOfPred_posDef` — the positive-definite real matrices form a
  measurable set.
* `TauCeti.strictlyAccretiveEntries` — the strictly accretive real entry arrays, whose quadratic
  form is positive on nonzero vectors, an open set (`TauCeti.isOpen_strictlyAccretiveEntries`);
* `TauCeti.isClosed_setOf_le_dotProduct` — the real entry arrays with
  `c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (of p *ᵥ ξ)` form a closed set, compact once the entries are bounded
  (`TauCeti.isCompact_setOf_le_dotProduct_inter_closedBall`);
* `Matrix.isOpen_setOfPred_posDef_selfAdjoint` — the positive-definite cone is open in the
  Hermitian subspace over `ℝ` or `ℂ`, stated for the real submodule in
  `Matrix.isOpen_setOfPred_posDef_selfAdjoint_submodule`;
* `Matrix.convex_setOf_posDef_add_smul` — the parameters `t` at which `X + t • V` is positive
  definite form a convex set;
* `Matrix.isOpen_setOf_posDef_add_smul` — over `ℝ` or `ℂ`, for Hermitian `V` and a finite index
  type, the set of such real parameters is open;
* `Matrix.PosDef.mem_strictlyAccretiveEntries` — the entries of a positive-definite real matrix
  form a strictly accretive array;
* `Matrix.PosDef.tendsto_re_dotProduct_mulVec_nhds_zero_iff` — the quadratic form of a
  positive-definite matrix tends to zero along a family of vectors exactly when the vectors do;
* `TauCeti.continuousAt_inv_segment` and `TauCeti.continuous_inv_segment_pairs` — continuity
  of inverse segments with positive-definite endpoints;
* `TauCeti.exists_uniform_inv_segment_apply_bound` — a common entry bound on compact fields;
* `Matrix.PosDef.of_le` — a matrix above a positive-definite matrix in Loewner order is positive
  definite.
* `Matrix.posDef_diagonal_inv_mul_iff_forall_mem_spectrum_pos` — for a positive vector `κ` and a
  real matrix `A` with `diag(κ)⁻¹ A` symmetric, `diag(κ)⁻¹ A` is positive definite exactly when
  the real spectrum of `A` is positive.
-/

public section

open scoped ComplexOrder MatrixOrder in
/-- A matrix above a positive-definite matrix in Loewner order is positive definite. -/
theorem Matrix.PosDef.of_le {ι 𝕜 : Type*} [RCLike 𝕜] {P Q : Matrix ι ι 𝕜} (hP : P.PosDef)
    (hPQ : P ≤ Q) : Q.PosDef := by
  simpa only [add_sub_cancel] using hP.add_posSemidef (Matrix.le_iff.mp hPQ)

noncomputable section

open Topology

open scoped Matrix

namespace TauCeti

/-- Let `𝕜` be a star-ordered commutative semiring and `R` a partially ordered star ring with
monotone addition that is a `𝕜`-algebra with a star-compatible scalar action. Then the
positive-definite matrices over `R` form a convex set over `𝕜`; for instance, the positive-definite
real or complex matrices form a convex set over `ℝ`. -/
theorem convex_setOfPred_posDef {𝕜 R n : Type*} [CommSemiring 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    [Algebra 𝕜 R] [StarModule 𝕜 R] :
    Convex 𝕜 {A : Matrix n n R | A.PosDef} := by
  simp only [convex_iff_add_mem, Set.mem_ofPred_eq]
  intro A hA B hB a b ha hb hab
  refine ⟨(hA.isHermitian.smul ha.isSelfAdjoint).add (hB.isHermitian.smul hb.isSelfAdjoint),
    fun x hx ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    Finsupp.sum_add, ← Finsupp.smul_sum]
  -- `q M` is the quadratic form in the definitions of `Matrix.PosDef` and `Matrix.PosSemidef`.
  let q (M : Matrix n n R) (y : n →₀ R) : R := y.sum fun i u ↦ y.sum fun j v ↦ star u * M i j * v
  have q_smul (M : Matrix n n R) (c : 𝕜) : q M (c • x) = star c • c • q M x := by
    simp (discharger := simp) only [q, Finsupp.sum_smul_index', star_smul, mul_smul_comm,
      smul_mul_assoc, Finsupp.smul_sum]
  -- A nonnegative scalar is a sum of elements `star d * d`, each of which acts on the value of the
  -- form at `x` by giving its value at `d • x`. So the action need not be monotone on `R`.
  have smul_q_nonneg {M : Matrix n n R} (hM : M.PosSemidef) {c : 𝕜} (hc : 0 ≤ c) :
      0 ≤ c • q M x := by
    induction hc using StarOrderedRing.induction_on with
    | star_mul_self d =>
      rw [mul_smul, ← q_smul]
      exact hM.2 _
    | zero => rw [zero_smul]
    | add _ _ _ _ hc hd =>
      rw [add_smul]
      exact add_nonneg hc hd
  have smul_eq_zero_of_smul_q {M : Matrix n n R} (hM : M.PosDef) (c : 𝕜) (h : c • q M x = 0) :
      c • x = 0 := by
    by_contra hcx
    exact (hM.2 hcx).ne' ((q_smul M c).trans (by rw [h, smul_zero]))
  have hA₀ := smul_q_nonneg hA.posSemidef ha
  have hB₀ := smul_q_nonneg hB.posSemidef hb
  refine (add_nonneg hA₀ hB₀).lt_of_ne' fun h ↦ hx ?_
  obtain ⟨hA₁, hB₁⟩ := (add_eq_zero_iff_of_nonneg_left hA₀ hB₀).1 h
  rw [← Convex.combo_self hab x]
  simp only [smul_eq_zero_of_smul_q hA a hA₁, smul_eq_zero_of_smul_q hB b hB₁, add_zero]

/-- **Positivity of a quadratic form on a subspace passes to nearby matrices.** If real or complex
matrices `N a` tend to `N₀`, and the quadratic form of `N₀` has positive real part on the nonzero
vectors of a subspace `W`, then so does eventually that of `N a`. The matrices need not be
Hermitian. -/
theorem _root_.Filter.Tendsto.eventually_forall_mem_re_dotProduct_pos {ι α 𝕜 : Type*} [Fintype ι]
    [RCLike 𝕜] {l : Filter α} {N : α → Matrix ι ι 𝕜} {N₀ : Matrix ι ι 𝕜}
    (hN : Filter.Tendsto N l (𝓝 N₀)) (W : Submodule 𝕜 (ι → 𝕜))
    (h : ∀ x ∈ W, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ N₀ *ᵥ x)) :
    ∀ᶠ a in l, ∀ x ∈ W, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ N a *ᵥ x) := by
  refine hN.eventually (p := fun N ↦ ∀ x ∈ W, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ N *ᵥ x)) ?_
  -- By compactness of the unit sphere of `W`, positivity on it is stable under small perturbations.
  have key : ∀ᶠ N in 𝓝 N₀, ∀ x ∈ Metric.sphere (0 : ι → 𝕜) 1 ∩ W,
      0 < RCLike.re (star x ⬝ᵥ N *ᵥ x) := by
    refine ((isCompact_sphere (0 : ι → 𝕜) 1).inter_right
      W.isClosed_of_finiteDimensional).eventually_forall_of_forall_eventually fun y hy => ?_
    have hcont : Continuous fun z : Matrix ι ι 𝕜 × (ι → 𝕜) =>
        RCLike.re (star z.2 ⬝ᵥ z.1 *ᵥ z.2) := by
      fun_prop
    exact (hcont.tendsto (N₀, y)).eventually_const_lt
      (h y hy.2 (ne_zero_of_mem_sphere one_ne_zero ⟨y, hy.1⟩))
  -- Rescale a nonzero vector onto the unit sphere; the quadratic form scales by a positive factor.
  filter_upwards [key] with N hN x hxW hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := hN (‖x‖⁻¹ • x) ⟨by simp [norm_smul, hx0.ne'], W.smul_of_tower_mem _ hxW⟩
  simp only [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, RCLike.smul_re] at h
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hx0)).mp
    ((mul_pos_iff_of_pos_left (inv_pos.mpr hx0)).mp h)

/-- If real or complex matrices `N a` tend to a real diagonal matrix whose entries with index in `S`
are positive, then eventually the quadratic form of `N a` has positive real part at every nonzero
vector supported on `S`. -/
theorem _root_.Filter.Tendsto.eventually_forall_re_dotProduct_pos_of_diagonal {ι α 𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {l : Filter α} {N : α → Matrix ι ι 𝕜} {d : ι → ℝ}
    (hN : Filter.Tendsto N l (𝓝 (Matrix.diagonal fun i ↦ (d i : 𝕜)))) {S : Set ι}
    (hd : ∀ i ∈ S, 0 < d i) : ∀ᶠ a in l, ∀ x : ι → 𝕜, (∀ i ∉ S, x i = 0) → x ≠ 0 →
      0 < RCLike.re (star x ⬝ᵥ N a *ᵥ x) := by
  have h := hN.eventually_forall_mem_re_dotProduct_pos (Submodule.pi Sᶜ fun _ ↦ ⊥) fun x hx hx₀ ↦ ?_
  · simpa only [Submodule.mem_pi, Set.mem_compl_iff, Submodule.mem_bot] using h
  · simp only [Submodule.mem_pi, Set.mem_compl_iff, Submodule.mem_bot] at hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx₀
    simp only [Matrix.star_dotProduct_diagonal_mulVec, map_sum, RCLike.re_ofReal_mul,
      RCLike.ofReal_re]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j ∈ S
      · exact mul_nonneg (hd j hj).le (sq_nonneg _)
      · simp [hx j hj]
    · exact mul_pos (hd i (not_not.1 (mt (hx i) hi))) (pow_pos (norm_pos_iff.2 hi) 2)

/-- Positivity of the real part of the quadratic form on nonzero vectors is an open condition
on square real or complex matrices, Hermitian or not. -/
theorem isOpen_setOfPred_re_dotProduct_pos {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] :
    IsOpen {M : Matrix ι ι 𝕜 | ∀ x : ι → 𝕜, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} :=
  isOpen_iff_eventually.2 fun M hM ↦ by
    simpa using (Filter.tendsto_id (x := 𝓝 M)).eventually_forall_mem_re_dotProduct_pos ⊤
      fun x _ ↦ hM x

/-- If `G a → G₀` and `D a → D₀` along a filter, and the quadratic form of `G₀` has positive real
part on nonzero vectors, then for some `t > 0` the quadratic form of `G a + t • D a` eventually
has positive real part on nonzero vectors. -/
theorem exists_pos_eventually_re_add_smul_pos {ι α 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {l : Filter α} {G D : α → Matrix ι ι 𝕜} {G₀ D₀ : Matrix ι ι 𝕜}
    (hG : Filter.Tendsto G l (𝓝 G₀)) (hD : Filter.Tendsto D l (𝓝 D₀))
    (hG₀ : ∀ x : ι → 𝕜, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ G₀ *ᵥ x)) :
    ∃ t > (0 : ℝ), ∀ᶠ a in l, ∀ x : ι → 𝕜, x ≠ 0 →
      0 < RCLike.re (star x ⬝ᵥ G a *ᵥ x) + t * RCLike.re (star x ⬝ᵥ D a *ᵥ x) := by
  have hφ : Filter.Tendsto (fun z : ℝ × α ↦ G z.2 + z.1 • D z.2) (𝓝 0 ×ˢ l) (𝓝 G₀) := by
    simpa using (hG.comp Filter.tendsto_snd).add
      ((Filter.tendsto_fst : Filter.Tendsto (fun z : ℝ × α ↦ z.1) _ (𝓝 0)).smul
        (hD.comp Filter.tendsto_snd))
  obtain ⟨T, hT, L, hL, hTL⟩ := Filter.eventually_prod_iff.1
    (hφ.eventually (isOpen_setOfPred_re_dotProduct_pos.mem_nhds hG₀))
  obtain ⟨t, hTt, ht⟩ :=
    ((hT.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  refine ⟨t, ht, hL.mono fun a ha x hx ↦ ?_⟩
  simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, map_add,
    RCLike.smul_re] using hTL hTt ha x hx

/-- The positive-definite real matrices form a measurable set. -/
theorem measurableSet_setOfPred_posDef {ι : Type*} [Finite ι] :
    MeasurableSet {A : Matrix ι ι ℝ | A.PosDef} := by
  have : Fintype ι := Fintype.ofFinite ι
  simp only [Matrix.posDef_iff_dotProduct_mulVec, star_trivial, Set.ofPred_and]
  exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).measurableSet.inter
    (by simpa only [star_trivial, RCLike.re_to_real] using
      (isOpen_setOfPred_re_dotProduct_pos (𝕜 := ℝ) (ι := ι)).measurableSet)

section StrictlyAccretiveEntries

variable {n : Type*} [Fintype n]

/-- The strictly accretive real entry arrays: those whose matrix has a quadratic form that is
positive on nonzero vectors. The matrix need not be symmetric; over `ℝ` this says exactly that
`of p + (of p)ᵀ` is positive definite. -/
def strictlyAccretiveEntries (n : Type*) [Fintype n] : Set (n → n → ℝ) :=
  {p | ∀ ξ : n → ℝ, ξ ≠ 0 → 0 < ξ ⬝ᵥ (Matrix.of p *ᵥ ξ)}

@[simp]
theorem mem_strictlyAccretiveEntries {p : n → n → ℝ} :
    p ∈ strictlyAccretiveEntries n ↔ ∀ ξ : n → ℝ, ξ ≠ 0 → 0 < ξ ⬝ᵥ (Matrix.of p *ᵥ ξ) :=
  Iff.rfl

/-- Strict accretivity, positivity of the quadratic form on nonzero vectors, is an open condition
on the entries. -/
theorem isOpen_strictlyAccretiveEntries : IsOpen (strictlyAccretiveEntries n) := by
  have h := (isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := ℝ)).preimage
    (continuous_matrixOf.2 continuous_id)
  simpa only [strictlyAccretiveEntries, Set.preimage_ofPred_eq, id, star_trivial,
    RCLike.re_to_real] using h

/-- The real entry arrays with `c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (of p *ᵥ ξ)` for all `ξ` form a closed set. -/
theorem isClosed_setOf_le_dotProduct (c : ℝ) :
    IsClosed {p : n → n → ℝ | ∀ ξ : n → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (Matrix.of p *ᵥ ξ)} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun ξ ↦ isClosed_le continuous_const
    (continuous_const.dotProduct
      ((continuous_matrixOf.2 continuous_id).matrix_mulVec continuous_const))

/-- The real entry arrays with `c (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (of p *ᵥ ξ)` for all `ξ` and norm at most `C`
form a compact set. -/
theorem isCompact_setOf_le_dotProduct_inter_closedBall (c C : ℝ) :
    IsCompact ({p : n → n → ℝ | ∀ ξ : n → ℝ, c * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (Matrix.of p *ᵥ ξ)} ∩
      Metric.closedBall 0 C) :=
  (isCompact_closedBall 0 C).inter_left (isClosed_setOf_le_dotProduct c)

end StrictlyAccretiveEntries

end TauCeti

namespace Matrix

open scoped ComplexOrder

/-- Positive definiteness is open in the real vector space of Hermitian matrices, over either
the real or the complex scalars. -/
theorem isOpen_setOfPred_posDef_selfAdjoint {n 𝕜 : Type*} [Finite n]
    [RCLike 𝕜] :
    IsOpen {A : selfAdjoint (Matrix n n 𝕜) | (A : Matrix n n 𝕜).PosDef} := by
  classical
  let : Fintype n := Fintype.ofFinite n
  have hopen := (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := n) (𝕜 := 𝕜)).preimage
    (continuous_subtypeVal : Continuous (fun A : selfAdjoint (Matrix n n 𝕜) ↦
      (A : Matrix n n 𝕜)))
  convert hopen using 1
  ext A
  constructor
  · exact fun hA x hx ↦ hA.re_dotProduct_pos hx
  · intro hA
    have hAH := isHermitian_iff_isSelfAdjoint.mpr A.prop
    exact PosDef.of_dotProduct_mulVec_pos hAH fun x hx ↦
      RCLike.pos_iff.mpr ⟨hA x hx, hAH.im_star_dotProduct_mulVec_self x⟩

/-- Positive definiteness is open in the real submodule of self-adjoint matrices. -/
theorem isOpen_setOfPred_posDef_selfAdjoint_submodule {n 𝕜 : Type*} [Finite n] [RCLike 𝕜] :
    IsOpen {A : selfAdjoint.submodule ℝ (Matrix n n 𝕜) | (A : Matrix n n 𝕜).PosDef} :=
  -- The self-adjoint subgroup and its real submodule have definitionally equal carriers and
  -- induced topologies, so the openness theorem for the subgroup applies.
  isOpen_setOfPred_posDef_selfAdjoint

/-- Along a line `t ↦ X + t V` with `V` Hermitian, the set of real parameters at which the matrix is
positive definite is open, for a finite index type. -/
theorem isOpen_setOf_posDef_add_smul {n 𝕜 : Type*} [Finite n] [RCLike 𝕜] (X V : Matrix n n 𝕜)
    (hV : V.IsHermitian) : IsOpen {t : ℝ | (X + t • V).PosDef} := by
  by_cases hX : X.IsHermitian
  · exact isOpen_setOfPred_posDef_selfAdjoint.preimage (f := fun t : ℝ ↦
      (⟨X + t • V, isHermitian_iff_isSelfAdjoint.mp (hX.add (hV.smul (.all t)))⟩ :
        selfAdjoint (Matrix n n 𝕜))) (Continuous.subtype_mk (by fun_prop) _)
  · have : {t : ℝ | (X + t • V).PosDef} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦
        hX (by simpa using ht.isHermitian.sub (hV.smul (.all t)))
    rw [this]
    exact isOpen_empty

/-- Along a line `t ↦ X + t V`, the set of parameters at which the matrix is positive definite is
convex, over the same rings as `TauCeti.convex_setOfPred_posDef`; for instance for real parameters
and real or complex matrices. -/
theorem convex_setOf_posDef_add_smul {𝕜 R n : Type*} [CommSemiring 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    [Algebra 𝕜 R] [StarModule 𝕜 R] (X V : Matrix n n R) :
    Convex 𝕜 {t : 𝕜 | (X + t • V).PosDef} := by
  simpa only [Set.preimage_ofPred_eq, LinearMap.toSpanSingleton_apply] using
    ((TauCeti.convex_setOfPred_posDef (𝕜 := 𝕜) (R := R) (n := n)).translate_preimage_right
      X).linear_preimage (LinearMap.toSpanSingleton 𝕜 _ V)

/-- The entries of a positive definite real matrix form a strictly accretive array. -/
theorem PosDef.mem_strictlyAccretiveEntries {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) : of.symm M ∈ TauCeti.strictlyAccretiveEntries n :=
  TauCeti.mem_strictlyAccretiveEntries.2 fun ξ hξ ↦ by
    simpa only [Equiv.apply_symm_apply, star_trivial] using hM.dotProduct_mulVec_pos hξ

section Tendsto

open Filter Finset

/-- The form of a positive definite matrix `P` detects convergence to zero: a family of vectors
`y a` tends to `0` if and only if `re (star (y a) ⬝ᵥ P *ᵥ y a)` tends to `0`. -/
theorem PosDef.tendsto_re_dotProduct_mulVec_nhds_zero_iff {ι 𝕜 α : Type*} [Fintype ι] [RCLike 𝕜]
    {l : Filter α} {P : Matrix ι ι 𝕜} (hP : P.PosDef) {y : α → ι → 𝕜} :
    Tendsto (fun a ↦ RCLike.re (star (y a) ⬝ᵥ P *ᵥ y a)) l (𝓝 0) ↔ Tendsto y l (𝓝 0) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- In the eigenbasis of `P` the form is `∑ j, λ j * ‖(Uᴴ *ᵥ y a) j‖ ^ 2` with all `λ j > 0`.
    set U : Matrix ι ι 𝕜 := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜)
    have hform (x : ι → 𝕜) : RCLike.re (star x ⬝ᵥ P *ᵥ x) =
        ∑ j, hP.isHermitian.eigenvalues j * ‖(Uᴴ *ᵥ x) j‖ ^ 2 := by
      conv_lhs => rw [hP.isHermitian.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec]
      simp [U]
    have hcoord (j : ι) : Tendsto (fun a ↦ (Uᴴ *ᵥ y a) j) l (𝓝 0) := by
      have hle (a : α) : ‖(Uᴴ *ᵥ y a) j‖ ^ 2 ≤
          (hP.isHermitian.eigenvalues j)⁻¹ * RCLike.re (star (y a) ⬝ᵥ P *ᵥ y a) := by
        rw [hform, le_inv_mul_iff₀ (hP.eigenvalues_pos j)]
        exact single_le_sum (f := fun i ↦ hP.isHermitian.eigenvalues i * ‖(Uᴴ *ᵥ y a) i‖ ^ 2)
          (fun i _ ↦ mul_nonneg (hP.eigenvalues_pos i).le (sq_nonneg _)) (mem_univ j)
      have hsq : Tendsto (fun a ↦ ‖(Uᴴ *ᵥ y a) j‖ ^ 2) l (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) hle (by simpa using h.const_mul _)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hy (a : α) : y a = U *ᵥ (Uᴴ *ᵥ y a) := by
      rw [mulVec_mulVec, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem (by simp [U]),
        one_mulVec]
    have hlim := ((Continuous.matrix_mulVec (continuous_const (y := U)) continuous_id).tendsto
      0).comp (tendsto_pi_nhds.2 hcoord)
    simp only [id, mulVec_zero] at hlim
    exact hlim.congr fun a ↦ (hy a).symm
  · have hc : Continuous fun x : ι → 𝕜 ↦ RCLike.re (star x ⬝ᵥ P *ᵥ x) :=
      RCLike.continuous_re.comp
        (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))
    have hlim := (hc.tendsto 0).comp h
    rwa [star_zero, zero_dotProduct, map_zero] at hlim

end Tendsto

end Matrix

/-- A sesquilinear form has positive real part on nonzero vectors exactly when the quadratic form
of its Gram matrix in a finite basis does. -/
theorem LinearMap.forall_re_pos_iff_toMatrix₂ {𝕜 E n : Type*} [RCLike 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] [Fintype n] [DecidableEq n] {B : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}
    (b : Module.Basis n 𝕜 E) :
    (∀ v, v ≠ 0 → 0 < RCLike.re (B v v)) ↔
      ∀ x : n → 𝕜, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ LinearMap.toMatrix₂ b b B *ᵥ x) := by
  refine ⟨fun hB x hx ↦ ?_, fun hB v hv ↦ ?_⟩
  · rw [star_dotProduct_toMatrix₂_mulVec]
    exact hB _ (b.equivFun.symm.map_ne_zero_iff.2 hx)
  · rw [apply_eq_star_dotProduct_toMatrix₂_mulVec b]
    exact hB _ (by simpa using hv)

open scoped ComplexOrder in
/-- The matrix of a Hermitian sesquilinear form with positive real part on nonzero vectors is
positive definite, in any finite basis. -/
theorem Module.Basis.posDef_toMatrix₂ {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E) {g : E →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜}
    (hg : g.IsSymm) (hpos : ∀ v, v ≠ 0 → 0 < RCLike.re (g v v)) :
    (LinearMap.toMatrix₂ b b g).PosDef := by
  have hH := (LinearMap.isSymm_iff_isHermitian_toMatrix b).mp hg
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ RCLike.pos_iff.mpr
    ⟨(LinearMap.forall_re_pos_iff_toMatrix₂ b).mp hpos x hx, hH.im_star_dotProduct_mulVec_self x⟩

/-- Every convex combination of positive-definite matrices is positive definite. The weights lie in
a star-ordered commutative ring `𝕜`, and the entries in a partially ordered star ring with monotone
addition that is a `𝕜`-algebra with a star-compatible scalar action; for instance real weights and
real or complex matrices. -/
theorem Matrix.PosDef.one_sub_smul_add_smul {𝕜 ι R : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    [Algebra 𝕜 R] [StarModule 𝕜 R]
    {A B : Matrix ι ι R} (hA : A.PosDef) (hB : B.PosDef) {t : 𝕜} (ht : t ∈ Set.Icc 0 1) :
    ((1 - t) • A + t • B).PosDef := by
  simpa only [AffineMap.lineMap_apply_module, Set.mem_ofPred_eq] using
    (TauCeti.convex_setOfPred_posDef (𝕜 := 𝕜) (R := R) (n := ι)).lineMap_mem
      (Set.mem_ofPred.mpr hA) (Set.mem_ofPred.mpr hB) ht

namespace TauCeti

open Set
open scoped Matrix.Norms.Elementwise NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inversion is continuous along a continuously varying segment with positive-definite
endpoints, at every parameter in the unit interval. -/
theorem continuousAt_inv_segment {X : Type*} [TopologicalSpace X]
    {P Q : X → Matrix ι ι ℝ} {t : X → ℝ} {x : X}
    (hP : ContinuousAt P x) (hQ : ContinuousAt Q x) (ht : ContinuousAt t x)
    (hp : (P x).PosDef) (hq : (Q x).PosDef) (hx : t x ∈ Icc 0 1) :
    ContinuousAt (fun y => ((1 - t y) • P y + t y • Q y)⁻¹) x := by
  have hc : ContinuousAt (fun y => (1 - t y) • P y + t y • Q y) x := by fun_prop
  exact hc.matrix_inv (hp.one_sub_smul_add_smul hq hx).det_pos.ne'

section CompactPositiveFields

variable {X : Type*} [TopologicalSpace X]

/-- The inverse segment depends continuously on both endpoints in a positive-definite field
and on the unit-interval parameter. -/
theorem continuous_inv_segment_pairs {s : Set X} (H : X → Matrix ι ι ℝ)
    (hH : ContinuousOn H s) (hpos : ∀ x ∈ s, (H x).PosDef) :
    Continuous (fun z : (s × s) × Icc (0 : ℝ) 1 =>
      ((1 - (z.2 : ℝ)) • H z.1.1 + (z.2 : ℝ) • H z.1.2)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact continuousAt_inv_segment
    (hH.domRestrict.comp (continuous_fst.comp continuous_fst)).continuousAt
    (hH.domRestrict.comp (continuous_snd.comp continuous_fst)).continuousAt
    (continuous_subtypeVal.comp continuous_snd).continuousAt
    (hpos z.1.1 z.1.1.property) (hpos z.1.2 z.1.2.property) z.2.property

/-- Inverse segments between all pairs in a compact positive-definite field have a common
strictly positive entry bound. -/
theorem exists_uniform_inv_segment_apply_bound (H : X → Matrix ι ι ℝ) {s : Set X} (hs : IsCompact s)
    (hH : ContinuousOn H s) (hpos : ∀ x ∈ s, (H x).PosDef) :
    ∃ L : ℝ≥0,
      0 < L ∧
        ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |((1 - t) • H x + t • H y)⁻¹ i j| ≤ L := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hcompact := isCompact_range (continuous_inv_segment_pairs H hH hpos)
  obtain ⟨R, hR⟩ := hcompact.isBounded.exists_norm_le
  let L : ℝ≥0 := (max R 0 + 1).toNNReal
  have hL : (L : ℝ) = max R 0 + 1 := Real.coe_toNNReal _ (by positivity)
  have hLpos : (0 : ℝ) < (L : ℝ) := by rw [hL]; positivity
  refine ⟨L, by exact_mod_cast hLpos, ?_⟩
  intro x hx y hy t ht i j
  have hcap := hR _ ⟨((⟨x, hx⟩, ⟨y, hy⟩), ⟨t, ht⟩), rfl⟩
  rw [← Real.norm_eq_abs, hL]
  exact Matrix.norm_apply_le_norm _ |>.trans (hcap.trans (by linarith [le_max_left R 0]))

end CompactPositiveFields

end TauCeti

/-- **Positive definiteness after a positive diagonal scaling.** Let `κ` be a positive vector and
`A` a real square matrix such that `diag(κ)⁻¹ A` is symmetric. Then `diag(κ)⁻¹ A` is positive
definite if and only if every point of the real spectrum of `A` is positive. Indeed
`A = diag(√κ) S diag(√κ)⁻¹` for the symmetric matrix `S = diag(√κ) (diag(κ)⁻¹ A) diag(√κ)`,
which is congruent to `diag(κ)⁻¹ A` and has the spectrum of `A`. -/
theorem Matrix.posDef_diagonal_inv_mul_iff_forall_mem_spectrum_pos {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} {κ : n → ℝ} (hκ : ∀ i, 0 < κ i)
    (hA : ((Matrix.diagonal κ)⁻¹ * A).IsHermitian) :
    ((Matrix.diagonal κ)⁻¹ * A).PosDef ↔ ∀ r ∈ spectrum ℝ A, 0 < r := by
  have hs : ∀ i, √(κ i) ≠ 0 := fun i ↦ (Real.sqrt_pos.2 (hκ i)).ne'
  set D := Matrix.diagonal fun i ↦ √(κ i)
  set E := Matrix.diagonal fun i ↦ (√(κ i))⁻¹
  have hDE : D * E = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hs i))
  have hED : E * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hs i))
  have hinv : (Matrix.diagonal κ)⁻¹ = E * E := by
    rw [Matrix.inv_diagonal_of_ne_zero fun i ↦ (hκ i).ne', Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ by
      rw [Pi.inv_apply, ← mul_inv, Real.mul_self_sqrt (hκ i).le])
  have hDt : Dᴴ = D := by
    rw [Matrix.diagonal_conjTranspose, star_trivial]
  have hDE' : ∀ X, D * (E * X) = X := fun X ↦ by rw [← mul_assoc, hDE, one_mul]
  set Q := (Matrix.diagonal κ)⁻¹ * A with hQ
  have hA' : A = D * (D * Q * D) * E := by
    rw [hQ, hinv]
    simp only [mul_assoc, hDE, hDE', mul_one]
  let u : (Matrix n n ℝ)ˣ := ⟨D, E, hDE, hED⟩
  have hspec : spectrum ℝ A = spectrum ℝ (D * Q * D) := by
    rw [hA']
    exact spectrum.units_conjugate (u := u)
  have hS : (D * Q * D).IsHermitian := by
    simpa only [hDt] using Matrix.isHermitian_conjTranspose_mul_mul D hA
  have hQS : Q.PosDef ↔ (D * Q * D).PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, hDt] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := Q) (U := D)
        u.isUnit).symm
  rw [hQS, hS.posDef_iff_eigenvalues_pos, hspec, hS.spectrum_real_eq_range_eigenvalues,
    Set.forall_mem_range]
