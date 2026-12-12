/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.RepresentationTheory.BaseChange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RepresentationTheory.Submodule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RepresentationTheory.BaseChange.Semisimple
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RingTheory.Pseudocharacter.Realization

/-!
# Rank-two representations from a trace with an odd involution

A function `T : G → K` on a monoid behaves like the character of a rank-two representation when
`T 1 = 2` and `T` satisfies the polarized Cayley–Hamilton identity of `2 × 2` matrices in three
variables. Such a function need not be the character of a representation over `K` itself. This file
shows that it is when `2 ≠ 0` in `K` and some involution `c ∈ G` has `T c = 0`, and that the
representation is then unique among semisimple ones. For Galois pseudocharacters `c` is a complex
conjugation, and this is how an odd rank-two pseudocharacter with values in a field is realized by a
representation over that same field.

## Main results

* `TauCeti.exists_isSemisimpleRepresentation_character_eq_of_odd_involution`: a rank-two trace
  with an odd involution is the character of a semisimple representation on `K²`.
* `TauCeti.exists_continuous_isSemisimpleRepresentation_character_eq_of_odd_involution`: if the
  trace is moreover continuous, the representation can be taken with continuous matrix entries.
* `Representation.nonempty_equiv_of_character_eq_of_odd_involution`: two semisimple
  representations on planes with the same character, vanishing at an involution, are equivalent.
* `Representation.isSemisimpleRepresentation_baseChange_of_odd_involution`: such a representation
  stays semisimple after extending scalars to any field.
* `Representation.nonempty_equiv_baseChange_of_character_eq_of_odd_involution`: the descent is
  compatible with change of coefficients. For a field extension `L / K`, the extension of scalars
  of the representation descended from `T` is the representation descended from the image of `T`
  in `L`.

## Implementation notes

Extend `T` linearly to a trace form `τ` on the monoid algebra `K[G]` and let `e = (1 + c) / 2`, an
idempotent with `τ e = 1`. The trace identity gives `τ (e y e w) = τ (e y) τ (e w)`, and the same
for `1 - e`. So `a y = τ (e y)` and `d y = τ ((1 - e) y)` behave as the diagonal entries of a
matrix, and `x y z = τ (e y (1 - e) z)` as the product of an upper-right and a lower-left entry;
this pairing has rank at most one. Normalizing by one nonzero value `x y₀ z₀`, or taking the
diagonal matrices when `x` vanishes, gives an algebra map `K[G] → M₂(K)` with trace `τ`
(`TauCeti.IsPseudocharacter.matrixModel`, which works over any commutative ring).

Conversely, `e` acts on a representation with this character as an idempotent of trace one, that is,
as `diag(1, 0)` in a suitable basis. In that basis the diagonal entries are `a` and `d` and the
products of the off-diagonal entries are given by `x`. When `x` is nonzero this determines the
matrices up to conjugation by `diag(1, t)`; when `x` vanishes, semisimplicity forces both
off-diagonal entries to vanish.

Compatibility with change of coefficients needs semisimplicity to survive extension of scalars,
which can fail for a semisimple representation over an imperfect field. Here it holds because the
involution acts with the eigenvalue `1` without being `1`, which makes an irreducible plane
absolutely irreducible
(`Representation.isSemisimpleRepresentation_baseChange_of_hasEigenvalue_of_finrank_eq_two`).

## References

* A. Wiles, *On ordinary λ-adic representations associated to modular forms*, Invent. Math. 94
  (1988), §2.2.
* L. Pan, *The Fontaine–Mazur conjecture in the residually reducible case*, J. Amer. Math. Soc. 35
  (2022), §§2.1.1–2.1.6.
-/

open scoped MonoidAlgebra Matrix
open Module

namespace TauCeti

section Group

variable {K G : Type*} [Field K] [Monoid G]

/-- The `K`-linear extension of a function `T : G → K` to the monoid algebra. -/
private noncomputable def traceLin (T : G → K) : K[G] →ₗ[K] K :=
  (Finsupp.linearCombination K T).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

omit [Monoid G] in
private lemma traceLin_apply (T : G → K) (u : K[G]) :
    traceLin T u = Finsupp.linearCombination K T u.coeff := rfl

omit [Monoid G] in
private lemma traceLin_single (T : G → K) (g : G) (r : K) :
    traceLin T (MonoidAlgebra.single g r) = r * T g := by
  rw [traceLin_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul]

private lemma traceLin_of (T : G → K) (g : G) : traceLin T (MonoidAlgebra.of K G g) = T g := by
  rw [MonoidAlgebra.of_apply, traceLin_single, one_mul]

/-- The rank-two trace identities of `T` on `G` make its linearization on `K[G]` a
`2`-dimensional pseudocharacter. -/
private lemma isPseudocharacter_traceLin {T : G → K} (h_one : T 1 = 2)
    (h_comm : ∀ g h : G, T (g * h) = T (h * g))
    (h_trace : ∀ g h k : G,
      T (g * h * k) + T (g * k * h) - T (g * k) * T h - T (k * h) * T g -
        T (h * g) * T k + T g * T h * T k = 0) :
    IsPseudocharacter (traceLin T) 2 where
  map_mul_comm u v := by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
    | single g r =>
      induction v using MonoidAlgebra.induction_linear with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp [add_mul, mul_add, h₁, h₂]
      | single h s => simp [MonoidAlgebra.single_mul_single, traceLin_single, h_comm g h, mul_comm]
  map_one := by rw [MonoidAlgebra.one_def, traceLin_single, one_mul, h_one, Nat.cast_ofNat]
  cycleSum_eq_zero x := by
    rw [cycleSum_fin_three]
    generalize x 0 = u, x 1 = v, x 2 = w
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add]; linear_combination h₁ + h₂
    | single g r =>
      induction v using MonoidAlgebra.induction_linear with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => simp only [add_mul, mul_add, map_add]; linear_combination h₁ + h₂
      | single h s =>
        induction w using MonoidAlgebra.induction_linear with
        | zero => simp
        | add w₁ w₂ h₁ h₂ => simp only [add_mul, mul_add, map_add]; linear_combination h₁ + h₂
        | single k t =>
          simp only [MonoidAlgebra.single_mul_single, traceLin_single]
          linear_combination (r * s * t) * (h_trace g h k + T g * h_comm k h + T k * h_comm h g)

/-- The idempotent `(1 + c) / 2` of `K[G]` attached to an involution `c`. -/
private noncomputable def halfOnePlus (c : G) : K[G] := (2 : K)⁻¹ • (1 + MonoidAlgebra.of K G c)

private lemma isIdempotentElem_halfOnePlus (h2 : (2 : K) ≠ 0) {c : G} (hc : c * c = 1) :
    IsIdempotentElem (halfOnePlus (K := K) c) := by
  have hcc : MonoidAlgebra.of K G c * MonoidAlgebra.of K G c = 1 := by
    rw [← map_mul, hc, map_one]
  have hsq : (1 + MonoidAlgebra.of K G c) * (1 + MonoidAlgebra.of K G c) =
      (2 : K) • (1 + MonoidAlgebra.of K G c) := by
    rw [two_smul]
    simp only [mul_add, add_mul, one_mul, mul_one, hcc]
    abel
  rw [IsIdempotentElem, halfOnePlus, smul_mul_smul_comm, hsq, smul_smul]
  congr 1
  field_simp

private lemma traceLin_halfOnePlus {T : G → K} (h2 : (2 : K) ≠ 0) (h_one : T 1 = 2) {c : G}
    (h_odd : T c = 0) : traceLin T (halfOnePlus c) = 1 := by
  simp [halfOnePlus, MonoidAlgebra.one_def, traceLin_single, h_one, h_odd, h2]

private lemma continuous_traceLin_mul_of_mul [TopologicalSpace G] [ContinuousMul G]
    [TopologicalSpace K] [IsTopologicalSemiring K] {T : G → K} (hT : Continuous T)
    (u v : K[G]) : Continuous fun g => traceLin T (u * MonoidAlgebra.of K G g * v) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simpa using continuous_const
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add]; exact h₁.add h₂
  | single h r =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simpa using continuous_const
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add]; exact h₁.add h₂
    | single k s =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, traceLin_single,
        mul_one]
      exact continuous_const.mul
        (hT.comp ((continuous_const.mul continuous_id).mul continuous_const))

/-- A subrepresentation is stable under the action of the monoid algebra. -/
private lemma asAlgebraHom_mem {V : Type*} [AddCommGroup V] [Module K V]
    {ρ : Representation K G V} (W : Subrepresentation ρ) {v : V} (hv : v ∈ W.toSubmodule)
    (u : K[G]) : ρ.asAlgebraHom u v ∈ W.toSubmodule :=
  ρ.asAlgebraHom_mem_of_forall_mem W.toSubmodule (fun g _ hv => W.apply_mem_toSubmodule g hv) v
    hv u

/-- A representation on `K²` whose group-algebra action is given by matrices `N u`, in which some
`q` acts as the projection `diag(1, 0)`, and whose two off-diagonal entries vanish identically
together, is semisimple. -/
private lemma isSemisimpleRepresentation_of_offDiag {ρ : Representation K G (Fin 2 → K)}
    {N : K[G] →ₐ[K] Matrix (Fin 2) (Fin 2) K}
    (hN : ∀ u v, ρ.asAlgebraHom u v = N u *ᵥ v) {q : K[G]} (hq : N q = !![1, 0; 0, 0])
    (hsym : (∀ u, N u 0 1 = 0) ↔ ∀ u, N u 1 0 = 0) : ρ.IsSemisimpleRepresentation := by
  have hmem (W : Subrepresentation ρ) {v : Fin 2 → K} (hv : v ∈ W.toSubmodule) (u : K[G]) :
      N u *ᵥ v ∈ W.toSubmodule :=
    hN u v ▸ asAlgebraHom_mem W hv u
  have hproj (i : Fin 2) : ∃ q, N q = Matrix.single i i 1 := by
    fin_cases i
    · exact ⟨q, by rw [hq]; ext j k; fin_cases j <;> fin_cases k <;> simp⟩
    · exact ⟨1 - q, by rw [map_sub, map_one, hq]; ext j k; fin_cases j <;> fin_cases k <;> simp⟩
  -- A subrepresentation with a vector of nonzero `i`-th coordinate contains `e_i`.
  have hsingle (W : Subrepresentation ρ) (i : Fin 2) (hi : ∃ w ∈ W.toSubmodule, w i ≠ 0) :
      Pi.single i 1 ∈ W.toSubmodule := by
    obtain ⟨w, hw, hwi⟩ := hi
    obtain ⟨q, hq⟩ := hproj i
    have := W.toSubmodule.smul_mem (w i)⁻¹ (hmem W hw q)
    rwa [hq, Matrix.single_mulVec, one_mul, ← Pi.single, ← Pi.single_smul, smul_eq_mul,
      inv_mul_cancel₀ hwi] at this
  -- If `e_i ∈ W` while no vector of `W` has a nonzero `j`-th coordinate, then the `(j, i)` entry
  -- vanishes, and by `hsym` so does the `(i, j)` entry.
  have hoff (W : Subrepresentation ρ) {i j : Fin 2} (hij : i ≠ j)
      (hi : ∃ w ∈ W.toSubmodule, w i ≠ 0) (hj : ¬ ∃ w ∈ W.toSubmodule, w j ≠ 0) (u : K[G]) :
      N u i j = 0 := by
    have hji (u : K[G]) : N u j i = 0 := by_contra fun hne => hj
      ⟨_, hmem W (hsingle W i hi) u, by rwa [Matrix.mulVec_single_one, Matrix.col_apply]⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsym.mpr hji u
    · exact hsym.mp hji u
    · exact absurd rfl hij
  -- A complement of `W` is the subspace of vectors vanishing where some vector of `W` does not.
  refine ⟨fun W => ⟨⟨Submodule.pi {i | ∃ w ∈ W.toSubmodule, w i ≠ 0} fun _ => ⊥,
    fun g v hv => Submodule.mem_pi.mpr fun i hi => (Submodule.mem_bot K).mpr ?_⟩,
    Subrepresentation.isCompl_toSubmodule.mp
      (Submodule.isCompl_pi_bot_of_single_mem (hsingle W))⟩⟩
  -- This complement is stable: write the `i`-th coordinate of `ρ g v` over `i` and `j`.
  rw [← Representation.asAlgebraHom_of, hN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv' (k : Fin 2) (hk : ∃ w ∈ W.toSubmodule, w k ≠ 0) : v k = 0 :=
    (Submodule.mem_bot K).mp (Submodule.mem_pi.mp hv k hk)
  fin_cases i
  · by_cases h₁ : ∃ w ∈ W.toSubmodule, w 1 ≠ 0
    · simp [hv' 0 hi, hv' 1 h₁]
    · simp [hv' 0 hi, hoff W (i := 0) (j := 1) (by decide) hi h₁]
  · by_cases h₀ : ∃ w ∈ W.toSubmodule, w 0 ≠ 0
    · simp [hv' 0 h₀, hv' 1 hi]
    · simp [hv' 1 hi, hoff W (i := 1) (j := 0) (by decide) hi h₀]

private lemma trace_asAlgebraHom_halfOnePlus {V : Type*} [AddCommGroup V] [Module K V]
    {ρ : Representation K G V} (h2 : (2 : K) ≠ 0) (hV : finrank K V = 2) {c : G}
    (h_odd : ρ.character c = 0) :
    LinearMap.trace K V (ρ.asAlgebraHom (halfOnePlus c)) = 1 := by
  have := Module.finite_of_finrank_eq_succ hV
  rw [Representation.character] at h_odd
  simp [halfOnePlus, hV, h2, h_odd]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- In a basis adapted to the idempotent `e`, the diagonal entries of the matrices of a
representation and the products of their off-diagonal entries are traces. -/
private lemma toMatrix_entries {ρ : Representation K G V} (b : Basis (Fin 2) K V)
    {e : K[G]} (hb : LinearMap.toMatrix b b (ρ.asAlgebraHom e) = !![1, 0; 0, 0])
    (y z : K[G]) :
    LinearMap.toMatrix b b (ρ.asAlgebraHom y) 0 0 =
        LinearMap.trace K V (ρ.asAlgebraHom (e * y)) ∧
      LinearMap.toMatrix b b (ρ.asAlgebraHom y) 1 1 =
        LinearMap.trace K V (ρ.asAlgebraHom ((1 - e) * y)) ∧
      LinearMap.toMatrix b b (ρ.asAlgebraHom y) 0 1 *
          LinearMap.toMatrix b b (ρ.asAlgebraHom z) 1 0 =
        LinearMap.trace K V (ρ.asAlgebraHom (e * y * (1 - e) * z)) := by
  -- The matrices of `ρ` in the basis `b` form an algebra map `K[G] → M₂(K)`.
  set N := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ.asAlgebraHom
  have hN (u : K[G]) : N u = LinearMap.toMatrix b b (ρ.asAlgebraHom u) :=
    Matrix.ext fun i j => by
      simp [N, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  have hNe : N e = !![1, 0; 0, 0] := by rw [hN, hb]
  simp only [LinearMap.trace_eq_matrix_trace K b, ← hN, Matrix.trace_apply_mul_of_apply_eq N hNe,
    Matrix.trace_apply_one_sub_mul_of_apply_eq N hNe,
    Matrix.trace_apply_mul_mul_one_sub_mul_of_apply_eq N hNe,
    and_self]

/-- A vector of a plane is the sum of its two coordinates along a basis. -/
private lemma repr_smul_add_repr_smul (b : Basis (Fin 2) K V) {i j : Fin 2} (hij : i ≠ j)
    (v : V) : b.repr v i • b i + b.repr v j • b j = v := by
  conv_rhs => rw [← b.sum_repr v, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rfl
  · exact add_comm _ _
  · exact absurd rfl hij

/-- A complement of the line through `b i` on which the `i`-th coordinate vanishes contains
`b j`. -/
private lemma mem_of_isCompl_span_singleton (b : Basis (Fin 2) K V) {i j : Fin 2} (hij : i ≠ j)
    {W : Submodule K V} (hW : IsCompl (K ∙ b i) W) (hWi : ∀ w ∈ W, b.repr w i = 0) : b j ∈ W := by
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
    rw [← Submodule.ne_bot_iff]
    rintro rfl
    have htop := hW.sup_eq_top
    rw [sup_bot_eq] at htop
    have hjL : b j ∈ K ∙ b i := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hjL
    simpa [hij] using congrArg (fun v => b.repr v j) hr
  have hw' := repr_smul_add_repr_smul b hij w
  rw [hWi w hw, zero_smul, zero_add] at hw'
  set r := b.repr w j
  have hr : r ≠ 0 := fun h0 => hw0 (by rw [← hw', h0, zero_smul])
  have := W.smul_mem r⁻¹ hw
  rwa [← hw', smul_smul, inv_mul_cancel₀ hr, one_smul] at this

/-- In a semisimple representation on a plane with basis `b`, if some `q` acts as the projection
onto `b i` along `b j` and the line through `b i` is stable, then so is the line through `b j`. -/
private lemma toMatrix_offDiag_eq_zero {ρ : Representation K G V}
    [ρ.IsSemisimpleRepresentation] (b : Basis (Fin 2) K V) {i j : Fin 2} (hij : i ≠ j)
    {q : K[G]} (hq : LinearMap.toMatrix b b (ρ.asAlgebraHom q) = Matrix.single i i 1)
    (h : ∀ u, LinearMap.toMatrix b b (ρ.asAlgebraHom u) j i = 0) (u : K[G]) :
    LinearMap.toMatrix b b (ρ.asAlgebraHom u) i j = 0 := by
  have hexp (u : K[G]) (k : Fin 2) : ρ.asAlgebraHom u (b k) =
      LinearMap.toMatrix b b (ρ.asAlgebraHom u) i k • b i +
        LinearMap.toMatrix b b (ρ.asAlgebraHom u) j k • b j := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      repr_smul_add_repr_smul b hij]
  have hline {r : K} : r • b i ∈ K ∙ b i :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  -- The line `L` through `b i` is a subrepresentation; let `W` be a complement.
  have hL (g : G) : ∃ t : K, ρ g (b i) = t • b i :=
    ⟨_, by rw [← Representation.asAlgebraHom_of, hexp, h, zero_smul, add_zero]⟩
  obtain ⟨W, hLW⟩ := exists_isCompl (Subrepresentation.spanSingleton (b i) hL)
  have hLW' : IsCompl (K ∙ b i) W.toSubmodule := by
    rw [← Subrepresentation.toSubmodule_spanSingleton (b i) hL]
    exact Subrepresentation.isCompl_toSubmodule.mpr hLW
  have hsmul {r : K} (hr : r • b i ∈ W) : r = 0 :=
    (smul_eq_zero.mp (Submodule.disjoint_def.mp hLW'.disjoint _ hline hr)).resolve_right
      (b.ne_zero i)
  -- `q` projects `W` into `L ⊓ W = 0`, so `W` is the line through `b j`.
  have hbj : b j ∈ W := mem_of_isCompl_span_singleton b hij hLW' fun w hw => hsmul <| by
    have hq' : ρ.asAlgebraHom q w = b.repr w i • b i := by
      conv_lhs => rw [← repr_smul_add_repr_smul b hij w]
      rw [map_add, map_smul, map_smul, hexp, hexp, hq]
      simp [hij]
    exact hq' ▸ asAlgebraHom_mem W hw q
  apply hsmul
  have := W.toSubmodule.sub_mem (asAlgebraHom_mem W hbj u)
    (W.toSubmodule.smul_mem (LinearMap.toMatrix b b (ρ.asAlgebraHom u) j j) hbj)
  rwa [hexp, add_sub_cancel_right] at this

/-- Two representations on planes are equivalent when, in some bases, the matrices of the second
are those of the first conjugated by `diag(1, t)` with `t ≠ 0`. -/
private lemma nonempty_equiv_of_toMatrix {W : Type*} [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W} (b₁ : Basis (Fin 2) K V)
    (b₂ : Basis (Fin 2) K W) {N₁ N₂ : K[G] → Matrix (Fin 2) (Fin 2) K}
    (hN₁ : ∀ u, LinearMap.toMatrix b₁ b₁ (ρ.asAlgebraHom u) = N₁ u)
    (hN₂ : ∀ u, LinearMap.toMatrix b₂ b₂ (σ.asAlgebraHom u) = N₂ u) {t : K} (ht : t ≠ 0)
    (h₀₀ : ∀ u, N₁ u 0 0 = N₂ u 0 0) (h₁₁ : ∀ u, N₁ u 1 1 = N₂ u 1 1)
    (h₀₁ : ∀ u, N₁ u 0 1 = N₂ u 0 1 * t) (h₁₀ : ∀ u, t * N₁ u 1 0 = N₂ u 1 0) :
    Nonempty (ρ.Equiv σ) := by
  set D : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, t]
  let := D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr (by simpa [D] using ht))
  have hD (g : G) : D * LinearMap.toMatrix b₁ b₁ (ρ g) =
      LinearMap.toMatrix b₂ b₂ (σ g) * D := by
    rw [← Representation.asAlgebraHom_of, ← Representation.asAlgebraHom_of, hN₁, hN₂,
      Matrix.eta_fin_two (N₁ _), Matrix.eta_fin_two (N₂ _)]
    simp only [D, Matrix.mul_fin_two, one_mul, zero_mul, add_zero, zero_add, mul_one, mul_zero]
    rw [h₀₀, h₁₁, h₀₁, h₁₀, mul_comm t]
  let φ : V ≃ₗ[K] W := b₁.equivFun ≪≫ₗ D.toLinearEquiv' ‹_› ≪≫ₗ b₂.equivFun.symm
  refine ⟨Representation.Equiv.mk φ fun g => ?_⟩
  ext v
  apply b₂.equivFun.injective
  have h₁ := LinearMap.toMatrix_mulVec_repr b₁ b₁ (ρ g) v
  have h₂ := LinearMap.toMatrix_mulVec_repr b₂ b₂ (σ g) (φ v)
  have hφ (v : V) : ⇑(b₂.repr (φ v)) = D *ᵥ ⇑(b₁.repr v) := by
    rw [← Basis.equivFun_apply, ← Basis.equivFun_apply]
    simp only [φ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [← LinearEquiv.coe_toLinearMap, Matrix.toLinearEquiv'_apply, Matrix.mulVecLin_apply]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Basis.equivFun_apply]
  rw [hφ, ← h₂, hφ, ← h₁, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congrArg (· *ᵥ _) (hD g)

/-- In a semisimple representation on a plane, in a basis adapted to the idempotent `e`, if the
off-diagonal entries pair to zero then both vanish. -/
private lemma diagonal_of_offDiag_mul_eq_zero {ρ : Representation K G V}
    [ρ.IsSemisimpleRepresentation] (b : Basis (Fin 2) K V) {e : K[G]}
    (hb : LinearMap.toMatrix b b (ρ.asAlgebraHom e) = !![1, 0; 0, 0])
    (hzero : ∀ y z, LinearMap.toMatrix b b (ρ.asAlgebraHom y) 0 1 *
      LinearMap.toMatrix b b (ρ.asAlgebraHom z) 1 0 = 0) (u : K[G]) :
    LinearMap.toMatrix b b (ρ.asAlgebraHom u) 0 1 = 0 ∧
      LinearMap.toMatrix b b (ρ.asAlgebraHom u) 1 0 = 0 := by
  have hb₀ : LinearMap.toMatrix b b (ρ.asAlgebraHom e) = Matrix.single 0 0 1 := by
    rw [hb]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hb₁ : LinearMap.toMatrix b b (ρ.asAlgebraHom (1 - e)) = Matrix.single 1 1 1 := by
    rw [map_sub, map_one, map_sub, LinearMap.toMatrix_one, hb]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  by_cases h₀₁ : ∀ y, LinearMap.toMatrix b b (ρ.asAlgebraHom y) 0 1 = 0
  · exact ⟨h₀₁ u, toMatrix_offDiag_eq_zero b (by decide) hb₁ h₀₁ u⟩
  · push Not at h₀₁
    obtain ⟨y, hy⟩ := h₀₁
    have h₁₀ (z : K[G]) : LinearMap.toMatrix b b (ρ.asAlgebraHom z) 1 0 = 0 :=
      (mul_eq_zero.mp (hzero y z)).resolve_left hy
    exact ⟨toMatrix_offDiag_eq_zero b (by decide) hb₀ h₁₀ u, h₁₀ u⟩

/-- The representation built from the matrix model: a rank-two trace with an odd involution is the
character of a semisimple representation on `K²`, each of whose matrix entries is
`g ↦ τ (u g v) * r` for the linear extension `τ` of `T` and some `u v : K[G]`, `r : K`. -/
private lemma exists_isSemisimpleRepresentation_character_eq_traceLin (h2 : (2 : K) ≠ 0)
    (T : G → K) (h_one : T 1 = 2)
    (h_trace : ∀ g h k : G,
      T (g * h * k) + T (g * k * h) - T (g * k) * T h - T (k * h) * T g -
        T (h * g) * T k + T g * T h * T k = 0)
    {c : G} (hc : c * c = 1) (h_odd : T c = 0) :
    ∃ ρ : Representation K G (Fin 2 → K), ρ.IsSemisimpleRepresentation ∧ ρ.character = T ∧
      ∀ i j : Fin 2, ∃ (u v : K[G]) (r : K),
        ∀ g, ρ g (Pi.single j 1) i = traceLin T (u * MonoidAlgebra.of K G g * v) * r := by
  have h_comm (g h : G) : T (g * h) = T (h * g) := by
    have := h_trace g h 1
    rw [mul_one, mul_one, one_mul, h_one] at this
    exact mul_left_cancel₀ h2 (by linear_combination this)
  have hτ := isPseudocharacter_traceLin h_one h_comm h_trace
  have he := isIdempotentElem_halfOnePlus (K := K) h2 hc
  have he1 := traceLin_halfOnePlus h2 h_one h_odd
  set τ := traceLin T
  set e : K[G] := halfOnePlus c
  -- Normalize the off-diagonal entries by a nonzero value of the pairing, if there is one.
  obtain ⟨y₀, z₀, hx⟩ : ∃ y₀ z₀ : K[G], IsUnit (τ (e * y₀ * (1 - e) * z₀)) ∨
      ∀ y z, τ (e * y * (1 - e) * z) = 0 := by
    by_cases h : ∃ y₀ z₀ : K[G], τ (e * y₀ * (1 - e) * z₀) ≠ 0
    · obtain ⟨y₀, z₀, h⟩ := h
      exact ⟨y₀, z₀, .inl (isUnit_iff_ne_zero.mpr h)⟩
    · push Not at h
      exact ⟨0, 0, .inr h⟩
  set M := hτ.matrixModel he he1 hx
  let ρ : Representation K G (Fin 2 → K) :=
    (MonoidAlgebra.lift K _ G).symm (Matrix.toLinAlgEquiv'.toAlgHom.comp M)
  have hρA (u : K[G]) (v : Fin 2 → K) : ρ.asAlgebraHom u v = M u *ᵥ v := by
    simp [ρ, Representation.asAlgebraHom_def]
  have hρ (g : G) : ρ g = Matrix.toLin' (M (MonoidAlgebra.of K G g)) := by
    refine LinearMap.ext fun v => ?_
    rw [← Representation.asAlgebraHom_of, hρA, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  refine ⟨ρ, isSemisimpleRepresentation_of_offDiag hρA (hτ.matrixModel_apply_idempotent he he1 hx)
    (hτ.matrixModel_offDiag_iff he he1 hx), ?_, fun i j => ?_⟩
  · ext g
    rw [Representation.character, hρ, Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq,
      hτ.trace_matrixModel, traceLin_of]
  · simp only [hρ, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply]
    fin_cases i <;> fin_cases j <;> simp only [M, IsPseudocharacter.matrixModel_apply]
    · exact ⟨e, 1, 1, fun g => by simp⟩
    · exact ⟨e, (1 - e) * z₀, Ring.inverse (τ (e * y₀ * (1 - e) * z₀)), fun g => by
        simp [mul_assoc]⟩
    · exact ⟨e * y₀ * (1 - e), 1, 1, fun g => by simp⟩
    · exact ⟨1 - e, 1, 1, fun g => by simp⟩

/-- **Odd-involution field descent: existence.** Let `T : G → K` be a function on a monoid
satisfying the identities of the trace of a rank-two representation: `T 1 = 2` and the polarized
Cayley–Hamilton identity in three variables (which, as `2 ≠ 0`, implies `T (g h) = T (h g)`). If
some involution `c` has `T c = 0`, then `T` is the character of a semisimple representation of `G`
on `K²`. -/
public theorem exists_isSemisimpleRepresentation_character_eq_of_odd_involution
    (h2 : (2 : K) ≠ 0) (T : G → K) (h_one : T 1 = 2)
    (h_trace : ∀ g h k : G,
      T (g * h * k) + T (g * k * h) - T (g * k) * T h - T (k * h) * T g -
        T (h * g) * T k + T g * T h * T k = 0)
    {c : G} (hc : c * c = 1) (h_odd : T c = 0) :
    ∃ ρ : Representation K G (Fin 2 → K), ρ.IsSemisimpleRepresentation ∧ ρ.character = T :=
  let ⟨ρ, hss, hchar, _⟩ :=
    exists_isSemisimpleRepresentation_character_eq_traceLin h2 T h_one h_trace hc h_odd
  ⟨ρ, hss, hchar⟩

/-- **Odd-involution field descent: existence, continuous version.** If, in
`exists_isSemisimpleRepresentation_character_eq_of_odd_involution`, the monoid `G` and the field
`K` are topological and `T` is continuous, then `T` is the character of a semisimple
representation of `G` on `K²` whose matrix entries are continuous. -/
public theorem exists_continuous_isSemisimpleRepresentation_character_eq_of_odd_involution
    [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace K] [IsTopologicalSemiring K]
    (h2 : (2 : K) ≠ 0) (T : G → K) (hT : Continuous T) (h_one : T 1 = 2)
    (h_trace : ∀ g h k : G,
      T (g * h * k) + T (g * k * h) - T (g * k) * T h - T (k * h) * T g -
        T (h * g) * T k + T g * T h * T k = 0)
    {c : G} (hc : c * c = 1) (h_odd : T c = 0) :
    ∃ ρ : Representation K G (Fin 2 → K),
      ρ.IsSemisimpleRepresentation ∧
      Continuous (fun g => fun i j : Fin 2 => ρ g (Pi.single j 1) i) ∧
      ρ.character = T := by
  obtain ⟨ρ, hss, hchar, hent⟩ :=
    exists_isSemisimpleRepresentation_character_eq_traceLin h2 T h_one h_trace hc h_odd
  refine ⟨ρ, hss, continuous_pi fun i => continuous_pi fun j => ?_, hchar⟩
  obtain ⟨u, v, r, h⟩ := hent i j
  simp only [h]
  exact (continuous_traceLin_mul_of_mul hT u v).mul continuous_const

end Group

end TauCeti

namespace Representation

open TauCeti

variable {K G V W : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- **Odd-involution field descent: uniqueness.** Over a field with `2 ≠ 0`, two semisimple
representations on planes with the same character are equivalent, provided some involution `c` of
`G` has character value `0`. -/
public theorem nonempty_equiv_of_character_eq_of_odd_involution (ρ : Representation K G V)
    (σ : Representation K G W) [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]
    (hV : finrank K V = 2) (hW : finrank K W = 2) (h : ρ.character = σ.character)
    (h2 : (2 : K) ≠ 0) {c : G} (hc : c * c = 1) (h_odd : ρ.character c = 0) :
    Nonempty (ρ.Equiv σ) := by
  have he := isIdempotentElem_halfOnePlus (K := K) h2 hc
  set e : K[G] := halfOnePlus c
  obtain ⟨b₁, hb₁⟩ := (LinearMap.isIdempotentElem_and_trace_eq_one_iff_exists_basis_toMatrix_eq
    hV).mp ⟨he.map ρ.asAlgebraHom, trace_asAlgebraHom_halfOnePlus h2 hV h_odd⟩
  obtain ⟨b₂, hb₂⟩ := (LinearMap.isIdempotentElem_and_trace_eq_one_iff_exists_basis_toMatrix_eq
    hW).mp ⟨he.map σ.asAlgebraHom, trace_asAlgebraHom_halfOnePlus h2 hW (h ▸ h_odd)⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N : K[G] → Matrix (Fin 2) (Fin 2) K,
      ∀ u, LinearMap.toMatrix b₁ b₁ (ρ.asAlgebraHom u) = N u := ⟨_, fun _ => rfl⟩
  obtain ⟨N₂, hN₂⟩ : ∃ N : K[G] → Matrix (Fin 2) (Fin 2) K,
      ∀ u, LinearMap.toMatrix b₂ b₂ (σ.asAlgebraHom u) = N u := ⟨_, fun _ => rfl⟩
  have e₁ := toMatrix_entries b₁ hb₁
  have e₂ := toMatrix_entries b₂ hb₂
  simp only [hN₁, hN₂, ← trace_asAlgebraHom_eq_of_character_eq h] at e₁ e₂
  have h₀₀ (u : K[G]) : N₁ u 0 0 = N₂ u 0 0 := by rw [(e₁ u u).1, (e₂ u u).1]
  have h₁₁ (u : K[G]) : N₁ u 1 1 = N₂ u 1 1 := by rw [(e₁ u u).2.1, (e₂ u u).2.1]
  have hx (y z : K[G]) : N₁ y 0 1 * N₁ z 1 0 = N₂ y 0 1 * N₂ z 1 0 := by
    rw [(e₁ y z).2.2, (e₂ y z).2.2]
  -- It suffices to conjugate the matrices of `ρ` into those of `σ` by `diag(1, t)`, `t ≠ 0`.
  suffices ∃ t : K, t ≠ 0 ∧ ∀ u, N₁ u 0 1 = N₂ u 0 1 * t ∧ t * N₁ u 1 0 = N₂ u 1 0 by
    obtain ⟨t, ht, hN⟩ := this
    exact nonempty_equiv_of_toMatrix b₁ b₂ hN₁ hN₂ ht h₀₀ h₁₁ (fun u => (hN u).1)
      fun u => (hN u).2
  by_cases hx₀ : ∃ y₀ z₀, N₁ y₀ 0 1 * N₁ z₀ 1 0 ≠ 0
  · -- The off-diagonal pairing is nonzero: normalize by its value at `(y₀, z₀)`.
    obtain ⟨y₀, z₀, hyz⟩ := hx₀
    have hyz₂ : N₂ y₀ 0 1 * N₂ z₀ 1 0 ≠ 0 := hx y₀ z₀ ▸ hyz
    obtain ⟨hs₁, hr₁⟩ := mul_ne_zero_iff.mp hyz
    obtain ⟨hs₂, -⟩ := mul_ne_zero_iff.mp hyz₂
    refine ⟨N₁ y₀ 0 1 / N₂ y₀ 0 1, div_ne_zero hs₁ hs₂, fun u => ⟨?_, ?_⟩⟩
    · have h₁ := hx u z₀
      have h₂ := hx y₀ z₀
      field_simp
      apply mul_right_cancel₀ hr₁
      linear_combination N₂ y₀ 0 1 * h₁ - N₂ u 0 1 * h₂
    · have := hx y₀ u
      field_simp
      linear_combination this
  · -- The off-diagonal pairing vanishes: by semisimplicity both matrices are diagonal.
    push Not at hx₀
    have hd₁ := diagonal_of_offDiag_mul_eq_zero b₁ hb₁ fun y z => by rw [hN₁, hN₁]; exact hx₀ y z
    have hd₂ := diagonal_of_offDiag_mul_eq_zero b₂ hb₂ fun y z => by
      rw [hN₂, hN₂, ← hx]; exact hx₀ y z
    simp only [hN₁, hN₂] at hd₁ hd₂
    exact ⟨1, one_ne_zero, fun u => by simp [(hd₁ u).1, (hd₁ u).2, (hd₂ u).1, (hd₂ u).2]⟩

/-- **Odd-involution field descent: semisimplicity under coefficient change.** Over a field with
`2 ≠ 0`, a semisimple representation on a plane whose character vanishes at an involution `c`
stays semisimple after extending scalars to any field `L`, perfect or not. -/
public theorem isSemisimpleRepresentation_baseChange_of_odd_involution (ρ : Representation K G V)
    [ρ.IsSemisimpleRepresentation] (hV : finrank K V = 2) (h2 : (2 : K) ≠ 0) {c : G}
    (hc : c * c = 1) (h_odd : ρ.character c = 0) (L : Type*) [Field L] [Algebra K L] :
    (ρ.baseChange L).IsSemisimpleRepresentation := by
  have := Module.finite_of_finrank_eq_succ hV
  have hcc : ρ c * ρ c = 1 := by rw [← map_mul, hc, map_one]
  have hinv : Function.Involutive (ρ c) := LinearMap.congr_fun hcc
  -- `ρ c` is neither `1` nor `-1`, whose traces are `2` and `-2`.
  have h₁ : ρ c ≠ 1 := fun h => h2 (by simpa [character, h, hV] using h_odd)
  have h₂ : ρ c ≠ -1 := fun h => h2 (by simpa [character, h, hV] using h_odd)
  -- So the involution `ρ c` has the eigenvalue `1` without being `1`.
  refine isSemisimpleRepresentation_baseChange_of_hasEigenvalue_of_finrank_eq_two (L := L) ρ hV
    (g := c) (a := 1) (Module.End.hasEigenvalue_iff.mpr fun hb => h₂ ?_) (by simpa using h₁)
  simpa using Module.End.eq_neg_smul_one_of_eigenspace_eq_bot hinv (one_mul 1) hb

/-- **Odd-involution field descent: coefficient change.** Let `ρ` be a semisimple representation
on a plane over a field `K` with `2 ≠ 0`, whose character vanishes at an involution `c`, and let
`L` be a field extension of `K`. Every semisimple representation on a plane over `L` whose
character is that of `ρ` read in `L` is equivalent to the extension of scalars of `ρ`. So the
representation descended from a trace `T` over `K` becomes, after extension of scalars, the
representation descended from the image of `T` in `L`. -/
public theorem nonempty_equiv_baseChange_of_character_eq_of_odd_involution {L U : Type*} [Field L]
    [Algebra K L] [AddCommGroup U] [Module L U] (ρ : Representation K G V)
    (σ : Representation L G U) [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]
    (hV : finrank K V = 2) (hU : finrank L U = 2) (h : σ.character = algebraMap K L ∘ ρ.character)
    (h2 : (2 : K) ≠ 0) {c : G} (hc : c * c = 1) (h_odd : ρ.character c = 0) :
    Nonempty ((ρ.baseChange L).Equiv σ) := by
  have := ρ.isSemisimpleRepresentation_baseChange_of_odd_involution hV h2 hc h_odd L
  have hchar : (ρ.baseChange L).character = σ.character := by
    ext g
    rw [h, character_baseChange, Function.comp_apply]
  refine nonempty_equiv_of_character_eq_of_odd_involution _ σ
    (by rw [Module.finrank_baseChange, hV]) hU hchar ?_ hc
    (by rw [character_baseChange, h_odd, map_zero])
  rw [← map_ofNat (algebraMap K L)]
  exact (map_ne_zero (algebraMap K L)).mpr h2

end Representation
