/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Algebra.Lie.KacMoody.Pinning
import Mathlib.Algebra.Order.Star.Int
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Presentation.Serre.FiniteType
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl

/-!
# Pinnings of split reductive Lie algebras

Let `L` be a Lie algebra over a field `K` of characteristic zero, pinned along a realization `R` of
an integral matrix `A` with diagonal entries `2`. If `L` is finite-dimensional, then `A` is a Cartan
matrix of finite type; conversely, if `A` is of finite type, then `L` is reductive, and it is
finite-dimensional as soon as the ambient space of `R` is
(`TauCeti.KacMoody.IsPinning.finiteDimensional`). So a finite-dimensional Lie algebra with a pinning
is a split reductive Lie algebra, and the isomorphism theorem for pinned Lie algebras of finite type
applies to it: such Lie algebras with their pinnings are determined by their realizations, the
linear form of a based root datum.

The first statement is proved with the Killing form `κ`. In a basis of weight vectors, the weights
take integral values on the simple coroots `hᵢ`, so `κ` is a sum of squares on their integral
combinations. By invariance `κ(hᵢ, x) = κ(eᵢ, fᵢ) αᵢ(x)`. The number `2 κ(eᵢ, fᵢ) = κ(hᵢ, hᵢ)` is a
nonzero sum of squares, hence positive, and multiplying the rows of `Aᵀ` by these numbers makes it
symmetric. Since the simple roots are linearly independent, `κ` is positive definite on the integral
combinations of the `hᵢ`. For the converse, the derived algebra of `L` is presented by Serre's
relations, hence semisimple.

To check that `φ : H → L` and vectors `E i`, `F i` of a finite-dimensional Lie algebra form a
pinning, one verifies the Chevalley relations, the injectivity of `φ` and that these elements
generate `L`. The Serre relations are then automatic, by
`TauCeti.KacMoody.SatisfiesRelations.of_isNoetherian`.

## Main definitions

* `TauCeti.KacMoody.IsPinning.derivedSeriesEquiv`: the presentation of the derived algebra by
  Serre's relations.

## Main results

* `TauCeti.KacMoody.IsPinning.isFiniteCartan`: the matrix of a pinning of a finite-dimensional Lie
  algebra is a Cartan matrix of finite type.
* `TauCeti.KacMoody.IsPinning.hasCentralRadical`: a Lie algebra with a pinning of finite type is
  reductive.
* `TauCeti.KacMoody.IsPinning.existsUnique_lieHom_of_finiteDimensional`: homomorphisms out of a
  split reductive Lie algebra.
* `TauCeti.KacMoody.IsPinning.existsUnique_lieEquiv_of_finiteDimensional`: the isomorphism theorem
  for split reductive Lie algebras.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §14.2, §18.1 and §18.4
-/

public section

open LieAlgebra
open scoped Matrix

namespace TauCeti.KacMoody

variable {I J K H H' L L' : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup H'] [Module K H'] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
  {A : Matrix I I ℤ} {B : Matrix J J ℤ} {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {S : CartanRealization (B.map (Int.cast : ℤ → K)) H'}
  {φ : H →ₗ[K] L} {E F : I → L} {φ' : H' →ₗ[K] L'} {E' F' : J → L'}

namespace IsPinning

/-- A finite-dimensional pinned Lie algebra has a basis of weight vectors whose weights take
integral values on the simple coroots. -/
private theorem exists_basis_weight [FiniteDimensional K L] (h : IsPinning R φ E F) :
    ∃ (κ : Set L) (_ : Fintype κ) (b : Module.Basis κ K L) (β : κ → Module.Dual K H)
      (N : Matrix κ I ℤ), (∀ k x, ⁅φ x, b k⁆ = β k x • b k) ∧
        ∀ k i, β k (R.coroot i) = N k i := by
  let s : Set L := {y | ∃ β ∈ R.rootLattice, ∀ x, ⁅φ x, y⁆ = β x • y}
  have hs : ⊤ ≤ Submodule.span K s := fun y _ ↦ by
    obtain ⟨z, rfl⟩ := h.lift_surjective y
    refine induction_rootSpace R (C := fun z ↦ lift h.toSatisfiesRelations z ∈ Submodule.span K s)
      (by simp) (fun _ _ hx hy ↦ by simpa using add_mem hx hy) (fun β hβ z hz ↦ ?_) z
    exact Submodule.subset_span
      ⟨β, hβ, (h.mem_map_rootSpace_iff β).1 (Submodule.mem_map_of_mem hz)⟩
  let b := Module.Basis.ofSpan hs
  choose β hβ hb using fun k ↦ Module.Basis.ofSpan_subset hs ⟨k, rfl⟩
  choose N hN using fun k ↦ R.exists_apply_coroot_eq_intCast_of_mem_rootLattice (hβ k)
  exact ⟨_, FiniteDimensional.fintypeBasisIndex b, b, β, N, hb, hN⟩

/-- The Killing form of a simple coroot against the pinned Cartan space is a multiple of the simple
root. -/
private theorem killingForm_coroot (h : IsPinning R φ E F) (i : I) (x : H) :
    killingForm K L (φ (R.coroot i)) (φ x) = R.root i x * killingForm K L (E i) (F i) := by
  rw [← h.lie_positive_negative_self, killingForm, LieModule.traceForm_apply_lie_apply,
    ← lie_skew, h.lie_cartan_negative, neg_neg, map_smul, smul_eq_mul]

variable [CharZero K]

/-- In a finite-dimensional pinned Lie algebra, the raising and the lowering generator of a node are
not orthogonal for the Killing form. -/
private theorem killingForm_positive_negative_ne_zero [FiniteDimensional K L]
    (h : IsPinning R φ E F) {i : I} (hi : A i i = 2) : killingForm K L (E i) (F i) ≠ 0 := by
  obtain ⟨κ, _, b, β, N, hb, hN⟩ := h.exists_basis_weight
  intro h0
  -- The Killing square of the simple coroot is a sum of integral squares, so they all vanish.
  have hsum : ∑ k, N k i * N k i = 0 := by
    have := h.killingForm_coroot i (R.coroot i)
    rw [traceForm_eq_sum_of_basis b (hb · _) (hb · _), h0, mul_zero] at this
    simp only [hN] at this
    exact_mod_cast this
  have hN0 (k : κ) : N k i = 0 :=
    mul_self_eq_zero.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (N k i)).1
      hsum k (Finset.mem_univ k)
  -- So the simple coroot acts by zero, although it multiplies `E i` by `2`.
  have had : ad K L (φ (R.coroot i)) = 0 := b.ext fun k ↦ by simp [hb, hN, hN0]
  have hE := h.lie_cartan_positive (R.coroot i) i
  rw [← ad_apply (R := K), had, LinearMap.zero_apply, R.root_coroot, Matrix.map_apply, hi,
    eq_comm, smul_eq_zero] at hE
  exact hE.elim (by simp) (h.positive_ne_zero i)

/-- In a finite-dimensional pinned Lie algebra, an integral combination of simple coroots on which
all weights vanish is zero. -/
private theorem injective_mulVec [Fintype I] (h : IsPinning R φ E F)
    (hdiag : ∀ i, A i i = 2) {κ : Type*} [Finite κ] (b : Module.Basis κ K L)
    {β : κ → Module.Dual K H} {N : Matrix κ I ℤ} (hb : ∀ k x, ⁅φ x, b k⁆ = β k x • b k)
    (hN : ∀ k i, β k (R.coroot i) = N k i) : Function.Injective N.mulVec := by
  have := Module.Finite.of_basis b
  let := Fintype.ofFinite κ
  refine (injective_iff_map_eq_zero N.mulVecLin).2 fun v hv ↦ ?_
  have hv' (k : κ) : β k (∑ i, (v i : K) • R.coroot i) = 0 := by
    simp only [map_sum, map_smul, hN, smul_eq_mul]
    have := congrFun hv k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    simp only [mul_comm (v _ : K)]
    exact_mod_cast this
  -- The combination is orthogonal to the pinned Cartan space, so the simple roots satisfy a linear
  -- relation.
  have hsum : ∑ i, ((v i : K) * killingForm K L (E i) (F i)) • R.root i = 0 := by
    ext x
    have h0 : killingForm K L (φ (∑ i, (v i : K) • R.coroot i)) (φ x) = 0 := by
      simp [traceForm_eq_sum_of_basis b (hb · _) (hb · _), hv', -map_sum, -map_smul]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      h.killingForm_coroot, smul_eq_mul] at h0
    simpa [mul_assoc, mul_comm, mul_left_comm] using h0
  funext i
  have := Fintype.linearIndependent_iff.1 R.root_linearIndependent _ hsum i
  exact_mod_cast (mul_eq_zero.1 this).resolve_right
    (h.killingForm_positive_negative_ne_zero (hdiag i))

/-- The off-diagonal entries of the matrix of a finite-dimensional pinned Lie algebra are
nonpositive. -/
private theorem apply_nonpos [FiniteDimensional K L] (h : IsPinning R φ E F)
    {i j : I} (hi : A i i = 2) (hij : i ≠ j) : A i j ≤ 0 := by
  classical
  have hsl := h.isSerreSystem.isSl2Triple hi <|
    (map_ne_zero_iff φ h.injective).2 (R.coroot_linearIndependent.ne_zero i)
  -- `E j` is a lowest weight vector for the `sl₂` triple of `i`.
  obtain ⟨n, hn⟩ := (hasPrimitiveVectorWith_symm_of_ne_zero_of_lie_h_eq_smul_of_lie_f_eq_zero
    (K := K) (a := A i j) hsl (h.positive_ne_zero j) (by simp [h.lie_cartan_positive])
    (by rw [← lie_skew, h.lie_positive_negative_of_ne j i hij.symm, neg_zero])).exists_nat
  have : -A i j = n := by exact_mod_cast hn
  lia

/-- **The matrix of a pinning of a finite-dimensional Lie algebra is a Cartan matrix of finite
type**, as soon as its diagonal entries are `2`. -/
theorem isFiniteCartan [Fintype I] [DecidableEq I] [FiniteDimensional K L]
    (h : IsPinning R φ E F) (hdiag : ∀ i, A i i = 2) : A.IsFiniteCartan := by
  obtain ⟨κ, _, b, β, N, hb, hN⟩ := h.exists_basis_weight
  have hgram (i j : I) : (((Nᵀ * N) i j : ℤ) : K) = A j i * killingForm K L (E i) (F i) := by
    have := h.killingForm_coroot i (R.coroot j)
    rw [traceForm_eq_sum_of_basis b (hb · _) (hb · _)] at this
    simpa [Matrix.mul_apply, hN] using this
  have hposDef : (Nᵀ * N).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self N (h.injective_mulVec hdiag b hb hN)
  rw [← Matrix.IsFiniteCartan.transpose_iff]
  refine .mk_of_exists_posDef hdiag (fun i j hij ↦ h.apply_nonpos (hdiag j) hij.symm)
    ⟨fun i ↦ (Nᵀ * N) i i, fun i ↦ hposDef.diag_pos, ?_⟩
  have heq : Matrix.diagonal (fun i ↦ (Nᵀ * N) i i) * Aᵀ = Nᵀ * N + Nᵀ * N := by
    ext i j
    refine Int.cast_injective (α := K) ?_
    rw [Matrix.diagonal_mul, Matrix.add_apply, Matrix.transpose_apply, Int.cast_mul, Int.cast_add,
      hgram, hgram, hdiag]
    push_cast
    ring
  rw [heq]
  exact hposDef.add hposDef

section FiniteType

variable [Fintype I] [DecidableEq I]

/-- **The derived algebra of a Lie algebra with a pinning of finite type is presented by Serre's
relations**: the isomorphism which sends the generators `Hᵢ`, `Eᵢ`, `Fᵢ` to `φ (R.coroot i)`, `E i`
and `F i`. -/
noncomputable def derivedSeriesEquiv (h : IsPinning R φ E F) (hA : A.IsFiniteCartan) :
    A.ToLieAlgebra K ≃ₗ⁅K⁆ derivedSeries K L 1 :=
  -- The ideal and its underlying Lie subalgebra have by definition the same Lie algebra structure.
  (LieHom.equivRangeOfInjective _ (hA.serreLift_injective h.isSerreSystem fun i ↦
    (map_ne_zero_iff φ h.injective).2 (R.coroot_linearIndependent.ne_zero i))).trans
      (LieEquiv.ofEq _ (derivedSeries K L 1).toLieSubalgebra
        (congrArg _ h.range_serreLift_eq_derivedSeries))

/-- The isomorphism of the presented algebra with the derived algebra is the homomorphism given by
the pinning. -/
@[simp]
theorem coe_derivedSeriesEquiv_apply (h : IsPinning R φ E F) (hA : A.IsFiniteCartan)
    (x : A.ToLieAlgebra K) :
    (h.derivedSeriesEquiv hA x : L) = serreLift h.isSerreSystem x :=
  (rfl)

/-- **A Lie algebra with a pinning of finite type is reductive**: its solvable radical is its
centre. -/
theorem hasCentralRadical (h : IsPinning R φ E F) (hA : A.IsFiniteCartan) :
    HasCentralRadical K L := by
  have := hA.isKilling_toLieAlgebra K
  have : IsKilling K (derivedSeries K L 1) := isKilling_of_equiv (h.derivedSeriesEquiv hA)
  have : Module.Finite K (derivedSeries K L 1) := finite_of_isKilling
  exact hasCentralRadical_of_hasTrivialRadical_derivedSeries K L

end FiniteType

/-- **Homomorphisms out of a split reductive Lie algebra.** Let `L` be a finite-dimensional Lie
algebra over a field of characteristic zero, pinned along a realization `R` of an integral matrix
with diagonal entries `2`. Let `ψ` be a linear map of Cartan spaces which matches the simple
coroots and the simple roots of `R` with those of `S` along a map `σ` of the nodes, and let
`(φ', E', F')` be data in a Lie algebra `L'` satisfying the relations of `S`. Then exactly one
homomorphism `L → L'` restricts to `φ' ∘ ψ` and matches the raising and the lowering generators
along `σ`. -/
theorem existsUnique_lieHom_of_finiteDimensional [FiniteDimensional K L]
    (h : IsPinning R φ E F) (h' : SatisfiesRelations S φ' E' F') (hdiag : ∀ i, A i i = 2)
    {ψ : H →ₗ[K] H'} {σ : I → J} (hcoroot : ∀ i, ψ (R.coroot i) = S.coroot (σ i))
    (hroot : ∀ i x, S.root (σ i) (ψ x) = R.root i x) :
    ∃! θ : L →ₗ⁅K⁆ L', (∀ x, θ (φ x) = φ' (ψ x)) ∧ (∀ i, θ (E i) = E' (σ i)) ∧
      ∀ i, θ (F i) = F' (σ i) := by
  classical
  have : FiniteDimensional K H := .of_injective φ h.injective
  have := R.coroot_linearIndependent.finite
  let := Fintype.ofFinite I
  exact h.existsUnique_lieHom (h.isFiniteCartan hdiag) h' hcoroot hroot

/-- **The isomorphism theorem for split reductive Lie algebras.** Let `L` be a finite-dimensional
Lie algebra over a field of characteristic zero, pinned along a realization `R` of an integral
matrix with diagonal entries `2`, and let `L'` be pinned along `S`. Then an isomorphism of
realizations `R ≅ S` extends uniquely to an isomorphism `L ≅ L'` matching the raising generators. -/
theorem existsUnique_lieEquiv_of_finiteDimensional [FiniteDimensional K L]
    (h : IsPinning R φ E F) (h' : IsPinning S φ' E' F') (hdiag : ∀ i, A i i = 2) (e : R.Iso S) :
    ∃! θ : L ≃ₗ⁅K⁆ L',
      (∀ x, θ (φ x) = φ' (e.toLinearEquiv x)) ∧ ∀ i, θ (E i) = E' (e.indexEquiv i) := by
  classical
  have : FiniteDimensional K H := .of_injective φ h.injective
  have := R.coroot_linearIndependent.finite
  let := Fintype.ofFinite I
  exact h.existsUnique_lieEquiv h' (h.isFiniteCartan hdiag) e

end IsPinning

end TauCeti.KacMoody
