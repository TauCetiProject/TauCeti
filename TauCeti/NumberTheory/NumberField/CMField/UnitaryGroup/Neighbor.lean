/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.Valued.Integer
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Neighbour vectors of a finite adelic unitary lattice

A neighbour vector at a finite place is supported at that place, has a simple pole there,
and has integral hermitian norm. Every nonintegral element of the finite adelic unitary group
sends some integral vector to a neighbour vector. This is the starting point of descent towards
the standard lattice by neighbours.

The statement follows Kneser's neighbour method as used in Greenberg and Voight,
*Lattice methods for algebraic modular forms on classical groups* (2014), §5, and
`New.SiegelWeil.exists_isNeighbourVector_mulVec` in `src/Lib/SiegelWeil/NeighbourLattices.lean`
of [ShortProof] (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`). The proof here uses the least power of a
uniformizer making a nonintegral column integral.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]

/-- A neighbour vector at `w`, relative to a uniformizer `π`: it is supported at `w`,
becomes integral after multiplication by `π` at `w`, is not itself integral there,
and has integral hermitian norm. -/
@[mk_iff]
structure IsNeighborVector (w : HeightOneSpectrum (𝓞 E)) (π : w.adicCompletion E)
    (x : ι → 𝔸ᶠ[E]) : Prop where
  /-- The chosen element is a uniformizer. -/
  valuation_eq : Valued.v π = WithZero.exp (-1)
  /-- The vector vanishes away from `w`. -/
  supported : ∀ v ≠ w, ∀ i, x i v = 0
  /-- The pole has order at most one. -/
  integral_mul : ∀ i, π * x i w ∈ w.adicCompletionIntegers E
  /-- The vector has a pole. -/
  not_integral : ¬ ∀ i, x i w ∈ w.adicCompletionIntegers E
  /-- The hermitian norm is integral. -/
  integral_norm : star x ⬝ᵥ x ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- The notion of neighbour vector is independent of the choice of uniformizer. More generally,
elements of equal valuation give the same predicate. -/
theorem isNeighborVector_iff_of_valued_eq (w : HeightOneSpectrum (𝓞 E))
    {π π' : w.adicCompletion E} (h : Valued.v π = Valued.v π') (x : ι → 𝔸ᶠ[E]) :
    w.IsNeighborVector π x ↔ w.IsNeighborVector π' x := by
  simp only [isNeighborVector_iff, mem_adicCompletionIntegers, map_mul, h]

/-- A neighbour vector cannot be zero. -/
theorem IsNeighborVector.ne_zero {w : HeightOneSpectrum (𝓞 E)} {π : w.adicCompletion E}
    {x : ι → 𝔸ᶠ[E]} (hx : w.IsNeighborVector π x) : x ≠ 0 := by
  intro h
  exact hx.not_integral (by simp [h])

/-- The reduction of `π • x` at `w` of a neighbour vector `x` is nonzero; it spans the line of
the corresponding neighbour step. -/
theorem IsNeighborVector.residue_ne_zero {w : HeightOneSpectrum (𝓞 E)} {π : w.adicCompletion E}
    {x : ι → 𝔸ᶠ[E]} (hx : w.IsNeighborVector π x) :
    (fun i ↦ IsLocalRing.residue (w.adicCompletionIntegers E) ⟨π * x i w, hx.integral_mul i⟩) ≠
      0 := by
  intro h
  refine hx.not_integral fun i ↦ ?_
  have hi := congrFun h i
  rw [Pi.zero_apply, IsLocalRing.residue_eq_zero_iff,
    ← pow_one (IsLocalRing.maximalIdeal _), mem_maximalIdeal_pow_iff] at hi
  simpa [hx.valuation_eq, mem_adicCompletionIntegers] using hi

/-- The zero vector is not a neighbour vector. -/
@[simp]
theorem not_isNeighborVector_zero (w : HeightOneSpectrum (𝓞 E)) (π : w.adicCompletion E) :
    ¬ w.IsNeighborVector π (0 : ι → 𝔸ᶠ[E]) := fun h ↦ h.ne_zero rfl

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- If a component of a finite adelic unitary matrix has a nonintegral entry, it sends
an integral vector to a neighbour vector at that place, for any prescribed uniformizer. -/
theorem exists_neighborVector_at (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E))
    (hw : ∃ i j, (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j) w ∉
      w.adicCompletionIntegers E)
    (π : w.adicCompletion E) (hπ : Valued.v π = WithZero.exp (-1)) :
    ∃ z : ι → 𝔸ᶠ[E], (∀ i, z i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      w.IsNeighborVector π (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) := by
  classical
  let A : Matrix ι ι 𝔸ᶠ[E] := (g : GL ι 𝔸ᶠ[E])
  obtain ⟨i, j, hij⟩ := hw
  have hπlt : Valued.v π < 1 := by rw [hπ]; exact WithZero.exp_lt_one_iff.mpr (by norm_num)
  have hπint : π ∈ w.adicCompletionIntegers E :=
    (mem_adicCompletionIntegers (𝓞 E) E w).mpr hπlt.le
  obtain ⟨n, hn, hn'⟩ :=
    Valued.exists_mul_pow_mul_mem_integer_and_not_forall_pow_mul_mem_integer hπlt
      (fun k ↦ A k j w) (fun h ↦ hij (h i))
  let c : 𝔸ᶠ[E] := FiniteAdeleRing.single E w (π ^ n)
  let z : ι → 𝔸ᶠ[E] := Pi.single j c
  have hz (k : ι) : z k ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    (AddSubmonoid.single_mem_pi (I := Set.univ)
      (S := fun _ ↦ (FiniteAdeleRing.integralAdeles (𝓞 E) E).toAddSubmonoid) j c).mpr
      (fun _ ↦ FiniteAdeleRing.mem_integralAdeles.mpr
        ((FiniteAdeleRing.single_mem_integralAdeles_iff w).mpr (pow_mem hπint n))) k trivial
  have hAz (k : ι) : (A *ᵥ z) k = A k j * c :=
    congrFun (mulVec_single A j c) k
  have hAz_w (k : ι) : (A *ᵥ z) k w = π ^ n * A k j w := by
    rw [hAz]
    simp [c, mul_comm]
  have hunit : Aᴴ * A = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.property)
  refine ⟨z, hz, ⟨hπ, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv k
    rw [hAz]
    simp [c, FiniteAdeleRing.single_apply_of_ne hv]
  · intro k
    rw [hAz_w]
    exact hn k
  · intro h
    apply hn'
    intro k
    rw [← hAz_w]
    exact h k
  · rw [← star_dotProduct_conjTranspose_mul_mulVec, hunit, one_mulVec]
    exact (FiniteAdeleRing.integralAdeles (𝓞 E) E).sum_mem fun k _ ↦
      mul_mem (star_mem_integralAdeles_iff.mpr (hz k)) (hz k)

/-- Every nonintegral finite adelic unitary matrix sends an integral vector to a neighbour
vector at a place where its component is not the identity. -/
theorem exists_neighborVector (g : finiteAdelicUnitaryGroup E ι)
    (hg : g ∉ integralAdelicUnitaryGroup E ι) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (π : w.adicCompletion E) (z : ι → 𝔸ᶠ[E]),
      proj E ι w g ≠ 1 ∧
        (∀ i, z i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
        w.IsNeighborVector π (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j ∉
      FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    simpa only [mem_integralAdelicUnitaryGroup_iff, not_forall] using hg
  obtain ⟨w, hw⟩ : ∃ w, (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j) w ∉
      w.adicCompletionIntegers E := by
    simpa only [FiniteAdeleRing.mem_integralAdeles, not_forall] using hij
  obtain ⟨π, hπ⟩ := w.valuedAdicCompletion_surjective E (WithZero.exp (-1))
  obtain ⟨z, hz, hn⟩ := exists_neighborVector_at g w ⟨i, j, hw⟩ π hπ
  refine ⟨w, π, z, ?_, hz, hn⟩
  intro heq
  have he := congrArg
    (fun B : GL ι (w.adicCompletion E) ↦ (B : Matrix ι ι (w.adicCompletion E)) i j) heq
  rw [proj_apply] at he
  exact hw (by rw [he]; by_cases h : i = j <;> simp [h])

end TauCeti.finiteAdelicUnitaryGroup
