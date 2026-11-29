/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RingTheory.Valuation.Integers

/-!
# Neighbour vectors of a finite adelic unitary lattice

A neighbour vector at a finite place `w` (`IsDedekindDomain.HeightOneSpectrum.IsNeighborVector`)
is supported at `w`, has a simple pole there (`Valued.v (x i w) ≤ WithZero.exp 1` for all `i`,
with some coordinate nonintegral), and has integral hermitian norm. Multiplying by any uniformizer
`π` at `w` and reducing modulo the maximal ideal gives a nonzero residue vector whose projective
line `IsNeighborVector.residueLine` in `ℙ k_w (ι → k_w)` is independent of the choice of `π`
(`IsNeighborVector.residueLine_eq_mk`).

Every nonintegral element of the finite adelic unitary group sends some integral vector to a
neighbour vector (`TauCeti.finiteAdelicUnitaryGroup.exists_isNeighborVector_mulVec`). This is the
starting point of descent towards the standard lattice by neighbours.

The statement follows Kneser's neighbour method as used in Greenberg and Voight,
*Lattice methods for algebraic modular forms on classical groups* (2014), §5, and
`New.SiegelWeil.exists_isNeighbourVector_mulVec` in `src/Lib/SiegelWeil/NeighbourLattices.lean`
of [ShortProof] (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`). The proof here uses the least power of a
uniformizer making a nonintegral column integral.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing LinearAlgebra.Projectivization

namespace IsDedekindDomain.HeightOneSpectrum

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]

/-- A neighbour vector at a finite place `w`: it is supported at `w`, has pole order at most one
there (`Valued.v (x i w) ≤ WithZero.exp 1`), is not itself integral at `w`, and has integral
hermitian norm. -/
@[mk_iff]
structure IsNeighborVector (w : HeightOneSpectrum (𝓞 E)) (x : ι → 𝔸ᶠ[E]) : Prop where
  /-- The vector vanishes away from `w`. -/
  supported : ∀ v ≠ w, ∀ i, x i v = 0
  /-- The pole at `w` has order at most one. -/
  valuation_le : ∀ i, Valued.v (x i w) ≤ WithZero.exp (1 : ℤ)
  /-- The vector has a pole at `w`. -/
  not_integral : ¬ ∀ i, x i w ∈ w.adicCompletionIntegers E
  /-- The hermitian norm is integral. -/
  integral_norm : star x ⬝ᵥ x ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E

/-- Testing `w.IsNeighborVector x` against any prescribed uniformizer `π` at `w`: the valuation
bound `Valued.v (x i w) ≤ WithZero.exp 1` is equivalent to `π * x i w ∈ w.adicCompletionIntegers E`.
-/
theorem isNeighborVector_iff_of_valuation_eq {w : HeightOneSpectrum (𝓞 E)}
    {π : w.adicCompletion E} (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) {x : ι → 𝔸ᶠ[E]} :
    w.IsNeighborVector x ↔
      (∀ v ≠ w, ∀ i, x i v = 0) ∧
      (∀ i, π * x i w ∈ w.adicCompletionIntegers E) ∧
      (¬ ∀ i, x i w ∈ w.adicCompletionIntegers E) ∧
      star x ⬝ᵥ x ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  have hcoord (i : ι) :
      Valued.v (x i w) ≤ WithZero.exp (1 : ℤ) ↔ π * x i w ∈ w.adicCompletionIntegers E := by
    rw [mem_adicCompletionIntegers, map_mul, hπ]
    constructor
    · intro h
      calc WithZero.exp (-1 : ℤ) * Valued.v (x i w)
          ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := mul_le_mul_right h _
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · intro h
      have h' := mul_le_mul_right h (WithZero.exp (1 : ℤ))
      rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul, mul_one]
        at h'
      exact h'
  simp only [isNeighborVector_iff, hcoord]

/-- Multiplying a neighbour vector at `w` by any uniformizer `π` makes every `w`-coordinate
integral. -/
theorem IsNeighborVector.mul_mem_adicCompletionIntegers {w : HeightOneSpectrum (𝓞 E)}
    {x : ι → 𝔸ᶠ[E]} (hx : w.IsNeighborVector x) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) (i : ι) :
    π * x i w ∈ w.adicCompletionIntegers E :=
  ((isNeighborVector_iff_of_valuation_eq hπ).mp hx).2.1 i

/-- A neighbour vector cannot be zero. -/
theorem IsNeighborVector.ne_zero {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) : x ≠ 0 := fun h ↦ hx.not_integral (by simp [h])

/-- The zero vector is not a neighbour vector. -/
@[simp]
theorem not_isNeighborVector_zero (w : HeightOneSpectrum (𝓞 E)) :
    ¬ w.IsNeighborVector (0 : ι → 𝔸ᶠ[E]) := fun h ↦ h.ne_zero rfl

/-- The reduction of `π • x` at `w` of a neighbour vector `x`, for any uniformizer `π`, is nonzero;
it spans the line `hx.residueLine` of the corresponding neighbour step. -/
theorem IsNeighborVector.residue_ne_zero {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) :
    (fun i ↦ IsLocalRing.residue (w.adicCompletionIntegers E)
      ⟨π * x i w, hx.mul_mem_adicCompletionIntegers hπ i⟩) ≠ 0 := by
  intro h
  refine hx.not_integral fun i ↦ ?_
  have hi := congrFun h i
  rw [Pi.zero_apply, IsLocalRing.residue_eq_zero_iff,
    ← pow_one (IsLocalRing.maximalIdeal _), mem_maximalIdeal_pow_iff] at hi
  simpa [hπ, mem_adicCompletionIntegers] using hi

/-- The canonical projective line in `ℙ k_w (ι → k_w)` associated to a neighbour vector `x` at `w`,
obtained by multiplying by any uniformizer and reducing modulo the maximal ideal. -/
def IsNeighborVector.residueLine {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) :
    ℙ (IsLocalRing.ResidueField (w.adicCompletionIntegers E))
      (ι → IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
  let h := w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))
  Projectivization.mk _
    (fun i ↦ IsLocalRing.residue (w.adicCompletionIntegers E)
      ⟨h.choose * x i w, hx.mul_mem_adicCompletionIntegers h.choose_spec i⟩)
    (hx.residue_ne_zero h.choose_spec)

/-- `IsNeighborVector.residueLine` is independent of the choice of uniformizer: for any `π` with
`Valued.v π = WithZero.exp (-1)`, it equals the line spanned by the residue of `π • x`. -/
theorem IsNeighborVector.residueLine_eq_mk {w : HeightOneSpectrum (𝓞 E)} {x : ι → 𝔸ᶠ[E]}
    (hx : w.IsNeighborVector x) {π : w.adicCompletion E}
    (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) :
    hx.residueLine = Projectivization.mk _
      (fun i ↦ IsLocalRing.residue (w.adicCompletionIntegers E)
        ⟨π * x i w, hx.mul_mem_adicCompletionIntegers hπ i⟩)
      (hx.residue_ne_zero hπ) := by
  set π₀ := (w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))).choose
  have hπ₀ : Valued.v π₀ = WithZero.exp (-1 : ℤ) :=
    (w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))).choose_spec
  have hπ_ne : π ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπ₀_ne : π₀ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hπ₀
    exact WithZero.exp_ne_zero hπ₀.symm
  have hu_val : Valued.v (π₀ / π) = 1 := by
    rw [map_div₀, hπ₀, hπ, div_self WithZero.exp_ne_zero]
  let u : w.adicCompletionIntegers E := ⟨π₀ / π, (mem_adicCompletionIntegers _ _ _).mpr hu_val.le⟩
  have hu_unit : IsUnit u := by
    rw [isUnit_iff_exists_inv]
    refine ⟨⟨π / π₀, (mem_adicCompletionIntegers _ _ _).mpr ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, hπ, hπ₀, div_self WithZero.exp_ne_zero]
    · change (π₀ / π) * (π / π₀) = 1
      rw [div_mul_div_cancel₀ hπ_ne, div_self hπ₀_ne]
  have hu_res_ne : IsLocalRing.residue (w.adicCompletionIntegers E) u ≠ 0 := by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
    exact IsLocalRing.notMem_maximalIdeal.mpr hu_unit
  rw [IsNeighborVector.residueLine, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 _ hu_res_ne, ?_⟩
  ext i
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0, ← map_mul]
  congr 1
  apply Subtype.ext
  change (π₀ / π) * (π * x i w) = π₀ * x i w
  rw [← mul_assoc, div_mul_cancel₀ _ hπ_ne]

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- If a component of a finite adelic unitary matrix has a nonintegral entry, it sends an integral
vector to a neighbour vector at that place. -/
theorem exists_isNeighborVector_mulVec_at (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E))
    (hw : ∃ i j, (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j) w ∉
      w.adicCompletionIntegers E) :
    ∃ z : ι → 𝔸ᶠ[E], (∀ i, z i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      w.IsNeighborVector (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) := by
  classical
  let A : Matrix ι ι 𝔸ᶠ[E] := (g : GL ι 𝔸ᶠ[E])
  obtain ⟨i, j, hij⟩ := hw
  obtain ⟨π, hπ⟩ := w.valuedAdicCompletion_surjective E (WithZero.exp (-1 : ℤ))
  have hπlt : Valued.v π < 1 := by rw [hπ]; exact WithZero.exp_lt_one_iff.mpr (by norm_num)
  have hπint : π ∈ w.adicCompletionIntegers E :=
    (mem_adicCompletionIntegers (𝓞 E) E w).mpr hπlt.le
  let vw : Valuation (w.adicCompletion E) _ := Valued.v
  obtain ⟨n, hn, hn'⟩ :=
    vw.exists_mul_pow_mul_mem_integer_and_not_forall_pow_mul_mem_integer
      hπlt (fun k ↦ A k j w) (fun h ↦ hij (h i))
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
  refine ⟨z, hz, (isNeighborVector_iff_of_valuation_eq hπ).mpr ⟨?_, ?_, ?_, ?_⟩⟩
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
  · rw [Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp g.property) z z]
    exact (FiniteAdeleRing.integralAdeles (𝓞 E) E).sum_mem fun k _ ↦
      mul_mem (star_mem_integralAdeles_iff.mpr (hz k)) (hz k)

/-- Every nonintegral finite adelic unitary matrix sends an integral vector to a neighbour
vector at a place where its component is not the identity. -/
theorem exists_isNeighborVector_mulVec (g : finiteAdelicUnitaryGroup E ι)
    (hg : g ∉ integralAdelicUnitaryGroup E ι) :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (z : ι → 𝔸ᶠ[E]),
      proj E ι w g ≠ 1 ∧
        (∀ i, z i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
        w.IsNeighborVector (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j ∉
      FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    simpa only [mem_integralAdelicUnitaryGroup_iff, not_forall] using hg
  obtain ⟨w, hw⟩ : ∃ w, (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j) w ∉
      w.adicCompletionIntegers E := by
    simpa only [FiniteAdeleRing.mem_integralAdeles, not_forall] using hij
  obtain ⟨z, hz, hn⟩ := exists_isNeighborVector_mulVec_at g w ⟨i, j, hw⟩
  refine ⟨w, z, ?_, hz, hn⟩
  intro heq
  have he := congrArg
    (fun B : GL ι (w.adicCompletion E) ↦ (B : Matrix ι ι (w.adicCompletion E)) i j) heq
  rw [proj_apply] at he
  exact hw (by rw [he]; by_cases h : i = j <;> simp [h])

end TauCeti.finiteAdelicUnitaryGroup
