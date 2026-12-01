/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Pairing

/-!
# Duality of rational Hermitian frame lattices

The rational points of a finite frame lattice are dense in that lattice. Consequently the
rational lattice is its own Hermitian integral dual: the finite-adelic integral pairing test
can be performed on the rational points. Multiplication by an element of the different then
carries trace-dual vectors into the rational lattice. If `N` is a positive integer in the
different, the squared trace-coordinate length of a nonzero trace-dual vector is at least
`1 / N`.

The short-vector application is from `New.Space.exists_short_basis_stdSpace` in
[lsernau/grh-lean, `Lib/Adelic/Reduction/FirstMinimumShortBases.lean`][short-proof]. The duality
argument here uses `FramedHermitianSpace.mem_finiteLattice_iff_finiteForm` and density.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
-/

public section

open IsDedekindDomain Matrix NumberField Set
open scoped NumberField.AdeleRing nonZeroDivisors RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The diagonal image of the rational lattice is dense in the finite-adelic lattice of its
frame. -/
theorem closure_image_lattice :
    closure ((fun y : ι → E ↦ algebraMap E 𝔸ᶠ[E] ∘ y) '' (V.lattice : Set (ι → E))) =
      (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) := by
  let f : (ι → E) → (ι → 𝔸ᶠ[E]) := fun y ↦ algebraMap E 𝔸ᶠ[E] ∘ y
  have hpre : f ⁻¹' (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) = V.lattice :=
    Set.ext fun y ↦ V.mem_finiteLattice_one_iff y
  have hd : DenseRange f :=
    DenseRange.piMap fun _ : ι ↦ FiniteAdeleRing.denseRange_algebraMap (𝓞 E) E
  have ho : IsOpen (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) := by
    have he : (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) =
        (fun z ↦ (↑(V.frame.2 * (1 : finiteAdelicUnitaryGroup E ι))⁻¹ :
          Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) ⁻¹'
            (univ.pi fun _ : ι ↦ (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) := by
      ext z
      simp only [mem_preimage, mem_univ_pi, SetLike.mem_coe, V.mem_finiteLattice_iff]
    rw [he]
    exact (isOpen_set_pi finite_univ fun _ _ ↦
      FiniteAdeleRing.isOpen_integralAdeles (𝓞 E) E).preimage
        (continuous_const.matrix_mulVec continuous_id)
  rw [← hpre]
  refine le_antisymm ?_ (hd.subset_closure_image_preimage_of_isOpen ho)
  exact closure_minimal (image_preimage_subset _ _) (V.isCompact_finiteLattice 1).isClosed

/-- On rational vectors the finite-adelic pairing is the diagonal image of the rational
Hermitian pairing. -/
@[simp] theorem finiteForm_algebraMap (y z : ι → E) :
    V.finiteForm (algebraMap E 𝔸ᶠ[E] ∘ y) (algebraMap E 𝔸ᶠ[E] ∘ z) =
      algebraMap E 𝔸ᶠ[E] (star y ⬝ᵥ (V.gram *ᵥ z)) := by
  rw [V.finiteForm_def, RingHom.map_dotProduct]
  have hstar : algebraMap E 𝔸ᶠ[E] ∘ star y = star (algebraMap E 𝔸ᶠ[E] ∘ y) :=
    funext fun i ↦ algebraMap_star_comm (y i)
  have hmul : algebraMap E 𝔸ᶠ[E] ∘ (V.gram *ᵥ z) =
      V.gram.map (algebraMap E 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ z) :=
    funext fun i ↦ (algebraMap E 𝔸ᶠ[E]).map_mulVec V.gram z i
  rw [hstar, hmul]

/-- The rational frame lattice is self-dual: membership is equivalent to having integral
Hermitian pairing against every vector in the lattice. This holds for every signature. -/
theorem mem_lattice_iff_isIntegral_gram (x : ι → E) :
    x ∈ V.lattice ↔ ∀ y ∈ V.lattice, IsIntegral ℤ (star x ⬝ᵥ (V.gram *ᵥ y)) := by
  let f : (ι → E) → (ι → 𝔸ᶠ[E]) := fun y ↦ algebraMap E 𝔸ᶠ[E] ∘ y
  let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
  have hpair (y : ι → E) : V.finiteForm (f x) (f y) ∈ O ↔
      IsIntegral ℤ (star x ⬝ᵥ (V.gram *ᵥ y)) := by
    simp only [f, V.finiteForm_algebraMap, O, FiniteAdeleRing.algebraMap_mem_integralAdeles_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isIntegral_coe, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩
  constructor
  · intro hx y hy
    exact (hpair y).mp (V.finiteForm_mem_integralAdeles 1
      ((V.mem_finiteLattice_one_iff x).mpr hx) ((V.mem_finiteLattice_one_iff y).mpr hy))
  · intro h
    have hclosed : IsClosed {z | V.finiteForm (f x) z ∈ O} := by
      have hc : Continuous (V.finiteForm (f x)) := by
        have hc' : Continuous (fun z : ι → 𝔸ᶠ[E] ↦
            star (f x) ⬝ᵥ (V.gram.map (algebraMap E 𝔸ᶠ[E]) *ᵥ z)) := by
          simp only [dotProduct, mulVec]
          fun_prop
        exact hc'.congr (fun z ↦ (V.finiteForm_def (f x) z).symm)
      exact (FiniteAdeleRing.isClosed_integralAdeles (𝓞 E) E).preimage hc
    have hle : (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) ⊆ {z | V.finiteForm (f x) z ∈ O} := by
      rw [← V.closure_image_lattice]
      exact closure_minimal (fun _ ⟨y, hy, hz⟩ ↦ hz ▸ (hpair y).mpr (h y hy)) hclosed
    apply (V.mem_finiteLattice_one_iff x).mp
    refine (V.mem_finiteLattice_iff_finiteForm 1 (f x)).mpr fun y hy ↦ ?_
    rw [← V.star_finiteForm]
    exact (NumberField.IsCMField.star_mem_integralAdeles_iff).mpr (hle hy)

/-- A scalar whose conjugate lies in the different clears denominators of vectors in the
trace dual of the rational frame lattice. -/
theorem smul_mem_lattice_of_forall_trace_mem {a : E} {x : ι → E}
    (ha : star a ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))
    (hx : ∀ y ∈ V.lattice, Algebra.trace ℚ E (star x ⬝ᵥ (V.gram *ᵥ y)) ∈
      (algebraMap ℤ ℚ).range) :
    a • x ∈ V.lattice := by
  let f : (ι → E) →ₗ[E] E := (dotProductBilin E E (star x)).comp V.gram.mulVecLin
  have hf (y : ι → E) : f y = star x ⬝ᵥ (V.gram *ᵥ y) := by
    simp [f, dotProductBilin]
  have hd := (f.forall_trace_apply_mem_range_iff V.lattice).mp (by simpa only [hf] using hx)
  have hD : (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by
    simp [coeIdeal_differentIdeal ℤ ℚ E]
  refine (V.mem_lattice_iff_isIntegral_gram _).mpr fun y hy ↦ ?_
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff hD).mp
    (hd y hy) _ ha)
  rw [hf] at hb
  rw [star_smul, smul_dotProduct, smul_eq_mul, mul_comm, ← hb]
  exact b.isIntegral_coe

/-- A nonzero vector in the trace dual has squared length at least `1 / N` if the positive
integer `N` belongs to the different. Pairing the vector with its `N`-multiple, which lies
in the original lattice, shows that `N` times its squared length is a positive integer. -/
theorem one_le_mul_norm_traceCoords_sq_of_mem_dual
    (W : FramedHermitianSpace E (1 : ι → ℤˣ)) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {x : ι → E} (hx₀ : x ≠ 0)
    (hx : W.traceCoords x ∈ ZLattice.dual
      ((W.lattice.restrictScalars ℤ).map (W.traceCoords.restrictScalars ℤ))) :
    1 ≤ (N : ℝ) * ‖W.traceCoords x‖ ^ 2 := by
  have htrace (y : ι → E) (hy : y ∈ W.lattice) :
      Algebra.trace ℚ E (star x ⬝ᵥ (W.gram *ᵥ y)) ∈ (algebraMap ℤ ℚ).range := by
    obtain ⟨k, hk⟩ := ZLattice.mem_dual.mp hx (W.traceCoords y) (Submodule.mem_map_of_mem hy)
    rw [W.inner_traceCoords] at hk
    exact ⟨k, by exact_mod_cast hk.symm⟩
  have hNy : (N : E) • x ∈ W.lattice := W.smul_mem_lattice_of_forall_trace_mem
    ((FractionalIdeal.mem_coeIdeal _).mpr ⟨(N : 𝓞 E), hN, by simp⟩) htrace
  obtain ⟨k, hk⟩ := htrace ((N : E) • x) hNy
  have heq : ⟪W.traceCoords x, W.traceCoords ((N : E) • x)⟫ = (k : ℝ) := by
    rw [W.inner_traceCoords, ← hk]
    exact_mod_cast (map_intCast (algebraMap ℤ ℚ) k)
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, map_smul,
    ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_right, real_inner_self_eq_norm_sq,
    Rat.cast_natCast] at heq
  have hpos : 0 < (N : ℝ) * ‖W.traceCoords x‖ ^ 2 := by
    have hne : W.traceCoords x ≠ 0 := fun h ↦
      hx₀ (W.traceCoords_injective (h.trans W.traceCoords.map_zero.symm))
    positivity
  rw [heq] at hpos ⊢
  exact_mod_cast (Int.add_one_le_iff.mpr (Int.cast_pos.mp hpos))

end TauCeti.FramedHermitianSpace
