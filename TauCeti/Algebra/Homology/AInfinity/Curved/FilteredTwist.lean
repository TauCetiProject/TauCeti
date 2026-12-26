/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import TauCeti.Algebra.Homology.AInfinity.Curved.Twist
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.EnergyFiltration
public import TauCeti.Topology.Algebra.Nonarchimedean.EnergyFiltration
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Deforming a filtered curved `A∞` algebra by an element of positive energy

Let `𝒜` be a curved `A∞` algebra whose carrier is complete for an energy filtration `F` by graded
submodules, along which the operations satisfy the nonnegative energy bound
`ν(mₙ(a₁, …, aₙ)) ≥ ν(a₁) + ⋯ + ν(aₙ)` in every arity, the curvature included
(`TauCeti.CurvedAInfinityAlgebra.IsEnergyFiltered`). This is the setting of the filtered `A∞`
algebras of Lagrangian Floer theory.

For an element `b` of degree one and positive energy `ε`, the deformed suspended Taylor map

`D^b (x₁ ⋯ xₙ) = ∑_{k₀, …, kₙ} D (b^{k₀} x₁ b^{k₁} ⋯ xₙ b^{kₙ})`

is an infinite but convergent sum: the terms with `t` inserted copies of `b` have energy at least
`t ε` more than the word (`TauCeti.CurvedAInfinityAlgebra.filteredTwistTaylor`). The deformed
operations again satisfy the curved Stasheff identities
(`TauCeti.CurvedAInfinityAlgebra.filteredTwist`), and the deformed curvature is the convergent
series

`m₀^b = ∑_{n ≥ 0} (-1)^{n(n-1)/2} mₙ(b, …, b)`

(`TauCeti.CurvedAInfinityAlgebra.hasSum_curvature_filteredTwist`). An element with `m₀^b = 0` is
a bounding cochain in the sense of Fukaya--Oh--Ohta--Ono. When the insertion series terminates the
deformation is the deformation `TauCeti.CurvedAInfinityAlgebra.twist` of the arity-nilpotent
regime (`TauCeti.CurvedAInfinityAlgebra.filteredTwist_eq_twist`). The deformed algebra is again
energy-filtered by `F` (`TauCeti.CurvedAInfinityAlgebra.isEnergyFiltered_filteredTwist`), and its
operations agree with those of `𝒜` up to terms of energy at least `ε` more than their inputs
(`TauCeti.CurvedAInfinityAlgebra.filteredTwist_m_sub_m_mem`).

The bar equation is proved below every energy cutoff. The truncation `D^b_T` of the series to
fewer than `T` insertions differs from `D^b` by terms of energy at least `T ε`, and the graded
coderivations of the bar construction respect the energy filtration of the tensor words
(`TauCeti.TensorWords.gradedCoderiv_mem_energyFiltration`). Up to energy `T ε` the equation
`D^b ∘ D̂^b = 0` is therefore the equation for `D^b_T`, which the identity
`D̂ ∘ Insₖ = ∑_{u + v = k} Insᵤ ∘ Eᵥ` of the arity-nilpotent case
(`TauCeti.TensorWords.IsGradedCoderivation.comp_insertions`) proves up to the terms with at least
`T` insertions in all. As the filtration is separated, the equation holds exactly.

## Main definitions

* `TauCeti.CurvedAInfinityAlgebra.IsEnergyFiltered`: an energy filtration by graded submodules
  along which the operations do not lower energy.
* `TauCeti.CurvedAInfinityAlgebra.filteredTwistTaylor`: the convergent deformed Taylor map.
* `TauCeti.CurvedAInfinityAlgebra.filteredTwist`: the deformation of a filtered curved `A∞`
  algebra by an element of degree one and positive energy.

## Main results

* `TauCeti.CurvedAInfinityAlgebra.hasSum_filteredTwistTaylor`: the insertion series converges.
* `TauCeti.CurvedAInfinityAlgebra.filteredTwistTaylor_sub_twistTaylor_mem`: its truncations
  approximate it.
* `TauCeti.CurvedAInfinityAlgebra.gradedCoderiv_filteredTwistTaylor_comp_self`: the deformed bar
  coderivation squares to zero.
* `TauCeti.CurvedAInfinityAlgebra.filteredTwist_m_apply` and
  `TauCeti.CurvedAInfinityAlgebra.hasSum_curvature_filteredTwist`: the deformed operations and the
  deformed curvature.
* `TauCeti.CurvedAInfinityAlgebra.filteredTwist_eq_twist` and
  `TauCeti.CurvedAInfinityAlgebra.filteredTwist_zero`: comparison with the arity-nilpotent
  deformation, and deformation by zero.
* `TauCeti.CurvedAInfinityAlgebra.isEnergyFiltered_filteredTwist` and
  `TauCeti.CurvedAInfinityAlgebra.filteredTwist_m_sub_m_mem`: the deformed algebra is filtered,
  and reduces to `𝒜` at energy zero.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Sections 3.2 and 3.6,
  for filtered `A∞` algebras and their deformation by an element of positive energy.
-/

public section

open Filter Topology

universe uR uA

namespace TauCeti

open TensorWords

namespace CurvedAInfinityAlgebra

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : CurvedAInfinityAlgebra R A)

/-! ### Energy filtrations of curved `A∞` algebras -/

section Filtration

variable [TopologicalSpace A]

/-- An **energy filtration** of a curved `A∞` algebra `𝒜`: an energy filtration `F` of its
carrier (`TauCeti.IsEnergyFiltration`) by graded submodules, along which every operation, the
curvature included, satisfies the nonnegative energy bound
`ν(mₙ(a₁, …, aₙ)) ≥ ν(a₁) + ⋯ + ν(aₙ)`. -/
structure IsEnergyFiltered (F : ℝ → Submodule R A) : Prop where
  /-- The filtration is an energy filtration of the carrier. -/
  isEnergyFiltration : IsEnergyFiltration fun c ↦ (F c).toAddSubgroup
  /-- The operations satisfy the nonnegative energy bound. -/
  isHomogeneous_m (n : ℕ) : (𝒜.m n).IsHomogeneous (fun _ ↦ F) F 0
  /-- The filtration is by graded submodules: the homogeneous components of an element of
  energy at least `c` have energy at least `c`. -/
  decompose_mem {c : ℝ} {x : A} (hx : x ∈ F c) (p : ℤ) :
    (DirectSum.decompose 𝒜.grading.piece x p : A) ∈ F c

namespace IsEnergyFiltered

variable {𝒜} {F : ℝ → Submodule R A} (h : 𝒜.IsEnergyFiltered F)
include h

/-- The filtration is decreasing. -/
theorem antitone : Antitone F :=
  fun _ _ hcd _ hx ↦ h.isEnergyFiltration.antitone hcd hx

/-- Every element has some energy. -/
theorem exists_mem (x : A) : ∃ c, x ∈ F c :=
  h.isEnergyFiltration.exists_mem x

/-- The Koszul twists preserve the filtration. -/
theorem koszulTwist_mem (q : ℤ) {c : ℝ} {x : A} (hx : x ∈ F c) :
    𝒜.grading.koszulTwist q x ∈ F c := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜.grading.piece x, map_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [𝒜.grading.koszulTwist_apply_of_mem (DirectSum.decompose 𝒜.grading.piece x p).property q]
  exact Submodule.smul_mem _ _ (h.decompose_mem hx p)

/-- The Koszul twists of the shifted gradings preserve the filtration. -/
theorem shift_koszulTwist_mem (s q : ℤ) {c : ℝ} {x : A} (hx : x ∈ F c) :
    (𝒜.grading.shift s).koszulTwist q x ∈ F c := by
  rw [InternalGrading.koszulTwist_shift, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (h.koszulTwist_mem q hx)

/-- An additive map sending each member of the filtration into itself is continuous. -/
private theorem continuous_of_forall_mem [IsTopologicalAddGroup A] (f : A →+ A)
    (hf : ∀ c x, x ∈ F c → f x ∈ F c) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  exact (h.isEnergyFiltration.hasBasis_nhds_zero.tendsto_iff
    h.isEnergyFiltration.hasBasis_nhds_zero).2 fun c _ ↦ ⟨c, trivial, fun x hx ↦ hf c x hx⟩

/-- Scalar multiplication by a fixed scalar is continuous. -/
theorem continuous_const_smul [IsTopologicalAddGroup A] (r : R) : Continuous fun x : A ↦ r • x :=
  h.continuous_of_forall_mem (DistribSMul.toAddMonoidHom A r)
    fun _ _ hx ↦ Submodule.smul_mem _ r hx

/-- The homogeneous pieces are closed. -/
theorem isClosed_piece [IsTopologicalAddGroup A] [T1Space A] (p : ℤ) :
    IsClosed (𝒜.grading.piece p : Set A) := by
  -- The piece is where the projection to it agrees with the identity.
  set π : A →+ A := (𝒜.grading.piece p).subtype.toAddMonoidHom.comp
    ((DFinsupp.evalAddMonoidHom p).comp
      (DirectSum.decomposeAddEquiv 𝒜.grading.piece).toAddMonoidHom)
  have hπx (x : A) : π x = (DirectSum.decompose 𝒜.grading.piece x p : A) := (rfl)
  have hcont : Continuous π := h.continuous_of_forall_mem π fun c x hx ↦ by
    rw [hπx]
    exact h.decompose_mem hx p
  have hset : (𝒜.grading.piece p : Set A) = (fun x ↦ x - π x) ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero, hπx]
    refine ⟨fun hx ↦ (DirectSum.decompose_of_mem_same _ hx).symm, fun hx ↦ ?_⟩
    rw [hx]
    exact (DirectSum.decompose 𝒜.grading.piece x p).property
  rw [hset]
  exact isClosed_singleton.preimage (continuous_id.sub hcont)

/-! #### Energy of the Taylor map -/

/-- **The Taylor map does not lower energy**: it sends the tensor words of energy at least `c`
into `F c`. -/
theorem taylor_mem {c : ℝ} {w : TensorWords R A} (hw : w ∈ energyFiltration R F c) :
    𝒜.taylor w ∈ F c := by
  refine apply_mem_of_mem_energyFiltration (fun n x e hx hc ↦ ?_) hw
  rw [taylor_of_tprod]
  have hm := (h.isHomogeneous_m n).map_mem e
    (fun i ↦ 𝒜.grading.koszulTwist ((n : ℤ) - 1 - i) (x i)) fun i ↦ h.koszulTwist_mem _ (hx i)
  rw [add_zero] at hm
  exact h.antitone hc hm

/-- Inserting `t` copies of an element of energy `ε` and applying the Taylor map raises energy by
`t ε`. -/
theorem insertionTaylor_mem {b : A} {ε : ℝ} (hb : b ∈ F ε) (t : ℕ) {c : ℝ}
    {w : TensorWords R A} (hw : w ∈ energyFiltration R F c) :
    𝒜.insertionTaylor b t w ∈ F (c + t * ε) := by
  rw [insertionTaylor_apply]
  exact h.taylor_mem (insertions_mem_energyFiltration hb t hw)

/-- Truncating the insertion series does not lower energy. -/
theorem twistTaylor_mem {b : A} {ε : ℝ} (hε : 0 ≤ ε) (hb : b ∈ F ε) (T : ℕ) {c : ℝ}
    {w : TensorWords R A} (hw : w ∈ energyFiltration R F c) : 𝒜.twistTaylor b T w ∈ F c := by
  rw [twistTaylor_apply]
  exact Submodule.sum_mem _ fun t _ ↦
    h.antitone (by nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]) (h.insertionTaylor_mem hb t hw)

/-- **The truncated bar equation.** On a word of energy at least `c`, the deformed Taylor map
truncated to fewer than `T` insertions vanishes after its own graded coderivation up to energy
`c + T ε`: the identity `D̂ ∘ Insₖ = ∑_{u + v = k} Insᵤ ∘ Eᵥ` cancels the terms with fewer than `T`
insertions in all, and the others have energy at least `c + T ε`. -/
private theorem twistTaylor_gradedCoderiv_twistTaylor_mem {b : A} {ε : ℝ} (hε : 0 ≤ ε)
    (hbε : b ∈ F ε) (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ) {c : ℝ} {w : TensorWords R A}
    (hw : w ∈ energyFiltration R F c) :
    𝒜.twistTaylor b T (gradedCoderiv (𝒜.grading.shift 1) (𝒜.twistTaylor b T) 1 w) ∈
      F (c + T * ε) := by
  set G := 𝒜.grading.shift 1
  set E : ℕ → TensorWords R A →ₗ[R] TensorWords R A :=
    fun v ↦ gradedCoderiv G (𝒜.insertionTaylor b v) 1 with hE
  set g : ℕ → ℕ → A := fun u v ↦ 𝒜.insertionTaylor b u (E v w) with hg
  have hτ : ∀ c x, x ∈ F c → G.koszulTwist 1 x ∈ F c := fun _ _ hx ↦ h.shift_koszulTwist_mem 1 1 hx
  have hb₀ : G.koszulTwist 1 b = b :=
    G.koszulTwist_apply_of_mem_zero (by rwa [InternalGrading.shift_piece, zero_add]) 1
  -- The bar coderivation passes through the insertions.
  have key := 𝒜.isGradedCoderivation_barDifferential.comp_insertions (E := E) hb₀
    (fun v ↦ isGradedCoderivation_gradedCoderiv G _ 1) fun v w ↦ by
      rw [hE, letter_reducedProjection_gradedCoderiv,
        letter_reducedProjection_barDifferential_eq_taylor, insertionTaylor_apply]
  have hanti (k : ℕ) : ∑ p ∈ Finset.antidiagonal k, g p.1 p.2 = 0 := by
    have hk := LinearMap.congr_fun (key k) w
    simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hk
    simp only [hg, insertionTaylor_apply, ← map_sum, ← hk, taylor_barDifferential]
  have htw : 𝒜.twistTaylor b T = ∑ t ∈ Finset.range T, 𝒜.insertionTaylor b t :=
    LinearMap.ext fun w' ↦ by rw [twistTaylor_apply, LinearMap.sum_apply]
  have hexp : 𝒜.twistTaylor b T (gradedCoderiv G (𝒜.twistTaylor b T) 1 w) =
      ∑ k ∈ Finset.range T, ∑ p ∈ Finset.antidiagonal k, g p.1 p.2 +
        ∑ u ∈ Finset.range T, ∑ v ∈ Finset.Ico (T - u) T, g u v := by
    rw [htw, gradedCoderiv_sum, LinearMap.sum_apply, LinearMap.sum_apply,
      Finset.Nat.sum_range_sum_antidiagonal, ← Finset.sum_add_distrib]
    simp only [map_sum, hg, hE]
    exact Finset.sum_congr rfl fun u _ ↦
      (Finset.sum_range_add_sum_Ico _ (Nat.sub_le T u)).symm
  rw [hexp, Finset.sum_eq_zero fun k _ ↦ hanti k, zero_add]
  refine Submodule.sum_mem _ fun u _ ↦ Submodule.sum_mem _ fun v hv ↦ ?_
  have huv : (T : ℝ) ≤ u + v := by
    have := (Finset.mem_Ico.1 hv).1
    exact_mod_cast (by omega : T ≤ u + v)
  have hEv : E v w ∈ energyFiltration R F (c + v * ε) :=
    gradedCoderiv_mem_energyFiltration G 1 hτ (fun c' w' hw' ↦ h.insertionTaylor_mem hbε v hw') hw
  exact h.antitone (by nlinarith) (h.insertionTaylor_mem hbε u hEv)

end IsEnergyFiltered

end Filtration

/-! ### The convergent deformed Taylor map -/

variable [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
  {𝒜} {F : ℝ → Submodule R A} (h : 𝒜.IsEnergyFiltered F) {ε : ℝ} (hε : 0 < ε) {b : A}
  (hbε : b ∈ F ε)

namespace IsEnergyFiltered

include h hε hbε

omit [T2Space A] in
/-- **The insertion series converges** for an element of positive energy. -/
theorem summable_insertionTaylor (w : TensorWords R A) :
    Summable fun t ↦ 𝒜.insertionTaylor b t w := by
  obtain ⟨c, hc⟩ := exists_mem_energyFiltration h.exists_mem w
  refine h.isEnergyFiltration.summable_of_mem (e := fun t : ℕ ↦ c + t * ε)
    (fun t ↦ h.insertionTaylor_mem hbε t hc) ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_atTop_add_const_left _ c
    (Tendsto.atTop_mul_const hε tendsto_natCast_atTop_atTop)

end IsEnergyFiltered

include h hε hbε in
/-- The **convergent deformed Taylor map** of a filtered curved `A∞` algebra, for an element `b`
of positive energy: the sum over `t` of the Taylor map after inserting `t` copies of `b`,
`x₁ ⋯ xₙ ↦ ∑ D (b^{k₀} x₁ b^{k₁} ⋯ xₙ b^{kₙ})`, the empty word included. -/
noncomputable def filteredTwistTaylor : TensorWords R A →ₗ[R] A where
  toFun w := ∑' t, 𝒜.insertionTaylor b t w
  map_add' u v := by
    simp only [map_add]
    exact (h.summable_insertionTaylor hε hbε u).tsum_add (h.summable_insertionTaylor hε hbε v)
  map_smul' r w := by
    have : ContinuousConstSMul R A := ⟨h.continuous_const_smul⟩
    simp only [map_smul, RingHom.id_apply]
    exact (h.summable_insertionTaylor hε hbε w).tsum_const_smul r

theorem filteredTwistTaylor_apply (w : TensorWords R A) :
    filteredTwistTaylor h hε hbε w = ∑' t, 𝒜.insertionTaylor b t w :=
  (rfl)

/-- The insertion series sums to the convergent deformed Taylor map. -/
theorem hasSum_filteredTwistTaylor (w : TensorWords R A) :
    HasSum (fun t ↦ 𝒜.insertionTaylor b t w) (filteredTwistTaylor h hε hbε w) :=
  (h.summable_insertionTaylor hε hbε w).hasSum

/-- The convergent deformed Taylor map does not lower energy. -/
theorem filteredTwistTaylor_mem {c : ℝ} {w : TensorWords R A}
    (hw : w ∈ energyFiltration R F c) : filteredTwistTaylor h hε hbε w ∈ F c :=
  h.isEnergyFiltration.tsum_mem fun t ↦
    h.antitone (by nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]) (h.insertionTaylor_mem hbε t hw)

/-- **The truncations approximate the deformed Taylor map**: on a word of energy at least `c`,
the terms with at least `T` insertions have energy at least `c + T ε`. -/
theorem filteredTwistTaylor_sub_twistTaylor_mem (T : ℕ) {c : ℝ} {w : TensorWords R A}
    (hw : w ∈ energyFiltration R F c) :
    filteredTwistTaylor h hε hbε w - 𝒜.twistTaylor b T w ∈ F (c + T * ε) := by
  rw [filteredTwistTaylor_apply, twistTaylor_apply,
    ← (h.summable_insertionTaylor hε hbε w).sum_add_tsum_nat_add T, add_sub_cancel_left]
  refine h.isEnergyFiltration.tsum_mem fun t ↦ h.antitone ?_ (h.insertionTaylor_mem hbε _ hw)
  push_cast
  nlinarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]

/-- If the insertion series terminates, the convergent deformed Taylor map is the deformed Taylor
map of the arity-nilpotent regime. -/
theorem filteredTwistTaylor_eq_twistTaylor {T : ℕ} (hT : 𝒜.IsInsertionBound b T) :
    filteredTwistTaylor h hε hbε = 𝒜.twistTaylor b T :=
  LinearMap.ext fun w ↦ by
    rw [filteredTwistTaylor_apply, twistTaylor_apply]
    exact tsum_eq_sum fun t ht ↦ by
      rw [(𝒜.isInsertionBound_iff b T).1 hT t (by simpa using ht), LinearMap.zero_apply]

/-- The convergent deformed Taylor map has degree one for the suspended grading. -/
theorem isHomogeneous_filteredTwistTaylor (hb : b ∈ 𝒜.grading.piece 1) :
    LinearMap.IsHomogeneous (filteredTwistTaylor h hε hbε) (gradedPiece (𝒜.grading.shift 1))
      (𝒜.grading.shift 1).piece 1 := by
  rw [LinearMap.isHomogeneous_def]
  intro D w hw
  rw [filteredTwistTaylor_apply, InternalGrading.shift_piece]
  refine tsum_mem (h.isClosed_piece (D + 1 + 1)) fun t ↦ ?_
  have hins := insertions_mem_gradedPiece
    (by rwa [InternalGrading.shift_piece, zero_add] : b ∈ (𝒜.grading.shift 1).piece 0) t hw
  rw [mul_zero, add_zero] at hins
  simpa only [insertionTaylor_apply, InternalGrading.shift_piece] using
    𝒜.isHomogeneous_taylor.map_mem hins

/-! ### The bar equation -/

include h hε hbε in
/-- Below the cutoff `c + T ε`, the deformed Taylor map vanishes after its graded coderivation on a
word of energy at least `c`. -/
private theorem filteredTwistTaylor_gradedCoderiv_mem (hb : b ∈ 𝒜.grading.piece 1) (T : ℕ)
    {c : ℝ} {w : TensorWords R A} (hw : w ∈ energyFiltration R F c) :
    filteredTwistTaylor h hε hbε (gradedCoderiv (𝒜.grading.shift 1)
      (filteredTwistTaylor h hε hbε) 1 w) ∈ F (c + T * ε) := by
  set G := 𝒜.grading.shift 1
  set Φ := filteredTwistTaylor h hε hbε
  have hτ : ∀ c x, x ∈ F c → G.koszulTwist 1 x ∈ F c := fun _ _ hx ↦ h.shift_koszulTwist_mem 1 1 hx
  -- Split `Φ` into its truncation `twistTaylor b T` and a tail of energy at least `T ε`.
  have hsplit : gradedCoderiv G Φ 1 =
      gradedCoderiv G (Φ - 𝒜.twistTaylor b T) 1 + gradedCoderiv G (𝒜.twistTaylor b T) 1 := by
    rw [← gradedCoderiv_add, sub_add_cancel]
  have htail {c' : ℝ} {w' : TensorWords R A} (hw' : w' ∈ energyFiltration R F c') :=
    filteredTwistTaylor_sub_twistTaylor_mem h hε hbε T hw'
  have hΦw : gradedCoderiv G Φ 1 w ∈ energyFiltration R F (c + 0) :=
    gradedCoderiv_mem_energyFiltration G 1 hτ
      (fun c' w' hw' ↦ by simpa using filteredTwistTaylor_mem h hε hbε hw') hw
  have h₁ : Φ (gradedCoderiv G Φ 1 w) - 𝒜.twistTaylor b T (gradedCoderiv G Φ 1 w) ∈
      F (c + T * ε) := by
    simpa using htail hΦw
  have h₂ : 𝒜.twistTaylor b T (gradedCoderiv G (Φ - 𝒜.twistTaylor b T) 1 w) ∈ F (c + T * ε) :=
    h.twistTaylor_mem hε.le hbε T (gradedCoderiv_mem_energyFiltration G 1 hτ
      (fun c' w' hw' ↦ by simpa using htail hw') hw)
  -- The truncated equation holds up to the terms with at least `T` insertions in all.
  have h₃ := h.twistTaylor_gradedCoderiv_twistTaylor_mem hε.le hbε hb T hw
  have hsum : Φ (gradedCoderiv G Φ 1 w) =
      (Φ (gradedCoderiv G Φ 1 w) - 𝒜.twistTaylor b T (gradedCoderiv G Φ 1 w)) +
        𝒜.twistTaylor b T (gradedCoderiv G (Φ - 𝒜.twistTaylor b T) 1 w) +
        𝒜.twistTaylor b T (gradedCoderiv G (𝒜.twistTaylor b T) 1 w) := by
    rw [add_assoc, ← map_add, ← LinearMap.add_apply, ← hsplit, sub_add_cancel]
  rw [hsum]
  exact add_mem (add_mem h₁ h₂) h₃

include h hε hbε in
/-- **The deformed Taylor map vanishes after its graded coderivation**: the letter component of the
bar equation of the deformation. -/
theorem filteredTwistTaylor_gradedCoderiv (hb : b ∈ 𝒜.grading.piece 1) (w : TensorWords R A) :
    filteredTwistTaylor h hε hbε
      (gradedCoderiv (𝒜.grading.shift 1) (filteredTwistTaylor h hε hbε) 1 w) = 0 := by
  obtain ⟨c, hc⟩ := exists_mem_energyFiltration h.exists_mem w
  -- The value has energy at least `c + T ε` for every `T`, so at least every cutoff.
  have hmem (d : ℝ) : filteredTwistTaylor h hε hbε
      (gradedCoderiv (𝒜.grading.shift 1) (filteredTwistTaylor h hε hbε) 1 w) ∈ F d := by
    obtain ⟨T, hT⟩ := exists_nat_gt ((d - c) / ε)
    refine h.antitone ?_ (filteredTwistTaylor_gradedCoderiv_mem h hε hbε hb T hc)
    rw [div_lt_iff₀ hε] at hT
    linarith
  have hbot := h.isEnergyFiltration.iInf_eq_bot
  have : _ ∈ ⨅ d, (F d).toAddSubgroup := AddSubgroup.mem_iInf.2 fun d ↦ hmem d
  rwa [hbot, AddSubgroup.mem_bot] at this

include h hε hbε in
/-- **The deformed bar coderivation squares to zero**: for an element `b` of degree one and
positive energy, the graded coderivation of the coaugmented tensor coalgebra whose Taylor map is
the convergent deformed Taylor map, constant coefficient included, squares to zero. -/
theorem gradedCoderiv_filteredTwistTaylor_comp_self (hb : b ∈ 𝒜.grading.piece 1) :
    gradedCoderiv (𝒜.grading.shift 1) (filteredTwistTaylor h hε hbε) 1 ∘ₗ
      gradedCoderiv (𝒜.grading.shift 1) (filteredTwistTaylor h hε hbε) 1 = 0 := by
  -- It is the curved bar coderivation of operations of degree `2 - n`, so it is odd, and its
  -- square vanishes once the letter component of the square does.
  have hm := AInfinity.isHomogeneous_curvedDesuspension
    (isHomogeneous_filteredTwistTaylor h hε hbε hb)
  rw [← AInfinity.curvedBarDifferential_curvedDesuspension]
  refine ((AInfinity.isGradedCoderivation_curvedBarDifferential _ _).comp_self_eq_zero_iff
    (LinearMap.ext fun w ↦ by
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        AInfinity.map_koszulTwist_curvedBarDifferential hm, add_neg_cancel,
        LinearMap.zero_apply])).2
    fun w ↦ ?_
  rw [AInfinity.curvedBarDifferential_curvedDesuspension, letter_reducedProjection_gradedCoderiv,
    filteredTwistTaylor_gradedCoderiv h hε hbε hb]

/-! ### The deformed algebra -/

include h hε hbε in
/-- **The deformation of a filtered curved `A∞` algebra by an element `b` of degree one and
positive energy**: the same graded module, with the convergent deformed Taylor map
`D^b (x₁ ⋯ xₙ) = ∑ D (b^{k₀} x₁ b^{k₁} ⋯ xₙ b^{kₙ})`, the empty word included. -/
noncomputable def filteredTwist (hb : b ∈ 𝒜.grading.piece 1) : CurvedAInfinityAlgebra R A :=
  ofTaylor 𝒜.grading (filteredTwistTaylor h hε hbε)
    (isHomogeneous_filteredTwistTaylor h hε hbε hb)
    (gradedCoderiv_filteredTwistTaylor_comp_self h hε hbε hb)

@[simp]
theorem filteredTwist_grading (hb : b ∈ 𝒜.grading.piece 1) :
    (filteredTwist h hε hbε hb).grading = 𝒜.grading :=
  ofTaylor_grading ..

/-- The Taylor map of the deformed algebra is the convergent deformed Taylor map. -/
@[simp]
theorem filteredTwist_taylor (hb : b ∈ 𝒜.grading.piece 1) :
    (filteredTwist h hε hbε hb).taylor = filteredTwistTaylor h hε hbε :=
  taylor_ofTaylor ..

/-- The deformed operation evaluates the convergent deformed Taylor map on the word of
Koszul-twisted letters; in arity zero that word is the empty word. -/
theorem filteredTwist_m_apply (hb : b ∈ 𝒜.grading.piece 1) {n : ℕ} (x : Fin n → A) :
    (filteredTwist h hε hbε hb).m n x = filteredTwistTaylor h hε hbε (of R A n
      (PiTensorProduct.tprod R fun i ↦ 𝒜.grading.koszulTwist ((n : ℤ) - 1 - i) (x i))) := by
  rw [m_apply_eq_taylor_of_tprod_koszulTwist, filteredTwist_taylor, filteredTwist_grading]

/-- **The deformed curvature** is the convergent series
`m₀^b = ∑_{n ≥ 0} (-1)^{n(n-1)/2} mₙ(b, …, b)`, the curvature `m₀` included as the term
`n = 0`. -/
theorem hasSum_curvature_filteredTwist (hb : b ∈ 𝒜.grading.piece 1) :
    HasSum (fun n ↦ negOnePowCast R (n.choose 2) • 𝒜.m n fun _ ↦ b)
      (filteredTwist h hε hbε hb).curvature := by
  rw [← taylor_one, filteredTwist_taylor]
  simpa only [insertionTaylor_apply_one, 𝒜.taylor_of_tprod_const hb] using
    hasSum_filteredTwistTaylor h hε hbε 1

/-- The deformed curvature is `∑_{n ≥ 0} (-1)^{n(n-1)/2} mₙ(b, …, b)`. -/
theorem curvature_filteredTwist (hb : b ∈ 𝒜.grading.piece 1) :
    (filteredTwist h hε hbε hb).curvature =
      ∑' n, negOnePowCast R (n.choose 2) • 𝒜.m n fun _ ↦ b :=
  (hasSum_curvature_filteredTwist h hε hbε hb).tsum_eq.symm

/-- **The convergent deformation agrees with the arity-nilpotent one** when the insertion series
terminates. -/
theorem filteredTwist_eq_twist (hb : b ∈ 𝒜.grading.piece 1) {T : ℕ}
    (hT : 𝒜.IsInsertionBound b T) : filteredTwist h hε hbε hb = 𝒜.twist b hb T hT :=
  ext_of_taylor (by simp) (by
    rw [filteredTwist_taylor, twist_taylor, filteredTwistTaylor_eq_twistTaylor h hε hbε hT])

/-- Deforming by zero gives back the algebra. -/
@[simp]
theorem filteredTwist_zero (hb0 : (0 : A) ∈ F ε) (hb : (0 : A) ∈ 𝒜.grading.piece 1) :
    filteredTwist h hε hb0 hb = 𝒜 := by
  have hT : 𝒜.IsInsertionBound 0 1 := (𝒜.isInsertionBound_iff 0 1).2 fun t ht ↦
    LinearMap.ext fun w ↦ by
      rw [insertionTaylor_apply, zero_insertions (by omega), LinearMap.zero_apply, map_zero,
        LinearMap.zero_apply]
  rw [filteredTwist_eq_twist h hε hb0 hb hT, twist_zero]

/-- **The deformed algebra is again filtered** by the same energy filtration. -/
theorem isEnergyFiltered_filteredTwist (hb : b ∈ 𝒜.grading.piece 1) :
    (filteredTwist h hε hbε hb).IsEnergyFiltered F where
  isEnergyFiltration := h.isEnergyFiltration
  isHomogeneous_m n := MultilinearMap.isHomogeneous_def.2 fun e x hx ↦ by
    rw [filteredTwist_m_apply, add_zero]
    exact filteredTwistTaylor_mem h hε hbε
      (of_tprod_mem_energyFiltration (fun i ↦ h.koszulTwist_mem _ (hx i)) le_rfl)
  decompose_mem hx p := by
    rw [filteredTwist_grading]
    exact h.decompose_mem hx p

/-- **The deformation reduces to `𝒜` at energy zero**: on inputs of energies at least `eᵢ`, the
deformed and the original operations differ by an element of energy at least `∑ eᵢ + ε`. -/
theorem filteredTwist_m_sub_m_mem (hb : b ∈ 𝒜.grading.piece 1) {n : ℕ} {x : Fin n → A}
    {e : Fin n → ℝ} (hx : ∀ i, x i ∈ F (e i)) :
    (filteredTwist h hε hbε hb).m n x - 𝒜.m n x ∈ F (∑ i, e i + ε) := by
  have h₁ : 𝒜.twistTaylor b 1 = 𝒜.taylor := LinearMap.ext fun w ↦ by
    rw [twistTaylor_apply, Finset.sum_range_one, insertionTaylor_zero]
  rw [filteredTwist_m_apply, m_apply_eq_taylor_of_tprod_koszulTwist 𝒜, ← h₁]
  simpa using filteredTwistTaylor_sub_twistTaylor_mem h hε hbε 1
    (of_tprod_mem_energyFiltration (fun i ↦ h.koszulTwist_mem _ (hx i)) le_rfl)

end CurvedAInfinityAlgebra

end TauCeti
