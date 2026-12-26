/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Basic
public import TauCeti.CategoryTheory.Triangulated.Slicing.Interval
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup

/-!
# Pre-stability conditions and the mass

Let `C` be an essentially small pretriangulated category and `v : K₀(C) →+ Λ` an additive map from
its triangulated Grothendieck group `TauCeti.TriangulatedK0 C`, the class map, to a type `Λ` with
`[AddZero Λ]`: a zero and an addition, no laws needed. A
*pre-stability condition* with respect to `v` (Bridgeland, Definition 5.1; Bayer, Definition 2.2)
is a slicing `P` of `C` together with a central charge `Z : Λ →+ ℂ` such that every nonzero object
`E` of a slice `P φ` has its central charge `Z(v[E])` on the open ray through `exp (iπφ)`. The
nonzero objects of the slices are the semistable objects of the pre-stability condition.

The *mass* of an object `E` is `|Z(v[A₀])| + ⋯ + |Z(v[Aₙ₋₁])|`, summed over the
Harder–Narasimhan factors `Aᵢ` of `E` (Bridgeland, §5). By the uniqueness of Harder–Narasimhan
filtrations it can be computed from any one of them. It bounds `|Z(v[E])|`, with equality for
objects of a slice, it vanishes exactly on the zero objects, and it is invariant under isomorphisms
and shifts. Bridgeland's generalized metric on stability conditions compares the masses of each
nonzero object for two stability conditions (Bridgeland, Proposition 8.1).

## Main definitions

* `TauCeti.PreStabilityCondition v`: pre-stability conditions with respect to `v`.
* `TauCeti.PreStabilityCondition.mass`: the mass `σ.mass E` of an object.

## Main results

* `TauCeti.PreStabilityCondition.Z_ne_zero_of_mem`: the central charge of a nonzero object of a
  slice is nonzero.
* `TauCeti.PreStabilityCondition.Z_eq_norm_mul_exp_of_mem`: the central charge of an object of
  `P(φ)` is `|Z(v[E])| · exp (iπφ)`.
* `TauCeti.PreStabilityCondition.exp_mul_Z_of_mem`: for an object `E` of `P(ψ)`, the product
  `exp (-iπφ) · Z(v[E])` is `|Z(v[E])| · exp (iπ(ψ - φ))`.
* `TauCeti.PreStabilityCondition.im_Z_mul_exp_of_mem`,
  `TauCeti.PreStabilityCondition.im_Z_mul_exp_eq_sum`: rotated by `exp (-iπφ)`, the central charge
  of an object `E` of a slice `P θ` has imaginary part `|Z(v[E])| · sin (π (θ - φ))`, and that of
  any object is the sum of these over its Harder–Narasimhan factors.
* `TauCeti.PreStabilityCondition.mass_eq_sum_factor`: the mass is the sum of the norms of the
  central charges of the factors of any Harder–Narasimhan filtration of `E`.
* `TauCeti.PreStabilityCondition.norm_Z_le_mass`: `|Z(v[E])| ≤ σ.mass E`.
* `TauCeti.PreStabilityCondition.norm_map_le_mul_mass`: more generally, a bound
  `‖f(v[A])‖ ≤ K |Z(v[A])|` on the objects of the slices, for an additive map `f`, gives
  `‖f(v[E])‖ ≤ K · σ.mass E` for every object `E`.
* `TauCeti.PreStabilityCondition.mass_eq_norm_Z_of_mem`: for an object of a slice,
  `σ.mass E = |Z(v[E])|`.
* `TauCeti.PreStabilityCondition.mass_eq_zero_iff`, `TauCeti.PreStabilityCondition.mass_pos_iff`:
  the mass vanishes exactly on the zero objects.
* `TauCeti.PreStabilityCondition.mass_congr`, `TauCeti.PreStabilityCondition.mass_shift`: the mass
  is invariant under isomorphisms and shifts.
* `TauCeti.PreStabilityCondition.Z_comp_eq_iff_mass_eq`: two pre-stability conditions with the same
  slicing have the same central charges `Z(v[E])` exactly when they have the same masses.
* `TauCeti.PreStabilityCondition.le_mass_of_forall_le_norm_Z`: a lower bound for `|Z(v[A])|` on the
  nonzero objects `A` of the slices is a lower bound for the mass of every nonzero object.
* `TauCeti.PreStabilityCondition.cos_mul_mass_le_re_exp_mul_Z`: for an object `E` with all phases
  in `[t - η, t + η]`, where `η ≤ 1`, the real part of `exp (-iπt) · Z(v[E])` is at least
  `cos (πη) · σ.mass E`.
* `TauCeti.PreStabilityCondition.im_Z_mul_exp_nonneg_of_interval_Icc`: an object with all its phases
  in `[φ, φ + 1]` has `Im (Z(v[E]) · exp (-iπφ)) ≥ 0`.
* `TauCeti.PreStabilityCondition.im_Z_nonneg_of_interval_Icc`,
  `TauCeti.PreStabilityCondition.re_Z_nonpos_of_interval_Icc`,
  `TauCeti.PreStabilityCondition.re_Z_nonneg_of_interval_Icc`: the cases `φ = 0`, `1/2` and `-1/2`,
  that is, `Im Z(v[E]) ≥ 0`, `Re Z(v[E]) ≤ 0` and `Re Z(v[E]) ≥ 0` for phases in `[0, 1]`,
  `[1/2, 3/2]` and `[-1/2, 1/2]`.
* `TauCeti.PreStabilityCondition.isEmpty_zero_of_not_isZero`: a category with a nonzero object has
  no pre-stability condition with respect to the zero class map.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 5.1, the paragraph after Lemma 5.2, and Proposition 8.1.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Definition 2.2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2` (MIT licence), three files of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/`. In `Foundation/TopSlice.lean`,
  `charge_eq_real_mul_of_P` is followed by `TauCeti.PreStabilityCondition.Z_eq_norm_mul_exp_of_mem`
  and `factor_term` by `TauCeti.PreStabilityCondition.im_exp_mul_Z_of_mem`. In
  `Support/LocallyFinite.lean`, `sectorRe_of_semistable` is followed by
  `TauCeti.PreStabilityCondition.exp_mul_Z_of_mem` and
  `TauCeti.PreStabilityCondition.re_exp_mul_Z_of_mem`, and together with
  `sectorRe_of_intervalProp` by `TauCeti.PreStabilityCondition.cos_mul_mass_le_re_exp_mul_Z`. In
  `Metric/Distance/Separation.lean`, `charge_comp_eq_of_stabilityDist_eq_zero` is the counterpart
  of one direction of `TauCeti.PreStabilityCondition.Z_comp_eq_iff_mass_eq`.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ZeroObject

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]
  {Λ : Type*} [AddZero Λ]

variable (v : TriangulatedK0.{w} C →+ Λ) in
/-- A pre-stability condition with respect to the class map `v : K₀(C) →+ Λ` (Bridgeland,
Definition 5.1; Bayer, Definition 2.2): a slicing of `C` and a central charge `Z : Λ →+ ℂ` such
that every nonzero object `E` of the slice `P φ` has central charge `Z(v[E]) = m · exp (iπφ)` for
some real `m > 0`. -/
@[ext]
structure PreStabilityCondition where
  /-- The slicing, whose slices `P φ` are the semistable objects of phase `φ` together with the
  zero objects. -/
  slicing : Slicing C
  /-- The central charge. -/
  Z : Λ →+ ℂ
  mem_ray (φ : ℝ) (E : C) (hE : slicing.P φ E) (hE' : ¬ IsZero E) :
    ∃ m : ℝ, 0 < m ∧
      Z (v (TriangulatedK0.of E)) = (m : ℂ) * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)

namespace PreStabilityCondition

variable {v : TriangulatedK0.{w} C →+ Λ} (σ : PreStabilityCondition v) {E E' : C}

/-- The central charge of a nonzero object of a slice of a pre-stability condition is nonzero. -/
theorem Z_ne_zero_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) (hE' : ¬ IsZero E) :
    σ.Z (v (TriangulatedK0.of E)) ≠ 0 := by
  obtain ⟨m, hm, h⟩ := σ.mem_ray φ E hE hE'
  rw [h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Complex.exp_ne_zero _)

/-- The central charge of an object `E` of the slice `P(φ)` is `|Z(v[E])| · exp (iπφ)`, a zero
object included. -/
theorem Z_eq_norm_mul_exp_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) :
    σ.Z (v (TriangulatedK0.of E)) =
      ‖σ.Z (v (TriangulatedK0.of E))‖ * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I) := by
  by_cases hE' : IsZero E
  · simp [TriangulatedK0.of_eq_zero_of_isZero hE']
  obtain ⟨m, hm, h⟩ := σ.mem_ray φ E hE hE'
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hm.le]

/-- For an object `E` of the slice `P(ψ)`, a zero object included, the central charge `Z(v[E])`
rotated by `exp (-iπφ)` is `|Z(v[E])| · exp (iπ(ψ - φ))`. -/
theorem exp_mul_Z_of_mem {φ ψ : ℝ} (hE : σ.slicing.P ψ E) :
    Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I) * σ.Z (v (TriangulatedK0.of E)) =
      ‖σ.Z (v (TriangulatedK0.of E))‖ *
        Complex.exp (((Real.pi * (ψ - φ) : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [σ.Z_eq_norm_mul_exp_of_mem hE, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- For an object `E` of the slice `P(ψ)`, the central charge `Z(v[E])` rotated by `exp (-iπφ)`
has real part `|Z(v[E])| · cos (π(ψ - φ))`. -/
theorem re_exp_mul_Z_of_mem {φ ψ : ℝ} (hE : σ.slicing.P ψ E) :
    (Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I) * σ.Z (v (TriangulatedK0.of E))).re =
      ‖σ.Z (v (TriangulatedK0.of E))‖ * Real.cos (Real.pi * (ψ - φ)) := by
  rw [σ.exp_mul_Z_of_mem hE, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- For an object `E` of the slice `P(ψ)`, the central charge `Z(v[E])` rotated by `exp (-iπφ)`
has imaginary part `|Z(v[E])| · sin (π(ψ - φ))`. -/
theorem im_exp_mul_Z_of_mem {φ ψ : ℝ} (hE : σ.slicing.P ψ E) :
    (Complex.exp (((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I) * σ.Z (v (TriangulatedK0.of E))).im =
      ‖σ.Z (v (TriangulatedK0.of E))‖ * Real.sin (Real.pi * (ψ - φ)) := by
  rw [σ.exp_mul_Z_of_mem hE, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The central charge of an object `E` of a slice `P θ`, rotated by `exp (-iπφ)`, has imaginary
part `|Z(v[E])| · sin (π (θ - φ))`. -/
theorem im_Z_mul_exp_of_mem {θ : ℝ} (hE : σ.slicing.P θ E) (φ : ℝ) :
    (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im =
      ‖σ.Z (v (TriangulatedK0.of E))‖ * Real.sin (Real.pi * (θ - φ)) := by
  rw [mul_comm, σ.im_exp_mul_Z_of_mem hE]

/-- The central charge of an object of the slice `P φ`, rotated by `exp (-iπφ)`, is real. -/
theorem im_Z_mul_exp_eq_zero_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) :
    (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im = 0 := by
  rw [σ.im_Z_mul_exp_of_mem hE φ, sub_self, mul_zero, Real.sin_zero, mul_zero]

/-- The mass of an object `E` for a pre-stability condition `σ`: the sum of the norms
`|Z(v[Aᵢ])|` of the central charges of the Harder–Narasimhan factors `Aᵢ` of `E`
(Bridgeland, the paragraph after Lemma 5.2). It is `0` for a zero object, which has no factor. -/
noncomputable def mass (E : C) : ℝ :=
  ∑ i, ‖σ.Z (v (TriangulatedK0.of (σ.slicing.hnFactor E i)))‖

/-- The mass is the sum of the norms of the central charges of the Harder–Narasimhan factors
`σ.slicing.hnFactor E i`. -/
lemma mass_def (E : C) :
    σ.mass E = ∑ i, ‖σ.Z (v (TriangulatedK0.of (σ.slicing.hnFactor E i)))‖ :=
  (rfl)

/-- The mass of `E` is the sum of the norms of the central charges of the factors of any
Harder–Narasimhan filtration of `E` for the slicing of `σ`. -/
theorem mass_eq_sum_factor (F : HNFiltration σ.slicing.P E) :
    σ.mass E = ∑ i, ‖σ.Z (v (TriangulatedK0.of (F.factor i)))‖ := by
  have hn := σ.slicing.n_eq_n F (σ.slicing.hnFiltration E) (Iso.refl E)
  rw [mass_def]
  refine (Fintype.sum_equiv (finCongr hn) _ _ fun i ↦ ?_).symm
  obtain ⟨e⟩ := σ.slicing.nonempty_iso_hnFactor F (i := i) (j := finCongr hn i) (by simp)
  rw [TriangulatedK0.of_congr e]

/-- The central charge of `E`, rotated by `exp (-iπφ)`, has imaginary part the sum of the
`|Z(v[Aᵢ])| · sin (π (φᵢ - φ))` over the factors `Aᵢ` of phase `φᵢ` of a Harder–Narasimhan
filtration of `E`. -/
theorem im_Z_mul_exp_eq_sum (F : HNFiltration σ.slicing.P E) (φ : ℝ) :
    (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im =
      ∑ i, ‖σ.Z (v (TriangulatedK0.of (F.factor i)))‖ * Real.sin (Real.pi * (F.phase i - φ)) := by
  rw [F.map_map_of_eq_sum_factor σ.Z v, Finset.sum_mul, Complex.im_sum]
  exact Finset.sum_congr rfl fun i _ ↦ σ.im_Z_mul_exp_of_mem (F.mem_factor i) φ

/-- Isomorphic objects have the same mass. -/
theorem mass_congr (e : E ≅ E') : σ.mass E = σ.mass E' :=
  (σ.mass_eq_sum_factor (σ.slicing.hnFiltration E)).trans
    (σ.mass_eq_sum_factor ((σ.slicing.hnFiltration E).ofIso e)).symm

/-- The mass is nonnegative. -/
@[simp]
theorem mass_nonneg (E : C) : 0 ≤ σ.mass E := by
  rw [mass_def]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- A zero object has mass `0`. -/
@[simp]
theorem mass_eq_zero_of_isZero (hE : IsZero E) : σ.mass E = 0 := by
  rw [σ.mass_eq_sum_factor (HNFiltration.ofIsZero hE)]
  exact Finset.sum_eq_zero fun i _ ↦ (i.cast (HNFiltration.ofIsZero_n hE)).elim0

/-- The zero object has mass `0`. -/
@[simp]
theorem mass_zero : σ.mass (0 : C) = 0 :=
  σ.mass_eq_zero_of_isZero (isZero_zero C)

/-- The mass is positive exactly on the nonzero objects. -/
@[simp]
theorem mass_pos_iff : 0 < σ.mass E ↔ ¬ IsZero E := by
  refine ⟨fun h hE ↦ h.ne' (σ.mass_eq_zero_of_isZero hE), fun hE ↦ ?_⟩
  have := NeZero.of_pos ((σ.slicing.hnFiltration E).n_pos hE)
  rw [mass_def]
  exact Finset.sum_pos (fun i _ ↦ norm_pos_iff.2 (σ.Z_ne_zero_of_mem (σ.slicing.mem_hnFactor i)
    (σ.slicing.not_isZero_hnFactor i))) Finset.univ_nonempty

/-- **The mass vanishes exactly on the zero objects.** -/
@[simp]
theorem mass_eq_zero_iff : σ.mass E = 0 ↔ IsZero E := by
  rw [← not_iff_not, ← σ.mass_pos_iff, (σ.mass_nonneg E).lt_iff_ne', ne_eq]

/-- A bound `‖f(v[A])‖ ≤ K |Z(v[A])|` on the objects `A` of the slices, for an additive map `f` from
`Λ` to a seminormed group, gives `‖f(v[E])‖ ≤ K · σ.mass E` for every object `E`. -/
theorem norm_map_le_mul_mass {V : Type*} [SeminormedAddCommGroup V] (f : Λ →+ V) {K : ℝ}
    (h : ∀ {φ : ℝ} {A : C}, σ.slicing.P φ A →
      ‖f (v (TriangulatedK0.of A))‖ ≤ K * ‖σ.Z (v (TriangulatedK0.of A))‖) (E : C) :
    ‖f (v (TriangulatedK0.of E))‖ ≤ K * σ.mass E := by
  let F := σ.slicing.hnFiltration E
  rw [F.map_map_of_eq_sum_factor f v, σ.mass_eq_sum_factor F, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ ↦ h (F.mem_factor i)

/-- **The mass bounds the central charge** (Bridgeland, the paragraph after Lemma 5.2):
`|Z(v[E])| ≤ σ.mass E`. -/
theorem norm_Z_le_mass (E : C) : ‖σ.Z (v (TriangulatedK0.of E))‖ ≤ σ.mass E := by
  simpa using σ.norm_map_le_mul_mass σ.Z (K := 1) (fun _ ↦ by simp) E

/-- The mass of an object of a slice `σ.slicing.P φ` is the norm of its central charge. -/
theorem mass_eq_norm_Z_of_mem {φ : ℝ} (hE : σ.slicing.P φ E) :
    σ.mass E = ‖σ.Z (v (TriangulatedK0.of E))‖ := by
  by_cases hE' : IsZero E
  · simp [hE']
  · rw [σ.mass_eq_sum_factor (HNFiltration.single hE hE')]
    simp

/-- An object and its shift by any integer have the same mass. -/
@[simp]
theorem mass_shift (E : C) (n : ℤ) : σ.mass (E⟦n⟧) = σ.mass E := by
  have hn := σ.slicing.hnFiltration_n_shift (E := E) n
  rw [mass_def, mass_def]
  refine Fintype.sum_equiv (finCongr hn) _ _ fun i ↦ ?_
  obtain ⟨e⟩ := σ.slicing.nonempty_iso_hnFactor_shift n (i := finCongr hn i) (j := i) (by simp)
  rw [TriangulatedK0.of_congr e, σ.Z.map_map_triangulatedK0_of_shift, ← Units.smul_def,
    norm_units_zsmul]

/-- Two pre-stability conditions with the same slicing have the same central charge at the class of
every object exactly when every object has the same mass for both. -/
theorem Z_comp_eq_iff_mass_eq {τ : PreStabilityCondition v} (h : σ.slicing = τ.slicing) :
    σ.Z.comp v = τ.Z.comp v ↔ ∀ E : C, σ.mass E = τ.mass E := by
  refine ⟨fun hZ E ↦ ?_, fun hm ↦ ?_⟩
  · rw [mass_def, mass_def, h]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg norm (DFunLike.congr_fun hZ _)
  · -- The classes of the objects of the slices generate `K₀`.
    refine AddMonoidHom.eq_of_eqOn_denseM σ.slicing.mclosure_semistable_eq_top ?_
    rintro _ ⟨φ, A, hσ, -, rfl⟩
    have hτ : τ.slicing.P φ A := by rwa [← h]
    simp only [AddMonoidHom.comp_apply]
    rw [σ.Z_eq_norm_mul_exp_of_mem hσ, τ.Z_eq_norm_mul_exp_of_mem hτ,
      ← σ.mass_eq_norm_Z_of_mem hσ, ← τ.mass_eq_norm_Z_of_mem hτ, hm]

/-- A lower bound for `|Z(v[A])|` on the nonzero objects `A` of the slices is a lower bound for the
mass of every nonzero object. -/
theorem le_mass_of_forall_le_norm_Z {c : ℝ}
    (h : ∀ {φ : ℝ} {A : C}, σ.slicing.P φ A → ¬ IsZero A → c ≤ ‖σ.Z (v (TriangulatedK0.of A))‖)
    (hE : ¬ IsZero E) : c ≤ σ.mass E := by
  let F := σ.slicing.hnFiltration E
  have := NeZero.of_pos (F.n_pos hE)
  rw [σ.mass_eq_sum_factor F]
  exact (h (F.mem_factor 0) (F.not_isZero_factor 0)).trans
    (Finset.single_le_sum (f := fun i ↦ ‖σ.Z (v (TriangulatedK0.of (F.factor i)))‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ 0))

/-- **The mass in a sector.** For an object `E` with all phases in `[t - η, t + η]`, where `η ≤ 1`,
the central charge `Z(v[E])` rotated by `exp (-iπt)` has real part at least
`cos (πη) · σ.mass E`. -/
theorem cos_mul_mass_le_re_exp_mul_Z {t η : ℝ} (hη : η ≤ 1)
    (hE : σ.slicing.interval (Set.Icc (t - η) (t + η)) E) :
    Real.cos (Real.pi * η) * σ.mass E ≤
      (Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) *
        σ.Z (v (TriangulatedK0.of E))).re := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 hE
  rw [σ.mass_eq_sum_factor F, F.map_map_of_eq_sum_factor, Finset.mul_sum, Finset.mul_sum,
    Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [σ.re_exp_mul_Z_of_mem (F.mem_factor i), mul_comm, ← Real.cos_abs (Real.pi * (_ - _)),
    abs_mul, abs_of_nonneg Real.pi_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_nonneg (abs_nonneg _)) (mul_le_of_le_one_right Real.pi_nonneg hη)
    (mul_le_mul_of_nonneg_left ((abs_sub_comm _ t).trans_le (Set.mem_Icc_iff_abs_le.2 (hF i)))
      Real.pi_nonneg)) (norm_nonneg _)

/-- An object all of whose phases lie in `[φ, φ + 1]` has central charge on or to the left of the
line through `exp (iπφ)`: `Im (Z(v[E]) · exp (-iπφ)) ≥ 0`. -/
theorem im_Z_mul_exp_nonneg_of_interval_Icc {φ : ℝ}
    (h : σ.slicing.interval (Set.Icc φ (φ + 1)) E) :
    0 ≤ (σ.Z (v (TriangulatedK0.of E)) * Complex.exp ((-(Real.pi * φ) : ℝ) * Complex.I)).im := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 h
  rw [σ.im_Z_mul_exp_eq_sum F]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg (sub_nonneg.2 (hF i).1))
      (mul_le_of_le_one_right Real.pi_nonneg (sub_le_iff_le_add'.2 (hF i).2)))

/-- An object with phases in `[0, 1]` has central charge with nonnegative imaginary part. -/
theorem im_Z_nonneg_of_interval_Icc (hE : σ.slicing.interval (Set.Icc 0 1) E) :
    0 ≤ (σ.Z (v (TriangulatedK0.of E))).im := by
  simpa using σ.im_Z_mul_exp_nonneg_of_interval_Icc (φ := 0) (by simpa using hE)

/-- An object with phases in `[1/2, 3/2]` has central charge with nonpositive real part. -/
theorem re_Z_nonpos_of_interval_Icc (hE : σ.slicing.interval (Set.Icc (1 / 2) (3 / 2)) E) :
    (σ.Z (v (TriangulatedK0.of E))).re ≤ 0 := by
  simpa [Complex.exp_neg, ← div_eq_mul_inv, Complex.exp_pi_div_two_mul_I] using
    σ.im_Z_mul_exp_nonneg_of_interval_Icc (φ := 1 / 2) (by convert hE using 3; norm_num)

/-- An object with phases in `[-1/2, 1/2]` has central charge with nonnegative real part. -/
theorem re_Z_nonneg_of_interval_Icc (hE : σ.slicing.interval (Set.Icc (-(1 / 2)) (1 / 2)) E) :
    0 ≤ (σ.Z (v (TriangulatedK0.of E))).re := by
  simpa [← div_eq_mul_inv, Complex.exp_pi_div_two_mul_I] using
    σ.im_Z_mul_exp_nonneg_of_interval_Icc (φ := -(1 / 2)) (by convert hE using 3; norm_num)

end PreStabilityCondition

/-- A category with a nonzero object has no pre-stability condition with respect to the zero class
map `0 : K₀(C) →+ M`. -/
theorem PreStabilityCondition.isEmpty_zero_of_not_isZero {M : Type*} [AddZeroClass M] {E : C}
    (hE : ¬ IsZero E) : IsEmpty (PreStabilityCondition (0 : TriangulatedK0.{w} C →+ M)) :=
  ⟨fun σ ↦ (σ.mass_pos_iff.2 hE).ne' (by simp [PreStabilityCondition.mass_def])⟩

end TauCeti
