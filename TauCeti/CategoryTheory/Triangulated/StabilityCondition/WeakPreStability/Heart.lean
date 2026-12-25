/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.WeakStabilityFunction.HNFiltration
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Heart
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.WeakPreStability
public import TauCeti.CategoryTheory.Triangulated.TStructure.SemistableSlicing
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.CategoryTheory.Triangulated.Slicing.GrothendieckGroup
import TauCeti.CategoryTheory.Triangulated.Slicing.SubobjectPhases

/-!
# Weak pre-stability conditions and hearts

Let `C` be an essentially small triangulated category and `v : K₀(C) →+ Λ` a class map. Weak
pre-stability conditions with respect to `v` correspond to pairs of a bounded t-structure `t` on
`C`, with heart `A`, and an additive map `Z : Λ →+ ℂ` whose composite with `K₀(A) → K₀(C)` and `v`
is a weak stability function on `A` with the Harder–Narasimhan property (BLMNPS, Lemma 14.4):
`TauCeti.WeakPreStabilityCondition.equivWeakHeartPair`. The slicing of a pair is that of
Piyaratne–Toda, §2.1. When no nonzero object has charge zero, this is Bridgeland's description of
pre-stability conditions (Bridgeland, Proposition 5.3). The pair records `Z` on `Λ`, and not only
the weak stability function on `A`, which does not determine `Z` outside the image of `v`.

A weak pre-stability condition `σ = (P, Z)` is sent to the t-structure of its slicing at `0`, with
heart `A = P((0, 1])`, and to `Z`. For `φ ∈ (0, 1]` the nonzero objects of `P(φ)` are the semistable
objects of `A` of phase `φ`, so the filtrations of the objects of `A` in `C` are Harder–Narasimhan
filtrations in `A`. A nonzero object of `P((0, φ])` with `φ < 1` has nonzero central charge, of
argument at most `πφ` (`TauCeti.WeakPreStabilityCondition.arg_Z_mem_Ioc_of_interval`); in `P(1)`
the central charge can vanish.

In the other direction, a pair `(t, Z)` is sent to `Z` and to the slicing
`CategoryTheory.Triangulated.TStructure.semistableSlicing` of the bounded t-structure `t`, for the
semistable objects of `A` and their phases. This slicing has t-structure `t` at `0`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.weakStabilityFunction`: the weak stability function on
  the heart of a t-structure given by an additive map `K₀(C) →+ ℂ`.
* `TauCeti.WeakPreStabilityCondition.heartWeakStabilityFunction`: the weak stability function of a
  weak pre-stability condition on its heart `P((0, 1])`.
* `TauCeti.WeakHeartPair v`: the pairs of a bounded t-structure and an additive map `Λ →+ ℂ` giving
  a weak stability function with the Harder–Narasimhan property on the heart.
* `TauCeti.WeakHeartPair.slicing`: the slicing of such a pair.
* `TauCeti.WeakPreStabilityCondition.toWeakHeartPair`,
  `TauCeti.WeakHeartPair.toWeakPreStabilityCondition`: the two constructions.
* `TauCeti.WeakPreStabilityCondition.equivWeakHeartPair`: the equivalence they form.

## Main results

* `TauCeti.WeakHeartPair.tStructure_slicing`,
  `TauCeti.WeakPreStabilityCondition.toWeakHeartPair_slicing`: the two constructions are inverse to
  each other on t-structures and on slicings.
* `TauCeti.WeakPreStabilityCondition.slicing_P_eq_semistableSlice`: the slices of `σ` are those
  given by the semistable objects of its heart and their phases.
* `TauCeti.WeakPreStabilityCondition.isSemistable_and_slope_eq_iff`: the semistable objects of the
  heart of slope `μ` are the nonzero objects of `P(φ(μ))`;
  `TauCeti.WeakPreStabilityCondition.isSemistable_and_phase_eq_iff` states this for phases.
* `TauCeti.WeakPreStabilityCondition.hasHNProperty_heartWeakStabilityFunction`: the weak stability
  function on the heart has the Harder–Narasimhan property.
* `TauCeti.WeakPreStabilityCondition.zeroCharge_heartWeakStabilityFunction_iff`,
  `TauCeti.WeakPreStabilityCondition.zeroCharge_iff_heart`: the zero-charge part `A⁰(σ)`, defined
  in `P(1)`, consists of the objects of the heart of charge zero.

## References

* Arend Bayer, Martí Lahoz, Emanuele Macrì, Howard Nuer, Alexander Perry and Paolo Stellari,
  *Stability conditions in families*, Publ. Math. IHÉS 133 (2021), Lemma 14.4, stated there without
  proof.
* Dulip Piyaratne and Yukinobu Toda, *Moduli of Bridgeland semistable objects on 3-folds and
  Donaldson–Thomas invariants*, J. reine angew. Math. 747 (2019), §2.1.
* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Proposition 5.3.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2` (MIT licence), two files of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/`. In `Heart/Equivalence.lean`,
  `weakStabilityFunctionOnHeart` is followed by
  `TauCeti.WeakPreStabilityCondition.heartWeakStabilityFunction`,
  `charge_mem_upperHalfPlane_and_arg_le_phiPlus` by
  `TauCeti.WeakPreStabilityCondition.arg_Z_mem_Ioc_of_interval`,
  `weakStabilityFunctionOnHeart_isSemistable_iff` by
  `TauCeti.WeakPreStabilityCondition.isSemistable_and_phase_eq_iff`, and
  `weakStabilityFunctionOnHeart_zeroCharge_iff` by
  `TauCeti.WeakPreStabilityCondition.zeroCharge_heartWeakStabilityFunction_iff`. In
  `Basic/ChargeRay.lean`, `WeakStabilityFunction.ambientPhasePredicate_charge_ray` is the ray
  condition for the slicing of a pair. The statements and proofs here are redone on Tau Ceti's
  slicings and filtrations.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated Set

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

namespace CategoryTheory.Triangulated.TStructure

open TauCeti

variable [IsTriangulated C] (t : TStructure C) (W : TriangulatedK0.{w} C →+ ℂ)
  (hW : ∀ X, t.heart X → W (TriangulatedK0.of X) ≠ 0 → 0 < (W (TriangulatedK0.of X)).arg)

/-- The weak stability function on the heart of a t-structure `t` given by an additive map
`W : K₀(C) →+ ℂ` whose value at each object of the heart is zero or has positive argument: its
central charge is the composite of `W` with the map `K₀(A) →+ K₀(C)` induced by the inclusion of the
heart `A`. -/
noncomputable def weakStabilityFunction : WeakStabilityFunction.{w} t.heart.FullSubcategory where
  centralCharge := W.comp t.heartToTriangulatedK0
  arg_pos X hX := by
    rw [AddMonoidHom.comp_apply, heartToTriangulatedK0_of] at hX ⊢
    exact hW _ X.property hX

/-- The central charge of `t.weakStabilityFunction W hW` is the composite of `W` with the map
`K₀(A) →+ K₀(C)`. -/
lemma weakStabilityFunction_centralCharge :
    (t.weakStabilityFunction W hW).centralCharge = W.comp t.heartToTriangulatedK0 :=
  (rfl)

/-- The central charge of an object `X` of the heart for `t.weakStabilityFunction W hW` is the
value of `W` at the class of `X` in `K₀(C)`. -/
@[simp]
lemma weakStabilityFunction_centralCharge_of (X : t.heart.FullSubcategory) :
    (t.weakStabilityFunction W hW).centralCharge (AbelianK0.of X) =
      W (TriangulatedK0.of X.obj) := by
  rw [weakStabilityFunction_centralCharge, AddMonoidHom.comp_apply, heartToTriangulatedK0_of]

end CategoryTheory.Triangulated.TStructure

namespace TauCeti

variable {Λ : Type*} [AddZero Λ] {v : TriangulatedK0.{w} C →+ Λ}

namespace WeakPreStabilityCondition

variable (σ : WeakPreStabilityCondition v) {E : C}

/-! ### Central charges of objects with phases in `(0, 1]` -/

/-- For `φ ∈ (-1, 1]`, the central charge of an object of the slice `P(φ)` is zero or has argument
`πφ`. -/
theorem arg_Z_of_mem {φ : ℝ} (hφ : φ ∈ Ioc (-1) 1) (hE : σ.slicing.P φ E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) ≠ 0) :
    (σ.Z (v (TriangulatedK0.of E))).arg = Real.pi * φ := by
  rw [σ.Z_eq_norm_mul_exp_of_mem hE, Complex.arg_ofReal_mul (norm_pos_iff.2 hZ),
    Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> nlinarith [hφ.1, hφ.2, Real.pi_pos]

/-- The central charge of an object with phases in `(0, 1]` is zero or has positive argument. -/
theorem arg_Z_pos_of_interval (hE : σ.slicing.interval (Ioc 0 1) E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) ≠ 0) : 0 < (σ.Z (v (TriangulatedK0.of E))).arg := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 hE
  revert hZ
  rw [F.map_map_of_eq_sum_factor σ.Z v]
  refine Finset.sum_induction _ (fun z : ℂ ↦ z ≠ 0 → 0 < z.arg) (fun z w hz hw h ↦ ?_)
    (fun h ↦ absurd rfl h) fun i _ hi ↦ ?_
  · rcases eq_or_ne z 0 with rfl | hz₀
    · simpa using hw (by simpa using h)
    rcases eq_or_ne w 0 with rfl | hw₀
    · simpa using hz hz₀
    exact Complex.arg_add_pos (hz hz₀) (hw hw₀)
  · rw [σ.arg_Z_of_mem ⟨by linarith [(hF i).1], (hF i).2⟩ (F.mem_factor i) hi]
    exact mul_pos Real.pi_pos (hF i).1

/-- For `φ < 1`, the central charge of a nonzero object with phases in `(0, φ]` has argument in
`(0, πφ]`; in particular it is not zero. -/
theorem arg_Z_mem_Ioc_of_interval {φ : ℝ} (hφ : φ < 1) (hE : σ.slicing.interval (Ioc 0 φ) E)
    (hE' : ¬ IsZero E) : (σ.Z (v (TriangulatedK0.of E))).arg ∈ Ioc 0 (Real.pi * φ) := by
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 hE
  have := NeZero.of_pos (F.n_pos hE')
  rw [F.map_map_of_eq_sum_factor σ.Z v]
  refine Finset.sum_induction_nonempty _ (fun z : ℂ ↦ z.arg ∈ Ioc 0 (Real.pi * φ))
    (fun z w hz hw ↦ ⟨Complex.arg_add_pos hz.1 hw.1,
      (Complex.arg_add_le_max hz.1.le hw.1.le).trans (max_le hz.2 hw.2)⟩) Finset.univ_nonempty
    fun i _ ↦ ?_
  obtain ⟨hi₀, hi⟩ := hF i
  -- the phase of a factor lies in `(0, 1)`, so it is not an integer
  rw [σ.arg_Z_of_mem ⟨by linarith, hi.trans hφ.le⟩ (F.mem_factor i)
    (σ.Z_ne_zero_of_mem (F.mem_factor i) (F.not_isZero_factor i) fun n hn ↦ ?_)]
  · exact ⟨mul_pos Real.pi_pos hi₀, by gcongr⟩
  · rw [hn] at hi₀ hi
    have h₀ : 0 < n := by exact_mod_cast hi₀
    have h₁ : n < 1 := by exact_mod_cast hi.trans_lt hφ
    omega

variable [IsTriangulated C]

/-! ### The weak stability function on the heart -/

/-- The central charge of an object of the heart `P((0, 1])` is zero or has positive argument. -/
theorem arg_Z_pos_of_heart (hE : (σ.slicing.tStructure 0).heart E)
    (hZ : σ.Z (v (TriangulatedK0.of E)) ≠ 0) : 0 < (σ.Z (v (TriangulatedK0.of E))).arg :=
  σ.arg_Z_pos_of_interval (by simpa using hE) hZ

/-- The weak stability function of a weak pre-stability condition on its heart `P((0, 1])`, with
central charge `[X] ↦ Z(v[X])` (BLMNPS, Lemma 14.4). -/
noncomputable def heartWeakStabilityFunction :
    WeakStabilityFunction.{w} (σ.slicing.tStructure 0).heart.FullSubcategory :=
  (σ.slicing.tStructure 0).weakStabilityFunction (σ.Z.comp v) fun _ ↦ σ.arg_Z_pos_of_heart

/-- `σ.heartWeakStabilityFunction` is the weak stability function given by `Z ∘ v` on the heart of
the t-structure of the slicing at `0`. -/
lemma heartWeakStabilityFunction_def :
    σ.heartWeakStabilityFunction = (σ.slicing.tStructure 0).weakStabilityFunction (σ.Z.comp v)
      fun _ ↦ σ.arg_Z_pos_of_heart :=
  (rfl)

variable (X : (σ.slicing.tStructure 0).heart.FullSubcategory)

/-- The central charge of an object `X` of the heart is `Z(v[X])`. -/
@[simp]
lemma heartWeakStabilityFunction_centralCharge_of :
    σ.heartWeakStabilityFunction.centralCharge (AbelianK0.of X) =
      σ.Z (v (TriangulatedK0.of X.obj)) := by
  rw [heartWeakStabilityFunction_def, TStructure.weakStabilityFunction_centralCharge_of,
    AddMonoidHom.comp_apply]

variable {X}

/-- The phase of a slice that contains a nonzero object of the heart lies in `(0, 1]`. -/
private lemma mem_Ioc_of_mem {φ : ℝ} (hX : σ.slicing.P φ X.obj) (hX' : ¬ IsZero X.obj) :
    φ ∈ Ioc (0 : ℝ) 1 := by
  have h := (σ.slicing.phiMinus_mem_and_phiPlus_mem hX' (σ.slicing.interval_Ioc_obj X)).2
  rwa [σ.slicing.phiPlus_eq_of_mem hX' hX, zero_add] at h

/-- A nonzero object of the heart that lies in the slice `P(φ)` has phase `φ` for the weak stability
function on the heart. -/
theorem phase_heartWeakStabilityFunction_of_mem {φ : ℝ} (hX : σ.slicing.P φ X.obj)
    (hX' : ¬ IsZero X.obj) : σ.heartWeakStabilityFunction.phase X = φ := by
  have hφ := σ.mem_Ioc_of_mem hX hX'
  by_cases hZ : σ.Z (v (TriangulatedK0.of X.obj)) = 0
  · obtain ⟨n, rfl⟩ := σ.exists_eq_intCast_of_Z_eq_zero hX hX' hZ
    have h₀ : 0 < n := by exact_mod_cast hφ.1
    have h₁ : n ≤ 1 := by exact_mod_cast hφ.2
    obtain rfl : n = 1 := by omega
    rw [WeakStabilityFunction.phase_eq_one_of_zeroCharge _ (by simpa using hZ), Int.cast_one]
  · rw [WeakStabilityFunction.phase_eq_arg_div_pi _ (by simpa using hZ),
      heartWeakStabilityFunction_centralCharge_of,
      σ.arg_Z_of_mem ⟨by linarith [hφ.1], hφ.2⟩ hX hZ, mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- A nonzero object of the heart that lies in a slice is semistable for the weak stability function
on the heart. -/
theorem isSemistable_heartWeakStabilityFunction_of_mem {φ : ℝ} (hX : σ.slicing.P φ X.obj)
    (hX' : ¬ IsZero X.obj) : σ.heartWeakStabilityFunction.IsSemistable X := by
  refine WeakStabilityFunction.isSemistable_iff.2
    ⟨mt (ObjectProperty.ι _).map_isZero hX', fun Y i _ hY ↦ ?_⟩
  rw [← WeakStabilityFunction.phase_le_phase_iff,
    σ.phase_heartWeakStabilityFunction_of_mem hX hX']
  rcases (σ.mem_Ioc_of_mem hX hX').2.eq_or_lt with rfl | hφ'
  · exact (WeakStabilityFunction.phase_mem_Ioc _ Y).2
  -- the phases of the subobject `Y` lie in `(0, φ]`
  have hY' : ¬ IsZero Y.obj := mt (ObjectProperty.ι _).isZero_of_isZero_obj hY
  have h := (σ.slicing.phiPlus_le_phiPlus_of_mono i hY).trans_eq
    (σ.slicing.phiPlus_eq_of_mem hX' hX)
  have hYI := ((σ.slicing.interval_Ioc_iff hY').1 (σ.slicing.interval_Ioc_obj Y)).1
  have hZ := σ.arg_Z_mem_Ioc_of_interval hφ' ((σ.slicing.interval_Ioc_iff hY').2 ⟨hYI, h⟩) hY'
  rw [WeakStabilityFunction.phase_eq_arg_div_pi _ fun h₀ ↦ hZ.1.ne' (by
      rw [← heartWeakStabilityFunction_centralCharge_of, h₀, Complex.arg_zero]),
    heartWeakStabilityFunction_centralCharge_of, div_le_iff₀' Real.pi_pos]
  exact hZ.2

/-- The weak stability function of a weak pre-stability condition on its heart has the
Harder–Narasimhan property (BLMNPS, Lemma 14.4): the filtration of an object of the heart in `C` is
one in the heart. -/
theorem hasHNProperty_heartWeakStabilityFunction :
    σ.heartWeakStabilityFunction.HasHNProperty := by
  refine (WeakStabilityFunction.hasHNProperty_phase_iff _).1 ⟨fun E ↦ ?_⟩
  obtain ⟨F, hF⟩ := σ.slicing.interval_iff.1 (σ.slicing.interval_Ioc_obj E)
  rw [zero_add] at hF
  -- for the heart structure `hasHeartFullSubcategory`, `ιHeart` is `heart.ι` by definition
  let := (σ.slicing.tStructure 0).hasHeartFullSubcategory
  obtain ⟨G, -⟩ := (σ.slicing.tStructure 0).exists_abelianHNFiltration
    (ObjectProperty.HomVanishing.phase_eq_of_iso σ.heartWeakStabilityFunction.phase) F fun i ↦
      have h := F.mem_factor i
      have h' := F.not_isZero_factor i
      ⟨⟨F.factor i, σ.slicing.P_le_heart_tStructure 0 (by simpa using hF i) _ h⟩,
        σ.isSemistable_heartWeakStabilityFunction_of_mem h h',
        σ.phase_heartWeakStabilityFunction_of_mem h h', ⟨Iso.refl _⟩⟩
  exact ⟨G⟩

/-- The slices of `σ` are the slices given by the semistable objects of the heart `P((0, 1])` and
their phases. -/
theorem slicing_P_eq_semistableSlice : σ.slicing.P =
    (σ.slicing.tStructure 0).semistableSlice σ.heartWeakStabilityFunction.IsSemistable
      σ.heartWeakStabilityFunction.phase := by
  rw [← (σ.slicing.tStructure 0).semistableSlicing_P (σ.slicing.bounded_tStructure 0)
    (fun X _ _ ↦ σ.heartWeakStabilityFunction.phase_mem_Ioc X)
    (σ.heartWeakStabilityFunction.hasHNProperty_phase_iff.2
      σ.hasHNProperty_heartWeakStabilityFunction)]
  refine congrArg Slicing.P (Slicing.eq_of_P_le 0 fun φ hφ X hX ↦ ?_)
  rw [TStructure.semistableSlicing_P]
  by_cases hX' : IsZero X
  · exact ObjectProperty.prop_of_isZero _ hX'
  have hX₀ := σ.slicing.P_le_heart_tStructure 0 (by simpa using hφ) _ hX
  rw [← σ.phase_heartWeakStabilityFunction_of_mem (X := ⟨X, hX₀⟩) hX hX']
  exact TStructure.semistableSlice_phase _ (X := ⟨X, hX₀⟩)
    (σ.isSemistable_heartWeakStabilityFunction_of_mem hX hX')

end WeakPreStabilityCondition

/-! ### Pairs of a bounded t-structure and a central charge -/

variable [IsTriangulated C]

variable (v) in
/-- A bounded t-structure `t` on `C` with an additive map `Z : Λ →+ ℂ` whose composite with the
class map `v` is a weak stability function on the heart of `t` with the Harder–Narasimhan property
(BLMNPS, Lemma 14.4). -/
@[ext]
structure WeakHeartPair where
  /-- The t-structure. -/
  t : TStructure C
  /-- The t-structure is bounded. -/
  bounded (X : C) : t.bounded X
  /-- The central charge. -/
  Z : Λ →+ ℂ
  /-- Every object of the heart has central charge zero or of positive argument. -/
  arg_pos (X : C) : t.heart X → Z (v (TriangulatedK0.of X)) ≠ 0 →
    0 < (Z (v (TriangulatedK0.of X))).arg
  /-- The weak stability function on the heart has the Harder–Narasimhan property. -/
  hasHNProperty : (t.weakStabilityFunction (Z.comp v) arg_pos).HasHNProperty

namespace WeakHeartPair

variable (p : WeakHeartPair v)

/-- The weak stability function on the heart of the t-structure of a pair. -/
noncomputable abbrev weakStabilityFunction : WeakStabilityFunction.{w} p.t.heart.FullSubcategory :=
  p.t.weakStabilityFunction (p.Z.comp v) p.arg_pos

/-- The slicing of a pair: the slices of phases in `(0, 1]` are made of the zero objects and of the
semistable objects of the heart of the given phase, and the other slices are their shifts. -/
noncomputable def slicing : Slicing C :=
  p.t.semistableSlicing (P := p.weakStabilityFunction.IsSemistable)
    (φ := p.weakStabilityFunction.phase) p.bounded
    (fun X _ _ ↦ p.weakStabilityFunction.phase_mem_Ioc X)
    (p.weakStabilityFunction.hasHNProperty_phase_iff.2 p.hasHNProperty)

/-- The slicing of a pair is the slicing of its bounded t-structure for the semistable objects of
the heart and their phases. -/
lemma slicing_def : p.slicing =
    p.t.semistableSlicing (P := p.weakStabilityFunction.IsSemistable)
      (φ := p.weakStabilityFunction.phase) p.bounded
      (fun X _ _ ↦ p.weakStabilityFunction.phase_mem_Ioc X)
      (p.weakStabilityFunction.hasHNProperty_phase_iff.2 p.hasHNProperty) :=
  (rfl)

/-- The slices of the slicing of a pair are the slices given by the semistable objects of the heart
and their phases. -/
@[simp]
lemma slicing_P : p.slicing.P =
    p.t.semistableSlice p.weakStabilityFunction.IsSemistable p.weakStabilityFunction.phase :=
  p.t.semistableSlicing_P _ _ _

/-- The t-structure at `0` of the slicing of a pair is the t-structure of the pair. -/
@[simp]
lemma tStructure_slicing : p.slicing.tStructure 0 = p.t :=
  p.t.tStructure_semistableSlicing _ _ _

/-- The ray condition for the slicing of a pair. A nonzero object `E` of the slice of phase `ψ` has
a shift by some `n` that is semistable of phase `ψ + n` in the heart, with central charge
`(-1)ⁿ Z(v[E])`. -/
private lemma mem_ray {ψ : ℝ} {E : C} (hE : p.slicing.P ψ E) (hE' : ¬ IsZero E) :
    ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → ∃ n : ℤ, ψ = n) ∧
      p.Z (v (TriangulatedK0.of E)) =
        (m : ℂ) * Complex.exp (((Real.pi * ψ : ℝ) : ℂ) * Complex.I) := by
  rw [slicing_P, TStructure.semistableSlice_iff_of_not_isZero _ _ _ _ hE'] at hE
  obtain ⟨n, Y, -, -, hn, ⟨e⟩⟩ := hE
  have hZ : p.weakStabilityFunction.centralCharge (AbelianK0.of Y) =
      (n.negOnePow : ℤ) • p.Z (v (TriangulatedK0.of E)) := by
    rw [TStructure.weakStabilityFunction_centralCharge_of, AddMonoidHom.comp_apply,
      ← TriangulatedK0.of_congr e, p.Z.map_map_triangulatedK0_of_shift]
  refine ⟨‖p.Z (v (TriangulatedK0.of E))‖, norm_nonneg _, fun h₀ ↦ ⟨1 - n, ?_⟩, ?_⟩
  · -- an object of charge zero has phase `1`
    rw [p.weakStabilityFunction.phase_eq_one_of_zeroCharge
      (by rw [WeakStabilityFunction.zeroCharge_def, hZ, norm_eq_zero.1 h₀, smul_zero])] at hn
    push_cast
    linarith
  · -- both sides are multiplied by `(-1)ⁿ` when `E` is replaced by its shift by `n`
    have h := p.weakStabilityFunction.centralCharge_eq_norm_mul_exp Y
    rw [hn, show (((Real.pi * (ψ + n) : ℝ) : ℂ) * Complex.I) =
      ((Real.pi * ψ : ℝ) : ℂ) * Complex.I + n • (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_antiperiodic.add_zsmul_eq, hZ] at h
    rcases Int.units_eq_one_or n.negOnePow with hs | hs <;> simpa [hs] using h

/-- The weak pre-stability condition of a pair (BLMNPS, Lemma 14.4): the slicing of the bounded
heart for the semistable objects of its weak stability function, with the same central charge. -/
noncomputable def toWeakPreStabilityCondition : WeakPreStabilityCondition v where
  slicing := p.slicing
  Z := p.Z
  mem_ray _ _ := p.mem_ray

/-- The slicing of the weak pre-stability condition of a pair is the slicing of the pair. -/
@[simp]
lemma toWeakPreStabilityCondition_slicing : p.toWeakPreStabilityCondition.slicing = p.slicing :=
  (rfl)

/-- The central charge of the weak pre-stability condition of a pair is that of the pair. -/
@[simp]
lemma toWeakPreStabilityCondition_Z : p.toWeakPreStabilityCondition.Z = p.Z :=
  (rfl)

end WeakHeartPair

namespace WeakPreStabilityCondition

variable (σ : WeakPreStabilityCondition v)

/-- The pair of a weak pre-stability condition (BLMNPS, Lemma 14.4): the t-structure of its slicing
at `0`, whose heart is `P((0, 1])`, with the same central charge. -/
noncomputable def toWeakHeartPair : WeakHeartPair v where
  t := σ.slicing.tStructure 0
  bounded := σ.slicing.bounded_tStructure 0
  Z := σ.Z
  arg_pos _ := σ.arg_Z_pos_of_heart
  hasHNProperty := by
    rw [← heartWeakStabilityFunction_def]
    exact σ.hasHNProperty_heartWeakStabilityFunction

/-- The t-structure of the pair of a weak pre-stability condition is that of its slicing at `0`. -/
@[simp]
lemma toWeakHeartPair_t : σ.toWeakHeartPair.t = σ.slicing.tStructure 0 :=
  (rfl)

/-- The central charge of the pair of a weak pre-stability condition is its central charge. -/
@[simp]
lemma toWeakHeartPair_Z : σ.toWeakHeartPair.Z = σ.Z :=
  (rfl)

/-- The slicing of the pair of a weak pre-stability condition is its slicing. -/
@[simp]
theorem toWeakHeartPair_slicing : σ.toWeakHeartPair.slicing = σ.slicing := by
  -- a pair with the t-structure and the central charge of `σ` has the slicing of `σ`
  have h (p : WeakHeartPair v) (ht : p.t = σ.slicing.tStructure 0) (hZ : p.Z = σ.Z) :
      p.slicing = σ.slicing := by
    obtain ⟨t, _, Z, _, _⟩ := p
    subst ht hZ
    refine Slicing.ext ?_
    rw [WeakHeartPair.slicing_P, slicing_P_eq_semistableSlice, heartWeakStabilityFunction_def]
  exact h _ σ.toWeakHeartPair_t σ.toWeakHeartPair_Z

/-- The weak pre-stability condition of the pair of `σ` is `σ`. -/
@[simp]
lemma toWeakHeartPair_toWeakPreStabilityCondition :
    σ.toWeakHeartPair.toWeakPreStabilityCondition = σ := by
  ext1 <;> simp

/-- The pair of the weak pre-stability condition of a pair `p` is `p`. -/
@[simp]
lemma _root_.TauCeti.WeakHeartPair.toWeakPreStabilityCondition_toWeakHeartPair
    (p : WeakHeartPair v) : p.toWeakPreStabilityCondition.toWeakHeartPair = p := by
  ext1 <;> simp

variable (v) in
/-- **Weak pre-stability conditions and hearts** (BLMNPS, Lemma 14.4): weak pre-stability conditions
with respect to `v` correspond to pairs of a bounded t-structure and an additive map `Z : Λ →+ ℂ`
whose composite with `v` is a weak stability function on the heart with the Harder–Narasimhan
property. -/
noncomputable def equivWeakHeartPair : WeakPreStabilityCondition v ≃ WeakHeartPair v where
  toFun := toWeakHeartPair
  invFun := WeakHeartPair.toWeakPreStabilityCondition
  left_inv := toWeakHeartPair_toWeakPreStabilityCondition
  right_inv := WeakHeartPair.toWeakPreStabilityCondition_toWeakHeartPair

/-- `equivWeakHeartPair` sends `σ` to `σ.toWeakHeartPair`. -/
@[simp]
lemma equivWeakHeartPair_apply : equivWeakHeartPair v σ = σ.toWeakHeartPair :=
  (rfl)

/-- The inverse of `equivWeakHeartPair` sends `p` to `p.toWeakPreStabilityCondition`. -/
@[simp]
lemma equivWeakHeartPair_symm_apply (p : WeakHeartPair v) :
    (equivWeakHeartPair v).symm p = p.toWeakPreStabilityCondition :=
  (rfl)

/-! ### Semistable objects and the zero-charge part of the heart -/

variable {E : C} {X : (σ.slicing.tStructure 0).heart.FullSubcategory}

/-- The semistable objects of the heart of phase `φ` are the nonzero objects of the heart that lie
in the slice `P(φ)`. For `φ ∉ (0, 1]` there are none. -/
theorem isSemistable_and_phase_eq_iff {φ : ℝ} :
    σ.heartWeakStabilityFunction.IsSemistable X ∧ σ.heartWeakStabilityFunction.phase X = φ ↔
      ¬ IsZero X.obj ∧ σ.slicing.P φ X.obj := by
  refine ⟨fun ⟨hX, h⟩ ↦ ⟨mt (ObjectProperty.ι _).isZero_of_isZero_obj hX.not_isZero, ?_⟩,
    fun ⟨hX', hX⟩ ↦ ⟨σ.isSemistable_heartWeakStabilityFunction_of_mem hX hX',
      σ.phase_heartWeakStabilityFunction_of_mem hX hX'⟩⟩
  rw [slicing_P_eq_semistableSlice, ← h]
  exact TStructure.semistableSlice_phase _ hX

/-- **Semistable objects of the heart** (BLMNPS, Lemma 14.4): the semistable objects of the heart
of slope `μ` are the nonzero objects of the slice `P(φ(μ))`. -/
theorem isSemistable_and_slope_eq_iff {μ : WithTop ℝ} :
    σ.heartWeakStabilityFunction.IsSemistable X ∧ σ.heartWeakStabilityFunction.slope X = μ ↔
      ¬ IsZero X.obj ∧ σ.slicing.P μ.phaseOfSlope X.obj := by
  rw [← WeakStabilityFunction.phase_eq_phaseOfSlope_iff, isSemistable_and_phase_eq_iff]

/-- **The zero-charge parts agree**: an object of the heart lies in the zero-charge subcategory of
the weak stability function on the heart (BLMNPS, Definition 14.3) exactly when it lies in the
zero-charge part `A⁰(σ)`, that is in `P(1)` with central charge zero. -/
theorem zeroCharge_heartWeakStabilityFunction_iff :
    σ.heartWeakStabilityFunction.zeroCharge X ↔ σ.zeroCharge X.obj := by
  rw [WeakStabilityFunction.zeroCharge_def, heartWeakStabilityFunction_centralCharge_of,
    zeroCharge_def]
  refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  by_cases hX : IsZero X.obj
  · exact (σ.slicing.P 1).prop_of_isZero hX
  have him : (σ.heartWeakStabilityFunction.centralCharge (AbelianK0.of X)).im = 0 := by simp [h]
  simpa using (σ.isSemistable_and_slope_eq_iff.1
    ⟨WeakStabilityFunction.isSemistable_of_im_eq_zero (mt (ObjectProperty.ι _).map_isZero hX) him,
      (WeakStabilityFunction.slope_eq_top_iff _).2 him⟩).2

/-- The zero-charge part `A⁰(σ)`, defined as the objects of `P(1)` with central charge zero,
consists of the objects of the heart `P((0, 1])` with central charge zero. -/
theorem zeroCharge_iff_heart :
    σ.zeroCharge E ↔ (σ.slicing.tStructure 0).heart E ∧ σ.Z (v (TriangulatedK0.of E)) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hE, h⟩ ↦
    (σ.zeroCharge_heartWeakStabilityFunction_iff (X := ⟨E, hE⟩)).1 (by simpa using h)⟩
  rw [zeroCharge_def] at h
  exact ⟨σ.slicing.P_le_heart_tStructure 0 (by simp) E h.1, h.2⟩

end WeakPreStabilityCondition

end TauCeti
