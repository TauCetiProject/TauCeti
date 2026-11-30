/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.Analysis.Fourier.CharacterAnnihilator
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
public import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.CosetDecomposition
public import TauCeti.Topology.LocallyConstant.CompactSupport

/-!
# Fourier analysis on the finite adeles of a number field

Let `K` be a number field, `𝔸_f` its finite adeles, `Ô` the integral finite adeles, `ψ_f` the
standard character of `𝔸_f` (`finiteAdeleAddChar`) and `μ_f` the Haar measure giving `Ô` mass one
(`finiteAdeleHaar`). This file develops the Fourier transform
`𝓕_f g (y) = ∫ ψ_f (-x y) g (x) dμ_f (x)` (`finiteAdeleFourier`) on the space `C_c^∞(𝔸_f)` of
locally constant compactly supported functions, the finite part of the adelic Schwartz–Bruhat
space of `TauCeti.NumberTheory.NumberField.Global.Adeles.SchwartzBruhat`.

The lattices are the adelic ideals `I Ô = finiteAdelicIdeal I` of the nonzero fractional ideals
`I`; when a finite idele `t` represents `I`, `I Ô = t Ô`. For any Dedekind domain they form a
basis of neighbourhoods of `0` and every compact set lies in one of them, so a test function is
supported in some `t Ô` and invariant under translation by some other `t' Ô`, and is a finite sum
of indicators of cosets of `t' Ô`. For a number field the annihilator of `I Ô` under
`(x, y) ↦ ψ_f (x y)` is `𝔇⁻¹ I⁻¹ Ô`, with `𝔇⁻¹` the inverse different, so the annihilator of the
annihilator is `I Ô` again, and `μ_f(I Ô) μ_f(𝔇⁻¹ I⁻¹ Ô) = μ_f(𝔇⁻¹ Ô)` because `μ_f(t Ô)` is the
Haar character of `t`. An integral ideal `N` has `μ_f(N Ô) = N(N)⁻¹`, since `N Ô` has index
`[𝓞 K : N]` in `Ô`; with Mathlib's `N(𝔇) = |d_K|` this gives `μ_f(𝔇⁻¹ Ô) = |d_K|`. The Fourier
identities for character annihilators (`TauCeti.Analysis.Fourier.CharacterAnnihilator`) then show
that `𝓕_f` maps `C_c^∞(𝔸_f)` to itself and give Fourier inversion
`𝓕_f (𝓕_f g) (x) = |d_K| • g (-x)`. The self-dual measure for `ψ_f` is therefore
`|d_K|^(-1/2) μ_f`, the product of the local self-dual measures `N(𝔇_v)^(-1/2) dx_v`.

## Main definitions

* `TauCeti.GlobalNumberFields.finiteAdeleFourier`: the Fourier transform on the finite adeles.
* `TauCeti.GlobalNumberFields.compactlySupportedFiniteAdeleFourier`: the same transform as a
  `ℂ`-linear endomorphism of `C_c^∞(𝔸_f)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.exists_finiteAdelicIdeal_subset_of_mem_nhds_zero`,
  `IsDedekindDomain.FiniteAdeleRing.exists_subset_finiteAdelicIdeal_of_isCompact`: the adelic
  ideals form a basis of neighbourhoods of `0`, and every compact set lies in one of them.
* `IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_indicator_finiteAdelicIdeal`: a test function on
  the finite adeles is a finite sum of indicators of cosets of one adelic ideal.
* `TauCeti.GlobalNumberFields.characterAnnihilator_finiteAdelicIdeal`: the annihilator of `I Ô` is
  `𝔇⁻¹ I⁻¹ Ô`.
* `TauCeti.GlobalNumberFields.finiteAdeleHaar_finiteAdelicIdeal`: `μ_f(t Ô)` is the Haar character
  of `t`.
* `TauCeti.GlobalNumberFields.finiteAdeleHaar_finiteAdelicIdeal_mk0`,
  `TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal_inverseDifferent`:
  `μ_f(N Ô) = N(N)⁻¹` for an integral ideal `N`, and `μ_f(𝔇⁻¹ Ô) = |d_K|`.
* `TauCeti.GlobalNumberFields.isLocallyConstant_finiteAdeleFourier`,
  `TauCeti.GlobalNumberFields.hasCompactSupport_finiteAdeleFourier`: `𝓕_f` preserves
  `C_c^∞(𝔸_f)`.
* `TauCeti.GlobalNumberFields.finiteAdeleFourier_finiteAdeleFourier`: Fourier inversion
  `𝓕_f (𝓕_f g) (x) = |d_K| • g (-x)` on `C_c^∞(𝔸_f)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §§3.2, 4.1.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in
  Mathematics 186, Springer, 1999, §5.1.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField Set Function
open scoped Topology Pointwise nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The finite adelic extension `I Ô` of a nonzero fractional ideal is the preimage of the
integral finite adeles under multiplication by the inverse of any finite idele representing `I`. -/
theorem coe_finiteAdelicIdeal_eq_preimage (t : 𝔸ᶠ[R, K]ˣ) {I : (FractionalIdeal R⁰ K)ˣ}
    (ht : toFractionalIdeal t = I) :
    (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) =
      (fun x ↦ (↑t⁻¹ : 𝔸ᶠ[R, K]) * x) ⁻¹' (integralAdeles R K : Set 𝔸ᶠ[R, K]) :=
  Set.ext fun _ ↦ mem_finiteAdelicIdeal_iff t ht

/-- The finite adelic extension of a nonzero fractional ideal is open. -/
theorem isOpen_finiteAdelicIdeal (I : (FractionalIdeal R⁰ K)ˣ) :
    IsOpen (finiteAdelicIdeal I : Set 𝔸ᶠ[R, K]) := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  rw [coe_finiteAdelicIdeal_eq_preimage t ht]
  exact (isOpen_integralAdeles R K).preimage (continuous_const.mul continuous_id)

/-- The finite idele given by a nonzero element of `R`. -/
private def unitOfNeZero (r : R) (hr : r ≠ 0) : 𝔸ᶠ[R, K]ˣ :=
  Units.map (algebraMap K 𝔸ᶠ[R, K]).toMonoidHom
    (Units.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr))

private theorem coe_unitOfNeZero (r : R) (hr : r ≠ 0) :
    (unitOfNeZero (K := K) r hr : 𝔸ᶠ[R, K]) = algebraMap R 𝔸ᶠ[R, K] r := by
  simp [unitOfNeZero, ← IsScalarTower.algebraMap_apply]

/-- **The adelic ideals form a basis of neighbourhoods of `0`.** Every neighbourhood of `0` in the
finite adeles contains `t Ô` for some finite idele `t`, which can be taken to be the image of a
nonzero element of `R`. -/
theorem exists_finiteAdelicIdeal_subset_of_mem_nhds_zero {U : Set 𝔸ᶠ[R, K]} (hU : U ∈ 𝓝 0) :
    ∃ t : 𝔸ᶠ[R, K]ˣ, (finiteAdelicIdeal (toFractionalIdeal t) : Set 𝔸ᶠ[R, K]) ⊆ U := by
  have hU' : Subtype.val ⁻¹' U ∈ 𝓝 (0 : integralAdeles R K) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨N, hN, hNU⟩ := (hasBasis_nhds_zero_completedIdeal (R := R) K).mem_iff.mp hU'
  obtain ⟨r, hrN, hr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  set t := unitOfNeZero (K := K) r hr
  have ht : (t : 𝔸ᶠ[R, K]) = algebraMap R (integralAdeles R K) r := coe_unitOfNeZero r hr
  refine ⟨t, fun x hx ↦ ?_⟩
  rw [coe_finiteAdelicIdeal_eq_preimage t rfl, Set.mem_preimage] at hx
  have hmem : algebraMap R (integralAdeles R K) r * ⟨_, hx⟩ ∈ completedIdeal K N :=
    Ideal.mul_mem_right _ _ (algebraMap_mem_completedIdeal (K := K) hrN)
  have hx' : ((algebraMap R (integralAdeles R K) r * ⟨_, hx⟩ : integralAdeles R K) :
      𝔸ᶠ[R, K]) = x := by
    rw [Subalgebra.coe_mul, ← ht, Subtype.coe_mk, Units.mul_inv_cancel_left]
  simpa [hx'] using hNU hmem

/-- Every finite adele becomes integral after multiplication by a nonzero element of `R`. -/
theorem exists_algebraMap_mul_mem_integralAdeles (x : 𝔸ᶠ[R, K]) :
    ∃ r ∈ R⁰, algebraMap R 𝔸ᶠ[R, K] r * x ∈ integralAdeles R K := by
  obtain ⟨k, hk⟩ := exists_sub_algebraMap_mem_integralAdeles x
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj R⁰ k
  refine ⟨b, b.property, ?_⟩
  have hb : algebraMap R 𝔸ᶠ[R, K] b * algebraMap K 𝔸ᶠ[R, K] k = algebraMap R 𝔸ᶠ[R, K] a := by
    simp only at hab
    rw [IsScalarTower.algebraMap_apply R K 𝔸ᶠ[R, K], IsScalarTower.algebraMap_apply R K 𝔸ᶠ[R, K] a,
      ← map_mul, mul_comm, hab]
  have h := add_mem (mul_mem ((integralAdeles R K).algebraMap_mem (b : R)) hk)
    ((integralAdeles R K).algebraMap_mem a)
  rwa [mul_sub, ← hb, sub_add_cancel] at h

/-- **Compact sets of finite adeles lie in an adelic ideal.** Every compact set of finite adeles
is contained in `t Ô` for some finite idele `t`. -/
theorem exists_subset_finiteAdelicIdeal_of_isCompact {C : Set 𝔸ᶠ[R, K]} (hC : IsCompact C) :
    ∃ t : 𝔸ᶠ[R, K]ˣ, C ⊆ finiteAdelicIdeal (toFractionalIdeal t) := by
  -- The sets `r⁻¹ Ô` for `r ∈ R⁰` form a directed open cover of the finite adeles.
  let V : R⁰ → Set 𝔸ᶠ[R, K] := fun r ↦
    (fun x ↦ algebraMap R 𝔸ᶠ[R, K] r * x) ⁻¹' (integralAdeles R K : Set 𝔸ᶠ[R, K])
  have hVo (r : R⁰) : IsOpen (V r) :=
    (isOpen_integralAdeles R K).preimage (continuous_const.mul continuous_id)
  have hcover : C ⊆ ⋃ r, V r := fun x _ ↦ by
    obtain ⟨r, hr, hx⟩ := exists_algebraMap_mul_mem_integralAdeles x
    exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hx⟩
  have hdir : Directed (· ⊆ ·) V := fun r s ↦ ⟨r * s,
    fun x (hx : algebraMap R 𝔸ᶠ[R, K] r * x ∈ integralAdeles R K) ↦ by
      change algebraMap R 𝔸ᶠ[R, K] ((r * s : R⁰) : R) * x ∈ integralAdeles R K
      rw [Submonoid.coe_mul, map_mul, mul_right_comm]
      exact mul_mem hx ((integralAdeles R K).algebraMap_mem (s : R)),
    fun x (hx : algebraMap R 𝔸ᶠ[R, K] s * x ∈ integralAdeles R K) ↦ by
      change algebraMap R 𝔸ᶠ[R, K] ((r * s : R⁰) : R) * x ∈ integralAdeles R K
      rw [Submonoid.coe_mul, map_mul, mul_assoc]
      exact mul_mem ((integralAdeles R K).algebraMap_mem (r : R)) hx⟩
  obtain ⟨r, hr⟩ := hC.elim_directed_cover V hVo hcover hdir
  refine ⟨(unitOfNeZero (K := K) r (nonZeroDivisors.coe_ne_zero r))⁻¹, fun x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_finiteAdelicIdeal_iff _ rfl, inv_inv, coe_unitOfNeZero]
  exact hr hx

/-- **A test function on the finite adeles has an adelic ideal of periods.** A locally constant
compactly supported function on the finite adeles is invariant under translation by `t Ô` for some
finite idele `t`. -/
theorem exists_finiteAdelicIdeal_forall_add_eq {M : Type*} [Zero M] {g : 𝔸ᶠ[R, K] → M}
    (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ t : 𝔸ᶠ[R, K]ˣ, ∀ u ∈ finiteAdelicIdeal (toFractionalIdeal t), ∀ x, g (x + u) = g x := by
  have hopen := TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport hg hgc
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_subset_of_mem_nhds_zero
    (hopen.mem_nhds (zero_mem (TauCeti.addRightTranslationStabilizer g)))
  exact ⟨t, fun u hu ↦ TauCeti.mem_addRightTranslationStabilizer.mp (ht hu)⟩

open scoped Classical in
/-- **Coset expansion of a test function on the finite adeles.** A locally constant compactly
supported function on the finite adeles is a finite sum of indicators of cosets `y + t Ô` of one
adelic ideal, with coefficients its values. -/
theorem exists_eq_sum_indicator_finiteAdelicIdeal {M : Type*} [AddCommMonoid M]
    {g : 𝔸ᶠ[R, K] → M} (hg : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ (t : 𝔸ᶠ[R, K]ˣ) (s : Finset 𝔸ᶠ[R, K]), ∀ x, g x = ∑ y ∈ s,
      (finiteAdelicIdeal (toFractionalIdeal t) : Set 𝔸ᶠ[R, K]).indicator (fun _ ↦ g y) (x - y) := by
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_forall_add_eq hg hgc
  let H : OpenAddSubgroup 𝔸ᶠ[R, K] :=
    ⟨(finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup, isOpen_finiteAdelicIdeal _⟩
  have hsupp : IsCompact (support g) :=
    (LocallyConstant.hasCompactSupport_iff_isCompact_support (f := ⟨g, hg⟩)).mp hgc
  obtain ⟨s, -, -, hs⟩ := H.exists_eq_sum_indicator_sub_mem (fun x _ u hu ↦ ht u hu x)
    (ContinuousMap.id _) (fun x ↦ by simp [H]) (by simpa using hsupp)
  have hH (z : 𝔸ᶠ[R, K]) : z ∈ H ↔ z ∈ finiteAdelicIdeal (toFractionalIdeal t) := Iff.rfl
  refine ⟨t, s, fun x ↦ (hs x).trans (Finset.sum_congr rfl fun y _ ↦ ?_)⟩
  simp only [hH, Set.indicator_apply, SetLike.mem_coe]

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-- The inverse different `𝔇⁻¹ = FractionalIdeal.dual ℤ ℚ 1` of `K`, as a unit. -/
local notation "𝔇⁻¹" => Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
  (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-! ### Annihilators and volumes of adelic ideals -/

/-- **The annihilator of an adelic ideal.** Under the pairing `(x, y) ↦ ψ_f (x y)`, the
annihilator of `I Ô` is `𝔇⁻¹ I⁻¹ Ô`, where `𝔇⁻¹` is the inverse different. For `I = 1` this is
`TauCeti.GlobalNumberFields.forall_finiteAdeleAddChar_mul_eq_one_iff`. -/
theorem characterAnnihilator_finiteAdelicIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (finiteAdelicIdeal I).toAddSubgroup.characterAnnihilator (finiteAdeleAddChar K)
        (LinearMap.mul 𝔸f 𝔸f) =
      (finiteAdelicIdeal (𝔇⁻¹ * I⁻¹)).toAddSubgroup := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
  obtain ⟨d, hd⟩ := toFractionalIdeal_surjective (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  ext w
  rw [AddSubgroup.mem_characterAnnihilator, Submodule.mem_toAddSubgroup,
    mem_finiteAdelicIdeal_iff (d * t⁻¹) (by rw [map_mul, map_inv, hd, ht])]
  -- `u ∈ I Ô` exactly when `u = t o` with `o ∈ Ô`, so the condition is on `t w`.
  have hiff : (∀ u ∈ (finiteAdelicIdeal I).toAddSubgroup,
      finiteAdeleAddChar K (LinearMap.mul 𝔸f 𝔸f u w) = 1) ↔
      ∀ o ∈ integralAdeles (𝓞 K) K, finiteAdeleAddChar K ((t * w) * o) = 1 := by
    simp only [Submodule.mem_toAddSubgroup, mem_finiteAdelicIdeal_iff t ht, LinearMap.mul_apply']
    refine ⟨fun h o ho ↦ ?_, fun h u hu ↦ ?_⟩
    · convert h (t * o) (by rwa [Units.inv_mul_cancel_left]) using 2
      ring
    · have := h _ hu
      rwa [mul_mul_mul_comm, Units.mul_inv, one_mul, mul_comm] at this
  rw [hiff, forall_finiteAdeleAddChar_mul_eq_one_iff, mem_finiteAdelicIdeal_iff d hd]
  simp only [mul_inv_rev, inv_inv, Units.val_mul]
  ring_nf

/-- The normalized Haar measure of `t Ô` is the Haar character of the finite idele `t`. -/
theorem finiteAdeleHaar_finiteAdelicIdeal (t : 𝔸fˣ) :
    finiteAdeleHaar K (finiteAdelicIdeal (toFractionalIdeal t)) = distribHaarChar 𝔸f t := by
  rw [t.coe_finiteAdelicIdeal_eq_image rfl]
  change finiteAdeleHaar K (t • (integralAdeles (𝓞 K) K : Set 𝔸f)) = _
  rw [← distribHaarChar_mul, finiteAdeleHaar_integralAdeles, mul_one]

/-- **The normalized volume of an integral adelic ideal**: for a nonzero ideal `N` of `𝓞 K`,
`μ_f(N Ô) = N(N)⁻¹`, because `N Ô` has index `[𝓞 K : N]` in `Ô`. -/
theorem finiteAdeleHaar_finiteAdelicIdeal_mk0 {N : Ideal (𝓞 K)} (hN : N ≠ ⊥) :
    finiteAdeleHaar K
        (finiteAdelicIdeal (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)) =
      (Ideal.absNorm N : ENNReal)⁻¹ := by
  set I := FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩
  let j : integralAdeles (𝓞 K) K →+ 𝔸f := (integralAdeles (𝓞 K) K).val.toRingHom.toAddMonoidHom
  have hj : MeasurableEmbedding j :=
    MeasurableEmbedding.subtypeVal (isOpen_integralAdeles (𝓞 K) K).measurableSet
  have _ := Measure.IsAddLeftInvariant.comap (finiteAdeleHaar K) hj
  let H := (completedIdeal K N).toAddSubgroup
  have hindex : H.index = Ideal.absNorm N := by
    rw [Ideal.absNorm_apply, ← cardQuot_completedIdeal (K := K) hN, Submodule.cardQuot_apply,
      AddSubgroup.index_eq_card]
    -- The quotient by a submodule is by definition the quotient by its additive subgroup.
    rfl
  have _ : H.FiniteIndex := ⟨by rw [hindex]; exact (Ideal.absNorm_eq_zero_iff.not).mpr hN⟩
  have hH : MeasurableSet (H : Set (integralAdeles (𝓞 K) K)) :=
    (isClosed_completedIdeal K N).measurableSet
  have himage : j '' H = finiteAdelicIdeal I := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact coe_mem_finiteAdelicIdeal_of_mem_completedIdeal hN hy
    · obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I
      have hxt := (mem_finiteAdelicIdeal_iff t ht).mp hx
      have htO : (t : 𝔸f) ∈ integralAdeles (𝓞 K) K := (toFractionalIdeal_le_one_iff t).mp
        (by rw [ht, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)
      have hxO : x ∈ integralAdeles (𝓞 K) K := by
        simpa [← mul_assoc] using mul_mem htO hxt
      exact ⟨⟨x, hxO⟩, (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN ⟨x, hxO⟩).mp hx, rfl⟩
  have h := AddSubgroup.index_mul_measure H hH ((finiteAdeleHaar K).comap j)
  rw [hj.comap_apply, hj.comap_apply, Set.image_univ, hindex, himage] at h
  have hrange : Set.range j = integralAdeles (𝓞 K) K := Subtype.range_coe
  rw [hrange, finiteAdeleHaar_integralAdeles] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at h)

/-- **The volume of the adelic inverse different is the discriminant**: `μ_f(𝔇⁻¹ Ô) = |d_K|`.
Indeed `𝔇 Ô` has volume `N(𝔇)⁻¹ = |d_K|⁻¹`, and `𝔇⁻¹ Ô` and `𝔇 Ô` are `d Ô` and `d⁻¹ Ô` for one
finite idele `d`, whose volumes are inverse Haar characters. -/
theorem finiteAdeleHaar_real_finiteAdelicIdeal_inverseDifferent :
    (finiteAdeleHaar K).real (finiteAdelicIdeal 𝔇⁻¹) = |(discr K : ℝ)| := by
  set D := differentIdeal ℤ (𝓞 K)
  have hD : D ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨d, hd⟩ := toFractionalIdeal_surjective (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  have hDd : FractionalIdeal.mk0 K ⟨D, mem_nonZeroDivisors_of_ne_zero hD⟩ =
      toFractionalIdeal d⁻¹ := by
    refine Units.ext ?_
    rw [map_inv, hd, FractionalIdeal.coe_mk0, Units.val_inv_eq_inv_val, Units.val_mk0,
      coeIdeal_differentIdeal ℤ ℚ]
  have h := finiteAdeleHaar_finiteAdelicIdeal_mk0 hD
  rw [hDd, finiteAdeleHaar_finiteAdelicIdeal, map_inv, ENNReal.coe_inv
    (distribHaarChar_pos (A := 𝔸f)).ne', inv_inj, absNorm_differentIdeal (K := K)] at h
  rw [measureReal_def, ← hd, finiteAdeleHaar_finiteAdelicIdeal, h]
  simp [Nat.cast_natAbs]

/-- `𝔇⁻¹ I⁻¹` is the fractional ideal of `d t⁻¹` when `d` represents `𝔇⁻¹` and `t` represents
`I`. -/
private theorem toFractionalIdeal_mul_inv {d t : 𝔸fˣ}
    (hd : toFractionalIdeal d = (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) :
    (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) * (toFractionalIdeal t)⁻¹ =
      toFractionalIdeal (d * t⁻¹) := by
  rw [map_mul, map_inv, hd]

/-- The pairing `(x, y) ↦ ψ_f (x y)` is continuous. -/
theorem continuous_finiteAdeleAddChar_mul :
    Continuous fun p : 𝔸f × 𝔸f ↦ finiteAdeleAddChar K (LinearMap.mul 𝔸f 𝔸f p.1 p.2) :=
  continuous_finiteAdeleAddChar.comp continuous_mul

/-- **The annihilator of an open subgroup is compact.** An open subgroup contains an adelic
ideal `t Ô`, whose annihilator `𝔇⁻¹ t⁻¹ Ô` is compact. -/
theorem isCompact_characterAnnihilator_of_isOpen {U : AddSubgroup 𝔸f}
    (hU : IsOpen (U : Set 𝔸f)) :
    IsCompact (U.characterAnnihilator (finiteAdeleAddChar K) (LinearMap.mul 𝔸f 𝔸f) : Set 𝔸f) := by
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_subset_of_mem_nhds_zero (hU.mem_nhds U.zero_mem)
  have hle := AddSubgroup.characterAnnihilator_anti (ψ := finiteAdeleAddChar K)
    (L := LinearMap.mul 𝔸f 𝔸f) (U := (finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup)
    (U' := U) ht
  rw [characterAnnihilator_finiteAdelicIdeal] at hle
  exact (Units.isCompact_finiteAdelicIdeal _).of_isClosed_subset
    (U.isClosed_characterAnnihilator fun _ _ ↦
      continuous_finiteAdeleAddChar_mul.comp (continuous_const.prodMk continuous_id)) hle

/-! ### The Fourier transform -/

variable (K) in
/-- **The Fourier transform on the finite adeles**, for the standard character `ψ_f` and the
normalized Haar measure `μ_f` (`finiteAdeleHaar`): `𝓕_f g (y) = ∫ ψ_f (-x y) g (x) dμ_f (x)`. It is
`VectorFourier.fourierIntegral` for the multiplication pairing. -/
def finiteAdeleFourier (g : 𝔸f → ℂ) : 𝔸f → ℂ :=
  VectorFourier.fourierIntegral (finiteAdeleAddChar K) (finiteAdeleHaar K) (LinearMap.mul 𝔸f 𝔸f) g

theorem finiteAdeleFourier_apply (g : 𝔸f → ℂ) (y : 𝔸f) :
    finiteAdeleFourier K g y = ∫ x, finiteAdeleAddChar K (-(x * y)) • g x ∂finiteAdeleHaar K :=
  (rfl)

/-- **Local constancy of the finite adelic transform.** The transform of a compactly supported
function is locally constant: the support lies in a compact adelic ideal `t Ô`, whose annihilator
is an open subgroup of periods of the transform. -/
theorem isLocallyConstant_finiteAdeleFourier {g : 𝔸f → ℂ} (hgc : HasCompactSupport g) :
    IsLocallyConstant (finiteAdeleFourier K g) := by
  obtain ⟨t, ht⟩ := exists_subset_finiteAdelicIdeal_of_isCompact hgc.isCompact
  exact VectorFourier.isLocallyConstant_fourierIntegral _ _ _
    (U := (finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup)
    (Units.isCompact_finiteAdelicIdeal _) continuous_finiteAdeleAddChar_mul
    ((subset_tsupport g).trans ht)

/-- **Compact support of the finite adelic transform.** The transform of a locally constant
compactly supported function is supported in the annihilator of an adelic ideal of periods, which
is compact. -/
theorem hasCompactSupport_finiteAdeleFourier {g : 𝔸f → ℂ} (hg : IsLocallyConstant g)
    (hgc : HasCompactSupport g) : HasCompactSupport (finiteAdeleFourier K g) := by
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_forall_add_eq hg hgc
  exact VectorFourier.hasCompactSupport_fourierIntegral _ _ _
    (U := (finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup) (fun u hu x ↦ ht u hu x)
    (isCompact_characterAnnihilator_of_isOpen (isOpen_finiteAdelicIdeal _))

/-- **Double annihilators of adelic ideals.** The annihilator of the annihilator of `I Ô`, for the
transposed pairing, is `I Ô`. -/
theorem characterAnnihilator_characterAnnihilator_finiteAdelicIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((finiteAdelicIdeal I).toAddSubgroup.characterAnnihilator (finiteAdeleAddChar K)
        (LinearMap.mul 𝔸f 𝔸f)).characterAnnihilator (finiteAdeleAddChar K)
        (LinearMap.mul 𝔸f 𝔸f).flip =
      (finiteAdelicIdeal I).toAddSubgroup := by
  rw [LinearMap.flip_mul, characterAnnihilator_finiteAdelicIdeal,
    characterAnnihilator_finiteAdelicIdeal, mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel,
    mul_one]

/-- The volumes of `t Ô` for `μ_f` and of its annihilator `d t⁻¹ Ô` for `χ(d)⁻¹ μ_f` are
reciprocal, where `d` represents `𝔇⁻¹` and `χ` is the Haar character. -/
private theorem real_mul_real_characterAnnihilator {d : 𝔸fˣ}
    (hd : toFractionalIdeal d = (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) (t : 𝔸fˣ) :
    (finiteAdeleHaar K).real (finiteAdelicIdeal (toFractionalIdeal t)) *
      ((distribHaarChar 𝔸f d)⁻¹ • finiteAdeleHaar K).real
        ((finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup.characterAnnihilator
          (finiteAdeleAddChar K) (LinearMap.mul 𝔸f 𝔸f)) = 1 := by
  have ht0 : distribHaarChar 𝔸f t ≠ 0 := (distribHaarChar_pos (A := 𝔸f)).ne'
  have hd0 : distribHaarChar 𝔸f d ≠ 0 := (distribHaarChar_pos (A := 𝔸f)).ne'
  have h1 : distribHaarChar 𝔸f t * ((distribHaarChar 𝔸f d)⁻¹ *
      (distribHaarChar 𝔸f d * (distribHaarChar 𝔸f t)⁻¹)) = 1 := by
    field_simp
  rw [characterAnnihilator_finiteAdelicIdeal, toFractionalIdeal_mul_inv hd,
    Submodule.coe_toAddSubgroup, measureReal_def, measureReal_def, smul_apply,
    finiteAdeleHaar_finiteAdelicIdeal, finiteAdeleHaar_finiteAdelicIdeal, map_mul, map_inv,
    ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ← NNReal.coe_mul, h1, NNReal.coe_one]

/-- **Fourier inversion on the finite adeles for an integrable function with an ideal of
periods.** If `g` is integrable and invariant under translation by `t Ô`, then
`𝓕_f (𝓕_f g) (x) = |d_K| • g (-x)`. The factor `|d_K| = μ_f(𝔇⁻¹ Ô)` is the square of the constant
by which the normalized measure `μ_f` differs from the self-dual one `|d_K|^(-1/2) μ_f`. -/
theorem finiteAdeleFourier_finiteAdeleFourier_of_forall_add_eq {g : 𝔸f → ℂ}
    (hg : Integrable g (finiteAdeleHaar K)) {t : 𝔸fˣ}
    (hper : ∀ u ∈ finiteAdelicIdeal (toFractionalIdeal t), ∀ x, g (x + u) = g x) (x : 𝔸f) :
    finiteAdeleFourier K (finiteAdeleFourier K g) x = |(discr K : ℝ)| • g (-x) := by
  obtain ⟨d, hd⟩ := toFractionalIdeal_surjective (𝔇⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  set c := distribHaarChar 𝔸f d
  have hc : c ≠ 0 := (distribHaarChar_pos (A := 𝔸f)).ne'
  set U := (finiteAdelicIdeal (toFractionalIdeal t)).toAddSubgroup
  have hA : MeasurableSet
      (U.characterAnnihilator (finiteAdeleAddChar K) (LinearMap.mul 𝔸f 𝔸f) : Set 𝔸f) := by
    rw [characterAnnihilator_finiteAdelicIdeal]
    exact (isOpen_finiteAdelicIdeal _).measurableSet
  -- Inversion holds exactly for the pair of measures `μ_f` and `c⁻¹ μ_f`.
  have key := VectorFourier.fourierIntegral_fourierIntegral_of_periodic (finiteAdeleAddChar K)
    (finiteAdeleHaar K) (LinearMap.mul 𝔸f 𝔸f) (c⁻¹ • finiteAdeleHaar K)
    continuous_finiteAdeleAddChar continuous_mul (U := U)
    (isOpen_finiteAdelicIdeal _).measurableSet hA
    (characterAnnihilator_characterAnnihilator_finiteAdelicIdeal _).le
    (real_mul_real_characterAnnihilator hd t) hg (fun u hu y ↦ hper u hu y) x
  have hν (h : 𝔸f → ℂ) : VectorFourier.fourierIntegral (finiteAdeleAddChar K)
      (c⁻¹ • finiteAdeleHaar K) (LinearMap.mul 𝔸f 𝔸f).flip h =
        (c⁻¹ : NNReal) • finiteAdeleFourier K h := by
    ext y
    simp [VectorFourier.fourierIntegral, finiteAdeleFourier, integral_smul_nnreal_measure]
  rw [hν, Pi.smul_apply] at key
  have hreal : |(discr K : ℝ)| = c := by
    rw [← finiteAdeleHaar_real_finiteAdelicIdeal_inverseDifferent, measureReal_def, ← hd,
      finiteAdeleHaar_finiteAdelicIdeal, ENNReal.coe_toReal]
  rw [hreal, ← key, NNReal.smul_def, smul_smul, NNReal.coe_inv,
    mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hc), one_smul]
  rfl

/-- **Fourier inversion on the finite adeles.** For a locally constant compactly supported `g`,
`𝓕_f (𝓕_f g) (x) = |d_K| • g (-x)`. -/
theorem finiteAdeleFourier_finiteAdeleFourier {g : 𝔸f → ℂ} (hg : IsLocallyConstant g)
    (hgc : HasCompactSupport g) (x : 𝔸f) :
    finiteAdeleFourier K (finiteAdeleFourier K g) x = |(discr K : ℝ)| • g (-x) := by
  obtain ⟨t, ht⟩ := exists_finiteAdelicIdeal_forall_add_eq hg hgc
  exact finiteAdeleFourier_finiteAdeleFourier_of_forall_add_eq
    (hg.continuous.integrable_of_hasCompactSupport hgc) ht x

variable (K) in
/-- **The finite adelic Fourier transform on `C_c^∞(𝔸_f)`**, as a `ℂ`-linear endomorphism of the
space `LocallyConstant.compactlySupported ℂ 𝔸_f ℂ` of locally constant compactly supported
functions. -/
def compactlySupportedFiniteAdeleFourier :
    LocallyConstant.compactlySupported ℂ 𝔸f ℂ →ₗ[ℂ] LocallyConstant.compactlySupported ℂ 𝔸f ℂ where
  toFun g := ⟨⟨finiteAdeleFourier K g,
      isLocallyConstant_finiteAdeleFourier (LocallyConstant.mem_compactlySupported.1 g.property)⟩,
    LocallyConstant.mem_compactlySupported.2 <| hasCompactSupport_finiteAdeleFourier
      (LocallyConstant.isLocallyConstant _) (LocallyConstant.mem_compactlySupported.1 g.property)⟩
  map_add' f g := by
    refine LocallyConstant.compactlySupported.coeFn_injective ?_
    have hint (h : LocallyConstant.compactlySupported ℂ 𝔸f ℂ) :
        Integrable (h : 𝔸f → ℂ) (finiteAdeleHaar K) :=
      (h : LocallyConstant 𝔸f ℂ).continuous.integrable_of_hasCompactSupport
        (LocallyConstant.mem_compactlySupported.1 h.property)
    exact VectorFourier.fourierIntegral_add continuous_finiteAdeleAddChar continuous_mul
      (hint f) (hint g)
  map_smul' c g := LocallyConstant.compactlySupported.coeFn_injective
    (VectorFourier.fourierIntegral_const_smul _ _ _ _ c)

@[simp]
theorem coe_compactlySupportedFiniteAdeleFourier_apply
    (g : LocallyConstant.compactlySupported ℂ 𝔸f ℂ) :
    ((compactlySupportedFiniteAdeleFourier K g : LocallyConstant 𝔸f ℂ) : 𝔸f → ℂ) =
      finiteAdeleFourier K g :=
  (rfl)

end TauCeti.GlobalNumberFields
