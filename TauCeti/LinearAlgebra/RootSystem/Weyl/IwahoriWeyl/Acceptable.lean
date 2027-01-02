/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Frobenius
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.DualAction.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Dominance.Majorant
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Cone

/-!
# The unique maximum of the acceptable Newton points

Let `P` be a root datum with a base `b`, let a group `Γ` act on `P` through the powers of a based
automorphism `φ`, and let `F` be an inner form of `φ` acting on the apartment `V = ℚ ⊗ N`, which
realizes the endomorphism `σ` of the Iwahori–Weyl group `N ⋊ W`. A cocharacter `x : N` has a
rational Hodge invariant `x^◇`, the `Γ`-average of its dominant representative, and a class `x^♯`
in the coinvariants `(N / ℤΦ^∨)_Γ`. The *acceptable* Newton points for `x` are the dominant Newton
points `ν ≤ x^◇` of the elements of the Iwahori–Weyl group whose class is `x^♯`.

He and Nie prove that this set has a unique maximum. The proof here has two steps. First, a dominant
`ν ≤ x^◇` fixed by `φ` is acceptable exactly when, for each orbit of simple coroots on which `ν` is
not orthogonal to the simple roots, the sum of the coordinates of `F(0) + x^◇ - ν` over the orbit is
an integer; here `F(0)` is taken modulo `(1 - φ) V`. Second, write `ν = x^◇ - ∑ dᵢ αᵢ^∨`. Each orbit
sum determines a least possible value `mᵢ ≥ 0` of `dᵢ`, and the least dominant vector of the form
`x^◇ - ∑ dᵢ αᵢ^∨` with `dᵢ ≤ mᵢ`, the one with all `dᵢ` as large as possible, is the maximum.

The bound `x^◇` is itself acceptable when `F` fixes the origin, as for a quasi-split group, but not
in general.

## Main definitions

* `RootPairing.Base.acceptableNewtonPoints b μ σ x`: the acceptable Newton points for `x`.

## Main results

All results assume that `Γ` acts through the powers of the based automorphism `φ`, and that the dual
root pairing is reduced. The results in the namespace `RootPairing.IsInnerFrobenius` assume moreover
that `F` is an inner form of `φ`.

* `RootPairing.IsInnerFrobenius.mem_acceptableNewtonPoints_iff`: the integrality criterion for a
  vector to be an acceptable Newton point.
* `RootPairing.IsInnerFrobenius.existsUnique_acceptableNewtonPoints_forall_rootConeLE`: the
  acceptable Newton points have a unique maximum.
* `RootPairing.IsInnerFrobenius.hodgeDiamond_mem_acceptableNewtonPoints_iff`: when `x^◇` is the
  maximum.
* `RootPairing.Base.dominantNewtonPoint_mem_acceptableNewtonPoints_of_mem_corootKer`: the Newton
  point of a basic element with Kottwitz class `x^♯` is acceptable, if `σ` acts as `φ` modulo
  coroots and some twisted norm of the element with an admissible exponent is a translation.

## References

* X. He, S. Nie, *On the acceptable elements*, Int. Math. Res. Not. 2018, Theorem 1.1 and Lemma 2.5.
* C.-L. Chai, *Newton polygons as lattice points*, Amer. J. Math. 122 (2000), Theorem 6.5.
-/

public section

open Finset Representation TensorProduct TauCeti

namespace RootPairing

/-! ### The least integral orbit sums -/

section Majorant

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {Q : RootPairing ι ℚ M N} {c : Q.Base} {τ : Q.Aut} {δ : M}

/-- The conditions on `d` for `δ - ∑ᵢ dᵢ αᵢ` to be an acceptable Newton point, in terms of the
coordinates `ζᵢ` of the translation part of Frobenius. -/
private structure IsAdmissible (c : Q.Base) (τ : Q.Aut) (δ : M) (ζ d : ι → ℚ) : Prop where
  nonneg : ∀ i ∈ c.support, 0 ≤ d i
  dominant : δ - ∑ i ∈ c.support, d i • Q.root i ∈ dominantChamber Q c
  smul_eq : τ • (δ - ∑ i ∈ c.support, d i • Q.root i) = δ - ∑ i ∈ c.support, d i • Q.root i
  integral : ∀ i ∈ c.support,
      i ∉ Subtype.val '' Q.wallIndices c (δ - ∑ i ∈ c.support, d i • Q.root i) →
    ∃ n : ℤ, ∑ j ∈ Q.orbitIndices τ i, (ζ j + d j) = n

/-- Admissible coordinates are constant on the orbits of simple roots. -/
private theorem IsAdmissible.eq_of_mem_orbitIndices {ζ d : ι → ℚ} (hd : IsAdmissible c τ δ ζ d)
    (hτ : ∀ i ∈ c.support, τ.indexEquiv i ∈ c.support) (hτδ : τ • δ = δ) {i j : ι}
    (hi : i ∈ c.support) (hj : j ∈ Q.orbitIndices τ i) : d j = d i := by
  have hfix : τ • ∑ i ∈ c.support, d i • Q.root i = ∑ i ∈ c.support, d i • Q.root i := by
    have h := hd.smul_eq
    rwa [smul_sub, hτδ, sub_right_inj] at h
  exact apply_eq_of_mem_orbitIndices hτ
    (fun _ hk ↦ apply_indexEquiv_eq_of_weightMap_sum_smul_root_eq hτ hfix hk) hi hj

/-- Among the admissible coordinates there is a smallest one. -/
private theorem exists_isAdmissible_forall_le (hτ : τ ∈ c.basedAut) (hτδ : τ • δ = δ)
    (hδ : δ ∈ dominantChamber Q c) (ζ : ι → ℚ) :
    ∃ d, IsAdmissible c τ δ ζ d ∧
      ∀ d', IsAdmissible c τ δ ζ d' → ∀ i ∈ c.support, d i ≤ d' i := by
  have hτ' := Base.mem_basedAut_iff_forall_mem_support.mp hτ
  -- The least `t ≥ 0` for which the orbit sum of `ζ + t` is an integer.
  let S (i : ι) : ℚ := ∑ j ∈ Q.orbitIndices τ i, ζ j
  let m (i : ι) : ℚ := Int.fract (-S i) / #(Q.orbitIndices τ i)
  have hp (i : ι) : (0 : ℚ) < #(Q.orbitIndices τ i) :=
    Nat.cast_pos.mpr (Q.card_orbitIndices_pos τ i)
  have horb {i j : ι} (hj : j ∈ Q.orbitIndices τ i) : m j = m i := by
    simp only [m, S, orbitIndices_eq_of_mem hj]
  obtain ⟨d, hdm, hdom, hslack⟩ := c.exists_sub_sum_mem_dominantChamber δ m
  have hfix := c.smul_sub_sum_eq_self hτ hτδ (m := m)
    (fun i _ ↦ horb (indexEquiv_mem_orbitIndices_iff.mpr (Q.self_mem_orbitIndices τ i)))
    hdm hdom hslack
  refine ⟨d, ⟨fun i hi ↦ ?_, hdom, hfix, fun i hi hν ↦ ?_⟩, fun d' hd' i hi ↦ ?_⟩
  · exact c.le_of_forall_le_or_coroot'_nonpos (c := 0) (m := m)
      (fun k _ ↦ div_nonneg (Int.fract_nonneg _) (hp k).le) (by simpa using hδ)
      (fun k hk ↦ (hslack k hk).imp ge_of_eq le_of_eq) hi
  · have hd (j : ι) (hj : j ∈ Q.orbitIndices τ i) : d j = m i := by
      have hj' := Base.orbitIndices_subset_support c hτ' hi hj
      refine ((hslack j hj').resolve_right fun h0 ↦
        hν (mem_image_val_wallIndices.mpr ⟨hi, ?_⟩)).trans (horb hj)
      rwa [← coroot'_eq_of_mem_orbitIndices hj (LinearMap.mem_fixedSubmodule_iff.mpr hfix)]
    refine ⟨-⌊-S i⌋, ?_⟩
    rw [sum_add_distrib, sum_congr rfl hd, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (hp i).ne',
      Int.fract]
    push_cast
    ring
  · refine c.le_of_forall_le_or_coroot'_nonpos (m := m) hdm hdom (fun k hk ↦ ?_) hi
    by_cases hwall : Q.coroot' k (δ - ∑ j ∈ c.support, d' j • Q.root j) = 0
    · exact .inr hwall.le
    obtain ⟨n, hn⟩ := hd'.integral k hk fun h ↦ hwall (mem_image_val_wallIndices.mp h).2
    left
    rw [div_le_iff₀ (hp k)]
    rw [sum_add_distrib, sum_congr rfl fun j ↦ hd'.eq_of_mem_orbitIndices hτ' hτδ hk, sum_const,
      nsmul_eq_mul] at hn
    have h1 : -S k = d' k * #(Q.orbitIndices τ k) - n := by
      simp only [S]
      linarith
    rw [h1, Int.fract_sub_intCast]
    exact sub_le_self _ (Int.cast_nonneg
      (Int.floor_nonneg.mpr (mul_nonneg (hd'.nonneg k hk) (hp k).le)))

end Majorant

/-! ### Acceptable Newton points -/

variable {ι M N Γ : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ M] [Module.Finite ℤ M]
  {P : RootPairing ι ℤ M N} [Group Γ] {μ : Γ →* P.Aut} {φ : Γ}

local notation "φQ" => Equiv.baseChangeHom P.flip ℚ (Equiv.autFlip P (μ φ))

variable [Finite ι] [P.flip.IsReduced] {b : P.Base}
  [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]
  [IsSmooth (P.dualGaloisRepresentation μ)]
  {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup}
  {F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N}

/-- **The acceptable Newton points** for a cocharacter `x`: the dominant Newton points `ν ≤ x^◇` of
the elements of the Iwahori–Weyl group with Kottwitz class `x^♯`. -/
def Base.acceptableNewtonPoints (b : P.Base) (μ : Γ →* P.Aut)
    [IsSmooth (P.dualGaloisRepresentation μ)]
    (σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup) (x : N) : Set (ℚ ⊗[ℤ] N) :=
  {ν | (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) ν (b.hodgeDiamond μ x) ∧
    ∃ w : P.extendedAffineWeylGroup, P.hodgeSharp μ (w.val 0) = P.hodgeSharp μ x ∧
      b.dominantNewtonPoint σ w = ν}

/-- A vector is an acceptable Newton point when it is at most `x^◇` and is the dominant Newton point
of an element with Kottwitz class `x^♯`. -/
theorem Base.mem_acceptableNewtonPoints {x : N} {ν : ℚ ⊗[ℤ] N} :
    ν ∈ b.acceptableNewtonPoints μ σ x ↔
      (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) ν (b.hodgeDiamond μ x) ∧
        ∃ w : P.extendedAffineWeylGroup, P.hodgeSharp μ (w.val 0) = P.hodgeSharp μ x ∧
          b.dominantNewtonPoint σ w = ν := Iff.rfl

/-- **The Newton point of a basic element is acceptable.** Suppose that all roots vanish on the
dominant Newton point of `w`, and that the Kottwitz class of `w` is `x^♯`. Then this Newton point is
an acceptable Newton point for `x`. Here `Γ` acts through the powers of `φ` and preserves the base,
`σ` acts as `φ` on the translation parts modulo the coroot lattice, and `σⁿ w = w` for some `n ≠ 0`
for which the `n`-th twisted norm of `w` is a translation. -/
theorem Base.dominantNewtonPoint_mem_acceptableNewtonPoints_of_mem_corootKer
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut)
    (hσ : ∀ f, (σ f).val 0 - (μ φ).coweightEquiv.symm (f.val 0) ∈ P.corootSpan ℤ)
    {w : P.extendedAffineWeylGroup}
    (hw : ∃ n x, P.extendedAffineWeylGroup.subtype.IsNormTranslation σ w n x) {x : N}
    (hx : P.hodgeSharp μ (w.val 0) = P.hodgeSharp μ x)
    (hν : b.dominantNewtonPoint σ w ∈ (P.flip.baseChange ℚ).corootKer) :
    b.dominantNewtonPoint σ w ∈ b.acceptableNewtonPoints μ σ x := by
  refine mem_acceptableNewtonPoints.mpr ⟨?_, w, hx, rfl⟩
  have hspan := (b.hodgeDiamond_sub_dominantNewtonPoint_mem_rootSpan_iff (x := x) hφ hσ hw).mpr
    (by rw [hx, sub_self]; exact .zero)
  have hdom : b.hodgeDiamond μ x - b.dominantNewtonPoint σ w ∈
      dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ) := by
    rw [sub_eq_add_neg, add_mem_dominantChamber_iff_of_forall_coroot'_eq_zero _ _
      fun i _ ↦ mem_corootKer.mp (neg_mem hν) i]
    exact b.hodgeDiamond_mem_dominantChamber (fun γ ↦ Subgroup.zpowers_le.mpr hb (hφ γ)) x
  simpa [rootConeLE_iff_sub_mem_hull] using rootConeLE_zero_of_mem_dominantChamber hdom hspan

/-- The two Hodge invariants of `x` agree modulo the displacement subgroup. -/
private theorem one_tmul_sub_hodgeDiamond_mem_displacementSubgroup
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) {J : Set ι} (x : N) :
    1 ⊗ₜ x - b.hodgeDiamond μ x ∈ (P.flip.baseChange ℚ).displacementSubgroup φQ J := by
  have h₁ := P.one_tmul_sub_one_tmul_mem_displacementSubgroup μ ℚ hφ J
    (P.hodgeSharp_dominantRepresentative μ b x).symm
  -- A vector and its average differ by an element of the coinvariant kernel, which is `(1 - φ) V`.
  have h₂ := smoothAverage_apply_sub_mem_ker ((P.dualGaloisRepresentation μ).baseChange ℚ)
    (hasUnitProOrder_of_algebra ℚ) (1 ⊗ₜ P.flip.dominantRepresentative b.flip x)
  rw [coinvariantsKer_eq_range_of_forall_map_mem_zpowers
    ((P.dualGaloisRepresentation (MonoidHom.id P.Aut)).baseChange ℚ) μ
    (by rw [← baseChange_comp, ← dualGaloisRepresentation_comp, MonoidHom.id_comp]) hφ] at h₂
  obtain ⟨v, hv⟩ := h₂
  rw [LinearMap.sub_apply, LinearMap.id_apply, ← baseChangeHom_dualGaloisAction_smul,
    dualGaloisAction_apply, ← Base.hodgeDiamond_of_mem_dominantChamber b μ
    (P.flip.dominantRepresentative_mem_dominantChamber b.flip x),
    Base.hodgeDiamond_dominantRepresentative] at hv
  convert add_mem h₁ (sub_smul_mem_displacementSubgroup v) using 1
  rw [← neg_sub (φQ • v), hv]
  abel

namespace IsInnerFrobenius

/-- **The integrality criterion for acceptable Newton points.** A vector `ν ≤ x^◇` is an acceptable
Newton point for `x` exactly when it is dominant, it is fixed by `φ`, and `F(0) + x^◇ - ν` lies in
`ℤΦ^∨ + (1 - φ) V + ∑ ℚ αⱼ^∨`, for the simple coroots `αⱼ^∨` with `⟨ν, αⱼ⟩ = 0`. -/
theorem mem_acceptableNewtonPoints_iff (h : P.IsInnerFrobenius (μ φ) σ F)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut) {x : N} {ν : ℚ ⊗[ℤ] N} :
    ν ∈ b.acceptableNewtonPoints μ σ x ↔
      (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) ν (b.hodgeDiamond μ x) ∧
        ν ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ) ∧ φQ • ν = ν ∧
          F 0 + (b.hodgeDiamond μ x - ν) ∈ (P.flip.baseChange ℚ).displacementSubgroup φQ
            (Subtype.val '' (P.flip.baseChange ℚ).wallIndices (b.flip.baseChange ℚ) ν) := by
  rw [Base.mem_acceptableNewtonPoints]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨hν, hφν, hF⟩ ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h₁, h₂⟩ := h.tmul_add_sub_dominantNewtonPoint_mem_displacementSubgroup hb w
    refine ⟨b.dominantNewtonPoint_mem_dominantChamber σ w, h₁, ?_⟩
    have h₃ := sub_mem h₂ (add_mem (P.one_tmul_sub_one_tmul_mem_displacementSubgroup μ ℚ hφ _ hw)
      (one_tmul_sub_hodgeDiamond_mem_displacementSubgroup (b := b) hφ x))
    convert h₃ using 1
    abel
  · have h₃ := add_mem hF (one_tmul_sub_hodgeDiamond_mem_displacementSubgroup (b := b) hφ x)
    obtain ⟨w, hw, hwν⟩ := h.exists_dominantNewtonPoint_eq hb hν hφν (x := x) <| by
      convert h₃ using 1
      abel
    refine ⟨w, ?_, hwν⟩
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_hodgeSharp]
    exact Submodule.mem_sup_left hw

/-- In simple-root coordinates, the acceptable Newton points are given by the admissible
coordinates. -/
private theorem exists_forall_sub_sum_mem_acceptableNewtonPoints_iff
    (h : P.IsInnerFrobenius (μ φ) σ F) (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ))
    (hb : μ φ ∈ b.basedAut) (x : N) :
    ∃ ζ : ι → ℚ, ∀ d : ι → ℚ, b.hodgeDiamond μ x -
        ∑ i ∈ (b.flip.baseChange ℚ).support, d i • (P.flip.baseChange ℚ).root i ∈
          b.acceptableNewtonPoints μ σ x ↔
      IsAdmissible (b.flip.baseChange ℚ) φQ (b.hodgeDiamond μ x) ζ d := by
  set c := b.flip.baseChange ℚ
  have hbQ : φQ ∈ c.basedAut :=
    (Base.baseChangeHom_mem_basedAut_iff ℚ).mpr (Base.autFlip_mem_basedAut_flip_iff.mpr hb)
  -- Modulo `(1 - φ) V`, the vector `F 0` is a combination of the simple coroots, as `F` has a fixed
  -- point.
  obtain ⟨e, he⟩ := h.exists_isFixedPt
  obtain ⟨v, hv⟩ := h.exists_linear_eq
  obtain ⟨ζ, hζ⟩ := c.mem_rootSpan_iff_exists_sum_smul_root.mp
    (weylGroup.smul_sub_mem_rootSpan v (φQ • e))
  refine ⟨-ζ, fun d ↦ ?_⟩
  have hF : F 0 = (e - φQ • e) - ∑ i ∈ c.support, ζ i • (P.flip.baseChange ℚ).root i := by
    have h1 := F.apply_eq_linear_add_apply_zero e
    rw [he.eq, hv] at h1
    rw [← hζ, sub_sub_sub_cancel_right]
    exact eq_sub_of_add_eq' h1.symm
  set ν := b.hodgeDiamond μ x - ∑ i ∈ c.support, d i • (P.flip.baseChange ℚ).root i with hν
  have hsum : F 0 + (b.hodgeDiamond μ x - ν) = (e - φQ • e) +
      ∑ i ∈ c.support, (-ζ + d) i • (P.flip.baseChange ℚ).root i := by
    simp only [hF, hν, Pi.add_apply, Pi.neg_apply, add_smul, neg_smul, sum_add_distrib,
      sum_neg_distrib]
    abel
  have hcone : (P.flip.baseChange ℚ).rootConeLE c ν (b.hodgeDiamond μ x) ↔
      ∀ i ∈ c.support, 0 ≤ d i := by
    rw [← rootConeLE_zero_sum_smul_root_iff, rootConeLE_iff_sub_mem_hull,
      rootConeLE_iff_sub_mem_hull, hν, sub_sub_cancel, sub_zero]
  rw [h.mem_acceptableNewtonPoints_iff hφ hb, hcone, hsum,
    add_mem_cancel_left (sub_smul_mem_displacementSubgroup e)]
  have hbQ' := Base.mem_basedAut_iff_forall_mem_support.mp hbQ
  have hint (hφν : φQ • ν = ν) := Base.sum_smul_root_mem_displacementSubgroup_iff hbQ'
    (fun i hi ↦ (mem_image_val_wallIndices.mp hi).1)
    (indexEquiv_mem_image_val_wallIndices_iff hbQ' hφν) (-ζ + d)
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, (hint h₃).mp h₄⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, (hint h₃).mpr h₄⟩⟩

/-- **The acceptable Newton points have a unique maximum.** If `F` is an inner form of the based
automorphism `φ` and `Γ` acts through the powers of `φ`, there is exactly one acceptable Newton
point for `x` that dominates all the others. -/
theorem existsUnique_acceptableNewtonPoints_forall_rootConeLE (h : P.IsInnerFrobenius (μ φ) σ F)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut) (x : N) :
    ∃! ν, ν ∈ b.acceptableNewtonPoints μ σ x ∧ ∀ ν' ∈ b.acceptableNewtonPoints μ σ x,
      (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) ν' ν := by
  have hbQ : φQ ∈ (b.flip.baseChange ℚ).basedAut :=
    (Base.baseChangeHom_mem_basedAut_iff ℚ).mpr (Base.autFlip_mem_basedAut_flip_iff.mpr hb)
  have hμ (γ : Γ) : μ γ ∈ b.basedAut := (Subgroup.zpowers_le.mpr hb) (hφ γ)
  obtain ⟨ζ, hζ⟩ := h.exists_forall_sub_sum_mem_acceptableNewtonPoints_iff hφ hb x
  obtain ⟨d, hd, hmin⟩ := exists_isAdmissible_forall_le hbQ
    (b.baseChangeHom_autFlip_smul_hodgeDiamond_eq_self μ φ x)
    (b.hodgeDiamond_mem_dominantChamber hμ x) ζ
  refine existsUnique_of_exists_of_unique ⟨_, (hζ d).mpr hd, fun ν' hν' ↦ ?_⟩
    fun ν₁ ν₂ h₁ h₂ ↦ rootConeLE_antisymm _ _ (h₂.2 _ h₁.1) (h₁.2 _ h₂.1)
  obtain ⟨d', -, hd'⟩ := (rootConeLE_iff_exists_nonneg _ _).mp hν'.1
  obtain rfl : ν' = _ := (sub_sub_cancel _ _).symm.trans (congrArg _ hd')
  refine (rootConeLE_iff_exists_nonneg _ _).mpr ⟨d' - d, fun i hi ↦
    sub_nonneg.mpr (hmin d' ((hζ d').mp hν') i hi), ?_⟩
  simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
  abel

/-- **The bound `x^◇` is attained** by an acceptable Newton point exactly when `F(0)` lies in
`ℤΦ^∨ + (1 - φ) V + ∑ ℚ αⱼ^∨`, for the simple coroots `αⱼ^∨` with `⟨x^◇, αⱼ⟩ = 0`. The maximal
acceptable Newton point is then `x^◇`. -/
theorem hodgeDiamond_mem_acceptableNewtonPoints_iff (h : P.IsInnerFrobenius (μ φ) σ F)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut) (x : N) :
    b.hodgeDiamond μ x ∈ b.acceptableNewtonPoints μ σ x ↔
      F 0 ∈ (P.flip.baseChange ℚ).displacementSubgroup φQ
        (Subtype.val ''
          (P.flip.baseChange ℚ).wallIndices (b.flip.baseChange ℚ) (b.hodgeDiamond μ x)) := by
  have hμ (γ : Γ) : μ γ ∈ b.basedAut := (Subgroup.zpowers_le.mpr hb) (hφ γ)
  rw [h.mem_acceptableNewtonPoints_iff hφ hb, sub_self, add_zero,
    and_iff_right (rootConeLE_refl ..),
    and_iff_right (b.hodgeDiamond_mem_dominantChamber hμ x),
    and_iff_right (b.baseChangeHom_autFlip_smul_hodgeDiamond_eq_self μ φ x)]

/-- If `F` fixes the origin, as for a quasi-split group, the maximal acceptable Newton point is
`x^◇`. -/
theorem hodgeDiamond_mem_acceptableNewtonPoints (h : P.IsInnerFrobenius (μ φ) σ F)
    (hφ : ∀ γ, μ γ ∈ Subgroup.zpowers (μ φ)) (hb : μ φ ∈ b.basedAut) (hF : F 0 = 0) (x : N) :
    b.hodgeDiamond μ x ∈ b.acceptableNewtonPoints μ σ x :=
  (h.hodgeDiamond_mem_acceptableNewtonPoints_iff hφ hb x).mpr (by rw [hF]; exact zero_mem _)

end IsInnerFrobenius

end RootPairing
