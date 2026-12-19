/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# The weighted pairing and discriminant quotient of a square-zero cycle

For a square-zero cycle `C : SquareZeroCycle L n`, let `E = L.isotropicQuotient C.nullClass`,
`Mbar = C.isotropicQuotientCycle`, and `R = C.isotropicQuotientOrthogonal = Mbar^⊥`. This file
defines the saturation `Mbar^sat` of `Mbar` in `E`, the weighted pairing `c : E →ₗ[ℤ] ZMod n` given
by `c(w) = ∑ i, i * (Dbar_i · w)`, the restriction map `E →ₗ[ℤ] R^*` given by `w ↦ (κ ↦ -(w · κ))`,
and the map `b : R →ₗ[ℤ] R^*` given by `b(η)(κ) = -(κ · η)`.

When `L` is nondegenerate, the kernel of `w ↦ (-(w · -)|_R, c(w))` is `Mbar` and the image of
`Mbar^sat` under `c` is `(n / s)ℤ / nℤ`. When `L` is unimodular, `E → R^*` is surjective, the image
of `E` under `c` is `sℤ / nℤ`, and `w ↦ c(w) mod c(Mbar^sat)` induces an isomorphism
`R^* / b(R) ≃ₗ[ℤ] (sℤ / nℤ) / ((n / s)ℤ / nℤ)` of cardinality `n / s ^ 2`.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. 114 (1981).
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560.
-/

public section

open Module Submodule

namespace TauCeti.IntegralLattice.SquareZeroCycle

universe u

section Generic

variable {A B C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C']

private noncomputable def linearEquivOfSurjKerEq {f : A →ₗ[ℤ] B} {g : A →ₗ[ℤ] C'}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : LinearMap.ker f = LinearMap.ker g) : B ≃ₗ[ℤ] C' :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg))

private theorem linearEquivOfSurjKerEq_apply {f : A →ₗ[ℤ] B} {g : A →ₗ[ℤ] C'}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : LinearMap.ker f = LinearMap.ker g) (a : A) :
    linearEquivOfSurjKerEq hf hg hker (f a) = g a := by
  have h1 : (f.quotKerEquivOfSurjective hf).symm (f a) = Submodule.Quotient.mk a :=
    (f.quotKerEquivOfSurjective hf).injective (by
      rw [LinearEquiv.apply_symm_apply, LinearMap.quotKerEquivOfSurjective_apply_mk])
  dsimp only [linearEquivOfSurjKerEq, LinearEquiv.trans_apply]
  rw [h1, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

private theorem surjective_integralForm_compl₂_of_isUnimodular {W : Type*} [AddCommGroup W]
    [Module ℚ W] (E' : IntegralLattice W) (hE' : E'.IsUnimodular) (S : Submodule ℤ E')
    (hsat : Module.IsTorsionFree ℤ (E' ⧸ S)) :
    Function.Surjective (E'.integralForm.compl₂ S.subtype) := by
  have : E'.IsNondegenerate := ⟨hE'.nondegenerate⟩
  obtain ⟨T, hST⟩ := (Submodule.exists_isCompl_iff_isTorsionFree_quotient S).mpr hsat
  intro f
  obtain ⟨w, hw⟩ := (E'.isUnimodular_iff_integralForm_bijective.mp hE').2
    (f.comp (S.projectionOnto T hST))
  exact ⟨w, LinearMap.ext fun s ↦ by
    simpa [Submodule.projectionOnto_apply_left] using LinearMap.congr_fun hw (s : E')⟩

private theorem natCard_dual_quotient_range_integralForm {W : Type*} [AddCommGroup W]
    [Module ℚ W] (E' : IntegralLattice W) (S : Submodule ℤ E')
    [(E'.restrict S).IsNondegenerate] :
    Nat.card (Module.Dual ℤ S ⧸ LinearMap.range (E'.integralForm.restrict S)) =
      (E'.restrict S).discriminant := by
  let eD : Module.Dual ℤ S ≃ₗ[ℤ] (E'.restrict S).dualCarrier :=
    (LinearEquiv.dualMap (E'.restrictCarrierEquiv S).symm).trans
      (E'.restrict S).dualPairingEquiv.symm
  have heD (f : Module.Dual ℤ S) (t : S) :
      ((E'.restrict S).dualPairingEquiv (eD f) (E'.restrictCarrierEquiv S t) : ℚ) = f t := by
    simp [eD]
  have hmap : (LinearMap.range (E'.integralForm.restrict S)).map eD.toLinearMap =
      (E'.restrict S).carrierInDual := by
    ext z; rw [Submodule.mem_map_equiv, LinearMap.mem_range, (E'.restrict S).mem_carrierInDual_iff]
    constructor
    · rintro ⟨s, hs⟩
      have hz : z = ⟨(E'.restrictCarrierEquiv S s).val,
          (E'.restrict S).le_dualCarrier (E'.restrictCarrierEquiv S s).property⟩ :=
        (E'.restrict S).dualPairingEquiv.injective <| LinearMap.ext fun y ↦ by
          obtain ⟨t, rfl⟩ := (E'.restrictCarrierEquiv S).surjective y
          apply Int.cast_injective (α := ℚ)
          rw [← LinearEquiv.apply_symm_apply eD z, heD, ← hs,
            (E'.restrict S).dualPairingEquiv_cast, ← (E'.restrict S).integralForm_cast,
            integralForm_restrictCarrierEquiv]
          rfl
      rw [hz]; exact (E'.restrictCarrierEquiv S s).property
    · intro hz
      obtain ⟨s, hs⟩ := (E'.restrictCarrierEquiv S).surjective ⟨z.val, hz⟩
      refine ⟨s, LinearMap.ext fun t ↦ Int.cast_injective (α := ℚ) ?_⟩
      have hcast := (E'.restrict S).dualPairingEquiv_cast z (E'.restrictCarrierEquiv S t)
      have hlhs : ((E'.restrict S).dualPairingEquiv z (E'.restrictCarrierEquiv S t) : ℚ) =
          ((eD.symm z) t : ℚ) := by rw [← heD (eD.symm z) t, LinearEquiv.apply_symm_apply]
      rw [hlhs] at hcast
      rw [hcast, ← congrArg Subtype.val hs, ← (E'.restrict S).integralForm_cast,
        integralForm_restrictCarrierEquiv]
      rfl
  rw [Nat.card_congr (Submodule.Quotient.equiv _ _ eD hmap).toEquiv,
    (E'.restrict S).natCard_discriminantGroup]

private theorem natCard_range_integralForm_quotient_comap_aux {W : Type*} [AddCommGroup W]
    [Module ℚ W] (E' : IntegralLattice W) {M S R : Submodule ℤ E'}
    (hMS : M ≤ S) (hSR : S ≤ E'.integralForm.orthogonal R)
    (hdisj : Disjoint R (E'.integralForm.orthogonal R))
    (hR : ∀ x : E', (∀ m ∈ M, E'.integralForm m x = 0) → x ∈ R)
    [(E'.restrict S).IsNondegenerate] :
    Nat.card (LinearMap.range (E'.integralForm.restrict S) ⧸
      ((LinearMap.range (E'.integralForm.restrict M)).comap
        (Submodule.inclusion hMS).dualMap).submoduleOf
        (LinearMap.range (E'.integralForm.restrict S))) =
      Nat.card (S ⧸ M.submoduleOf S) := by
  let g := (E'.integralForm.restrict S).rangeRestrict
  have hginj : Function.Injective g := fun x y hxy ↦ by
    have hnd := (nondegenerate_integralForm_iff (E'.restrict S)).mpr
      (E'.restrict S).form_nondegenerate
    apply (E'.restrictCarrierEquiv S).injective; apply sub_eq_zero.mp; apply hnd.1; intro z
    obtain ⟨t, rfl⟩ := (E'.restrictCarrierEquiv S).surjective z
    rw [map_sub, LinearMap.sub_apply, integralForm_restrictCarrierEquiv,
      integralForm_restrictCarrierEquiv]
    exact sub_eq_zero.mpr (LinearMap.congr_fun (congrArg Subtype.val hxy) t)
  let eg := LinearEquiv.ofBijective g ⟨hginj, LinearMap.surjective_rangeRestrict _⟩
  have hmap : (M.submoduleOf S).map eg.toLinearMap =
      ((LinearMap.range (E'.integralForm.restrict M)).comap
        (Submodule.inclusion hMS).dualMap).submoduleOf
        (LinearMap.range (E'.integralForm.restrict S)) := by
    ext ⟨f, hf⟩; simp only [Submodule.mem_map, Submodule.mem_submoduleOf, Submodule.mem_comap]
    refine ⟨fun ⟨x, hxM, hxf⟩ ↦ ⟨⟨x.val, hxM⟩, LinearMap.ext fun y ↦
      LinearMap.congr_fun (congrArg Subtype.val hxf) (Submodule.inclusion hMS y)⟩, ?_⟩
    rintro ⟨⟨u, huM⟩, hu⟩
    obtain ⟨x, hx⟩ := eg.surjective ⟨f, hf⟩
    have hsub : x.val - u ∈ R := hR _ fun m hm ↦ by
      have h1 := LinearMap.congr_fun (congrArg Subtype.val hx) ⟨m, hMS hm⟩
      have h2 := LinearMap.congr_fun hu ⟨m, hm⟩
      rw [map_sub, E'.isSymm_integralForm.eq m x.val, E'.isSymm_integralForm.eq m u]
      exact sub_eq_zero.mpr (h1.trans h2.symm)
    have hxu : x.val = u := sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ hsub
      ((E'.integralForm.orthogonal R).sub_mem (hSR x.property) (hSR (hMS huM))))
    exact ⟨x, hxu.symm ▸ huM, hx⟩
  exact (Nat.card_congr (Submodule.Quotient.equiv _ _ eg hmap).toEquiv).symm

private theorem submodule_zmod_toAddSubgroup_eq_zmultiples {n : ℕ} [NeZero n]
    {S : Submodule ℤ (ZMod n)} {d : ℕ} (hd : d ∣ n) (hcard : Nat.card S = d) :
    S.toAddSubgroup = AddSubgroup.zmultiples ((n / d : ℕ) : ZMod n) := by
  have hcard' : Nat.card (AddSubgroup.zmultiples ((n / d : ℕ) : ZMod n)) = d := by
    rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne n),
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd (NeZero.ne n)]
  exact IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr (hcard.trans hcard'.symm)

private theorem nat_mul_eq_div_of_sq_mul {n s k : ℕ} (hs : 0 < s) (hn : n = s ^ 2 * k) :
    k * s = n / s := by
  rw [hn, show s ^ 2 * k = s * (k * s) by ring, Nat.mul_div_cancel_left _ hs]

private theorem nat_eq_div_sq_of_mul_eq_div {a n s k : ℕ} (hs : 0 < s) (hn : n = s ^ 2 * k)
    (h : a * s = n / s) : a = n / s ^ 2 := by
  rw [hn, Nat.mul_div_cancel_left _ (pow_pos hs 2)]
  rw [← nat_mul_eq_div_of_sq_mul hs hn] at h
  exact Nat.eq_of_mul_eq_mul_right hs h

end Generic

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)
local notation "E" => L.isotropicQuotient C.nullClass

/-! ## Saturation of `Mbar` in `E` and restriction isometries -/

/-- The saturation `Mbar^sat` of `Mbar` inside `E`. -/
noncomputable def isotropicQuotientSaturation : Submodule ℤ E :=
  Submodule.saturation (nonZeroDivisors ℤ) C.isotropicQuotientCycle

/-- Unfolding `isotropicQuotientSaturation`. -/
theorem isotropicQuotientSaturation_def :
    C.isotropicQuotientSaturation =
      Submodule.saturation (nonZeroDivisors ℤ) C.isotropicQuotientCycle := (rfl)

/-- `Mbar` is contained in its saturation `Mbar^sat`. -/
theorem isotropicQuotientCycle_le_isotropicQuotientSaturation :
    C.isotropicQuotientCycle ≤ C.isotropicQuotientSaturation :=
  fun _ ↦ Submodule.mem_saturation_of_mem

/-- Inside `E`, `Mbar^sat` equals `R^⊥ = Mbar^⊥⊥`. -/
theorem isotropicQuotientSaturation_eq_orthogonal_orthogonal :
    C.isotropicQuotientSaturation =
      (E).integralForm.orthogonal C.isotropicQuotientOrthogonal := by
  rw [isotropicQuotientSaturation_def, C.isotropicQuotientOrthogonal_eq_orthogonal,
    (E).orthogonal_orthogonal_eq_saturation]

/-- `Mbar^sat` is the image of `M^sat ∩ δ^⊥` under `isotropicQuotientMap`. -/
theorem isotropicQuotientSaturation_eq_map [L.IsNondegenerate] :
    C.isotropicQuotientSaturation =
      (C.saturationSubmodule.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass) := by
  ext w; rw [isotropicQuotientSaturation_def, Submodule.mem_saturation_iff]
  constructor
  · rintro ⟨k, hk, hkw⟩
    obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective P w
    rw [C.isotropicQuotientCycle_eq_map] at hkw
    obtain ⟨y, hy, hyx⟩ := hkw
    have hdiff : L.isotropicQuotientMap C.nullClass (k • x - y) = 0 := by
      rw [map_sub, map_zsmul, hyx, sub_self]
    rw [L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullClass] at hdiff
    have hkx : k • x.val ∈ C.spanSubmodule := by
      simpa [sub_add_cancel] using C.spanSubmodule.add_mem hy (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr C.nullClass_mem_spanSubmodule) hdiff)
    exact ⟨x, (C.mem_saturationSubmodule_iff x.val).mpr
      ⟨k, mem_nonZeroDivisors_iff_ne_zero.mp hk, hkx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hkx⟩ := (C.mem_saturationSubmodule_iff x.val).mp hx
    exact ⟨k, mem_nonZeroDivisors_iff_ne_zero.mpr hk, by
      rw [← map_zsmul, C.isotropicQuotientCycle_eq_map]; exact ⟨k • x, hkx, rfl⟩⟩

/-- `Mbar^sat` is nondegenerate inside `E`. -/
instance instIsNondegenerateRestrictIsotropicQuotientSaturation :
    ((E).restrict C.isotropicQuotientSaturation).IsNondegenerate := by
  rw [C.isotropicQuotientSaturation_eq_orthogonal_orthogonal]
  exact ((E).isNondegenerate_restrict_orthogonal_iff C.isotropicQuotientOrthogonal).mpr
    C.instIsNondegenerateRestrictIsotropicQuotientOrthogonal

private noncomputable def restrictQuotientMap {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass)) :
    S →ₗ[ℤ] T :=
  LinearMap.codRestrict T
    ((L.isotropicQuotientMap C.nullClass).comp (Submodule.inclusion hSP)) fun x ↦ by
      rw [hT]; exact ⟨Submodule.inclusion hSP x, x.property, rfl⟩

private theorem restrictQuotientMap_surjective {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass)) :
    Function.Surjective (C.restrictQuotientMap hSP hT) := fun ⟨_, hw⟩ ↦ by
  rw [hT] at hw; obtain ⟨⟨x, _⟩, hxS, rfl⟩ := hw; exact ⟨⟨x, hxS⟩, Subtype.ext rfl⟩

private theorem ker_restrictQuotientMap [L.IsNondegenerate] {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass))
    (hker : LinearMap.ker (L.restrictRadicalQuotientMap S) =
      (ℤ ∙ C.nullClass).comap S.subtype) :
    LinearMap.ker (C.restrictQuotientMap hSP hT) =
      LinearMap.ker (L.restrictRadicalQuotientMap S) := by
  rw [hker]; ext ⟨x, hxS⟩
  have h : C.restrictQuotientMap hSP hT ⟨x, hxS⟩ = 0 ↔
      L.isotropicQuotientMap C.nullClass (Submodule.inclusion hSP ⟨x, hxS⟩) = 0 :=
    Subtype.ext_iff
  rw [LinearMap.mem_ker, h, Submodule.mem_comap, Submodule.coe_subtype]
  exact L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullClass
    (Submodule.inclusion hSP ⟨x, hxS⟩)

private noncomputable def radicalQuotientIsometryRestrictOfLe [L.IsNondegenerate]
    {S : Submodule ℤ L} (hSP : S ≤ P)
    {T : Submodule ℤ E} (hT : T = (S.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass))
    (hker : LinearMap.ker (L.restrictRadicalQuotientMap S) =
      (ℤ ∙ C.nullClass).comap S.subtype) :
    Isometry (L.restrict S).radicalQuotient ((E).restrict T) :=
  Isometry.ofCarrierEquiv
    ((linearEquivOfSurjKerEq (L.restrictRadicalQuotientMap_surjective S)
      (C.restrictQuotientMap_surjective hSP hT)
      (C.ker_restrictQuotientMap hSP hT hker).symm).trans ((E).restrictCarrierEquiv T))
    fun a b ↦ by
      obtain ⟨x, rfl⟩ := L.restrictRadicalQuotientMap_surjective S a
      obtain ⟨y, rfl⟩ := L.restrictRadicalQuotientMap_surjective S b
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        linearEquivOfSurjKerEq_apply, linearEquivOfSurjKerEq_apply,
        integralForm_restrictCarrierEquiv]
      exact (L.integralForm_restrictRadicalQuotientMap P _ _).trans
        (L.integralForm_restrictRadicalQuotientMap S x y).symm

/-- Isometry identifying `M / ℤδ` with `Mbar ⊆ E`. -/
noncomputable def cycleQuotientIsometryRestrict [L.IsNondegenerate] :
    Isometry C.cycleQuotientLattice ((E).restrict C.isotropicQuotientCycle) :=
  C.radicalQuotientIsometryRestrictOfLe (C.nullOrthogonal_def ▸ C.spanSubmodule_le_nullOrthogonal)
    C.isotropicQuotientCycle_eq_map C.ker_toCycleQuotient

/-- Isometry identifying `M^sat / ℤδ` with `Mbar^sat ⊆ E`. -/
noncomputable def saturatedCycleQuotientIsometryRestrict [L.IsNondegenerate] :
    Isometry C.saturatedCycleQuotientLattice ((E).restrict C.isotropicQuotientSaturation) :=
  C.radicalQuotientIsometryRestrictOfLe
    (C.nullOrthogonal_def ▸ C.saturationSubmodule_le_nullOrthogonal)
    C.isotropicQuotientSaturation_eq_map C.ker_toSaturatedCycleQuotient

/-- The discriminant of `Mbar` in `E` is `n`. -/
@[simp]
theorem discriminant_restrict_isotropicQuotientCycle [L.IsNondegenerate] :
    ((E).restrict C.isotropicQuotientCycle).discriminant = n := by
  rw [← C.cycleQuotientIsometryRestrict.discriminant_eq, C.discriminant_cycleQuotientLattice]

/-- The discriminant of `Mbar^sat` satisfies `disc(Mbar^sat) * s ^ 2 = n`. -/
theorem discriminant_restrict_isotropicQuotientSaturation_mul_sq [L.IsNondegenerate] :
    ((E).restrict C.isotropicQuotientSaturation).discriminant * C.saturationIndex ^ 2 = n := by
  rw [← C.saturatedCycleQuotientIsometryRestrict.discriminant_eq]
  exact C.discriminant_saturatedCycleQuotientLattice_mul_saturationIndex_sq

/-- The index `[Mbar^sat : Mbar]` equals the saturation index `s`. -/
theorem natCard_quotient_isotropicQuotientSaturation [L.IsNondegenerate] :
    Nat.card (C.isotropicQuotientSaturation ⧸
      C.isotropicQuotientCycle.submoduleOf C.isotropicQuotientSaturation) = C.saturationIndex :=
  (Submodule.natCard_quotient_submoduleOf C.isotropicQuotientCycle
    C.isotropicQuotientSaturation).trans (by
    rw [isotropicQuotientSaturation_def, Submodule.relIndex_saturation,
      C.natCard_torsion_isotropicQuotientCycle])

/-! ## The weighted pairing `c : E →ₗ[ℤ] ZMod n` and exact image of `Mbar → ℤ^n` -/

/-- The weighted pairing `c : E →ₗ[ℤ] ZMod n`, `c(w) = ∑ i, i * (Dbar_i · w)`. -/
noncomputable def weightedPairing : E →ₗ[ℤ] ZMod n where
  toFun w := ∑ i : ZMod n, i * (((E).integralForm (C.isotropicQuotientComp i) w : ℤ) : ZMod n)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_zsmul, zsmul_eq_mul, smul_eq_mul, Int.cast_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit formula for `weightedPairing`. -/
theorem weightedPairing_apply (w : E) :
    C.weightedPairing w =
      ∑ i : ZMod n, i * (((E).integralForm (C.isotropicQuotientComp i) w : ℤ) : ZMod n) := (rfl)

/-- Every cycle component lies in the kernel of `weightedPairing`. -/
@[simp]
theorem weightedPairing_isotropicQuotientComp (j : ZMod n) :
    C.weightedPairing (C.isotropicQuotientComp j) = 0 := by
  rw [weightedPairing_apply]
  simp only [C.integralForm_isotropicQuotientComp, C.integralForm_comp]
  have hterm (i : ZMod n) :
      i * ((-2 * (if i = j then (1 : ℤ) else 0) + (if j = i + 1 then 1 else 0) +
        (if j = i - 1 then 1 else 0) : ℤ) : ZMod n) =
      (if i = j then -2 * i else 0) + (if i = j - 1 then i else 0) +
        (if i = j + 1 then i else 0) := by
    have h1 : (j = i + 1) ↔ (i = j - 1) := by constructor <;> rintro rfl <;> abel
    have h2 : (j = i - 1) ↔ (i = j + 1) := by constructor <;> rintro rfl <;> abel
    simp only [h1, h2]; push_cast; split_ifs <;> ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- The cycle sublattice `Mbar` lies in the kernel of `weightedPairing`. -/
theorem isotropicQuotientCycle_le_ker_weightedPairing :
    C.isotropicQuotientCycle ≤ LinearMap.ker C.weightedPairing := by
  rw [C.isotropicQuotientCycle_eq_span, Submodule.span_le]
  rintro _ ⟨j, rfl⟩; exact C.weightedPairing_isotropicQuotientComp j

/-- `R = Mbar^⊥` lies in the kernel of `weightedPairing`. -/
theorem isotropicQuotientOrthogonal_le_ker_weightedPairing :
    C.isotropicQuotientOrthogonal ≤ LinearMap.ker C.weightedPairing := fun w hw ↦ by
  rw [LinearMap.mem_ker, weightedPairing_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(C.mem_isotropicQuotientOrthogonal_iff w).mp hw i]; simp

private theorem exists_antidiff_of_sum_eq_zero (b : ZMod n → ℤ)
    (hb_sum : ∑ j : ZMod n, b j = 0) :
    ∃ a : ZMod n → ℤ, ∀ j : ZMod n, a (j + 1) - a j = b j := by
  refine ⟨fun j ↦ ∑ k ∈ Finset.range j.val, b k, fun j ↦ ?_⟩
  dsimp only
  by_cases hlt : j.val + 1 < n
  · have : Fact (1 < n) := ⟨by omega⟩
    have hj1 : (j + 1).val = j.val + 1 := by
      rw [ZMod.val_add j 1, ZMod.val_one, Nat.mod_eq_of_lt hlt]
    rw [hj1, Finset.sum_range_succ, add_sub_cancel_left, ZMod.natCast_zmod_val]
  · have hlast : j.val + 1 = n := by have := ZMod.val_lt j; omega
    have hj1 : (j + 1).val = 0 := by
      by_cases hn : n = 1
      · subst hn; exact (ZMod.val_eq_zero _).mpr (Subsingleton.elim _ _)
      · have : Fact (1 < n) := ⟨by omega⟩
        rw [ZMod.val_add j 1, ZMod.val_one, hlast, Nat.mod_self]
    have hsum_range : ∑ k ∈ Finset.range n, b k = 0 := by
      rw [Finset.sum_range, Fintype.sum_equiv (ZMod.finEquiv n) _ b
        (fun m ↦ by simp [ZMod.finEquiv_apply]), hb_sum]
    have hsplit : (∑ k ∈ Finset.range j.val, b k) + b j = 0 := by
      simpa [hlast, ZMod.natCast_zmod_val] using
        (Finset.sum_range_succ (fun k : ℕ ↦ b k) j.val).symm.trans (hlast.symm ▸ hsum_range)
    rw [hj1, Finset.range_zero, Finset.sum_empty]
    linarith

private theorem exists_zero_sum_diff_eq (v : ZMod n → ℤ)
    (hsum : ∑ j : ZMod n, v j = 0)
    (hw : ∑ j : ZMod n, j * (v j : ZMod n) = 0) :
    ∃ b : ZMod n → ℤ, (∑ j : ZMod n, b j = 0) ∧ ∀ j : ZMod n, b j - b (j - 1) = v j := by
  have hsum_shift : ∑ j : ZMod n, v (j + 1) = 0 :=
    (Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ v fun _ ↦ rfl).trans hsum
  obtain ⟨b0, hb0'⟩ := exists_antidiff_of_sum_eq_zero (fun j ↦ v (j + 1)) hsum_shift
  have hb0 (j : ZMod n) : b0 j - b0 (j - 1) = v j := by simpa using hb0' (j - 1)
  have hdvd : (n : ℤ) ∣ ∑ j : ZMod n, b0 j := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp ?_
    have hparts : -∑ j : ZMod n, (b0 j : ZMod n) = ∑ j : ZMod n, j * (v j : ZMod n) := by
      simp_rw [← hb0, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      have hreindex : ∑ j : ZMod n, j * (b0 (j - 1) : ZMod n) =
          ∑ j : ZMod n, (j + 1) * (b0 j : ZMod n) :=
        Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun j ↦ by simp
      rw [hreindex, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    push_cast
    exact neg_eq_zero.mp (hparts.trans hw)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨fun j ↦ b0 j - q, ?_, fun j ↦ by simpa using hb0 j⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, hq]
  ring

/-- Every vector `v : ZMod n → ℤ` with sum `0` and weighted sum `0` modulo `n` is realized as
`j ↦ Dbar_j · u` for some `u ∈ Mbar`. -/
theorem exists_mem_isotropicQuotientCycle_integralForm_eq (v : ZMod n → ℤ)
    (hsum : ∑ j : ZMod n, v j = 0)
    (hw : ∑ j : ZMod n, j * (v j : ZMod n) = 0) :
    ∃ u ∈ C.isotropicQuotientCycle,
      ∀ j : ZMod n, (E).integralForm (C.isotropicQuotientComp j) u = v j := by
  obtain ⟨b, hb_sum, hb_diff⟩ := exists_zero_sum_diff_eq v hsum hw
  obtain ⟨a, ha_diff⟩ := exists_antidiff_of_sum_eq_zero b hb_sum
  refine ⟨∑ k : ZMod n, a k • C.isotropicQuotientComp k,
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (C.isotropicQuotientComp_mem_isotropicQuotientCycle k), fun j ↦ ?_⟩
  rw [map_sum]
  simp only [map_zsmul, smul_eq_mul, C.integralForm_isotropicQuotientComp, C.integralForm_comp]
  have hterm (k : ZMod n) :
      a k * (-2 * (if j = k then 1 else 0) + (if k = j + 1 then 1 else 0) +
        (if k = j - 1 then 1 else 0)) =
      (if j = k then -2 * a k else 0) + (if k = j + 1 then a k else 0) +
        (if k = j - 1 then a k else 0) := by split_ifs <;> ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have h2 := ha_diff (j - 1); rw [sub_add_cancel] at h2
  linarith [ha_diff j, hb_diff j]

/-! ## Dual restriction `E → R^*`, map `b : R → R^*`, and the quotient `R^* / b(R)` -/

/-- The restriction map `E →ₗ[ℤ] R^*`, `w ↦ (κ ↦ -(w · κ))`. -/
noncomputable def negPairingOnOrthogonal :
    E →ₗ[ℤ] Module.Dual ℤ C.isotropicQuotientOrthogonal :=
  (-(E).integralForm).compl₂ C.isotropicQuotientOrthogonal.subtype

/-- Evaluation of `negPairingOnOrthogonal`. -/
@[simp]
theorem negPairingOnOrthogonal_apply (w : E) (κ : C.isotropicQuotientOrthogonal) :
    C.negPairingOnOrthogonal w κ = -(E).integralForm w κ := (rfl)

/-- The map `b : R →ₗ[ℤ] R^*`, `b(η)(κ) = -(κ · η)`. -/
noncomputable def negDualMap :
    C.isotropicQuotientOrthogonal →ₗ[ℤ] Module.Dual ℤ C.isotropicQuotientOrthogonal :=
  C.negPairingOnOrthogonal.comp C.isotropicQuotientOrthogonal.subtype

/-- Evaluation of `negDualMap`. -/
@[simp]
theorem negDualMap_apply (η κ : C.isotropicQuotientOrthogonal) :
    C.negDualMap η κ = -(E).integralForm κ η :=
  congrArg Neg.neg ((E).isSymm_integralForm.eq η κ)

/-- `b : R → R^*` is injective because `R` is nondegenerate. -/
theorem negDualMap_injective : Function.Injective C.negDualMap := by
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr fun η hη ↦ ?_
  have hnd := (nondegenerate_integralForm_iff ((E).restrict C.isotropicQuotientOrthogonal)).mpr
    ((E).restrict C.isotropicQuotientOrthogonal).form_nondegenerate
  apply ((E).restrictCarrierEquiv C.isotropicQuotientOrthogonal).map_eq_zero_iff.mp
  apply hnd.2; intro κ
  obtain ⟨κ', rfl⟩ := ((E).restrictCarrierEquiv C.isotropicQuotientOrthogonal).surjective κ
  rw [integralForm_restrictCarrierEquiv]
  simpa [negDualMap_apply] using LinearMap.congr_fun (LinearMap.mem_ker.mp hη) κ'

/-- The combined map `E →ₗ[ℤ] R^* × ZMod n`, `w ↦ (-(w · -)|_R, c(w))`. -/
noncomputable def dualProdWeightedPairing :
    E →ₗ[ℤ] Module.Dual ℤ C.isotropicQuotientOrthogonal × ZMod n :=
  C.negPairingOnOrthogonal.prod C.weightedPairing

/-- Evaluation of `dualProdWeightedPairing`. -/
@[simp]
theorem dualProdWeightedPairing_apply (w : E) :
    C.dualProdWeightedPairing w = (C.negPairingOnOrthogonal w, C.weightedPairing w) := (rfl)

/-- The kernel of `E → R^*` is `Mbar^sat`. -/
theorem ker_negPairingOnOrthogonal :
    LinearMap.ker C.negPairingOnOrthogonal = C.isotropicQuotientSaturation := by
  rw [C.isotropicQuotientSaturation_eq_orthogonal_orthogonal]
  ext w
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, negPairingOnOrthogonal_apply,
    LinearMap.zero_apply, neg_eq_zero, LinearMap.BilinForm.mem_orthogonal_iff]
  exact ⟨fun h κ hκ ↦ (E).isSymm_integralForm.eq w κ ▸ h ⟨κ, hκ⟩,
    fun h ⟨κ, hκ⟩ ↦ (E).isSymm_integralForm.eq κ w ▸ h κ hκ⟩

/-- A vector `w ∈ E` with `c(w) = 0` differs from a vector of `Mbar` by an element of `R`. -/
theorem exists_mem_isotropicQuotientCycle_sub_mem_orthogonal {w : E}
    (hw : C.weightedPairing w = 0) :
    ∃ u ∈ C.isotropicQuotientCycle, w - u ∈ C.isotropicQuotientOrthogonal := by
  let v : ZMod n → ℤ := fun j ↦ (E).integralForm (C.isotropicQuotientComp j) w
  have hsum : ∑ j : ZMod n, v j = 0 := by
    have := congrArg (fun x : E ↦ (E).integralForm x w) C.sum_isotropicQuotientComp
    simpa only [v, map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] using this
  obtain ⟨u, huM, hu⟩ := C.exists_mem_isotropicQuotientCycle_integralForm_eq v hsum hw
  exact ⟨u, huM, (C.mem_isotropicQuotientOrthogonal_iff _).mpr fun j ↦ by
    rw [map_sub, hu j, sub_self]⟩

/-- The kernel of `w ↦ (-(w · -)|_R, c(w))` is `Mbar`. -/
theorem ker_dualProdWeightedPairing :
    LinearMap.ker C.dualProdWeightedPairing = C.isotropicQuotientCycle := by
  apply le_antisymm
  · intro w hw
    rw [dualProdWeightedPairing, LinearMap.ker_prod, Submodule.mem_inf,
      C.ker_negPairingOnOrthogonal, LinearMap.mem_ker] at hw
    obtain ⟨u, huM, hsubR⟩ := C.exists_mem_isotropicQuotientCycle_sub_mem_orthogonal hw.2
    have hsubSat : w - u ∈ (E).integralForm.orthogonal C.isotropicQuotientOrthogonal := by
      rw [← C.isotropicQuotientSaturation_eq_orthogonal_orthogonal]
      exact C.isotropicQuotientSaturation.sub_mem hw.1
        (C.isotropicQuotientCycle_le_isotropicQuotientSaturation huM)
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp
      ((E).disjoint_orthogonal_of_restrict_isNondegenerate C.isotropicQuotientOrthogonal))
      (w - u) hsubR hsubSat) ▸ huM
  · rw [dualProdWeightedPairing, LinearMap.ker_prod]
    exact le_inf (C.isotropicQuotientCycle_le_isotropicQuotientSaturation.trans_eq
        C.ker_negPairingOnOrthogonal.symm)
      C.isotropicQuotientCycle_le_ker_weightedPairing

/-- When `L` is unimodular, `E → R^*` is surjective. -/
theorem negPairingOnOrthogonal_surjective (hL : L.IsUnimodular) :
    Function.Surjective C.negPairingOnOrthogonal := by
  have hE : (E).IsUnimodular := L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self
  have hsat : Module.IsTorsionFree ℤ (E ⧸ C.isotropicQuotientOrthogonal) :=
    Submodule.isTorsionFree_quotient_iff.mpr fun k w hk hkw ↦ by
      rw [C.mem_isotropicQuotientOrthogonal_iff] at hkw ⊢
      exact fun i ↦ (mul_eq_zero.mp (by
        simpa [map_zsmul, smul_eq_mul] using hkw i)).resolve_left hk.ne_zero
  intro f
  obtain ⟨w, hw⟩ := surjective_integralForm_compl₂_of_isUnimodular E hE
    C.isotropicQuotientOrthogonal hsat (-f)
  exact ⟨w, LinearMap.ext fun κ ↦ by simpa using congrArg Neg.neg (LinearMap.congr_fun hw κ)⟩

/-- The image of `Mbar^sat` under `weightedPairing` has cardinality `s`. -/
theorem natCard_map_isotropicQuotientSaturation_weightedPairing [L.IsNondegenerate] :
    Nat.card (C.isotropicQuotientSaturation.map C.weightedPairing) = C.saturationIndex := by
  let f : C.isotropicQuotientSaturation →ₗ[ℤ] ZMod n :=
    C.weightedPairing.comp C.isotropicQuotientSaturation.subtype
  have hker : LinearMap.ker f =
      C.isotropicQuotientCycle.submoduleOf C.isotropicQuotientSaturation := by
    ext ⟨w, hw⟩
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_submoduleOf]
    refine ⟨fun hcw ↦ ?_, fun hwM ↦ C.isotropicQuotientCycle_le_ker_weightedPairing hwM⟩
    rw [← C.ker_dualProdWeightedPairing, dualProdWeightedPairing, LinearMap.ker_prod,
      Submodule.mem_inf, C.ker_negPairingOnOrthogonal, LinearMap.mem_ker]
    exact ⟨hw, hcw⟩
  have hrange : LinearMap.range f = C.isotropicQuotientSaturation.map C.weightedPairing := by
    rw [show f = C.weightedPairing.comp C.isotropicQuotientSaturation.subtype from rfl,
      LinearMap.range_comp, Submodule.range_subtype]
  rw [← hrange, ← C.natCard_quotient_isotropicQuotientSaturation, ← hker]
  exact (Nat.card_congr f.quotKerEquivRange.toEquiv).symm

/-- The image of `Mbar^sat` under `weightedPairing` is `(n / s)ℤ / nℤ`. -/
theorem map_isotropicQuotientSaturation_weightedPairing_toAddSubgroup [L.IsNondegenerate] :
    (C.isotropicQuotientSaturation.map C.weightedPairing).toAddSubgroup =
      AddSubgroup.zmultiples ((n / C.saturationIndex : ℕ) : ZMod n) :=
  submodule_zmod_toAddSubgroup_eq_zmultiples C.saturationIndex_dvd
    C.natCard_map_isotropicQuotientSaturation_weightedPairing

private noncomputable def dualWeightedPairing :
    Module.Dual ℤ C.isotropicQuotientCycle →ₗ[ℤ] ZMod n where
  toFun f := ∑ i : ZMod n, i * ((f ⟨C.isotropicQuotientComp i,
    C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩ : ℤ) : ZMod n)
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [LinearMap.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem ker_dualWeightedPairing_eq_range :
    LinearMap.ker C.dualWeightedPairing =
      LinearMap.range ((E).integralForm.restrict C.isotropicQuotientCycle) := by
  ext f; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf
    let v : ZMod n → ℤ := fun i ↦ f ⟨C.isotropicQuotientComp i,
      C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩
    have hsum : ∑ i : ZMod n, v i = 0 := by
      have : (∑ i : ZMod n, (⟨C.isotropicQuotientComp i,
          C.isotropicQuotientComp_mem_isotropicQuotientCycle i⟩ :
            C.isotropicQuotientCycle)) = 0 := Subtype.ext (by simp [C.sum_isotropicQuotientComp])
      simpa [v, ← map_sum] using congrArg f this
    obtain ⟨u, huM, hu⟩ := C.exists_mem_isotropicQuotientCycle_integralForm_eq v hsum hf
    refine ⟨⟨u, huM⟩, LinearMap.ext fun m ↦ ?_⟩
    have hm : (m : E) ∈ Submodule.span ℤ (Set.range C.isotropicQuotientComp) := by
      rw [← C.isotropicQuotientCycle_eq_span]; exact m.property
    suffices h : ∀ (x : E) (hx : x ∈ Submodule.span ℤ (Set.range C.isotropicQuotientComp)),
        ((E).integralForm u x : ℤ) = f ⟨x, C.isotropicQuotientCycle_eq_span.symm ▸ hx⟩ from
      h m.val hm
    intro x hx
    refine Submodule.span_induction (fun y hy ↦ ?_) ?_
      (fun a b ha hb iha ihb ↦ ?_) (fun r a ha iha ↦ ?_) hx
    · obtain ⟨i, rfl⟩ := hy
      exact ((E).isSymm_integralForm.eq u _).trans (hu i)
    · rw [map_zero]
      exact (map_zero f).symm
    · rw [map_add, iha, ihb, ← map_add]; rfl
    · rw [map_zsmul, iha, ← map_zsmul]; rfl
  · rintro ⟨⟨u, huM⟩, rfl⟩
    have h := LinearMap.mem_ker.mp (C.isotropicQuotientCycle_le_ker_weightedPairing huM)
    rw [weightedPairing_apply] at h
    have heq : C.dualWeightedPairing
        ((E).integralForm.restrict C.isotropicQuotientCycle ⟨u, huM⟩) =
        ∑ i : ZMod n, i * (((E).integralForm (C.isotropicQuotientComp i) u : ℤ) : ZMod n) :=
      Finset.sum_congr rfl fun i _ ↦ by
        congr 2; exact (E).isSymm_integralForm.eq u _
    exact heq.trans h

omit [NeZero n] in
private theorem natCard_range_weightedPairing_aux {W : Type*} [AddCommGroup W] [Module ℚ W]
    (E' : IntegralLattice W) {M S R : Submodule ℤ E'}
    (hMS : M ≤ S) (hSR : S ≤ E'.integralForm.orthogonal R)
    (hdisj : Disjoint R (E'.integralForm.orthogonal R))
    (hR : ∀ x : E', (∀ m ∈ M, E'.integralForm m x = 0) → x ∈ R)
    (hsat : ∀ s ∈ S, ∃ k : ℤ, k ≠ 0 ∧ k • s ∈ M)
    [(E'.restrict S).IsNondegenerate]
    (dw : Module.Dual ℤ M →ₗ[ℤ] ZMod n) (c : E' →ₗ[ℤ] ZMod n)
    (hker : LinearMap.ker dw = LinearMap.range (E'.integralForm.restrict M))
    (hres : Function.Surjective (E'.integralForm.compl₂ S.subtype))
    (hfac : c = dw.comp ((Submodule.inclusion hMS).dualMap.comp
      (E'.integralForm.compl₂ S.subtype))) :
    Nat.card (LinearMap.range c) =
      (E'.restrict S).discriminant * Nat.card (S ⧸ M.submoduleOf S) := by
  let Q0 := (LinearMap.range (E'.integralForm.restrict M)).comap
    (Submodule.inclusion hMS).dualMap
  let Qsat := LinearMap.range (E'.integralForm.restrict S)
  have hQ0_le : Q0 ≤ Qsat := by
    intro f hf
    obtain ⟨⟨u, huM⟩, hu⟩ := hf
    refine ⟨⟨u, hMS huM⟩, LinearMap.ext fun s ↦ ?_⟩
    obtain ⟨k, hk, hks⟩ := hsat s.val s.property
    have h1 := LinearMap.congr_fun hu ⟨k • s.val, hks⟩
    have h2 : k * (E'.integralForm.restrict S ⟨u, hMS huM⟩ s) = k * f s := by
      have hLHS : k * (E'.integralForm.restrict S ⟨u, hMS huM⟩ s) =
          E'.integralForm.restrict M ⟨u, huM⟩ ⟨k • s.val, hks⟩ := by
        rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
          map_zsmul, smul_eq_mul]
      have hRHS : f (Submodule.inclusion hMS ⟨k • s.val, hks⟩) = k * f s := by
        have hsub : Submodule.inclusion hMS ⟨k • s.val, hks⟩ = k • s := Subtype.ext rfl
        rw [hsub, map_zsmul, smul_eq_mul]
      exact hLHS.trans (h1.trans hRHS)
    exact mul_left_cancel₀ hk h2
  have hreq : LinearMap.range (dw.comp (Submodule.inclusion hMS).dualMap) = LinearMap.range c := by
    rw [hfac, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hres, Submodule.map_top]
  have h := (dw.comp (Submodule.inclusion hMS).dualMap).quotKerEquivRange
  rw [LinearMap.ker_comp, hker] at h
  have hidx : Q0.toAddSubgroup.relIndex Qsat.toAddSubgroup * Qsat.toAddSubgroup.index =
      Q0.toAddSubgroup.index :=
    AddSubgroup.relIndex_mul_index hQ0_le
  rw [← hreq, ← Nat.card_congr h.toEquiv]
  refine hidx.symm.trans ?_
  rw [mul_comm, AddSubgroup.index, AddSubgroup.relIndex]
  exact congrArg₂ (· * ·)
    (natCard_dual_quotient_range_integralForm E' S)
    (natCard_range_integralForm_quotient_comap_aux E' hMS hSR hdisj hR)

/-- The image of `E` under `weightedPairing` has cardinality `n / s`. -/
theorem natCard_range_weightedPairing (hL : L.IsUnimodular) :
    Nat.card (LinearMap.range C.weightedPairing) = n / C.saturationIndex := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  have hE : (E).IsUnimodular := L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self
  have hcard := natCard_range_weightedPairing_aux E
    C.isotropicQuotientCycle_le_isotropicQuotientSaturation
    C.isotropicQuotientSaturation_eq_orthogonal_orthogonal.le
    ((E).disjoint_orthogonal_of_restrict_isNondegenerate C.isotropicQuotientOrthogonal)
    (fun x hx ↦ (C.mem_isotropicQuotientOrthogonal_iff x).mpr fun i ↦
      hx _ (C.isotropicQuotientComp_mem_isotropicQuotientCycle i))
    (fun s hs ↦ by
      obtain ⟨k, hk, hks⟩ := Submodule.mem_saturation_iff.mp hs
      exact ⟨k, mem_nonZeroDivisors_iff_ne_zero.mp hk, hks⟩)
    C.dualWeightedPairing C.weightedPairing C.ker_dualWeightedPairing_eq_range
    (surjective_integralForm_compl₂_of_isUnimodular E hE C.isotropicQuotientSaturation
      (Submodule.isTorsionFree_quotient_iff.mpr fun k w hk hkw ↦
        Submodule.mem_saturation_of_smul_mem dvd_rfl
          (mem_nonZeroDivisors_iff_ne_zero.mpr hk.ne_zero) hkw))
    (LinearMap.ext fun w ↦ Finset.sum_congr rfl fun i _ ↦ by
      congr 2; exact (E).isSymm_integralForm.eq _ w)
  rw [hcard, C.natCard_quotient_isotropicQuotientSaturation]
  obtain ⟨k, hk⟩ := C.saturationIndex_sq_dvd
  have hdisc : ((E).restrict C.isotropicQuotientSaturation).discriminant = k :=
    Nat.eq_of_mul_eq_mul_right (pow_pos C.saturationIndex_pos 2)
      (C.discriminant_restrict_isotropicQuotientSaturation_mul_sq.trans (hk.trans (mul_comm _ _)))
  rw [hdisc]
  exact nat_mul_eq_div_of_sq_mul C.saturationIndex_pos hk

/-- When `L` is unimodular, the image of `E` under `weightedPairing` is `sℤ / nℤ`. -/
theorem range_weightedPairing_toAddSubgroup (hL : L.IsUnimodular) :
    (LinearMap.range C.weightedPairing).toAddSubgroup =
      AddSubgroup.zmultiples ((C.saturationIndex : ℕ) : ZMod n) := by
  have h := submodule_zmod_toAddSubgroup_eq_zmultiples
    (Nat.div_dvd_of_dvd C.saturationIndex_dvd) (C.natCard_range_weightedPairing hL)
  rw [Nat.div_div_self C.saturationIndex_dvd (NeZero.ne n)] at h
  exact h

omit [NeZero n] in
private theorem ker_mkQ_prod_eq {W : Type*} [AddCommGroup W] [Module ℚ W]
    (E' : IntegralLattice W) (R M Msat : Submodule ℤ E') (c : E' →ₗ[ℤ] ZMod n)
    (b : E' →ₗ[ℤ] Module.Dual ℤ R)
    (hker_b : LinearMap.ker b = Msat) (hM_le : M ≤ Msat)
    (hR_le : R ≤ LinearMap.ker c)
    (hdecomp : ∀ w : E', c w = 0 → ∃ u ∈ M, w - u ∈ R) :
    LinearMap.ker ((LinearMap.range (b.comp R.subtype)).mkQ.comp b) =
      LinearMap.ker (((Msat.map c).submoduleOf (LinearMap.range c)).mkQ.comp c.rangeRestrict) := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_submoduleOf]
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨w - η.val, ?_, by rw [map_sub, hR_le η.property, sub_zero]; rfl⟩
    rw [← hker_b, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      show b η.val = (b.comp R.subtype) η from rfl, hη, sub_self]
  · rintro ⟨s, hs, hsw⟩
    obtain ⟨u, huM, hR⟩ := hdecomp (w - s) (by
      rw [map_sub, show c w = (c.rangeRestrict w).val from rfl, hsw, sub_self])
    refine ⟨⟨w - s - u, hR⟩, ?_⟩
    have hsu : s + u ∈ LinearMap.ker b := hker_b ▸ Msat.add_mem hs (hM_le huM)
    rw [LinearMap.comp_apply, Submodule.coe_subtype]
    dsimp only
    rw [show w - s - u = w - (s + u) by abel, map_sub, LinearMap.mem_ker.mp hsu, sub_zero]

/-- When `L` is unimodular, the homomorphism `w ↦ c(w) mod c(Mbar^sat)` induces an isomorphism
`R^* / b(R) ≃ₗ[ℤ] c(E) / c(Mbar^sat)`. -/
noncomputable def dualModNegDualMapEquiv (hL : L.IsUnimodular) :
    (Module.Dual ℤ C.isotropicQuotientOrthogonal ⧸ LinearMap.range C.negDualMap) ≃ₗ[ℤ]
      (LinearMap.range C.weightedPairing ⧸
        (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
          (LinearMap.range C.weightedPairing)) :=
  linearEquivOfSurjKerEq
    (f := (LinearMap.range C.negDualMap).mkQ.comp C.negPairingOnOrthogonal)
    (g := ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing)).mkQ.comp C.weightedPairing.rangeRestrict)
    (by
      intro x; obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨w, rfl⟩ := C.negPairingOnOrthogonal_surjective hL f; exact ⟨w, rfl⟩)
    (by
      intro x; obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨w, rfl⟩ := LinearMap.surjective_rangeRestrict C.weightedPairing f; exact ⟨w, rfl⟩)
    (ker_mkQ_prod_eq E C.isotropicQuotientOrthogonal C.isotropicQuotientCycle
      C.isotropicQuotientSaturation C.weightedPairing C.negPairingOnOrthogonal
      C.ker_negPairingOnOrthogonal C.isotropicQuotientCycle_le_isotropicQuotientSaturation
      C.isotropicQuotientOrthogonal_le_ker_weightedPairing
      (fun _ hw ↦ C.exists_mem_isotropicQuotientCycle_sub_mem_orthogonal hw))

/-- For `w ∈ E`, `dualModNegDualMapEquiv` sends the class of `-(w · -)|_R` to the class of
`c(w)`. -/
theorem dualModNegDualMapEquiv_mk (hL : L.IsUnimodular) (w : E) :
    C.dualModNegDualMapEquiv hL (Submodule.Quotient.mk (C.negPairingOnOrthogonal w)) =
      Submodule.Quotient.mk ⟨C.weightedPairing w, LinearMap.mem_range_self _ w⟩ := by
  exact linearEquivOfSurjKerEq_apply _ _ _ w

/-- When `L` is unimodular, `[R^* : b(R)] = n / s ^ 2`. -/
theorem natCard_dualModNegDualMap (hL : L.IsUnimodular) :
    Nat.card (Module.Dual ℤ C.isotropicQuotientOrthogonal ⧸ LinearMap.range C.negDualMap) =
      n / C.saturationIndex ^ 2 := by
  have : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  rw [Nat.card_congr (C.dualModNegDualMapEquiv hL).toEquiv]
  have hle : C.isotropicQuotientSaturation.map C.weightedPairing ≤
      LinearMap.range C.weightedPairing := fun _ ⟨w, _, hw⟩ ↦ ⟨w, hw⟩
  have hcard_mul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing)).toAddSubgroup
  have hsub_card : Nat.card ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
      (LinearMap.range C.weightedPairing)) = C.saturationIndex := by
    rw [Nat.card_congr (Submodule.submoduleOfEquivOfLe hle).toEquiv,
      C.natCard_map_isotropicQuotientSaturation_weightedPairing]
  have hmul : Nat.card (LinearMap.range C.weightedPairing ⧸
        (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
          (LinearMap.range C.weightedPairing)) * C.saturationIndex = n / C.saturationIndex := by
    have hK := C.natCard_range_weightedPairing hL
    have : Nat.card (LinearMap.range C.weightedPairing) =
        Nat.card (LinearMap.range C.weightedPairing ⧸
          (C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
            (LinearMap.range C.weightedPairing)) *
          Nat.card ((C.isotropicQuotientSaturation.map C.weightedPairing).submoduleOf
            (LinearMap.range C.weightedPairing)) := hcard_mul
    rw [hK, hsub_card] at this
    exact this.symm
  obtain ⟨k, hk⟩ := C.saturationIndex_sq_dvd
  exact nat_eq_div_sq_of_mul_eq_div C.saturationIndex_pos hk hmul

end TauCeti.IntegralLattice.SquareZeroCycle
