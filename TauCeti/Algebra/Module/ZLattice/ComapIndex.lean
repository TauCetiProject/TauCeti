/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.Torsion.Int
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.FreeModule.Int
import Mathlib.LinearAlgebra.Countable

/-!
# The index of a lattice in its preimage under a linear map

Let `L` be a full lattice in a finite-dimensional real normed space `E` and `f` a linear
endomorphism of `E` with `f L ⊆ L`. Then `L` lies in its preimage `f⁻¹ L = ZLattice.comap ℝ L f`,
and the index of `L` in `f⁻¹ L`, in the sense of `Nat.card`, is `|det f|`
(`ZLattice.natCard_quotient_comap_eq_abs_det`). When `det f ≠ 0`, `f` is bijective, as `E` is
finite-dimensional, so it maps `f⁻¹ L` onto `L` and `L` onto `f L`; the relative index of `L` in
`f⁻¹ L` is then that of `f L` in `L`, the absolute value of the determinant of the integer matrix of
`f` on a `ℤ`-basis of `L` (`LinearMap.index_range_eq_natAbs_det_toMatrix`), which is `det f`
(`ZLattice.det_eq_intCast_det_restrict`). In finite dimension and with `det f ≠ 0`, the quotient is
finite for any finitely generated subgroup `L` with `f L ⊆ L`
(`ZLattice.finite_quotient_comap_of_det_ne_zero`): the restriction of `f` to `L` is injective, so
its image has full rank. When `det f = 0`, the quotient `f⁻¹ L / (f⁻¹ L ∩ L)` is infinite
(`ZLattice.infinite_quotient_comap_of_det_eq_zero`, for any countable subgroup `L` and without
assuming `f L ⊆ L`): the preimage contains the uncountable kernel of `f` while `L` is countable.
When `f L ⊆ L`, this quotient is `f⁻¹ L / L` and its `Nat.card` is `0`, which is `|det f|`.
Hence an injective `f` with `f L ⊆ L` reflects torsion points modulo `L`: if `f x` is one, so is
`x` (`ZLattice.mem_torsionPoints_of_map_mem`), as `#(f⁻¹ L / L)` kills `f⁻¹ L` modulo `L`.

Let now `E` be a finite-dimensional complex normed space, `L` a full lattice in `E` and `f` a
complex linear endomorphism, and assume `f L ⊆ L`. The real determinant of `f` is `|det f|²`, so
`Nat.card (f⁻¹ L / L) = normSq (det f)` (`ZLattice.natCard_quotient_comap_eq_normSq_det`), and the
quotient is finite when `det f ≠ 0`, for any finitely generated subgroup `L` with `f L ⊆ L`
(`ZLattice.finite_quotient_comap_complex_of_det_ne_zero`), as the preimage of `L` does not depend
on the field of scalars (`ZLattice.comap_restrictScalars`). As `f L ⊆ L`, `f` induces an
endomorphism of the complex torus `E / L`, whose kernel is `f⁻¹ L / L`: when `det f ≠ 0`, the
formula gives its order; when `det f = 0`, that kernel is infinite and both sides are `0`.

## Main results

* `ZLattice.infinite_quotient_comap_of_det_eq_zero`: `f⁻¹ L / (f⁻¹ L ∩ L)` is infinite when
  `det f = 0`, for a countable subgroup `L`.
* `ZLattice.natCard_quotient_comap_eq_abs_det`: `Nat.card (f⁻¹ L / L) = |det f|` for a full
  lattice `L` in finite dimension with `f L ⊆ L`.
* `ZLattice.finite_quotient_comap_of_det_ne_zero`: `f⁻¹ L / L` is finite when `det f ≠ 0`, for a
  finitely generated subgroup `L` in finite dimension with `f L ⊆ L`.
* `ZLattice.mem_torsionPoints_of_map_mem`: an injective `f` with `f L ⊆ L` reflects torsion points
  modulo `L`.
* `ZLattice.natCard_quotient_comap_eq_normSq_det`: `Nat.card (f⁻¹ L / L) = |det f|²` for a full
  lattice `L` in a finite-dimensional complex space and a complex linear `f` with `f L ⊆ L`.
* `ZLattice.finite_quotient_comap_complex_of_det_ne_zero`: finiteness when `det f ≠ 0`, for a
  finitely generated subgroup `L` of a finite-dimensional complex space and a complex linear `f`
  with `f L ⊆ L`.

## Provenance

`ZLattice.mem_torsionPoints_of_map_mem` is adapted from the private `mem_torsionPoints` (file
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
stated here for any injective real linear `f` with `f L ⊆ L` instead of a multiplication `F c` with
`c ≠ 0`.
-/

public section

open Module

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℤ E) {f : E →ₗ[ℝ] E}

/-- **A singular map has a preimage of infinite index.** If `det f = 0` and `L` is a countable
subgroup, the quotient `f⁻¹ L / (f⁻¹ L ∩ L)` is infinite: `f⁻¹ L` contains the kernel of `f`, a
nonzero real vector space, hence is uncountable, while `L` is countable. When `f L ⊆ L`, so that
`L ⊆ f⁻¹ L`, this quotient is `f⁻¹ L / L`. (In infinite dimension `det f = 1` by convention.) -/
theorem infinite_quotient_comap_of_det_eq_zero [Countable L] (hdet : LinearMap.det f = 0) :
    Infinite (ZLattice.comap ℝ L f ⧸ L.submoduleOf (ZLattice.comap ℝ L f)) := by
  have : FiniteDimensional ℝ E := by
    by_contra hE
    rw [LinearMap.det_eq_one_of_not_module_finite hE] at hdet
    exact one_ne_zero hdet
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
  set N := ZLattice.comap ℝ L f
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  -- `L ∩ N` embeds into the countable group `L`, so `N ≃ (N / (L ∩ N)) × (L ∩ N)` is countable.
  have : Countable (L.submoduleOf N).toAddSubgroup :=
    ((Submodule.inclusion_injective inf_le_right).comp
      (Submodule.submoduleOfEquivInf L N).injective).countable
  -- The quotient module is by definition the quotient group by the underlying subgroup.
  have : Finite (N ⧸ (L.submoduleOf N).toAddSubgroup) := ‹Finite (N ⧸ L.submoduleOf N)›
  have : Countable N := (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
    (s := (L.submoduleOf N).toAddSubgroup)).injective.countable
  -- `t ↦ t • v` embeds `ℝ` into `N`.
  have hmem (t : ℝ) : t • v ∈ N := by
    rw [ZLattice.mem_comap, map_smul, LinearMap.mem_ker.mp hv, smul_zero]
    exact L.zero_mem
  have : Countable ℝ := Function.Injective.countable (f := fun t : ℝ ↦ (⟨t • v, hmem t⟩ : N))
    fun s t h ↦ smul_left_injective ℝ hv0 (congrArg Subtype.val h)
  exact Cardinal.not_countable_real Set.countable_univ

/-- **The index of a lattice in its preimage.** If `f L ⊆ L` for a full lattice `L` in a
finite-dimensional real normed space `E`, then `L` has index `|det f|` in its preimage `f⁻¹ L`,
in the sense of `Nat.card`: when `det f = 0` the quotient is infinite and both sides are `0`. -/
theorem natCard_quotient_comap_eq_abs_det [FiniteDimensional ℝ E] [DiscreteTopology L]
    [IsZLattice ℝ L] (hf : ∀ l ∈ L, f l ∈ L) :
    (Nat.card (ZLattice.comap ℝ L f ⧸ L.submoduleOf (ZLattice.comap ℝ L f)) : ℝ) =
      |LinearMap.det f| := by
  rcases eq_or_ne (LinearMap.det f) 0 with hdet | hdet
  · have : Countable L := Countable.of_moduleFinite (R := ℤ)
    have := infinite_quotient_comap_of_det_eq_zero L hdet
    rw [hdet, abs_zero, Nat.card_eq_zero_of_infinite, Nat.cast_zero]
  let b := Free.chooseBasis ℤ L
  -- The index of the image is `|det|` of the integer matrix of `f` on a basis of `L`.
  rw [ZLattice.comap, Submodule.natCard_quotient_comap_eq_index_range_restrict_of_bijective L hf
      (LinearMap.equivOfDetNeZero f hdet).bijective,
    LinearMap.index_range_eq_natAbs_det_toMatrix b b, Nat.cast_natAbs, Int.cast_abs,
    LinearMap.det_toMatrix, ← det_eq_intCast_det_restrict L hf]

/-- **A nonsingular map has a preimage of finite index.** If `f L ⊆ L` for a finitely generated
subgroup `L` of a finite-dimensional real normed space and `det f ≠ 0`, the quotient `f⁻¹ L / L` is
finite: the restriction of `f` to the finitely generated free group `L` is injective, so its image
has full rank and finite index. -/
theorem finite_quotient_comap_of_det_ne_zero [FiniteDimensional ℝ E] [Module.Finite ℤ L]
    (hf : ∀ l ∈ L, f l ∈ L) (hdet : LinearMap.det f ≠ 0) :
    Finite (ZLattice.comap ℝ L f ⧸ L.submoduleOf (ZLattice.comap ℝ L f)) := by
  have hbij : Function.Bijective f := (LinearMap.equivOfDetNeZero f hdet).bijective
  have hidx := Submodule.natCard_quotient_comap_eq_index_range_restrict_of_bijective L
    (g := f.restrictScalars ℤ) hf hbij
  set g := (f.restrictScalars ℤ).restrict hf
  have hinj : Function.Injective g := fun x y h ↦ Subtype.ext (hbij.1 (congrArg Subtype.val h))
  -- `E` is torsion-free over `ℤ` as a real vector space, hence so is `L`.
  have := IsTorsionFree.trans_faithfulSMul ℤ ℝ E
  -- The image of `g` has the rank of the finitely generated free group `L`.
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  have : Finite (L ⧸ LinearMap.range g) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hinj)
  -- The quotient module is by definition the quotient group by the underlying subgroup.
  have : Finite (L ⧸ (LinearMap.range g).toAddSubgroup) := ‹Finite (L ⧸ LinearMap.range g)›
  rw [ZLattice.comap]
  exact Nat.finite_of_card_ne_zero (hidx.trans_ne AddSubgroup.index_ne_zero_of_finite)

/-- **Injective maps reflect torsion points.** If an injective endomorphism `f` of a
finite-dimensional real normed space maps a finitely generated subgroup `L` into itself and `f x` is
a torsion point modulo `L`, then so is `x`: `#(f⁻¹ L / L)` maps `f⁻¹ L` into `L`. -/
theorem mem_torsionPoints_of_map_mem [FiniteDimensional ℝ E] [Module.Finite ℤ L]
    (hf : ∀ l ∈ L, f l ∈ L) (hinj : Function.Injective f) {x : E}
    (hx : f x ∈ L.torsionPoints) : x ∈ L.torsionPoints := by
  have := finite_quotient_comap_of_det_ne_zero L hf
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo f hinj)).ne_zero
  obtain ⟨n, hn, hnx⟩ := Submodule.mem_torsionPoints_iff.mp hx
  have hnx' : n • x ∈ ZLattice.comap ℝ L f := (mem_comap ℝ L f).mpr (by rwa [map_nsmul])
  have h0 := card_nsmul_eq_zero' (G := ZLattice.comap ℝ L f ⧸ L.submoduleOf (ZLattice.comap ℝ L f))
    (x := Submodule.Quotient.mk ⟨n • x, hnx'⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  refine Submodule.mem_torsionPoints_iff.mpr ⟨Nat.card (ZLattice.comap ℝ L f ⧸
    L.submoduleOf (ZLattice.comap ℝ L f)) * n, mul_ne_zero Nat.card_pos.ne' hn, ?_⟩
  rw [mul_smul]
  simpa [Submodule.submoduleOf] using h0

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) {f : E →ₗ[ℂ] E}

/-- **The index of a lattice in its preimage, complex case.** If `f L ⊆ L` for a full lattice `L`
in a finite-dimensional complex normed space `E` and a complex linear `f`, then `L` has index
`|det f|² = normSq (det f)` in its preimage `f⁻¹ L`, in the sense of `Nat.card`: both sides are
`0` when `det f = 0`. -/
theorem natCard_quotient_comap_eq_normSq_det [DiscreteTopology L] [IsZLattice ℝ L]
    (hf : ∀ l ∈ L, f l ∈ L) :
    (Nat.card (ZLattice.comap ℂ L f ⧸ L.submoduleOf (ZLattice.comap ℂ L f)) : ℝ) =
      Complex.normSq (LinearMap.det f) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [← ZLattice.comap_restrictScalars ℝ,
    natCard_quotient_comap_eq_abs_det L (f := f.restrictScalars ℝ) hf,
    abs_of_nonneg (LinearMap.det_restrictScalars_nonneg f), LinearMap.det_restrictScalars_eq_normSq]

/-- **A nonsingular map has a preimage of finite index, complex case.** If `f L ⊆ L` for a finitely
generated subgroup `L` of a finite-dimensional complex normed space, `f` is complex linear and
`det f ≠ 0`, the quotient `f⁻¹ L / L` is finite. -/
theorem finite_quotient_comap_complex_of_det_ne_zero [Module.Finite ℤ L] (hf : ∀ l ∈ L, f l ∈ L)
    (hdet : LinearMap.det f ≠ 0) :
    Finite (ZLattice.comap ℂ L f ⧸ L.submoduleOf (ZLattice.comap ℂ L f)) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  -- The real determinant of `f` is `|det f|² ≠ 0`.
  have hdet' : LinearMap.det (f.restrictScalars ℝ) ≠ 0 := by
    rw [LinearMap.det_restrictScalars_eq_normSq]
    exact Complex.normSq_pos.mpr hdet |>.ne'
  rw [← ZLattice.comap_restrictScalars ℝ]
  exact finite_quotient_comap_of_det_ne_zero L (f := f.restrictScalars ℝ) hf hdet'

end Complex

section Injective

/-- **An injective map has a preimage of finite index.** If `f L ⊆ L` for a finitely generated
torsion-free `ℤ`-submodule `L` and an injective `K`-linear endomorphism `f` (with no
finite-dimensionality assumption on `E`), then `f⁻¹ L ⧸ L` is finite: `f` embeds `f⁻¹ L ⧸ L` into
`L ⧸ f L`, which is finite because `L` is finitely generated and free over `ℤ`. -/
theorem finite_quotient_comap_of_injective (K : Type*) [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [Module.Finite ℤ L]
    [Module.IsTorsionFree ℤ L] {f : E →ₗ[K] E} (hf : ∀ l ∈ L, f l ∈ L)
    (hinj : Function.Injective f) :
    Finite (ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f)) := by
  set M := ZLattice.comap K L f
  set g : L →ₗ[ℤ] L := (f.restrictScalars ℤ).restrict hf
  have hinj_g : Function.Injective g := fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h))
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  have : Finite (L ⧸ LinearMap.range g) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hinj_g)
  let fM : M →ₗ[ℤ] L := ((f.restrictScalars ℤ).domRestrict M).codRestrict L
    fun x ↦ (mem_comap K L f).mp x.property
  let φ : M ⧸ L.submoduleOf M →ₗ[ℤ] L ⧸ LinearMap.range g :=
    Submodule.liftQ (L.submoduleOf M) ((LinearMap.range g).mkQ.comp fM) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨l, hl⟩ := hq
    rw [Submodule.Quotient.mk_eq_zero]
    have hxl : (x : E) = l := hinj (congrArg Subtype.val hl).symm
    simp [Submodule.submoduleOf, hxl]
  exact Finite.of_injective φ hφ_inj

end Injective

section ProdEquiv

variable (K : Type*) [NormedField K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [FiniteDimensional K E] (L : Submodule ℤ E) (f : E →ₗ[K] E)

/-- **Product decomposition of `L` along `f⁻¹ L ⧸ L`.** For an injective linear endomorphism `f` of
a finite-dimensional `K`-vector space `E` with `f L ⊆ L`, sending `(m, z)` to `f (z.out + m)`
gives an equivalence `L × (f⁻¹ L ⧸ L) ≃ L`. -/
noncomputable def comapProdEquiv (hf : ∀ l ∈ L, f l ∈ L) (hinj : Function.Injective f) :
    L × (ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f)) ≃ L :=
  let M := ZLattice.comap K L f
  let eL : L.submoduleOf M ≃ L :=
    (L.submoduleOfEquivOfLe (fun l hl ↦ (mem_comap K L f).mpr (hf l hl))).toEquiv
  let eRep : L × (M ⧸ L.submoduleOf M) ≃ M :=
    ((QuotientAddGroup.preimageMkEquivAddSubgroupProdSet
        (L.submoduleOf M).toAddSubgroup Set.univ).trans
      (eL.prodCongr (Equiv.Set.univ _))).symm.trans (Equiv.Set.univ M)
  let eLin : E ≃ₗ[K] E := LinearEquiv.ofInjectiveEndo f hinj
  let eMul : M ≃ L := eLin.toEquiv.subtypeEquiv fun _ ↦ mem_comap K L f
  eRep.trans eMul

/-- Evaluation of `ZLattice.comapProdEquiv`: `(m, z) ↦ f (z.out + m)`. -/
@[simp]
theorem comapProdEquiv_apply (hf : ∀ l ∈ L, f l ∈ L) (hinj : Function.Injective f)
    (m : L) (z : ZLattice.comap K L f ⧸ L.submoduleOf (ZLattice.comap K L f)) :
    (comapProdEquiv K L f hf hinj (m, z) : E) = f ((z.out : E) + m) :=
  -- `QuotientAddGroup.preimageMkEquivAddSubgroupProdSet.symm` has no `_symm_apply` lemma in
  -- Mathlib; its `invFun` is definitionally `⟨z.out + m, _⟩`, and the remaining wrappers
  -- (`submoduleOfEquivOfLe.symm`, `Equiv.Set.univ`, `subtypeEquiv` of `ofInjectiveEndo`) are
  -- definitionally the subtype coercions followed by `f`.
  (rfl)

end ProdEquiv

end ZLattice
