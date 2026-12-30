/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
public import TauCeti.Algebra.Bialgebra.BiInvariant
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.LinearAlgebra.TensorProduct.Intersection
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Coinvariants of a Hopf ideal

Let `H` be a commutative Hopf algebra over `R` and let `I` be a Hopf ideal, cutting out a closed
subgroup `N` of the affine group `G` represented by `H`. The **coinvariants** of `I` are the
elements `h` with

```text
(id ⊗ π) (Δ h) = h ⊗ 1   in H ⊗[R] (H ⧸ I),
```

where `π : H → H ⧸ I` is the quotient map. Equivalently `Δ h - h ⊗ 1 ∈ H ⊗ I`. They form a
subalgebra `H^{co H/I}` of `H`: geometrically, the functions `f` on `G` that are invariant under
right translation by `N`, `f (g n) = f g`. Over a field, when `N` is normal, this subalgebra is the
coordinate ring of the quotient `G / N` (Waterhouse, §16.3; Takeuchi); that identification, which
rests on faithful flatness of `H` over its Hopf subalgebras, is not proved here. The coinvariants
are therefore the candidate representing object for the fppf quotient sheaf
`TauCeti.CommHopfAlgCat.fppfQuotientSheaf`.

This file sets up that candidate and proves its Hopf-algebraic closure properties:

* the functor-of-points characterization: `h` is a coinvariant exactly when
  `(g * n)(h) = g(h)` for all points `g` of `G` and `n` of `N` over every value algebra;
* every coinvariant is congruent to its counit modulo `I`, so the augmentation ideal of the
  coinvariants is contained in `I`: `N` lies in the kernel of `G → G / N`;
* the coinvariants of the zero ideal are the scalars and those of the augmentation ideal are
  everything;
* when `H` is flat, comultiplication maps the coinvariants into `H ⊗ H^{co H/I}`, so they form a
  left coideal subalgebra;
* when `I` is normal, the antipode preserves the coinvariants, and comultiplication maps them into
  `H^{co H/I} ⊗ H^{co H/I}` as soon as `H` and `H ⧸ H^{co H/I}` are flat (for instance over a
  field). So the coinvariants of a normal Hopf ideal are a Hopf subalgebra.

## Main declarations

* `TauCeti.HopfIdeal.coinvariants`: the subalgebra of right `N`-invariant functions.
* `TauCeti.HopfIdeal.coinvariants_eq_rightInvariants`: the coinvariants as the right invariant
  elements along the quotient map, in the sense of `AlgHom.rightInvariants`.
* `TauCeti.HopfIdeal.mem_coinvariants_iff` and
  `TauCeti.HopfIdeal.mem_coinvariants_iff_comul_sub_mem_rightTensorIdeal`: membership criteria.
* `TauCeti.HopfIdeal.ofConv_mul_apply_of_mem_coinvariants` and
  `TauCeti.HopfIdeal.mem_coinvariants_iff_forall_mul`: the functor-of-points characterization.
* `TauCeti.HopfIdeal.range_le_coinvariants_of_fibre_iff` and
  `TauCeti.HopfIdeal.coinvariants_eq_range_of_isEffective`: a map whose fibres are the right
  translates by `N` pulls back to coinvariants, and gives all of them if it is effective.
* `TauCeti.HopfIdeal.sub_algebraMap_counit_mem_of_mem_coinvariants` and
  `TauCeti.HopfIdeal.span_coinvariants_counit_eq_zero_le`: coinvariants are constant on `N`.
* `IsGroupLikeElem.mem_coinvariants_iff`: a group-like element is coinvariant exactly when it is
  congruent to `1` modulo `I`.
* `TauCeti.HopfIdeal.coinvariants_mono`, `TauCeti.HopfIdeal.coinvariants_bot` and
  `TauCeti.HopfIdeal.coinvariants_augmentation`: dependence on the Hopf ideal.
* `TauCeti.HopfIdeal.comul_mem_range_lTensor_of_mem_coinvariants`: the left coideal property.
* `TauCeti.HopfIdeal.mem_coinvariants_ker_iff`: the coinvariants of the kernel of a morphism.
* `TauCeti.HopfIdeal.mem_coinvariants_kerOfSurjective_iff`: the coinvariants of a closed subgroup,
  given by a surjective morphism of Hopf algebras.
* `TauCeti.HopfIdeal.inv_mul_mem_quotientPointsSubgroup_iff_comp_val_eq`: when `I` is generated
  by the coinvariants vanishing at the identity, the coinvariants detect left cosets.
* `TauCeti.HopfIdeal.IsNormal.antipode_mem_coinvariants`: stability under the antipode.
* `TauCeti.HopfIdeal.IsNormal.comul_mem_range_rTensor_of_mem_coinvariants`: the right coideal
  property for a normal Hopf ideal.
* `TauCeti.HopfIdeal.IsNormal.coinvariantsSubcoalgebra`: the coinvariants of a normal Hopf ideal
  as a subcoalgebra.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.3.
* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270.
* J. S. Milne, *Algebraic Groups* (2017), §5.c.
-/

public section

open scoped TensorProduct
open CategoryTheory WithConv

namespace TauCeti

universe u v w

namespace HopfIdeal

section Basic

variable {R : Type u} {H : Type v} [CommSemiring R] [CommRing H] [HopfAlgebra R H]

/-- The **coinvariants** of a Hopf ideal `I`: the elements `h` with `(id ⊗ π) (Δ h) = h ⊗ 1`,
where `π : H → H ⧸ I` is the quotient map. Geometrically these are the functions on the affine
group that are invariant under right translation by the closed subgroup cut out by `I`. -/
noncomputable def coinvariants (I : HopfIdeal R H) : Subalgebra R H :=
  (Ideal.Quotient.mkₐ R I.toIdeal).rightInvariants

/-- Coinvariants are the right invariant elements along the quotient map `H → H ⧸ I`. -/
theorem coinvariants_eq_rightInvariants (I : HopfIdeal R H) :
    I.coinvariants = (Ideal.Quotient.mkₐ R I.toIdeal).rightInvariants :=
  (rfl)

/-- Coinvariants are the equalizer of the subgroup coaction and the trivial coaction. -/
theorem coinvariants_eq_equalizer (I : HopfIdeal R H) :
    I.coinvariants = AlgHom.equalizer
      ((Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal)).comp
        (Bialgebra.comulAlgHom R H))
      Algebra.TensorProduct.includeLeft := by
  ext h
  rw [coinvariants_eq_rightInvariants, AlgHom.mem_rightInvariants, AlgHom.lTensor_toLinearMap_apply,
    AlgHom.mem_equalizer, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Algebra.TensorProduct.includeLeft_apply]

variable {I : HopfIdeal R H} {h : H}

/-- Membership in the coinvariants: `(id ⊗ π) (Δ h) = h ⊗ 1`. -/
@[simp]
theorem mem_coinvariants_iff :
    h ∈ I.coinvariants ↔
      Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal)
          (Coalgebra.comul (R := R) h) = h ⊗ₜ[R] (1 : H ⧸ I.toIdeal) := by
  rw [coinvariants_eq_rightInvariants, AlgHom.mem_rightInvariants, AlgHom.lTensor_toLinearMap_apply]

/-- A coinvariant is congruent modulo `I` to the scalar given by its counit: the functions
invariant under the subgroup cut out by `I` are constant on that subgroup. -/
theorem mk_eq_algebraMap_counit_of_mem_coinvariants (hh : h ∈ I.coinvariants) :
    Ideal.Quotient.mk I.toIdeal h = algebraMap R (H ⧸ I.toIdeal) (Coalgebra.counit (R := R) h) := by
  -- Apply `ε ⊗ id` to the defining equation `(id ⊗ π) (Δ h) = h ⊗ 1`.
  let e : H ⊗[R] (H ⧸ I.toIdeal) →ₗ[R] H ⧸ I.toIdeal :=
    (TensorProduct.lid R _).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := H)).rTensor _
  have hlhs : e (Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal)
      (Coalgebra.comul (R := R) h)) = Ideal.Quotient.mk I.toIdeal h := by
    have hcomm : e ∘ₗ (Algebra.TensorProduct.map (AlgHom.id R H)
        (Ideal.Quotient.mkₐ R I.toIdeal)).toLinearMap =
        (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap ∘ₗ (TensorProduct.lid R H).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := H)).rTensor H := by
      ext a b
      simp [e, Algebra.smul_def]
    have := LinearMap.congr_fun hcomm (Coalgebra.comul (R := R) h)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
      Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at this
    rw [this, Ideal.Quotient.mkₐ_eq_mk]
  have hrhs : e (h ⊗ₜ[R] (1 : H ⧸ I.toIdeal)) =
      algebraMap R (H ⧸ I.toIdeal) (Coalgebra.counit (R := R) h) := by
    simp [e, Algebra.smul_def]
  rw [← hlhs, mem_coinvariants_iff.mp hh, hrhs]

/-- Coinvariants are functorial: a bialgebra morphism `f : H →ₐc[R] K` that carries the Hopf
ideal `I` into the Hopf ideal `J` carries the coinvariants of `I` into the coinvariants of `J`.
Geometrically, `f` is the coordinate map of a homomorphism of affine groups that sends the closed
subgroup `M` cut out by `J` into the closed subgroup `N` cut out by `I`, and the pullback of a
function invariant under right translation by `N` is invariant under right translation by `M`. -/
theorem map_mem_coinvariants {K : Type w} [CommRing K] [HopfAlgebra R K] {J : HopfIdeal R K}
    (f : H →ₐc[R] K) (hIJ : I.toIdeal ≤ J.toIdeal.comap f) (hh : h ∈ I.coinvariants) :
    f h ∈ J.coinvariants := by
  rw [coinvariants_eq_rightInvariants] at hh ⊢
  refine f.map_mem_rightInvariants ?_
  -- The quotient map of `J` after `f` factors through the quotient map of `I`.
  rw [← Ideal.quotient_map_comp_mkₐ J.toIdeal (f : H →ₐ[R] K) hIJ]
  exact AlgHom.rightInvariants_le_comp _ _ hh

/-- Enlarging the Hopf ideal shrinks the subgroup it cuts out, so enlarges the coinvariants. -/
theorem coinvariants_mono {I J : HopfIdeal R H} (hIJ : I ≤ J) :
    I.coinvariants ≤ J.coinvariants := fun _ hh ↦
  map_mem_coinvariants (BialgHom.id R H) (toIdeal_le_toIdeal.mpr hIJ) hh

/-- The ideal generated by the coinvariants on which the counit vanishes is contained in `I`:
the functions on `G / N` vanishing at the identity coset vanish on `N`. -/
theorem span_coinvariants_counit_eq_zero_le (I : HopfIdeal R H) :
    Ideal.span {h | h ∈ I.coinvariants ∧ Coalgebra.counit (R := R) h = 0} ≤ I.toIdeal :=
  Ideal.span_le.mpr fun h ⟨hh, h0⟩ ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [mk_eq_algebraMap_counit_of_mem_coinvariants hh, h0, map_zero]

end Basic

section Ring

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable {I : HopfIdeal R H} {h : H}

/-- Membership in the coinvariants: `Δ h - h ⊗ 1` lies in `H ⊗ I`. -/
theorem mem_coinvariants_iff_comul_sub_mem_rightTensorIdeal :
    h ∈ I.coinvariants ↔
      Coalgebra.comul (R := R) h - h ⊗ₜ[R] (1 : H) ∈
        Ideal.rightTensorIdeal (R := R) (A := H) I.toIdeal := by
  rw [← Ideal.ker_tensorProduct_map_id_quotient, RingHom.mem_ker, mem_coinvariants_iff]
  simp [sub_eq_zero]

/-- A coinvariant minus its counit lies in the Hopf ideal: the augmentation ideal of the
coinvariants is contained in `I`. -/
theorem sub_algebraMap_counit_mem_of_mem_coinvariants (hh : h ∈ I.coinvariants) :
    h - algebraMap R H (Coalgebra.counit (R := R) h) ∈ I := by
  rw [← mem_toIdeal, ← Ideal.Quotient.eq, mk_eq_algebraMap_counit_of_mem_coinvariants hh,
    Ideal.Quotient.mk_algebraMap]

/-- A group-like element is coinvariant exactly when it is congruent to `1` modulo the Hopf
ideal: a character of the affine group is invariant under right translation by the closed
subgroup cut out by `I` exactly when it is trivial on that subgroup.

As a simp lemma this has higher priority than `TauCeti.HopfIdeal.mem_coinvariants_iff`, which
has the same left-hand side and would otherwise unfold the membership first. -/
@[simp high]
theorem _root_.IsGroupLikeElem.mem_coinvariants_iff (hh : IsGroupLikeElem R h) :
    h ∈ I.coinvariants ↔ h - 1 ∈ I := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · simpa [hh.counit_eq_one] using sub_algebraMap_counit_mem_of_mem_coinvariants hmem
  · have hmk : Ideal.Quotient.mk I.toIdeal h = 1 :=
      (Ideal.Quotient.eq.mpr (mem_toIdeal.mpr hmem)).trans (map_one _)
    rw [HopfIdeal.mem_coinvariants_iff, hh.comul_eq_tmul_self]
    simp [hmk]

/-- The zero Hopf ideal cuts out the whole group, whose right-invariant functions are the
constants. -/
@[simp]
theorem coinvariants_bot : (⊥ : HopfIdeal R H).coinvariants = ⊥ := by
  refine eq_bot_iff.mpr fun h hh ↦ Algebra.mem_bot.mpr ⟨Coalgebra.counit (R := R) h, ?_⟩
  exact (sub_eq_zero.mp (mem_bot.mp (sub_algebraMap_counit_mem_of_mem_coinvariants hh))).symm

/-- **Coinvariants form a left coideal.** Over a flat Hopf algebra, comultiplication maps the
coinvariants of `I` into `H ⊗ H^{co H/I}`: if `f` is right `N`-invariant then so is
`y ↦ f (x y)` for every `x`. -/
theorem comul_mem_range_lTensor_of_mem_coinvariants [Module.Flat R H] (hh : h ∈ I.coinvariants) :
    Coalgebra.comul (R := R) h ∈
      LinearMap.range ((Subalgebra.toSubmodule I.coinvariants).subtype.lTensor H) := by
  let Q := H ⧸ I.toIdeal
  let π : H →ₗ[R] Q := (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap
  let f : H →ₗ[R] H ⊗[R] Q := π.lTensor H ∘ₗ Coalgebra.comul
  let g : H →ₗ[R] H ⊗[R] Q := (TensorProduct.mk R H Q).flip 1
  have hmap (y : H ⊗[R] H) :
      Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R I.toIdeal) y =
        π.lTensor H y := by
    induction y with
    | tmul a b => simp [π]
    | add y z hy hz => simp [hy, hz]
  have hB : Subalgebra.toSubmodule I.coinvariants = LinearMap.eqLocus f g := by
    ext x
    simp [mem_coinvariants_iff, hmap, f, g]
  -- Both `id ⊗ f` and `id ⊗ g` send `Δ h` to the reassociation of `Δ h ⊗ 1`.
  have hf : f.lTensor H (Coalgebra.comul (R := R) h) =
      TensorProduct.assoc R H H Q (Coalgebra.comul (R := R) h ⊗ₜ[R] 1) := by
    have hswap := LinearMap.congr_fun
      ((LinearMap.lTensor_comp_rTensor (f := Coalgebra.comul (R := R) (A := H)) (g := π)).trans
        (LinearMap.rTensor_comp_lTensor (f := Coalgebra.comul (R := R) (A := H)) (g := π)).symm)
      (Coalgebra.comul (R := R) h)
    have hassoc := LinearMap.congr_fun (LinearMap.lTensor_tensor (M := H) (N := H) π)
      ((Coalgebra.comul (R := R) (A := H)).rTensor H (Coalgebra.comul (R := R) h))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hswap hassoc
    rw [LinearMap.lTensor_comp_apply, ← Coalgebra.coassoc_apply,
      ← LinearEquiv.apply_symm_apply (TensorProduct.assoc R H H Q)
        (π.lTensor H |>.lTensor H _), ← hassoc, hswap, ← hmap, mem_coinvariants_iff.mp hh,
      LinearMap.rTensor_tmul]
  have hg (y : H ⊗[R] H) : g.lTensor H y = TensorProduct.assoc R H H Q (y ⊗ₜ[R] 1) := by
    induction y with
    | tmul a b => simp [g]
    | add y z hy hz => simp [hy, hz, TensorProduct.add_tmul]
  have hmem : Coalgebra.comul (R := R) h ∈ LinearMap.eqLocus
      (TensorProduct.AlgebraTensorModule.lTensor R H f)
      (TensorProduct.AlgebraTensorModule.lTensor R H g) := by
    rw [LinearMap.mem_eqLocus, TensorProduct.AlgebraTensorModule.coe_lTensor,
      TensorProduct.AlgebraTensorModule.coe_lTensor, hf, hg]
  rw [Module.Flat.eqLocus_lTensor_eq] at hmem
  obtain ⟨y, hy⟩ := hmem
  rw [hB]
  exact ⟨y, by rw [← hy, TensorProduct.AlgebraTensorModule.coe_lTensor]⟩

/-- **Coinvariants of a kernel.** If `I` is the kernel of a bialgebra morphism `f : H → K`, then,
when `H`, `K` and `H ⧸ ker f` are flat over `R` (automatic over a field), an element `h` is a
coinvariant exactly when `(id ⊗ f) (Δ h) = h ⊗ 1`.
Geometrically, invariance under right translation by the scheme-theoretic image of the
homomorphism represented by `f` may be tested on `f` itself. -/
theorem mem_coinvariants_ker_iff [Module.Flat R H] {K : Type w} [Ring K] [HopfAlgebra R K]
    [Module.Flat R K] (f : H →ₐc[R] K)
    [Module.Flat R (H ⧸ RingHom.ker (f.toAlgHom : H →+* K))] :
    h ∈ (ker f).coinvariants ↔
      Algebra.TensorProduct.map (AlgHom.id R H) (f : H →ₐ[R] K) (Coalgebra.comul (R := R) h) =
        h ⊗ₜ[R] (1 : K) := by
  -- `f` factors through the quotient by its kernel via an injective map `φ`.
  let φ : H ⧸ (ker f).toIdeal →ₐ[R] K :=
    Ideal.Quotient.liftₐ _ (f : H →ₐ[R] K) fun a ha ↦ (mem_ker f).mp (mem_toIdeal.mp ha)
  have hφ : Function.Injective φ :=
    RingHom.lift_injective_of_ker_le_ideal _ _ fun _ ha ↦
      mem_toIdeal.mpr ((mem_ker f).mpr ha)
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id R H) φ) :=
    Module.Flat.lTensor_preserves_injective_linearMap φ.toLinearMap hφ
  have hcomp : (Algebra.TensorProduct.map (AlgHom.id R H) φ).comp
      (Algebra.TensorProduct.map (AlgHom.id R H) (Ideal.Quotient.mkₐ R (ker f).toIdeal)) =
      Algebra.TensorProduct.map (AlgHom.id R H) (f : H →ₐ[R] K) := by
    rw [← Algebra.TensorProduct.map_id_comp]
    exact congrArg _ (Ideal.Quotient.liftₐ_comp _ _ _)
  rw [mem_coinvariants_iff, ← hinj.eq_iff, ← AlgHom.comp_apply, hcomp,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- **Coinvariants of a closed subgroup.** If `i : H → K` is surjective, an element `h` is a
coinvariant of its kernel exactly when `(id ⊗ i) (Δ h) = h ⊗ 1`. -/
theorem mem_coinvariants_kerOfSurjective_iff {K : Type w} [CommRing K] [HopfAlgebra R K]
    (i : H →ₐc[R] K) (hi : Function.Surjective i)
    {h : H} : h ∈ (kerOfSurjective i hi).coinvariants ↔
      (i.toCoalgHom : H →ₗ[R] K).lTensor H (Coalgebra.comul h) = h ⊗ₜ[R] (1 : K) := by
  let e : (H ⧸ (kerOfSurjective i hi).toIdeal) ≃ₐ[R] K := (kerLiftBialgEquiv i hi).toAlgEquiv
  have he (t : H ⊗[R] H) : Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[R] H) e
      (Algebra.TensorProduct.map (AlgHom.id R H)
        (Ideal.Quotient.mkₐ R (kerOfSurjective i hi).toIdeal) t) =
      (i.toCoalgHom : H →ₗ[R] K).lTensor H t := by
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      have hb : e (Ideal.Quotient.mk (kerOfSurjective i hi).toIdeal b) = i b :=
        (kerLiftBialgEquiv_apply i hi _).trans (kerLiftBialgHom_mk i hi b)
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, Ideal.Quotient.mkₐ_eq_mk]
      exact congrArg (a ⊗ₜ[R] ·) hb
  rw [mem_coinvariants_iff, ← he,
    ← (Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[R] H) e).injective.eq_iff]
  simp

end Ring

section Points

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {I : HopfIdeal R H} {h : H}

/-- A coinvariant is invariant under right translation by the points of the subgroup cut out by
`I`: `(g * n)(h) = g(h)`. -/
theorem ofConv_mul_apply_of_mem_coinvariants (hh : h ∈ I.coinvariants) {A : CommAlgCat.{w} R}
    (g : HopfAlgebra.points (R := R) (H := H) A) {n : HopfAlgebra.points (R := R) (H := H) A}
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
    (g * n).ofConv h = g.ofConv h := by
  obtain ⟨n', rfl⟩ := hn
  rw [coinvariants_eq_rightInvariants] at hh
  rw [CommHopfAlgCat.quotientPointsHom_apply]
  exact AlgHom.convMul_apply_of_mem_rightInvariants hh g.ofConv n'.ofConv

/-- **Functor-of-points characterization of the coinvariants.** An element is a coinvariant
exactly when it is invariant under right translation by the points of the subgroup cut out by
`I`, over every commutative value algebra. -/
theorem mem_coinvariants_iff_forall_mul :
    h ∈ I.coinvariants ↔
      ∀ (A : CommAlgCat.{v} R) (g n : HopfAlgebra.points (R := R) (H := H) A),
        n ∈ CommHopfAlgCat.quotientPointsSubgroup H I A → (g * n).ofConv h = g.ofConv h := by
  refine ⟨fun hh A g n hn ↦ ofConv_mul_apply_of_mem_coinvariants hh g hn, fun hmul ↦ ?_⟩
  -- Test against the two canonical points of `H ⊗ (H ⧸ I)`.
  let A : CommAlgCat.{v} R := CommAlgCat.of R (H ⊗[R] (H ⧸ I.toIdeal))
  let n' : H ⧸ I.toIdeal →ₐ[R] A := Algebra.TensorProduct.includeRight
  have hlift : Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : H →ₐ[R] A) n'
      (fun _ _ ↦ .all _ _) = AlgHom.id R A :=
    Algebra.TensorProduct.lift_includeLeft_includeRight
  have key := hmul A (toConv Algebra.TensorProduct.includeLeft)
    (CommHopfAlgCat.quotientPointsHom H I A (toConv n'))
    (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H I A _)
  rw [CommHopfAlgCat.quotientPointsHom_apply, ofConv_toConv, AlgHom.convMul_toConv_comp_apply,
    hlift, AlgHom.id_apply] at key
  rw [coinvariants_eq_rightInvariants]
  exact AlgHom.mem_rightInvariants.mpr key

-- Both applications supply the same fibre criterion. The inclusion uses its reverse direction
-- before effectiveness is available, and the equality below also uses its forward direction.
/-- If two points have the same image precisely when their ratio lies in the subgroup cut
out by `I`, then functions pulled back along the map are coinvariants. -/
theorem range_le_coinvariants_of_fibre_iff {A : Type*} [CommRing A] [Algebra R A]
    (f : A →ₐ[R] H)
    (hfibre : ∀ (S : CommAlgCat.{v} R) (g h : HopfAlgebra.points (R := R) (H := H) S),
      g.ofConv.comp f = h.ofConv.comp f ↔ g⁻¹ * h ∈ CommHopfAlgCat.quotientPointsSubgroup H I S) :
    f.range ≤ I.coinvariants := by
  rintro _ ⟨a, rfl⟩
  apply mem_coinvariants_iff_forall_mul.mpr
  intro S g n hn
  have he := (hfibre S g (g * n)).mpr (by rwa [inv_mul_cancel_left])
  exact (AlgHom.congr_fun he a).symm

-- Not a simp rule: the choice of the effective map is not determined by the Hopf ideal.
/-- If the fibres on points are the orbits of right translation by the subgroup cut out by
`I` and the coordinate map is effective, its image is the algebra of coinvariants. -/
theorem coinvariants_eq_range_of_isEffective {A : Type*} [CommRing A] [Algebra R A]
    (f : A →ₐ[R] H) (hf : letI := f.toAlgebra; Algebra.IsEffective A H)
    (hfibre : ∀ (S : CommAlgCat.{v} R) (g h : HopfAlgebra.points (R := R) (H := H) S),
      g.ofConv.comp f = h.ofConv.comp f ↔ g⁻¹ * h ∈ CommHopfAlgCat.quotientPointsSubgroup H I S) :
    I.coinvariants = f.range := by
  refine le_antisymm (fun x hx ↦ ?_) (range_le_coinvariants_of_fibre_iff f hfibre)
  let : Algebra A H := f.toAlgebra
  have : IsScalarTower R A H := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let S : CommAlgCat.{v} R := CommAlgCat.of R (H ⊗[A] H)
  let g : HopfAlgebra.points (R := R) (H := H) S := toConv Algebra.TensorProduct.includeLeft
  let h : HopfAlgebra.points (R := R) (H := H) S :=
    toConv (Algebra.TensorProduct.includeRight.restrictScalars R)
  have hn := (hfibre S g h).mp (by
    apply AlgHom.ext
    intro a
    exact RingHom.congr_fun
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := A) (A := H) (B := H)) a)
  have heq := (ofConv_mul_apply_of_mem_coinvariants hx g hn).symm
  rw [mul_inv_cancel_left] at heq
  dsimp only [g, h, S, ofConv_toConv, AlgHom.restrictScalars_apply] at heq
  have hx' : x ∈ Set.range (algebraMap A H) := by
    rw [← Algebra.IsEffective.eqLocus_includeLeft_includeRight hf]
    apply RingHom.mem_eqLocus.mpr
    simpa only [Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using heq
  simpa only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Set.mem_range, AlgHom.mem_range] using hx'

/-- Points agreeing on the coinvariants still agree there after left multiplication by any point:
the coinvariants form a left coideal, so `(f * g)(h)` only involves the values of `g` on
coinvariants. -/
theorem ofConv_mul_apply_eq_of_comp_val_eq [Module.Flat R H] (hh : h ∈ I.coinvariants)
    {A : CommAlgCat.{w} R} (f : HopfAlgebra.points (R := R) (H := H) A)
    {g₁ g₂ : HopfAlgebra.points (R := R) (H := H) A}
    (hg : g₁.ofConv.comp I.coinvariants.val = g₂.ofConv.comp I.coinvariants.val) :
    (f * g₁).ofConv h = (f * g₂).ofConv h := by
  obtain ⟨y, hy⟩ := comul_mem_range_lTensor_of_mem_coinvariants hh
  rw [AlgHom.convMul_apply, AlgHom.convMul_apply, ← hy]
  clear hy
  induction y with
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, Algebra.TensorProduct.lift_tmul]
    exact congrArg (f.ofConv a * ·) (AlgHom.congr_fun hg b)
  | add y z hy hz => simp only [map_add, hy, hz]

/-- **Cosets are detected by coinvariants.** If `I` is generated by the coinvariants vanishing at
the identity, two points lie in the same left coset of the subgroup cut out by `I` exactly when
they agree on the coinvariants. Geometrically, the fibres of `G → Spec H^{co H/I}` are the left
cosets of that subgroup. -/
theorem inv_mul_mem_quotientPointsSubgroup_iff_comp_val_eq [Module.Flat R H]
    (hI : I.toIdeal = Ideal.span {h | h ∈ I.coinvariants ∧ Coalgebra.counit (R := R) h = 0})
    {A : CommAlgCat.{w} R} (g₁ g₂ : HopfAlgebra.points (R := R) (H := H) A) :
    g₁⁻¹ * g₂ ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
      g₁.ofConv.comp I.coinvariants.val = g₂.ofConv.comp I.coinvariants.val := by
  refine ⟨fun hn ↦ AlgHom.ext fun x ↦ ?_, fun hg ↦ ?_⟩
  · have := ofConv_mul_apply_of_mem_coinvariants x.property g₁ hn
    rw [mul_inv_cancel_left] at this
    exact this.symm
  · rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    have hle : I.toIdeal ≤ RingHom.ker ((g₁⁻¹ * g₂).ofConv : ↥H →+* ↥A) := by
      rw [hI, Ideal.span_le]
      rintro y ⟨hy, hε⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe,
        ofConv_mul_apply_eq_of_comp_val_eq hy _ hg.symm,
        inv_mul_cancel, AlgHom.convOne_apply, hε, map_zero]
    exact hle (mem_toIdeal.mpr hx)

/-- The augmentation ideal cuts out the trivial subgroup, so every function is invariant. -/
@[simp]
theorem coinvariants_augmentation : (augmentation R H).coinvariants = ⊤ := by
  refine eq_top_iff.mpr fun h _ ↦ mem_coinvariants_iff_forall_mul.mpr fun A g n hn ↦ ?_
  rw [(CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff H A n).mp hn, mul_one]

/-- **The antipode preserves the coinvariants of a normal Hopf ideal.** If `f` is invariant under
right translation by a normal subgroup `N`, so is `g ↦ f (g⁻¹)`, because
`(g n)⁻¹ = g⁻¹ (g n⁻¹ g⁻¹)` and `g n⁻¹ g⁻¹ ∈ N`. -/
theorem IsNormal.antipode_mem_coinvariants (hI : I.IsNormal) (hh : h ∈ I.coinvariants) :
    HopfAlgebraStruct.antipode R h ∈ I.coinvariants := by
  rw [mem_coinvariants_iff_forall_mul]
  intro A g n hn
  have hconj : g * n⁻¹ * g⁻¹ ∈ CommHopfAlgCat.quotientPointsSubgroup H I A :=
    (CommHopfAlgCat.quotientPointsSubgroup_normal H I hI A).conj_mem _ (inv_mem hn) g
  calc (g * n).ofConv (HopfAlgebraStruct.antipode R h)
      _ = ((g * n)⁻¹).ofConv h := (WithConv.algHom_inv_apply _ h).symm
      _ = (g⁻¹ * (g * n⁻¹ * g⁻¹)).ofConv h := by
        simp only [mul_inv_rev, ← mul_assoc, inv_mul_cancel, one_mul]
      _ = (g⁻¹).ofConv h := ofConv_mul_apply_of_mem_coinvariants hh _ hconj
      _ = g.ofConv (HopfAlgebraStruct.antipode R h) := WithConv.algHom_inv_apply _ h

/-- **Coinvariants of a normal Hopf ideal form a right coideal.** Over a flat Hopf algebra,
comultiplication maps the coinvariants of a normal Hopf ideal into `H^{co H/I} ⊗ H`. -/
theorem IsNormal.comul_mem_range_rTensor_of_mem_coinvariants [Module.Flat R H] (hI : I.IsNormal)
    (hh : h ∈ I.coinvariants) :
    Coalgebra.comul (R := R) h ∈
      LinearMap.range ((Subalgebra.toSubmodule I.coinvariants).subtype.rTensor H) := by
  -- Apply the left coideal property to `S h` and transport it back along
  -- `Δ ∘ S = (S ⊗ S) ∘ τ ∘ Δ` and `S ∘ S = id`.
  let B := Subalgebra.toSubmodule I.coinvariants
  let S : H →ₗ[R] H := HopfAlgebraStruct.antipode R
  let SB : B →ₗ[R] B := S.restrict fun _ hx ↦ hI.antipode_mem_coinvariants hx
  obtain ⟨y, hy⟩ := comul_mem_range_lTensor_of_mem_coinvariants (hI.antipode_mem_coinvariants hh)
  have hcomm : TensorProduct.map S S ∘ₗ (TensorProduct.comm R H H).toLinearMap ∘ₗ
      B.subtype.lTensor H = B.subtype.rTensor H ∘ₗ TensorProduct.map SB S ∘ₗ
        (TensorProduct.comm R H B).toLinearMap := by
    ext a b
    simp [SB, S]
  refine ⟨TensorProduct.map SB S (TensorProduct.comm R H B y), ?_⟩
  have := LinearMap.congr_fun hcomm y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
  rw [← this, hy, ← TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply,
    TauCeti.HopfAlgebra.antipode_antipode]

/-- **The coinvariants of a normal Hopf ideal form a subcoalgebra**, when `H` and
`H ⧸ H^{co H/I}` are flat, for instance over a field. Together with
`TauCeti.HopfIdeal.IsNormal.antipode_mem_coinvariants`, this makes the coinvariants a Hopf
subalgebra of `H`. -/
noncomputable def IsNormal.coinvariantsSubcoalgebra [Module.Flat R H]
    [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)] (hI : I.IsNormal) :
    Subcoalgebra R H :=
  Subcoalgebra.ofSubmodule (Subalgebra.toSubmodule I.coinvariants) fun _ hc ↦ by
    rw [Submodule.range_map_subtype_subtype _ _
      (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))]
    exact ⟨comul_mem_range_lTensor_of_mem_coinvariants hc,
      hI.comul_mem_range_rTensor_of_mem_coinvariants hc⟩

/-- The underlying submodule of the coinvariant subcoalgebra is the coinvariant subalgebra. -/
@[simp]
theorem IsNormal.coinvariantsSubcoalgebra_carrier [Module.Flat R H]
    [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)] (hI : I.IsNormal) :
    hI.coinvariantsSubcoalgebra.carrier = Subalgebra.toSubmodule I.coinvariants :=
  (rfl)

/-- The subcoalgebra of coinvariants has the coinvariants as its elements. -/
@[simp]
theorem IsNormal.mem_coinvariantsSubcoalgebra [Module.Flat R H]
    [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)] (hI : I.IsNormal) :
    h ∈ hI.coinvariantsSubcoalgebra ↔ h ∈ I.coinvariants := by
  rw [IsNormal.coinvariantsSubcoalgebra, Subcoalgebra.mem_ofSubmodule,
    Subalgebra.mem_toSubmodule]

end Points

end HopfIdeal

end TauCeti
