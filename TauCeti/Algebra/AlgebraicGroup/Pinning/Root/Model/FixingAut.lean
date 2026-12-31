/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Automorphism
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.Pinning.Rescale
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.LinearAlgebra.Basis.IntegralCharacter

/-!
# The automorphisms of a reductive group which are the identity on a maximal torus

Let `T` be a split maximal torus of a reductive group `G` over a field `k` of characteristic zero,
and let `P` be the root datum of `(G, T)`, given by a root model
(`TauCeti.SplitMaximalTorus.RootModel`). An automorphism of `G` which is the identity on `T`
preserves every root space of `Lie G`, and multiplies it by a unit since it is a line. This file
proves that the units are the values at the roots of a unique character `ℤΦ → kˣ` of the root
lattice. If `T` lies in a Borel subgroup, then this gives an isomorphism from the group of these
automorphisms to the group of characters `ℤΦ → kˣ`.

The root lattice is the character lattice of the adjoint torus `T / Z(G)`, so the characters
`ℤΦ → kˣ` are the rational points of `T / Z(G)`. The automorphisms given by the rational points of
`T` correspond to the characters which extend to the weight lattice. In general there are others: an
example is conjugation by `diag(2, 1)` on `SL₂` over `ℚ`.

## Outline of the proof

The differential of the automorphism preserves brackets and is the identity on `Lie T`. The bracket
of two nonzero root vectors for roots with sum a root is not zero, and a nonzero root vector has a
nonzero bracket in `Lie T` with some vector for the opposite root. So the units are multiplicative
in the roots, and those at the simple roots determine all others.

An automorphism is determined by its restriction to the torus and by its differential on the simple
root spaces, so the homomorphism to the characters is injective. A character multiplies the simple
root vectors of a pinning by units, and the isomorphism theorem for pinned groups gives an
automorphism which carries the pinning to the new one. So it is surjective.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.fixingAutHom`: the character of the root lattice by which an
  automorphism which is the identity on `T` acts on the root spaces.
* `TauCeti.SplitMaximalTorus.RootModel.fixingAutEquiv`: this is an isomorphism, if `T` lies in a
  Borel subgroup.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.dualCotangentMap_eq_fixingAutHom_smul`: the action on the
  root spaces, which characterizes the character
  (`TauCeti.SplitMaximalTorus.RootModel.fixingAutHom_eq_iff`).
* `TauCeti.SplitMaximalTorus.RootModel.fixingAutHom_innerAut_torusPoints`: the character of the
  inner automorphism given by a rational point of `T`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25 and Remark 23.26.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus

universe u

section CommRing

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ} {T : SplitMaximalTorus R H r}

/-- The differential of an automorphism which is the identity on `T` preserves the weight spaces
of `T`. -/
theorem dualCotangentMap_mem_adjointWeightSpace_of_mem_fixingAut {σ : Aut H} (hσ : σ ∈ T.fixingAut)
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)} {x : Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α) :
    Derivation.dualCotangentMap σ.asIso.hom.hom x ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom α := by
  have h := BialgHom.dualCotangentMap_mem_adjointWeightSpace σ.asIso.hom.hom _ α hx
  rwa [T.mem_fixingAut_iff_coordinateMap_comp_eq.mp hσ] at h

/-- The inner automorphism of a rational point of `T` is the identity on `T`. -/
theorem RootModel.innerAut_torusPoints_mem_fixingAut [ConnectedSpace (PrimeSpectrum R)]
    {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
    {B : HopfIdeal R H} (M : T.RootModel B b) (t : Multiplicative X →* Rˣ) :
    H.innerAut (M.torusPoints t) ∈ T.fixingAut := by
  rw [torusPoints_eq_mapDomain]
  exact T.innerAut_mapDomain_mem_fixingAut _

end CommRing

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {T : SplitMaximalTorus k H r} {σ : Aut H}

section Differential

omit [Algebra.FiniteType k H] in
/-- Eigenvalues of the differential are multiplicative on brackets which are not zero. -/
private theorem mul_eq_of_lie_ne_zero {x y : Dual k (Bialgebra.CotangentSpace k H)} {a b c : kˣ}
    (hx : Derivation.dualCotangentMap σ.asIso.hom.hom x = a • x)
    (hy : Derivation.dualCotangentMap σ.asIso.hom.hom y = b • y)
    (hxy : Derivation.dualCotangentMap σ.asIso.hom.hom ⁅x, y⁆ = c • ⁅x, y⁆) (h₀ : ⁅x, y⁆ ≠ 0) :
    a * b = c := by
  refine Units.ext (smul_left_injective k h₀ ?_)
  rw [Derivation.dualCotangentMap_lie, hx, hy] at hxy
  simpa only [Units.smul_def, smul_lie, lie_smul, smul_smul, Units.val_mul, mul_comm] using hxy

variable [CharZero k] (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
include hH

/-- The differential of an automorphism which is the identity on `T` is the identity on the weight
space of weight zero, which is `Lie T`. -/
theorem dualCotangentMap_eq_self_of_mem_fixingAut (hσ : σ ∈ T.fixingAut)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    Derivation.dualCotangentMap σ.asIso.hom.hom x = x := by
  obtain ⟨c, rfl⟩ := (T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hx
  rw [BialgHom.dualCotangentMap_tangentVector, T.mem_fixingAut_iff_coordinateMap_comp_eq.mp hσ]

/-- An automorphism which is the identity on `T` multiplies each root space by a unit. -/
theorem exists_units_dualCotangentMap_eq_smul (hσ : σ ∈ T.fixingAut)
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0) :
    ∃ c : kˣ, ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd α),
      Derivation.dualCotangentMap σ.asIso.hom.hom x = c • x := by
  by_cases h : Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd α) = ⊥
  · refine ⟨1, fun x hx ↦ ?_⟩
    rw [h, Submodule.mem_bot] at hx
    rw [hx, map_zero, smul_zero]
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨c, hc⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH hα hx hx₀
    (dualCotangentMap_mem_adjointWeightSpace_of_mem_fixingAut hσ hx)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, eq_comm] at hc
    exact hx₀ ((map_eq_zero_iff _ (BialgHom.dualCotangentMap_injective_of_surjective _
      (ConcreteCategory.bijective_of_isIso σ.asIso.hom).2)).mp hc)
  refine ⟨.mk0 c hc₀, fun y hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH hα hx hx₀ hy
  rw [map_smul, ← hc, Units.smul_def, Units.val_mk0, smul_comm]

end Differential

namespace RootModel

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  [CharZero k] {B : HopfIdeal k H} (M : T.RootModel B b)
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))

include hH in
private theorem exists_forall_dualCotangentMap_eq_smul (hσ : σ ∈ T.fixingAut) :
    ∃ χ : Multiplicative (P.rootSpan ℤ) →* kˣ, ∀ i, ∀ x ∈ Derivation.adjointWeightSpace
        T.coordinateMap.hom (.ofAdd (M.characterEquiv (P.root i))),
      Derivation.dualCotangentMap σ.asIso.hom.hom x = χ (.ofAdd (P.rootSpanMem ℤ i)) • x := by
  choose c hc using fun i ↦
    exists_units_dualCotangentMap_eq_smul hH hσ (M.characterEquiv_root_ne_zero i)
  let χ := (b.toWeightBasisInt.charEquiv kˣ).symm fun i ↦ c i
  have hχ {i : ι} (hi : i ∈ b.support) : χ (.ofAdd (P.rootSpanMem ℤ i)) = c i := by
    rw [← (b.toWeightBasisInt.charEquiv_symm_apply_ofAdd_self (fun i ↦ c i) ⟨i, hi⟩)]
    exact congrArg (fun z ↦ χ (.ofAdd z)) (Subtype.ext (b.coe_toWeightBasisInt_apply ⟨i, hi⟩).symm)
  suffices h : ∀ i, χ (.ofAdd (P.rootSpanMem ℤ i)) = c i from ⟨χ, fun i ↦ h i ▸ hc i⟩
  have := M.finite_index
  refine fun i ↦ b.induction_add i (p := fun i ↦ χ (.ofAdd (P.rootSpanMem ℤ i)) = c i)
    (fun i hi ↦ ?_) (fun i hi ↦ hχ hi) fun i j l hl hi hj ↦ ?_
  · -- For opposite roots, the bracket lies in `Lie T`.
    obtain ⟨x, hx, hx₀⟩ := M.exists_mem_adjointWeightSpace_root_ne_zero i
    obtain ⟨y, hy, hxy⟩ := T.exists_mem_adjointWeightSpace_neg_lie_ne_zero hH
      (M.characterEquiv_root_ne_zero i) hx hx₀
    have h := dualCotangentMap_eq_self_of_mem_fixingAut hH hσ
      (Derivation.lie_mem_adjointWeightSpace_ofAdd
        (add_neg_cancel (M.characterEquiv (P.root i))) hx hy)
    rw [← map_neg, ← P.root_reflectionPerm_self] at hy
    rw [P.rootSpanMem_reflectionPerm_self, ofAdd_neg, map_inv, hi]
    exact inv_eq_of_mul_eq_one_right
      (mul_eq_of_lie_ne_zero (hc _ x hx) (hc _ y hy) (h.trans (one_smul ..).symm) hxy)
  · have hadd : P.rootSpanMem ℤ l = P.rootSpanMem ℤ i + P.rootSpanMem ℤ j := Subtype.ext hl
    have hl' : M.characterEquiv (P.root i) + M.characterEquiv (P.root j) =
        M.characterEquiv (P.root l) := by rw [hl, map_add]
    obtain ⟨x, hx, hx₀⟩ := M.exists_mem_adjointWeightSpace_root_ne_zero i
    obtain ⟨y, hy, hy₀⟩ := M.exists_mem_adjointWeightSpace_root_ne_zero j
    have hxy := T.lie_ne_zero_of_mem_adjointWeightSpace hH (M.characterEquiv_root_ne_zero i)
      (M.characterEquiv_root_ne_zero j) (hl' ▸ ((Derivation.mem_nontrivialAdjointWeights ..).mp
        (M.root_mem_nontrivialAdjointWeights l)).2) hx hx₀ hy hy₀
    rw [hadd, ofAdd_add, map_mul, hi, hχ hj]
    exact mul_eq_of_lie_ne_zero (hc i x hx) (hc j y hy)
      (hc l _ (Derivation.lie_mem_adjointWeightSpace_ofAdd hl' hx hy)) hxy

omit [CharZero k] in
/-- A character of the root lattice is determined by the scalars by which it multiplies the simple
root spaces. -/
private theorem eq_of_forall_smul_eq {χ ψ : Multiplicative (P.rootSpan ℤ) →* kˣ}
    (h : ∀ i ∈ b.support, ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
        (.ofAdd (M.characterEquiv (P.root i))),
      χ (.ofAdd (P.rootSpanMem ℤ i)) • x = ψ (.ofAdd (P.rootSpanMem ℤ i)) • x) : χ = ψ := by
  refine (b.toWeightBasisInt.charEquiv kˣ).injective (funext fun i ↦ ?_)
  obtain ⟨x, hx, hx₀⟩ := M.exists_mem_adjointWeightSpace_root_ne_zero i
  have hi : b.toWeightBasisInt i = P.rootSpanMem ℤ i := Subtype.ext (b.coe_toWeightBasisInt_apply i)
  rw [Basis.charEquiv_apply, Basis.charEquiv_apply, hi]
  exact Units.ext (smul_left_injective k hx₀ (h i i.property x hx))

/-- **The character of the root lattice of an automorphism `σ` which is the identity on `T`.** The
differential of `σ` multiplies the root space of each root by the value of this character
(`TauCeti.SplitMaximalTorus.RootModel.dualCotangentMap_eq_fixingAutHom_smul`). -/
noncomputable def fixingAutHom : T.fixingAut →* (Multiplicative (P.rootSpan ℤ) →* kˣ) :=
  .mk' (fun σ ↦ (M.exists_forall_dualCotangentMap_eq_smul hH σ.property).choose) fun σ τ ↦ by
    refine M.eq_of_forall_smul_eq fun i _ x hx ↦ ?_
    have h (σ : T.fixingAut) :=
      (M.exists_forall_dualCotangentMap_eq_smul hH σ.property).choose_spec i x hx
    have hcomp : Derivation.dualCotangentMap ((σ * τ : T.fixingAut) : Aut H).asIso.hom.hom x =
        Derivation.dualCotangentMap (τ : Aut H).asIso.hom.hom
          (Derivation.dualCotangentMap (σ : Aut H).asIso.hom.hom x) := by
      rw [Subgroup.coe_mul, Aut.mul_asIso, Iso.trans_hom, CommHopfAlgCat.hom_comp,
        Derivation.dualCotangentMap_comp, LinearMap.comp_apply]
    rw [← h (σ * τ), hcomp, h σ, LinearMap.map_smul_of_tower, h τ, mul_apply, mul_smul]

/-- **The action on the root spaces.** The differential of an automorphism which is the identity on
`T` multiplies the root space of the root `i` by the value of its character at this root. -/
theorem dualCotangentMap_eq_fixingAutHom_smul (σ : T.fixingAut) (i : ι)
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
      (.ofAdd (M.characterEquiv (P.root i)))) :
    Derivation.dualCotangentMap (σ : Aut H).asIso.hom.hom x =
      M.fixingAutHom hH σ (.ofAdd (P.rootSpanMem ℤ i)) • x :=
  (M.exists_forall_dualCotangentMap_eq_smul hH σ.property).choose_spec i x hx

/-- The character of an automorphism which is the identity on `T` is characterized by the action on
the simple root spaces. -/
theorem fixingAutHom_eq_iff {σ : T.fixingAut} {χ : Multiplicative (P.rootSpan ℤ) →* kˣ} :
    M.fixingAutHom hH σ = χ ↔ ∀ i ∈ b.support, ∀ x ∈ Derivation.adjointWeightSpace
        T.coordinateMap.hom (.ofAdd (M.characterEquiv (P.root i))),
      Derivation.dualCotangentMap (σ : Aut H).asIso.hom.hom x =
        χ (.ofAdd (P.rootSpanMem ℤ i)) • x := by
  refine ⟨?_, fun h ↦ M.eq_of_forall_smul_eq fun i hi x hx ↦ ?_⟩
  · rintro rfl i - x hx
    exact M.dualCotangentMap_eq_fixingAutHom_smul hH σ i hx
  · rw [← M.dualCotangentMap_eq_fixingAutHom_smul hH σ i hx, h i hi x hx]

/-- **The inner automorphism of a rational point `t` of `T`** corresponds to the inverse of the
restriction of `t` to the root lattice. The inverse appears because the group `Aut H` acts on
coordinate rings: the coordinate map of `innerAut t` is the pullback along `x ↦ t⁻¹ x t`. -/
@[simp]
theorem fixingAutHom_innerAut_torusPoints (t : Multiplicative X →* kˣ) :
    M.fixingAutHom hH ⟨H.innerAut (M.torusPoints t), M.innerAut_torusPoints_mem_fixingAut t⟩ =
      (t.comp (P.rootSpan ℤ).subtype.toAddMonoidHom.toMultiplicative)⁻¹ := by
  refine (M.fixingAutHom_eq_iff hH).mpr fun i _ x hx ↦ ?_
  have ht : (M.torusPoints t)⁻¹ =
      BialgHom.mapDomain T.coordinateMap.hom (M.torusPointsMulEquiv t⁻¹) := by
    rw [← map_inv, torusPoints_eq_mapDomain]
  rw [Subgroup.coe_mk, CommHopfAlgCat.innerAut_asIso, ht,
    CommHopfAlgCat.innerConjugationIso_hom_hom,
    Derivation.dualCotangentMap_pointConjugationBialgEquiv,
    Derivation.basePointsRepresentation_mapDomain_of_mem_adjointWeightSpace _ _ hx,
    ← DiagonalizableGroup.pointsMulEquiv_apply]
  exact congrArg (· • x) ((M.pointsMulEquiv_torusPointsMulEquiv t⁻¹ _).trans (by simp))

section Borel

variable (hB : B.IsBorelOver k H) (hBT : B ≤ T.definingIdeal)
include hB hBT

/-- An automorphism which is the identity on `T` is determined by its character, if `T` lies in a
Borel subgroup. -/
theorem fixingAutHom_injective : Function.Injective (M.fixingAutHom hH) := fun σ τ h ↦ by
  refine Subtype.ext (Aut.ext (Iso.ext ?_))
  refine T.hom_ext_of_isBorelOver
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mpr hH) hB hBT ?_
    fun α hα x hx ↦ ?_
  · rw [← comapOfIso_coordinateMap, ← comapOfIso_coordinateMap, T.mem_fixingAut_iff.mp σ.property,
      T.mem_fixingAut_iff.mp τ.property]
  · obtain ⟨i, -, rfl⟩ := (M.isSimpleRoot_iff α).mp hα
    rw [M.dualCotangentMap_eq_fixingAutHom_smul hH σ i hx, h,
      ← M.dualCotangentMap_eq_fixingAutHom_smul hH τ i hx]

/-- If `T` lies in a Borel subgroup, then every character of the root lattice comes from an
automorphism which is the identity on `T`, by the isomorphism theorem for pinned groups. -/
theorem fixingAutHom_surjective : Function.Surjective (M.fixingAutHom hH) := fun χ ↦ by
  have := hH.smooth
  obtain ⟨p, rfl, rfl⟩ := T.exists_pinning hH hB hBT
  obtain ⟨c, hc⟩ : ∃ c : (ULift.{u} (Fin r) →₀ ℤ) → kˣ,
      ∀ i, c (M.characterEquiv (P.root i)) = χ (.ofAdd (P.rootSpanMem ℤ i)) :=
    ⟨Function.extend (fun i ↦ M.characterEquiv (P.root i)) _ 1,
      (M.characterEquiv.injective.comp P.root.injective).extend_apply _ _⟩
  -- The automorphism carries `p` to the pinning with root vectors multiplied by the units `c`.
  obtain ⟨f, hf, -⟩ := (M.copy (p.rescale_torus c) (p.rescale_borel c)
    ).existsUnique_pinning_comapOfIso_eq_reindex M (.id P) b.map_id
  replace hf : p.comapOfIso f = p.rescale c := by
    refine hf.trans ((congrArg _ ?_).trans (p.rescale c).reindex_refl)
    exact ((eq_characterCongr_iff ..).mpr fun x ↦ by simp).symm
  have hσ : Aut.of f ∈ p.torus.fixingAut := by
    rw [mem_fixingAut_iff]
    exact (p.comapOfIso_torus f).symm.trans (by rw [hf, Pinning.rescale_torus])
  refine ⟨⟨.of f, hσ⟩, (M.fixingAutHom_eq_iff hH).mpr fun i hi x hx ↦ ?_⟩
  have hα := (M.isSimpleRoot_root_iff i).mpr hi
  obtain ⟨a, ha⟩ := (p.rootSpaceEquiv ⟨_, hα⟩).surjective ⟨x, hx⟩
  obtain rfl : a • p.rootVector ⟨_, hα⟩ = x := by rw [← Pinning.coe_rootSpaceEquiv_apply, ha]
  have h := Pinning.rootVector_congr hf _ ((p.isSimpleRoot_comapOfIso_iff f _).mpr hα)
    ((p.isSimpleRoot_rescale_iff c _).mpr hα)
  rw [Pinning.comapOfIso_rootVector, Pinning.rescale_rootVector, hc] at h
  rw [map_smul, smul_comm]
  exact congrArg (a • ·) h

/-- **The automorphisms of a reductive group which are the identity on a split maximal torus `T`**
are the characters `ℤΦ → kˣ` of the root lattice, that is, the rational points of `T / Z(G)`, over a
field of characteristic zero. The torus is assumed to lie in a Borel subgroup. The equivalence is
the homomorphism `TauCeti.SplitMaximalTorus.RootModel.fixingAutHom`. -/
noncomputable def fixingAutEquiv : T.fixingAut ≃* (Multiplicative (P.rootSpan ℤ) →* kˣ) :=
  .ofBijective (M.fixingAutHom hH)
    ⟨M.fixingAutHom_injective hH hB hBT, M.fixingAutHom_surjective hH hB hBT⟩

/-- The equivalence of automorphisms and characters is `fixingAutHom`. -/
@[simp]
theorem fixingAutEquiv_apply (σ : T.fixingAut) :
    M.fixingAutEquiv hH hB hBT σ = M.fixingAutHom hH σ :=
  MulEquiv.ofBijective_apply ..

/-- The character of the automorphism attached to `χ` is `χ`. -/
@[simp]
theorem fixingAutHom_fixingAutEquiv_symm (χ : Multiplicative (P.rootSpan ℤ) →* kˣ) :
    M.fixingAutHom hH ((M.fixingAutEquiv hH hB hBT).symm χ) = χ := by
  rw [← M.fixingAutEquiv_apply hH hB hBT, MulEquiv.apply_symm_apply]

end Borel

end RootModel

end TauCeti.SplitMaximalTorus
