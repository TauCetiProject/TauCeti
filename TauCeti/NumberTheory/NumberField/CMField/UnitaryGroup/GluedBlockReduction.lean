/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Conjugate
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalGL
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Reduction of a block unitary group in a glued lattice basis

Embed a finite adelic unitary group as a single diagonal block and conjugate by a lattice
basis matrix. The integral part in the new basis need not be the standard integral unitary
group, but its reductions at split pairs where the basis change is integral realize the
full product of the smaller general linear groups. The congruence index is the order of
that product.

This is the split-place calculation for `New.Filling.exists_mulEquiv_reducedImage_besselH`
and `New.Filling.relIndex_sourceLevel` in `New/Spanning/Unfolding/ReducedGroups.lean` of
[lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField IsLocalRing TauCeti
open scoped NumberField.AdeleRing

namespace Matrix.GeneralLinearGroup

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section IntegralSubgroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The integral matrices which, after change back to the original basis, are unitary in
one block and the identity on the complementary block. -/
def gluedBlockIntegralSubgroup (C : GL (ι ⊕ κ) 𝔸ᶠ[E]) :
    Subgroup (GL (ι ⊕ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)) :=
  (((MulAut.conj C⁻¹).toMonoidHom.comp
    (fromBlocksGL.comp ((MonoidHom.inl _ _).comp
      (finiteAdelicUnitaryGroup E ι).subtype))).range).comap (FiniteAdeleRing.integralGL E (ι ⊕ κ))

/-- An integral matrix in the changed basis belongs to the subgroup exactly when it comes
from the indicated block embedding. -/
@[simp] theorem mem_gluedBlockIntegralSubgroup_iff {C : GL (ι ⊕ κ) 𝔸ᶠ[E]}
    {g : GL (ι ⊕ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)} :
    g ∈ gluedBlockIntegralSubgroup C ↔ ∃ a : finiteAdelicUnitaryGroup E ι,
      C⁻¹ * fromBlocksGL ((a : GL ι 𝔸ᶠ[E]), 1) * C = FiniteAdeleRing.integralGL E (ι ⊕ κ) g := by
  simp [gluedBlockIntegralSubgroup, MonoidHom.mem_range]

end IntegralSubgroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {w : σ → HeightOneSpectrum (𝓞 E)}

open FiniteAdeleRing

/-- A component in the changed basis still comes from an integral small block whenever the
basis change is integral at the place. -/
private theorem exists_localBlock_of_mem_gluedBlockIntegralSubgroup
    {C : GL (ι ⊕ κ) 𝔸ᶠ[E]} {g : GL (ι ⊕ κ) (integralAdeles (𝓞 E) E)}
    (hg : g ∈ gluedBlockIntegralSubgroup C) (v : HeightOneSpectrum (𝓞 E))
    (c : GL (ι ⊕ κ) (v.adicCompletionIntegers E))
    (hc : GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype c =
      GeneralLinearGroup.map (proj E v) C) :
    ∃ t : GL ι (v.adicCompletionIntegers E),
      GeneralLinearGroup.map (integralProj E v) g = c⁻¹ * fromBlocksGL (t, 1) * c := by
  obtain ⟨a, ha⟩ := mem_gluedBlockIntegralSubgroup_iff.mp hg
  let f := GeneralLinearGroup.map (n := ι ⊕ κ) (v.adicCompletionIntegers E).subtype
  let aᵥ := finiteAdelicUnitaryGroup.proj E ι v a
  let gᵥ := GeneralLinearGroup.map (integralProj E v) g
  have he : f (c * gᵥ * c⁻¹) = fromBlocksGL (aᵥ, 1) := by
    simp only [map_mul, map_inv, f, gᵥ, hc, map_subtype_map_integralProj, ← ha,
      RingHom.map_fromBlocksGL, map_one, finiteAdelicUnitaryGroup.proj_eq_map, aᵥ]
    group
  have hentry (b : GL ι (v.adicCompletion E)) (A : GL (ι ⊕ κ) (v.adicCompletionIntegers E))
      (h : f A = fromBlocksGL (b, 1)) (j k : ι) : b.val j k ∈ v.adicCompletionIntegers E := by
    have he' : (A.val (.inl j) (.inl k) : v.adicCompletion E) = b.val j k := by
      simpa [f, GeneralLinearGroup.map_apply] using
        congrArg (fun M : GL (ι ⊕ κ) (v.adicCompletion E) ↦ M.val (.inl j) (.inl k)) h
    exact he' ▸ (A.val (.inl j) (.inl k)).property
  obtain ⟨t, ht⟩ : aᵥ ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype).range := by
    apply (GeneralLinearGroup.mem_range_map_subtype_iff (v.adicCompletionIntegers E).toSubring).mpr
    refine ⟨hentry _ _ he, hentry _ ((c * gᵥ * c⁻¹)⁻¹) ?_⟩
    rw [map_inv, he, ← map_inv fromBlocksGL, Prod.inv_mk, inv_one]
  have heq : c * gᵥ * c⁻¹ = fromBlocksGL (t, 1) := by
    apply GeneralLinearGroup.map_injective (v.adicCompletionIntegers E).subtype_injective
    simpa [f, RingHom.map_fromBlocksGL, ht] using he
  refine ⟨t, ?_⟩
  calc
    _ = c⁻¹ * (c * gᵥ * c⁻¹) * c := by simp [← mul_assoc, gᵥ]
    _ = _ := by rw [heq]

/-- Conjugating a supported lift into the lattice basis preserves integrality if the basis
change is integral on the support. -/
private theorem conjugated_block_mem_integralGL_of_supported
    (C : GL (ι ⊕ κ) 𝔸ᶠ[E]) (a : integralAdelicUnitaryGroup E ι)
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (ha : (a : finiteAdelicUnitaryGroup E ι) ∈ finiteAdelicUnitaryGroup.supportedOn E ι S)
    (hC : ∀ v ∈ S, GeneralLinearGroup.map (proj E v) C ∈
      (GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype).range) :
    C⁻¹ * fromBlocksGL (((a : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]), 1) * C ∈
      (integralGL E (ι ⊕ κ) (R := 𝓞 E)).range := by
  rw [mem_range_integralGL_iff_forall_place]
  intro v
  have hdiag : fromBlocksGL (finiteAdelicUnitaryGroup.proj E ι v a, (1 : GL κ _)) ∈
      (GeneralLinearGroup.map (v.adicCompletionIntegers E).subtype).range := by
    exact ⟨fromBlocksGL (integralAdelicUnitaryGroup.integralProj E ι v a, 1), by
      rw [RingHom.map_fromBlocksGL, map_one, integralAdelicUnitaryGroup.map_subtype_integralProj]⟩
  simp only [map_mul, map_inv, RingHom.map_fromBlocksGL, map_one,
    ← finiteAdelicUnitaryGroup.proj_eq_map]
  by_cases hv : v ∈ S
  · exact mul_mem (mul_mem (inv_mem (hC v hv)) hdiag) (hC v hv)
  · have hone : fromBlocksGL (1, 1) = (1 : GL (ι ⊕ κ) (v.adicCompletion E)) :=
      fromBlocksGL.map_one
    simp [finiteAdelicUnitaryGroup.mem_supportedOn_iff.mp ha v hv, hone]

/-- The reduction of the integral part of the conjugate block subgroup is the product of
all smaller residue groups, embedded by the same block formula in the reduced bases.
No integrality condition on the basis change away from the split pairs is needed. -/
theorem map_gluedBlockIntegralSubgroup_eq_range
    (C : GL (ι ⊕ κ) 𝔸ᶠ[E])
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (c : ∀ i, GL (ι ⊕ κ) ((w i).adicCompletionIntegers E))
    (hc : ∀ i, GeneralLinearGroup.map ((w i).adicCompletionIntegers E).subtype (c i) =
      GeneralLinearGroup.map (proj E (w i)) C)
    (hc' : ∀ i, GeneralLinearGroup.map (proj E (w i).conjPlace) C ∈
      (GeneralLinearGroup.map ((w i).conjPlace.adicCompletionIntegers E).subtype).range) :
    let red := MonoidHom.pi fun i ↦ GeneralLinearGroup.map
      ((residue ((w i).adicCompletionIntegers E)).comp (integralProj E (w i)))
    let d (i : σ) := GeneralLinearGroup.map (residue ((w i).adicCompletionIntegers E)) (c i)
    (gluedBlockIntegralSubgroup C).map red = (piConjBlockHom d).range := by
  classical
  dsimp only
  refine le_antisymm ?_ ?_
  · rintro y ⟨g, hg, rfl⟩
    choose t ht using fun i ↦ exists_localBlock_of_mem_gluedBlockIntegralSubgroup hg (w i)
      (c i) (hc i)
    refine ⟨fun i ↦ GeneralLinearGroup.map (residue _) (t i), funext fun i ↦ ?_⟩
    simp [GeneralLinearGroup.map_comp, MonoidHom.comp_apply, ht, RingHom.map_fromBlocksGL]
  · rintro y ⟨x, rfl⟩
    obtain ⟨a, hs, ha⟩ := integralAdelicUnitaryGroup.exists_mem_supportedOn_residuePi_eq hw hconj x
    obtain ⟨g, hg⟩ := conjugated_block_mem_integralGL_of_supported C a hs (by
      intro v hv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      rcases Set.mem_insert_iff.mp hi with rfl | hi
      · exact ⟨c i, hc i⟩
      · cases Set.mem_singleton_iff.mp hi
        exact hc' i)
    refine ⟨g, mem_gluedBlockIntegralSubgroup_iff.mpr ⟨a, hg.symm⟩, funext fun i ↦ ?_⟩
    have hi : GeneralLinearGroup.map (integralProj E (w i)) g =
        (c i)⁻¹ * fromBlocksGL (integralAdelicUnitaryGroup.integralProj E ι (w i) a, 1) * c i := by
      apply GeneralLinearGroup.map_injective ((w i).adicCompletionIntegers E).subtype_injective
      simp [hg, hc, RingHom.map_fromBlocksGL, finiteAdelicUnitaryGroup.proj_eq_map]
    have hx : GeneralLinearGroup.map (residue _)
        (integralAdelicUnitaryGroup.integralProj E ι (w i) a) = x i := by
      simpa only [integralAdelicUnitaryGroup.residuePi_apply,
        integralAdelicUnitaryGroup.residueProj_apply] using congrFun ha i
    simp [GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hi, RingHom.map_fromBlocksGL, hx]

/-- The index of the principal residue condition in the integral block subgroup equals
the order of the product of the smaller general linear groups. -/
theorem relIndex_ker_gluedBlockIntegralSubgroup
    (C : GL (ι ⊕ κ) 𝔸ᶠ[E])
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (c : ∀ i, GL (ι ⊕ κ) ((w i).adicCompletionIntegers E))
    (hc : ∀ i, GeneralLinearGroup.map ((w i).adicCompletionIntegers E).subtype (c i) =
      GeneralLinearGroup.map (proj E (w i)) C)
    (hc' : ∀ i, GeneralLinearGroup.map (proj E (w i).conjPlace) C ∈
      (GeneralLinearGroup.map ((w i).conjPlace.adicCompletionIntegers E).subtype).range) :
    let red := MonoidHom.pi fun i ↦ GeneralLinearGroup.map
      ((residue ((w i).adicCompletionIntegers E)).comp (integralProj E (w i)))
    red.ker.relIndex (gluedBlockIntegralSubgroup C) =
      Nat.card (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) := by
  dsimp only
  rw [Subgroup.relIndex_ker, map_gluedBlockIntegralSubgroup_eq_range C hw hconj c hc hc']
  exact Nat.card_congr (MonoidHom.ofInjective (piConjBlockHom_injective _)).symm.toEquiv

end Matrix.GeneralLinearGroup
