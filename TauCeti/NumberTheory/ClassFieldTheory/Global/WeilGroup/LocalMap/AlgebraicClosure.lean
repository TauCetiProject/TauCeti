/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Restriction
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Decomposition
import TauCeti.NumberTheory.LocalField.DenseSubfield

/-!
# Local Weil maps and embeddings of algebraic closures

Let `K` be a number field and `v` a finite place of `K`. The local Weil map `W_{K_v} → W_K` depends
on an embedding of separable closures, and lies over the homomorphism of the Galois groups of the
separable closures. The absolute root datum of a reductive group over `K` and the Galois action on
it are defined with the algebraic closure of `K`. Therefore this file describes the local Weil map
for an embedding `j : Kᵃˡᵍ → (K_v)ᵃˡᵍ` over `K` of the algebraic closures. The square

```text
W_{K_v} → Gal((K_v)ᵃˡᵍ/K_v)
   ↓              ↓
  W_K   →   Gal(Kᵃˡᵍ/K)
```

commutes, where the left map is the local Weil map of the restriction of `j` to the separable
closures, and the right map is restriction along `j`. For two embeddings the local Weil maps are
conjugate by an element of `W_K` whose image in `Gal(Kᵃˡᵍ/K)` takes one embedding to the other.

## Main definitions

* `AlgHom.localWeilToAbsoluteGaloisGroup j`: the diagonal `W_{K_v} → Gal(Kᵃˡᵍ/K)` of the square.

## Main results

* `AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap_restrictSeparableClosure`: the square
  commutes.
* `AlgHom.localWeilToAbsoluteGaloisGroup_eq_decompositionMap`: the diagonal in terms of the
  decomposition map at `v`.
* `AlgHom.exists_forall_localWeilMap_restrictSeparableClosure_eq_conj`: the change of the embedding.
* `AlgHom.localWeilToAbsoluteGaloisGroup_injective`: the diagonal is injective.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open Field.absoluteGaloisGroup IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

variable (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K))

/-- **The homomorphism `W_{K_v} → Gal(Kᵃˡᵍ/K)`** of an embedding `j` of the algebraic closure of `K`
in that of `K_v`: an element of the Weil group of `K_v` acts on `(K_v)ᵃˡᵍ`, and its image is the
automorphism of `Kᵃˡᵍ` that it induces through `j`. -/
def _root_.AlgHom.localWeilToAbsoluteGaloisGroup :
    WeilGroup (v.adicCompletion K) →* Field.absoluteGaloisGroup K :=
  (toAlgEquiv.symm.toMonoidHom.comp (j.restrictAbsoluteGaloisGroup : _ →* _)).comp
    (weilToAbsolute (v.adicCompletion K))

theorem _root_.AlgHom.localWeilToAbsoluteGaloisGroup_apply (g : WeilGroup (v.adicCompletion K)) :
    j.localWeilToAbsoluteGaloisGroup g =
      toAlgEquiv.symm (j.restrictAbsoluteGaloisGroup (weilToAbsolute _ g)) :=
  (rfl)

/-- The embedding `j` intertwines the image of `g` in `Gal(Kᵃˡᵍ/K)` with `g`. -/
@[simp]
theorem _root_.AlgHom.localWeilToAbsoluteGaloisGroup_commutes (g : WeilGroup (v.adicCompletion K))
    (x : AlgebraicClosure K) :
    j (toAlgEquiv (j.localWeilToAbsoluteGaloisGroup g) x) =
      toAlgEquiv (weilToAbsolute _ g) (j x) := by
  rw [j.localWeilToAbsoluteGaloisGroup_apply, MulEquiv.apply_symm_apply,
    j.restrictAbsoluteGaloisGroup_commutes, toRingEquiv_apply]

-- The high priority puts this before `AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap`, which
-- would rewrite the left-hand side with `IsDedekindDomain.HeightOneSpectrum.decompositionMap`.
/-- **The local Weil map lies over restriction along `j`.** For an embedding `j` of algebraic
closures, the image in `Gal(Kᵃˡᵍ/K)` of the local Weil map of the restriction of `j` to the
separable closures is the restriction along `j` of automorphisms of `(K_v)ᵃˡᵍ`. -/
@[simp high]
theorem _root_.AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap_restrictSeparableClosure
    (g : WeilGroup (v.adicCompletion K)) :
    globalWeilToAbsoluteGaloisGroup K (j.restrictSeparableClosure.localWeilMap g) =
      j.localWeilToAbsoluteGaloisGroup g := by
  rw [globalWeilToAbsoluteGaloisGroup_apply, AlgHom.globalWeilToAbsolute_localWeilMap,
    ← j.absoluteGaloisGroupRestrictEquiv_restrictAbsoluteGaloisGroup]
  -- `toAlgEquiv` is the identity, between two definitionally equal types.
  exact (absoluteGaloisGroupRestrictEquiv K).symm_apply_apply _

/-- The homomorphism `W_{K_v} → Gal(Kᵃˡᵍ/K)` of `j` is the decomposition map along the restriction
of `j` to the separable closures. So the square agrees with
`AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap`, which holds for every embedding of separable
closures. -/
theorem _root_.AlgHom.localWeilToAbsoluteGaloisGroup_eq_decompositionMap
    (g : WeilGroup (v.adicCompletion K)) :
    j.localWeilToAbsoluteGaloisGroup g = v.decompositionMap j.restrictSeparableClosure
      (absoluteGaloisGroupRestrictEquiv _ (weilToAbsolute _ g)) := by
  rw [← j.globalWeilToAbsoluteGaloisGroup_localWeilMap_restrictSeparableClosure,
    AlgHom.globalWeilToAbsoluteGaloisGroup_localWeilMap]

/-- The square of the local Weil map of `j`, as an equality of homomorphisms. -/
theorem _root_.AlgHom.globalWeilToAbsoluteGaloisGroup_comp_localWeilMap_restrictSeparableClosure :
    (globalWeilToAbsoluteGaloisGroup K : GlobalWeilGroup K →* _).comp
        (j.restrictSeparableClosure.localWeilMap : _ →* GlobalWeilGroup K) =
      j.localWeilToAbsoluteGaloisGroup :=
  MonoidHom.ext j.globalWeilToAbsoluteGaloisGroup_localWeilMap_restrictSeparableClosure

@[fun_prop]
theorem _root_.AlgHom.continuous_localWeilToAbsoluteGaloisGroup :
    Continuous j.localWeilToAbsoluteGaloisGroup := by
  rw [← j.globalWeilToAbsoluteGaloisGroup_comp_localWeilMap_restrictSeparableClosure]
  exact (globalWeilToAbsoluteGaloisGroup K).continuous.comp
    j.restrictSeparableClosure.localWeilMap.continuous

/-- The homomorphism `W_{K_v} → Gal(Kᵃˡᵍ/K)` is injective. -/
theorem _root_.AlgHom.localWeilToAbsoluteGaloisGroup_injective :
    Function.Injective j.localWeilToAbsoluteGaloisGroup :=
  toAlgEquiv.symm.injective.comp <|
    (j.injective_restrictAbsoluteGaloisGroup_of_denseRange (v.denseRange_algebraMap K)).comp
      (injective_weilToAbsolute _)

/-- **Change of the embedding of algebraic closures.** For all embeddings `j` and `j'` of `Kᵃˡᵍ` in
`(K_v)ᵃˡᵍ` there is an element `z` of `W_K` with image `σ` in `Gal(Kᵃˡᵍ/K)`, such that `j = j' ∘ σ`
and conjugation by `z` takes the local Weil map of `j` to that of `j'`. -/
theorem _root_.AlgHom.exists_forall_localWeilMap_restrictSeparableClosure_eq_conj
    (j j' : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K)) :
    ∃ z : GlobalWeilGroup K, (∀ x, j' (toAlgEquiv (globalWeilToAbsoluteGaloisGroup K z) x) = j x) ∧
      ∀ g, j'.restrictSeparableClosure.localWeilMap g =
        z * j.restrictSeparableClosure.localWeilMap g * z⁻¹ := by
  obtain ⟨z, hz, h⟩ := AlgHom.exists_forall_localWeilMap_eq_conj j.restrictSeparableClosure
    j'.restrictSeparableClosure
  refine ⟨z, fun x ↦ ?_, h⟩
  -- Every element of `Kᵃˡᵍ` is separable over `K`.
  lift x to separableClosure K (AlgebraicClosure K) using
    mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable K x)
  have hx := congrArg Subtype.val (hz x)
  rw [AlgHom.coe_restrictSeparableClosure_apply, AlgHom.coe_restrictSeparableClosure_apply,
    ← absoluteGaloisGroupRestrictEquiv_globalWeilToAbsoluteGaloisGroup] at hx
  -- `toAlgEquiv` is the identity, between two definitionally equal types.
  exact (congrArg j' (coe_absoluteGaloisGroupRestrictEquiv_apply K _ x)).symm.trans hx

end TauCeti.ClassFieldTheory
